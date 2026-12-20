import Lean.Data.Json.FromToJson
import Lean.Data.Json.Parser
import Lean.Data.Json.Printer
import Tmuxspec.Server.AccessExamples
import Tmuxspec.Server.ExecExe
import Tmuxspec.Server.QueueThm

namespace Tmuxspec.Server.Access.Replay

open Lean (FromJson Json fromJson? toJson)
open Parse (bytes)
open Locks.Examples (Input plain)

def script : String := r###"
import json
import fcntl
import grp
import os
import pwd
import shlex
import sys
import pathlib
import pty
import re
import select
import subprocess
import tempfile
import termios
import time
import uuid

credential_hook = """
#define _GNU_SOURCE
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
#include <sys/socket.h>

int getsockopt(int fd, int level, int name, void *value, socklen_t *length)
{
    int (*real_call)(int, int, int, void *, socklen_t *) = dlsym(RTLD_NEXT, "getsockopt");
    int result = real_call(fd, level, name, value, length);
    const char *path = getenv("TMUXSPEC_REPLAY_CREDENTIALS");
    if (result != 0 || level != SOL_SOCKET || name != SO_PEERCRED ||
        *length < sizeof(struct ucred) || path == NULL)
        return result;
    FILE *file = fopen(path, "r");
    if (file == NULL)
        return result;
    unsigned int uid, gid;
    if (fscanf(file, "%u %u", &uid, &gid) == 2) {
        struct ucred *cred = value;
        cred->uid = uid;
        cred->gid = gid;
    }
    fclose(file);
    return result;
}
"""

class Server:
    def __init__(self, mock_credentials=False):
        self.mock_credentials = mock_credentials
    def __enter__(self):
        self.temp = tempfile.TemporaryDirectory()
        self.home = pathlib.Path(self.temp.name, "home")
        self.home.mkdir()
        self.tmp = pathlib.Path(self.temp.name, "tmp")
        self.tmp.mkdir()
        self.args = ["tmux", "-L", "locks-" + uuid.uuid4().hex, "-f", "/dev/null"]
        self.env = dict(os.environ, HOME=str(self.home), TMUX_TMPDIR=str(self.tmp), TERM="xterm-256color")
        self.env.pop("TMUX", None)
        self.env.pop("TMUX_PANE", None)
        self.processes = []
        try:
            if self.mock_credentials:
                root = pathlib.Path(self.temp.name)
                source, library = root / "credentials.c", root / "credentials.so"
                source.write_text(credential_hook)
                subprocess.run(["cc", "-shared", "-fPIC", "-o", str(library), str(source), "-ldl"],
                               check=True, capture_output=True)
                self.credential_file = root / "credentials"
                self.credentials(os.getuid(), os.getgid())
                self.env["LD_PRELOAD"] = str(library)
                self.env["TMUXSPEC_REPLAY_CREDENTIALS"] = str(self.credential_file)
            for session in ("a", "b", "empty"):
                assert self.cli("new-session", "-ds", session, "cat") == ("ok", [])
        except BaseException:
            self.__exit__()
            raise
        return self
    def __exit__(self, *args):
        if self.mock_credentials and hasattr(self, "credential_file"):
            self.credentials(os.getuid(), os.getgid())
        subprocess.run(self.args + ["kill-server"], env=self.env, stdin=subprocess.DEVNULL, capture_output=True)
        for p, master in self.processes:
            if p.poll() is None:
                p.terminate()
            try:
                p.wait(timeout=5)
            except subprocess.TimeoutExpired:
                p.kill()
                p.wait(timeout=5)
            if master is not None:
                os.close(master)
        self.temp.cleanup()
    def credentials(self, uid, gid):
        self.credential_file.write_text(f"{uid} {gid}\n")
    def cli(self, *args):
        p = subprocess.run(self.args + list(args), env=self.env, stdin=subprocess.DEVNULL,
                           capture_output=True, text=True, timeout=5)
        return ("error" if p.returncode else "ok", (p.stderr if p.returncode else p.stdout).splitlines())
    def control(self, session="a", readonly=False):
        extra = ["-r"] if readonly else []
        p = subprocess.Popen(self.args + ["-C", "attach", "-t", session] + extra, env=self.env,
                             stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.PIPE, bufsize=0)
        self.processes.append((p, None))
        c = Connection(p)
        assert c.read()[0] == "ok"
        return c
    def tty(self, session, control):
        master, slave = pty.openpty()
        ttyname = os.ttyname(slave)
        termios.tcsetwinsize(slave, (24, 80))
        def acquire_tty():
            os.setsid()
            fcntl.ioctl(0, termios.TIOCSCTTY, 0)
        assert control.send("set-hook -g client-resized 'wait-for -S tty-resized'") == ("ok", [])
        p = subprocess.Popen(self.args + ["attach", "-t", session], env=self.env,
                             stdin=slave, stdout=slave, stderr=slave, preexec_fn=acquire_tty)
        os.close(slave)
        self.processes.append((p, master))
        assert control.send("wait-for tty-resized") == ("ok", [])
        assert control.send("set-hook -gu client-resized") == ("ok", [])
        return p, master, ttyname

class Connection:
    def __init__(self, process):
        self.process = process
        self.buffer = b""
        self.async_lines = []
    def read(self):
        lines = []
        current = None
        end = time.monotonic() + 6
        while time.monotonic() < end:
            if b"\n" not in self.buffer:
                if not select.select([self.process.stdout], [], [], 0.25)[0]:
                    continue
                block = os.read(self.process.stdout.fileno(), 65536)
                if not block:
                    raise RuntimeError(("closed", lines, self.process.stderr.read()))
                self.buffer += block
                continue
            raw, self.buffer = self.buffer.split(b"\n", 1)
            line = raw.decode().rstrip("\r")
            if current is None:
                if line.startswith("%begin "):
                    current = line[7:]
                else:
                    self.async_lines.append(line)
                continue
            if line in ("%end " + current, "%error " + current):
                return ("ok" if line.startswith("%end ") else "error", lines)
            lines.append(line)
        raise RuntimeError(("timeout", lines))
    def send(self, command, count=1):
        self.process.stdin.write((command + "\n").encode())
        if count == 1:
            return self.read()
        return [self.read() for _ in range(count)]
    def wait_gone(self, name, limit=6):
        deadline = time.monotonic() + limit
        while time.monotonic() < deadline:
            res = self.send("list-clients -F '#{client_name}'")
            assert res[0] == "ok", res
            if name not in res[1]:
                assert self.send("has-session") == ("ok", [])
                return
            time.sleep(.04)
        raise RuntimeError(("client still live", name))

def same(label, actual, model):
    normalized = (actual[0] == "ok", actual[1])
    assert normalized == (model[0], model[1]), (label, normalized, model)

COUNT_B = "display-message -p -t =b: '#{session_attached}'"

def current_b(client):
    actual = client.send(COUNT_B)
    assert actual[0] == "ok" and len(actual[1]) == 1, actual
    return int(actual[1][0])

def await_b(client, count, limit=30):
    deadline = time.monotonic() + limit
    actual = None
    while time.monotonic() < deadline:
        actual = current_b(client)
        if actual == count:
            return
        time.sleep(.04)
    raise RuntimeError(("attached count", actual, "expected", count))

def exercise_terminal(rows, timer):
    with Server() as s:
        a, b = s.control(), s.control("b")
        proc, master, ttyname = s.tty("b", a)
        await_b(a, 2)
        for command, configured, reply, locked, awake in rows:
            assert a.send("set-option -t =b: lock-command '" + configured + "'") == ("ok", [])
            cmd = command.replace("/dev/pts/42", ttyname)
            if cmd == command:
                cmd = cmd.replace("pts/42", ttyname.removeprefix("/dev/"))
            same(cmd, a.send(cmd), reply)
            assert current_b(a) == locked, (cmd, locked)
            if locked != awake:
                actual = a.send("display-message -p -t =b: '#{session_attached_list}'")
                assert actual[0] == "ok" and ttyname in actual[1][0], actual
            await_b(a, awake)
        assert a.send("set-option -t =b: lock-command 'sleep 3'") == ("ok", [])
        assert a.send("set-option -t =b: lock-after-time 1") == ("ok", [])
        time.sleep(1.2)
        assert current_b(a) == 2
        os.write(master, b"x")
        await_b(a, timer[0])
        await_b(a, timer[1])
        assert proc.poll() is None

def exercise_admission(model):
    with Server(mock_credentials=True) as s:
        a = s.control()
        assert a.send("server-access -gr " + group_arg) == ("ok", [])
        s.credentials(4294967295, gid)
        same("missing UID", s.cli("list-clients"), model["missing_uid"])
        s.credentials(uid, 4294967295)
        same("owner without GID", s.cli("list-clients", "-F", "#{client_readonly}"), model["owner"])
        s.credentials(guest.pw_uid, gid)
        same("readonly argv", s.cli("server-access", "-l"), model["argv"])
        b = s.control("b")
        same("readonly control", b.send("display-message -p '#{client_readonly}'"), model["group"])
        s.credentials(uid, gid)
        assert a.send("server-access -dg " + group_arg) == ("ok", [])
        status = b.process.wait(timeout=6)
        output = (b.buffer + b.process.stdout.read()).decode().splitlines()
        assert [status, [line for line in output if line.startswith("%exit")]] == model["exit"]

def exercise_review(model):
    for group_readonly, row in zip((False, True), model["group_fallback"]):
        with Server(mock_credentials=True) as s:
            a = s.control()
            flag = "-gr" if group_readonly else "-ag"
            assert a.send("server-access " + flag + " " + group_arg) == ("ok", [])
            s.credentials(guest.pw_uid, gid)
            b = s.control("b")
            if not group_readonly:
                assert b.send("attach-session -r") == ("ok", [])
            readonly = "display-message -p '#{client_readonly}'"
            same("readonly control listing", b.send("server-access -l"), row[3])
            if group_readonly:
                assert s.cli("list-clients", ";", "server-access", "-l") == ("error", ["client is read-only"])
            s.credentials(uid, gid)
            assert a.send("server-access -a " + guest_arg) == ("ok", [])
            same("plain add", b.send(readonly), [True, [row[0]]])
            assert a.send("server-access -d " + guest_arg) == ("ok", [])
            same("delete with group fallback", b.send(readonly), [True, [row[1]]])
            assert b.process.poll() is None and row[2]
    with Server(mock_credentials=True) as s:
        a = s.control()
        assert a.send("server-access -a " + guest_arg) == ("ok", [])
        s.credentials(guest.pw_uid, gid)
        b = s.control("b")
        s.credentials(uid, gid)
        assert a.send("server-access -d " + guest_arg + " ; " + COUNT_B + " ; lock-server ; " + COUNT_B) == ("ok", [])
        same("attached count before control-only lock", a.read(), [True, [model["counts"][0]]])
        assert a.read() == ("ok", [])
        same("attached count after control-only lock", a.read(), [True, [model["counts"][1]]])

def exercise_loss(model):
    with Server(mock_credentials=True) as s:
        a = s.control()
        assert a.send("set-option -g automatic-rename off") == ("ok", [])
        assert a.send("refresh-client -f no-output") == ("ok", [])
        assert a.send("link-window -d -s b:0 -t a:1") == ("ok", [])
        assert a.send("set-option -g window-size smallest") == ("ok", [])
        assert a.send("select-window -t a:1") == ("ok", [])
        assert a.send("refresh-client -C 90x28") == ("ok", [])
        assert a.send("server-access -a " + guest_arg) == ("ok", [])
        s.credentials(guest.pw_uid, gid)
        b = s.control("b")
        assert b.send("refresh-client -f no-output") == ("ok", [])
        assert b.send("refresh-client -C 60x20") == ("ok", [])
        bname = b.send("display-message -p '#{client_name}'")[1][0]
        s.credentials(uid, gid)
        assert a.send("set-option -t =b: destroy-unattached on") == ("ok", [])
        assert a.send("set-hook -t =b: client-detached 'set-option -gF @hook \"#{hook_client}:#{hook_session_name}:#{session_name}:#{window_width}x#{window_height}\" ; rename-window -t a:0 from_b_hook'") == ("ok", [])
        assert a.send("set-hook -t =b: client-closed 'set-option -gF @closed \"#{hook_client}:#{hook_session_name}\"'") == ("ok", [])
        assert a.send("has-session") == ("ok", [])
        a.async_lines.clear()
        assert a.send("server-access -d " + guest_arg) == ("ok", [])
        status = b.process.wait(timeout=6)
        b_out = (b.buffer + b.process.stdout.read()).decode().splitlines()
        a.wait_gone(bname)
        norm = lambda xs: [x.replace(bname, "B") for x in xs]
        sessions = a.send("list-sessions -F '#{session_name}'")
        hook_val = a.send("show-options -gv @hook")
        closed_val = a.send("show-options -gv @closed")
        size_val = a.send("display-message -p -t @1 '#{window_width}x#{window_height}'")
        actual = {
            "sessions": [sessions[0] == "ok", sessions[1]],
            "notices": norm(a.async_lines),
            "exit": [status, [ln for ln in b_out if ln.startswith("%exit")]],
            "hook": [hook_val[0] == "ok", norm(hook_val[1])],
            "closed": [closed_val[0] == "ok", norm(closed_val[1])],
            "size": [size_val[0] == "ok", size_val[1]],
        }
        assert actual == model["deny_control"], ("deny_control", actual, model["deny_control"])

    with Server(mock_credentials=True) as s:
        a = s.control()
        assert a.send("set-option -g automatic-rename off") == ("ok", [])
        assert a.send("refresh-client -f no-output") == ("ok", [])
        assert a.send("link-window -d -s b:0 -t a:1") == ("ok", [])
        assert a.send("set-option -g window-size latest") == ("ok", [])
        assert a.send("select-window -t a:1") == ("ok", [])
        assert a.send("refresh-client -C 90x28") == ("ok", [])
        aname = a.send("display-message -p '#{client_name}'")[1][0]
        assert a.send("new-session -d -s z cat") == ("ok", [])
        assert a.send("server-access -ag " + group_arg) == ("ok", [])
        s.credentials(guest.pw_uid, gid)
        b = s.control("b")
        assert b.send("refresh-client -f no-output") == ("ok", [])
        assert b.send("refresh-client -C 60x20") == ("ok", [])
        bname = b.send("display-message -p '#{client_name}'")[1][0]
        s.credentials(uid, gid)
        assert a.send("set-hook -g client-active 'set-option -gF @active \"#{hook_client}\"'") == ("ok", [])
        assert a.send("set-hook -t =b: client-detached 'set-option -gF @b_hook \"#{hook_client}:#{hook_session_name}:#{session_name}\"'") == ("ok", [])
        assert a.send("set-hook -t =z: client-detached 'set-option -g @z_hook yes'") == ("ok", [])
        assert a.send("has-session") == ("ok", [])
        a.async_lines.clear()
        assert a.send("server-access -dg " + group_arg) == ("ok", [])
        b.process.wait(timeout=6)
        a.wait_gone(bname)
        norm = lambda xs: [x.replace(bname, "B").replace(aname, "A") for x in xs]
        b_hook = a.send("show-options -gv @b_hook")
        z_hook = a.send("show-options -gv @z_hook")
        active_val = a.send("show-options -gv @active")
        size_val = a.send("display-message -p -t @1 '#{window_width}x#{window_height}'")
        actual = {
            "notices": norm(a.async_lines),
            "b_hook": [b_hook[0] == "ok", norm(b_hook[1])],
            "z_hook": [z_hook[0] == "ok", z_hook[1]],
            "active": [active_val[0] == "ok", norm(active_val[1])],
            "size": [size_val[0] == "ok", size_val[1]],
        }
        assert actual == model["deny_group_latest"], ("deny_group_latest", actual, model["deny_group_latest"])

    with Server(mock_credentials=True) as s:
        a = s.control()
        assert a.send("set-option -g automatic-rename off") == ("ok", [])
        assert a.send("refresh-client -f no-output") == ("ok", [])
        assert a.send("server-access -a " + guest_arg) == ("ok", [])
        s.credentials(guest.pw_uid, gid)
        b = s.control("b")
        assert b.send("refresh-client -f no-output") == ("ok", [])
        s.credentials(uid, gid)
        assert a.send("set-hook -t =b: client-detached 'set-option -g @hook yes'") == ("ok", [])
        assert a.send("has-session") == ("ok", [])
        a.async_lines.clear()
        assert a.send("server-access -r " + guest_arg) == ("ok", [])
        assert a.send("has-session") == ("ok", [])
        ro = b.send("display-message -p '#{client_readonly}'")
        hook_val = a.send("show-options -gv @hook")
        actual = {
            "alive": b.process.poll() is None,
            "notices": list(a.async_lines),
            "readonly": [ro[0] == "ok", ro[1]],
            "hook": [hook_val[0] == "ok", hook_val[1]],
        }
        assert actual == model["readonly_keeps"], ("readonly_keeps", actual, model["readonly_keeps"])

    with Server(mock_credentials=True) as s:
        a = s.control()
        assert a.send("set-option -g automatic-rename off") == ("ok", [])
        assert a.send("set-option -g status off") == ("ok", [])
        assert a.send("refresh-client -f no-output") == ("ok", [])
        assert a.send("link-window -d -s b:0 -t a:1") == ("ok", [])
        assert a.send("set-option -g window-size smallest") == ("ok", [])
        assert a.send("select-window -t a:1") == ("ok", [])
        assert a.send("refresh-client -C 90x28") == ("ok", [])
        assert a.send("new-session -d -s z cat") == ("ok", [])
        assert a.send("server-access -a " + guest_arg) == ("ok", [])
        s.credentials(guest.pw_uid, gid)
        proc, master, ttyname = s.tty("b", a)
        await_b(a, 1)
        deadline = time.monotonic() + 6
        while time.monotonic() < deadline:
            cur = a.send("display-message -p -t @1 '#{window_width}x#{window_height}'")
            if cur == ("ok", ["80x24"]):
                break
            time.sleep(.04)
        s.credentials(uid, gid)
        assert a.send("set-hook -t =b: client-detached 'set-option -g @b_hook yes'") == ("ok", [])
        assert a.send("set-hook -t =z: client-detached 'set-option -gF @z_hook \"#{hook_client}:#{hook_session_name}\"'") == ("ok", [])
        assert a.send("has-session") == ("ok", [])
        a.async_lines.clear()
        assert a.send("server-access -d " + guest_arg) == ("ok", [])
        proc.wait(timeout=6)
        a.wait_gone(ttyname)
        norm = lambda xs: [x.replace(ttyname, "/dev/pts/9") for x in xs]
        b_hook = a.send("show-options -gv @b_hook")
        z_hook = a.send("show-options -gv @z_hook")
        size_val = a.send("display-message -p -t @1 '#{window_width}x#{window_height}'")
        actual = {
            "notices": norm(a.async_lines),
            "b_hook": [b_hook[0] == "ok", b_hook[1]],
            "z_hook": [z_hook[0] == "ok", norm(z_hook[1])],
            "size": [size_val[0] == "ok", size_val[1]],
        }
        assert actual == model["deny_pty"], ("deny_pty", actual, model["deny_pty"])

    post_cases = [
        ("commands", False, None,
         "rename-window -t a:0 before_deny ; server-access -d " + guest_arg +
         " ; new-window -d -t a cat ; rename-window -t a:0 after_deny ; rename-window -t b:0 on_b ; set-buffer -b foo hi"),
        ("resize_before", True, "largest",
         "refresh-client -C 100x30 ; server-access -d " + guest_arg),
        ("resize_after", True, "largest",
         "server-access -d " + guest_arg + " ; refresh-client -C 100x30"),
        ("deferred_resize", True, "smallest",
         "set-option -g window-size largest ; server-access -d " + guest_arg),
        ("display_message", False, None,
         "server-access -d " + guest_arg + " ; display-message -c BNAME hello_after"),
    ]
    for label, shared, wsize, template in post_cases:
        with Server(mock_credentials=True) as s:
            a = s.control()
            assert a.send("set-option -g automatic-rename off") == ("ok", [])
            assert a.send("refresh-client -f no-output") == ("ok", [])
            if shared:
                assert a.send("link-window -d -s b:0 -t a:1") == ("ok", [])
                assert a.send("set-option -g window-size " + wsize) == ("ok", [])
                assert a.send("select-window -t a:1") == ("ok", [])
                assert a.send("refresh-client -C 90x28") == ("ok", [])
            assert a.send("server-access -a " + guest_arg) == ("ok", [])
            s.credentials(guest.pw_uid, gid)
            b = s.control("b")
            assert b.send("refresh-client -f no-output") == ("ok", [])
            if shared:
                assert b.send("refresh-client -C 60x20") == ("ok", [])
            bname = b.send("display-message -p '#{client_name}'")[1][0]
            s.credentials(uid, gid)
            assert a.send("has-session") == ("ok", [])
            assert b.send("has-session") == ("ok", [])
            a.async_lines.clear()
            b.async_lines.clear()
            cmd = template.replace("BNAME", shlex.quote(bname))
            count = cmd.count(";") + 1
            replies = a.send(cmd, count)
            assert all(r == ("ok", []) for r in replies), (label, replies)
            status = b.process.wait(timeout=6)
            b_out = list(b.async_lines) + (b.buffer + b.process.stdout.read()).decode().splitlines()
            a.wait_gone(bname)
            norm = lambda xs: [x.replace(bname, "B") for x in xs]
            actual = {
                "a": norm(a.async_lines),
                "b": norm(b_out),
                "status": status,
            }
            assert actual == model["post_mark_quiet"][label], (label, actual, model["post_mark_quiet"][label])

    recount_cases = [
        ("ctrl_recount_hook", False, "b",
         ["set-hook -g session-closed 'rename-window -t a:0 from_closed'"],
         "server-access -d " + guest_arg + " ; set-option -t =b: destroy-unattached on"),
        ("ctrl_other_only", False, "a",
         ["set-option -t =empty: destroy-unattached on"],
         "server-access -d " + guest_arg),
        ("pty_quiet", True, "b",
         ["set-option -t =b: destroy-unattached on"],
         "server-access -d " + guest_arg + " ; display-message -p x"),
        ("pty_recount", True, "b",
         [],
         "server-access -d " + guest_arg + " ; set-option -t =b: destroy-unattached on"),
    ]
    for label, use_pty, bsess, pre, cmd in recount_cases:
        with Server(mock_credentials=True) as s:
            a = s.control()
            assert a.send("set-option -g automatic-rename off") == ("ok", [])
            assert a.send("refresh-client -f no-output") == ("ok", [])
            assert a.send("server-access -a " + guest_arg) == ("ok", [])
            s.credentials(guest.pw_uid, gid)
            if use_pty:
                proc, _, bname = s.tty(bsess, a)
                await_b(a, 1)
            else:
                b = s.control(bsess)
                assert b.send("refresh-client -f no-output") == ("ok", [])
                bname = b.send("display-message -p '#{client_name}'")[1][0]
                proc = b.process
            s.credentials(uid, gid)
            for setup_cmd in pre:
                assert a.send(setup_cmd) == ("ok", [])
            assert a.send("has-session") == ("ok", [])
            a.async_lines.clear()
            count = cmd.count(";") + 1
            replies = a.send(cmd, count)
            if count == 1:
                assert replies[0] == "ok", (label, replies)
            else:
                assert all(r[0] == "ok" for r in replies), (label, replies)
            proc.wait(timeout=6)
            a.wait_gone(bname)
            sessions = a.send("list-sessions -F '#{session_name}'")
            norm = lambda xs: [x.replace(bname, "B") for x in xs]
            actual = {
                "sessions": [sessions[0] == "ok", sessions[1]],
                "notices": norm(a.async_lines),
            }
            assert actual == model["recount_order"][label], (label, actual, model["recount_order"][label])

def exercise_detach_order(model):
    for label, expected in model.items():
        parts = label.split("_")
        pty_client, sweep = parts[0] == "pty", parts[-1] == "sweep"
        steps = parts[1:-1] if sweep else parts[1:]
        if "outside" in expected:
            assert pty_client and steps[0] in ("detachp", "detachps", "detachpa") and \
                expected == {"outside": "detach terminal parent signal"}, (label, expected)
            continue
        with Server(mock_credentials=True) as s:
            a = s.control()
            assert a.send("set-option -g automatic-rename off") == ("ok", [])
            assert a.send("refresh-client -f no-output") == ("ok", [])
            if pty_client:
                assert a.send("set-option -g status off") == ("ok", [])
            assert a.send("link-window -d -s b:0 -t a:1") == ("ok", [])
            assert a.send("set-option -g window-size smallest") == ("ok", [])
            assert a.send("select-window -t a:1") == ("ok", [])
            assert a.send("refresh-client -C 90x28") == ("ok", [])
            assert a.send("server-access -a " + guest_arg) == ("ok", [])
            s.credentials(guest.pw_uid, gid)
            if pty_client:
                proc, master, bname = s.tty("b", a)
                await_b(a, 1)
                deadline = time.monotonic() + 6
                while time.monotonic() < deadline:
                    cur = a.send("display-message -p -t @1 '#{window_width}x#{window_height}'")
                    if cur == ("ok", ["80x24"]):
                        break
                    time.sleep(.04)
                model_name = "/dev/pts/9"
            else:
                b = s.control("b")
                assert b.send("refresh-client -f no-output") == ("ok", [])
                assert b.send("refresh-client -C 60x20") == ("ok", [])
                bname = b.send("display-message -p '#{client_name}'")[1][0]
                proc = b.process
                model_name = "B"
            s.credentials(uid, gid)
            if sweep:
                assert a.send("set-option -t =b: destroy-unattached on") == ("ok", [])
            assert a.send("set-hook -g client-detached 'set-option -gF @det \"#{hook_client}:#{hook_session_name}:#{session_name}:#{window_width}x#{window_height}\"'") == ("ok", [])
            assert a.send("set-hook -g client-closed 'set-option -gF @closed \"#{hook_client}:#{hook_session_name}\"'") == ("ok", [])
            assert a.send("has-session") == ("ok", [])
            a.async_lines.clear()
            if not pty_client:
                b.async_lines.clear()
            commands = {"access": "server-access -d " + guest_arg,
                        "detach": "detach-client -t " + shlex.quote(bname),
                        "detachp": "detach-client -P -t " + shlex.quote(bname),
                        "detachps": "detach-client -P -s b",
                        "detachpa": "detach-client -P -a",
                        "kill": "kill-session -t b", "unlink": "unlink-window -t b:0",
                        "rename": "rename-session -t b c"}
            a.process.stdin.write((" ; ".join(commands[step] for step in steps) + "\n").encode())
            replies = []
            while len(replies) < len(steps) and all(r[0] == "ok" for r in replies):
                replies.append(a.read())
            status = proc.wait(timeout=6)
            if pty_client:
                raw = b""
                deadline = time.monotonic() + 3
                while time.monotonic() < deadline and select.select([master], [], [], 0.2)[0]:
                    try:
                        block = os.read(master, 65536)
                    except OSError:
                        break
                    if not block:
                        break
                    raw += block
                b_out = re.findall(r"\[[a-z][^\]\x1b]*\]", raw.decode(errors="replace"))[-1:]
            else:
                b_out = list(b.async_lines) + (b.buffer + b.process.stdout.read()).decode().splitlines()
            a.wait_gone(bname)
            norm = lambda xs: [x.replace(bname, model_name) for x in xs]
            def observe(cmd):
                res = a.send(cmd)
                return [res[0] == "ok", norm(res[1])]
            actual = {
                "reply": [replies[-1][0] == "ok", norm(replies[-1][1] if replies[-1][0] != "ok" else
                                                       [line for r in replies for line in r[1]])],
                "a": norm(a.async_lines),
                "b": norm(b_out),
                "status": status,
                "det": observe("show-options -gv @det"),
                "closed": observe("show-options -gv @closed"),
                "sessions": observe("list-sessions -F '#{session_name}'"),
                "size": observe("display-message -p -t @1 '#{window_width}x#{window_height}'"),
            }
            assert actual == expected, (label, actual, expected)

uid, gid = os.getuid(), os.getgid()
owner = pwd.getpwuid(uid)
primary = grp.getgrgid(gid)
guest = pwd.getpwnam("daemon")
other = pwd.getpwnam("nobody")
if guest.pw_uid == uid:
    guest = pwd.getpwnam("bin")
if other.pw_uid == uid:
    other = pwd.getpwnam("bin")
extra_group = grp.getgrnam("root" if gid != 0 else "daemon")
group_arg, guest_arg = shlex.quote(primary.gr_name), shlex.quote(guest.pw_name)
accounts = {
    "owner": {"id": uid, "name": owner.pw_name},
    "primary": {"id": gid, "name": primary.gr_name},
    "guest": {"id": guest.pw_uid, "name": guest.pw_name},
    "other": {"id": other.pw_uid, "name": other.pw_name},
    "extraGroup": {"id": extra_group.gr_gid, "name": extra_group.gr_name},
}
data = json.loads(subprocess.check_output([sys.argv[1], "--model", json.dumps(accounts)]))
with Server() as s:
    for args, model in data["cli"]:
        same(args, s.cli(*args), model)
    a, b = s.control(), s.control("b")
    bname = b.send("display-message -p '#{client_name}'")[1][0]
    for cmd, model in data["control"]:
        same(cmd, a.send(cmd.replace("CONTROL_B", bname)), model)
    assert a.send("lock-session -t b ; display-message -p '#{session_name}'") == ("ok", [])
    same("lock-session command list", a.read(), data["chain"])
    assert a.send("set-hook -g after-lock-server 'display-message -p hooked'") == ("ok", [])
    assert a.send("lock-server") == ("ok", [])
    assert a.read() == ("ok", ["hooked"])
    assert data["hook"]
    for name in ("after-lock-client", "after-lock-session"):
        assert a.send("set-hook -g " + name + " 'display-message -p hooked'") == (
            "error", ["invalid option: " + name])

with Server() as s:
    clients = [s.control(), s.control("b", readonly=True)]
    for i, cmd, model in data["access"]:
        same(cmd, clients[i].send(cmd), model)
exercise_terminal(data["terminal"], data["timer"])
exercise_admission(data["admission"])
exercise_review(data["review"])
exercise_loss(data["loss"])
exercise_detach_order(data["detach_order"])
print(str(sum(len(data[key]) for key in ("cli", "control", "access", "terminal"))) +
      " command replies agreed, plus wakeup, timer, hook, ACL fallback, control recount, access loss sweep" +
      " and detach, access and session kill order observations")
"###

def replyJson (reply : Locks.Examples.Reply) : Json :=
  .arr #[toJson reply.1, toJson reply.2]

structure Account where
  id : Nat
  name : String
deriving FromJson

structure Accounts where
  owner : Account
  primary : Account
  guest : Account
  other : Account
  extraGroup : Account
deriving FromJson

def Accounts.given (accounts : Accounts) : Given :=
  let row := fun a : Account => (a.id, bytes a.name)
  let users := [(0, bytes "root"), row accounts.owner, row accounts.guest, row accounts.other]
  let groups := [row accounts.primary, row accounts.extraGroup]
  { Examples.given with
    aclUserByName := Examples.byName users
    aclGroupByName := Examples.byName groups
    aclUserById := fun id => users.lookup id
    aclGroupById := fun id => groups.lookup id }

def start (accounts : Accounts) : State :=
  let clients := Examples.start.clients.map fun c =>
    { c with uid := accounts.owner.id, peerGid := some accounts.primary.id }
  initializeAcl { Examples.start with clients } accounts.owner.id

def foreignClient (accounts : Accounts) : Client :=
  { Examples.foreignClient with uid := accounts.guest.id, peerGid := some accounts.primary.id }

def flag (c : Client) : String := if Clients.clientHas c "read-only" then "1" else "0"

def text (raw : Bytes) : String := String.fromUTF8! ⟨raw.toArray⟩

def invoke (g : Given) (st : State) (i : Nat) (input : Input) : State × Locks.Examples.Reply :=
  match Locks.Examples.parse input with
  | .error err => (st, err)
  | .ok cmd =>
    let inv : Invocation := { client := some i }
    match run g st inv cmd with
    | none => (st, Locks.Examples.error "unhandled")
    | some result =>
      let step := result.step inv
      let reply := match step.status with
        | .ok => Locks.Examples.ok (step.lines.map text)
        | .error => (false, step.error.toList.map text)
        | .outside why => Locks.Examples.error ("outside " ++ text why)
      (step.state, reply)

def access (accounts : Accounts) : List Json :=
  let g := accounts.given
  let (_, rows) := Examples.accessCases.foldl (fun (st, rows) (i, action, _) =>
    match action with
    | .readOnly =>
      let reply := Locks.Examples.ok [((st.clients[i]?).map flag).getD "0"]
      (st, Json.arr #[toJson i, toJson action.source, replyJson reply] :: rows)
    | .command cmd =>
      let (input, source) := match cmd.argv with
        | [command, flags, operand] =>
          let name := if operand == Examples.owner then
              if flags.contains 'g' then accounts.primary.name else accounts.owner.name
            else if operand == "daemon" then accounts.guest.name
            else if operand == "nobody" then accounts.other.name
            else if operand == "root" && flags.contains 'g' then accounts.extraGroup.name
            else operand
          if name == operand then (cmd, cmd.source) else
            let source := (plain [command, flags]).source ++ " " ++ text (Parse.escape (bytes name))
            ({ cmd with argv := [command, flags, name] }, source)
        | _ => (cmd, cmd.source)
      let (next, reply) := invoke g st i input
      (next, Json.arr #[toJson i, toJson source, replyJson reply] :: rows)) (start accounts, [])
  rows.reverse

def admission (accounts : Accounts) : Json :=
  let st := start accounts
  let st := { st with accessList := put st.accessList (group accounts.primary.id) true }
  let peer := foreignClient accounts
  let guest := admit st peer
  let missing := admit st { peer with uid := 4294967295 }
  let owner := admit st { peer with uid := accounts.owner.id, peerGid := none }
  let cmd := (Locks.Examples.parse (plain ["server-access", "-l"])).toOption.getD default
  let argv := match authorize guest false [cmd] with
    | .ok _ => Locks.Examples.ok []
    | .error err => Locks.Examples.error (Locks.Examples.text err)
  let next := (invoke accounts.given { st with clients := [guest] } 0
    (plain ["server-access", "-dg", accounts.primary.name])).1
  let exit := Json.arr #[toJson ((next.clients[0]?).map Client.returnCode |>.getD 1),
    toJson ((exits next).map (Locks.Examples.text ∘ Prod.snd))]
  Json.mkObj [("missing_uid", replyJson (false, missing.accessExit.toList.map Locks.Examples.text)),
    ("owner", replyJson (Locks.Examples.ok [flag owner])),
    ("group", replyJson (Locks.Examples.ok [flag guest])), ("argv", replyJson argv), ("exit", exit)]

def review (accounts : Accounts) : Json :=
  let st := start accounts
  let peer := { foreignClient accounts with
    session := some 1
    flags := [bytes "read-only", bytes "ignore-size"] }
  let st := Clients.recount { st with clients := st.clients.take 1 ++ [peer] }
  let run := invoke accounts.given
  let guest := accounts.guest.name
  let fallback := fun readonly =>
    let matched := { st with accessList := put st.accessList (group accounts.primary.id) readonly }
    let listing := (run matched 1 (plain ["server-access", "-l"])).2
    let first := (run matched 0 (plain ["server-access", "-a", guest])).1
    let last := (run first 0 (plain ["server-access", "-d", guest])).1
    let readOnly := fun (s : State) => toJson ((s.clients[1]?.map flag).getD "0")
    let exit := last.clients[1]?.bind Client.accessExit
    Json.arr #[readOnly first, readOnly last, toJson exit.isNone, replyJson listing]
  let counts := do
    let allowed := { st with accessList := put st.accessList (user accounts.guest.id) false }
    let removed := (run allowed 0 (plain ["server-access", "-d", guest])).1
    let locked ← Locks.Examples.lockTerminal removed (plain ["lock-server"])
    let resized := Locks.withResize locked (Locks.resize Locks.Examples.given)
    let count := fun s => toString (((sessionById s 1).map Session.attached).getD 0)
    some [count removed, count resized.reply.change.state]
  Json.mkObj [("group_fallback", Json.arr #[fallback false, fallback true]), ("counts", toJson counts)]

def replyOf (reply : Exec.Reply) : Locks.Examples.Reply :=
  match reply with
  | .command result _ =>
    if result.status == .ok then (true, result.lines.map text)
    else (false, result.error.toList.map text)
  | .outside reason => Locks.Examples.error ("outside " ++ text reason)
  | _ => Locks.Examples.error "no reply"

def noticesFor (client : Nat) : Exec.Reply → List String
  | .command _ notices => notices.filterMap fun (i, line) => if i == client then some (text line) else none
  | _ => []

def asyncNoticesFor (client : Nat) (reply : Exec.Reply) : List String :=
  (noticesFor client reply).filter fun s =>
    !(s.startsWith "%begin " || s.startsWith "%end " || s.startsWith "%error ")

def lossBoot (accounts : Accounts) : Exec.Exe :=
  let params : Exec.Params := { serverUid := accounts.owner.id }
  let exe : Exec.Exe := { Exec.boot params with inputs := {} }
  let run := fun (exe : Exec.Exe) (argv : List String) (client : Option Nat) =>
    (Exec.step exe (.run client (argv.map bytes))).1
  let exe := ["a", "b", "empty"].foldl (fun exe name =>
    run exe ["new-session", "-d", "-s", name, "cat"] none) exe
  let exe := (Exec.step exe (.account false accounts.guest.id (bytes accounts.guest.name))).1
  let exe := (Exec.step exe (.account true accounts.primary.id (bytes accounts.primary.name))).1
  let exe := (Exec.step exe (.notes true)).1
  let exe := (Exec.step exe (.client (bytes "A") (some 0))).1
  let exe := run exe ["set-option", "-g", "automatic-rename", "off"] (some 0)
  run exe ["refresh-client", "-f", "no-output"] (some 0)

def loss (accounts : Accounts) : Json :=
  let run := fun (exe : Exec.Exe) (argv : List String) (client : Option Nat) =>
    Exec.step exe (.run client (argv.map bytes))
  let guestPeer : Exec.Peer := { uid := some accounts.guest.id, gid := some accounts.primary.id }
  let denyControl : Json := Id.run do
    let mut exe := lossBoot accounts
    exe := (run exe ["link-window", "-d", "-s", "b:0", "-t", "a:1"] (some 0)).1
    exe := (run exe ["set-option", "-g", "window-size", "smallest"] (some 0)).1
    exe := (run exe ["select-window", "-t", "a:1"] (some 0)).1
    exe := (run exe ["refresh-client", "-C", "90x28"] (some 0)).1
    exe := (run exe ["server-access", "-a", accounts.guest.name] (some 0)).1
    exe := (Exec.step exe (.client (bytes "B") (some 1) true guestPeer)).1
    exe := (run exe ["refresh-client", "-f", "no-output"] (some 1)).1
    exe := (run exe ["refresh-client", "-C", "60x20"] (some 1)).1
    exe := (run exe ["set-option", "-t", "b", "destroy-unattached", "on"] (some 0)).1
    exe := (run exe ["set-hook", "-t", "b", "client-detached",
      "set-option -gF @hook \"#{hook_client}:#{hook_session_name}:#{session_name}:#{window_width}x#{window_height}\" ; rename-window -t a:0 from_b_hook"] (some 0)).1
    exe := (run exe ["set-hook", "-t", "b", "client-closed",
      "set-option -gF @closed \"#{hook_client}:#{hook_session_name}\""] (some 0)).1
    let (exe', dropReply) := run exe ["server-access", "-d", accounts.guest.name] (some 0)
    exe := exe'
    let sessions := replyOf (run exe ["list-sessions", "-F", "#{session_name}"] (some 0)).2
    let hookVal := replyOf (run exe ["show-options", "-gv", "@hook"] (some 0)).2
    let closedVal := replyOf (run exe ["show-options", "-gv", "@closed"] (some 0)).2
    let sizeVal := replyOf (run exe ["display-message", "-p", "-t", "@1", "#{window_width}x#{window_height}"] (some 0)).2
    let bExits := (noticesFor 1 dropReply).filter (·.startsWith "%exit")
    return Json.mkObj [
      ("sessions", replyJson sessions),
      ("notices", toJson (asyncNoticesFor 0 dropReply)),
      ("exit", Json.arr #[toJson (0 : Nat), toJson bExits]),
      ("hook", replyJson hookVal),
      ("closed", replyJson closedVal),
      ("size", replyJson sizeVal)]
  let denyGroupLatest : Json := Id.run do
    let mut exe := lossBoot accounts
    exe := (run exe ["link-window", "-d", "-s", "b:0", "-t", "a:1"] (some 0)).1
    exe := (run exe ["set-option", "-g", "window-size", "latest"] (some 0)).1
    exe := (run exe ["select-window", "-t", "a:1"] (some 0)).1
    exe := (run exe ["refresh-client", "-C", "90x28"] (some 0)).1
    exe := (run exe ["new-session", "-d", "-s", "z", "cat"] (some 0)).1
    exe := (run exe ["server-access", "-ag", accounts.primary.name] (some 0)).1
    exe := (Exec.step exe (.client (bytes "B") (some 1) true guestPeer)).1
    exe := (run exe ["refresh-client", "-f", "no-output"] (some 1)).1
    exe := (run exe ["refresh-client", "-C", "60x20"] (some 1)).1
    exe := (run exe ["set-hook", "-g", "client-active", "set-option -gF @active \"#{hook_client}\""] (some 0)).1
    exe := (run exe ["set-hook", "-t", "b", "client-detached",
      "set-option -gF @b_hook \"#{hook_client}:#{hook_session_name}:#{session_name}\""] (some 0)).1
    exe := (run exe ["set-hook", "-t", "z", "client-detached", "set-option -g @z_hook yes"] (some 0)).1
    let (exe', dropReply) := run exe ["server-access", "-dg", accounts.primary.name] (some 0)
    exe := exe'
    let bHook := replyOf (run exe ["show-options", "-gv", "@b_hook"] (some 0)).2
    let zHook := replyOf (run exe ["show-options", "-gv", "@z_hook"] (some 0)).2
    let activeVal := replyOf (run exe ["show-options", "-gv", "@active"] (some 0)).2
    let sizeVal := replyOf (run exe ["display-message", "-p", "-t", "@1", "#{window_width}x#{window_height}"] (some 0)).2
    return Json.mkObj [
      ("notices", toJson (asyncNoticesFor 0 dropReply)),
      ("b_hook", replyJson bHook),
      ("z_hook", replyJson zHook),
      ("active", replyJson activeVal),
      ("size", replyJson sizeVal)]
  let readonlyKeeps : Json := Id.run do
    let mut exe := lossBoot accounts
    exe := (run exe ["server-access", "-a", accounts.guest.name] (some 0)).1
    exe := (Exec.step exe (.client (bytes "B") (some 1) true guestPeer)).1
    exe := (run exe ["refresh-client", "-f", "no-output"] (some 1)).1
    exe := (run exe ["set-hook", "-t", "b", "client-detached", "set-option -g @hook yes"] (some 0)).1
    let (exe', roReply) := run exe ["server-access", "-r", accounts.guest.name] (some 0)
    exe := exe'
    let roVal := replyOf (Exec.step exe (.text (some 1) (bytes "display-message -p '#{client_readonly}'"))).2
    let hookVal := replyOf (run exe ["show-options", "-gv", "@hook"] (some 0)).2
    return Json.mkObj [
      ("alive", toJson (exe.full.state.clients.length == 2)),
      ("notices", toJson (asyncNoticesFor 0 roReply)),
      ("readonly", replyJson roVal),
      ("hook", replyJson hookVal)]
  let denyPty : Json := Id.run do
    let mut exe := lossBoot accounts
    exe := (run exe ["set-option", "-g", "status", "off"] (some 0)).1
    exe := (run exe ["link-window", "-d", "-s", "b:0", "-t", "a:1"] (some 0)).1
    exe := (run exe ["set-option", "-g", "window-size", "smallest"] (some 0)).1
    exe := (run exe ["select-window", "-t", "a:1"] (some 0)).1
    exe := (run exe ["refresh-client", "-C", "90x28"] (some 0)).1
    exe := (run exe ["new-session", "-d", "-s", "z", "cat"] (some 0)).1
    exe := (run exe ["server-access", "-a", accounts.guest.name] (some 0)).1
    exe := (Exec.step exe (.client (bytes "/dev/pts/9") (some 1) true { guestPeer with control := false })).1
    exe := (run exe ["set-hook", "-t", "b", "client-detached", "set-option -g @b_hook yes"] (some 0)).1
    exe := (run exe ["set-hook", "-t", "z", "client-detached",
      "set-option -gF @z_hook \"#{hook_client}:#{hook_session_name}\""] (some 0)).1
    let (exe', dropReply) := run exe ["server-access", "-d", accounts.guest.name] (some 0)
    exe := exe'
    let bHook := replyOf (run exe ["show-options", "-gv", "@b_hook"] (some 0)).2
    let zHook := replyOf (run exe ["show-options", "-gv", "@z_hook"] (some 0)).2
    let sizeVal := replyOf (run exe ["display-message", "-p", "-t", "@1", "#{window_width}x#{window_height}"] (some 0)).2
    return Json.mkObj [
      ("notices", toJson (asyncNoticesFor 0 dropReply)),
      ("b_hook", replyJson bHook),
      ("z_hook", replyJson zHook),
      ("size", replyJson sizeVal)]
  let guestToken := text (Parse.escape (bytes accounts.guest.name))
  let postCase := fun (shared : Bool) (wsize : Option String) (cmd : String) => Id.run do
    let mut exe := lossBoot accounts
    if shared then
      exe := (run exe ["link-window", "-d", "-s", "b:0", "-t", "a:1"] (some 0)).1
      if let some mode := wsize then
        exe := (run exe ["set-option", "-g", "window-size", mode] (some 0)).1
      exe := (run exe ["select-window", "-t", "a:1"] (some 0)).1
      exe := (run exe ["refresh-client", "-C", "90x28"] (some 0)).1
    exe := (run exe ["server-access", "-a", accounts.guest.name] (some 0)).1
    exe := (Exec.step exe (.client (bytes "B") (some 1) true guestPeer)).1
    exe := (run exe ["refresh-client", "-f", "no-output"] (some 1)).1
    if shared then
      exe := (run exe ["refresh-client", "-C", "60x20"] (some 1)).1
    let (_, reply) := Exec.step exe (.text (some 0) (bytes cmd))
    return Json.mkObj [
      ("a", toJson (asyncNoticesFor 0 reply)),
      ("b", toJson (noticesFor 1 reply)),
      ("status", toJson (0 : Nat))]
  let postMarkQuiet : Json := Json.mkObj [
    ("commands", postCase false none
      ("rename-window -t a:0 before_deny ; server-access -d " ++ guestToken ++
       " ; new-window -d -t a cat ; rename-window -t a:0 after_deny ; rename-window -t b:0 on_b ; set-buffer -b foo hi")),
    ("resize_before", postCase true (some "largest")
      ("refresh-client -C 100x30 ; server-access -d " ++ guestToken)),
    ("resize_after", postCase true (some "largest")
      ("server-access -d " ++ guestToken ++ " ; refresh-client -C 100x30")),
    ("deferred_resize", postCase true (some "smallest")
      ("set-option -g window-size largest ; server-access -d " ++ guestToken)),
    ("display_message", postCase false none
      ("server-access -d " ++ guestToken ++ " ; display-message -c B hello_after"))]
  let recountCase := fun (usePty : Bool) (bsess : Nat) (pre : List (List String)) (cmd : String) => Id.run do
    let mut exe := lossBoot accounts
    exe := (run exe ["server-access", "-a", accounts.guest.name] (some 0)).1
    let peer := if usePty then { guestPeer with control := false } else guestPeer
    exe := (Exec.step exe (.client (bytes "B") (some bsess) true peer)).1
    if !usePty then
      exe := (run exe ["refresh-client", "-f", "no-output"] (some 1)).1
    for argv in pre do
      exe := (run exe argv (some 0)).1
    let (exe', reply) := Exec.step exe (.text (some 0) (bytes cmd))
    let sessions := replyOf (run exe' ["list-sessions", "-F", "#{session_name}"] (some 0)).2
    return Json.mkObj [
      ("sessions", replyJson sessions),
      ("notices", toJson (asyncNoticesFor 0 reply))]
  let recountOrder : Json := Json.mkObj [
    ("ctrl_recount_hook", recountCase false 1
      [["set-hook", "-g", "session-closed", "rename-window -t a:0 from_closed"]]
      ("server-access -d " ++ guestToken ++ " ; set-option -t b destroy-unattached on")),
    ("ctrl_other_only", recountCase false 0
      [["set-option", "-t", "empty", "destroy-unattached", "on"]]
      ("server-access -d " ++ guestToken)),
    ("pty_quiet", recountCase true 1
      [["set-option", "-t", "b", "destroy-unattached", "on"]]
      ("server-access -d " ++ guestToken ++ " ; display-message -p x")),
    ("pty_recount", recountCase true 1 []
      ("server-access -d " ++ guestToken ++ " ; set-option -t b destroy-unattached on"))]
  Json.mkObj [
    ("deny_control", denyControl),
    ("deny_group_latest", denyGroupLatest),
    ("readonly_keeps", readonlyKeeps),
    ("deny_pty", denyPty),
    ("post_mark_quiet", postMarkQuiet),
    ("recount_order", recountOrder)]

def detachOrder (accounts : Accounts) : Json :=
  let run := fun (exe : Exec.Exe) (argv : List String) (client : Option Nat) =>
    Exec.step exe (.run client (argv.map bytes))
  let guestToken := text (Parse.escape (bytes accounts.guest.name))
  let detachCase := fun (pty sweep : Bool) (steps : List String) => Id.run do
    let name := if pty then "/dev/pts/9" else "B"
    let mut exe := lossBoot accounts
    if pty then
      exe := (run exe ["set-option", "-g", "status", "off"] (some 0)).1
    exe := (run exe ["link-window", "-d", "-s", "b:0", "-t", "a:1"] (some 0)).1
    exe := (run exe ["set-option", "-g", "window-size", "smallest"] (some 0)).1
    exe := (run exe ["select-window", "-t", "a:1"] (some 0)).1
    exe := (run exe ["refresh-client", "-C", "90x28"] (some 0)).1
    exe := (run exe ["server-access", "-a", accounts.guest.name] (some 0)).1
    exe := (Exec.step exe (.client (bytes name) (some 1) true
      { uid := some accounts.guest.id, gid := some accounts.primary.id, control := !pty })).1
    if !pty then
      exe := (run exe ["refresh-client", "-f", "no-output"] (some 1)).1
      exe := (run exe ["refresh-client", "-C", "60x20"] (some 1)).1
    if sweep then
      exe := (run exe ["set-option", "-t", "b", "destroy-unattached", "on"] (some 0)).1
    exe := (run exe ["set-hook", "-g", "client-detached",
      "set-option -gF @det \"#{hook_client}:#{hook_session_name}:#{session_name}:#{window_width}x#{window_height}\""] (some 0)).1
    exe := (run exe ["set-hook", "-g", "client-closed",
      "set-option -gF @closed \"#{hook_client}:#{hook_session_name}\""] (some 0)).1
    let command := fun (step : String) =>
      if step == "access" then "server-access -d " ++ guestToken
      else if step == "detach" then "detach-client -t " ++ name
      else if step == "detachp" then "detach-client -P -t " ++ name
      else if step == "detachps" then "detach-client -P -s b"
      else if step == "detachpa" then "detach-client -P -a"
      else if step == "kill" then "kill-session -t b"
      else if step == "rename" then "rename-session -t b c"
      else "unlink-window -t b:0"
    let cmd := " ; ".intercalate (steps.map command)
    let (exe', reply) := Exec.step exe (.text (some 0) (bytes cmd))
    if let .outside reason := reply then
      return Json.mkObj [("outside", toJson (text reason))]
    exe := exe'
    let exits : List (Nat × Nat × Bytes) := match reply with
      | .command result _ => result.accessExits.filter fun (i, _, _) => i == 1
      | _ => []
    let b := if pty then
        exits.map fun (_, _, message) => "[" ++ (if message.isEmpty then "exited" else text message) ++ "]"
      else noticesFor 1 reply
    let status : Nat := if pty then (exits.head?.map fun (_, code, _) => code).getD 0 else 0
    let observe := fun (argv : List String) => replyJson (replyOf (run exe argv (some 0)).2)
    return Json.mkObj [
      ("reply", replyJson (replyOf reply)),
      ("a", toJson (asyncNoticesFor 0 reply)),
      ("b", toJson b),
      ("status", toJson status),
      ("det", observe ["show-options", "-gv", "@det"]),
      ("closed", observe ["show-options", "-gv", "@closed"]),
      ("sessions", observe ["list-sessions", "-F", "#{session_name}"]),
      ("size", observe ["display-message", "-p", "-t", "@1", "#{window_width}x#{window_height}"])]
  let orders : List (List String × Bool) := [(["access", "detach"], true), (["detach", "access"], true),
    (["kill"], false), (["access", "kill"], false), (["kill", "access"], false), (["detach", "kill"], false),
    (["kill", "detach"], false), (["access", "detach", "kill"], false), (["access", "kill", "detach"], false),
    (["detach", "access", "kill"], false), (["detach", "kill", "access"], false),
    (["kill", "access", "detach"], false), (["kill", "detach", "access"], false), (["unlink"], false),
    (["access", "unlink"], false), (["unlink", "access"], false), (["detach", "unlink"], false),
    (["detach", "unlink", "access"], false), (["detach", "rename"], false),
    (["detachp"], true), (["detachps"], false), (["detachpa"], false),
    (["detachp", "access"], true), (["access", "detachp"], false), (["detach", "detachp"], false)]
  let cases := [false, true].flatMap fun pty => orders.flatMap fun (steps, swept) =>
    (if swept then [false, true] else [false]).map fun sweep => (pty, sweep, steps)
  Json.mkObj (cases.map fun (pty, sweep, steps) =>
    ((if pty then "pty_" else "control_") ++ "_".intercalate steps ++ (if sweep then "_sweep" else ""),
      detachCase pty sweep steps))

def input (accounts : Accounts) : Json :=
  let controls := Locks.Examples.controlCases.map fun (cmd, _) =>
    Json.arr #[toJson cmd.source, replyJson (Locks.Examples.invoke (Locks.Examples.scene
      [Locks.Examples.a, Locks.Examples.b]) (some 0) cmd)]
  let cli := Locks.Examples.cliCases.map fun (args, _) =>
    Json.arr #[toJson args, replyJson (Locks.Examples.invoke (Locks.Examples.scene []) none
      (plain args))]
  let terminalCommands : List (Input × String) :=
    [(plain ["lock-session", "-t", "b"], "sleep 3"), (plain ["lockc", "-t", "pts/42:"], "sleep 3"),
      (plain ["lock-client", "-t", "/dev/pts/42"], ""), (plain ["lock-server"], "sleep 3"),
      (plain ["lock-server"], "sleep 3 #" ++ String.ofList (List.replicate (Locks.capacity - 10) 'x')),
      (plain ["lock-server"], "sleep 3 #" ++ String.ofList (List.replicate (Locks.capacity - 9) 'x'))]
  let terminal := terminalCommands.map fun (cmd, configured) =>
    let result := Locks.Examples.terminalCounts (Locks.Examples.terminalScene (bytes configured)) cmd
    let (reply, locked, awake) := result.getD (Locks.Examples.error "missing model step", [], [])
    Json.arr #[toJson cmd.source, toJson configured, replyJson reply, toJson (locked[1]?.getD 0),
      toJson (awake[1]?.getD 0)]
  let timerSetup := Sessions.putOption (Locks.Examples.terminalScene (bytes "sleep 3"))
    (.session 1) "lock-after-time" (.number 1)
  let armed := (Locks.activity Locks.Examples.given timerSetup 1 10).state
  let locked := (Locks.expire Locks.Examples.given armed 1 11).reply.change.state
  let awake := (Locks.unlock Locks.Examples.given locked 2 12 true).reply.change.state
  let hook := (Locks.Examples.lockTerminal (Locks.Examples.scene) (plain ["lock-server"])).any
    (fun out => out.reply.events.contains (bytes "after-lock-server"))
  let st := Locks.Examples.scene
  let chain := do
    let locked ← Locks.Examples.lockTerminal st (plain ["lock-session", "-t", "b"])
    let next := locked.reply.change.state
    let inv : Invocation := { client := some 0, current := locked.reply.current.getD {} }
    let target ← (Sessions.resolve Locks.Examples.given next inv none .session).toOption
    let s ← target.session.bind (sessionById next)
    some (Locks.Examples.ok [Locks.Examples.text s.name])
  Json.mkObj [("cli", toJson cli), ("control", toJson controls), ("access", toJson (access accounts)),
    ("terminal", toJson terminal), ("chain", replyJson (chain.getD (Locks.Examples.error "no context"))), ("timer", toJson
      [(sessionById locked 1).map Session.attached |>.getD 0,
       (sessionById awake 1).map Session.attached |>.getD 0]), ("hook", toJson hook),
    ("admission", admission accounts), ("review", review accounts), ("loss", loss accounts),
    ("detach_order", detachOrder accounts)]

def printModel (raw : String) : IO Unit := do
  let accounts ← IO.ofExcept (Json.parse raw >>= fromJson?)
  IO.println (input accounts).compress

def main : IO Unit := do
  let result ← IO.Process.output {
    cmd := "python3"
    args := #["-c", script, (← IO.appPath).toString] }
  if result.exitCode != 0 then throw (IO.userError (result.stdout ++ result.stderr))
  IO.print result.stdout

end Tmuxspec.Server.Access.Replay
