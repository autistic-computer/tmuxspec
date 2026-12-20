#!/usr/bin/env python3
import argparse
import json
import os
import pathlib
import select
import shutil
import subprocess
import sys
import tempfile
import uuid

OPT_FMT_SUFFIX = (
    "#{n:option_name}:#{option_name}:"
    "#{option_has_array_key}:#{n:option_array_key}:#{option_array_key}:"
    "#{option_has_value}:#{option_is_array}:#{option_is_string}:"
    "#{option_is_hook}:#{option_is_user}:"
    "#{n:option_value}:#{option_value}"
)

MON_FMT_SUFFIX = (
    "#{n:option_name}:#{option_name}:"
    "#{n:hook_monitor_target}:#{hook_monitor_target}:"
    "#{n:hook_monitor_format}:#{hook_monitor_format}"
)

ENV_LOOP = (
    "#{n:environ_name}:#{environ_name}:"
    "#{environ_hidden}:#{environ_removed}:"
    "#{n:environ_value}:#{environ_value}|"
)

SESS_FMT = (
    "S:#{session_id}:"
    "#{n:session_name}:#{session_name}:"
    "#{session_grouped}:"
    "#{n:session_group}:#{session_group}:"
    "#{session_group_size}:"
    "#{n:session_path}:#{session_path}:"
    "#{active_window_index}:"
    "#{n:session_stack}:#{session_stack}:"
    "#{session_attached}:"
    "#{session_windows}:"
    "#{session_activity_flag}:"
    "#{session_bell_flag}:"
    "#{session_silence_flag}:"
    "#{session_marked}:"
    "#{n:session_alerts}:#{session_alerts}:"
    "#{n:session_group_list}:#{session_group_list}:"
    "#{V|s:" + ENV_LOOP + "}"
)

WIN_FMT = (
    "W:#{session_id}:#{window_index}:#{window_id}:"
    "#{n:window_name}:#{window_name}:"
    "#{window_width}:#{window_height}:"
    "#{window_manual_width}:#{window_manual_height}:"
    "#{window_active}:#{window_last_flag}:#{window_stack_index}:"
    "#{window_marked_flag}:"
    "#{window_activity_flag}:#{window_bell_flag}:#{window_silence_flag}:"
    "#{window_zoomed_flag}:"
    "#{window_linked}:#{window_linked_sessions}:"
    "#{window_modal_pane}:"
    "#{n:window_raw_flags}:#{window_raw_flags}:"
    "#{n:window_layout}:#{window_layout}:"
    "#{n:window_visible_layout}:#{window_visible_layout}"
)

PANE_FMT = (
    "P:#{session_id}:#{window_index}:#{window_id}:#{pane_id}:"
    "#{pane_index}:"
    "#{pane_left}:#{pane_top}:#{pane_right}:#{pane_bottom}:"
    "#{pane_width}:#{pane_height}:"
    "#{pane_unzoomed_width}:#{pane_unzoomed_height}:"
    "#{pane_z}:"
    "#{pane_active}:#{pane_last}:#{pane_marked}:"
    "#{pane_floating_flag}:#{pane_modal_flag}:#{pane_zoomed_flag}:"
    "#{pane_input_off}:#{pane_synchronized}:"
    "#{pane_in_mode}:#{n:pane_mode}:#{pane_mode}:"
    "#{pane_pipe}:"
    "#{pane_dead}:#{pane_dead_status}:"
    "#{n:pane_dead_signal}:#{pane_dead_signal}:"
    "#{pane_pid}:"
    "#{n:pane_flags}:#{pane_flags}:"
    "#{n:pane_title}:#{pane_title}:"
    "#{n:pane_start_command}:#{pane_start_command}:"
    "#{n:pane_start_command_list}:#{pane_start_command_list}:"
    "#{n:pane_start_path}:#{pane_start_path}"
)

CLIENT_FMT = (
    "C:#{n:client_name}:#{client_name}:"
    "#{n:client_tty}:#{client_tty}:"
    "#{session_id}:"
    "#{n:client_session}:#{client_session}:"
    "#{n:client_last_session}:#{client_last_session}:"
    "#{n:client_key_table}:#{client_key_table}:"
    "#{client_readonly}:#{client_control_mode}:#{client_utf8}:#{client_prefix}:"
    "#{client_width}:#{client_height}:"
    "#{n:client_flags}:#{client_flags}"
)

BUF_FMT = "B:#{n:buffer_name}:#{buffer_name}:#{buffer_size}"

KEY_FMT = (
    "K:#{n:key_table}:#{key_table}:"
    "#{n:key_string}:#{key_string}:"
    "#{key_repeat}:"
    "#{n:key_note}:#{key_note}:"
    "#{n:key_command}:#{key_command}"
)


def encode_bytes(data):
    out = []
    for ch in data.decode("utf-8", "surrogateescape"):
        code = ord(ch)
        if 0xDC80 <= code <= 0xDCFF:
            out.append(f"\\x{code - 0xDC00:02x}")
        else:
            out.append(ch)
    return "".join(out)


def decode_arg(item):
    if isinstance(item, dict) and "hex" in item:
        return bytes.fromhex(item["hex"])
    return str(item).encode("utf-8")


def escape_semi_bytes(raw):
    if raw.endswith(b";"):
        return raw[:-1] + b"\\;"
    return raw


def parse_layout_pane_stack(layout_text):
    if not layout_text:
        return None
    try:
        doc = json.loads(layout_text)
    except ValueError:
        return None
    root = doc.get("L")
    if not isinstance(root, dict):
        return None
    active = []
    lasts = []

    def walk(node):
        if node.get("t") == "p":
            pid = node.get("I")
            if node.get("a"):
                active.append(pid)
            elif "l" in node:
                lasts.append((int(node["l"]), pid))
        else:
            for child in node.get("c", []):
                walk(child)

    walk(root)
    lasts.sort(key=lambda pair: pair[0])
    return active + [pid for _, pid in lasts]


def setup_mentions_exit_empty(setup):
    for cmd in setup:
        argv = cmd["argv"] if isinstance(cmd, dict) else cmd
        for arg in argv:
            if isinstance(arg, str) and arg.startswith("exit-e"):
                return True
    return False


class Stream:
    def __init__(self, data):
        self.data = data
        self.pos = 0
        self.end = len(data)

    def eof(self):
        return self.pos >= self.end

    def read_until(self, sep):
        idx = self.data.find(sep, self.pos)
        if idx == -1:
            raise ValueError(f"missing separator {sep!r} at {self.pos}")
        chunk = self.data[self.pos:idx]
        self.pos = idx + len(sep)
        return chunk

    def read_int(self, sep=b":"):
        return int(self.read_until(sep).decode("ascii"))

    def read_opt_int(self, sep=b":"):
        raw = self.read_until(sep)
        return int(raw.decode("ascii")) if raw else None

    def read_bool(self, sep=b":"):
        return self.read_until(sep) == b"1"

    def read_bytes(self):
        n = self.read_int(b":")
        end = self.pos + n
        if end > self.end:
            raise ValueError(f"truncated field of length {n} at {self.pos}")
        chunk = self.data[self.pos:end]
        self.pos = end
        return chunk

    def read_str(self):
        return encode_bytes(self.read_bytes())

    def expect(self, token):
        if not self.data.startswith(token, self.pos):
            raise ValueError(
                f"expected {token!r} at {self.pos}, got {self.data[self.pos:self.pos + 32]!r}"
            )
        self.pos += len(token)

    def read_lbytes(self, after=b":"):
        val = self.read_bytes()
        if after:
            self.expect(after)
        return val

    def read_lstr(self, after=b":"):
        return encode_bytes(self.read_lbytes(after))


def parse_env_tail(st):
    entries = []
    while not st.eof() and not st.data.startswith(b"\n", st.pos):
        name = st.read_lstr(b":")
        hidden = st.read_bool(b":")
        removed = st.read_bool(b":")
        val = st.read_lstr(b"|")
        entries.append({
            "name": name,
            "value": None if removed else val,
            "hidden": hidden,
            "removed": removed,
        })
    st.expect(b"\n")
    return entries


def parse_option_record(st):
    scope_id = st.read_until(b":").decode("ascii")
    name = st.read_lstr(b":")
    has_key = st.read_bool(b":")
    arr_key = st.read_lstr(b":")
    has_val = st.read_bool(b":")
    is_arr = st.read_bool(b":")
    _is_str = st.read_bool(b":")
    is_hook = st.read_bool(b":")
    is_user = st.read_bool(b":")
    val = st.read_lstr(b"\n")
    item = {"name": name}
    if has_key:
        item["key"] = arr_key
    if has_val:
        item["value"] = val
    elif is_arr:
        item["empty_array"] = True
    if is_hook:
        item["hook"] = True
    if is_user:
        item["user"] = True
    return scope_id, item


def parse_monitor_record(st):
    scope_id = st.read_until(b":").decode("ascii")
    name = st.read_lstr(b":")
    target = st.read_lstr(b":")
    fmt = st.read_lstr(b"\n")
    return scope_id, {"name": name, "target": target, "format": fmt}


def parse_v1_control_output(raw):
    out = {}
    in_block = False
    bid = None
    for line in raw.splitlines():
        if not in_block:
            if line.startswith(b"%begin "):
                parts = line.split(b" ")
                if len(parts) >= 4:
                    bid = b" ".join(parts[1:4])
                    in_block = True
            continue
        if line == b"%end " + bid or line == b"%error " + bid:
            break
        parts = line.decode("ascii", "replace").split(" ")
        if len(parts) >= 3 and parts[0].startswith("@"):
            out[parts[0]] = (parts[1], parts[2])
    return out


class ServerObserver:
    def __init__(self, binary, work_dir, attach=None, timeout=30):
        self.binary = binary
        self.work_dir = work_dir
        self.home_dir = os.path.join(work_dir, "home")
        self.tmp_dir = os.path.join(work_dir, "tmp")
        os.makedirs(self.home_dir, exist_ok=True)
        os.makedirs(self.tmp_dir, exist_ok=True)
        self.sock_name = f"so-{os.getpid()}-{uuid.uuid4().hex[:8]}"
        self.attach = attach
        self.timeout = timeout
        self.ctrl = None
        self.ctrl_buf = bytearray()
        self.env = {
            "HOME": self.home_dir,
            "TMUX_TMPDIR": self.tmp_dir,
            "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
            "LANG": "C.UTF-8",
            "LC_ALL": "C.UTF-8",
            "TERM": "xterm-256color",
            "SHELL": "/bin/sh",
        }

    def run_raw(self, argv, extra_flags=(), stdin_bytes=None):
        cmd = [
            self.binary.encode("utf-8"),
            b"-u",
            *[f.encode("utf-8") if isinstance(f, str) else f for f in extra_flags],
            b"-L",
            self.sock_name.encode("utf-8"),
            b"-f",
            b"/dev/null",
            *[a if isinstance(a, bytes) else str(a).encode("utf-8") for a in argv],
        ]
        if stdin_bytes is None:
            return subprocess.run(
                cmd,
                capture_output=True,
                stdin=subprocess.DEVNULL,
                env=self.env,
                timeout=self.timeout,
            )
        return subprocess.run(
            cmd,
            capture_output=True,
            input=stdin_bytes,
            env=self.env,
            timeout=self.timeout,
        )

    def run_cli(self, argv, stdin_bytes=None):
        return self.run_raw(argv, extra_flags=(b"-N",), stdin_bytes=stdin_bytes)

    def alive(self):
        try:
            proc = self.run_cli(["show-options", "-sv", "exit-empty"])
            return proc.returncode == 0
        except (OSError, subprocess.TimeoutExpired):
            return False

    def readline_ctrl(self, timeout=15):
        if self.ctrl is None or self.ctrl.stdout is None:
            return None
        fd = self.ctrl.stdout.fileno()
        while True:
            idx = self.ctrl_buf.find(b"\n")
            if idx != -1:
                raw = bytes(self.ctrl_buf[:idx])
                del self.ctrl_buf[: idx + 1]
                return raw
            ready, _, _ = select.select([fd], [], [], timeout)
            if not ready:
                raise TimeoutError("control client read timeout")
            chunk = os.read(fd, 4096)
            if not chunk:
                if self.ctrl_buf:
                    raw = bytes(self.ctrl_buf)
                    self.ctrl_buf.clear()
                    return raw
                return None
            self.ctrl_buf.extend(chunk)

    def close_ctrl(self):
        self.ctrl_buf.clear()
        if self.ctrl is None:
            return
        proc = self.ctrl
        self.ctrl = None
        try:
            if proc.stdin is not None and not proc.stdin.closed:
                try:
                    proc.stdin.close()
                except OSError:
                    pass
            try:
                proc.wait(timeout=5)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=5)
        except OSError:
            pass

    def attach_ctrl(self, target):
        self.ctrl_buf.clear()
        self.ctrl = subprocess.Popen(
            [
                self.binary,
                "-u",
                "-N",
                "-L",
                self.sock_name,
                "-f",
                "/dev/null",
                "-C",
                "attach-session",
                "-t",
                target,
                "-f",
                "no-output,ignore-size,new-layouts",
            ],
            env=self.env,
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=0,
        )
        bid = None
        lines = []
        while True:
            line = self.readline_ctrl()
            if line is None:
                self.close_ctrl()
                raise RuntimeError(f"control client exited during attach: {lines!r}")
            if bid is None:
                if line.startswith(b"%begin "):
                    parts = line.split(b" ")
                    if len(parts) >= 4 and parts[3] == b"0":
                        bid = b" ".join(parts[1:4])
                continue
            if line == b"%end " + bid:
                return
            if line == b"%error " + bid:
                self.close_ctrl()
                raise RuntimeError(f"failed to attach control client: {lines!r}")
            lines.append(line)

    def start(self, setup):
        proc = self.run_raw(["start-server", ";", "set-option", "-s", "exit-empty", "off"])
        if proc.returncode != 0:
            msg = encode_bytes(proc.stderr or proc.stdout).strip()
            raise RuntimeError(f"failed to start tmux server: {msg}")
        for item in setup:
            argv, stdin_bytes = unpack_step(item)
            res = self.run_cli(argv, stdin_bytes=stdin_bytes)
            if res.returncode != 0:
                msg = encode_bytes(res.stderr or res.stdout).strip()
                raise RuntimeError(f"setup command {argv!r} failed ({res.returncode}): {msg}")
        if not setup_mentions_exit_empty(setup):
            sess = self.run_cli(["list-sessions", "-F", "#{session_id}"])
            if sess.returncode == 0 and sess.stdout.strip():
                self.run_cli(["set-option", "-su", "exit-empty"])
        if self.attach:
            self.attach_ctrl(self.attach)

    def stop(self):
        self.close_ctrl()
        try:
            self.run_cli(["kill-server"])
        except (OSError, subprocess.TimeoutExpired):
            pass

    def dump_state(self):
        batch1 = [
            "display-message", "-p",
            "M:#{next_session_id}:#{n:buffer_name}:#{buffer_name}",
            ";",
            "display-message", "-p",
            "EG:#{V|g:" + ENV_LOOP + "}",
            ";",
            "show-options", "-sH", "-F", "OS::" + OPT_FMT_SUFFIX,
            ";",
            "show-options", "-gH", "-F", "OGS::" + OPT_FMT_SUFFIX,
            ";",
            "show-options", "-gwH", "-F", "OGW::" + OPT_FMT_SUFFIX,
            ";",
            "show-hooks", "-gB", "-F", "MGS::" + MON_FMT_SUFFIX,
            ";",
            "show-hooks", "-gwB", "-F", "MGW::" + MON_FMT_SUFFIX,
            ";",
            "list-buffers", "-O", "creation", "-F", BUF_FMT,
            ";",
            "list-keys", "-F", KEY_FMT,
            ";",
            "list-sessions", "-O", "index", "-F", SESS_FMT,
            ";",
            "list-sessions", "-O", "activity", "-F", "SA:#{session_id}",
            ";",
            "list-sessions", "-O", "creation", "-F", "SC:#{session_id}",
        ]
        p1 = self.run_cli(batch1)
        if p1.returncode != 0 and not self.alive():
            return None

        next_session_id = None
        top_auto_buffer = None
        global_env = []
        opts_server = []
        opts_gs = []
        opts_gw = []
        mon_gs = []
        mon_gw = []
        buf_meta = []
        key_tables = {}
        sessions_raw = []
        sess_env = {}
        sessions_by_activity = []
        sessions_by_creation = []

        st = Stream(p1.stdout)
        while not st.eof():
            tag = st.read_until(b":")
            if tag == b"M":
                next_session_id = st.read_until(b":").decode("ascii")
                top_name = st.read_lstr(b"\n")
                top_auto_buffer = top_name if top_name else None
            elif tag == b"EG":
                global_env = parse_env_tail(st)
            elif tag == b"OS":
                _, item = parse_option_record(st)
                opts_server.append(item)
            elif tag == b"OGS":
                _, item = parse_option_record(st)
                opts_gs.append(item)
            elif tag == b"OGW":
                _, item = parse_option_record(st)
                opts_gw.append(item)
            elif tag == b"MGS":
                _, item = parse_monitor_record(st)
                mon_gs.append(item)
            elif tag == b"MGW":
                _, item = parse_monitor_record(st)
                mon_gw.append(item)
            elif tag == b"B":
                raw_name = st.read_lbytes(b":")
                size = st.read_int(b"\n")
                buf_meta.append((raw_name, encode_bytes(raw_name), size))
            elif tag == b"K":
                ktable = st.read_lstr(b":")
                kstr = st.read_lstr(b":")
                krep = st.read_bool(b":")
                knote = st.read_lstr(b":")
                kcmd = st.read_lstr(b"\n")
                key_tables.setdefault(ktable, []).append({
                    "key": kstr,
                    "repeat": krep,
                    "note": knote if knote else None,
                    "command": kcmd,
                })
            elif tag == b"S":
                sid = st.read_until(b":").decode("ascii")
                sname = st.read_lstr(b":")
                grouped = st.read_bool(b":")
                group_raw = st.read_lstr(b":")
                group_size = st.read_opt_int(b":") or 0
                spath = st.read_lstr(b":")
                cur_win = st.read_int(b":")
                stack_raw = st.read_lstr(b":")
                stack = [int(x) for x in stack_raw.split(",") if x]
                attached = st.read_int(b":")
                win_count = st.read_int(b":")
                act_f = st.read_bool(b":")
                bell_f = st.read_bool(b":")
                sil_f = st.read_bool(b":")
                s_marked = st.read_bool(b":")
                alerts = st.read_lstr(b":")
                group_list = st.read_lstr(b":")
                senv = parse_env_tail(st)
                sess_env[sid] = senv
                sessions_raw.append({
                    "id": sid,
                    "name": sname,
                    "group": group_raw if grouped else None,
                    "group_size": group_size if grouped else 0,
                    "group_list": group_list if grouped else None,
                    "path": spath,
                    "current_window": cur_win,
                    "last_window": stack[1] if len(stack) > 1 else None,
                    "window_stack": stack,
                    "flags": {
                        "activity": act_f,
                        "bell": bell_f,
                        "silence": sil_f,
                        "marked": s_marked,
                        "alerts": alerts,
                    },
                    "attached": attached,
                    "windows_count": win_count,
                    "winlinks": [],
                })
            elif tag == b"SA":
                sessions_by_activity.append(st.read_until(b"\n").decode("ascii"))
            elif tag == b"SC":
                sessions_by_creation.append(st.read_until(b"\n").decode("ascii"))
            else:
                raise ValueError(f"unexpected tag in batch1: {tag!r}")

        buffers = []
        for raw_name, name_str, size in buf_meta:
            pb = self.run_cli([b"show-buffer", b"-b", escape_semi_bytes(raw_name)])
            if pb.returncode != 0 and not self.alive():
                return None
            buffers.append({
                "name": name_str,
                "size": size,
                "data": encode_bytes(pb.stdout),
                "top_automatic": name_str == top_auto_buffer,
            })

        windows_map = {}
        winlinks_by_sid = {}
        clients = []
        clients_by_activity = []
        marked_info = None
        opts_sessions = {}
        opts_windows = {}
        opts_panes = {}
        mon_sessions = {}
        mon_windows = {}
        mon_panes = {}

        if sessions_raw:
            batch2 = [
                "list-windows", "-a", "-F", WIN_FMT,
                ";",
                "list-panes", "-a", "-F", PANE_FMT,
                ";",
                "list-clients", "-O", "name", "-F", CLIENT_FMT,
                ";",
                "list-clients", "-O", "activity", "-F", "CA:#{n:client_name}:#{client_name}",
            ]
            p2 = self.run_cli(batch2)
            if p2.returncode != 0 and not self.alive():
                return None

            p_v1 = self.run_raw(
                ["list-windows", "-a", "-F", "#{window_id} #{window_layout} #{window_visible_layout}"],
                extra_flags=(b"-N", b"-C"),
            )
            if p_v1.returncode != 0 and not self.alive():
                return None
            v1_map = parse_v1_control_output(p_v1.stdout)

            winlink_marked = {}
            sess_marked = {s["id"]: s["flags"]["marked"] for s in sessions_raw}
            seen_pane_wids = set()
            panes_by_wid = {}

            st2 = Stream(p2.stdout)
            while not st2.eof():
                tag = st2.read_until(b":")
                if tag == b"W":
                    sid = st2.read_until(b":").decode("ascii")
                    widx = st2.read_int(b":")
                    wid = st2.read_until(b":").decode("ascii")
                    wname = st2.read_lstr(b":")
                    ww = st2.read_int(b":")
                    wh = st2.read_int(b":")
                    mw = st2.read_opt_int(b":")
                    mh = st2.read_opt_int(b":")
                    wact = st2.read_bool(b":")
                    wlast = st2.read_bool(b":")
                    wsidx = st2.read_int(b":")
                    wmark = st2.read_bool(b":")
                    wactf = st2.read_bool(b":")
                    wbellf = st2.read_bool(b":")
                    wsilf = st2.read_bool(b":")
                    wzoom = st2.read_bool(b":")
                    wlinked = st2.read_bool(b":")
                    wlsess = st2.read_int(b":")
                    wmodal_raw = st2.read_until(b":").decode("ascii")
                    wflags = st2.read_lstr(b":")
                    layout_v2 = st2.read_lstr(b":")
                    vis_layout_v2 = st2.read_lstr(b"\n")

                    winlink_marked[(sid, widx)] = wmark
                    winlinks_by_sid.setdefault(sid, []).append({
                        "index": widx,
                        "window": wid,
                        "active": wact,
                        "last": wlast,
                        "stack_index": wsidx,
                        "marked": wmark,
                        "flags": wflags,
                        "activity_flag": wactf,
                        "bell_flag": wbellf,
                        "silence_flag": wsilf,
                    })
                    if wid not in windows_map:
                        v1_pair = v1_map.get(wid, (None, None))
                        windows_map[wid] = {
                            "id": wid,
                            "name": wname,
                            "width": ww,
                            "height": wh,
                            "manual_width": mw,
                            "manual_height": mh,
                            "zoomed": wzoom,
                            "linked": wlinked,
                            "linked_sessions": wlsess,
                            "modal_pane": wmodal_raw or None,
                            "layout_v1": v1_pair[0],
                            "visible_layout_v1": v1_pair[1],
                            "layout_v2": layout_v2,
                            "visible_layout_v2": vis_layout_v2,
                            "active_pane": None,
                            "last_pane": None,
                            "pane_stack": parse_layout_pane_stack(layout_v2),
                            "panes_by_activity": [],
                            "panes": [],
                        }
                elif tag == b"P":
                    sid = st2.read_until(b":").decode("ascii")
                    widx = st2.read_int(b":")
                    wid = st2.read_until(b":").decode("ascii")
                    pid = st2.read_until(b":").decode("ascii")
                    pidx = st2.read_int(b":")
                    pleft = st2.read_int(b":")
                    ptop = st2.read_int(b":")
                    pright = st2.read_int(b":")
                    pbot = st2.read_int(b":")
                    pw = st2.read_int(b":")
                    ph = st2.read_int(b":")
                    puw = st2.read_opt_int(b":")
                    puh = st2.read_opt_int(b":")
                    pz = st2.read_int(b":")
                    pact = st2.read_bool(b":")
                    plast = st2.read_bool(b":")
                    pmark = st2.read_bool(b":")
                    pfloat = st2.read_bool(b":")
                    pmodal = st2.read_bool(b":")
                    pzoom = st2.read_bool(b":")
                    pinoff = st2.read_bool(b":")
                    psync = st2.read_bool(b":")
                    pinmode = st2.read_int(b":")
                    pmode = st2.read_lstr(b":")
                    ppipe = st2.read_bool(b":")
                    pdead = st2.read_bool(b":")
                    pdeadst = st2.read_opt_int(b":")
                    pdeadsig = st2.read_lstr(b":")
                    ppid_raw = st2.read_until(b":")
                    pflags = st2.read_lstr(b":")
                    ptitle = st2.read_lstr(b":")
                    pstartcmd = st2.read_lstr(b":")
                    pstartlist = st2.read_lstr(b":")
                    pstartpath = st2.read_lstr(b"\n")

                    if pmark and sess_marked.get(sid) and winlink_marked.get((sid, widx)):
                        marked_info = {
                            "session": sid,
                            "window": wid,
                            "index": widx,
                            "pane": pid,
                        }
                    key = (sid, widx)
                    if wid not in seen_pane_wids:
                        seen_pane_wids.add(wid)
                        panes_by_wid[wid] = (key, [])
                    first_key, plist = panes_by_wid[wid]
                    if key == first_key:
                        plist.append({
                            "id": pid,
                            "index": pidx,
                            "left": pleft,
                            "top": ptop,
                            "right": pright,
                            "bottom": pbot,
                            "width": pw,
                            "height": ph,
                            "unzoomed_width": puw,
                            "unzoomed_height": puh,
                            "z": pz,
                            "title": ptitle,
                            "flags": pflags,
                            "active": pact,
                            "last": plast,
                            "marked": pmark,
                            "floating": pfloat,
                            "modal": pmodal,
                            "zoomed": pzoom,
                            "input_off": pinoff,
                            "synchronized": psync,
                            "in_mode": pinmode,
                            "mode": pmode or None,
                            "pipe": ppipe,
                            "start_command": pstartcmd,
                            "start_command_list": pstartlist,
                            "start_path": pstartpath,
                            "dead": pdead,
                            "dead_status": pdeadst,
                            "dead_signal": pdeadsig or None,
                            "empty": (not pdead) and (ppid_raw == b""),
                        })
                elif tag == b"C":
                    cname = st2.read_lstr(b":")
                    ctty = st2.read_lstr(b":")
                    csid = st2.read_until(b":").decode("ascii")
                    csess = st2.read_lstr(b":")
                    clast = st2.read_lstr(b":")
                    cktab = st2.read_lstr(b":")
                    cro = st2.read_bool(b":")
                    cctrl = st2.read_bool(b":")
                    cutf8 = st2.read_bool(b":")
                    cpref = st2.read_bool(b":")
                    cw = st2.read_opt_int(b":")
                    ch = st2.read_opt_int(b":")
                    cflags = st2.read_lstr(b"\n")
                    clients.append({
                        "name": cname,
                        "tty": ctty or None,
                        "session": csid or None,
                        "session_name": csess or None,
                        "last_session": clast or None,
                        "key_table": cktab,
                        "readonly": cro,
                        "control_mode": cctrl,
                        "utf8": cutf8,
                        "prefix": cpref,
                        "width": cw,
                        "height": ch,
                        "flags": cflags,
                    })
                elif tag == b"CA":
                    clients_by_activity.append(st2.read_lstr(b"\n"))
                else:
                    raise ValueError(f"unexpected tag in batch2: {tag!r}")

            for wid, (_, plist) in panes_by_wid.items():
                wobj = windows_map[wid]
                wobj["panes"] = plist
                wobj["active_pane"] = next((p["id"] for p in plist if p["active"]), None)
                wobj["last_pane"] = next((p["id"] for p in plist if p["last"]), None)

            sorted_wids = sorted(windows_map.keys(), key=lambda x: int(x[1:]))
            all_pids = []
            for wid in sorted_wids:
                for p in windows_map[wid]["panes"]:
                    all_pids.append(p["id"])
            all_pids.sort(key=lambda x: int(x[1:]))

            batch3 = []
            for s in sessions_raw:
                sid = s["id"]
                opts_sessions[sid] = []
                if batch3:
                    batch3.append(";")
                batch3.extend(["show-options", "-H", "-t", sid, "-F", f"OSE:{sid}:" + OPT_FMT_SUFFIX])
                batch3.extend([";", "show-hooks", "-B", "-t", sid, "-F", f"MSE:{sid}:" + MON_FMT_SUFFIX])
            for wid in sorted_wids:
                opts_windows[wid] = []
                batch3.extend([";", "show-options", "-wH", "-t", wid, "-F", f"OWI:{wid}:" + OPT_FMT_SUFFIX])
                batch3.extend([";", "show-hooks", "-wB", "-t", wid, "-F", f"MWI:{wid}:" + MON_FMT_SUFFIX])
                batch3.extend([";", "list-panes", "-t", wid, "-O", "activity", "-F", f"PA:{wid}:#{{pane_id}}"])
            for pid in all_pids:
                opts_panes[pid] = []
                batch3.extend([";", "show-options", "-pH", "-t", pid, "-F", f"OPA:{pid}:" + OPT_FMT_SUFFIX])
                batch3.extend([";", "show-hooks", "-pB", "-t", pid, "-F", f"MPA:{pid}:" + MON_FMT_SUFFIX])

            if batch3:
                p3 = self.run_cli(batch3)
                if p3.returncode != 0 and not self.alive():
                    return None
                st3 = Stream(p3.stdout)
                while not st3.eof():
                    tag = st3.read_until(b":")
                    if tag == b"OSE":
                        sid, item = parse_option_record(st3)
                        opts_sessions.setdefault(sid, []).append(item)
                    elif tag == b"OWI":
                        wid, item = parse_option_record(st3)
                        opts_windows.setdefault(wid, []).append(item)
                    elif tag == b"OPA":
                        pid, item = parse_option_record(st3)
                        opts_panes.setdefault(pid, []).append(item)
                    elif tag == b"MSE":
                        sid, item = parse_monitor_record(st3)
                        mon_sessions.setdefault(sid, []).append(item)
                    elif tag == b"MWI":
                        wid, item = parse_monitor_record(st3)
                        mon_windows.setdefault(wid, []).append(item)
                    elif tag == b"MPA":
                        pid, item = parse_monitor_record(st3)
                        mon_panes.setdefault(pid, []).append(item)
                    elif tag == b"PA":
                        wid = st3.read_until(b":").decode("ascii")
                        pid = st3.read_until(b"\n").decode("ascii")
                        if wid in windows_map:
                            windows_map[wid]["panes_by_activity"].append(pid)
                    else:
                        raise ValueError(f"unexpected tag in batch3: {tag!r}")

            for s in sessions_raw:
                s["winlinks"] = winlinks_by_sid.get(s["id"], [])

        windows_list = [windows_map[wid] for wid in sorted(windows_map.keys(), key=lambda x: int(x[1:]))]

        return {
            "next_session_id": next_session_id,
            "marked": marked_info,
            "sessions_by_activity": sessions_by_activity,
            "sessions_by_creation": sessions_by_creation,
            "sessions": sessions_raw,
            "windows": windows_list,
            "options": {
                "server": opts_server,
                "global_session": opts_gs,
                "global_window": opts_gw,
                "sessions": opts_sessions,
                "windows": opts_windows,
                "panes": opts_panes,
                "monitors": {
                    "global_session": mon_gs,
                    "global_window": mon_gw,
                    "sessions": mon_sessions,
                    "windows": mon_windows,
                    "panes": mon_panes,
                },
            },
            "environ": {
                "global": global_env,
                "sessions": sess_env,
            },
            "buffers": buffers,
            "key_tables": key_tables,
            "clients": clients,
            "clients_by_activity": clients_by_activity,
        }


def unpack_step(item):
    if isinstance(item, dict):
        argv = [decode_arg(x) for x in item["argv"]]
        if "stdin_hex" in item:
            stdin_bytes = bytes.fromhex(item["stdin_hex"])
        elif "stdin" in item:
            stdin_bytes = str(item["stdin"]).encode("utf-8")
        else:
            stdin_bytes = None
        return argv, stdin_bytes
    return [decode_arg(x) for x in item], None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("--attach", default=None)
    parser.add_argument("input_file")
    args = parser.parse_args()

    if args.input_file == "-":
        spec = json.load(sys.stdin)
    else:
        spec = json.loads(pathlib.Path(args.input_file).read_text(encoding="utf-8"))

    setup = spec.get("setup", [])
    steps = spec.get("steps", [])
    attach = args.attach if args.attach is not None else spec.get("attach")

    with tempfile.TemporaryDirectory(prefix="tmux-so-") as work_dir:
        obs = ServerObserver(args.tmux, work_dir, attach=attach)
        try:
            obs.start(setup)
            for step in steps:
                argv, stdin_bytes = unpack_step(step)
                try:
                    proc = obs.run_cli(argv, stdin_bytes=stdin_bytes)
                    exit_code = proc.returncode
                    out_str = encode_bytes(proc.stdout)
                    err_str = encode_bytes(proc.stderr)
                except subprocess.TimeoutExpired as exc:
                    exit_code = -1
                    out_str = encode_bytes(exc.stdout or b"")
                    err_str = encode_bytes(exc.stderr or b"") + "timeout\n"
                if not obs.alive():
                    print(json.dumps({"server_gone": True}), flush=True)
                    break
                state = obs.dump_state()
                if state is None:
                    print(json.dumps({"server_gone": True}), flush=True)
                    break
                record = {
                    "exit": exit_code,
                    "stdout": out_str,
                    "stderr": err_str,
                    "state": state,
                }
                print(json.dumps(record, ensure_ascii=False), flush=True)
        finally:
            obs.stop()


if __name__ == "__main__":
    main()
