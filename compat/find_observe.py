#!/usr/bin/env python3
import argparse
import json
import os
import pathlib
import re
import select
import shutil
import subprocess
import sys
import tempfile

DROPPED_ENV = {
    "TMUX",
    "TMUX_PANE",
    "ZZ_SOCKET",
    "ZZ_SESSION",
    "ZZ_PANE",
    "POSIXLY_CORRECT",
}
SECRET_ENV = re.compile(r"TOKEN|SECRET|PASSWORD|API_KEY|CREDENTIAL")
SEP = "\t"
SEP_B = b"\t"


def escape_semi_setup(value):
    if value != ";" and value.endswith(";"):
        return value[:-1] + "\\;"
    return value


def escape_semi_arg(value):
    if value.endswith(";"):
        return value[:-1] + "\\;"
    return value


def tmux_quote_bytes(raw):
    out = [b'"']
    for b in raw:
        if 0x20 <= b <= 0x7D and b not in (0x22, 0x24, 0x5C):
            out.append(bytes((b,)))
        else:
            out.append(f"\\{b:03o}".encode("ascii"))
    out.append(b'"')
    return b"".join(out)


def tmux_quote(value):
    return tmux_quote_bytes(value.encode("utf-8")).decode("ascii")


def parse_layout_pane_stack(layout_text):
    if not layout_text:
        return None
    if isinstance(layout_text, bytes):
        layout_text = layout_text.decode("utf-8", "replace")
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


def structural_snapshot(state):
    return {
        "current": state["current"],
        "marked": state["marked"],
        "sessions_by_activity": state["sessions_by_activity"],
        "sessions": [
            {
                "id": s["id"],
                "name": s["name"],
                "attached": s["attached"],
                "current_window": s["current_window"],
                "last_window": s["last_window"],
                "window_stack": s["window_stack"],
                "marked": s["marked"],
                "base_index": s["base_index"],
                "windows": s["windows"],
            }
            for s in state["sessions"]
        ],
        "clients": [
            {
                "name": c["name"],
                "tty": c["tty"],
                "session": c["session"],
                "session_name": c["session_name"],
                "last_session": c["last_session"],
                "flags": c["flags"],
            }
            for c in state["clients"]
        ],
    }


class Observer:
    def __init__(self, binary, sock_dir, setup, current, batch_setup=False):
        self.binary = binary
        self.sock_dir = sock_dir
        self.setup = setup
        self.current = current
        self.batch_setup = batch_setup
        self.env = {
            k: v
            for k, v in os.environ.items()
            if k not in DROPPED_ENV
            and not SECRET_ENV.search(k)
            and "\n" not in k
            and "\n" not in v
        }
        self.socket = None
        self.ctrl = None
        self.ctrl_buf = bytearray()
        self.gen = 0

    def run_raw(self, *args):
        return subprocess.run(
            [self.binary, "-u", "-S", self.socket, "-f", "/dev/null", *args],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            env=self.env,
            timeout=30,
        )

    def run_cli(self, *args):
        return subprocess.run(
            [self.binary, "-u", "-N", "-S", self.socket, "-f", "/dev/null", *args],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            env=self.env,
            timeout=30,
        )

    def alive(self):
        if self.socket is None:
            return False
        try:
            proc = self.run_cli("show-options", "-sv", "exit-empty")
            return proc.returncode == 0
        except (OSError, subprocess.TimeoutExpired):
            return False

    def close_ctrl(self):
        self.ctrl_buf.clear()
        if self.ctrl is None:
            return
        proc = self.ctrl
        self.ctrl = None
        try:
            if proc.stdin is not None and not proc.stdin.closed:
                try:
                    proc.stdin.write(b"\n")
                    proc.stdin.flush()
                except OSError:
                    pass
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

    def stop(self):
        self.close_ctrl()
        if self.socket is None:
            return
        sock = self.socket
        try:
            subprocess.run(
                [self.binary, "-u", "-N", "-S", sock, "kill-server"],
                capture_output=True,
                stdin=subprocess.DEVNULL,
                env=self.env,
                timeout=30,
            )
        except (OSError, subprocess.TimeoutExpired):
            pass
        finally:
            self.socket = None
            try:
                os.unlink(sock)
            except OSError:
                pass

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

    def read_ctrl_block(self, expected_flag=b"1"):
        begin_id = None
        lines = []
        while True:
            line = self.readline_ctrl()
            if line is None:
                return ("gone", lines)
            if begin_id is None:
                if line.startswith(b"%exit"):
                    return ("gone", [line])
                if line.startswith(b"%begin "):
                    parts = line.split(b" ")
                    if len(parts) >= 4 and (expected_flag is None or parts[3] == expected_flag):
                        begin_id = b" ".join(parts[1:4])
                continue
            if line == b"%end " + begin_id:
                return ("ok", lines)
            if line == b"%error " + begin_id:
                return ("error", lines)
            lines.append(line)

    def send_ctrl_bytes(self, command_bytes):
        try:
            self.ctrl.stdin.write(command_bytes + b"\n")
            self.ctrl.stdin.flush()
        except OSError:
            return False
        return True

    def send_ctrl_line(self, command_line):
        return self.send_ctrl_bytes(command_line.encode("utf-8"))

    def resolve_current_session_id(self):
        if self.current.startswith("$"):
            return self.current
        proc = self.run_cli("list-sessions", "-F", f"#{{session_id}}{SEP}#{{session_name}}")
        if proc.returncode != 0:
            err = proc.stderr.decode("utf-8", "replace").strip()
            raise RuntimeError(f"failed to list sessions: {err}")
        for line in proc.stdout.decode("utf-8", "replace").splitlines():
            sid, name = line.split(SEP, 1)
            if name == self.current:
                return sid
        raise RuntimeError(f"current session not found: {self.current!r}")

    def run_setup_commands(self):
        if not self.setup:
            return
        if self.batch_setup:
            chunk = []
            count = 0
            for argv in self.setup:
                if chunk:
                    chunk.append(";")
                chunk.extend(escape_semi_arg(str(a)) for a in argv)
                count += 1
                if count >= 40:
                    done = self.run_cli(*chunk)
                    if done.returncode != 0:
                        msg = (done.stderr or done.stdout).decode("utf-8", "replace").strip()
                        raise RuntimeError(f"batched setup failed: {msg}")
                    chunk = []
                    count = 0
            if chunk:
                done = self.run_cli(*chunk)
                if done.returncode != 0:
                    msg = (done.stderr or done.stdout).decode("utf-8", "replace").strip()
                    raise RuntimeError(f"batched setup failed: {msg}")
            return
        for argv in self.setup:
            prepared = [escape_semi_setup(str(a)) for a in argv]
            done = self.run_cli(*prepared)
            if done.returncode != 0:
                msg = (done.stderr or done.stdout).decode("utf-8", "replace").strip()
                raise RuntimeError(f"setup failed for {argv!r}: {msg}")

    def start(self):
        self.gen += 1
        self.socket = os.path.join(self.sock_dir, f"s{self.gen}")
        proc = self.run_raw(
            "start-server",
            ";",
            "set-option",
            "-s",
            "exit-empty",
            "off",
            ";",
            "set-option",
            "-g",
            "default-command",
            "cat",
            ";",
            "set-option",
            "-g",
            "automatic-rename",
            "off",
        )
        if proc.returncode != 0:
            msg = (proc.stderr or proc.stdout).decode("utf-8", "replace").strip()
            raise RuntimeError(f"failed to start tmux server: {msg}")
        self.run_setup_commands()
        if self.current is not None and self.current != "":
            sid = self.resolve_current_session_id()
            self.ctrl_buf.clear()
            self.ctrl = subprocess.Popen(
                [
                    self.binary,
                    "-u",
                    "-N",
                    "-S",
                    self.socket,
                    "-f",
                    "/dev/null",
                    "-C",
                    "attach-session",
                    "-t",
                    sid,
                    "-f",
                    "no-output,ignore-size,new-layouts",
                ],
                env=self.env,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                bufsize=0,
            )
            status, lines = self.read_ctrl_block(expected_flag=b"0")
            if status != "ok":
                err_bytes = self.ctrl.stderr.read() if self.ctrl.stderr else b""
                err = b"\n".join(lines).decode("utf-8", "replace") or err_bytes.decode("utf-8", "replace").strip()
                self.close_ctrl()
                raise RuntimeError(f"failed to attach control client to {sid}: {err}")

    def rebuild(self):
        self.stop()
        self.start()

    def query_lines_bytes(self, cli_args, ctrl_bytes):
        if self.ctrl is not None:
            if not self.send_ctrl_bytes(ctrl_bytes):
                raise RuntimeError("control client disconnected during state read")
            status, lines = self.read_ctrl_block()
            if status != "ok":
                raise RuntimeError(f"state read failed ({status}): {lines!r}")
            return lines
        done = self.run_cli(*cli_args)
        if done.returncode != 0:
            err = done.stderr.decode("utf-8", "replace").strip()
            raise RuntimeError(f"state read failed: {err}")
        return done.stdout.splitlines()

    def query_lines(self, cli_args, ctrl_line):
        raw = self.query_lines_bytes(cli_args, ctrl_line.encode("utf-8"))
        return [line.decode("utf-8", "replace") for line in raw]

    def read_state(self):
        cur_fmt = SEP.join([
            "#{session_id}",
            "#{window_id}",
            "#{window_index}",
            "#{pane_id}",
            "#{client_name}",
        ])
        cur_lines = self.query_lines(
            ["display-message", "-p", cur_fmt],
            f"display-message -p {tmux_quote(cur_fmt)}",
        )
        cur_parts = cur_lines[0].split(SEP) if cur_lines else ["", "", "", "", ""]
        current_info = {
            "session": cur_parts[0] or None,
            "window": cur_parts[1] or None,
            "index": int(cur_parts[2]) if cur_parts[2] else None,
            "pane": cur_parts[3] or None,
            "client": cur_parts[4] or None,
        }

        sess_fmt = SEP.join([
            "#{session_id}",
            "#{session_name}",
            "#{session_attached}",
            "#{session_activity}",
            "#{session_created}",
            "#{session_last_attached}",
            "#{session_stack}",
            "#{session_marked}",
            "#{base-index}",
        ])
        sess_lines = self.query_lines(
            ["list-sessions", "-F", sess_fmt],
            f"list-sessions -F {tmux_quote(sess_fmt)}",
        )
        sess_act_lines = self.query_lines(
            ["list-sessions", "-O", "activity", "-F", "#{session_id}"],
            "list-sessions -O activity -F '#{session_id}'",
        )

        win_fmt = SEP.join([
            "#{session_id}",
            "#{window_index}",
            "#{window_id}",
            "#{window_name}",
            "#{window_width}",
            "#{window_height}",
            "#{window_active}",
            "#{window_last_flag}",
            "#{window_stack_index}",
            "#{window_linked}",
            "#{window_marked_flag}",
            "#{pane-base-index}",
            "#{pane-border-status}",
            "#{window_layout}",
        ])
        win_lines = self.query_lines(
            ["list-windows", "-a", "-F", win_fmt],
            f"list-windows -a -F {tmux_quote(win_fmt)}",
        )

        pane_fmt = SEP.join([
            "#{session_id}",
            "#{window_index}",
            "#{window_id}",
            "#{pane_index}",
            "#{pane_id}",
            "#{pane_left}",
            "#{pane_top}",
            "#{pane_right}",
            "#{pane_bottom}",
            "#{pane_width}",
            "#{pane_height}",
            "#{pane_floating_flag}",
            "#{pane_active}",
            "#{pane_last}",
            "#{pane_marked}",
            "#{pane_tty}",
            "#{pane_dead}",
        ])
        pane_lines = self.query_lines(
            ["list-panes", "-a", "-F", pane_fmt],
            f"list-panes -a -F {tmux_quote(pane_fmt)}",
        )

        cli_fmt = SEP.join([
            "#{client_name}",
            "#{client_tty}",
            "#{session_id}",
            "#{client_session}",
            "#{client_last_session}",
            "#{client_activity}",
            "#{client_created}",
            "#{client_flags}",
        ])
        cli_lines = self.query_lines(
            ["list-clients", "-O", "activity", "-F", cli_fmt],
            f"list-clients -O activity -F {tmux_quote(cli_fmt)}",
        )

        panes_by_winlink = {}
        window_ids = []
        seen_wids = set()
        for line in pane_lines:
            parts = line.split(SEP)
            sid = parts[0]
            widx = int(parts[1])
            wid = parts[2]
            if wid not in seen_wids:
                seen_wids.add(wid)
                window_ids.append(wid)
            pane_obj = {
                "index": int(parts[3]),
                "id": parts[4],
                "left": int(parts[5]),
                "top": int(parts[6]),
                "right": int(parts[7]),
                "bottom": int(parts[8]),
                "width": int(parts[9]),
                "height": int(parts[10]),
                "floating": parts[11] == "1",
                "active": parts[12] == "1",
                "last": parts[13] == "1",
                "marked": parts[14] == "1",
                "tty": parts[15],
                "dead": parts[16] == "1",
            }
            panes_by_winlink.setdefault((sid, widx), []).append(pane_obj)

        panes_activity_by_wid = {}
        for wid in window_ids:
            p_act = self.query_lines(
                ["list-panes", "-t", wid, "-O", "activity", "-F", "#{pane_id}"],
                f"list-panes -t {tmux_quote(wid)} -O activity -F '#{{pane_id}}'",
            )
            panes_activity_by_wid[wid] = p_act

        windows_by_sid = {}
        marked_info = None
        for line in win_lines:
            parts = line.split(SEP, 13)
            sid = parts[0]
            widx = int(parts[1])
            wid = parts[2]
            panes = panes_by_winlink.get((sid, widx), [])
            active_pane = next((p["id"] for p in panes if p["active"]), None)
            last_pane = next((p["id"] for p in panes if p["last"]), None)
            w_marked = parts[10] == "1"
            if w_marked:
                for p in panes:
                    if p["marked"]:
                        marked_info = {
                            "session": sid,
                            "window": wid,
                            "index": widx,
                            "pane": p["id"],
                        }
                        break
            win_obj = {
                "index": widx,
                "id": wid,
                "name": parts[3],
                "width": int(parts[4]),
                "height": int(parts[5]),
                "active": parts[6] == "1",
                "last": parts[7] == "1",
                "stack_index": int(parts[8]),
                "linked": parts[9] == "1",
                "marked": w_marked,
                "pane_base_index": int(parts[11]),
                "pane_border_status": parts[12],
                "active_pane": active_pane,
                "last_pane": last_pane,
                "pane_stack": parse_layout_pane_stack(parts[13]),
                "panes_by_activity": panes_activity_by_wid.get(wid, []),
                "panes": panes,
            }
            windows_by_sid.setdefault(sid, []).append(win_obj)

        sessions = []
        for line in sess_lines:
            parts = line.split(SEP)
            sid = parts[0]
            stack = [int(x) for x in parts[6].split(",") if x != ""]
            sessions.append({
                "id": sid,
                "name": parts[1],
                "attached": int(parts[2]),
                "activity": int(parts[3]) if parts[3] else None,
                "created": int(parts[4]) if parts[4] else None,
                "last_attached": int(parts[5]) if parts[5] else None,
                "current_window": stack[0] if stack else None,
                "last_window": stack[1] if len(stack) > 1 else None,
                "window_stack": stack,
                "marked": parts[7] == "1",
                "base_index": int(parts[8]),
                "windows": windows_by_sid.get(sid, []),
            })

        clients = []
        for line in cli_lines:
            parts = line.split(SEP)
            clients.append({
                "name": parts[0],
                "tty": parts[1],
                "session": parts[2] or None,
                "session_name": parts[3] or None,
                "last_session": parts[4] or None,
                "activity": int(parts[5]) if parts[5] else None,
                "created": int(parts[6]) if parts[6] else None,
                "flags": parts[7],
            })

        return {
            "current": current_info,
            "marked": marked_info,
            "sessions_by_activity": sess_act_lines,
            "sessions": sessions,
            "clients": clients,
        }

    def handle_ctrl_gone(self):
        self.close_ctrl()
        if not self.alive():
            self.rebuild()
            return {"ok": False, "server_gone": True}
        self.rebuild()
        return {"ok": False, "error": b"control client disconnected"}

    def ctrl_cmd(self, cmd_bytes):
        if not self.send_ctrl_bytes(cmd_bytes):
            return ("gone", [])
        try:
            return self.read_ctrl_block()
        except TimeoutError:
            return ("gone", [])

    def probe_ctrl_bytes(self, ptype, target_bytes):
        t_arg = b"" if target_bytes is None else b" -t " + tmux_quote_bytes(target_bytes)
        if ptype == "session":
            cmd = b"list-windows" + t_arg + b" -f '#{window_active}' -F '#{session_id}'"
            status, lines = self.ctrl_cmd(cmd)
            if status == "gone":
                return self.handle_ctrl_gone()
            if status == "error":
                return {"ok": False, "error": b"\n".join(lines)}
            sid = lines[0].decode("ascii") if lines else ""
            return {"ok": True, "session": sid or None}
        if ptype == "window":
            fmt = b"#{session_id}\t#{window_id}\t#{window_index}"
            cmd = b"list-panes" + t_arg + b" -f '#{pane_active}' -F " + tmux_quote_bytes(fmt)
            status, lines = self.ctrl_cmd(cmd)
            if status == "gone":
                return self.handle_ctrl_gone()
            if status == "error":
                return {"ok": False, "error": b"\n".join(lines)}
            parts = lines[0].decode("ascii").split(SEP) if lines else ["", "", ""]
            return {
                "ok": True,
                "session": parts[0] or None,
                "window": parts[1] or None,
                "index": int(parts[2]) if parts[2] else None,
            }
        if ptype == "pane":
            fmt = b"#{session_id}\t#{window_id}\t#{window_index}\t#{pane_id}"
            cmd = (
                b"resize-pane -M"
                + t_arg
                + b" ; display-message -p"
                + t_arg
                + b" "
                + tmux_quote_bytes(fmt)
            )
            if not self.send_ctrl_bytes(cmd):
                return self.handle_ctrl_gone()
            try:
                status1, lines1 = self.read_ctrl_block()
            except TimeoutError:
                return self.handle_ctrl_gone()
            if status1 == "gone":
                return self.handle_ctrl_gone()
            if status1 == "error":
                return {"ok": False, "error": b"\n".join(lines1)}
            try:
                status2, lines2 = self.read_ctrl_block()
            except TimeoutError:
                return self.handle_ctrl_gone()
            if status2 == "gone":
                return self.handle_ctrl_gone()
            if status2 == "error":
                return {"ok": False, "error": b"\n".join(lines2)}
            parts = lines2[0].decode("ascii").split(SEP) if lines2 else ["", "", "", ""]
            return {
                "ok": True,
                "session": parts[0] or None,
                "window": parts[1] or None,
                "index": int(parts[2]) if parts[2] else None,
                "pane": parts[3] or None,
            }
        raise ValueError(f"unknown probe type: {ptype!r}")

    def probe_canfail_bytes(self, target_bytes):
        t_arg = b"" if target_bytes is None else b" -t " + tmux_quote_bytes(target_bytes)
        fmt = b"#{session_id}\t#{window_id}\t#{window_index}\t#{pane_id}"
        cmd = b"display-message -p" + t_arg + b" " + tmux_quote_bytes(fmt)
        status, lines = self.ctrl_cmd(cmd)
        if status == "gone":
            return self.handle_ctrl_gone()
        if status == "error":
            return {"ok": False, "error": b"\n".join(lines)}
        reported_err = b"\n".join(lines[:-1]) if len(lines) > 1 else None
        raw_line = lines[-1] if lines else b"\t\t\t"
        parts = raw_line.decode("ascii").split(SEP)
        while len(parts) < 4:
            parts.append("")
        out = {
            "ok": True,
            "session": parts[0] or None,
            "window": parts[1] or None,
            "index": int(parts[2]) if parts[2] else None,
            "pane": parts[3] or None,
        }
        if reported_err is not None:
            out["reported_error"] = reported_err
        return out

    def probe_window_index_bytes(self, sentinel, existing_winlinks, target_bytes):
        s_arg = tmux_quote_bytes(sentinel.encode("ascii"))
        t_arg = b"" if target_bytes is None else b" -t " + tmux_quote_bytes(target_bytes)
        cmd = b"link-window -d -s " + s_arg + t_arg
        status, lines = self.ctrl_cmd(cmd)
        if status == "gone":
            return self.handle_ctrl_gone()
        if status == "error":
            err = b"\n".join(lines)
            if err.startswith(b"index in use: "):
                try:
                    idx = int(err[len(b"index in use: "):].decode("ascii"))
                    return {"ok": True, "outcome": "in_use", "index": idx}
                except ValueError:
                    pass
            if err.startswith(b"same index: "):
                try:
                    idx = int(err[len(b"same index: "):].decode("ascii"))
                    return {"ok": True, "outcome": "same_index", "index": idx}
                except ValueError:
                    pass
            return {"ok": False, "error": err}
        st_w, w_lines = self.ctrl_cmd(b"list-windows -a -F '#{session_id}\t#{window_index}'")
        if st_w != "ok":
            return self.handle_ctrl_gone()
        now_links = set()
        for line in w_lines:
            sid_s, idx_s = line.decode("ascii").split(SEP)
            now_links.add((sid_s, int(idx_s)))
        added = list(now_links - existing_winlinks)
        if len(added) != 1:
            self.rebuild()
            return {
                "ok": False,
                "rebuilt": True,
                "error": f"unexpected link diff: {added!r}".encode("utf-8"),
            }
        dst_s, new_idx = added[0]
        undo_target = tmux_quote_bytes(f"{dst_s}:{new_idx}".encode("ascii"))
        st_u, u_lines = self.ctrl_cmd(b"unlink-window -k -t " + undo_target)
        if st_u != "ok":
            self.rebuild()
            return {
                "ok": False,
                "rebuilt": True,
                "error": b"undo unlink failed: " + b"\n".join(u_lines),
            }
        return {"ok": True, "outcome": "linked", "session": dst_s, "index": new_idx}

    def probe_default_marked_bytes(self, valid_pane, candidate_panes, target_bytes):
        s_arg = b"" if target_bytes is None else b" -s " + tmux_quote_bytes(target_bytes)
        t_arg = tmux_quote_bytes(valid_pane.encode("ascii"))
        cmd = b"move-pane -M" + s_arg + b" -t " + t_arg
        status, lines = self.ctrl_cmd(cmd)
        if status == "gone":
            return self.handle_ctrl_gone()
        if status == "error":
            return {"ok": False, "error": b"\n".join(lines)}
        for cand in candidate_panes:
            c_arg = tmux_quote_bytes(cand.encode("ascii"))
            jcmd = b"join-pane -l bogus" + s_arg + b" -t " + c_arg
            jst, jlines = self.ctrl_cmd(jcmd)
            if jst == "gone":
                return self.handle_ctrl_gone()
            jerr = b"\n".join(jlines)
            if jst == "error" and jerr == b"source and target panes must be different":
                return {"ok": True, "pane": cand}
            if jst == "error" and jerr == b"size or position invalid tiled geometry invalid":
                continue
            return {
                "ok": False,
                "error": b"unexpected join-pane probe reply (" + jst.encode("ascii") + b"): " + jerr,
            }
        return {"ok": False, "error": b"no candidate pane matched default-marked source"}

    def probe_cli_bytes(self, ptype, target_bytes):
        if target_bytes is None:
            t_argv = []
        else:
            t_val = target_bytes[:-1] + b"\\;" if target_bytes.endswith(b";") else target_bytes
            t_argv = [b"-t", t_val]
        if ptype == "session":
            argv = [b"list-windows", *t_argv, b"-f", b"#{window_active}", b"-F", b"#{session_id}"]
        elif ptype == "window":
            fmt = b"#{session_id}\t#{window_id}\t#{window_index}"
            argv = [b"list-panes", *t_argv, b"-f", b"#{pane_active}", b"-F", fmt]
        elif ptype == "pane":
            fmt = b"#{session_id}\t#{window_id}\t#{window_index}\t#{pane_id}"
            argv = [b"resize-pane", b"-M", *t_argv, b";", b"display-message", b"-p", *t_argv, fmt]
        else:
            raise ValueError(f"unknown probe type: {ptype!r}")
        try:
            proc = self.run_cli(*argv)
        except (OSError, subprocess.TimeoutExpired) as exc:
            if not self.alive():
                self.rebuild()
                return {"ok": False, "server_gone": True}
            return {"ok": False, "error": str(exc).encode("utf-8")}
        if proc.returncode != 0:
            if not self.alive():
                self.rebuild()
                return {"ok": False, "server_gone": True}
            err = (proc.stderr or proc.stdout).rstrip(b"\n")
            return {"ok": False, "error": err}
        lines = proc.stdout.splitlines()
        line = lines[0].decode("ascii") if lines else ""
        if ptype == "session":
            return {"ok": True, "session": line or None}
        parts = line.split(SEP)
        if ptype == "window":
            return {
                "ok": True,
                "session": parts[0] or None,
                "window": parts[1] or None,
                "index": int(parts[2]) if len(parts) > 2 and parts[2] else None,
            }
        return {
            "ok": True,
            "session": parts[0] or None,
            "window": parts[1] or None,
            "index": int(parts[2]) if len(parts) > 2 and parts[2] else None,
            "pane": parts[3] or None,
        }

    def probe_bytes(self, ptype, target_bytes):
        if target_bytes is not None and b"\x00" in target_bytes:
            return {"ok": False, "error": b"embedded null byte"}
        if self.ctrl is not None:
            return self.probe_ctrl_bytes(ptype, target_bytes)
        return self.probe_cli_bytes(ptype, target_bytes)

    def probe(self, item):
        ptype = item["type"]
        target = item.get("target")
        raw = None if target is None else target.encode("utf-8")
        res = self.probe_bytes(ptype, raw)
        if "error" in res and isinstance(res["error"], bytes):
            res = dict(res)
            res["error"] = res["error"].decode("utf-8", "replace")
        return res


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("input_file")
    args = parser.parse_args()
    if args.input_file == "-":
        spec = json.load(sys.stdin)
    else:
        spec = json.loads(pathlib.Path(args.input_file).read_text(encoding="utf-8"))
    setup = spec.get("setup", [])
    current = spec.get("current")
    probes = spec.get("probes", [])
    with tempfile.TemporaryDirectory(prefix="tmux-fo-") as sock_dir:
        observer = Observer(args.tmux, sock_dir, setup, current)
        try:
            observer.start()
            state = observer.read_state()
            print(json.dumps(state, ensure_ascii=False), flush=True)
            for item in probes:
                result = observer.probe(item)
                print(json.dumps(result, ensure_ascii=False), flush=True)
        finally:
            observer.stop()


if __name__ == "__main__":
    main()
