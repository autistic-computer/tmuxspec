#!/usr/bin/env python3
import argparse
import json
import os
import pathlib
import pwd
import re
import select
import shutil
import subprocess
import sys
import tempfile
import time

DROPPED_ENV = {"TMUX", "TMUX_PANE", "ZZ_SOCKET", "ZZ_SESSION", "ZZ_PANE"}
SECRET_ENV = re.compile(r"TOKEN|SECRET|PASSWORD|API_KEY|CREDENTIAL")
BIND_TABLE = "parse_observe"
BIND_KEY = "F12"
COMBINED_LIMIT = 15800
FILE_NAME = b"-"


def escape_semi_bytes(value):
    if value.endswith(b";"):
        return value[:-1] + b"\\;"
    return value


def escape_semi(value):
    if value.endswith(";"):
        return value[:-1] + "\\;"
    return value


def strip_trailing_nl(data):
    return data.removesuffix(b"\n")


def decode_line(data):
    return strip_trailing_nl(data).decode("utf-8", "replace")


def parse_hidden_env_s(data):
    names = []
    i = 0
    n = len(data)
    while i < n:
        if data[i : i + 6] == b"unset ":
            end = data.index(b";\n", i + 6)
            names.append(data[i + 6 : end])
            i = end + 2
            continue
        eq = data.index(b'="', i)
        name = data[i:eq]
        i = eq + 2
        while i < n:
            b = data[i]
            if b == 92:
                i += 2
            elif b == 34:
                i += 1
                break
            else:
                i += 1
        suffix = b"; export " + name + b";\n"
        if data[i : i + len(suffix)] != suffix:
            raise ValueError(f"unexpected show-environment -ghs output at {i}")
        i += len(suffix)
        names.append(name)
    return names


def collect_passwd():
    try:
        home_dir = os.fsencode(pwd.getpwuid(os.getuid()).pw_dir)
    except KeyError:
        home_dir = None
    seen = set()
    user_homes = []
    for entry in pwd.getpwall():
        name = os.fsencode(entry.pw_name)
        if name in seen:
            continue
        seen.add(name)
        user_homes.append((name, os.fsencode(entry.pw_dir)))
    return home_dir, user_homes


class Observer:
    def __init__(self, binary, sock_dir, extra_env=None):
        self.binary = binary
        self.sock_dir = sock_dir
        self.env = {
            k: v
            for k, v in os.environ.items()
            if k not in DROPPED_ENV
            and not SECRET_ENV.search(k)
            and "\n" not in k
            and "\n" not in v
        }
        if extra_env:
            self.env.update(extra_env)
        self.socket = None
        self.base_env_raw = None
        self.base_hidden = []
        self.env_items = []
        self.aliases = []
        self.home_dir, self.user_homes = collect_passwd()
        self.file_name = FILE_NAME
        self.gen = 0
        self.ctrl_socket = None
        self.ctrl_proc = None
        self.ctrl_buf = bytearray()
        self.ctrl_base_env = None
        self.ctrl_gen = 0
        self.ctrl_seq = 0

    def start(self):
        self.gen += 1
        self.socket = os.path.join(self.sock_dir, f"s{self.gen}")
        proc = subprocess.run(
            [
                self.binary,
                "-u",
                "-S",
                self.socket,
                "-f",
                "/dev/null",
                "start-server",
                ";",
                "set-option",
                "-s",
                "exit-empty",
                "off",
            ],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            env=self.env,
            timeout=30,
        )
        if proc.returncode != 0:
            msg = decode_line(proc.stderr) or decode_line(proc.stdout)
            raise RuntimeError(f"failed to start tmux server: {msg}")
        self.env_items = self.read_env_items()
        self.aliases = self.read_aliases()
        self.base_env_raw = self.env_snapshot()
        self.base_hidden = self.read_hidden() or []

    def stop(self):
        self.stop_ctrl()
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
            self.base_env_raw = None
            try:
                os.unlink(sock)
            except OSError:
                pass

    def restart(self):
        self.stop_main()
        self.start()

    def stop_main(self):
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
            self.base_env_raw = None
            try:
                os.unlink(sock)
            except OSError:
                pass

    def run(self, *args, input_data=None):
        if input_data is None:
            return subprocess.run(
                [self.binary, "-u", "-N", "-S", self.socket, "-f", "/dev/null", *args],
                capture_output=True,
                stdin=subprocess.DEVNULL,
                env=self.env,
                timeout=30,
            )
        return subprocess.run(
            [self.binary, "-u", "-N", "-S", self.socket, "-f", "/dev/null", *args],
            capture_output=True,
            input=input_data,
            env=self.env,
            timeout=30,
        )

    def alive(self):
        try:
            proc = self.run("show-options", "-sv", "exit-empty")
            return proc.returncode == 0
        except (OSError, subprocess.TimeoutExpired):
            return False

    def read_env_items(self):
        items = []
        for flag in ("-g", "-gh"):
            proc = self.run("show-environment", flag)
            if proc.returncode != 0:
                continue
            for line in proc.stdout.split(b"\n"):
                if not line or b"=" not in line:
                    continue
                name, value = line.split(b"=", 1)
                items.append((name, value))
        return items

    def read_aliases(self):
        proc = self.run("show-options", "-sv", "command-alias")
        if proc.returncode != 0:
            return []
        return [line for line in proc.stdout.split(b"\n") if line]

    def read_hidden(self):
        try:
            proc = self.run("show-environment", "-ghs")
        except (OSError, subprocess.TimeoutExpired):
            return None
        if proc.returncode != 0:
            return None
        return parse_hidden_env_s(proc.stdout)

    def env_snapshot(self):
        proc = self.run(
            "show-environment",
            "-g",
            ";",
            "show-options",
            "-sv",
            "exit-empty",
            ";",
            "show-environment",
            "-gh",
        )
        return (proc.returncode, proc.stdout)

    def maybe_reset_env(self, data, hidden=None):
        if hidden is not None and hidden != self.base_hidden:
            self.restart()
            return
        if (
            b"=" in data
            or b"\\" in data
            or b"$" in data
            or b"~" in data
        ) and self.env_snapshot() != self.base_env_raw:
            self.restart()

    def run_ctrl(self, *args):
        return subprocess.run(
            [self.binary, "-u", "-N", "-S", self.ctrl_socket, "-f", "/dev/null", *args],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            env=self.env,
            timeout=30,
        )

    def ctrl_alive(self):
        if self.ctrl_socket is None:
            return False
        try:
            proc = self.run_ctrl("show-options", "-sv", "exit-empty")
            return proc.returncode == 0
        except (OSError, subprocess.TimeoutExpired):
            return False

    def ctrl_env_snapshot(self):
        proc = self.run_ctrl(
            "show-environment",
            "-g",
            ";",
            "show-options",
            "-sv",
            "exit-empty",
            ";",
            "show-environment",
            "-gh",
        )
        return (proc.returncode, proc.stdout)

    def ctrl_read_line(self, deadline):
        fd = self.ctrl_proc.stdout.fileno()
        while True:
            nl = self.ctrl_buf.find(b"\n")
            if nl != -1:
                line = bytes(self.ctrl_buf[:nl])
                del self.ctrl_buf[: nl + 1]
                return line
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return None
            ready, _, _ = select.select([fd], [], [], remaining)
            if not ready:
                return None
            chunk = os.read(fd, 65536)
            if not chunk:
                return None
            self.ctrl_buf.extend(chunk)

    def ctrl_read_block(self, deadline):
        while True:
            line = self.ctrl_read_line(deadline)
            if line is None or line == b"%exit" or line.startswith(b"%exit "):
                return None
            if line.startswith(b"%begin "):
                header = line[7:]
                end_line = b"%end " + header
                err_line = b"%error " + header
                lines = []
                while True:
                    body = self.ctrl_read_line(deadline)
                    if body is None:
                        return None
                    if body == end_line:
                        return {"kind": "end", "lines": lines}
                    if body == err_line:
                        return {"kind": "error", "lines": lines}
                    lines.append(body)

    def start_ctrl(self):
        self.stop_ctrl()
        self.ctrl_gen += 1
        self.ctrl_socket = os.path.join(self.sock_dir, f"c{self.ctrl_gen}")
        proc = subprocess.run(
            [
                self.binary,
                "-u",
                "-S",
                self.ctrl_socket,
                "-f",
                "/dev/null",
                "new-session",
                "-d",
                "-s",
                "c0",
                "--",
                "sleep",
                "3600",
                ";",
                "set-option",
                "-s",
                "exit-empty",
                "off",
            ],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            env=self.env,
            timeout=30,
        )
        if proc.returncode != 0:
            msg = decode_line(proc.stderr) or decode_line(proc.stdout)
            raise RuntimeError(f"failed to start control tmux server: {msg}")
        self.ctrl_base_env = self.ctrl_env_snapshot()
        self.ctrl_proc = subprocess.Popen(
            [
                self.binary,
                "-u",
                "-N",
                "-C",
                "-S",
                self.ctrl_socket,
                "-f",
                "/dev/null",
                "attach",
                "-t",
                "c0",
            ],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            env=self.env,
        )
        self.ctrl_buf = bytearray()
        self.ctrl_proc.stdin.write(b"display-message -p -- __CTRL_READY__\n")
        self.ctrl_proc.stdin.flush()
        deadline = time.monotonic() + 15.0
        while True:
            blk = self.ctrl_read_block(deadline)
            if blk is None:
                self.stop_ctrl()
                raise RuntimeError("control client failed to synchronize")
            if blk["kind"] == "end" and blk["lines"] == [b"__CTRL_READY__"]:
                return

    def stop_ctrl(self):
        proc = self.ctrl_proc
        self.ctrl_proc = None
        self.ctrl_buf = bytearray()
        if proc is not None:
            try:
                if proc.stdin:
                    proc.stdin.close()
            except OSError:
                pass
            try:
                proc.wait(timeout=2)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=2)
            for stream in (proc.stdout, proc.stderr):
                if stream:
                    try:
                        stream.close()
                    except OSError:
                        pass
        sock = self.ctrl_socket
        self.ctrl_socket = None
        self.ctrl_base_env = None
        if sock is not None:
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
            try:
                os.unlink(sock)
            except OSError:
                pass

    def restart_ctrl(self):
        self.stop_ctrl()
        self.start_ctrl()

    def maybe_reset_ctrl_env(self, data, hidden=None):
        if hidden is not None and hidden != self.base_hidden:
            self.restart_ctrl()
            return
        if (
            b"=" in data
            or b"\\" in data
            or b"$" in data
            or b"~" in data
        ) and self.ctrl_env_snapshot() != self.ctrl_base_env:
            self.restart_ctrl()

    def observe_control_string_bytes(self, data):
        if data.startswith(b"\x00") or b"\n" in data:
            return {"ok": False, "error": b"embedded null byte"}
        if self.ctrl_proc is None or self.ctrl_proc.poll() is not None:
            self.start_ctrl()
        self.ctrl_seq += 1
        mark1 = f"__TSM1_{self.ctrl_seq}__".encode("ascii")
        mark2 = f"__TSM2_{self.ctrl_seq}__".encode("ascii")
        payload = (
            b"display-message -p -- " + mark1 + b"\n"
            + data + b"\n"
            + b"show-environment -ghs\n"
            + b"show-messages\n"
            + b"display-message -p -- " + mark2 + b"\n"
        )
        try:
            self.ctrl_proc.stdin.write(payload)
            self.ctrl_proc.stdin.flush()
        except OSError as exc:
            gone = not self.ctrl_alive()
            self.restart_ctrl()
            if gone:
                return {"ok": False, "server_gone": True}
            return {"ok": False, "error": str(exc).encode("utf-8")}
        deadline = time.monotonic() + 15.0
        while True:
            blk = self.ctrl_read_block(deadline)
            if blk is None:
                gone = not self.ctrl_alive()
                self.restart_ctrl()
                if gone:
                    return {"ok": False, "server_gone": True}
                return {"ok": False, "error": b"control client disconnected"}
            if blk["kind"] == "end" and blk["lines"] == [mark1]:
                break
        blocks = []
        while True:
            blk = self.ctrl_read_block(deadline)
            if blk is None:
                gone = not self.ctrl_alive()
                self.restart_ctrl()
                if gone:
                    return {"ok": False, "server_gone": True}
                return {"ok": False, "error": b"control client disconnected"}
            if blk["kind"] == "end" and blk["lines"] == [mark2]:
                break
            blocks.append(blk)
        if len(blocks) < 2:
            self.restart_ctrl()
            return {"ok": False, "error": b"unexpected control response"}
        msgs_blk = blocks[-1]
        hid_blk = blocks[-2]
        data_blks = blocks[:-2]
        hidden_raw = b"".join(line + b"\n" for line in hid_blk["lines"])
        hidden = parse_hidden_env_s(hidden_raw)
        rev_cmds = []
        collecting = False
        mark1_suffix = b" command: display-message -p " + mark1
        for line in msgs_blk["lines"]:
            if not collecting:
                if line.endswith(b" command: show-environment -ghs"):
                    collecting = True
                continue
            if line.endswith(mark1_suffix):
                break
            if b" command: " in line:
                rev_cmds.append(line.split(b" command: ", 1)[1])
        cmds = list(reversed(rev_cmds))
        if (
            not cmds
            and len(data_blks) == 1
            and data_blks[0]["kind"] == "error"
            and data_blks[0]["lines"]
            and data_blks[0]["lines"][0].startswith(b"parse error: ")
        ):
            error = b"\n".join(data_blks[0]["lines"])[len(b"parse error: "):]
            self.maybe_reset_ctrl_env(data, hidden)
            return {"ok": False, "error": error}
        commands = b" ; ".join(cmds)
        self.maybe_reset_ctrl_env(data, hidden)
        return {"ok": True, "commands": commands, "hidden": hidden}

    def observe_string_bytes(self, data):
        if b"\x00" in data:
            return self.observe_control_string_bytes(data)
        esc = escape_semi_bytes(data)
        if len(esc) <= COMBINED_LIMIT:
            try:
                proc = self.run(
                    "set-option",
                    "-s",
                    "default-client-command",
                    esc,
                    ";",
                    "show-options",
                    "-sv",
                    "default-client-command",
                    ";",
                    "show-environment",
                    "-ghs",
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                if not self.alive():
                    self.restart()
                    return {"ok": False, "server_gone": True}
                return {"ok": False, "error": str(exc).encode("utf-8")}
            if proc.returncode != 0:
                if not self.alive():
                    self.restart()
                    return {"ok": False, "server_gone": True}
                error = strip_trailing_nl(proc.stderr or proc.stdout)
                self.maybe_reset_env(data)
                return {"ok": False, "error": error}
            commands, hidden_raw = proc.stdout.split(b"\n", 1)
            hidden = parse_hidden_env_s(hidden_raw)
            self.maybe_reset_env(data, hidden)
            return {"ok": True, "commands": commands, "hidden": hidden}
        try:
            proc = self.run("set-option", "-s", "default-client-command", esc)
        except (OSError, subprocess.TimeoutExpired) as exc:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            return {"ok": False, "error": str(exc).encode("utf-8")}
        if proc.returncode != 0:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            error = strip_trailing_nl(proc.stderr or proc.stdout)
            self.maybe_reset_env(data)
            return {"ok": False, "error": error}
        try:
            shown = self.run(
                "show-options",
                "-sv",
                "default-client-command",
                ";",
                "show-environment",
                "-ghs",
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            return {"ok": False, "error": str(exc).encode("utf-8")}
        if shown.returncode != 0:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            error = strip_trailing_nl(shown.stderr or shown.stdout)
            self.maybe_reset_env(data)
            return {"ok": False, "error": error}
        commands, hidden_raw = shown.stdout.split(b"\n", 1)
        hidden = parse_hidden_env_s(hidden_raw)
        self.maybe_reset_env(data, hidden)
        return {"ok": True, "commands": commands, "hidden": hidden}

    def observe_argv_bytes(self, argv):
        for item in argv:
            if b"\x00" in item:
                return {"ok": False, "error": b"embedded null byte"}
        if len(argv) == 0:
            payload = [b"\\;", b"\\;"]
        elif len(argv) == 1:
            payload = [escape_semi_bytes(argv[0]), b"\\;"]
        else:
            payload = [escape_semi_bytes(item) for item in argv]
        packed_len = sum(len(item) + 1 for item in payload)
        if len(payload) <= 970 and packed_len <= COMBINED_LIMIT:
            try:
                proc = self.run(
                    "bind-key",
                    "-T",
                    BIND_TABLE,
                    "--",
                    BIND_KEY,
                    *payload,
                    ";",
                    "list-keys",
                    "-T",
                    BIND_TABLE,
                    "-F",
                    "#{key_command}",
                    BIND_KEY,
                    ";",
                    "show-options",
                    "-sv",
                    "exit-empty",
                    ";",
                    "show-environment",
                    "-ghs",
                )
            except (OSError, subprocess.TimeoutExpired) as exc:
                if not self.alive():
                    self.restart()
                    return {"ok": False, "server_gone": True}
                return {"ok": False, "error": str(exc).encode("utf-8")}
            if proc.returncode != 0:
                if not self.alive():
                    self.restart()
                    return {"ok": False, "server_gone": True}
                error = strip_trailing_nl(proc.stderr or proc.stdout)
                return {"ok": False, "error": error}
            if proc.stdout.startswith(b"off\n"):
                commands = b""
                hidden_raw = proc.stdout[4:]
            else:
                commands, hidden_raw = proc.stdout.split(b"\noff\n", 1)
            hidden = parse_hidden_env_s(hidden_raw)
            if hidden != self.base_hidden:
                self.restart()
            return {"ok": True, "commands": commands, "hidden": hidden}
        try:
            proc = self.run("bind-key", "-T", BIND_TABLE, "--", BIND_KEY, *payload)
        except (OSError, subprocess.TimeoutExpired) as exc:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            return {"ok": False, "error": str(exc).encode("utf-8")}
        if proc.returncode != 0:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            error = strip_trailing_nl(proc.stderr or proc.stdout)
            return {"ok": False, "error": error}
        try:
            shown = self.run(
                "list-keys",
                "-T",
                BIND_TABLE,
                "-F",
                "#{key_command}",
                BIND_KEY,
                ";",
                "show-options",
                "-sv",
                "exit-empty",
                ";",
                "show-environment",
                "-ghs",
            )
        except (OSError, subprocess.TimeoutExpired) as exc:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            return {"ok": False, "error": str(exc).encode("utf-8")}
        if shown.returncode != 0:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            error = strip_trailing_nl(shown.stderr or shown.stdout)
            return {"ok": False, "error": error}
        if shown.stdout.startswith(b"off\n"):
            commands = b""
            hidden_raw = shown.stdout[4:]
        else:
            commands, hidden_raw = shown.stdout.split(b"\noff\n", 1)
        hidden = parse_hidden_env_s(hidden_raw)
        if hidden != self.base_hidden:
            self.restart()
        return {"ok": True, "commands": commands, "hidden": hidden}

    def observe_file_bytes(self, data):
        try:
            proc = self.run("source-file", "-n", "-v", "-", input_data=data)
        except (OSError, subprocess.TimeoutExpired) as exc:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            return {"ok": False, "error": str(exc).encode("utf-8")}
        if proc.returncode != 0:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            if proc.stderr:
                return {"ok": False, "error": strip_trailing_nl(proc.stderr)}
            return {"ok": False, "output": proc.stdout}
        if proc.stderr:
            return {"ok": False, "error": strip_trailing_nl(proc.stderr)}
        hidden = self.read_hidden()
        if hidden is None:
            if not self.alive():
                self.restart()
                return {"ok": False, "server_gone": True}
            return {"ok": False, "error": b"failed to read hidden environment"}
        if hidden != self.base_hidden:
            self.restart()
        return {"ok": True, "output": proc.stdout, "hidden": hidden}

    def observe_string(self, text):
        raw = self.observe_string_bytes(text.encode("utf-8"))
        return format_text_result(raw)

    def observe_argv(self, argv):
        raw = self.observe_argv_bytes([item.encode("utf-8") for item in argv])
        return format_text_result(raw)

    def observe_file(self, text):
        raw = self.observe_file_bytes(text.encode("utf-8"))
        return format_text_result(raw)

    def observe(self, item):
        kind = item["kind"]
        if kind == "string":
            return self.observe_string(item["text"])
        if kind == "argv":
            return self.observe_argv(item["argv"])
        if kind == "file":
            return self.observe_file(item["text"])
        raise ValueError(f"unknown input kind: {kind!r}")


def format_text_result(raw):
    if raw.get("server_gone"):
        return {"ok": False, "server_gone": True}
    if "output" in raw:
        return {"ok": raw["ok"], "output": raw["output"].decode("utf-8", "replace")}
    if raw["ok"]:
        return {"ok": True, "commands": raw["commands"].decode("utf-8", "replace")}
    return {"ok": False, "error": raw["error"].decode("utf-8", "replace")}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("input_file")
    args = parser.parse_args()
    if args.input_file == "-":
        inputs = json.load(sys.stdin)
    else:
        inputs = json.loads(pathlib.Path(args.input_file).read_text(encoding="utf-8"))
    with tempfile.TemporaryDirectory(prefix="tmux-po-") as sock_dir:
        observer = Observer(args.tmux, sock_dir)
        observer.start()
        try:
            for item in inputs:
                result = observer.observe(item)
                print(json.dumps(result, ensure_ascii=False), flush=True)
        finally:
            observer.stop()


if __name__ == "__main__":
    main()
