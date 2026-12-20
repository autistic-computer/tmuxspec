#!/usr/bin/env python3
import argparse
import json
import os
import pathlib
import select
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import uuid

HERE = pathlib.Path(__file__).resolve().parent
REGISTRY = HERE / "quirks.json"
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import find_observe
import parse_observe
from reference import check_reference


def tmux(binary, socket, *args, config="/dev/null"):
    return subprocess.run(
        [binary, "-S", socket, "-f", config, *args],
        capture_output=True,
        text=True,
        timeout=30,
    )


def replay(binary, quirk):
    with tempfile.TemporaryDirectory() as directory:
        socket = f"{directory}/s"
        sx, sy = quirk["window"]
        config = "/dev/null"
        startup = quirk.get("startup")
        if startup is not None:
            for name, text in startup.get("files", {}).items():
                pathlib.Path(directory, name).write_text(text.replace("{dir}", directory), encoding="utf-8")
            config = f"{directory}/startup.conf"
            pathlib.Path(config).write_text(startup["config"].replace("{dir}", directory), encoding="utf-8")
        tmux(binary, socket, "new-session", "-d", "-x", str(sx), "-y", str(sy), config=config)
        for command in quirk["commands"]:
            tmux(binary, socket, *shlex.split(command))
        seen = tmux(binary, socket, *shlex.split(quirk["observe"]))
        alive = seen.returncode == 0
        if not quirk["expect"]["alive"] and alive:
            deadline = time.monotonic() + 10.0
            while time.monotonic() < deadline:
                time.sleep(0.1)
                seen = tmux(binary, socket, *shlex.split(quirk["observe"]))
                if seen.returncode != 0:
                    alive = False
                    break
        tmux(binary, socket, "kill-server")
        return {"alive": alive, "lines": seen.stdout.splitlines() if alive else []}


def replay_parse(observer, quirk):
    spec = quirk["parse"]
    kind = spec["kind"]
    if kind == "string":
        raw = observer.observe_string_bytes(bytes.fromhex(spec["hex"]))
    elif kind == "argv":
        raw = observer.observe_argv_bytes([bytes.fromhex(item) for item in spec["hex"]])
    elif kind == "file":
        raw = observer.observe_file_bytes(bytes.fromhex(spec["hex"]))
    else:
        raise ValueError(f"unknown parse kind: {kind!r}")
    if raw.get("server_gone"):
        return {"ok": False, "server_gone": True}
    if kind == "file":
        if "output" in raw:
            return {"ok": raw["ok"], "output_hex": raw["output"].hex()}
        return {"ok": False, "error": raw["error"].decode("utf-8", "replace")}
    if raw["ok"]:
        out = {"ok": True, "printed_hex": raw["commands"].hex()}
        if spec.get("hidden"):
            out["hidden"] = [name.decode("utf-8", "replace") for name in raw.get("hidden", [])]
        return out
    return {"ok": False, "error": raw["error"].decode("utf-8", "replace")}


def replay_find(binary, quirk):
    spec = quirk["find"]
    setup = [shlex.split(command) for command in spec["commands"]]
    client = spec.get("client")
    with tempfile.TemporaryDirectory(prefix="tmux-quirk-find-") as directory:
        observer = find_observe.Observer(binary, directory, setup, client)
        try:
            observer.start()
            if client is not None:
                status, lines = observer.ctrl_cmd(spec["observe"].encode("utf-8"))
                if status == "gone":
                    observer.close_ctrl()
                    if not observer.alive():
                        return {"alive": False}
                    return {
                        "alive": True,
                        "exit": 1,
                        "stdout": [],
                        "stderr": ["control client disconnected"],
                    }
                if not observer.alive():
                    return {"alive": False}
                decoded = [line.decode("utf-8", "replace") for line in lines]
                if status == "ok":
                    return {"alive": True, "exit": 0, "stdout": decoded, "stderr": []}
                return {"alive": True, "exit": 1, "stdout": [], "stderr": decoded}
            env = dict(observer.env)
            for key, value in spec.get("env", {}).items():
                env[key] = value
            seen = subprocess.run(
                [binary, "-u", "-N", "-S", observer.socket, "-f", "/dev/null", *shlex.split(spec["observe"])],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                stdin=subprocess.DEVNULL,
                env=env,
                timeout=30,
            )
            if not observer.alive():
                return {"alive": False}
            return {
                "alive": True,
                "exit": seen.returncode,
                "stdout": seen.stdout.splitlines(),
                "stderr": seen.stderr.splitlines(),
            }
        finally:
            observer.stop()


def options_env(home_dir, tmp_dir):
    return {
        "HOME": home_dir,
        "TMUX_TMPDIR": tmp_dir,
        "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
        "LC_ALL": "C.UTF-8",
        "LANG": "C.UTF-8",
        "SHELL": "/bin/sh",
    }


def tmux_options(binary, socket_name, env, no_start, *args):
    cmd = [binary, "-u"]
    if no_start:
        cmd.append("-N")
    cmd.extend(["-L", socket_name, "-f", "/dev/null", *args])
    return subprocess.run(
        cmd,
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        stdin=subprocess.DEVNULL,
        env=env,
        timeout=30,
    )


def replay_options(binary, quirk):
    spec = quirk["options"]
    commands = spec["commands"]
    with tempfile.TemporaryDirectory(prefix="tmux-quirk-opt-") as directory:
        home_dir = os.path.join(directory, "home")
        tmp_dir = os.path.join(directory, "tmp")
        os.makedirs(home_dir)
        os.makedirs(tmp_dir)
        socket_name = f"quirk-opt-{uuid.uuid4().hex[:12]}"
        env = options_env(home_dir, tmp_dir)
        try:
            if commands and shlex.split(commands[0])[0] == "new-session":
                tmux_options(binary, socket_name, env, False, *shlex.split(commands[0]))
                rest = commands[1:]
            else:
                tmux_options(
                    binary,
                    socket_name,
                    env,
                    False,
                    "start-server",
                    ";",
                    "set-option",
                    "-s",
                    "exit-empty",
                    "off",
                )
                rest = commands
            for command in rest:
                tmux_options(binary, socket_name, env, True, *shlex.split(command))
            seen = tmux_options(binary, socket_name, env, True, *shlex.split(spec["observe"]))
            alive = tmux_options(binary, socket_name, env, True, "show-options", "-sv", "exit-empty").returncode == 0
            if not quirk["expect"]["alive"] and alive:
                deadline = time.monotonic() + 2.0
                while time.monotonic() < deadline:
                    time.sleep(0.05)
                    alive = tmux_options(binary, socket_name, env, True, "show-options", "-sv", "exit-empty").returncode == 0
                    if not alive:
                        break
            if not alive:
                return {"alive": False}
            return {
                "alive": True,
                "exit": seen.returncode,
                "stdout": seen.stdout.splitlines(),
                "stderr": seen.stderr.splitlines(),
            }
        finally:
            try:
                tmux_options(binary, socket_name, env, True, "kill-server")
            except (OSError, subprocess.TimeoutExpired):
                pass


def format_env(home_dir, tmp_dir, extra=None):
    env = {
        "HOME": home_dir,
        "TMUX_TMPDIR": tmp_dir,
        "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
        "LC_ALL": "C.UTF-8",
        "LANG": "C.UTF-8",
        "TZ": "UTC",
        "SHELL": "/bin/sh",
    }
    if extra:
        for key, value in extra.items():
            env[key] = value
    return env


def replay_format(binary, quirk):
    spec = quirk["format"]
    setup = [shlex.split(command) for command in spec["commands"]]
    client = spec.get("client")
    with tempfile.TemporaryDirectory(prefix="tmux-quirk-fmt-") as directory:
        home_dir = os.path.join(directory, "home")
        tmp_dir = os.path.join(directory, "tmp")
        os.makedirs(home_dir)
        os.makedirs(tmp_dir)
        env = format_env(home_dir, tmp_dir, spec.get("env"))
        observer = find_observe.Observer(binary, directory, setup, client)
        observer.env = env
        try:
            observer.start()
            if client is not None:
                status, lines = observer.ctrl_cmd(spec["observe"].encode("utf-8"))
                if status == "gone":
                    observer.close_ctrl()
                    if not observer.alive():
                        return {"alive": False}
                    return {
                        "alive": True,
                        "exit": 1,
                        "stdout": [],
                        "stderr": ["control client disconnected"],
                    }
                if not observer.alive():
                    return {"alive": False}
                decoded = [line.decode("utf-8", "replace") for line in lines]
                if status == "ok":
                    return {"alive": True, "exit": 0, "stdout": decoded, "stderr": []}
                return {"alive": True, "exit": 1, "stdout": [], "stderr": decoded}
            seen = subprocess.run(
                [binary, "-u", "-N", "-S", observer.socket, "-f", "/dev/null", *shlex.split(spec["observe"])],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                stdin=subprocess.DEVNULL,
                env=env,
                timeout=30,
            )
            if not observer.alive():
                return {"alive": False}
            return {
                "alive": True,
                "exit": seen.returncode,
                "stdout": seen.stdout.splitlines(),
                "stderr": seen.stderr.splitlines(),
            }
        finally:
            observer.stop()


STORE_READER = (
    "import os, sys, tty\n"
    "out = sys.argv[1]\n"
    "br = len(sys.argv) > 2 and sys.argv[2] == '1'\n"
    "fd = os.open(out, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)\n"
    "tty.setraw(0)\n"
    "if br:\n"
    "    os.write(1, b'\\x1b[?2004h')\n"
    "os.write(1, b'READY\\r\\n')\n"
    "while True:\n"
    "    chunk = os.read(0, 65536)\n"
    "    if not chunk:\n"
    "        break\n"
    "    os.write(fd, chunk)\n"
)


def replay_stores(binary, quirk):
    spec = quirk["stores"]
    commands = spec["commands"]
    with tempfile.TemporaryDirectory(prefix="tmux-quirk-store-") as directory:
        home_dir = os.path.join(directory, "home")
        tmp_dir = os.path.join(directory, "tmp")
        os.makedirs(home_dir)
        os.makedirs(tmp_dir)
        socket_name = f"quirk-store-{uuid.uuid4().hex[:12]}"
        env = format_env(home_dir, tmp_dir, spec.get("env"))
        pane_mode = bool(spec.get("pane"))
        pane_log = os.path.join(directory, "pane.bin")
        try:
            if pane_mode:
                reader_path = os.path.join(directory, "reader.py")
                pathlib.Path(reader_path).write_text(STORE_READER, encoding="utf-8")
                br = "1" if spec.get("bracketed") else "0"
                tmux_options(
                    binary,
                    socket_name,
                    env,
                    False,
                    "new-session",
                    "-d",
                    "-E",
                    "-s",
                    "s0",
                    sys.executable,
                    reader_path,
                    pane_log,
                    br,
                )
                deadline = time.monotonic() + 10.0
                while time.monotonic() < deadline:
                    cap = tmux_options(binary, socket_name, env, True, "capture-pane", "-p", "-t", "%0")
                    if cap.returncode == 0 and "READY" in cap.stdout:
                        break
                    time.sleep(0.01)
                rest = commands
            elif commands and shlex.split(commands[0])[0] == "new-session":
                tmux_options(binary, socket_name, env, False, *shlex.split(commands[0]))
                rest = commands[1:]
            else:
                tmux_options(
                    binary,
                    socket_name,
                    env,
                    False,
                    "start-server",
                    ";",
                    "set-option",
                    "-s",
                    "exit-empty",
                    "off",
                )
                rest = commands
            for command in rest:
                tmux_options(binary, socket_name, env, True, *shlex.split(command))
            offset = os.path.getsize(pane_log) if (pane_mode and os.path.exists(pane_log)) else 0
            seen = tmux_options(binary, socket_name, env, True, *shlex.split(spec["observe"]))
            alive = tmux_options(binary, socket_name, env, True, "show-options", "-sv", "exit-empty").returncode == 0
            if not quirk["expect"]["alive"] and alive:
                deadline = time.monotonic() + 2.0
                while time.monotonic() < deadline:
                    time.sleep(0.05)
                    alive = tmux_options(binary, socket_name, env, True, "show-options", "-sv", "exit-empty").returncode == 0
                    if not alive:
                        break
            if not alive:
                return {"alive": False}
            out = {
                "alive": True,
                "exit": seen.returncode,
                "stdout": seen.stdout.splitlines(),
                "stderr": seen.stderr.splitlines(),
            }
            if pane_mode:
                sentinel = b"__QUIRK_STORE_MARK__"
                tmux_options(binary, socket_name, env, True, "send-keys", "-l", "-t", "%0", sentinel.decode("ascii"))
                captured = None
                deadline = time.monotonic() + 8.0
                while time.monotonic() < deadline:
                    if os.path.exists(pane_log):
                        raw = pathlib.Path(pane_log).read_bytes()[offset:]
                        if raw.endswith(sentinel):
                            captured = raw[: -len(sentinel)]
                            break
                    time.sleep(0.005)
                if captured is None:
                    raw = pathlib.Path(pane_log).read_bytes()[offset:] if os.path.exists(pane_log) else b""
                    idx = raw.rfind(sentinel)
                    captured = raw[:idx] if idx != -1 else raw
                out["pane_hex"] = captured.hex()
            return out
        finally:
            try:
                tmux_options(binary, socket_name, env, True, "kill-server")
            except (OSError, subprocess.TimeoutExpired):
                pass


def tmux_server(binary, socket_name, env, no_start, args, timeout=30.0, raw=False):
    cmd = [binary, "-u"]
    if no_start:
        cmd.append("-N")
    cmd.extend(["-L", socket_name, "-f", "/dev/null", *args])
    return subprocess.run(
        cmd,
        capture_output=True,
        text=not raw,
        encoding=None if raw else "utf-8",
        errors=None if raw else "replace",
        stdin=subprocess.DEVNULL,
        env=env,
        timeout=timeout,
    )


def read_ctrl_block(proc, buf, expected_flag=b"1", timeout=15.0):
    fd = proc.stdout.fileno()
    begin_id = None
    lines = []
    deadline = time.monotonic() + timeout
    while True:
        while b"\n" not in buf:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                return ("timeout", lines)
            ready, _, _ = select.select([fd], [], [], remaining)
            if not ready:
                return ("timeout", lines)
            chunk = os.read(fd, 4096)
            if not chunk:
                return ("gone", lines)
            buf.extend(chunk)
        idx = buf.find(b"\n")
        line = bytes(buf[:idx])
        del buf[: idx + 1]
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


def replay_server(binary, quirk):
    spec = quirk["server"]
    commands = spec["commands"]
    client = spec.get("client")
    expect_hung = bool(quirk["expect"].get("hung"))
    observe_timeout = 3.0 if expect_hung else 30.0
    probe_timeout = 3.0 if not quirk["expect"].get("alive", True) else 30.0
    with tempfile.TemporaryDirectory(prefix="tmux-quirk-srv-") as directory:
        home_dir = os.path.join(directory, "home")
        tmp_dir = os.path.join(directory, "tmp")
        os.makedirs(home_dir)
        os.makedirs(tmp_dir)
        socket_name = f"quirk-srv-{uuid.uuid4().hex[:12]}"
        env = format_env(home_dir, tmp_dir, spec.get("env"))
        server_pid = None
        ctrl = None
        ctrls = []
        hung = False
        try:
            started = tmux_server(
                binary,
                socket_name,
                env,
                False,
                [
                    "start-server",
                    ";",
                    "set-option",
                    "-s",
                    "exit-empty",
                    "off",
                    ";",
                    "set-option",
                    "-g",
                    "automatic-rename",
                    "off",
                    ";",
                    "display-message",
                    "-p",
                    "#{pid}",
                ],
            )
            pid_text = started.stdout.strip()
            if pid_text.isdigit():
                server_pid = int(pid_text)
            for command in commands:
                tmux_server(binary, socket_name, env, True, shlex.split(command))
            if "clients" in spec:
                bufs = []
                for session_name in spec["clients"]:
                    proc = subprocess.Popen(
                        [
                            binary,
                            "-u",
                            "-N",
                            "-L",
                            socket_name,
                            "-f",
                            "/dev/null",
                            "-C",
                            "attach-session",
                            "-t",
                            session_name,
                            "-f",
                            "no-output,ignore-size",
                        ],
                        env=env,
                        stdin=subprocess.PIPE,
                        stdout=subprocess.PIPE,
                        stderr=subprocess.PIPE,
                        bufsize=0,
                    )
                    ctrls.append(proc)
                    cbuf = bytearray()
                    bufs.append(cbuf)
                    init_status, _ = read_ctrl_block(proc, cbuf, expected_flag=b"0", timeout=15.0)
                    if init_status != "ok":
                        raise RuntimeError(f"control client failed to attach to {session_name!r}: {init_status}")
                for step in spec.get("steps", []):
                    if "send" in step:
                        idx = step["client"]
                        ctrls[idx].stdin.write(step["send"].encode("utf-8") + b"\n")
                        ctrls[idx].stdin.flush()
                        step_status, _ = read_ctrl_block(ctrls[idx], bufs[idx], expected_flag=b"1", timeout=observe_timeout)
                        if step_status == "timeout":
                            hung = True
                            return {"alive": False, "hung": True}
                    elif "wait" in step:
                        idx = step["wait"]
                        step_status, _ = read_ctrl_block(ctrls[idx], bufs[idx], expected_flag=b"1", timeout=observe_timeout)
                        if step_status == "timeout":
                            hung = True
                            return {"alive": False, "hung": True}
                    elif "run" in step:
                        tmux_server(binary, socket_name, env, True, shlex.split(step["run"]), timeout=observe_timeout)
            if client is not None:
                ctrl = subprocess.Popen(
                    [
                        binary,
                        "-u",
                        "-N",
                        "-L",
                        socket_name,
                        "-f",
                        "/dev/null",
                        "-C",
                        "attach-session",
                        "-t",
                        client,
                        "-f",
                        "no-output,ignore-size",
                    ],
                    env=env,
                    stdin=subprocess.PIPE,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.PIPE,
                    bufsize=0,
                )
                buf = bytearray()
                init_status, _ = read_ctrl_block(ctrl, buf, expected_flag=b"0", timeout=15.0)
                if init_status != "ok":
                    raise RuntimeError(f"control client failed to attach to {client!r}: {init_status}")
                try:
                    ctrl.stdin.write(spec["observe"].encode("utf-8") + b"\n")
                    ctrl.stdin.flush()
                except OSError:
                    status, lines = ("gone", [])
                else:
                    status, lines = read_ctrl_block(ctrl, buf, expected_flag=b"1", timeout=observe_timeout)
                if status == "timeout":
                    hung = True
                    return {"alive": False, "hung": True}
                try:
                    probe = tmux_server(
                        binary,
                        socket_name,
                        env,
                        True,
                        ["show-options", "-sv", "exit-empty"],
                        timeout=probe_timeout,
                    )
                    alive = probe.returncode == 0
                except subprocess.TimeoutExpired:
                    hung = True
                    return {"alive": False, "hung": True}
                if not alive:
                    return {"alive": False}
                if status == "gone":
                    return {
                        "alive": True,
                        "exit": 1,
                        "stdout": [],
                        "stderr": ["control client disconnected"],
                    }
                decoded = [line.decode("utf-8", "replace") for line in lines]
                if status == "ok":
                    return {"alive": True, "exit": 0, "stdout": decoded, "stderr": []}
                return {"alive": True, "exit": 1, "stdout": [], "stderr": decoded}
            raw = "stdout_hex" in quirk["expect"]
            try:
                seen = tmux_server(binary, socket_name, env, True, shlex.split(spec["observe"]),
                                   timeout=observe_timeout, raw=raw)
            except subprocess.TimeoutExpired:
                hung = True
                return {"alive": False, "hung": True}
            try:
                probe = tmux_server(
                    binary,
                    socket_name,
                    env,
                    True,
                    ["show-options", "-sv", "exit-empty"],
                    timeout=probe_timeout,
                )
                alive = probe.returncode == 0
            except subprocess.TimeoutExpired:
                hung = True
                return {"alive": False, "hung": True}
            if not quirk["expect"]["alive"] and alive:
                deadline = time.monotonic() + 2.0
                while time.monotonic() < deadline:
                    time.sleep(0.05)
                    try:
                        probe = tmux_server(
                            binary,
                            socket_name,
                            env,
                            True,
                            ["show-options", "-sv", "exit-empty"],
                            timeout=probe_timeout,
                        )
                        alive = probe.returncode == 0
                    except subprocess.TimeoutExpired:
                        hung = True
                        return {"alive": False, "hung": True}
                    if not alive:
                        break
            if not alive:
                return {"alive": False}
            stdout = seen.stdout.decode("utf-8", "replace") if raw else seen.stdout
            stderr = seen.stderr.decode("utf-8", "replace") if raw else seen.stderr
            result = {
                "alive": True,
                "exit": seen.returncode,
                "stdout": stdout.splitlines(),
                "stderr": stderr.splitlines(),
            }
            if raw:
                result["stdout_hex"] = seen.stdout.hex()
            return result
        finally:
            if hung and server_pid is not None:
                try:
                    os.kill(server_pid, signal.SIGKILL)
                except OSError:
                    pass
            for proc in ([ctrl] if ctrl is not None else []) + ctrls:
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
                        proc.wait(timeout=2)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait(timeout=2)
                except OSError:
                    pass
            if not hung:
                try:
                    tmux_server(binary, socket_name, env, True, ["kill-server"], timeout=3.0)
                except (OSError, subprocess.TimeoutExpired):
                    if server_pid is not None:
                        try:
                            os.kill(server_pid, signal.SIGKILL)
                        except OSError:
                            pass


def matches(got, expect):
    if "stderr_any" in expect:
        if got.get("stderr") not in expect["stderr_any"]:
            return False
        expected = {k: v for k, v in expect.items() if k not in ("stderr", "stderr_any")}
        actual = {k: v for k, v in got.items() if k != "stderr"}
        return actual == expected
    return got == expect


def stop_stuck(command):
    words = [str(word) for word in command] if isinstance(command, (list, tuple)) else []
    for flag in ("-S", "-L"):
        if flag in words and words.index(flag) + 1 < len(words):
            subprocess.run(["pkill", "-9", "-f", words[words.index(flag) + 1]], capture_output=True)


def observe(binary, observer, quirk):
    if "parse" in quirk:
        return replay_parse(observer, quirk)
    if "find" in quirk:
        return replay_find(binary, quirk)
    if "options" in quirk:
        return replay_options(binary, quirk)
    if "format" in quirk:
        return replay_format(binary, quirk)
    if "stores" in quirk:
        return replay_stores(binary, quirk)
    if "server" in quirk:
        return replay_server(binary, quirk)
    return replay(binary, quirk)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux"))
    args = parser.parse_args()
    registry = json.loads(REGISTRY.read_text(encoding="utf-8"))
    args.tmux, reference = check_reference(args.tmux)
    if registry["pin"]["commit"] != reference["tmux_commit"]:
        sys.exit(f"{REGISTRY}: recorded quirk revision differs from the reference tmux commit")
    resolved = registry.get("resolved", [])
    failed = 0
    returned = 0
    has_parse = any("parse" in quirk for quirk in registry["quirks"] + resolved)
    with tempfile.TemporaryDirectory(prefix="tmux-quirks-") as sock_dir:
        observer = None
        if has_parse:
            observer = parse_observe.Observer(args.tmux, sock_dir)
            observer.start()
        try:
            for quirk in registry["quirks"]:
                try:
                    got = observe(args.tmux, observer, quirk)
                except subprocess.TimeoutExpired as stuck:
                    stop_stuck(stuck.cmd)
                    if quirk.get("decision") == "undefined":
                        print(f"ok    {quirk['id']} (tmux stopped answering)")
                    else:
                        failed += 1
                        print(f"FAIL  {quirk['id']}: tmux did not answer in time")
                    continue
                if matches(got, quirk["expect"]):
                    print(f"ok    {quirk['id']}")
                elif quirk.get("decision") == "undefined":
                    print(f"ok    {quirk['id']} (undefined, and this build did otherwise: {json.dumps(got)[:120]})")
                else:
                    failed += 1
                    print(f"FAIL  {quirk['id']}: expected {json.dumps(quirk['expect'])}, tmux gave {json.dumps(got)}")
            for quirk in resolved:
                fixed = quirk["fixed"]["version"]
                try:
                    got = observe(args.tmux, observer, quirk)
                except subprocess.TimeoutExpired as stuck:
                    stop_stuck(stuck.cmd)
                    returned += 1
                    print(f"FAIL  {quirk['id']}: tmux did not answer in time")
                    continue
                if matches(got, quirk["expect"]):
                    returned += 1
                    print(f"FAIL  {quirk['id']}: fixed in {fixed}, but tmux gave the {quirk['last_seen']} result again")
                else:
                    print(f"gone  {quirk['id']} (fixed in {fixed})")
        finally:
            if observer is not None:
                observer.stop()
    print(f"{len(registry['quirks'])} quirks, {failed} no longer reproduce")
    print(f"{len(resolved)} resolved, {returned} came back")
    print(json.dumps({**reference, "seeds": []}))
    sys.exit(1 if failed or returned else 0)


if __name__ == "__main__":
    main()
