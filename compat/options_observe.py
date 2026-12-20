#!/usr/bin/env python3
import argparse
import json
import os
import pathlib
import re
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
    "EDITOR",
    "VISUAL",
}
SECRET_ENV = re.compile(r"TOKEN|SECRET|PASSWORD|API_KEY|CREDENTIAL")


def encode_output(data):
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


def dump_argv(spec):
    if spec == "server":
        return ["show-options", "-sH"]
    if spec == "global-session":
        return ["show-options", "-gH"]
    if spec == "global-window":
        return ["show-options", "-gwH"]
    if spec.startswith("session:"):
        return ["show-options", "-H", "-t", spec[8:]]
    if spec.startswith("window:"):
        return ["show-options", "-wH", "-t", spec[7:]]
    if spec.startswith("pane:"):
        return ["show-options", "-pH", "-t", spec[5:]]
    raise ValueError(f"unknown dump tree: {spec!r}")


def setup_mentions_exit_empty(setup):
    for cmd in setup:
        for arg in cmd:
            if isinstance(arg, str) and arg.startswith("exit-e"):
                return True
    return False


class OptionsObserver:
    def __init__(self, binary, sock_dir, timeout=30):
        self.binary = binary
        self.socket = os.path.join(sock_dir, "tmux.sock")
        self.timeout = timeout
        self.env = {
            k: v
            for k, v in os.environ.items()
            if k not in DROPPED_ENV
            and not SECRET_ENV.search(k)
            and "\n" not in k
            and "\n" not in v
        }

    def start(self, setup):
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
            timeout=self.timeout,
        )
        if proc.returncode != 0:
            msg = encode_output(proc.stderr or proc.stdout).strip()
            raise RuntimeError(f"failed to start tmux server: {msg}")
        for cmd in setup:
            res = self.run(cmd)
            if res.returncode != 0:
                msg = encode_output(res.stderr or res.stdout).strip()
                raise RuntimeError(f"setup command {cmd!r} failed ({res.returncode}): {msg}")
        if not setup_mentions_exit_empty(setup):
            sess = self.run(["list-sessions"])
            if sess.returncode == 0 and sess.stdout.strip():
                self.run(["set-option", "-su", "exit-empty"])

    def stop(self):
        try:
            subprocess.run(
                [self.binary, "-u", "-N", "-S", self.socket, "-f", "/dev/null", "kill-server"],
                capture_output=True,
                stdin=subprocess.DEVNULL,
                env=self.env,
                timeout=self.timeout,
            )
        except (OSError, subprocess.TimeoutExpired):
            pass
        try:
            os.unlink(self.socket)
        except OSError:
            pass

    def run(self, argv):
        encoded = [decode_arg(item) for item in argv]
        return subprocess.run(
            [
                self.binary.encode("utf-8"),
                b"-u",
                b"-N",
                b"-S",
                self.socket.encode("utf-8"),
                b"-f",
                b"/dev/null",
                *encoded,
            ],
            capture_output=True,
            stdin=subprocess.DEVNULL,
            env=self.env,
            timeout=self.timeout,
        )

    def alive(self):
        try:
            proc = self.run(["show-options", "-sv", "exit-empty"])
            return proc.returncode == 0
        except (OSError, subprocess.TimeoutExpired):
            return False

    def dump_trees(self, specs):
        result = {}
        for spec in specs:
            try:
                proc = self.run(dump_argv(spec))
            except (OSError, subprocess.TimeoutExpired):
                if not self.alive():
                    return None
                result[spec] = None
                continue
            if proc.returncode != 0:
                if not self.alive():
                    return None
                result[spec] = None
                continue
            result[spec] = encode_output(proc.stdout)
        return result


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
    steps = spec.get("steps", [])
    dump_specs = spec.get("dump")
    with tempfile.TemporaryDirectory(prefix="tmux-oo-") as sock_dir:
        observer = OptionsObserver(args.tmux, sock_dir)
        try:
            observer.start(setup)
            for step in steps:
                argv = step["argv"]
                try:
                    proc = observer.run(argv)
                    line = {
                        "exit": proc.returncode,
                        "stdout": encode_output(proc.stdout),
                        "stderr": encode_output(proc.stderr),
                    }
                except subprocess.TimeoutExpired as exc:
                    line = {
                        "exit": -1,
                        "stdout": encode_output(exc.stdout or b""),
                        "stderr": encode_output(exc.stderr or b"") + "timeout\n",
                    }
                print(json.dumps(line, ensure_ascii=False), flush=True)
                if not observer.alive():
                    print(json.dumps({"server_gone": True}), flush=True)
                    break
                if dump_specs is not None:
                    dumped = observer.dump_trees(dump_specs)
                    if dumped is None:
                        print(json.dumps({"server_gone": True}), flush=True)
                        break
                    print(json.dumps({"dump": dumped}, ensure_ascii=False), flush=True)
        finally:
            observer.stop()


if __name__ == "__main__":
    main()
