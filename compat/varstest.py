import argparse
import collections
import json
from pathlib import Path
import re
import shutil
import tempfile

from reference import check_reference
from servertest import ServerModel, TmuxServer, strip_trailing_nl


ROOT = Path(__file__).resolve().parents[1]
FIELD = b"\x1f"
ROW = b"\x1e"
PROGRAM = ["cat", "-"]
SETUPS = {
    "single": [],
    "links": [
        ["new-session", "-ds", "beta", "-x", "80", "-y", "24", "-n", "aux", *PROGRAM],
        ["new-window", "-dt", "alpha:3", "-n", "backup", *PROGRAM],
        ["link-window", "-ds", "alpha:0", "-t", "beta:2"],
        ["link-window", "-ds", "alpha:0", "-t", "beta:4"],
    ],
    "panes": [
        ["split-window", "-hdt", "alpha:0.0", *PROGRAM],
        ["split-window", "-vdt", "alpha:0.1", *PROGRAM],
        ["select-pane", "-t", "alpha:0.2"],
        ["select-pane", "-mt", "alpha:0.1"],
        ["resize-window", "-t", "alpha:0", "-x", "80", "-y", "24"],
        ["set-window-option", "-t", "alpha:0", "pane-base-index", "4"],
        ["set-window-option", "-t", "alpha:0", "pane-border-status", "top"],
    ],
    "control": [
        ["new-session", "-ds", "beta", "-x", "80", "-y", "24", "-n", "aux", *PROGRAM],
        ["link-window", "-ds", "alpha:0", "-t", "beta:3"],
        ["split-window", "-hdt", "beta:3", *PROGRAM],
    ],
}


def names():
    source = (ROOT / "Tmuxspec/Server/FormatsBuiltins.lean").read_text()
    table = source.split("def builtinClassification :", 1)[1].split("\ntheorem ", 1)[0]
    return re.findall(r'\("([a-z_0-9]+)", \.(?:modelled|conditional)\)', table)


def cli_lines(server, argv):
    answer = server.run_cli(argv)
    if answer["exit"] != 0:
        raise RuntimeError(f"{argv!r}: {answer!r}")
    data = strip_trailing_nl(answer["stdout"])
    return data.split(b"\n") if answer["stdout"] else []


def setup(server, model, variant):
    server.start_empty()
    model.reset(server.shell_bytes, server.editor_bytes)
    model.set_caller(None, server.workdir, server.home)
    commands = [
        ["new-session", "-ds", "alpha", "-x", "80", "-y", "24", "-n", "main", *PROGRAM],
        *SETUPS[variant],
    ]
    for argv in commands:
        cli_lines(server, argv)
        result = model.run(None, argv)
        if not result.get("ok"):
            raise RuntimeError(f"setup {variant}: {argv!r}: {result!r}")
    if variant == "control":
        name = server.attach_ctrl("beta")
        model.add_client(name, 1)


def targets(server):
    sessions = cli_lines(server, ["list-sessions", "-F", "#{session_name}"])
    for session in sessions:
        scope = session + b":"
        yield scope, "session"
        windows = cli_lines(server, ["list-windows", "-t", scope, "-F", "#{window_index}"])
        for index in windows:
            window = scope + index
            yield window, "window"
            for pane in cli_lines(server, ["list-panes", "-t", window, "-F", "#{pane_index}"]):
                yield window + b"." + pane, "pane"


def columns(output, count, loop):
    rows = output.split(ROW)
    if loop:
        if rows.pop() != b"":
            raise RuntimeError(f"unterminated loop output {output!r}")
    values = [row.split(FIELD) for row in rows]
    if any(len(row) != count for row in values):
        raise RuntimeError(f"malformed columns in {output!r}")
    return [[row[i] for row in values] for i in range(count)]


def compare(server, model, target, loop, keys):
    fields = FIELD.join(b"#{" + key.encode() + b"}" for key in keys)
    template = b"#{" + loop + b":" + fields + ROW + b"}" if loop else fields
    argv = ["display-message", "-p", "-t", target, template]
    result = model.run(None, argv)
    if result.get("outside") and len(keys) > 1:
        middle = len(keys) // 2
        return compare(server, model, target, loop, keys[:middle]) + compare(
            server, model, target, loop, keys[middle:]
        )
    expected = cli_lines(server, argv)
    if len(expected) != 1:
        raise RuntimeError(f"unexpected tmux output {expected!r}")
    expected = columns(expected[0], len(keys), loop)
    if result.get("outside"):
        return [(keys[0], expected[0], None, result["reason"])]
    if not result.get("ok") or len(result["lines"]) != 1:
        raise RuntimeError(f"{argv!r}: {result!r}")
    actual = columns(result["lines"][0], len(keys), loop)
    return [(key, want, have, None) for key, want, have in zip(keys, expected, actual)]


def printable(values):
    return [value.decode("utf-8", "backslashreplace") for value in values]


def check_width_formats(server, model):
    template = "#{w;l:é界}|#{=2;l:é界}|#{p4;l:é界}"
    expected = ["3|é|é界 ".encode()]
    for argv in (["display-message", "-p", "-t", "alpha:0.0", template],
                 ["list-windows", "-t", "alpha", "-F", template]):
        tmux = cli_lines(server, argv)
        actual = model.run(None, argv)
        if tmux != expected or not actual.get("ok") or actual["lines"] != expected:
            raise RuntimeError(f"width format {argv!r}: tmux={tmux!r}, model={actual!r}")


def check_window_creation(server, model):
    for index, name in ((7, "z"), (3, "a")):
        argv = ["new-window", "-dt", f"alpha:{index}", "-n", name, *PROGRAM]
        cli_lines(server, argv)
        result = model.run(None, argv)
        if not result.get("ok"):
            raise RuntimeError(f"creation setup {argv!r}: {result!r}")
    for flags, expected in (("", [b"0 7 3 "]), ("r", [b"3 7 0 "])):
        template = "#{W;P" + flags + ":#{window_index} }"
        argv = ["display-message", "-p", "-t", "alpha:0.0", template]
        tmux = cli_lines(server, argv)
        actual = model.run(None, argv)
        if tmux != expected or not actual.get("ok") or actual["lines"] != expected:
            raise RuntimeError(f"creation format {argv!r}: tmux={tmux!r}, model={actual!r}")


def run(tmux, exe, keys):
    counts = collections.Counter()
    differences = []
    outside = []
    for variant in SETUPS:
        with tempfile.TemporaryDirectory(prefix="tmuxspec-vars-") as temp:
            server = TmuxServer(tmux, temp)
            model = ServerModel(exe)
            try:
                setup(server, model, variant)
                if variant == "single":
                    check_width_formats(server, model)
                for target, scope in targets(server):
                    for loop in (b"", b"S", b"W", b"P"):
                        for key, want, have, reason in compare(server, model, target, loop, keys):
                            if have == want:
                                counts[key] += 1
                                continue
                            row = {"setup": variant, "scope": scope, "target": target.decode(),
                                   "loop": loop.decode(), "name": key, "tmux": printable(want)}
                            if reason is None:
                                differences.append({**row, "model": printable(have)})
                            else:
                                outside.append({**row, "reason": reason})
                if variant == "single":
                    check_window_creation(server, model)
            finally:
                try:
                    server.stop()
                finally:
                    model.close()
    disagreed = {row["name"] for row in differences + outside}
    agreed = sorted(set(counts) - disagreed)
    return {"setups": len(SETUPS), "names": len(keys), "agreed": agreed,
            "compared": sum(counts.values()) + len(differences),
            "mismatched": differences, "outside": outside}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("--model", type=Path, default=ROOT / ".lake/build/bin/tmuxspec-server")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.tmux, reference = check_reference(args.tmux)
    result = {**reference, "seeds": [], **run(args.tmux, args.model.resolve(), names())}
    directory = args.out
    directory.mkdir(parents=True, exist_ok=True)
    (directory / "vars.json").write_text(json.dumps(result, indent=1) + "\n")
    print(f"variables: {result['setups']} states, {result['names']} names, "
          f"{result['compared']} compared, {len(result['agreed'])} names agreed, "
          f"{len(result['mismatched'])} mismatched, {len(result['outside'])} outside")
    return bool(result["mismatched"])


if __name__ == "__main__":
    raise SystemExit(main())
