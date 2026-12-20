#!/usr/bin/env python3
import argparse
import collections
import pathlib
import re
import subprocess

REPO = pathlib.Path(__file__).resolve().parent.parent
REASONS = [
    ("needs a pane's process or screen", "Needs a pane's process or screen"),
    ("needs a person at a client", "Needs a person at a client"),
    ("needs the shell", "Needs the shell"),
    ("needs the clock", "Needs the clock"),
    ("interactive mode", "Interactive mode"),
    ("not yet modelled", "Not yet modelled"),
]


def rows(model):
    done = subprocess.run([model], input="reset 2f62696e2f7368 none\ncoverage\n", capture_output=True, text=True)
    out = []
    for line in done.stdout.splitlines():
        parts = line.split(" ", 3)
        if len(parts) >= 3 and parts[2] in ("modelled", "partly", "outside"):
            out.append((parts[0], parts[1], parts[2], parts[3] if len(parts) > 3 else ""))
    return out


def replace(path, pattern, text):
    source = path.read_text()
    updated, count = re.subn(pattern, lambda _: text, source, count=1, flags=re.S)
    if count != 1:
        raise SystemExit(f"{path}: pattern not found")
    path.write_text(updated)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--model", default=str(REPO / ".lake/build/bin/tmuxspec-server"))
    args = parser.parse_args()
    table = rows(args.model)
    counts = collections.Counter(row[2] for row in table)
    by_reason = collections.defaultdict(list)
    for name, _, kind, detail in table:
        if kind == "outside":
            by_reason[detail].append(name)
    classes = "| `modelled` | {} |\n| `partly` | {} |\n| `outside` | {} |".format(counts["modelled"], counts["partly"], counts["outside"])
    replace(REPO / "docs/verification.md", r"\| `modelled` \| \d+ \|\n\| `partly` \| \d+ \|\n\| `outside` \| \d+ \|", classes)
    reasons = "| Outside reason | Commands |\n| --- | --- |\n"
    for key, label in REASONS:
        if by_reason.get(key):
            reasons += "| {} | {} |\n".format(label, ", ".join(f"`{name}`" for name in by_reason[key]))
    for key in sorted(set(by_reason) - {key for key, _ in REASONS}):
        reasons += "| {} | {} |\n".format(key, ", ".join(f"`{name}`" for name in by_reason[key]))
    replace(REPO / "docs/verification.md", r"\| Outside reason \| Commands \|\n\| --- \| --- \|\n(?:\|[^\n]*\|\n)+", reasons)
    full = "| Command | Class | Detail |\n| --- | --- | --- |\n"
    for name, _, kind, detail in table:
        full += f"| `{name}` | {kind} | {detail} |\n"
    replace(REPO / "docs/server.md", r"\| Command \| Class \| Detail \|\n\| --- \| --- \| --- \|\n(?:\|[^\n]*\|\n)+", full)
    print(f"coverage: {len(table)} commands, {counts['modelled']} modelled, {counts['partly']} partly, {counts['outside']} outside")


if __name__ == "__main__":
    main()
