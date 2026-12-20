#!/usr/bin/env python3
import argparse
import json
import re
from pathlib import Path

REPO = Path(__file__).resolve().parent.parent
SOURCE = REPO / "tmux-pin"
REGISTRY = REPO / "compat/quirks.json"
MODEL = REPO / "Tmuxspec/Pin.lean"
REGISTRY_PIN = re.compile(r'"pin": \{\s*"version": "[^"]*",\s*"commit": "[^"]*"\s*\}')
MODEL_PIN = re.compile(r'def tmuxVersion : String := "[^"]*"')


def read_pin():
    fields = SOURCE.read_text(encoding="utf-8").split()
    if len(fields) != 2 or not re.fullmatch(r"[0-9a-f]{40}", fields[1]):
        raise SystemExit(f"{SOURCE}: expected a version and a 40-digit commit on one line")
    return fields[0], fields[1]


def copies():
    version, commit = read_pin()
    registry = f'"pin": {{\n    "version": {json.dumps(version)},\n    "commit": {json.dumps(commit)}\n  }}'
    model = f"def tmuxVersion : String := {json.dumps(version)}"
    return [(REGISTRY, REGISTRY_PIN, registry), (MODEL, MODEL_PIN, model)]


def stale():
    found = []
    for path, pattern, wanted in copies():
        seen = pattern.search(path.read_text(encoding="utf-8"))
        if seen is None or seen.group(0) != wanted:
            found.append(path)
    return found


def check():
    behind = stale()
    if behind:
        names = ", ".join(str(path.relative_to(REPO)) for path in behind)
        raise SystemExit(f"{names}: not the pin in {SOURCE.name}; run python3 compat/pin.py")


def write():
    for path, pattern, wanted in copies():
        text = path.read_text(encoding="utf-8")
        updated, count = pattern.subn(lambda _: wanted, text, count=1)
        if count != 1:
            raise SystemExit(f"{path}: no pin to replace")
        if updated != text:
            path.write_text(updated, encoding="utf-8")
            print(f"wrote {path.relative_to(REPO)}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    else:
        write()


if __name__ == "__main__":
    main()
