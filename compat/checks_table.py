#!/usr/bin/env python3
import argparse
from collections import defaultdict
import json
from pathlib import Path


RUNS = {
    "random.json": ("Layouts, random", "{steps:,} steps in {sequences:,} sequences", "mismatched_sequences"),
    "corpus.json": ("Layouts, corpus", "{compared:,} steps in {scenarios:,} scenarios", "mismatched_steps"),
    "parse-random.json": ("Parser, random", "{compared:,} comparisons", "mismatched"),
    "parse-corpus.json": ("Parser, corpus", "{compared:,} comparisons", "mismatched"),
    "find-random.json": ("Target resolution", "{compared:,} probes in {states:,} states", "mismatched"),
    "find-fnmatch.json": ("`fnmatch` against libc", "{compared:,} pairs", "mismatched"),
    "options-random.json": ("Options, random", "{steps_compared:,} steps, {dumps_compared:,} tree dumps, {outside_count:,} outside", "mismatched"),
    "options-corpus.json": ("Options, corpus", "{steps_compared:,} steps, {dumps_compared:,} tree dumps, {outside_count:,} outside", "mismatched"),
    "format-fixture.json": ("Formats, fixtures", "{model_compared:,} formats, {model_outside:,} outside", "model_mismatched"),
    "format-random.json": ("Formats, random", "{compared:,} formats, {outside:,} outside", "mismatched"),
    "env": ("Environment", "{steps_compared:,} steps, {outside_count:,} outside", "mismatched"),
    "buffers": ("Paste buffers", "{steps_compared:,} steps, {outside_count:,} outside", "mismatched"),
    "keys": ("Key bindings and sent bytes", "{steps_compared:,} steps, {outside_count:,} outside", "mismatched"),
    "vars.json": ("Format variables", "{compared:,} comparisons over {names:,} names in {setups:,} states, {outside_count:,} outside", "mismatched"),
    "server-random.json": ("Server, random", "{steps_compared:,} steps in {sequences:,} sequences, {outside_count:,} outside", "mismatched"),
    "server-corpus.json": ("Server, corpus", "{steps_compared:,} steps in {sequences:,} sequences, {outside_count:,} outside", "mismatched"),
}


def report_row(data, name):
    label, count, mismatch_key = RUNS[name]
    if name == "random.json" and data["json"]:
        label = "Layouts, random, including JSON"
        count += ", {json_select_steps:,} JSON selections ({json_select_accepted:,} accepted)"
    if name == "server-random.json":
        if data["surface"] == "wide":
            label += ", wide"
        if data.get("prefer_covered"):
            label += ", prefer covered"
    if name == "vars.json":
        data = {**data, "outside_count": len(data["outside"]), "mismatched": len(data["mismatched"])}
    return label, count.format_map(data), data[mismatch_key]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    if not args.directory.is_dir():
        parser.error(f"not a directory: {args.directory}")
    groups = defaultdict(list)
    order = {name: index for index, name in enumerate(RUNS)}
    for path in sorted(args.directory.rglob("*.json")):
        try:
            data = json.loads(path.read_text(encoding="utf-8"))
        except (OSError, ValueError) as exc:
            parser.error(f"{path}: {exc}")
        if not isinstance(data, dict) or data.get("tmux_only"):
            continue
        name = data.get("mode") if data.get("mode") in ("env", "buffers", "keys") else path.name
        if name not in RUNS:
            continue
        try:
            commits = (data["repo_commit"], data["tmux_commit"])
            seeds = tuple(data["seeds"])
            label, count, mismatches = report_row(data, name)
        except KeyError as exc:
            parser.error(f"{path}: missing summary field {exc}")
        groups[commits].append((order[name], label, seeds, count, mismatches))
    if not groups:
        parser.error(f"no comparison summaries in {args.directory}")

    for (repo, tmux), results in sorted(groups.items()):
        print(f"These runs compare tmuxspec commit `{repo}` with tmux commit `{tmux}`.")
        print("Seeds are the starting seeds for random runs. Layout and server random runs count mismatches by sequence.")
        print("\n| What was compared | Seeds | Count | Mismatches |")
        print("| --- | --- | --- | ---: |")
        for _, label, seeds, count, mismatches in sorted(results):
            seed_text = ", ".join(map(str, seeds)) or "None"
            print(f"| {label} | {seed_text} | {count} | {mismatches:,} |")
        print()


if __name__ == "__main__":
    main()
