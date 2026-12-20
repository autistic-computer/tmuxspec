import json
import re
from collections import defaultdict
from pathlib import Path

COMMIT = "https://github.com/tmux/tmux/commit/"


def escaped(text):
    return re.sub(r"([\\`*_{}\[\]<>|])", r"\\\1", text)


def main():
    repo = Path(__file__).resolve().parent.parent
    registry = json.loads((repo / "compat/quirks.json").read_text(encoding="utf-8"))
    parts = defaultdict(list)
    for quirk in registry["quirks"]:
        part = quirk["id"].split(".", 1)[0]
        parts[part].append(f"| `{quirk['id']}` | {escaped(quirk['title'])} | `{quirk['decision']}` |")

    sections = [
        "# Quirks",
        "Run `python3 compat/quirks_table.py` to regenerate this page from "
        "[compat/quirks.json](../compat/quirks.json).",
        "The model matches `reproduce` cases, declines `outside` cases, and leaves "
        "`undefined` outcomes unspecified.",
    ]
    for part, rows in parts.items():
        sections.append(f"## {part}")
        sections.append("\n".join(["| Id | Title | Model |", "| --- | --- | --- |", *rows]))

    rows = []
    for quirk in registry.get("resolved", []):
        fixed = quirk["fixed"]
        commit = f"[`{fixed['commit'][:9]}`]({COMMIT}{fixed['commit']})"
        rows.append(
            f"| `{quirk['id']}` | {escaped(quirk['title'])} | {quirk['last_seen']} | "
            f"{fixed['version']} | {commit} |"
        )
    if rows:
        sections.append("## resolved")
        sections.append(
            "tmux no longer gives the recorded result for these replays. "
            "`compat/quirks.py` runs each one against the pinned build and fails if the old result returns."
        )
        sections.append("\n".join([
            "| Id | Title | Last seen in | Fixed in | Upstream commit |",
            "| --- | --- | --- | --- | --- |",
            *rows,
        ]))

    (repo / "docs/quirks.md").write_text("\n\n".join(sections) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
