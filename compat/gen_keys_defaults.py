import argparse
import json
import re
from pathlib import Path


def module(entries, part, start, stop):
    lines = [
        "import Tmuxspec.Server.KeysDefaultsSupport",
        "",
        "namespace Tmuxspec.Server.Keys",
        "",
        "open Tmuxspec.Parse",
        "",
        "set_option maxHeartbeats 0",
        "set_option maxRecDepth 16000",
        "set_option Elab.async false",
        "",
    ]
    for i in range(start, stop):
        literal = entries[i]
        size = len(json.loads(literal))
        tokens = size + 2
        build = min(size + 8, 256)
        lines.append(f"check_key_default defaultCheck{i} {i} {tokens} {build} {literal}")
    indices = ", ".join(map(str, range(start, stop)))
    lines.extend([
        "",
        f"theorem defaultChecks{part} :",
        f"    (List.range' {start} {stop - start}).all defaultBindingCheck = true := by",
        f"  have indices : List.range' {start} {stop - start} = [{indices}] := by decide +kernel",
        "  simp only [indices, List.all_cons, List.all_nil, Bool.true_and,",
    ])
    names = [f"defaultCheck{i}" for i in range(start, stop)]
    for offset in range(0, len(names), 5):
        chunk = ", ".join(names[offset:offset + 5])
        lines.append(f"    {chunk}" + ("," if offset + 5 < len(names) else "]"))
    lines.extend(["", "end Tmuxspec.Server.Keys", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parents[1] / "Tmuxspec" / "Server"
    data = (directory / "DefaultBindings.lean").read_text(encoding="utf-8")
    entries = re.findall(r'^  bytes ("(?:[^"\\]|\\.)*"),?$', data, re.MULTILINE)
    if len(entries) != 308:
        raise SystemExit("unexpected default binding data")
    ranges = ((0, 111), (112, 135), (137, 194), (194, 251), (251, 308))
    for part, (start, stop) in enumerate(ranges, 1):
        target = directory / f"KeysDefaults{part}.lean"
        content = module(entries, part, start, stop)
        if args.check:
            if target.read_text(encoding="utf-8") != content:
                raise SystemExit(f"{target.name} differs from generated output")
        else:
            target.write_text(content, encoding="utf-8")


if __name__ == "__main__":
    main()
