#!/usr/bin/env python3
import argparse
import concurrent.futures
import json
import os
import random
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from reference import check_reference

REPO = Path(__file__).resolve().parent.parent
PANE_FMT = (
    "#{pane_index}:#{pane_id}:#{pane_left}:#{pane_top}:#{pane_width}:#{pane_height}"
    ":#{pane_floating_flag}"
)
WINDOW_FMT = (
    "#{window_id}\t#{window_width}\t#{window_height}\t#{window_zoomed_flag}"
    "\t#{pane-border-status}\t#{pane-scrollbars}\t#{window-size}\t#{remain-on-exit}"
    "\t#{main-pane-width}\t#{main-pane-height}\t#{other-pane-width}\t#{other-pane-height}\t"
    "#{tiled-layout-max-columns}\t#{window_layout}"
)
LAYOUT_CELL = re.compile(r"(\d+)x(\d+),-?\d+,-?\d+(?:,(\d+)|([\[\{]))")
LAYOUT_PRESETS = (
    "even-horizontal", "even-vertical", "main-horizontal", "main-vertical", "tiled",
    "main-horizontal-mirrored", "main-vertical-mirrored",
)
SECRET = re.compile(r"TOKEN|SECRET|PASSWORD|API_KEY|CREDENTIAL")
DROPPED_ENV = {"TMUX", "TMUX_PANE", "ZZ_SOCKET", "ZZ_SESSION", "ZZ_PANE", "EDITOR", "VISUAL"}

ALIASES = {
    "splitw": "split-window",
    "resizep": "resize-pane",
    "killp": "kill-pane",
    "resizew": "resize-window",
    "selectp": "select-pane",
    "lastp": "last-pane",
    "selectl": "select-layout",
    "nextl": "next-layout",
    "prevl": "previous-layout",
    "swapp": "swap-pane",
    "breakp": "break-pane",
    "joinp": "join-pane",
    "movep": "move-pane",
    "selectw": "select-window",
    "neww": "new-window",
    "new": "new-session",
    "set": "set-option",
    "setw": "set-window-option",
    "renamew": "rename-window",
    "rename": "rename-session",
    "killw": "kill-window",
    "rotatew": "rotate-window",
    "last": "last-window",
    "next": "next-window",
    "prev": "previous-window",
    "swapw": "swap-window",
    "movew": "move-window",
    "linkw": "link-window",
    "unlinkw": "unlink-window",
}
REPLAYED = set(ALIASES.values()) | {"new-pane", "kill-session"}
SPECS = {
    "split-window": "bB:c:de:EfF:hIkl:m:p:PR:s:S:t:T:vWZ",
    "resize-pane": "D::L::MR::Tt:U::x:y:Z",
    "kill-pane": "af:t:",
    "resize-window": "aADLRt:Ux:y:",
    "swap-pane": "dDs:t:UZ",
    "rotate-window": "Dt:UZ",
    "select-layout": "Enopt:",
    "next-layout": "t:",
    "previous-layout": "t:",
}
MODELLED_FLAGS = {
    "split-window": set("bdfhvlptcePFE"),
    "resize-pane": set("tUDLRxy"),
    "kill-pane": set("t"),
    "resize-window": set("txy"),
    "swap-pane": set("dst"),
    "rotate-window": set("DUt"),
    "select-layout": set("Enopt"),
    "next-layout": set("t"),
    "previous-layout": set("t"),
}
JSON_SPECS = {
    **SPECS,
    "select-pane": "DdegLlMmP:RT:t:UZ",
    "last-pane": "det:Z",
}
JSON_MODELLED_FLAGS = {
    **MODELLED_FLAGS,
    "select-pane": set("tl"),
    "last-pane": set("t"),
}
PRESETS = (
    "even-horizontal",
    "even-vertical",
    "main-horizontal",
    "main-horizontal-mirrored",
    "main-vertical",
    "main-vertical-mirrored",
    "tiled",
)
PRESET_COMMANDS = {"select-layout", "next-layout", "previous-layout"}
DIRECTIVES = (
    "corpus:",
    "shim:",
    "launcher:",
    "expect-warn:",
    "stage:",
    "startup-config:",
    "conf:",
    "keys:",
    "fmt:",
)
OTHER_ONLY = re.compile(r"(?!tmux-only:)[a-z][a-z0-9]*-only:")
C_SPACE = " \t\n\r\x0b\x0c"


def strip_trailing_nl(text):
    return text[:-1] if text.endswith("\n") else text


def is_json_layout(text):
    return text.lstrip(C_SPACE).startswith("{")


class Model:
    def __init__(self, exe):
        self.proc = subprocess.Popen(
            [str(exe)], stdin=subprocess.PIPE, stdout=subprocess.PIPE
        )

    def send(self, line):
        self.proc.stdin.write((line + "\n").encode("utf-8", errors="surrogateescape"))
        self.proc.stdin.flush()
        raw = self.proc.stdout.readline()
        if not raw:
            raise RuntimeError(f"model exited on: {line}")
        text = strip_trailing_nl(raw.decode("utf-8", errors="surrogateescape"))
        head, error = text.split("\t", 1) if "\t" in text else (text, None)
        parts = head.split()
        return {
            "status": parts[0],
            "tiled": parts[1] == "tiled",
            "canon": parts[2],
            "panes": parts[3:],
            "error": error,
        }

    def json_hex(self, pane_base_index=0):
        self.proc.stdin.write(f"json {pane_base_index}\n".encode("ascii"))
        self.proc.stdin.flush()
        raw = self.proc.stdout.readline()
        if not raw:
            raise RuntimeError(f"model exited on: json {pane_base_index}")
        out = raw.decode("utf-8", errors="surrogateescape")
        parts = out.split()
        if len(parts) != 2 or parts[0] != "json":
            raise RuntimeError(f"bad json reply from model: {out.strip()}")
        if parts[1] == "none":
            return None
        return parts[1]

    def close(self):
        self.proc.stdin.close()
        self.proc.wait(timeout=10)


class Tmux:
    serial = 0

    def __init__(self, binary, scratch):
        Tmux.serial += 1
        self.binary = binary
        self.sock = f"tmuxspec-{os.getpid()}-{Tmux.serial}"
        self.home = Path(scratch) / self.sock
        self.home.mkdir(parents=True)
        self.socket = Path(scratch) / f"{self.sock}.sock"
        self.env = {
            k: v
            for k, v in os.environ.items()
            if k not in DROPPED_ENV and not SECRET.search(k)
        }
        self.env["HOME"] = str(self.home)
        self.env["XDG_CONFIG_HOME"] = str(self.home / "config")

    def run(self, *args):
        done = subprocess.run(
            [self.binary, "-u", "-S", str(self.socket), "-f", "/dev/null", *args],
            env=self.env,
            cwd=self.home,
            capture_output=True,
            stdin=subprocess.DEVNULL,
            timeout=30,
        )
        return subprocess.CompletedProcess(
            done.args,
            done.returncode,
            done.stdout.decode("utf-8", errors="surrogateescape"),
            done.stderr.decode("utf-8", errors="surrogateescape"),
        )

    def must(self, *args):
        done = self.run(*args)
        if done.returncode != 0:
            raise RuntimeError(f"tmux {' '.join(args)}: {done.stderr.strip()}")
        return done.stdout

    def stop(self):
        self.run("kill-server")
        shutil.rmtree(self.home, ignore_errors=True)
        self.socket.unlink(missing_ok=True)

    def state(self, target, with_json=False):
        done = self.run(
            "-C", "display-message", "-p", "-t", target, WINDOW_FMT,
            ";", "list-panes", "-t", target, "-F", PANE_FMT,
        )
        if done.returncode != 0:
            self.error = done.stderr.strip()
            return None
        lines = [
            line for line in done.stdout.splitlines()
            if not line.startswith(("%begin ", "%end ", "%error ", "%exit"))
        ]
        if not lines or "\t" not in lines[0]:
            self.error = done.stdout.strip()
            return None
        fields = lines[0].split("\t", 13)
        window_id, wsx, wsy, zoomed, border, scrollbars, sizing, remain = fields[:8]
        *options, layout = fields[8:]
        issues = []
        if zoomed != "0":
            issues.append("zoomed")
        if border != "off":
            issues.append("pane-border-status")
        if scrollbars != "off":
            issues.append("pane-scrollbars")
        panes = []
        for row in lines[1:]:
            index, pane_id, left, top, width, height, floating = row.split(":")
            if floating != "0":
                issues.append("floating")
            panes.append((int(index), f"{index}:{pane_id[1:]}:{left}:{top}:{width}:{height}"))
        panes.sort()
        result = {
            "window": window_id,
            "wsx": int(wsx),
            "wsy": int(wsy),
            "manual": sizing == "manual",
            "remain": remain == "on",
            "preset_options": options,
            "order": [text.split(":")[1] for _, text in panes],
            "canon": layout,
            "tokens": layout_tokens(layout) if not issues else "",
            "panes": [text for _, text in panes],
            "ids": [int(row.split(":")[1]) for _, row in panes],
            "issues": sorted(set(issues)),
        }
        if not with_json:
            return result
        done_json = self.run(
            "display-message", "-p", "-t", target, "#{pane-base-index}\t#{window_layout}"
        )
        if done_json.returncode != 0:
            self.error = done_json.stderr.strip()
            return None
        raw = done_json.stdout[:-1] if done_json.stdout.endswith("\n") else done_json.stdout
        if "\t" not in raw:
            self.error = raw
            return None
        base_text, json_layout = raw.split("\t", 1)
        active, last_stack, last_gap, json_wf, json_invalid = parse_json_layout(json_layout)
        result["pane_base_index"] = int(base_text)
        result["json"] = json_layout
        result["active"] = active
        result["last_stack"] = last_stack
        result["last_gap"] = last_gap
        result["json_wf"] = json_wf
        result["json_invalid"] = json_invalid
        return result


def decode_hex(value):
    if value is None:
        return None
    try:
        return bytes.fromhex(value).decode("utf-8", errors="replace")
    except ValueError:
        return f"<invalid hex: {value}>"


def cell_wf_json(node):
    if not isinstance(node, dict):
        return False
    kind = node.get("t")
    if kind == "p":
        return node.get("w", 0) >= 1 and node.get("h", 0) >= 1
    if kind not in ("h", "v"):
        return False
    children = node.get("c")
    if not isinstance(children, list) or len(children) < 2:
        return False
    if kind == "h":
        return (
            all(cell_wf_json(child) and child.get("h") == node.get("h") for child in children)
            and sum(child.get("w", 0) + 1 for child in children) == node.get("w", 0) + 1
        )
    return (
        all(cell_wf_json(child) and child.get("w") == node.get("w") for child in children)
        and sum(child.get("h", 0) + 1 for child in children) == node.get("h", 0) + 1
    )


def parse_json_layout(text):
    if text == "":
        return None, [], False, False, False
    try:
        doc = json.loads(text)
    except ValueError:
        return None, [], False, False, True
    root = doc.get("L") if isinstance(doc, dict) else None
    if not isinstance(root, dict):
        return None, [], False, False, True
    active = None
    last_map = {}

    def walk(node):
        nonlocal active
        if node.get("t") == "p":
            pane_text = node.get("I", "")
            if pane_text.startswith("%") and pane_text[1:].isdigit():
                pane_id = int(pane_text[1:])
                if node.get("a") is True:
                    active = pane_id
                if "l" in node:
                    last_map[node["l"]] = pane_id
        else:
            for child in node.get("c", []):
                walk(child)

    walk(root)
    last_stack = []
    last_gap = False
    if last_map:
        for pos in range(max(last_map) + 1):
            if pos in last_map:
                last_stack.append(last_map[pos])
            else:
                last_gap = True
                if active is not None:
                    last_stack.append(active)
    return active, last_stack, last_gap, cell_wf_json(root), False


def v1_is_wf(layout):
    if len(layout) <= 5 or layout[4] != ",":
        return False

    def read_cell(offset):
        match = LAYOUT_CELL.match(layout, offset)
        if match is None:
            raise ValueError(layout)
        width, height, pane_id, opening = match.groups()
        width, height = int(width), int(height)
        offset = match.end()
        if pane_id is not None:
            return ("p", width, height, []), offset
        children = []
        while True:
            child, offset = read_cell(offset)
            children.append(child)
            separator = layout[offset]
            offset += 1
            if separator != ",":
                break
        if separator != {"{": "}", "[": "]"}[opening]:
            raise ValueError(layout)
        return ("h" if opening == "{" else "v", width, height, children), offset

    def check(node):
        kind, width, height, children = node
        if kind == "p":
            return width >= 1 and height >= 1
        if len(children) < 2:
            return False
        if kind == "h":
            return (
                all(check(child) and child[2] == height for child in children)
                and sum(child[1] + 1 for child in children) == width + 1
            )
        return (
            all(check(child) and child[1] == width for child in children)
            and sum(child[2] + 1 for child in children) == height + 1
        )

    try:
        tree, offset = read_cell(5)
    except (ValueError, IndexError):
        return False
    return offset == len(layout) and check(tree)


def layout_tokens(layout):
    def read_cell(offset):
        match = LAYOUT_CELL.match(layout, offset)
        if match is None:
            raise ValueError(f"bad tmux layout at {offset}: {layout}")
        width, height, pane_id, opening = match.groups()
        offset = match.end()
        if pane_id is not None:
            return f"p {pane_id} {width} {height}", offset
        children = []
        while True:
            child, offset = read_cell(offset)
            children.append(child)
            separator = layout[offset]
            offset += 1
            if separator != ",":
                break
        if separator != {"{": "}", "[": "]"}[opening]:
            raise ValueError(f"bad tmux layout delimiter at {offset}: {layout}")
        axis = "h" if opening == "{" else "v"
        return f"n {axis} {width} {height} {len(children)} " + " ".join(children), offset

    tokens, offset = read_cell(5)
    if offset != len(layout):
        raise ValueError(f"trailing tmux layout data at {offset}: {layout}")
    return tokens


def same(model, state, with_index=True):
    if model["canon"] != state["canon"]:
        return False
    if with_index:
        base = state.get("pane_base_index", 0)
        if base == 0:
            return model["panes"] == state["panes"]
        shifted = [
            f"{int(index) + base}:{rest}"
            for index, rest in (row.split(":", 1) for row in model["panes"])
        ]
        return shifted == state["panes"]
    return sorted(row.split(":", 1)[1] for row in model["panes"]) == sorted(
        row.split(":", 1)[1] for row in state["panes"]
    )


def same_json(model_hex, state_json):
    expected_hex = None if state_json == "" else state_json.encode("utf-8").hex()
    return model_hex == expected_hex


def load_known(path):
    if not path:
        return []
    return json.loads(Path(path).read_text())


def match_known(rules, reasons, cmd_text, state, got, tmux_exit=None, tmux_stderr=None, before=None):
    for rule in rules:
        if "reasons" in rule and reasons != rule["reasons"]:
            continue
        if "cmd" in rule and not cmd_text.startswith(rule["cmd"]):
            continue
        if "cmd_regex" in rule and not re.search(rule["cmd_regex"], cmd_text):
            continue
        if "tmux_json" in rule and state.get("json") != rule["tmux_json"]:
            continue
        if "before_empty_json" in rule and (
            before is None or (before.get("json") == "") != rule["before_empty_json"]
        ):
            continue
        if "model_json_nonempty" in rule and bool(got.get("json")) != rule["model_json_nonempty"]:
            continue
        if "model_json_none" in rule and (got.get("json") is None) != rule["model_json_none"]:
            continue
        if "tmux_exit" in rule and tmux_exit != rule["tmux_exit"]:
            continue
        if "model_status" in rule and got.get("status") != rule["model_status"]:
            continue
        if "tmux_error_regex" in rule and (
            tmux_stderr is None or not re.search(rule["tmux_error_regex"], tmux_stderr)
        ):
            continue
        if "model_error_regex" in rule and (
            got.get("error") is None or not re.search(rule["model_error_regex"], got["error"])
        ):
            continue
        return rule.get("name", "known")
    return None


def size_token(text):
    if text.endswith("%"):
        return "p" + text[:-1]
    return "c" + text


def v1_checksum(body):
    total = 0
    for byte in body.encode("ascii"):
        total = (((total >> 1) | ((total & 1) << 15)) + byte) & 0xFFFF
    return f"{total:04x},{body}"


def wrap_last_leaf_unary(layout, brackets):
    body = layout[5:]
    matches = list(re.finditer(r"(\d+x\d+,-?\d+,-?\d+),(\d+)", body))
    if not matches:
        return layout
    last = matches[-1]
    geom, pane_id = last.groups()
    wrapped = f"{geom}{brackets[0]}{geom},{pane_id}{brackets[1]}"
    return v1_checksum(body[:last.start()] + wrapped + body[last.end():])


def start_server(tmux_bin, scratch, size=None):
    tmux = Tmux(tmux_bin, scratch)
    args = ["new-session", "-d", "-s", "w"]
    if size:
        args += ["-x", str(size[0]), "-y", str(size[1])]
    tmux.must(*args, "cat")
    tmux.must("set-option", "-g", "remain-on-exit", "on")
    tmux.must("set-option", "-g", "default-command", "cat")
    return tmux


def build_other_json_layouts(tmux_bin, scratch, seed):
    rng = random.Random(seed ^ 0x5A17C0DE)
    bank = {}
    tmux = start_server(tmux_bin, scratch, (90, 28))
    try:
        configs = [
            ((80, 24), 0, []),
            ((60, 18), 3, [("h", False, None)]),
            ((100, 30), 0, [("v", True, "10"), ("h", False, None)]),
            ((72, 22), 1, [("h", False, "25"), ("v", False, None), ("h", True, None)]),
            ((120, 36), 0, [("v", False, None), ("h", False, None), ("v", True, "8"), ("h", False, None)]),
            ((140, 42), 5, [("h", False, None), ("v", False, None), ("h", False, None), ("v", False, None), ("h", True, None)]),
        ]
        for idx, (size, base, splits) in enumerate(configs):
            name = f"o{idx}"
            tmux.must("new-window", "-d", "-t", "w", "-n", name, "cat")
            tmux.must("resize-window", "-t", f"w:{name}", "-x", str(size[0]), "-y", str(size[1]))
            if base:
                tmux.must("set-option", "-t", f"w:{name}", "pane-base-index", str(base))
            st = tmux.state(f"w:{name}", with_json=True)
            if st and st["json"]:
                bank.setdefault(len(st["ids"]), []).append(st["json"])
            for axis, before, length in splits:
                st = tmux.state(f"w:{name}", with_json=True)
                if not st:
                    break
                target = f"%{rng.choice(st['ids'])}"
                cmd = ["split-window", f"-{axis}"]
                if before:
                    cmd.append("-b")
                if length:
                    cmd += ["-l", length]
                cmd += ["-t", target]
                tmux.run(*cmd)
                st = tmux.state(f"w:{name}", with_json=True)
                if st and len(st["ids"]) > 1 and rng.random() < 0.6:
                    tmux.run("select-pane", "-t", f"%{rng.choice(st['ids'])}")
                    st = tmux.state(f"w:{name}", with_json=True)
                if st and st["json"]:
                    entries = bank.setdefault(len(st["ids"]), [])
                    if st["json"] not in entries:
                        entries.append(st["json"])
    finally:
        tmux.stop()
    return bank


def json_walk_cells(node, leaves, splits):
    if node.get("t") == "p":
        leaves.append(node)
    else:
        splits.append(node)
        for child in node.get("c", []):
            json_walk_cells(child, leaves, splits)


def dump_json_compact(obj):
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False)


def inject_json_whitespace(rng, text):
    ws_choices = (" ", "\t", "\r", "  ", " \t ")
    out = []
    in_string = False
    escaped = False
    for ch in text:
        if in_string:
            out.append(ch)
            if escaped:
                escaped = False
            elif ch == "\\":
                escaped = True
            elif ch == '"':
                in_string = False
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            continue
        if ch in "{}[]:," and rng.random() < 0.35:
            out.append(rng.choice(ws_choices))
        out.append(ch)
        if ch in "{}[]:," and rng.random() < 0.35:
            out.append(rng.choice(ws_choices))
    lead = rng.choice(("", " ", "\t", "\r", "\x0b", "\x0c", " \t\x0c"))
    trail = rng.choice(("", " ", "\t", "\r", "  "))
    return lead + "".join(out) + trail


def make_nested_wrapper(depth, via_array=False):
    inner = depth - 1
    if via_array:
        return '[{"d":' * (inner - 1) + "[{}]" + "}]" * (inner - 1)
    return '{"d":' * (inner - 1) + "{}" + "}" * (inner - 1)


def make_deep_layout_json(depth):
    splits = depth - 2
    prefix = '{"V":2,"L":' + '{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[' * splits
    leaf = '{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0}'
    return prefix + leaf + "]}" * splits + "}"


def pick_json_doc(rng, state, json_history, other_layouts, min_leaves=1, prefer_count=None):
    n_panes = len(state["ids"])
    pool = []
    if state.get("json"):
        pool.append(state["json"])
    pool.extend(json_history)
    if prefer_count is not None and prefer_count in other_layouts:
        pool = list(other_layouts[prefer_count]) + pool
    else:
        for entries in other_layouts.values():
            pool.extend(entries)
    rng.shuffle(pool)
    for raw in pool:
        try:
            doc = json.loads(raw)
        except ValueError:
            continue
        leaves, splits = [], []
        json_walk_cells(doc["L"], leaves, splits)
        if len(leaves) >= min_leaves:
            return doc, leaves, splits
    w = max(state["wsx"], 3)
    h = max(state["wsy"], 3)
    if min_leaves >= 2:
        w1 = max(1, (w - 1) // 2)
        w2 = max(1, w - 1 - w1)
        doc = {
            "V": 2,
            "L": {
                "t": "h",
                "w": w1 + 1 + w2,
                "h": h,
                "x": 0,
                "y": 0,
                "c": [
                    {"t": "p", "w": w1, "h": h, "x": 0, "y": 0, "a": True, "i": 0, "I": "%0"},
                    {"t": "p", "w": w2, "h": h, "x": w1 + 1, "y": 0, "l": 0, "i": 1, "I": "%1"},
                ],
            },
        }
    else:
        doc = {
            "V": 2,
            "L": {"t": "p", "w": w, "h": h, "x": 0, "y": 0, "a": True, "i": 0, "I": "%0"},
        }
    leaves, splits = [], []
    json_walk_cells(doc["L"], leaves, splits)
    return doc, leaves, splits


def random_json_layout(rng, state, json_history, other_layouts):
    n_panes = len(state["ids"])
    categories = [
        ("own", 9),
        ("earlier", 8),
        ("other_same", 8),
        ("other_diff", 9),
        ("a_l_valid", 11),
        ("a_l_invalid", 8),
        ("i_valid", 8),
        ("i_invalid", 7),
        ("geom_valid_or_repair", 9),
        ("geom_invalid", 9),
        ("unknown_and_dup_keys", 8),
        ("wrong_types_and_missing", 9),
        ("version_and_depth", 7),
        ("whitespace_and_escapes", 9),
        ("truncated_and_trailing", 9),
        ("non_json_brace", 6),
    ]
    total = sum(weight for _, weight in categories)
    pick = rng.randrange(total)
    kind = categories[-1][0]
    for name, weight in categories:
        if pick < weight:
            kind = name
            break
        pick -= weight

    if kind == "own":
        raw = state.get("json") or ""
        if not raw:
            doc, _, _ = pick_json_doc(rng, state, json_history, other_layouts, prefer_count=n_panes)
            raw = dump_json_compact(doc)
        if rng.random() < 0.35:
            raw = inject_json_whitespace(rng, raw)
        return raw

    if kind == "earlier":
        earlier = [item for item in json_history if item != state.get("json")]
        if earlier:
            return rng.choice(earlier)
        if json_history:
            return rng.choice(json_history)
        doc, _, _ = pick_json_doc(rng, state, json_history, other_layouts, prefer_count=n_panes)
        return dump_json_compact(doc)

    if kind == "other_same":
        if n_panes in other_layouts:
            return rng.choice(other_layouts[n_panes])
        doc, _, _ = pick_json_doc(rng, state, json_history, other_layouts)
        return dump_json_compact(doc)

    if kind == "other_diff":
        diff_counts = [k for k in other_layouts if k != n_panes]
        if diff_counts:
            fewer = [k for k in diff_counts if k < n_panes]
            more = [k for k in diff_counts if k > n_panes]
            if fewer and more:
                chosen = rng.choice(fewer if rng.random() < 0.45 else more)
            else:
                chosen = rng.choice(diff_counts)
            return rng.choice(other_layouts[chosen])
        doc, _, _ = pick_json_doc(rng, state, json_history, other_layouts, min_leaves=2)
        return dump_json_compact(doc)

    if kind == "a_l_valid":
        doc, leaves, splits = pick_json_doc(
            rng, state, json_history, other_layouts,
            min_leaves=min(2, max(1, n_panes)),
            prefer_count=n_panes if rng.random() < 0.7 else n_panes + 1,
        )
        mode = rng.randrange(7)
        if mode == 0:
            for leaf in leaves:
                leaf.pop("a", None)
            chosen = rng.choice(leaves)
            chosen["a"] = True
            if rng.random() < 0.5:
                chosen.pop("l", None)
            else:
                chosen["l"] = rng.choice([0, -5, "ignored"])
        elif mode == 1:
            for leaf in leaves:
                leaf.pop("a", None)
                leaf.pop("l", None)
            if rng.random() < 0.6:
                order = list(leaves)
                rng.shuffle(order)
                ranks = sorted(rng.sample([0, 1, 2, 5, 19, 100, 2147483647], min(len(order), 4)))
                for leaf, rank in zip(order, ranks):
                    leaf["l"] = rank
        elif mode == 2:
            for leaf in leaves:
                leaf.pop("a", None)
                leaf.pop("l", None)
            target = rng.choice(leaves)
            target["a"] = False
            if rng.random() < 0.7:
                target["l"] = rng.choice([0, -1, 2147483648, "notnum", {}])
            others = [leaf for leaf in leaves if leaf is not target]
            if others and rng.random() < 0.6:
                others[0]["l"] = 0
        elif mode == 3:
            for leaf in leaves:
                leaf.pop("l", None)
        elif mode == 4:
            for leaf in leaves:
                leaf.pop("a", None)
                leaf.pop("l", None)
            if len(leaves) >= 2:
                leaves[0]["l"] = 0
                leaves[1]["l"] = rng.choice([1, 2, 7])
            else:
                leaves[0]["l"] = 0
        elif mode == 5:
            for leaf in leaves:
                leaf.pop("a", None)
            leaves[-1]["a"] = True
        else:
            if splits:
                sp = rng.choice(splits)
                sp["a"] = rng.choice([True, False, "bad"])
                sp["l"] = rng.choice([0, -1, "bad"])
                sp["i"] = 999
        return dump_json_compact(doc)

    if kind == "a_l_invalid":
        doc, leaves, _ = pick_json_doc(rng, state, json_history, other_layouts, min_leaves=2)
        mode = rng.randrange(5)
        if mode == 0:
            for leaf in leaves:
                leaf.pop("a", None)
            a1, a2 = rng.sample(leaves, 2)
            a1["a"] = True
            a2["a"] = True
        elif mode == 1:
            for leaf in leaves:
                leaf.pop("a", None)
                leaf.pop("l", None)
            l1, l2 = rng.sample(leaves, 2)
            dup = rng.choice([0, 3, 2147483647])
            l1["l"] = dup
            l2["l"] = dup
        elif mode == 2:
            leaf = rng.choice(leaves)
            leaf.pop("a", None)
            leaf["l"] = rng.choice([-1, -100, 2147483648, 9223372036854775807, -9223372036854775808])
        elif mode == 3:
            leaf = rng.choice(leaves)
            leaf["a"] = rng.choice([1, 0, "true", {}, []])
        else:
            leaf = rng.choice(leaves)
            leaf.pop("a", None)
            leaf["l"] = rng.choice(["0", True, {}, []])
        return dump_json_compact(doc)

    if kind == "i_valid":
        doc, leaves, _ = pick_json_doc(
            rng, state, json_history, other_layouts, prefer_count=n_panes
        )
        if rng.random() < 0.7:
            idx_pool = [0, 1, 2, 7, 15, 30, 100, 999, 65535, 2147483647]
            if len(leaves) > len(idx_pool):
                idx_pool.extend(range(200, 200 + len(leaves)))
            choices = rng.sample(idx_pool, len(leaves))
            rng.shuffle(choices)
            for leaf, idx_val in zip(leaves, choices):
                leaf["i"] = idx_val
        for leaf in leaves:
            roll = rng.random()
            if roll < 0.35:
                leaf.pop("I", None)
            elif roll < 0.70:
                leaf["I"] = rng.choice(["%999", "notpane", 123, True, {}, []])
        return dump_json_compact(doc)

    if kind == "i_invalid":
        doc, leaves, _ = pick_json_doc(rng, state, json_history, other_layouts, min_leaves=2)
        mode = rng.randrange(4)
        if mode == 0:
            l1, l2 = rng.sample(leaves, 2)
            l2["i"] = l1["i"]
        elif mode == 1:
            rng.choice(leaves).pop("i", None)
        elif mode == 2:
            rng.choice(leaves)["i"] = rng.choice(
                [-1, -50, 2147483648, 9223372036854775807, -9223372036854775808]
            )
        else:
            rng.choice(leaves)["i"] = rng.choice(["0", True, False, {}, []])
        return dump_json_compact(doc)

    if kind == "geom_valid_or_repair":
        doc, leaves, splits = pick_json_doc(
            rng, state, json_history, other_layouts,
            min_leaves=min(2, max(1, n_panes)),
            prefer_count=n_panes,
        )
        mode = rng.randrange(8)
        if mode == 0:
            for node in [doc["L"], *leaves, *splits]:
                node["x"] = rng.choice([-10000, -5, -1, 0, 17, 10000])
                node["y"] = rng.choice([-10000, -3, -1, 0, 29, 10000])
            return dump_json_compact(doc)
        if mode == 1 and doc["L"]["t"] in ("h", "v"):
            doc["L"]["w"] = rng.choice([1, doc["L"]["w"] + 5, max(1, doc["L"]["w"] - 1)])
            return dump_json_compact(doc)
        if mode == 2 and doc["L"]["t"] in ("h", "v"):
            doc["L"]["w"] = min(10000, doc["L"]["w"] + 1)
            doc["L"]["h"] = min(10000, doc["L"]["h"] + 1)
            return dump_json_compact(doc)
        if mode == 3 and doc["L"]["t"] in ("h", "v"):
            doc["L"]["w"] = min(10000, doc["L"]["w"] + 1)
            return dump_json_compact(doc)
        if mode == 4:
            raw = dump_json_compact(doc)
            return raw.replace('"x":0', '"x":-0', 1).replace('"i":0', '"i":-0', 1)
        if mode == 5:
            if n_panes <= 2:
                if rng.random() < 0.5:
                    return '{"V":2,"L":{"t":"h","w":10000,"h":6,"x":0,"y":0,"c":[{"t":"p","w":4000,"h":6,"x":0,"y":0,"i":0},{"t":"p","w":5999,"h":6,"x":4001,"y":0,"i":1}]}}'
                return '{"V":2,"L":{"t":"h","w":10000,"h":4,"x":0,"y":0,"c":[{"t":"p","w":10000,"h":4,"x":0,"y":0,"i":0},{"t":"p","w":10000,"h":4,"x":0,"y":0,"i":1}]}}'
            return '{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"h","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":20,"h":24,"x":0,"y":0,"i":2},{"t":"p","w":19,"h":24,"x":21,"y":0,"i":0}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"i":1}]}}'
        if mode == 6:
            return rng.choice([
                '{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"h","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":20,"h":24,"x":0,"y":0,"i":0},{"t":"p","w":19,"h":24,"x":21,"y":0,"i":1}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"i":2}]}}',
                '{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":80,"h":12,"x":0,"y":0,"c":[{"t":"p","w":80,"h":6,"x":0,"y":0,"i":0},{"t":"p","w":80,"h":5,"x":0,"y":7,"i":1}]},{"t":"p","w":80,"h":11,"x":0,"y":13,"i":2}]}}',
            ])
        if len(leaves) == 1:
            if rng.random() < 0.5:
                doc["L"]["w"] = 10000
                doc["L"]["h"] = rng.choice([1, 2, 5])
            else:
                doc["L"]["w"] = rng.choice([1, 2, 5])
                doc["L"]["h"] = 10000
        return dump_json_compact(doc)

    if kind == "geom_invalid":
        doc, leaves, splits = pick_json_doc(rng, state, json_history, other_layouts, min_leaves=2)
        mode = rng.randrange(7)
        if mode == 0:
            target = rng.choice(leaves)
            if doc["L"]["t"] == "h":
                target["h"] = target["h"] + 1 if target["h"] < 10000 else target["h"] - 1
            else:
                target["w"] = target["w"] + 1 if target["w"] < 10000 else target["w"] - 1
            return dump_json_compact(doc)
        if mode == 1:
            inner_splits = [sp for sp in splits if sp is not doc["L"]]
            if inner_splits:
                sp = rng.choice(inner_splits)
                sp["w"] = sp["w"] + 2 if sp["w"] <= 9998 else 1
                return dump_json_compact(doc)
            leaves[0]["w"] = leaves[0]["w"] + 1
            leaves[0]["h"] = leaves[0]["h"] + 1
            return dump_json_compact(doc)
        if mode == 2:
            target = rng.choice([doc["L"], *leaves])
            field = rng.choice(("w", "h"))
            target[field] = rng.choice([0, -1, -100, 10001, 2147483647, 9223372036854775807])
            return dump_json_compact(doc)
        if mode == 3:
            target = rng.choice([doc["L"], *leaves])
            field = rng.choice(("x", "y"))
            target[field] = rng.choice([-10001, 10001, -2147483648, 2147483648, 9223372036854775807])
            return dump_json_compact(doc)
        if mode == 4:
            bad_num = rng.choice([
                "9223372036854775808", "-9223372036854775809", "01", "-01",
                "1.5", "1e2", "+2", "-", "-00", "99999999999999999999999",
            ])
            return f'{{"V":2,"L":{{"t":"p","w":{bad_num},"h":24,"x":0,"y":0,"i":0}}}}'
        if mode == 5:
            return '{"V":2,"L":{"t":"p","w":-0,"h":24,"x":0,"y":0,"i":0}}'
        sub = rng.randrange(4)
        if sub == 0:
            rng.choice(leaves)["z"] = rng.choice([-1, -5, 2147483647, 9223372036854775807])
        elif sub == 1:
            rng.choice(leaves)["z"] = rng.choice(["0", True, {}, []])
        elif sub == 2:
            l1, l2 = rng.sample(leaves, 2)
            z = rng.choice([0, 4, 2147483646])
            l1["z"] = z
            l2["z"] = z
        else:
            if n_panes > 1:
                return '{"V":2,"L":{"t":"p","w":20,"h":10,"x":0,"y":0,"i":0,"z":0}}'
            leaves[0]["z"] = -1
        return dump_json_compact(doc)

    if kind == "unknown_and_dup_keys":
        doc, leaves, _ = pick_json_doc(rng, state, json_history, other_layouts, prefer_count=n_panes)
        mode = rng.randrange(7)
        if mode == 0:
            doc["extra"] = {"k": [{}], "flag": False, "n": -42, "s": "ok"}
            leaves[0]["meta"] = "value"
            return dump_json_compact(doc)
        if mode == 1:
            raw = dump_json_compact(doc)
            return raw.replace('"t":"p"', '"\\u0074":"x","t":"p"', 1)
        if mode == 2:
            raw = dump_json_compact(doc)
            if rng.random() < 0.5:
                return raw.replace('"t":', '"\\u0074":', 1)
            return raw.replace('"V":', '"\\u0056":', 1)
        if mode == 3:
            raw = dump_json_compact(doc)
            return '{"V":2,"V":2,' + raw[1:]
        if mode == 4:
            return '{"V":2,"V" 2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0}}'
        if mode == 5:
            raw = dump_json_compact(doc)
            return raw[:-1] + ',"\udc80":1,"\udc81":2}'
        raw = dump_json_compact(doc)
        return raw[:-1] + ',"dup":1,"dup":2}'

    if kind == "wrong_types_and_missing":
        doc, leaves, splits = pick_json_doc(rng, state, json_history, other_layouts, min_leaves=2)
        mode = rng.randrange(10)
        if mode == 0:
            doc["V"] = rng.choice(["2", True, {}, []])
            return dump_json_compact(doc)
        if mode == 1:
            doc["L"] = rng.choice([[], "p", 1, True])
            return dump_json_compact(doc)
        if mode == 2:
            rng.choice(leaves)["t"] = rng.choice([1, True, "x", "P", "pane", "é"])
            return dump_json_compact(doc)
        if mode == 3:
            return '{"V":2,"L":{"t":"\\u0070","w":80,"h":24,"x":0,"y":0,"i":0}}'
        if mode == 4:
            return rng.choice([
                '{"V":2,"L":{"t":"","w":80,"h":24,"x":0,"y":0,"i":0}}',
                '{"":2,"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0}}',
                '{"V":null,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0}}',
            ])
        if mode == 5:
            rng.choice(leaves)["c"] = rng.choice([[], 1, "x", {}])
            return dump_json_compact(doc)
        if mode == 6:
            sp = rng.choice(splits) if splits else doc["L"]
            sp["c"] = rng.choice([[], [leaves[0]], {}, 1, "x"])
            return dump_json_compact(doc)
        if mode == 7:
            member = rng.choice(["1", '"x"', "true", "[]", "null"])
            return f'{{"V":2,"L":{{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{member}]}}}}'
        if mode == 8:
            target = rng.choice([doc["L"], *leaves])
            field = rng.choice(("w", "h", "x", "y"))
            target[field] = rng.choice(["10", True, {}, []])
            return dump_json_compact(doc)
        key = rng.choice(("V", "L", "t", "w", "h", "x", "y", "c"))
        if key in ("V", "L"):
            doc.pop(key, None)
        elif key == "c" and splits:
            rng.choice(splits).pop("c", None)
        else:
            rng.choice(leaves).pop(key, None)
        return dump_json_compact(doc)

    if kind == "version_and_depth":
        doc, _, _ = pick_json_doc(rng, state, json_history, other_layouts, prefer_count=n_panes)
        mode = rng.randrange(6)
        if mode == 0:
            doc["V"] = rng.choice([0, 1, 3, -2, 2147483648, 9223372036854775807, -9223372036854775808])
            return dump_json_compact(doc)
        if mode == 1:
            return '{"V":9,"L":{"t":"bad","w":80,"h":24,"x":0,"y":0,"i":0}}'
        if mode == 2:
            raw = dump_json_compact(doc)
            return raw[:-1] + ',"d":' + make_nested_wrapper(200, via_array=False) + "}"
        if mode == 3:
            raw = dump_json_compact(doc)
            return raw[:-1] + ',"d":' + make_nested_wrapper(200, via_array=True) + "}"
        if mode == 4:
            depth = rng.choice([201, 205])
            via_array = rng.random() < 0.5
            raw = dump_json_compact(doc)
            return raw[:-1] + ',"d":' + make_nested_wrapper(depth, via_array=via_array) + "}"
        return make_deep_layout_json(rng.choice([201, 203]))

    if kind == "whitespace_and_escapes":
        doc, _, _ = pick_json_doc(rng, state, json_history, other_layouts, prefer_count=n_panes)
        mode = rng.randrange(6)
        if mode == 0:
            return inject_json_whitespace(rng, dump_json_compact(doc))
        if mode == 1:
            esc = rng.choice([
                'a\\"b\\\\c\\/d\\b\\f\\n\\r\\t\\u0041\\uabcd\\uDEAD',
                '\\u0074\\u0070',
                'café-é-日本語',
            ])
            raw = dump_json_compact(doc)
            return raw[:-1] + f',"esc":"{esc}"}}'
        if mode == 2:
            bad_esc = rng.choice(["\\a", "\\x41", "\\u123", "\\u123g", "\\u", "\\"])
            return f'{{"V":2,"k":"{bad_esc}","L":{{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0}}}}'
        if mode == 3:
            ctrl = rng.choice(["\t", "\r", "\x01", "\x1f"])
            return f'{{"V":2,"k":"a{ctrl}b","L":{{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0}}}}'
        if mode == 4:
            ws = rng.choice(["\x0b", "\x0c"])
            return rng.choice([
                f'{{{ws}"V":2}}',
                f'{{"V":{ws}}}',
                f'{{"V":2{ws}}}',
                f'{{"V":2,"L":{{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0}}}}{ws}',
            ])
        return rng.choice([
            '{"V":2,"x":"y"z}',
            '{"V":2,"x":"y"z"w"}',
            '{"V":2,"x":"y" z}',
        ])

    if kind == "truncated_and_trailing":
        doc, _, _ = pick_json_doc(rng, state, json_history, other_layouts, prefer_count=n_panes)
        raw = dump_json_compact(doc)
        mode = rng.randrange(7)
        if mode == 0:
            cut = rng.randint(1, len(raw) - 1)
            suffix = rng.choice(("", " ", "  ", "\t"))
            return raw[:cut] + suffix
        if mode == 1:
            trail = rng.choice(["{}", ",", "]", "}", '"x"', "abc", "  }", "  {}"])
            return raw + rng.choice(("", " ")) + trail
        if mode == 2:
            return raw[:-1] + ",}"
        if mode == 3:
            return '{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"i":0},{"t":"p","w":39,"h":24,"x":41,"y":0,"i":1},]}}'
        if mode == 4:
            return rng.choice([
                '{"V":2 "L":{}}',
                '{"V" 2}',
                '{"V":}',
                '{"V":,}',
                '{"V":]}',
                '{"V"::}',
            ])
        if mode == 5:
            return '{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"i":0}{"t":"p","w":39,"h":24,"x":41,"y":0,"i":1}]}}'
        return rng.choice([
            '{"V":9,"L":1,"bad":"\\a"}',
            '{"V":2,"L":1,"bad":\x01}',
            '{"V":2,"V":2,"bad":"unterminated',
        ])

    lead = rng.choice(("", " ", "\t", "\r", "\x0b", "\x0c"))
    return lead + rng.choice([
        "{",
        "{}",
        "{not json}",
        "{123}",
        "{true}",
        "{{}}",
        "{[]}",
        "{:}",
        "{,}",
        "{/}",
        "{\x01}",
        "{   ",
        "{V:2}",
        "{===}",
        "{a,b,c}",
        "{\x7f}",
        "{\udcff}",
        '{"V":2,"L":{"t":"\udcff","w":80,"h":24,"x":0,"y":0,"i":0}}',
        '{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0},"k":12345\udcff}',
        '{"a":}',
        '{"" : 1}',
        '{"a":1 2}',
        "{garbage with spaces and 1234567890}",
    ])


def random_step(rng, state, layouts, with_json=False, json_history=None, other_layouts=None):
    panes = [row.split(":") for row in state["panes"]]
    pane = rng.choice(panes)
    pane_id, width, height = pane[1], int(pane[4]), int(pane[5])
    if with_json:
        focus_roll = rng.random()
        if len(panes) > 1 and state.get("last_stack") and focus_roll < 0.08:
            head = state["last_stack"][0]
            return ["last-pane", "-t", "w"], [f"select {head}"], False
        if focus_roll < 0.16:
            return ["select-pane", "-t", f"%{pane_id}"], [f"select {pane_id}"], False
    if len(panes) > 1:
        reorder = rng.random()
        swap_cut = 0.08 if with_json else 0.06
        rotate_cut = 0.15 if with_json else 0.12
        if reorder < swap_cut:
            other_id = rng.choice([row[1] for row in panes if row[1] != pane_id])
            detached = True if not with_json else (rng.random() < 0.5)
            argv = ["swap-pane"]
            if detached:
                argv.append("-d")
            argv += ["-s", f"%{pane_id}", "-t", f"%{other_id}"]
            lines = (
                [f"detached {'on' if detached else 'off'}", f"swap {pane_id} {other_id}"]
                if with_json
                else [f"swap {pane_id} {other_id}"]
            )
            return argv, lines, False
        if reorder < rotate_cut:
            direction = rng.choice("UD")
            lines = (
                ["detached off", f"rotate {direction}"]
                if with_json
                else [f"rotate {direction}"]
            )
            return ["rotate-window", f"-{direction}"], lines, False
    if with_json and rng.random() < 0.25:
        layout = random_json_layout(rng, state, json_history or [], other_layouts or {})
        return ["select-layout", "-t", "w", layout], [f"select-layout {layout}"], False
    if rng.random() < 0.10:
        candidates = layouts[len(panes)]
        if len(layouts) > 1 and rng.random() < 0.25:
            candidates = layouts[rng.choice(list(layouts))]
        layout = rng.choice(candidates)
        if rng.random() < 0.30:
            if rng.random() < 0.5:
                layout = ("1" if layout[0] == "0" else "0") + layout[1:]
            else:
                layout += "!"
        elif with_json:
            unary_roll = rng.random()
            if unary_roll < 0.12:
                if (len(panes) + 1) in layouts:
                    layout = wrap_last_leaf_unary(
                        rng.choice(layouts[len(panes) + 1]), rng.choice(("{}", "[]"))
                    )
            elif unary_roll < 0.16:
                layout = wrap_last_leaf_unary(
                    rng.choice(layouts[len(panes)]), rng.choice(("{}", "[]"))
                )
        return ["select-layout", "-t", "w", layout], [f"select-layout {layout}"], False
    roll = rng.random()
    if roll < 0.06:
        preset = rng.choice(PRESETS)
        return ["select-layout", "-t", f"%{pane_id}", preset], [f"preset {preset}"], False
    if roll < 0.12:
        return ["select-layout", "-t", f"%{pane_id}", "-E"], [f"spread {pane_id}"], False
    if len(panes) > 1 and roll < 0.24:
        return ["kill-pane", "-t", f"%{pane_id}"], [f"kill {pane_id}"], False
    if roll < 0.60:
        horizontal = rng.random() < 0.5
        before = rng.random() < 0.25
        full = rng.random() < 0.15
        extent = (state["wsx"] if horizontal else state["wsy"]) if full else (
            width if horizontal else height
        )
        detached = True if not with_json else (rng.random() < 0.4)
        argv = ["split-window"]
        if detached:
            argv.append("-d")
        argv.append("-h" if horizontal else "-v")
        if before:
            argv.append("-b")
        if full:
            argv.append("-f")
        kind = rng.random()
        size = "-"
        if kind < 0.30:
            cells = rng.choice([0, 1, 2, rng.randint(0, extent + 3), rng.randint(0, 2 * extent + 5)])
            argv += ["-l", str(cells)]
            size = f"c{cells}"
        elif kind < 0.42:
            percent = rng.randint(0, 100)
            argv += ["-p", str(percent)]
            size = f"p{percent}"
        elif kind < 0.55:
            percent = rng.randint(0, 150)
            argv += ["-l", f"{percent}%"]
            size = f"p{percent}"
        argv += ["-t", f"%{pane_id}"]
        axis = "h" if horizontal else "v"
        side = "b" if before else "a"
        line = f"splitfull {axis} {side} {size}" if full else f"split {pane_id} {axis} {side} {size}"
        lines = [f"detached {'on' if detached else 'off'}", line] if with_json else [line]
        return argv, lines, True
    if roll < 0.80:
        flag = rng.choice("LRUD")
        amount = rng.choice([1, 1, 2, 3, rng.randint(0, 12), rng.randint(0, 60), 500])
        signed = -amount if flag in "LU" else amount
        axis = "h" if flag in "LR" else "v"
        return (
            ["resize-pane", "-t", f"%{pane_id}", f"-{flag}", str(amount)],
            [f"resize {pane_id} {axis} {signed}"],
            False,
        )
    if roll < 0.95:
        horizontal = rng.random() < 0.5
        extent = state["wsx"] if horizontal else state["wsy"]
        if rng.random() < 0.7:
            text = str(rng.choice([0, 1, 2, rng.randint(0, extent + 5)]))
        else:
            text = f"{rng.randint(0, 120)}%"
        axis = "h" if horizontal else "v"
        return (
            ["resize-pane", "-t", f"%{pane_id}", "-x" if horizontal else "-y", text],
            [f"resizeto {pane_id} {axis} {size_token(text)}"],
            False,
        )
    sx = rng.choice([rng.randint(1, 30), rng.randint(1, 240), state["wsx"]])
    sy = rng.choice([rng.randint(1, 12), rng.randint(1, 70), state["wsy"]])
    if roll < 0.97:
        invalid = rng.choice([0, 10001, 20000])
        if rng.random() < 0.5:
            sx = invalid
        else:
            sy = invalid
    return ["resize-window", "-t", "w", "-x", str(sx), "-y", str(sy)], [f"window {sx} {sy}"], False


def command_tag(argv):
    name = argv[0]
    if name == "split-window":
        return "split-window-d" if "-d" in argv[1:] else "split-window"
    if name == "swap-pane":
        return "swap-pane-d" if "-d" in argv[1:] else "swap-pane"
    if name == "select-layout":
        if "-E" in argv[1:]:
            return "spread"
        if argv[-1] in PRESETS:
            return "preset"
        if is_json_layout(argv[-1]):
            return "select-layout-json"
        return "select-layout"
    if name == "resize-pane":
        if "-x" in argv[1:] or "-y" in argv[1:]:
            return "resize-pane-to"
        return "resize-pane"
    return name


def run_random(job):
    tmux_bin, model_exe, scratch, seed, steps, with_json, tmux_only, known_rules, other_layouts = job
    rng = random.Random(seed)
    size = rng.choice(
        [(80, 24), (80, 24), (120, 40), (200, 60), (20, 8), (9, 5), (3, 3), (40, 12), (237, 63),
         (rng.randint(1, 250), rng.randint(1, 80))]
    )
    tmux = start_server(tmux_bin, scratch, size)
    pane_base_index = 0
    if with_json and rng.random() < 0.30:
        pane_base_index = rng.choice([1, 2, 5, 10, 100, 65535, rng.randint(1, 65535)])
        tmux.must("set-option", "-t", "w", "pane-base-index", str(pane_base_index))
    model = None if tmux_only else Model(model_exe)
    history = []
    layouts = {}
    json_history = []
    result = {"seed": seed, "size": size, "steps": 0, "select_layout_steps": 0,
              "select_layout_refusals": 0, "resize_window_steps": 0,
              "resize_window_refusals": 0, "mismatch": None, "ended": None}
    if with_json or tmux_only:
        result["pane_base_index"] = pane_base_index
        result["empty_json_steps"] = 0
        result["empty_json"] = []
        result["invalid_json_steps"] = 0
        result["last_gap_steps"] = 0
        result["json_select_steps"] = 0
        result["json_select_accepted"] = 0
        result["json_select_refusals"] = 0
        result["command_counts"] = {}
    try:
        state = tmux.state("w", with_json=with_json)
        got = None
        if model is not None:
            got = model.send(f"init {size[0]} {size[1]}")
            reasons = []
            if not same(got, state):
                reasons.append("geometry")
            if with_json:
                got_hex = model.json_hex(state["pane_base_index"])
                got["json"] = decode_hex(got_hex)
                got["json_hex"] = got_hex
                if not same_json(got_hex, state["json"]):
                    reasons.append("json")
            if reasons:
                known_name = match_known(known_rules, reasons, "init", state, got)
                if known_name is not None:
                    result["ended"] = {
                        "kind": "known",
                        "name": known_name,
                        "step": 0,
                        "reasons": reasons,
                        "history": history,
                        "tmux": state,
                        "model": got,
                    }
                    return result
                mismatch = {"step": 0, "history": history, "tmux": state, "model": got}
                if with_json:
                    mismatch["reasons"] = reasons
                result["mismatch"] = mismatch
                return result
        if with_json and state["json"] == "":
            result["empty_json_steps"] += 1
            result["empty_json"].append({"step": 0, "cmd": "init", "history": [], "canon": state["canon"]})
        for _ in range(steps):
            candidate = layouts.setdefault(len(state["ids"]), [])
            if state["canon"] not in candidate:
                candidate.append(state["canon"])
            if with_json and state.get("json") and state["json"] not in json_history:
                json_history.append(state["json"])
            argv, lines, is_split = random_step(
                rng, state, layouts, with_json=with_json,
                json_history=json_history, other_layouts=other_layouts,
            )
            is_window_resize = argv[0] == "resize-window"
            is_select_layout = lines[-1].startswith("select-layout ")
            is_json_select = is_select_layout and is_json_layout(argv[-1])
            before, previous = state, got
            done = tmux.run(*argv)
            tmux_err = strip_trailing_nl(done.stderr)
            history.append(" ".join(argv))
            if with_json or tmux_only:
                tag = command_tag(argv)
                result["command_counts"][tag] = result["command_counts"].get(tag, 0) + 1
            if model is not None:
                for line in lines:
                    got = model.send(line)
            state = tmux.state("w", with_json=with_json)
            result["steps"] += 1
            reasons = []
            if model is not None and got["status"] == "undefined" and not is_window_resize:
                result["ended"] = {
                    "kind": "undefined",
                    "step": result["steps"],
                    "history": history,
                    "tmux_exit": done.returncode,
                    "tmux_stderr": tmux_err,
                    "tmux_alive": state is not None,
                }
                return result
            if model is not None and got["status"] == "outside":
                result["ended"] = {
                    "kind": "outside",
                    "step": result["steps"],
                    "history": history,
                    "tmux_exit": done.returncode,
                    "tmux_stderr": tmux_err,
                    "tmux_alive": state is not None,
                }
                return result
            if state is None:
                if model is None:
                    result["ended"] = {
                        "kind": "tmux_exit",
                        "step": result["steps"],
                        "history": history,
                        "tmux_exit": done.returncode,
                        "tmux_stderr": tmux_err,
                        "tmux_alive": False,
                    }
                    return result
                result["mismatch"] = {
                    "step": result["steps"],
                    "reasons": ["tmux state unavailable: " + tmux.error],
                    "history": history,
                    "tmux_exit": done.returncode,
                    "tmux_stderr": tmux_err,
                    "tmux": {"canon": "-", "panes": []},
                    "model": got,
                }
                return result
            if with_json:
                if state["json"] == "":
                    result["empty_json_steps"] += 1
                    result["empty_json"].append({
                        "step": result["steps"],
                        "cmd": history[-1],
                        "history": list(history),
                        "tmux_exit": done.returncode,
                        "tmux_stderr": tmux_err,
                        "before_canon": before["canon"],
                        "after_canon": state["canon"],
                    })
                if state["json_invalid"]:
                    result["invalid_json_steps"] += 1
                if state["last_gap"]:
                    result["last_gap_steps"] += 1
            if is_window_resize:
                refused = done.returncode != 0
                result["resize_window_steps"] += 1
                result["resize_window_refusals"] += refused
            if is_select_layout:
                result["select_layout_steps"] += 1
                result["select_layout_refusals"] += done.returncode != 0
                if is_json_select and (with_json or tmux_only):
                    result["json_select_steps"] += 1
                    if done.returncode == 0:
                        result["json_select_accepted"] += 1
                    else:
                        result["json_select_refusals"] += 1
            if model is not None:
                if not same(got, state):
                    reasons.append("geometry")
                if with_json:
                    got_hex = model.json_hex(state["pane_base_index"])
                    got["json"] = decode_hex(got_hex)
                    got["json_hex"] = got_hex
                    if not same_json(got_hex, state["json"]):
                        reasons.append("json")
                if is_split and (done.returncode != 0) != (got["status"] == "noop"):
                    reasons.append("split status")
                if is_window_resize:
                    refused = done.returncode != 0
                    if got["status"] != ("noop" if refused else "ok"):
                        reasons.append("resize-window status")
                    if refused and state != before:
                        reasons.append("tmux changed state after refusing resize-window")
                    if got["status"] == "noop" and not same(got, previous):
                        reasons.append("model changed layout after refusing resize-window")
                if is_select_layout:
                    if (done.returncode != 0) != (got["status"] == "noop"):
                        reasons.append("select-layout status")
                    elif is_json_select:
                        expected_err = got["error"] or ""
                        if done.returncode != 0 and tmux_err != expected_err:
                            reasons.append("select-layout error")
                        elif done.returncode == 0 and (tmux_err != "" or got["error"] is not None):
                            reasons.append("select-layout error")
                if reasons:
                    known_name = match_known(
                        known_rules, reasons, history[-1], state, got,
                        tmux_exit=done.returncode, tmux_stderr=tmux_err, before=before,
                    )
                    if known_name is not None:
                        result["ended"] = {
                            "kind": "known",
                            "name": known_name,
                            "step": result["steps"],
                            "reasons": reasons,
                            "history": history,
                            "tmux_exit": done.returncode,
                            "tmux_stderr": tmux_err,
                            "tmux": state,
                            "model": got,
                        }
                        return result
                    result["mismatch"] = {
                        "step": result["steps"],
                        "reasons": reasons,
                        "history": history,
                        "tmux_exit": done.returncode,
                        "tmux_stderr": tmux_err,
                        "tmux": state,
                        "model": got,
                    }
                    return result
                if not got["tiled"]:
                    result["ended"] = {
                        "kind": "broken",
                        "step": result["steps"],
                        "history": history,
                        "state": state["canon"],
                    }
                    return result
            else:
                tiled = state["json_wf"] if with_json else v1_is_wf(state["canon"])
                if not tiled:
                    result["ended"] = {
                        "kind": "broken",
                        "step": result["steps"],
                        "history": history,
                        "state": state["canon"],
                        "json": state.get("json"),
                    }
                    return result
        return result
    finally:
        if model is not None:
            model.close()
        tmux.stop()


def parse_flags(spec, argv):
    kinds = {}
    index = 0
    while index < len(spec):
        flag = spec[index]
        index += 1
        kind = 0
        while index < len(spec) and spec[index] == ":":
            kind += 1
            index += 1
        kinds[flag] = kind
    flags = {}
    position = 0
    while position < len(argv):
        word = argv[position]
        if not word.startswith("-") or word == "-":
            break
        position += 1
        if word == "--":
            break
        text = word[1:]
        offset = 0
        while offset < len(text):
            flag = text[offset]
            offset += 1
            if flag not in kinds:
                return None
            if kinds[flag] == 0:
                flags[flag] = True
                continue
            rest = text[offset:]
            if rest:
                flags[flag] = rest
            elif position == len(argv):
                if kinds[flag] != 2:
                    return None
                flags[flag] = None
            else:
                following = argv[position]
                looks_like_flag = (
                    len(following) > 1
                    and following[0] == "-"
                    and (following[1] == "-" or following[1].isalpha())
                )
                if kinds[flag] == 2 and looks_like_flag:
                    flags[flag] = None
                else:
                    flags[flag] = following
                    position += 1
            break
    return flags, argv[position:]


def is_number(text, allow_percent=False, allow_negative=False):
    if allow_percent and text.endswith("%"):
        text = text[:-1]
    if allow_negative and text.startswith("-"):
        text = text[1:]
    return text.isdigit()


def preset_request(name, flags, positional):
    if name == "next-layout" or "n" in flags:
        return "next-layout" if name == "select-layout" or not positional else None
    if name == "previous-layout" or "p" in flags:
        return "previous-layout" if name == "select-layout" or not positional else None
    if "E" in flags:
        return "spread"
    if "o" in flags or len(positional) > 1:
        return None
    if not positional:
        return "repeat"
    argument = positional[0]
    if argument in PRESETS:
        return argument
    matches = [preset for preset in PRESETS if preset.startswith(argument)]
    return matches[0] if len(matches) == 1 else None


def selected_preset(request, last):
    if request == "repeat":
        return last
    if request == "next-layout":
        return PRESETS[0] if last is None else PRESETS[(PRESETS.index(last) + 1) % len(PRESETS)]
    if request == "previous-layout":
        return PRESETS[-1] if last is None else PRESETS[PRESETS.index(last) - 1]
    return request


def preset_size_token(text):
    if not re.fullmatch(r"\s*(?:\+?[0-9]+|-0+)%?", text, flags=re.ASCII):
        return "-"
    number = text.removesuffix("%").lstrip().lstrip("+-").lstrip("0") or "0"
    if len(number) > 10:
        return "-"
    return ("p" if text.endswith("%") else "c") + number


def translate(
    name, flags, positional, pane_id, state, source_id=None, request=None, preset=None, with_json=False
):
    if name in PRESET_COMMANDS:
        if request == "spread":
            return [f"spread {pane_id}"]
        if request is not None:
            if preset is None:
                return []
            *sizes, max_columns = state["preset_options"]
            options = " ".join([*(preset_size_token(size) for size in sizes), max_columns])
            return [f"preset-options {options}", f"preset {preset}"]
        if name != "select-layout":
            return None
    if name == "split-window":
        axis = "h" if "h" in flags else "v"
        side = "b" if "b" in flags else "a"
        size = "-"
        if "l" in flags:
            if not is_number(flags["l"], allow_percent=True):
                return None
            size = size_token(flags["l"])
        elif "p" in flags:
            if not is_number(flags["p"]) or int(flags["p"]) > 100:
                return None
            size = "p" + flags["p"]
        line = f"splitfull {axis} {side} {size}" if "f" in flags else f"split {pane_id} {axis} {side} {size}"
        if with_json:
            return [f"detached {'on' if 'd' in flags else 'off'}", line]
        return [line]
    if name == "kill-pane":
        return [f"kill {pane_id}"]
    if name == "select-pane":
        if positional:
            return None
        if "l" in flags:
            if state.get("last_stack"):
                return [f"select {state['last_stack'][0]}"]
            return None
        return [f"select {pane_id}"]
    if name == "last-pane":
        if positional:
            return None
        if state.get("last_stack"):
            return [f"select {state['last_stack'][0]}"]
        return None
    if name == "select-layout":
        if len(positional) != 1:
            return None
        layout = positional[0]
        if (layout in LAYOUT_PRESETS
                or sum(preset.startswith(layout) for preset in LAYOUT_PRESETS) == 1):
            return None
        if layout.lstrip().startswith("{"):
            if not with_json or not is_json_layout(layout) or "\n" in layout:
                return None
            return [f"select-layout {layout}"]
        return [f"select-layout {layout}"]
    if name == "resize-window":
        if positional:
            return None
        sx, sy = flags.get("x", str(state["wsx"])), flags.get("y", str(state["wsy"]))
        if not (is_number(sx) and is_number(sy)):
            return None
        if not (1 <= int(sx) <= 10000 and 1 <= int(sy) <= 10000):
            return None
        return [f"window {sx} {sy}"]
    if name == "swap-pane":
        if positional or not source_id:
            return None
        line = f"swap {source_id} {pane_id}"
        if with_json:
            return [f"detached {'on' if 'd' in flags else 'off'}", line]
        return [line]
    if name == "rotate-window":
        if positional:
            return None
        direction = "D" if "D" in flags else "U"
        if with_json:
            return ["detached off", f"rotate {direction}"]
        return [f"rotate {direction}"]
    lines = []
    for flag, axis in (("x", "h"), ("y", "v")):
        if flag in flags:
            if not is_number(flags[flag], allow_percent=True):
                return None
            if not flags[flag].endswith("%") and int(flags[flag]) > 10000:
                return None
            lines.append(f"resizeto {pane_id} {axis} {size_token(flags[flag])}")
    for flag in "UDLR":
        if flag not in flags:
            continue
        value = flags[flag]
        if value is None:
            value = positional[0] if positional else "1"
        if not is_number(value, allow_negative=True):
            return None
        amount = int(value)
        axis = "h" if flag in "LR" else "v"
        lines.append(f"resize {pane_id} {axis} {-amount if flag in 'LU' else amount}")
    return lines


def scenario_commands(path):
    for raw in path.read_text(errors="replace").splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith(DIRECTIVES) or OTHER_ONLY.match(line):
            continue
        whitespace_split = False
        for prefix in ("out:", "err:", "tmux-only:"):
            if line.startswith(prefix):
                line = line[len(prefix):].strip()
                whitespace_split = prefix != "tmux-only:"
                break
        if not line or line.startswith(("fmt:", "out:", "err:")):
            continue
        try:
            argv = line.split() if whitespace_split else shlex.split(line)
        except ValueError:
            continue
        if argv:
            yield raw.strip(), argv


def run_corpus(job):
    tmux_bin, model_exe, scratch, path, with_json, tmux_only, known_rules = job
    path = Path(path)
    tmux = start_server(tmux_bin, scratch)
    tmux.must("rename-window", "-t", "w:0", "main")
    model = None if tmux_only else Model(model_exe)
    specs = JSON_SPECS if with_json else SPECS
    modelled_flags = JSON_MODELLED_FLAGS if with_json else MODELLED_FLAGS
    result = {
        "scenario": path.name,
        "lines": 0,
        "replayed": 0,
        "candidates": 0,
        "compared": 0,
        "matched": 0,
        "select_layout_steps": 0,
        "select_layout_refusals": 0,
        "skipped": {},
        "mismatches": [],
        "broken": [],
        "skipped_lines": [],
    }
    if with_json:
        result["empty_json"] = 0
    if known_rules:
        result["known"] = []

    last_presets = {}
    manual_sizes = {}
    manual_known = True

    def skip(reason, text):
        result["skipped"][reason] = result["skipped"].get(reason, 0) + 1
        result["skipped_lines"].append([reason, text])

    try:
        for text, argv in scenario_commands(path):
            result["lines"] += 1
            name = ALIASES.get(argv[0], argv[0])
            if name not in REPLAYED:
                continue
            result["replayed"] += 1
            if name not in specs:
                tmux.run(*argv)
                continue
            result["candidates"] += 1
            parsed = parse_flags(specs[name], argv[1:])
            before = None
            pane_id = None
            source_id = None
            reorders = name in {"swap-pane", "rotate-window"}
            reason = None
            request = None
            preset = None
            if parsed is None:
                reason = "unparsed flags"
            elif set(parsed[0]) - modelled_flags[name] and name not in PRESET_COMMANDS:
                reason = "flags outside the model"
            else:
                target = ["-t", parsed[0]["t"]] if "t" in parsed[0] else []
                found = tmux.run("display-message", "-p", *target, "#{pane_id}\t#{window_id}")
                fields = found.stdout.rstrip("\n").split("\t")
                if found.returncode != 0 or len(fields) != 2 or not all(fields):
                    reason = "target not found"
                else:
                    pane_text, window = fields
                    pane_id = pane_text[1:]
                    before = tmux.state(window, with_json=with_json)
                    if name in PRESET_COMMANDS:
                        request = preset_request(name, *parsed)
                        if request not in (None, "spread"):
                            preset = selected_preset(request, last_presets.get(window))
                    if before is None:
                        reason = "target not found"
                    elif before["issues"]:
                        reason = "state outside the model: " + ", ".join(before["issues"])
                    elif before["manual"] and not (
                        manual_known and before["window"] in manual_sizes
                    ):
                        reason = "state outside the model: requested window size unknown"
            if not reason and name == "swap-pane" and "s" in parsed[0]:
                found = tmux.run("display-message", "-p", "-t", parsed[0]["s"],
                                 "#{pane_id}\t#{window_id}")
                fields = found.stdout.rstrip("\n").split("\t")
                if found.returncode != 0 or len(fields) != 2 or not all(fields):
                    reason = "source not found"
                elif fields[1] != before["window"]:
                    reason = "swap across windows"
                else:
                    source_id = fields[0][1:]
            if not reason and reorders:
                pane_order = [int(row.split(":", 2)[1]) for row in before["panes"]]
                if pane_order != before["ids"]:
                    reason = "state outside the model: pane order differs from layout order"
            done = tmux.run(*argv)
            if preset is not None and done.returncode == 0:
                last_presets[window] = preset
            lines = None
            if not reason:
                lines = translate(
                    name, parsed[0], parsed[1], pane_id, before, source_id, request, preset,
                    with_json=with_json,
                )
                if name in PRESET_COMMANDS and set(parsed[0]) - modelled_flags[name]:
                    reason = "flags outside the model"
                elif lines is None:
                    reason = "arguments outside the model"
                elif name == "split-window" and "E" in parsed[0] and parsed[1] not in ([], [""]):
                    reason = "arguments outside the model"
                elif name == "split-window" and parsed[1] not in ([], [""]) and not before["remain"]:
                    reason = "pane command may exit and close the pane"
            if name == "resize-window":
                if reason:
                    manual_known = False
                elif done.returncode == 0:
                    manual_sizes[before["window"]] = lines[0].split()[1:]
            if reason:
                skip(reason, text)
                continue
            after = tmux.state(before["window"], with_json=with_json)
            if after is None:
                skip("window closed", text)
                continue
            if after["issues"]:
                skip("state outside the model: " + ", ".join(after["issues"]), text)
                continue
            if with_json and (before["json"] == "" or before["active"] is None):
                skip("state outside the model: empty json layout", text)
                continue
            if with_json and not before["json_wf"]:
                skip("state outside the model: not a tiling", text)
                continue
            if model is None:
                before_tiled = before["json_wf"] if with_json else v1_is_wf(before["canon"])
                if not before_tiled:
                    skip("state outside the model: not a tiling", text)
                    continue
                after_tiled = after["json_wf"] if with_json else v1_is_wf(after["canon"])
                if not after_tiled:
                    result["broken"].append(text)
                if with_json and after["json"] == "":
                    result["empty_json"] += 1
                if lines and lines[-1].startswith("select-layout "):
                    result["select_layout_steps"] += 1
                    result["select_layout_refusals"] += done.returncode != 0
                result["compared"] += 1
                result["matched"] += 1
                continue
            created = [pane for pane in after["ids"] if pane not in before["ids"]]
            following = created[0] if created else 999999
            requested = manual_sizes[before["window"]] if before["manual"] else ["-", "-"]
            if name == "resize-window":
                requested = ["-", "-"]
            loaded = model.send(
                f"load {following} {requested[0]} {requested[1]} {before['tokens']} "
                f"order {' '.join(before['order'])}"
            )
            if not same(loaded, before, with_index=False):
                skip("state outside the model: offsets not derived from sizes", text)
                continue
            if not loaded["tiled"]:
                skip("state outside the model: not a tiling", text)
                continue
            if with_json:
                focus_args = [str(before["active"]), *(str(pid) for pid in before["last_stack"])]
                loaded = model.send("focus " + " ".join(focus_args))
            got = loaded
            for line in lines:
                got = model.send(line)
            if got["status"] == "undefined":
                skip("undefined tmux arithmetic", text)
                continue
            if got["status"] == "outside":
                skip("outside the model", text)
                continue
            if not got["tiled"]:
                result["broken"].append(text)
            result["compared"] += 1
            reasons = []
            if not same(got, after, with_index=False):
                reasons.append("geometry")
            if with_json:
                if after["json"] == "":
                    result["empty_json"] += 1
                got_hex = model.json_hex(after["pane_base_index"])
                got["json"] = decode_hex(got_hex)
                got["json_hex"] = got_hex
                if not same_json(got_hex, after["json"]):
                    reasons.append("json")
            if reorders and [row.split(":", 1)[1] for row in got["panes"]] != [
                row.split(":", 1)[1] for row in after["panes"]
            ]:
                reasons.append("pane order")
            if name == "split-window" and (done.returncode != 0) != (got["status"] == "noop"):
                reasons.append("split status")
            tmux_err = strip_trailing_nl(done.stderr)
            if lines and lines[-1].startswith("select-layout "):
                result["select_layout_steps"] += 1
                result["select_layout_refusals"] += done.returncode != 0
                is_json_select = is_json_layout(lines[-1][len("select-layout "):])
                if (done.returncode != 0) != (got["status"] == "noop"):
                    reasons.append("select-layout status")
                elif is_json_select:
                    expected_err = got["error"] or ""
                    if done.returncode != 0 and tmux_err != expected_err:
                        reasons.append("select-layout error")
                    elif done.returncode == 0 and (tmux_err != "" or got["error"] is not None):
                        reasons.append("select-layout error")
            if reasons:
                known_name = match_known(
                    known_rules, reasons, text, after, got,
                    tmux_exit=done.returncode, tmux_stderr=tmux_err,
                )
                if known_name is not None:
                    result["known"].append({"name": known_name, "line": text, "reasons": reasons})
                else:
                    result["mismatches"].append(
                        {
                            "line": text,
                            "reasons": reasons,
                            "model_commands": lines,
                            "tmux_exit": done.returncode,
                            "tmux_stderr": tmux_err,
                            "before": before["canon"],
                            "tmux": after,
                            "model": got,
                        }
                    )
            else:
                result["matched"] += 1
        return result
    finally:
        if model is not None:
            model.close()
        tmux.stop()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux"))
    parser.add_argument("--model", default=str(REPO / ".lake/build/bin/tmuxspec-layout"))
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--steps", type=int, default=40)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--corpus")
    parser.add_argument("--json", action="store_true")
    parser.add_argument("--tmux-only", action="store_true")
    parser.add_argument("--skip-known")
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    parser.add_argument("--out", default=str(REPO / "compat/results"))
    args = parser.parse_args()

    args.tmux, reference = check_reference(args.tmux)
    known_rules = load_known(args.skip_known)
    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    failed = False
    with tempfile.TemporaryDirectory(prefix="tmuxspec-") as scratch:
        with concurrent.futures.ProcessPoolExecutor(args.jobs) as pool:
            if args.random:
                other_layouts = (
                    build_other_json_layouts(args.tmux, scratch, args.seed)
                    if args.json
                    else {}
                )
                jobs = [
                    (
                        args.tmux, args.model, scratch, args.seed + index, args.steps,
                        args.json, args.tmux_only, known_rules, other_layouts,
                    )
                    for index in range(args.random)
                ]
                results = list(pool.map(run_random, jobs))
                steps = sum(result["steps"] for result in results)
                bad = [result for result in results if result["mismatch"]]
                known = [
                    result for result in results
                    if result["ended"] and result["ended"]["kind"] == "known"
                ]
                outside = [
                    result for result in results
                    if result["ended"] and result["ended"]["kind"] == "outside"
                ]
                broken = [
                    result for result in results
                    if result["ended"] and result["ended"]["kind"] == "broken"
                ]
                undefined = [
                    result for result in results
                    if result["ended"] and result["ended"]["kind"] == "undefined"
                ]
                exited = [
                    result for result in results
                    if result["ended"] and result["ended"]["kind"] == "tmux_exit"
                ]
                payload = {
                    **reference,
                    "seeds": [args.seed],
                    "tmux_only": args.tmux_only,
                    "json": args.json,
                    "sequences": len(results),
                    "steps": steps,
                    "select_layout_steps": sum(r["select_layout_steps"] for r in results),
                    "select_layout_refusals": sum(r["select_layout_refusals"] for r in results),
                    "resize_window_steps": sum(r["resize_window_steps"] for r in results),
                    "resize_window_refusals": sum(r["resize_window_refusals"] for r in results),
                    "first_seed": args.seed,
                    "steps_per_sequence": args.steps,
                    "mismatched_sequences": len(bad),
                    "sequences_ended_by_broken_tiling": len(broken),
                    "sequences_ended_by_undefined_arithmetic": len(undefined),
                    "undefined_with_tmux_exit": sum(
                        1 for result in undefined if not result["ended"]["tmux_alive"]
                    ),
                    "mismatches": bad,
                    "broken": broken[:5],
                    "undefined": undefined[:5],
                }
                if args.json or args.tmux_only:
                    command_counts = {}
                    for result in results:
                        for tag, count in result["command_counts"].items():
                            command_counts[tag] = command_counts.get(tag, 0) + count
                    empty_json = [
                        {"seed": result["seed"], "size": result["size"], **entry}
                        for result in results
                        for entry in result["empty_json"]
                    ]
                    empty_json_steps = sum(r["empty_json_steps"] for r in results)
                    payload["pane_base_index_sequences"] = sum(
                        1 for r in results if r["pane_base_index"] != 0
                    )
                    payload["empty_json_steps"] = empty_json_steps
                    payload["invalid_json_steps"] = sum(r["invalid_json_steps"] for r in results)
                    payload["last_gap_steps"] = sum(r["last_gap_steps"] for r in results)
                    payload["json_select_steps"] = sum(r["json_select_steps"] for r in results)
                    payload["json_select_accepted"] = sum(
                        r["json_select_accepted"] for r in results
                    )
                    payload["json_select_refusals"] = sum(
                        r["json_select_refusals"] for r in results
                    )
                    payload["outside_sequences"] = len(outside)
                    payload["outside"] = outside[:5]
                    payload["command_counts"] = dict(sorted(command_counts.items()))
                    payload["empty_json"] = empty_json[:20]
                    if args.tmux_only:
                        payload["sequences_ended_by_tmux_exit"] = len(exited)
                        payload["tmux_exit"] = exited[:5]
                if args.skip_known:
                    known_by_name = {}
                    for result in known:
                        name = result["ended"]["name"]
                        known_by_name[name] = known_by_name.get(name, 0) + 1
                    payload["known_sequences"] = len(known)
                    payload["known_by_name"] = dict(sorted(known_by_name.items()))
                    payload["known"] = known[:10]
                (out / "random.json").write_text(json.dumps(payload, indent=1) + "\n")
                known_part = f", {len(known)} known" if args.skip_known else ""
                outside_part = f", {len(outside)} outside" if outside else ""
                if args.tmux_only:
                    if args.json:
                        print(
                            f"random (tmux-only, json): {len(results)} sequences, {steps} steps, "
                            f"{payload['json_select_steps']} json select "
                            f"({payload['json_select_accepted']} accepted), "
                            f"{payload['empty_json_steps']} empty json, "
                            f"{len(broken)} ended in a broken tiling, "
                            f"{len(exited)} ended with the tmux server gone"
                        )
                    else:
                        print(
                            f"random (tmux-only): {len(results)} sequences, {steps} steps, "
                            f"{len(broken)} ended in a broken tiling, "
                            f"{len(exited)} ended with the tmux server gone"
                        )
                elif args.json:
                    json_bad = sum(
                        1 for r in bad if "json" in r["mismatch"].get("reasons", [])
                    )
                    print(
                        f"random: {len(results)} sequences, {steps} steps, {len(bad)} mismatched "
                        f"({json_bad} json){known_part}{outside_part}, "
                        f"{payload['json_select_steps']} json select "
                        f"({payload['json_select_accepted']} accepted), "
                        f"{payload['empty_json_steps']} empty json, "
                        f"{len(broken)} ended in a broken tiling tmux and the model agree on, "
                        f"{len(undefined)} ended in undefined tmux arithmetic "
                        f"({sum(1 for result in undefined if not result['ended']['tmux_alive'])} "
                        "with the tmux server gone)"
                    )
                else:
                    print(
                        f"random: {len(results)} sequences, {steps} steps, {len(bad)} mismatched"
                        f"{known_part}, "
                        f"{len(broken)} ended in a broken tiling tmux and the model agree on, "
                        f"{len(undefined)} ended in undefined tmux arithmetic "
                        f"({sum(1 for result in undefined if not result['ended']['tmux_alive'])} "
                        "with the tmux server gone)"
                    )
                for result in bad[:10]:
                    mismatch = result["mismatch"]
                    print(f"  seed {result['seed']} size {result['size']} step {mismatch['step']} ({', '.join(mismatch.get('reasons', []))})")
                    print(f"    last: {mismatch['history'][-1]!r}" if mismatch["history"] else "    last: init")
                    print(f"    tmux:  {mismatch['tmux']['canon']}")
                    print(f"    model: {mismatch['model']['canon']} ({mismatch['model']['status']})")
                    if args.json and "json" in mismatch.get("reasons", []):
                        print(f"    tmux json:  {mismatch['tmux'].get('json', '')!r}")
                        print(f"    model json: {mismatch['model'].get('json')!r}")
                    if any(r in mismatch.get("reasons", []) for r in ("select-layout status", "select-layout error")):
                        print(f"    tmux err ({mismatch.get('tmux_exit')}): {mismatch.get('tmux_stderr', '')!r}")
                        print(f"    model err ({mismatch['model']['status']}): {mismatch['model'].get('error')!r}")
                failed = failed or bool(bad)
            if args.corpus:
                paths = sorted(str(path) for path in Path(args.corpus).rglob("*.txt"))
                jobs = [
                    (
                        args.tmux, args.model, scratch, path, args.json, args.tmux_only,
                        known_rules,
                    )
                    for path in paths
                ]
                results = list(pool.map(run_corpus, jobs))
                skipped = {}
                for result in results:
                    for reason, count in result["skipped"].items():
                        skipped[reason] = skipped.get(reason, 0) + count
                totals = {
                    key: sum(result[key] for result in results)
                    for key in (
                        "lines", "replayed", "candidates", "compared", "matched",
                        "select_layout_steps", "select_layout_refusals",
                    )
                }
                bad = [result for result in results if result["mismatches"]]
                payload = {
                    **reference,
                    "seeds": [],
                    "tmux_only": args.tmux_only,
                    "json": args.json,
                    "scenarios": len(results),
                    "scenarios_with_compared_steps": sum(
                        1 for result in results if result["compared"]
                    ),
                    **totals,
                    "skipped": skipped,
                    "mismatched_steps": sum(len(result["mismatches"]) for result in bad),
                    "mismatches": [
                        {"scenario": result["scenario"], "steps": result["mismatches"]}
                        for result in bad
                    ],
                    "broken_tilings_reproduced": [
                        [result["scenario"], line]
                        for result in results
                        for line in result["broken"]
                    ],
                    "skipped_lines": [
                        [result["scenario"], *entry]
                        for result in results
                        for entry in result["skipped_lines"]
                    ],
                }
                if args.json:
                    payload["empty_json"] = sum(r["empty_json"] for r in results)
                known_steps = sum(len(r.get("known", [])) for r in results)
                if args.skip_known:
                    known_by_name = {}
                    for result in results:
                        for entry in result.get("known", []):
                            name = entry["name"]
                            known_by_name[name] = known_by_name.get(name, 0) + 1
                    payload["known_steps"] = known_steps
                    payload["known_by_name"] = dict(sorted(known_by_name.items()))
                (out / "corpus.json").write_text(json.dumps(payload, indent=1) + "\n")
                known_part = f", {known_steps} known" if args.skip_known else ""
                if args.tmux_only:
                    if args.json:
                        print(
                            f"corpus (tmux-only, json): {len(results)} scenarios, "
                            f"{totals['candidates']} layout command steps, "
                            f"{totals['compared']} eligible, {payload['empty_json']} empty json"
                        )
                    else:
                        print(
                            f"corpus (tmux-only): {len(results)} scenarios, "
                            f"{totals['candidates']} layout command steps, "
                            f"{totals['compared']} eligible"
                        )
                elif args.json:
                    print(
                        f"corpus: {len(results)} scenarios, {totals['candidates']} layout command "
                        f"steps, {totals['compared']} compared, {totals['matched']} matched"
                        f"{known_part}, {payload['empty_json']} empty json"
                    )
                else:
                    print(
                        f"corpus: {len(results)} scenarios, {totals['candidates']} layout command "
                        f"steps, {totals['compared']} compared, {totals['matched']} matched"
                        f"{known_part}"
                    )
                for reason, count in sorted(skipped.items()):
                    print(f"  skipped {count}: {reason}")
                for result in bad:
                    for mismatch in result["mismatches"]:
                        print(f"  MISMATCH {result['scenario']}: {mismatch['line']}")
                        print(f"    before: {mismatch['before']}")
                        print(f"    tmux:   {mismatch['tmux']['canon']}")
                        print(f"    model:  {mismatch['model']['canon']} ({mismatch['model']['status']})")
                        if args.json and "json" in mismatch.get("reasons", []):
                            print(f"    tmux json:  {mismatch['tmux'].get('json', '')!r}")
                            print(f"    model json: {mismatch['model'].get('json')!r}")
                failed = failed or bool(bad)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
