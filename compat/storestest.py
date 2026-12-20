#!/usr/bin/env python3
import argparse
import concurrent.futures
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from reference import check_reference

HERE = Path(__file__).resolve().parent
REPO = HERE.parent

DEFAULT_MODELS = {
    "env": str(Path.home() / "work/store-env/.lake/build/bin/tmuxspec-env"),
    "buffers": str(Path.home() / "work/store-buffers/.lake/build/bin/tmuxspec-buffers"),
    "keys": str(Path.home() / "work/store-keys/.lake/build/bin/tmuxspec-keys"),
}

KEYC_META = 0x00100000000000
KEYC_CTRL = 0x00200000000000
KEYC_SHIFT = 0x00400000000000
KEYC_LITERAL = 0x01000000000000
KEYC_KEYPAD = 0x02000000000000
KEYC_CURSOR = 0x04000000000000
KEYC_IMPLIED_META = 0x08000000000000
KEYC_MASK_TYPE = 0x0000FF00000000
KEYC_MASK_MODIFIERS = 0x00FF0000000000
KEYC_MASK_FLAGS = 0xFF000000000000
KEYC_MASK_KEY = 0x0000FFFFFFFFFF
KEYC_USER = 0x100000000
KEYC_NONE = 0x200000000
KEYC_PASTE_START = KEYC_NONE + 5
KEYC_PASTE_END = KEYC_NONE + 6
KEYC_BSPACE = KEYC_NONE + 7
KEYC_F1 = KEYC_NONE + 8
KEYC_F2 = KEYC_NONE + 9
KEYC_F3 = KEYC_NONE + 10
KEYC_F4 = KEYC_NONE + 11
KEYC_F5 = KEYC_NONE + 12
KEYC_F6 = KEYC_NONE + 13
KEYC_F7 = KEYC_NONE + 14
KEYC_F8 = KEYC_NONE + 15
KEYC_F9 = KEYC_NONE + 16
KEYC_F10 = KEYC_NONE + 17
KEYC_F11 = KEYC_NONE + 18
KEYC_F12 = KEYC_NONE + 19
KEYC_IC = KEYC_NONE + 20
KEYC_DC = KEYC_NONE + 21
KEYC_HOME = KEYC_NONE + 22
KEYC_END = KEYC_NONE + 23
KEYC_NPAGE = KEYC_NONE + 24
KEYC_PPAGE = KEYC_NONE + 25
KEYC_BTAB = KEYC_NONE + 26
KEYC_UP = KEYC_NONE + 27
KEYC_DOWN = KEYC_NONE + 28
KEYC_LEFT = KEYC_NONE + 29
KEYC_RIGHT = KEYC_NONE + 30
KEYC_KP_SLASH = KEYC_NONE + 31
KEYC_KP_STAR = KEYC_NONE + 32
KEYC_KP_MINUS = KEYC_NONE + 33
KEYC_KP_SEVEN = KEYC_NONE + 34
KEYC_KP_EIGHT = KEYC_NONE + 35
KEYC_KP_NINE = KEYC_NONE + 36
KEYC_KP_PLUS = KEYC_NONE + 37
KEYC_KP_FOUR = KEYC_NONE + 38
KEYC_KP_FIVE = KEYC_NONE + 39
KEYC_KP_SIX = KEYC_NONE + 40
KEYC_KP_ONE = KEYC_NONE + 41
KEYC_KP_TWO = KEYC_NONE + 42
KEYC_KP_THREE = KEYC_NONE + 43
KEYC_KP_ENTER = KEYC_NONE + 44
KEYC_KP_ZERO = KEYC_NONE + 45
KEYC_KP_PERIOD = KEYC_NONE + 46
KEYC_MOUSE = KEYC_NONE + 49

CMD_SPECS = {
    "set-environment": ("setenv", "Fhgrt:u", True, ("set-env", "set-environ")),
    "show-environment": ("showenv", "hgst:", False, ("show-env", "show-environ")),
    "set-buffer": ("setb", "ab:t:n:w", True, ("set-buf", "set-buff")),
    "delete-buffer": ("deleteb", "b:", True, ("delete-buf", "delete-buff")),
    "show-buffer": ("showb", "b:", False, ("show-buf", "show-buff")),
    "list-buffers": ("lsb", "F:f:O:r", False, ("list-buf", "list-buff")),
    "load-buffer": ("loadb", "b:t:w", True, ("load-buf", "load-buff")),
    "save-buffer": ("saveb", "ab:", False, ("save-buf", "save-buff")),
    "paste-buffer": ("pasteb", "db:prSs:t:", True, ("paste-buf", "paste-buff")),
    "bind-key": ("bind", "nrN:T:", True, ("bind-k", "bind-ke")),
    "unbind-key": ("unbind", "anqT:", True, ("unbind-k", "unbind-ke")),
    "list-keys": ("lsk", "1aF:NO:P:rT:", False, ("list-k", "list-ke")),
    "send-keys": ("send", "c:FHKlMN:Rt:X", False, ("send-k", "send-ke")),
    "send-prefix": (None, "2t:", False, ("send-p", "send-pr")),
}

READER_SOURCE = (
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


def parse_flag_template(template):
    booleans = set()
    valued = set()
    i = 0
    while i < len(template):
        ch = template[i]
        i += 1
        if i < len(template) and template[i] == ":":
            valued.add(ch)
            while i < len(template) and template[i] == ":":
                i += 1
        else:
            booleans.add(ch)
    return booleans, valued


CMD_FLAGS = {name: parse_flag_template(spec[1]) for name, spec in CMD_SPECS.items()}
CMD_LOOKUP = {}
for _name, _spec in CMD_SPECS.items():
    CMD_LOOKUP[_name.encode("ascii")] = _name
    if _spec[0] is not None:
        CMD_LOOKUP[_spec[0].encode("ascii")] = _name
    for _pref in _spec[3]:
        CMD_LOOKUP[_pref.encode("ascii")] = _name


def build_input_key_tree():
    tree = {
        KEYC_PASTE_START: b"\x1b[200~",
        KEYC_PASTE_START | KEYC_IMPLIED_META: b"\x1b[200~",
        KEYC_PASTE_END: b"\x1b[201~",
        KEYC_PASTE_END | KEYC_IMPLIED_META: b"\x1b[201~",
        KEYC_F1: b"\x1bOP",
        KEYC_F2: b"\x1bOQ",
        KEYC_F3: b"\x1bOR",
        KEYC_F4: b"\x1bOS",
        KEYC_F5: b"\x1b[15~",
        KEYC_F6: b"\x1b[17~",
        KEYC_F7: b"\x1b[18~",
        KEYC_F8: b"\x1b[19~",
        KEYC_F9: b"\x1b[20~",
        KEYC_F10: b"\x1b[21~",
        KEYC_F11: b"\x1b[23~",
        KEYC_F12: b"\x1b[24~",
        KEYC_IC: b"\x1b[2~",
        KEYC_DC: b"\x1b[3~",
        KEYC_HOME: b"\x1b[1~",
        KEYC_END: b"\x1b[4~",
        KEYC_NPAGE: b"\x1b[6~",
        KEYC_PPAGE: b"\x1b[5~",
        KEYC_BTAB: b"\x1b[Z",
        KEYC_UP | KEYC_CURSOR: b"\x1bOA",
        KEYC_DOWN | KEYC_CURSOR: b"\x1bOB",
        KEYC_RIGHT | KEYC_CURSOR: b"\x1bOC",
        KEYC_LEFT | KEYC_CURSOR: b"\x1bOD",
        KEYC_UP: b"\x1b[A",
        KEYC_DOWN: b"\x1b[B",
        KEYC_RIGHT: b"\x1b[C",
        KEYC_LEFT: b"\x1b[D",
        KEYC_KP_SLASH | KEYC_KEYPAD: b"\x1bOo",
        KEYC_KP_STAR | KEYC_KEYPAD: b"\x1bOj",
        KEYC_KP_MINUS | KEYC_KEYPAD: b"\x1bOm",
        KEYC_KP_SEVEN | KEYC_KEYPAD: b"\x1bOw",
        KEYC_KP_EIGHT | KEYC_KEYPAD: b"\x1bOx",
        KEYC_KP_NINE | KEYC_KEYPAD: b"\x1bOy",
        KEYC_KP_PLUS | KEYC_KEYPAD: b"\x1bOk",
        KEYC_KP_FOUR | KEYC_KEYPAD: b"\x1bOt",
        KEYC_KP_FIVE | KEYC_KEYPAD: b"\x1bOu",
        KEYC_KP_SIX | KEYC_KEYPAD: b"\x1bOv",
        KEYC_KP_ONE | KEYC_KEYPAD: b"\x1bOq",
        KEYC_KP_TWO | KEYC_KEYPAD: b"\x1bOr",
        KEYC_KP_THREE | KEYC_KEYPAD: b"\x1bOs",
        KEYC_KP_ENTER | KEYC_KEYPAD: b"\x1bOM",
        KEYC_KP_ZERO | KEYC_KEYPAD: b"\x1bOp",
        KEYC_KP_PERIOD | KEYC_KEYPAD: b"\x1bOn",
        KEYC_KP_SLASH: b"/",
        KEYC_KP_STAR: b"*",
        KEYC_KP_MINUS: b"-",
        KEYC_KP_SEVEN: b"7",
        KEYC_KP_EIGHT: b"8",
        KEYC_KP_NINE: b"9",
        KEYC_KP_PLUS: b"+",
        KEYC_KP_FOUR: b"4",
        KEYC_KP_FIVE: b"5",
        KEYC_KP_SIX: b"6",
        KEYC_KP_ONE: b"1",
        KEYC_KP_TWO: b"2",
        KEYC_KP_THREE: b"3",
        KEYC_KP_ENTER: b"\n",
        KEYC_KP_ZERO: b"0",
        KEYC_KP_PERIOD: b".",
    }
    mod_entries = (
        (KEYC_F1, b"\x1b[1;_P"),
        (KEYC_F2, b"\x1b[1;_Q"),
        (KEYC_F3, b"\x1b[1;_R"),
        (KEYC_F4, b"\x1b[1;_S"),
        (KEYC_F5, b"\x1b[15;_~"),
        (KEYC_F6, b"\x1b[17;_~"),
        (KEYC_F7, b"\x1b[18;_~"),
        (KEYC_F8, b"\x1b[19;_~"),
        (KEYC_F9, b"\x1b[20;_~"),
        (KEYC_F10, b"\x1b[21;_~"),
        (KEYC_F11, b"\x1b[23;_~"),
        (KEYC_F12, b"\x1b[24;_~"),
        (KEYC_UP, b"\x1b[1;_A"),
        (KEYC_DOWN, b"\x1b[1;_B"),
        (KEYC_RIGHT, b"\x1b[1;_C"),
        (KEYC_LEFT, b"\x1b[1;_D"),
        (KEYC_HOME, b"\x1b[1;_H"),
        (KEYC_END, b"\x1b[1;_F"),
        (KEYC_PPAGE, b"\x1b[5;_~"),
        (KEYC_NPAGE, b"\x1b[6;_~"),
        (KEYC_IC, b"\x1b[2;_~"),
        (KEYC_DC, b"\x1b[3;_~"),
    )
    mod_bits = (
        0,
        0,
        KEYC_SHIFT,
        KEYC_META | KEYC_IMPLIED_META,
        KEYC_SHIFT | KEYC_META | KEYC_IMPLIED_META,
        KEYC_CTRL,
        KEYC_SHIFT | KEYC_CTRL,
        KEYC_META | KEYC_IMPLIED_META | KEYC_CTRL,
        KEYC_SHIFT | KEYC_META | KEYC_IMPLIED_META | KEYC_CTRL,
    )
    for base, tmpl in mod_entries:
        for j in range(2, len(mod_bits)):
            tree[base | mod_bits[j]] = tmpl.replace(b"_", str(j).encode("ascii"), 1)
    return tree


INPUT_KEY_TREE = build_input_key_tree()
STD_MAP_SRC = b"1!9(0)=+;:'\",<.>/-8? 2\x00"
STD_MAP_DST = b"119900=+;;'',,..\x1f\x1f\x7f\x7f\x00\x00\x00"


def key_is_mouse(key):
    kind = key & KEYC_MASK_TYPE
    return (key & KEYC_MASK_KEY) == KEYC_MOUSE or (0x0300000000 <= kind <= 0x0C00000000)


def key_is_user(key):
    return (key & KEYC_MASK_TYPE) == KEYC_USER


def key_is_special(key):
    return (key & KEYC_MASK_TYPE) == KEYC_NONE


def key_is_paste(key):
    return key_is_special(key) and (key & KEYC_MASK_KEY) in (KEYC_PASTE_START, KEYC_PASTE_END)


def encode_single_key(key):
    if key_is_mouse(key):
        return b""
    if key & KEYC_LITERAL:
        return bytes([key & 0xFF])
    if (key & KEYC_MASK_KEY) == KEYC_BSPACE:
        newkey = 0x7F
        if (key & KEYC_MASK_MODIFIERS) == 0:
            return b"\x7f"
        key = newkey | (key & (KEYC_MASK_FLAGS | KEYC_MASK_MODIFIERS))
    if (key & KEYC_MASK_KEY) == KEYC_BTAB:
        key &= ~KEYC_MASK_MODIFIERS
    if not (key & ~KEYC_MASK_KEY):
        if key in (9, 13, 27) or (0x20 <= key <= 0x7F):
            return bytes([key])
    key &= ~KEYC_KEYPAD
    key &= ~KEYC_CURSOR
    ike = INPUT_KEY_TREE.get(key)
    if ike is None and (key & KEYC_META) and not (key & KEYC_IMPLIED_META):
        ike = INPUT_KEY_TREE.get(key & ~KEYC_META)
    if ike is not None:
        if key_is_paste(key):
            return b""
        out = b"\x1b" if ((key & KEYC_META) and not (key & KEYC_IMPLIED_META)) else b""
        return out + ike
    if key_is_user(key) or key_is_special(key) or key_is_mouse(key):
        return b""
    out = b"\x1b" if (key & KEYC_META) else b""
    onlykey = key & KEYC_MASK_KEY
    if onlykey > 0x7F and onlykey & KEYC_MASK_TYPE == 0:
        size = (onlykey >> 24) & 0x1F
        return out + (onlykey & 0xFFFFFF).to_bytes(3, "little")[:size]
    if onlykey in (13, 10, 9):
        key &= ~KEYC_CTRL
    if key & KEYC_CTRL:
        if onlykey < 256:
            idx = STD_MAP_SRC.find(bytes([onlykey]))
        else:
            idx = -1
        if idx != -1:
            key = STD_MAP_DST[idx]
        elif ord("3") <= onlykey <= ord("7"):
            key = onlykey - 0o30
        elif ord("@") <= onlykey <= ord("~"):
            key = onlykey & 0x1F
        else:
            return out
    return out + bytes([key & 0x7F])


def encode_keys_tokens(tokens):
    chunks = []
    for tok in tokens:
        if tok == "-":
            continue
        if len(tok) == 16:
            chunks.append(encode_single_key(int(tok, 16)))
        else:
            chunks.append(bytes.fromhex(tok))
    return b"".join(chunks)


def encode_hex(data):
    return data.hex() if data else "-"


def decode_hex(token):
    if token == "-":
        return b""
    return bytes.fromhex(token)


def escape_semi_bytes(value):
    if value.endswith(b";"):
        return value[:-1] + b"\\;"
    return value


def strip_trailing_nl(data):
    return data[:-1] if data.endswith(b"\n") else data


def fmt_bytes(data):
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        text = data.decode("utf-8", "replace")
    return {"text": text, "hex": data.hex()}


def serialize_argv(argv):
    return {
        "argv": [a.decode("utf-8", "replace") for a in argv],
        "argv_hex": [a.hex() for a in argv],
    }


def pick_weighted(rng, table):
    total = sum(w for _, w in table)
    roll = rng.randrange(total)
    acc = 0
    for item, weight in table:
        acc += weight
        if roll < acc:
            return item
    return table[-1][0]


def parse_first_command_argv(argv):
    tokens = []
    for raw in argv:
        if raw.endswith(b";"):
            if len(raw) >= 2 and raw[-2:-1] == b"\\":
                tokens.append(raw[:-2] + b";")
            else:
                if len(raw) > 1:
                    tokens.append(raw[:-1])
                break
        else:
            tokens.append(raw)
    return tokens


def classify_argv(argv):
    tokens = parse_first_command_argv(argv)
    if not tokens:
        return None, set(), {}, []
    cmd_name = CMD_LOOKUP.get(tokens[0])
    if cmd_name is None:
        return None, set(), {}, tokens[1:]
    booleans, valued = CMD_FLAGS[cmd_name]
    flags = set()
    values = {}
    idx = 1
    while idx < len(tokens):
        tok = tokens[idx]
        if tok == b"--":
            flags.add("--")
            idx += 1
            break
        if len(tok) < 2 or tok[0] != 45:
            break
        pos = 1
        bad = False
        while pos < len(tok):
            ch = chr(tok[pos])
            if ch in valued:
                flags.add(ch)
                if pos + 1 < len(tok):
                    val = tok[pos + 1 :]
                elif idx + 1 < len(tokens):
                    idx += 1
                    val = tokens[idx]
                else:
                    bad = True
                    break
                values[ch] = val
                break
            if ch in booleans:
                flags.add(ch)
                pos += 1
            else:
                flags.add(ch)
                bad = True
                break
        if bad:
            break
        idx += 1
    return cmd_name, flags, values, tokens[idx:]


def pick_cmd_token(rng, cmd_name):
    alias, _, _, prefs = CMD_SPECS[cmd_name]
    roll = rng.random()
    if alias is not None and roll < 0.35:
        return alias.encode("ascii")
    if prefs and roll < 0.48:
        return rng.choice(prefs).encode("ascii")
    return cmd_name.encode("ascii")


def format_flag_tokens(rng, bools, valued_pairs, add_dd=False):
    tokens = []
    if bools:
        if rng.random() < 0.6:
            tokens.append(b"-" + "".join(bools).encode("ascii"))
        else:
            for ch in bools:
                tokens.append(b"-" + ch.encode("ascii"))
    for ch, val in valued_pairs:
        if val and rng.random() < 0.25 and not val.startswith(b"-") and not val.endswith(b";"):
            tokens.append(b"-" + ch.encode("ascii") + val)
        else:
            tokens.append(b"-" + ch.encode("ascii"))
            tokens.append(val)
    if add_dd:
        tokens.append(b"--")
    return tokens


def load_known_rules(path):
    if not path:
        return []
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(data, list):
        raise ValueError("skip-known file must contain a JSON list")
    return data


def step_features(mode, step):
    argv = step["argv"]
    cmd_name, flags, values, pos = classify_argv(argv)
    argv_text = " ".join(a.decode("utf-8", "surrogateescape") for a in argv)
    pos_texts = [p.decode("utf-8", "surrogateescape") for p in pos]
    return {
        "mode": mode,
        "cmd": cmd_name,
        "flags": flags,
        "values": values,
        "pos": pos,
        "pos_texts": pos_texts,
        "argv": argv,
        "argv_text": argv_text,
        "argv_hex": [a.hex() for a in argv],
        "file_bytes": step.get("file_bytes"),
    }


def rule_matches_step(feat, rule):
    if "mode" in rule and rule["mode"] != feat["mode"]:
        return False
    if "cmds" in rule and feat["cmd"] not in rule["cmds"]:
        return False
    if "flags_any" in rule and not any(f in feat["flags"] for f in rule["flags_any"]):
        return False
    if "flags_all" in rule and not all(f in feat["flags"] for f in rule["flags_all"]):
        return False
    if "flags_none" in rule and any(f in feat["flags"] for f in rule["flags_none"]):
        return False
    if "min_pos" in rule and len(feat["pos"]) < rule["min_pos"]:
        return False
    if "max_pos" in rule and len(feat["pos"]) > rule["max_pos"]:
        return False
    if "argv_regex" in rule and not re.search(rule["argv_regex"], feat["argv_text"], re.S):
        return False
    if "any_arg_regex" in rule:
        pat = rule["any_arg_regex"]
        if not any(re.search(pat, a.decode("utf-8", "surrogateescape"), re.S) for a in feat["argv"]):
            return False
    if "any_arg_hex_regex" in rule:
        pat = rule["any_arg_hex_regex"]
        if not any(re.search(pat, h, re.S) for h in feat["argv_hex"]):
            return False
    if "pos0_regex" in rule:
        if not feat["pos_texts"] or not re.search(rule["pos0_regex"], feat["pos_texts"][0], re.S):
            return False
    if "pos1_regex" in rule:
        if len(feat["pos_texts"]) < 2 or not re.search(rule["pos1_regex"], feat["pos_texts"][1], re.S):
            return False
    if "any_pos_regex" in rule:
        pat = rule["any_pos_regex"]
        if not any(re.search(pat, t, re.S) for t in feat["pos_texts"]):
            return False
    if "any_pos_hex_regex" in rule:
        pat = rule["any_pos_hex_regex"]
        if not any(re.search(pat, p.hex(), re.S) for p in feat["pos"]):
            return False
    if "flag_value_regex" in rule:
        for flag_ch, pat in rule["flag_value_regex"].items():
            raw = feat["values"].get(flag_ch)
            if raw is None or not re.search(pat, raw.decode("utf-8", "surrogateescape"), re.S):
                return False
    if "flag_value_hex_regex" in rule:
        for flag_ch, pat in rule["flag_value_hex_regex"].items():
            raw = feat["values"].get(flag_ch)
            if raw is None or not re.search(pat, raw.hex(), re.S):
                return False
    if "file_hex_regex" in rule:
        fb = feat["file_bytes"]
        if fb is None or not re.search(rule["file_hex_regex"], fb.hex(), re.S):
            return False
    if "any_arg_non_utf8" in rule:
        bad = False
        for a in feat["argv"]:
            try:
                a.decode("utf-8")
            except UnicodeDecodeError:
                bad = True
                break
        if bad != rule["any_arg_non_utf8"]:
            return False
    return True


def step_is_skipped(mode, step, known_rules):
    if not known_rules:
        return None
    feat = step_features(mode, step)
    for rule in known_rules:
        if rule_matches_step(feat, rule):
            return rule.get("id", "known")
    return None


class ModelProc:
    def __init__(self, exe, mode):
        self.exe = str(exe)
        self.mode = mode
        self.proc = subprocess.Popen(
            [self.exe],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="ascii",
            bufsize=1,
        )

    def close(self):
        if self.proc is None:
            return
        try:
            if self.proc.stdin:
                self.proc.stdin.close()
        except OSError:
            pass
        try:
            self.proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait(timeout=5)
        self.proc = None

    def send_expect(self, line, expected):
        self.proc.stdin.write(line + "\n")
        self.proc.stdin.flush()
        out = self.proc.stdout.readline()
        if not out:
            raise RuntimeError(f"model exited on: {line[:80]}")
        resp = out.rstrip("\r\n")
        if resp != expected:
            raise RuntimeError(f"unexpected model response {resp!r} (expected {expected!r}) for: {line[:80]}")

    def run_env(self, session_tok, argv):
        parts = ["run", session_tok] + [encode_hex(a) for a in argv]
        self.proc.stdin.write(" ".join(parts) + "\n")
        self.proc.stdin.flush()
        return self._read_reply(with_pane=False, maybe_keys=False)

    def run_buffers(self, argv):
        parts = ["run"] + [encode_hex(a) for a in argv]
        self.proc.stdin.write(" ".join(parts) + "\n")
        self.proc.stdin.flush()
        return self._read_reply(with_pane=True, maybe_keys=False)

    def run_keys(self, argv, expect_keys_line=False):
        parts = ["run"] + [encode_hex(a) for a in argv]
        self.proc.stdin.write(" ".join(parts) + "\n")
        self.proc.stdin.flush()
        return self._read_reply(with_pane=False, maybe_keys=expect_keys_line)

    def _read_reply(self, with_pane, maybe_keys):
        header = self.proc.stdout.readline()
        if not header:
            raise RuntimeError("model exited on run")
        stripped = header.rstrip("\r\n")
        if stripped == "outside":
            return {"outside": True}
        if stripped == "bad":
            return {"bad": True}
        fields = stripped.split(" ")
        if fields[0] == "ok" and len(fields) == 2:
            count = int(fields[1])
            ok = True
            err = None
        elif fields[0] == "error" and len(fields) == 3:
            count = int(fields[1])
            ok = False
            err = decode_hex(fields[2])
        else:
            raise RuntimeError(f"bad model header: {header.rstrip()!r}")
        lines = []
        for _ in range(count):
            raw = self.proc.stdout.readline()
            if not raw:
                raise RuntimeError("model exited mid-output")
            lines.append(decode_hex(raw.rstrip("\r\n")))
        res = {"ok": ok, "lines": lines}
        if not ok:
            res["error"] = err
        if with_pane:
            pline = self.proc.stdout.readline()
            if not pline:
                raise RuntimeError("model exited before pane line")
            pfields = pline.rstrip("\r\n").split(" ")
            if len(pfields) != 2 or pfields[0] != "pane":
                raise RuntimeError(f"bad pane line: {pline.rstrip()!r}")
            res["pane"] = decode_hex(pfields[1])
        if maybe_keys:
            kline = self.proc.stdout.readline()
            if not kline:
                raise RuntimeError("model exited before keys line")
            kstripped = kline.rstrip("\r\n")
            if kstripped == "keys":
                res["keys"] = []
            elif kstripped.startswith("keys "):
                res["keys"] = kstripped.split(" ")[1:]
            else:
                raise RuntimeError(f"bad keys line: {kstripped!r}")
        return res


class TmuxServer:
    def __init__(self, binary, sock_name, scratch_dir, extra_env=None):
        self.binary = binary
        self.binary_bytes = binary.encode("utf-8")
        self.sock_name = sock_name
        self.sock_bytes = sock_name.encode("utf-8")
        self.scratch = Path(scratch_dir)
        self.home = self.scratch / "home"
        self.tmpdir = self.scratch / "tmp"
        self.home.mkdir(parents=True, exist_ok=True)
        self.tmpdir.mkdir(parents=True, exist_ok=True)
        self.env = {
            "HOME": str(self.home),
            "TMUX_TMPDIR": str(self.tmpdir),
            "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
            "LC_ALL": "C.UTF-8",
            "SHELL": "/bin/sh",
        }
        if extra_env:
            self.env.update(extra_env)
        self.reader_path = self.scratch / "reader.py"
        self.reader_path.write_text(READER_SOURCE, encoding="utf-8")
        self.panes = {}
        self.sessions = []

    def _run_raw(self, argv_bytes, start=False, stdin_bytes=None, timeout=15):
        cmd = [self.binary_bytes, b"-u"]
        if not start:
            cmd.append(b"-N")
        cmd.extend([b"-L", self.sock_bytes])
        if start:
            cmd.extend([b"-f", b"/dev/null"])
        cmd.extend(argv_bytes)
        try:
            proc = subprocess.run(
                cmd,
                input=stdin_bytes,
                capture_output=True,
                stdin=None if stdin_bytes is not None else subprocess.DEVNULL,
                env=self.env,
                cwd=str(self.home),
                timeout=timeout,
            )
            return {
                "exit": proc.returncode,
                "stdout": proc.stdout,
                "stderr": proc.stderr,
                "timeout": False,
            }
        except subprocess.TimeoutExpired as exc:
            return {
                "exit": -1,
                "stdout": exc.stdout or b"",
                "stderr": (exc.stderr or b"") + b"timeout\n",
                "timeout": True,
            }

    def run(self, argv_bytes, stdin_bytes=None, timeout=15):
        return self._run_raw(argv_bytes, start=False, stdin_bytes=stdin_bytes, timeout=timeout)

    def must(self, argv_bytes, start=False):
        res = self._run_raw(argv_bytes, start=start, timeout=30)
        if res["exit"] != 0:
            err = res["stderr"].decode("utf-8", "replace").strip()
            raise RuntimeError(f"tmux setup failed ({res['exit']}): {err}")
        return res["stdout"]

    def alive(self):
        res = self._run_raw([b"show-options", b"-sv", b"exit-empty"], start=False, timeout=10)
        return res["exit"] == 0

    def stop(self):
        try:
            self._run_raw([b"kill-server"], start=False, timeout=10)
        except OSError:
            pass

    def start_empty_server(self):
        self.must([b"start-server", b";", b"set-option", b"-s", b"exit-empty", b"off"], start=True)

    def wait_pane_ready(self, pid_str):
        deadline = time.monotonic() + 10.0
        while time.monotonic() < deadline:
            res = self.run([b"capture-pane", b"-p", b"-t", f"%{pid_str}".encode("ascii")])
            if res["exit"] == 0 and b"READY" in res["stdout"]:
                return
            time.sleep(0.01)
        raise RuntimeError(f"pane %{pid_str} reader did not become ready")

    def spawn_reader_session(self, session_name, pane_modes, start=True):
        first_in_off, first_br = pane_modes[0]
        log0 = self.scratch / f"pane-{session_name}-0.bin"
        out = self.must(
            [
                b"new-session",
                b"-d",
                b"-E",
                b"-P",
                b"-F",
                b"#{session_id} #{window_id} #{pane_id}",
                b"-s",
                session_name.encode("utf-8"),
                sys.executable.encode("utf-8"),
                str(self.reader_path).encode("utf-8"),
                str(log0).encode("utf-8"),
                b"1" if first_br else b"0",
            ],
            start=start,
        )
        s_tok, w_tok, p_tok = out.decode("ascii").strip().split()
        sid = s_tok[1:]
        wid = w_tok[1:]
        pid0 = p_tok[1:]
        self.sessions.append((sid, session_name))
        self.wait_pane_ready(pid0)
        if first_in_off:
            self.must([b"select-pane", b"-d", b"-t", f"%{pid0}".encode("ascii")])
        self.panes[pid0] = {"log": log0, "input_off": first_in_off, "bracketed": first_br}
        for idx, (in_off, br) in enumerate(pane_modes[1:], 1):
            logp = self.scratch / f"pane-{session_name}-{idx}.bin"
            pout = self.must(
                [
                    b"split-window",
                    b"-d",
                    b"-v",
                    b"-P",
                    b"-F",
                    b"#{pane_id}",
                    b"-t",
                    f"@{wid}".encode("ascii"),
                    sys.executable.encode("utf-8"),
                    str(self.reader_path).encode("utf-8"),
                    str(logp).encode("utf-8"),
                    b"1" if br else b"0",
                ]
            )
            pid = pout.decode("ascii").strip()[1:]
            self.wait_pane_ready(pid)
            if in_off:
                self.must([b"select-pane", b"-d", b"-t", f"%{pid}".encode("ascii")])
            self.panes[pid] = {"log": logp, "input_off": in_off, "bracketed": br}

    def pane_offset(self, pid_str):
        log_path = self.panes[pid_str]["log"]
        return log_path.stat().st_size if log_path.exists() else 0

    def capture_pane_since(self, pid_str, offset, tag):
        info = self.panes[pid_str]
        log_path = info["log"]
        if info["input_off"]:
            self.run([b"display-message", b"-p", b"ok"])
            time.sleep(0.01)
            raw = log_path.read_bytes()[offset:] if log_path.exists() else b""
            return raw
        sentinel = f"__TMUXSPEC_MARK_{tag}__".encode("ascii")
        self.run([b"send-keys", b"-l", b"-t", f"%{pid_str}".encode("ascii"), sentinel])
        deadline = time.monotonic() + 8.0
        while time.monotonic() < deadline:
            if log_path.exists():
                raw = log_path.read_bytes()[offset:]
                if raw.endswith(sentinel):
                    return raw[: -len(sentinel)]
            time.sleep(0.002)
        raw = log_path.read_bytes()[offset:] if log_path.exists() else b""
        idx = raw.rfind(sentinel)
        if idx != -1:
            return raw[:idx]
        raise RuntimeError(f"timed out waiting for pane %{pid_str} sentinel {tag}")


ENV_NAMES_POOL = (
    b"A",
    b"a",
    b"b",
    b"B",
    b"FOO",
    b"BAR",
    b"Z_1",
    b"foo-bar",
    b"SEED_A",
    b"SEED_EQ",
    b"SEED_EMPTY",
    b"with space",
    b" lead",
    b"trail ",
    b"has=eq",
    b"=lead",
    b"trail=",
    b"",
    b'q"uote',
    b"s'quote",
    b"b`tick",
    b"#hash",
    b"a#b",
    b"#{session_id}",
    b"$dollar",
    b"back\\slash",
    b"line\nbreak",
    "café".encode("utf-8"),
    "日本".encode("utf-8"),
    "🚀".encode("utf-8"),
    b"bad\x80\xff",
    b"\xf4\x90\x80\x80",
    b"ctrl\x01\t\r\x7f",
    b"-",
    b"-dash",
)

ENV_VALUES_POOL = (
    b"",
    b"val",
    b"0",
    b"1",
    b"hello world",
    b"  spaces  ",
    b"a=b=c",
    b"=",
    b'say "hi"',
    b"it's",
    b"a`b$c\"d\\e",
    b"$`\"\\\nX",
    b"#comment",
    b"a # b",
    b"#{session_id}",
    b"line1\nline2",
    b"tab\there\x01ctrl",
    b"semi\\;",
    b"a;b",
    "café 日本語".encode("utf-8"),
    "🚀".encode("utf-8"),
    b"raw\x80\xfe\xff",
)


def gen_env_step(rng, sessions, state):
    s_names = [name for _, name in sessions]
    s_ids = [sid for sid, _ in sessions]
    roll = rng.random()
    if roll < 0.03:
        return {"category": "env_bad_parse", "argv": rng.choice((
            [b"set-environment"],
            [b"set-environment", b"-Z", b"A", b"1"],
            [b"set-environment", b"-=", b"A", b"1"],
            [b"set-environment", b"-?", b"A"],
            [b"set-environment", b"-t"],
            [b"set-environment", b"-g", b"A", b"1", b"extra"],
            [b"show-environment", b"-Z"],
            [b"show-environment", b"-?"],
            [b"show-environment", b"-t"],
            [b"show-environment", b"-g", b"A", b"extra"],
            [b";"],
            [b""],
        ))}
    if roll < 0.036:
        return {"category": "env_outside", "argv": rng.choice((
            [b"set-environment", b"-gF", b"FMT", b"#{session_id}"],
            [b"set-environment", b"-gFr", b"FMT", b"#{missing}"],
            [b"set-environment", b"-g", b"M1", b"1", b";", b"set-environment", b"-g", b"M2", b"2"],
        ))}

    def pick_name():
        if state["hot"] and rng.random() < 0.52:
            return rng.choice(state["hot"])
        nm = rng.choice(ENV_NAMES_POOL)
        if nm and b"=" not in nm and nm not in state["hot"] and len(state["hot"]) < 24:
            state["hot"].append(nm)
        return nm

    def pick_target():
        cands = [b"missing", b"$99", b""]
        for sid in s_ids:
            cands.append(f"${sid}".encode("ascii"))
        for nm in s_names:
            cands.append(nm.encode("utf-8"))
        if s_names:
            cands.append(b"s*")
        return rng.choice(cands)

    if rng.random() < 0.58:
        cmd_tok = pick_cmd_token(rng, "set-environment")
        bools = []
        valued = []
        if rng.random() < 0.45:
            bools.append("g")
        if rng.random() < 0.30:
            bools.append("h")
        mode_roll = rng.random()
        if mode_roll < 0.16:
            bools.append("u")
        elif mode_roll < 0.34:
            bools.append("r")
        elif mode_roll < 0.40:
            bools.extend(["u", "r"])
        if rng.random() < 0.55:
            valued.append(("t", pick_target()))
            if rng.random() < 0.10:
                valued.append(("t", pick_target()))
        name = pick_name()
        add_dd = name.startswith(b"-") or rng.random() < 0.08
        flags = format_flag_tokens(rng, bools, valued, add_dd=add_dd)
        if ("u" in bools or "r" in bools) and rng.random() < 0.72:
            return {"category": "setenv", "argv": [cmd_tok, *flags, name]}
        if rng.random() < 0.10:
            return {"category": "setenv", "argv": [cmd_tok, *flags, name]}
        val = rng.choice(ENV_VALUES_POOL)
        return {"category": "setenv", "argv": [cmd_tok, *flags, name, val]}
    cmd_tok = pick_cmd_token(rng, "show-environment")
    bools = []
    valued = []
    if rng.random() < 0.45:
        bools.append("g")
    if rng.random() < 0.35:
        bools.append("h")
    if rng.random() < 0.35:
        bools.append("s")
    if rng.random() < 0.50:
        valued.append(("t", pick_target()))
    if rng.random() < 0.45:
        flags = format_flag_tokens(rng, bools, valued)
        return {"category": "showenv", "argv": [cmd_tok, *flags]}
    name = pick_name()
    add_dd = name.startswith(b"-") or rng.random() < 0.08
    flags = format_flag_tokens(rng, bools, valued, add_dd=add_dd)
    return {"category": "showenv", "argv": [cmd_tok, *flags, name]}


def resolve_env_session(server, has_t, t_val):
    if not server.sessions:
        return "-"
    if has_t:
        res = server.run([b"list-windows", b"-t", escape_semi_bytes(t_val), b"-F", b"#{session_id}"])
    else:
        res = server.run([b"list-windows", b"-F", b"#{session_id}"])
    if res["exit"] != 0:
        return "-"
    line = res["stdout"].split(b"\n", 1)[0]
    if line.startswith(b"$"):
        return line[1:].decode("ascii")
    return "-"


def env_answers_match(tmux_ans, model_ans):
    if model_ans.get("bad"):
        return False
    model_stdout = b"".join(line + b"\n" for line in model_ans["lines"])
    if tmux_ans["stdout"] != model_stdout:
        return False
    tmux_ok = tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b""
    if tmux_ok:
        return model_ans["ok"]
    if model_ans["ok"] or tmux_ans["exit"] == 0:
        return False
    return strip_trailing_nl(tmux_ans["stderr"]) == model_ans["error"]


def run_env_sequence(tmux_bin, model_exe, tmux_only, seq_index, seed, max_steps, worker_tag, known_rules):
    rng = random.Random(seed)
    sock_name = f"senv-{os.getpid()}-{worker_tag}-{seq_index}"
    n_sessions = 0 if rng.random() < 0.10 else rng.randint(2, 3)
    extra_env = {
        "SEED_A": "alpha",
        "SEED_EMPTY": "",
        "SEED_EQ": "x=y=z",
        "SEED_Q": 'a"b$c`d\\e',
        "SEED_HASH": "#tag",
        "SEED_SPACE": "hello world",
        "SEED_UTF8": "café",
    }
    state = {"hot": [b"FOO", b"BAR", b"SEED_A", b"SEED_Q"]}
    steps_compared = 0
    tmux_ok = 0
    tmux_err = 0
    prefix = []
    with tempfile.TemporaryDirectory(prefix="tmuxspec-senv-") as scratch:
        server = TmuxServer(tmux_bin, sock_name, scratch, extra_env=extra_env)
        model = None if tmux_only else ModelProc(model_exe, "env")
        try:
            if n_sessions == 0:
                server.start_empty_server()
            else:
                for si in range(n_sessions):
                    out = server.must(
                        [
                            b"new-session",
                            b"-d",
                            b"-E",
                            b"-P",
                            b"-F",
                            b"#{session_id}",
                            b"-s",
                            f"s{si}".encode("ascii"),
                            b"sleep",
                            b"3600",
                        ],
                        start=(si == 0),
                    )
                    sid = out.decode("ascii").strip()[1:]
                    server.sessions.append((sid, f"s{si}"))
            if model is not None:
                model.send_expect("reset", "ok")
                init_g = server.run([b"show-environment", b"-g"])
                for line in init_g["stdout"].split(b"\n"):
                    if not line or b"=" not in line:
                        continue
                    k, v = line.split(b"=", 1)
                    model.send_expect(f"global {encode_hex(k)} {encode_hex(v)}", "ok")
                for sid, _ in server.sessions:
                    model.send_expect(f"session {sid}", "ok")
            for step_idx in range(max_steps):
                step = None
                for _ in range(80):
                    cand = gen_env_step(rng, server.sessions, state)
                    cand["argv"] = [bytes(b for b in tok if b != 0) for tok in cand["argv"]]
                    if step_is_skipped("env", cand, known_rules) is None:
                        step = cand
                        break
                if step is None:
                    break
                argv = step["argv"]
                cmd_name, flags, values, _ = classify_argv(argv)
                has_t = "t" in values
                t_val = values.get("t")
                sess_tok = resolve_env_session(server, has_t, t_val)
                tmux_ans = server.run(argv)
                rec = {"step_index": step_idx, "session": sess_tok, **serialize_argv(argv)}
                prefix.append(rec)
                if not server.alive():
                    return {
                        "index": seq_index,
                        "seed": seed,
                        "steps_compared": steps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_err": tmux_err,
                        "outside": None,
                        "server_gone": {"step_index": step_idx, "prefix": prefix},
                        "mismatch": None,
                    }
                if tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b"":
                    tmux_ok += 1
                else:
                    tmux_err += 1
                if tmux_only:
                    continue
                model_ans = model.run_env(sess_tok, argv)
                if model_ans.get("outside"):
                    return {
                        "index": seq_index,
                        "seed": seed,
                        "steps_compared": steps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_err": tmux_err,
                        "outside": {"step_index": step_idx, "argv": rec["argv"]},
                        "server_gone": None,
                        "mismatch": None,
                    }
                steps_compared += 1
                if not env_answers_match(tmux_ans, model_ans):
                    return {
                        "index": seq_index,
                        "seed": seed,
                        "steps_compared": steps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_err": tmux_err,
                        "outside": None,
                        "server_gone": None,
                        "mismatch": {
                            "phase": "step",
                            "step_index": step_idx,
                            "prefix": prefix,
                            "tmux": {
                                "exit": tmux_ans["exit"],
                                "stdout": fmt_bytes(tmux_ans["stdout"]),
                                "stderr": fmt_bytes(tmux_ans["stderr"]),
                            },
                            "model": {
                                "ok": model_ans.get("ok"),
                                "bad": model_ans.get("bad", False),
                                "lines": [fmt_bytes(l) for l in model_ans.get("lines", [])],
                                "error": fmt_bytes(model_ans["error"]) if "error" in model_ans else None,
                            },
                        },
                    }
                if cmd_name == "set-environment":
                    dumps = [
                        ("global", "-", [b"show-environment", b"-g"]),
                        ("global-hidden", "-", [b"show-environment", b"-gh"]),
                    ]
                    for sid, _ in server.sessions:
                        targ = f"${sid}".encode("ascii")
                        dumps.append((f"sess:{sid}", sid, [b"show-environment", b"-t", targ]))
                        dumps.append((f"sess:{sid}-hidden", sid, [b"show-environment", b"-h", b"-t", targ]))
                    for dname, dsess, dargv in dumps:
                        dt = server.run(dargv)
                        if not server.alive():
                            return {
                                "index": seq_index,
                                "seed": seed,
                                "steps_compared": steps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_err": tmux_err,
                                "outside": None,
                                "server_gone": {"step_index": step_idx, "phase": f"dump:{dname}", "prefix": prefix},
                                "mismatch": None,
                            }
                        dm = model.run_env(dsess, dargv)
                        if not env_answers_match(dt, dm):
                            return {
                                "index": seq_index,
                                "seed": seed,
                                "steps_compared": steps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_err": tmux_err,
                                "outside": None,
                                "server_gone": None,
                                "mismatch": {
                                    "phase": f"dump:{dname}",
                                    "step_index": step_idx,
                                    "prefix": prefix,
                                    "dump_argv": [a.decode("utf-8", "replace") for a in dargv],
                                    "tmux": {
                                        "exit": dt["exit"],
                                        "stdout": fmt_bytes(dt["stdout"]),
                                        "stderr": fmt_bytes(dt["stderr"]),
                                    },
                                    "model": {
                                        "ok": dm.get("ok"),
                                        "lines": [fmt_bytes(l) for l in dm.get("lines", [])],
                                        "error": fmt_bytes(dm["error"]) if "error" in dm else None,
                                    },
                                },
                            }
            return {
                "index": seq_index,
                "seed": seed,
                "steps_compared": steps_compared,
                "tmux_ok": tmux_ok,
                "tmux_err": tmux_err,
                "outside": None,
                "server_gone": None,
                "mismatch": None,
            }
        finally:
            if model is not None:
                model.close()
            server.stop()


BUF_NAMES_POOL = (
    b"a",
    b"b",
    b"n",
    b"buf_1",
    b"Buf",
    b"Z",
    b"buffer0",
    b"buffer1",
    b"buffer2",
    b"buffer3",
    b"",
    b"two words",
    b" lead",
    b'q"uote',
    b"s'quote",
    b"#hash",
    b"a#(cmd)b",
    b"a=b",
    b"a\\b",
    b"a\\\\b",
    b"\\",
    b"semi\\;",
    "café".encode("utf-8"),
    "日本".encode("utf-8"),
    "🚀".encode("utf-8"),
    b"a\tb",
    b"a\nb",
    b"a\x01b",
    b"a\x7fb",
    b"a\xffb",
    b"a\x80b",
    b"a\xc3",
    b"\xf4\x90\x80\x80",
    b"\xed\xa0\x80",
    b"\xc2\x80",
    b"-dash",
)

BUF_ARGV_DATA_POOL = (
    b"",
    b"x",
    b"hello",
    b"hello world",
    b"a=b=c",
    b'quote"and\'single',
    b"#tag #(nope) #{buffer_name}",
    b"line1\nline2\n",
    b"\n\n",
    b"esc\x1b[31mred\r\n\t\x07\x08\x0b\x0c",
    b"back\\slash\\\\end",
    b"del\x7fctrl\x01\x02",
    b"high\x80\xa0\xfe\xff",
    "café 日本語 🚀".encode("utf-8"),
    b"A" * 200,
    b"A" * 201,
    b"A" * 199 + "é".encode("utf-8"),
    b"A" * 199 + b"\t",
    b"A" * 198 + "🚀".encode("utf-8"),
    b"A" * 199 + b"\\",
    b"A" * 199 + b"\xff",
)

BUF_FILE_DATA_POOL = BUF_ARGV_DATA_POOL + (
    b"\x00",
    b"a\x007\n\"\\",
    b"a\x008\n\"\\",
    b"a\x00b\n",
    b"a\x00b\n\n\x1b\r\t\n",
    b"a\x00\n\nb",
    b"\x000\x007\x008\x00a",
    b"A" * 199 + b"\x00",
    b"A" * 199 + b"\x007",
    b"\xa0\x80\x81\x9f\xff\x00\x7f",
    b"\n\x00\n",
    b"x\xf4\x90\x80\x80\xed\xa0\x80\xc2\x80y",
)

BUF_SEPARATORS = (
    b"",
    b"!",
    b"\r",
    b"\n",
    b"\r\n",
    b" | ",
    b"\x1b",
    b"a\nb",
    b"\x80\xff",
    b"\\\"",
)

BUF_SORT_ORDERS = (
    b"order",
    b"creation",
    b"size",
    b"name",
    b"title",
    b"activity",
    b"index",
    b"key",
    b"modifier",
    b"z",
    b"SIZE",
    b"Order",
    b"Creation",
    b"bogus",
    b"",
)


def gen_buf_step(rng, pane_ids, scratch_dir, step_idx, state):
    roll = rng.random()
    if roll < 0.025:
        return {
            "category": "buf_bad_parse",
            "argv": rng.choice((
                [b"set-buffer", b"-Z", b"x"],
                [b"set-buffer", b"-=", b"x"],
                [b"set-buffer", b"-?"],
                [b"set-buffer", b"-b"],
                [b"set-buffer", b"a", b"extra"],
                [b"delete-buffer", b"-Z"],
                [b"delete-buffer", b"extra"],
                [b"show-buffer", b"extra"],
                [b"list-buffers", b"extra"],
                [b"load-buffer"],
                [b"save-buffer"],
                [b"paste-buffer", b"extra"],
                [b";"],
                [b""],
            )),
        }
    if roll < 0.032:
        kind = rng.randrange(4)
        if kind == 0:
            return {"category": "buf_outside", "argv": [b"list-buffers", b"-F", b"#{buffer_name}"]}
        if kind == 1:
            return {"category": "buf_outside", "argv": [b"list-buffers", b"-f", b"1"]}
        if kind == 2:
            return {"category": "buf_outside", "argv": [b"set-buffer", b"-w", b"hi"]}
        p = str(Path(scratch_dir) / f"h#f{step_idx}.bin").encode("utf-8")
        return {"category": "buf_outside", "argv": [b"load-buffer", p], "file_bytes": b"hi", "load_path": p}

    def pick_name(prefer_live=False):
        live = state["live_names"]
        if prefer_live and live and rng.random() < 0.65:
            return escape_semi_bytes(rng.choice(live))
        if live and rng.random() < 0.40:
            return escape_semi_bytes(rng.choice(live))
        return rng.choice(BUF_NAMES_POOL)

    cat = pick_weighted(
        rng,
        (
            ("set_auto", 18),
            ("set_named", 18),
            ("rename", 13),
            ("delete", 12),
            ("show", 10),
            ("list", 11),
            ("load", 10),
            ("save", 8),
            ("paste", 15),
        ),
    )

    if cat == "set_auto":
        cmd_tok = pick_cmd_token(rng, "set-buffer")
        bools = ["a"] if rng.random() < 0.35 else []
        if rng.random() < 0.12:
            return {"category": cat, "argv": [cmd_tok, *format_flag_tokens(rng, bools, [])]}
        data = rng.choice(BUF_ARGV_DATA_POOL)
        add_dd = data.startswith(b"-") or rng.random() < 0.08
        return {"category": cat, "argv": [cmd_tok, *format_flag_tokens(rng, bools, [], add_dd=add_dd), data]}

    if cat == "set_named":
        cmd_tok = pick_cmd_token(rng, "set-buffer")
        bools = ["a"] if rng.random() < 0.40 else []
        bname = pick_name(prefer_live=("a" in bools))
        valued = [("b", bname)]
        if rng.random() < 0.10:
            return {"category": cat, "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued)]}
        data = rng.choice(BUF_ARGV_DATA_POOL)
        add_dd = data.startswith(b"-") or rng.random() < 0.08
        return {"category": cat, "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued, add_dd=add_dd), data]}

    if cat == "rename":
        cmd_tok = pick_cmd_token(rng, "set-buffer")
        bools = ["a"] if rng.random() < 0.15 else []
        valued = []
        if rng.random() < 0.72:
            valued.append(("b", pick_name(prefer_live=True)))
        new_name = pick_name(prefer_live=(rng.random() < 0.30))
        valued.append(("n", new_name))
        flags = format_flag_tokens(rng, bools, valued)
        if rng.random() < 0.25:
            return {"category": cat, "argv": [cmd_tok, *flags, b"ignored"]}
        return {"category": cat, "argv": [cmd_tok, *flags]}

    if cat == "delete":
        cmd_tok = pick_cmd_token(rng, "delete-buffer")
        if rng.random() < 0.45:
            return {"category": cat, "argv": [cmd_tok]}
        return {"category": cat, "argv": [cmd_tok, *format_flag_tokens(rng, [], [("b", pick_name(prefer_live=True))])]}

    if cat == "show":
        cmd_tok = pick_cmd_token(rng, "show-buffer")
        if rng.random() < 0.40:
            return {"category": cat, "argv": [cmd_tok]}
        return {"category": cat, "argv": [cmd_tok, *format_flag_tokens(rng, [], [("b", pick_name(prefer_live=True))])]}

    if cat == "list":
        cmd_tok = pick_cmd_token(rng, "list-buffers")
        bools = ["r"] if rng.random() < 0.45 else []
        valued = []
        if rng.random() < 0.65:
            valued.append(("O", rng.choice(BUF_SORT_ORDERS)))
        return {"category": cat, "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued)]}

    if cat == "load":
        cmd_tok = pick_cmd_token(rng, "load-buffer")
        valued = []
        if rng.random() < 0.55:
            valued.append(("b", pick_name(prefer_live=False)))
        fbytes = rng.choice(BUF_FILE_DATA_POOL)
        use_stdin = rng.random() < 0.25
        if use_stdin:
            path = b"-"
            return {
                "category": cat,
                "argv": [cmd_tok, *format_flag_tokens(rng, [], valued), path],
                "file_bytes": fbytes,
                "use_stdin": True,
            }
        path = str(Path(scratch_dir) / f"load_{step_idx}.bin").encode("utf-8")
        return {
            "category": cat,
            "argv": [cmd_tok, *format_flag_tokens(rng, [], valued), path],
            "file_bytes": fbytes,
            "load_path": path,
        }

    if cat == "save":
        cmd_tok = pick_cmd_token(rng, "save-buffer")
        bools = ["a"] if rng.random() < 0.35 else []
        valued = []
        if rng.random() < 0.55:
            valued.append(("b", pick_name(prefer_live=True)))
        use_stdout = rng.random() < 0.50
        if use_stdout:
            return {
                "category": cat,
                "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued), b"-"],
                "save_stdout": True,
            }
        path = str(Path(scratch_dir) / f"save_{step_idx}.bin").encode("utf-8")
        preseed = b"OLD\n" if rng.random() < 0.5 else None
        return {
            "category": cat,
            "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued), path],
            "save_path": path,
            "save_preseed": preseed,
            "save_append": "a" in bools,
        }

    cmd_tok = pick_cmd_token(rng, "paste-buffer")
    bools = []
    valued = []
    if rng.random() < 0.30:
        bools.append("d")
    if rng.random() < 0.50:
        bools.append("p")
    if rng.random() < 0.35:
        bools.append("r")
    if rng.random() < 0.35:
        bools.append("S")
    if rng.random() < 0.30:
        valued.append(("s", rng.choice(BUF_SEPARATORS)))
    if rng.random() < 0.55:
        valued.append(("b", pick_name(prefer_live=True)))
    target_pid = None
    if pane_ids:
        target_pid = rng.choice(pane_ids)
        if target_pid != pane_ids[0] or rng.random() < 0.65:
            valued.append(("t", f"%{target_pid}".encode("ascii")))
    return {
        "category": cat,
        "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued)],
        "target_pid": target_pid,
    }


def buf_answers_match(cmd_name, is_raw_stdout, tmux_ans, model_ans, captured_pane):
    if model_ans.get("bad"):
        return False
    if model_ans["ok"] and is_raw_stdout:
        model_stdout = b"".join(model_ans["lines"])
    else:
        model_stdout = b"".join(line + b"\n" for line in model_ans["lines"])
    if tmux_ans["stdout"] != model_stdout:
        return False
    tmux_ok = tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b""
    if tmux_ok:
        if not model_ans["ok"]:
            return False
    else:
        if model_ans["ok"] or tmux_ans["exit"] == 0:
            return False
        if strip_trailing_nl(tmux_ans["stderr"]) != model_ans["error"]:
            return False
    if captured_pane is not None:
        if captured_pane != model_ans["pane"]:
            return False
    return True


def run_buffers_sequence(tmux_bin, model_exe, tmux_only, seq_index, seed, max_steps, worker_tag, known_rules):
    rng = random.Random(seed)
    sock_name = f"sbuf-{os.getpid()}-{worker_tag}-{seq_index}"
    no_pane = rng.random() < 0.06
    init_limit = rng.choice((1, 2, 3, 4, 5, 8, 50))
    state = {"live_names": []}
    steps_compared = 0
    tmux_ok = 0
    tmux_err = 0
    prefix = []
    with tempfile.TemporaryDirectory(prefix="tmuxspec-sbuf-") as scratch:
        server = TmuxServer(tmux_bin, sock_name, scratch)
        model = None if tmux_only else ModelProc(model_exe, "buffers")
        try:
            if no_pane:
                server.start_empty_server()
                pane_ids = []
            else:
                server.spawn_reader_session(
                    "s0",
                    [(False, False), (False, True), (True, False), (True, True)],
                    start=True,
                )
                pane_ids = list(server.panes.keys())
            server.must([b"set-option", b"-s", b"buffer-limit", str(init_limit).encode("ascii")])
            if model is not None:
                model.send_expect("reset", "ok")
                model.send_expect(f"limit {init_limit}", "ok")
                if no_pane:
                    model.send_expect("pane 0 0 0", "ok")
                else:
                    model.send_expect("pane 1 0 0", "ok")
            for step_idx in range(max_steps):
                if rng.random() < 0.05:
                    new_lim = rng.choice((1, 2, 3, 5, 10))
                    server.must([b"set-option", b"-s", b"buffer-limit", str(new_lim).encode("ascii")])
                    if model is not None:
                        model.send_expect(f"limit {new_lim}", "ok")
                    prefix.append({"step_index": step_idx, "limit_change": new_lim})
                step = None
                for _ in range(80):
                    cand = gen_buf_step(rng, pane_ids, scratch, step_idx, state)
                    cand["argv"] = [bytes(b for b in tok if b != 0) for tok in cand["argv"]]
                    if step_is_skipped("buffers", cand, known_rules) is None:
                        step = cand
                        break
                if step is None:
                    break
                argv = step["argv"]
                cmd_name, flags, values, pos = classify_argv(argv)
                if "load_path" in step:
                    Path(step["load_path"].decode("utf-8")).write_bytes(step["file_bytes"])
                if "save_preseed" in step and step["save_preseed"] is not None:
                    Path(step["save_path"].decode("utf-8")).write_bytes(step["save_preseed"])
                if model is not None and "file_bytes" in step:
                    model.send_expect(f"file {encode_hex(step['file_bytes'])}", "ok")
                target_pid = step.get("target_pid")
                if cmd_name == "paste-buffer":
                    if target_pid is None and pane_ids:
                        target_pid = pane_ids[0]
                    if model is not None:
                        if target_pid is None:
                            model.send_expect("pane 0 0 0", "ok")
                        else:
                            pinfo = server.panes[target_pid]
                            model.send_expect(
                                f"pane 1 {1 if pinfo['input_off'] else 0} {1 if pinfo['bracketed'] else 0}",
                                "ok",
                            )
                offset = server.pane_offset(target_pid) if (cmd_name == "paste-buffer" and target_pid is not None) else None
                stdin_bytes = step["file_bytes"] if step.get("use_stdin") else None
                tmux_ans = server.run(argv, stdin_bytes=stdin_bytes)
                rec = {"step_index": step_idx, "category": step["category"], **serialize_argv(argv)}
                if "file_bytes" in step:
                    rec["file_hex"] = step["file_bytes"].hex()
                prefix.append(rec)
                if not server.alive():
                    return {
                        "index": seq_index,
                        "seed": seed,
                        "steps_compared": steps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_err": tmux_err,
                        "outside": None,
                        "server_gone": {"step_index": step_idx, "prefix": prefix},
                        "mismatch": None,
                    }
                captured_pane = None
                if cmd_name == "paste-buffer" and target_pid is not None:
                    captured_pane = server.capture_pane_since(target_pid, offset, f"b-{seq_index}-{step_idx}")
                if tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b"":
                    tmux_ok += 1
                else:
                    tmux_err += 1
                if tmux_only:
                    continue
                model_ans = model.run_buffers(argv)
                if model_ans.get("outside"):
                    return {
                        "index": seq_index,
                        "seed": seed,
                        "steps_compared": steps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_err": tmux_err,
                        "outside": {"step_index": step_idx, "argv": rec["argv"]},
                        "server_gone": None,
                        "mismatch": None,
                    }
                steps_compared += 1
                is_raw_stdout = cmd_name == "show-buffer" or (cmd_name == "save-buffer" and len(pos) == 1 and pos[0] == b"-")
                if not buf_answers_match(cmd_name, is_raw_stdout, tmux_ans, model_ans, captured_pane):
                    return {
                        "index": seq_index,
                        "seed": seed,
                        "steps_compared": steps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_err": tmux_err,
                        "outside": None,
                        "server_gone": None,
                        "mismatch": {
                            "phase": "step",
                            "step_index": step_idx,
                            "prefix": prefix,
                            "tmux": {
                                "exit": tmux_ans["exit"],
                                "stdout": fmt_bytes(tmux_ans["stdout"]),
                                "stderr": fmt_bytes(tmux_ans["stderr"]),
                                "pane": fmt_bytes(captured_pane) if captured_pane is not None else None,
                            },
                            "model": {
                                "ok": model_ans.get("ok"),
                                "bad": model_ans.get("bad", False),
                                "lines": [fmt_bytes(l) for l in model_ans.get("lines", [])],
                                "error": fmt_bytes(model_ans["error"]) if "error" in model_ans else None,
                                "pane": fmt_bytes(model_ans["pane"]) if "pane" in model_ans else None,
                            },
                        },
                    }
                if cmd_name == "save-buffer" and "save_path" in step and tmux_ans["exit"] == 0:
                    saved = Path(step["save_path"].decode("utf-8")).read_bytes()
                    q_argv = [b"show-buffer", b"-b", escape_semi_bytes(values["b"])] if "b" in values else [b"show-buffer"]
                    ref = model.run_buffers(q_argv)
                    if ref.get("ok") and ref["lines"]:
                        base_bytes = (step.get("save_preseed") or b"") if step.get("save_append") else b""
                        expected_saved = base_bytes + ref["lines"][0]
                        if saved != expected_saved:
                            return {
                                "index": seq_index,
                                "seed": seed,
                                "steps_compared": steps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_err": tmux_err,
                                "outside": None,
                                "server_gone": None,
                                "mismatch": {
                                    "phase": "save_file",
                                    "step_index": step_idx,
                                    "prefix": prefix,
                                    "tmux": {"file": fmt_bytes(saved)},
                                    "model": {"expected": fmt_bytes(expected_saved)},
                                },
                            }
                mutates = cmd_name in ("set-buffer", "delete-buffer", "load-buffer") or (
                    cmd_name == "paste-buffer" and "d" in flags
                )
                if mutates:
                    dt = server.run([b"list-buffers"])
                    if not server.alive():
                        return {
                            "index": seq_index,
                            "seed": seed,
                            "steps_compared": steps_compared,
                            "tmux_ok": tmux_ok,
                            "tmux_err": tmux_err,
                            "outside": None,
                            "server_gone": {"step_index": step_idx, "phase": "dump:list", "prefix": prefix},
                            "mismatch": None,
                        }
                    dm = model.run_buffers([b"list-buffers"])
                    if not buf_answers_match("list-buffers", False, dt, dm, None):
                        return {
                            "index": seq_index,
                            "seed": seed,
                            "steps_compared": steps_compared,
                            "tmux_ok": tmux_ok,
                            "tmux_err": tmux_err,
                            "outside": None,
                            "server_gone": None,
                            "mismatch": {
                                "phase": "dump:list-buffers",
                                "step_index": step_idx,
                                "prefix": prefix,
                                "tmux": {
                                    "exit": dt["exit"],
                                    "stdout": fmt_bytes(dt["stdout"]),
                                    "stderr": fmt_bytes(dt["stderr"]),
                                },
                                "model": {
                                    "ok": dm.get("ok"),
                                    "lines": [fmt_bytes(l) for l in dm.get("lines", [])],
                                    "error": fmt_bytes(dm["error"]) if "error" in dm else None,
                                },
                            },
                        }
                    names_res = server.run([b"list-buffers", b"-F", b"#{buffer_name}"])
                    live_names = [ln for ln in names_res["stdout"].split(b"\n") if ln]
                    state["live_names"] = live_names
                    for bname in live_names:
                        sargv = [b"show-buffer", b"-b", escape_semi_bytes(bname)]
                        st = server.run(sargv)
                        sm = model.run_buffers(sargv)
                        if not buf_answers_match("show-buffer", True, st, sm, None):
                            return {
                                "index": seq_index,
                                "seed": seed,
                                "steps_compared": steps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_err": tmux_err,
                                "outside": None,
                                "server_gone": None,
                                "mismatch": {
                                    "phase": f"dump:show:{bname.decode('utf-8', 'replace')}",
                                    "step_index": step_idx,
                                    "prefix": prefix,
                                    "tmux": {
                                        "exit": st["exit"],
                                        "stdout": fmt_bytes(st["stdout"]),
                                        "stderr": fmt_bytes(st["stderr"]),
                                    },
                                    "model": {
                                        "ok": sm.get("ok"),
                                        "lines": [fmt_bytes(l) for l in sm.get("lines", [])],
                                        "error": fmt_bytes(sm["error"]) if "error" in sm else None,
                                    },
                                },
                            }
            return {
                "index": seq_index,
                "seed": seed,
                "steps_compared": steps_compared,
                "tmux_ok": tmux_ok,
                "tmux_err": tmux_err,
                "outside": None,
                "server_gone": None,
                "mismatch": None,
            }
        finally:
            if model is not None:
                model.close()
            server.stop()


KEY_TABLES_POOL = (
    b"prefix",
    b"root",
    b"copy-mode",
    b"copy-mode-vi",
    b"move",
    b"custom",
    b"Custom",
    b"two words",
    b"t1",
    b"t2",
    b"",
    b"a#b",
    b"a'b",
)

KEY_ASCII_POOL = (
    b"a",
    b"A",
    b"z",
    b"0",
    b"9",
    b"#",
    b"$",
    b"%",
    b"~",
    b"'",
    b'"',
    b"\\",
    b"\\;",
    b"{",
    b"}",
    b" ",
    b"\x7f",
    b"-",
    b"!",
)

KEY_NAMED_POOL = (
    b"Space",
    b"Tab",
    b"Enter",
    b"Escape",
    b"BSpace",
    b"BTab",
    b"Up",
    b"Down",
    b"Left",
    b"Right",
    b"up",
    b"F1",
    b"F10",
    b"F12",
    b"IC",
    b"Insert",
    b"DC",
    b"Delete",
    b"Home",
    b"End",
    b"NPage",
    b"PageDown",
    b"PgDn",
    b"PPage",
    b"PageUp",
    b"PgUp",
    b"KP/",
    b"KP*",
    b"KP-",
    b"KP+",
    b"KP0",
    b"KP5",
    b"KPEnter",
    b"KP.",
    b"[NUL]",
    b"[SOH]",
    b"[BEL]",
    b"[LF]",
    b"[US]",
)

KEY_MODIFIED_POOL = (
    b"C-a",
    b"C-A",
    b"M-a",
    b"S-a",
    b"C-M-a",
    b"C-S-a",
    b"M-S-a",
    b"C-M-S-a",
    b"c-m-s-Up",
    b"M-F1",
    b"S-Up",
    b"C-Up",
    b"M-Left",
    b"C-BSpace",
    b"M-BSpace",
    b"S-BTab",
    b"C-Space",
    b"C-Enter",
    b"C-Tab",
    b"C-Escape",
    b"C-0",
    b"C-2",
    b"C-3",
    b"C-?",
    b"C-#",
    b"C-$",
    b"C-%",
    b"C-&",
    b"C-*",
    b"C-}",
    b"C-,",
    b"C-\\",
    b"C--",
    b"C-\\;",
    b"C-[NUL]",
    b"C-[SOH]",
    b"C-M-BSpace",
    b"M-C-#",
    b"^A",
    b"^a",
    b"^?",
    b"^[",
    b"^@",
    b"^\x01",
    b"^\x7f",
    b"^M-a",
    b"C-M-F10",
    b"M-KP5",
)

KEY_SPECIAL_POOL = (
    b"None",
    b"none",
    b"Any",
    b"any",
    b"User0",
    b"User42",
    b"User+5",
    b"User-0",
    b"User5junk",
    b"User1000",
    b"User1001",
    b"0x00",
    b"0x01",
    b"0x01junk",
    b"0x+1",
    b"0x 2",
    b"0x0x03",
    b"0x1b",
    b"0x1f",
    b"0x41",
    b"0x7f",
    b"0xe9",
    "é".encode(),
    "M-中".encode(),
    "C-λ".encode(),
    "́".encode(),
    b"MouseDown1Pane",
    b"MouseUp1Pane",
    b"MouseDrag1Pane",
    b"WheelUpPane",
    b"MouseMovePane",
    b"DoubleClick1Pane",
    b"C-MouseDown1Pane",
)

KEY_INVALID_POOL = (
    b"",
    b"not-a-key",
    b"typo",
    b"Q-a",
    b"C-",
    b"M-",
    b"S-",
    b"\x01",
    b"0x",
    b"0x80000000",
    b"0xd800",
    b"0x140000",
    b"\xc3",
    b"User9999",
)

KEY_NOTES_POOL = (
    b"",
    b"0",
    b"00",
    b"short note",
    b"note with # and \"quotes\"",
    b"line1\nline2",
    b"a=b",
)

KEY_BIND_CMD_STRINGS = (
    b"",
    b"display-message hi",
    b"display-message a ; display-message b",
    b"display-message \"a;b\"",
    b"if-shell -F 1 { display-message a ; display-message b } { list-buffers }",
    b"splitp -h",
    b"list-buffers",
    b"send-keys a b",
    b"no-such-command-ever",
    b"display-message -Z",
    b"FOO=bar ; display-message $FOO",
)

KEY_BIND_ARGV_TAILS = (
    [b"display-message", b"hi"],
    [b"display-message", b"a;b"],
    [b"display-message", b"a\\;", b"display-message", b"b"],
    [b"display-message", b"a\\\\;"],
    [b"display-message", b"a", b"\\;", b"list-buffers"],
    [b"splitp", b"-v"],
    [b"display-message", b"hello world", b"extra"],
)

KEY_LIST_FORMATS = (
    b"",
    b"#{key_table}/#{key_string}",
    b"#{key_table}|#{key_string}|#{key_repeat}|#{key_note}|#{key_command}",
    b"#{notes_only}:#{key_has_repeat}:#{key_string_width}:#{key_table_width}:#{key_prefix}",
    b"plain text ##",
)

KEY_HEX_SEND_POOL = (
    b"00",
    b"41",
    b"0x41",
    b"0X42",
    b"ff",
    b" +f",
    b"\t1b",
    b"-0",
    b"0a",
    b"7f",
    b"80",
    b"G1",
    b"f ",
    b"-1",
    b"100",
    b"",
)


def gen_key_token(rng, include_invalid=True):
    buckets = [
        (KEY_ASCII_POOL, 24),
        (KEY_NAMED_POOL, 26),
        (KEY_MODIFIED_POOL, 26),
        (KEY_SPECIAL_POOL, 14),
    ]
    if include_invalid:
        buckets.append((KEY_INVALID_POOL, 10))
    return rng.choice(pick_weighted(rng, buckets))


def gen_keys_step(rng, state):
    roll = rng.random()
    if roll < 0.025:
        return {
            "category": "keys_bad_parse",
            "argv": rng.choice((
                [b"bind-key"],
                [b"bind-key", b"-Z", b"x", b"list-buffers"],
                [b"bind-key", b"-=", b"x", b"list-buffers"],
                [b"bind-key", b"-?"],
                [b"bind-key", b"-T"],
                [b"unbind-key", b"-Z", b"x"],
                [b"unbind-key", b"-T", b"prefix", b"x", b"extra"],
                [b"list-keys", b"-Z"],
                [b"list-keys", b"a", b"b"],
                [b"send-keys", b"-Z", b"a"],
                [b"send-keys", b"-N"],
                [b"send-prefix", b"extra"],
                [b";"],
                [b""],
            )),
        }
    if roll < 0.032:
        return {
            "category": "keys_outside",
            "argv": rng.choice((
                [b"send-keys", b"-t", b"%0", b"a"],
                [b"send-keys", b"-c", b"nosuch", b"a"],
                [b"send-keys", b"-X", b"cancel"],
                [b"send-keys", b"-M"],
                [b"send-keys", b"-K", b"a"],
                [b"send-keys", b"-N", b"#{pane_id}", b"a"],
                [b"send-prefix", b"-t", b"%0"],
                [b"bind-key", b"-T", b"t1", b"0x41", b"display-message"],
                [b"bind-key", b"-T", b"t1", "é".encode("utf-8"), b"display-message"],
                [b"unbind-key", b"-q", b"-T", b"t1", b"0xe9"],
                [b"list-keys", b"-F", b"#{?key_repeat,r,n}"],
            )),
        }

    def pick_table(allow_missing=True):
        cands = list(state["tables"])
        if allow_missing:
            cands.extend([b"nosuch_tbl", b"t1", b"t2", b"custom", b"Custom", b"two words", b""])
        return rng.choice(cands)

    cat = pick_weighted(
        rng,
        (
            ("bind", 28),
            ("unbind", 18),
            ("list", 24),
            ("send", 24),
            ("send_prefix", 6),
        ),
    )

    if cat == "bind":
        cmd_tok = pick_cmd_token(rng, "bind-key")
        bools = []
        valued = []
        if rng.random() < 0.28:
            bools.append("n")
        if rng.random() < 0.35:
            bools.append("r")
        if rng.random() < 0.65:
            tbl = rng.choice(KEY_TABLES_POOL)
            valued.append(("T", tbl))
            if tbl not in state["tables"]:
                state["tables"].append(tbl)
        if rng.random() < 0.45:
            valued.append(("N", rng.choice(KEY_NOTES_POOL)))
        key = gen_key_token(rng, include_invalid=True)
        add_dd = key.startswith(b"-") or rng.random() < 0.08
        flags = format_flag_tokens(rng, bools, valued, add_dd=add_dd)
        form = rng.randrange(10)
        if form < 2:
            return {"category": "bind_edit", "argv": [cmd_tok, *flags, key]}
        if form < 6:
            return {"category": "bind_str", "argv": [cmd_tok, *flags, key, rng.choice(KEY_BIND_CMD_STRINGS)]}
        return {"category": "bind_argv", "argv": [cmd_tok, *flags, key, *rng.choice(KEY_BIND_ARGV_TAILS)]}

    if cat == "unbind":
        cmd_tok = pick_cmd_token(rng, "unbind-key")
        bools = []
        valued = []
        if rng.random() < 0.20:
            bools.append("a")
        if rng.random() < 0.25:
            bools.append("n")
        if rng.random() < 0.30:
            bools.append("q")
        if rng.random() < 0.65:
            tbl = pick_table(allow_missing=True)
            if "a" in bools and tbl == b"prefix" and rng.random() < 0.75:
                tbl = rng.choice((b"root", b"custom", b"Custom", b"t1", b"t2", b"nosuch_tbl", b"two words", b""))
            valued.append(("T", tbl))
        elif "a" in bools and "n" not in bools and rng.random() < 0.75:
            valued.append(("T", rng.choice((b"root", b"custom", b"t1", b"t2", b"nosuch_tbl"))))
        if "a" in bools:
            flags = format_flag_tokens(rng, bools, valued)
            if rng.random() < 0.20:
                return {"category": "unbind_a_key", "argv": [cmd_tok, *flags, b"x"]}
            return {"category": "unbind_all", "argv": [cmd_tok, *flags]}
        if rng.random() < 0.12:
            return {"category": "unbind_missing", "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued)]}
        key = gen_key_token(rng, include_invalid=True)
        add_dd = key.startswith(b"-") or rng.random() < 0.08
        return {"category": "unbind_one", "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued, add_dd=add_dd), key]}

    if cat == "list":
        cmd_tok = pick_cmd_token(rng, "list-keys")
        bools = []
        valued = []
        if rng.random() < 0.25:
            bools.append("1")
        if rng.random() < 0.30:
            bools.append("a")
        if rng.random() < 0.35:
            bools.append("N")
        if rng.random() < 0.35:
            bools.append("r")
        if rng.random() < 0.65:
            valued.append(("T", pick_table(allow_missing=True)))
        if rng.random() < 0.45:
            valued.append(("O", rng.choice(BUF_SORT_ORDERS)))
        if rng.random() < 0.28:
            valued.append(("P", rng.choice((b"", b"C-a", b"PRE", b"a b"))))
        if rng.random() < 0.28:
            valued.append(("F", rng.choice(KEY_LIST_FORMATS)))
        if "N" in bools and not any(key == "T" for key, _ in valued):
            tables = state["notes_tables"]
            if not all(tables.values()):
                valued.append(("T", next((table for table, exists in tables.items() if exists), b"root")))
        if rng.random() < 0.40:
            key = gen_key_token(rng, include_invalid=True)
            add_dd = key.startswith(b"-") or rng.random() < 0.08
            return {"category": "list", "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued, add_dd=add_dd), key]}
        return {"category": "list", "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued)]}

    if cat == "send_prefix":
        cmd_tok = pick_cmd_token(rng, "send-prefix")
        if rng.random() < 0.45:
            return {"category": "send_prefix", "argv": [cmd_tok, b"-2"]}
        return {"category": "send_prefix", "argv": [cmd_tok]}

    cmd_tok = pick_cmd_token(rng, "send-keys")
    bools = []
    valued = []
    if rng.random() < 0.22:
        bools.append("l")
    if rng.random() < 0.22:
        bools.append("H")
    if rng.random() < 0.15:
        bools.append("F")
    if rng.random() < 0.12:
        bools.append("R")
    if rng.random() < 0.32:
        valued.append(("N", rng.choice((b"1", b"2", b"3", b" +2", b"0", b"-1", b"4294967296", b"abc", b""))))
    sub = rng.random()
    if sub < 0.10:
        return {"category": "send_empty", "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued)]}
    n_args = rng.randint(1, 4)
    args = []
    for _ in range(n_args):
        if "H" in bools:
            args.append(rng.choice(KEY_HEX_SEND_POOL))
        elif "l" in bools:
            args.append(rng.choice((
                b"hello",
                b"Up",
                b"C-a",
                b"#{pane_id}",
                b"a b",
                b"a\nb\tc\x01\x7f",
                b"",
                "café 日本 🚀".encode("utf-8"),
                ("é" * 1024).encode("utf-8"),
                b"raw\x80\xff",
            )))
        else:
            if rng.random() < 0.72:
                args.append(gen_key_token(rng, include_invalid=True))
            else:
                args.append(rng.choice((b"hello", b"#{pane_id}", b"a b", "café".encode("utf-8"), b"")))
    add_dd = any(a.startswith(b"-") for a in args) or rng.random() < 0.12
    return {"category": "send", "argv": [cmd_tok, *format_flag_tokens(rng, bools, valued, add_dd=add_dd), *args]}


def has_unescaped_semi(argv):
    for raw in argv:
        if raw.endswith(b";") and not (len(raw) >= 2 and raw[-2:-1] == b"\\"):
            return True
    return False


def keys_answers_match(tmux_ans, model_ans, captured_pane, quiet_unbind_failed=False):
    if model_ans.get("bad"):
        return False
    model_stdout = b"".join(line + b"\n" for line in model_ans["lines"])
    if tmux_ans["stdout"] != model_stdout:
        return False
    if quiet_unbind_failed:
        return (not model_ans["ok"]) and model_ans["error"] == b"" and tmux_ans["stderr"] == b""
    tmux_ok = tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b""
    if tmux_ok:
        if not model_ans["ok"]:
            return False
    else:
        if model_ans["ok"] or tmux_ans["exit"] == 0:
            return False
        if strip_trailing_nl(tmux_ans["stderr"]) != model_ans["error"]:
            return False
    if captured_pane is not None and "keys" in model_ans:
        expected_pane = encode_keys_tokens(model_ans["keys"])
        if captured_pane != expected_pane:
            return False
    return True


def run_keys_sequence(tmux_bin, model_exe, tmux_only, seq_index, seed, max_steps, worker_tag, known_rules):
    rng = random.Random(seed)
    sock_name = f"skey-{os.getpid()}-{worker_tag}-{seq_index}"
    state = {
        "tables": [b"prefix", b"root", b"copy-mode", b"copy-mode-vi", b"move"],
        "notes_tables": {b"prefix": True, b"root": True},
    }
    steps_compared = 0
    tmux_ok = 0
    tmux_err = 0
    prefix = []
    with tempfile.TemporaryDirectory(prefix="tmuxspec-skey-") as scratch:
        server = TmuxServer(tmux_bin, sock_name, scratch)
        model = None if tmux_only else ModelProc(model_exe, "keys")
        try:
            server.spawn_reader_session("s0", [(False, False)], start=True)
            pid0 = next(iter(server.panes.keys()))
            if model is not None:
                model.send_expect("reset", "ok 0")
            for step_idx in range(max_steps):
                step = None
                for _ in range(80):
                    cand = gen_keys_step(rng, state)
                    cand["argv"] = [bytes(b for b in tok if b != 0) for tok in cand["argv"]]
                    if step_is_skipped("keys", cand, known_rules) is None:
                        step = cand
                        break
                if step is None:
                    break
                argv = step["argv"]
                cmd_name, flags, values, pos = classify_argv(argv)
                is_send = cmd_name in ("send-keys", "send-prefix")
                offset = server.pane_offset(pid0) if is_send else None
                probe_quiet = cmd_name == "unbind-key" and "q" in flags and not has_unescaped_semi(argv)
                quiet_unbind_failed = False
                if probe_quiet:
                    tmux_ans = server.run(argv + [b";", b"display-message", b"-p", b"__UNBIND_OK__"])
                    if tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b"":
                        if tmux_ans["stdout"] == b"__UNBIND_OK__\n":
                            tmux_ans["stdout"] = b""
                        elif tmux_ans["stdout"] == b"":
                            quiet_unbind_failed = True
                else:
                    tmux_ans = server.run(argv)
                rec = {"step_index": step_idx, "category": step["category"], **serialize_argv(argv)}
                prefix.append(rec)
                if not server.alive():
                    return {
                        "index": seq_index,
                        "seed": seed,
                        "steps_compared": steps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_err": tmux_err,
                        "outside": None,
                        "server_gone": {"step_index": step_idx, "prefix": prefix},
                        "mismatch": None,
                    }
                captured_pane = server.capture_pane_since(pid0, offset, f"k-{seq_index}-{step_idx}") if is_send else None
                if tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b"" and not quiet_unbind_failed:
                    tmux_ok += 1
                else:
                    tmux_err += 1
                if tmux_only:
                    if cmd_name in ("bind-key", "unbind-key"):
                        for table in state["notes_tables"]:
                            table_dump = server.run([b"list-keys", b"-T", table])
                            state["notes_tables"][table] = table_dump["exit"] == 0
                    continue
                expect_keys = is_send and not ("c" in flags or "t" in flags or "M" in flags or "K" in flags)
                if expect_keys:
                    if cmd_name == "send-keys" and "Z" in flags:
                        expect_keys = False
                    if cmd_name == "send-keys" and "N" in flags and "N" not in values:
                        expect_keys = False
                    if cmd_name == "send-prefix" and len(pos) > 0:
                        expect_keys = False
                model_ans = model.run_keys(argv, expect_keys_line=expect_keys)
                if model_ans.get("outside"):
                    return {
                        "index": seq_index,
                        "seed": seed,
                        "steps_compared": steps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_err": tmux_err,
                        "outside": {"step_index": step_idx, "argv": rec["argv"]},
                        "server_gone": None,
                        "mismatch": None,
                    }
                steps_compared += 1
                if not keys_answers_match(tmux_ans, model_ans, captured_pane, quiet_unbind_failed=quiet_unbind_failed):
                    exp_pane = encode_keys_tokens(model_ans["keys"]) if "keys" in model_ans else None
                    return {
                        "index": seq_index,
                        "seed": seed,
                        "steps_compared": steps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_err": tmux_err,
                        "outside": None,
                        "server_gone": None,
                        "mismatch": {
                            "phase": "step",
                            "step_index": step_idx,
                            "prefix": prefix,
                            "tmux": {
                                "exit": tmux_ans["exit"],
                                "quiet_unbind_failed": quiet_unbind_failed,
                                "stdout": fmt_bytes(tmux_ans["stdout"]),
                                "stderr": fmt_bytes(tmux_ans["stderr"]),
                                "pane": fmt_bytes(captured_pane) if captured_pane is not None else None,
                            },
                            "model": {
                                "ok": model_ans.get("ok"),
                                "bad": model_ans.get("bad", False),
                                "lines": [fmt_bytes(l) for l in model_ans.get("lines", [])],
                                "error": fmt_bytes(model_ans["error"]) if "error" in model_ans else None,
                                "keys": model_ans.get("keys"),
                                "pane_expected": fmt_bytes(exp_pane) if exp_pane is not None else None,
                            },
                        },
                    }
                if cmd_name in ("bind-key", "unbind-key"):
                    dumps = [("all", [b"list-keys"])]
                    for tbl in state["tables"]:
                        dumps.append((f"notes:{tbl.decode('utf-8', 'replace')}", [b"list-keys", b"-N", b"-T", escape_semi_bytes(tbl)]))
                    for dname, dargv in dumps:
                        dt = server.run(dargv)
                        if dargv[-1] in state["notes_tables"]:
                            state["notes_tables"][dargv[-1]] = dt["exit"] == 0
                        if not server.alive():
                            return {
                                "index": seq_index,
                                "seed": seed,
                                "steps_compared": steps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_err": tmux_err,
                                "outside": None,
                                "server_gone": {"step_index": step_idx, "phase": f"dump:{dname}", "prefix": prefix},
                                "mismatch": None,
                            }
                        dm = model.run_keys(dargv, expect_keys_line=False)
                        if dm.get("outside"):
                            return {
                                "index": seq_index,
                                "seed": seed,
                                "steps_compared": steps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_err": tmux_err,
                                "outside": {"step_index": step_idx, "phase": f"dump:{dname}", "argv": [a.decode("utf-8", "replace") for a in dargv]},
                                "server_gone": None,
                                "mismatch": None,
                            }
                        if not keys_answers_match(dt, dm, None):
                            return {
                                "index": seq_index,
                                "seed": seed,
                                "steps_compared": steps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_err": tmux_err,
                                "outside": None,
                                "server_gone": None,
                                "mismatch": {
                                    "phase": f"dump:{dname}",
                                    "step_index": step_idx,
                                    "prefix": prefix,
                                    "dump_argv": [a.decode("utf-8", "replace") for a in dargv],
                                    "tmux": {
                                        "exit": dt["exit"],
                                        "stdout": fmt_bytes(dt["stdout"]),
                                        "stderr": fmt_bytes(dt["stderr"]),
                                    },
                                    "model": {
                                        "ok": dm.get("ok"),
                                        "lines": [fmt_bytes(l) for l in dm.get("lines", [])],
                                        "error": fmt_bytes(dm["error"]) if "error" in dm else None,
                                    },
                                },
                            }
            return {
                "index": seq_index,
                "seed": seed,
                "steps_compared": steps_compared,
                "tmux_ok": tmux_ok,
                "tmux_err": tmux_err,
                "outside": None,
                "server_gone": None,
                "mismatch": None,
            }
        finally:
            if model is not None:
                model.close()
            server.stop()


RUNNERS = {
    "env": run_env_sequence,
    "buffers": run_buffers_sequence,
    "keys": run_keys_sequence,
}


def run_worker(job):
    mode, tmux_bin, model_exe, tmux_only, items, max_steps, worker_tag, known_rules = job
    runner = RUNNERS[mode]
    out = []
    for seq_index, seed in items:
        out.append(runner(tmux_bin, model_exe, tmux_only, seq_index, seed, max_steps, worker_tag, known_rules))
    return out


def print_mismatch(rec):
    mm = rec["mismatch"]
    print(f"MISMATCH seq={rec['index']} seed={rec['seed']} step={mm['step_index']} phase={mm['phase']}")
    print("  sequence:")
    for item in mm.get("prefix", []):
        print(f"    {item['step_index']}: {json.dumps(item['argv'], ensure_ascii=False)}")
    last_step = mm["prefix"][-1] if mm.get("prefix") else {}
    print(f"  cmd: {json.dumps(last_step, ensure_ascii=False)}")
    if "dump_argv" in mm:
        print(f"  dump: {json.dumps(mm['dump_argv'], ensure_ascii=False)}")
    print(f"  tmux:  {json.dumps(mm['tmux'], ensure_ascii=False)}")
    print(f"  model: {json.dumps(mm['model'], ensure_ascii=False)}")


def main():
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--env", action="store_true")
    group.add_argument("--buffers", action="store_true")
    group.add_argument("--keys", action="store_true")
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("--model", default=None)
    parser.add_argument("--tmux-only", action="store_true")
    parser.add_argument("--random", type=int, required=True)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--steps", type=int, default=60)
    parser.add_argument("--skip-known", default=None)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--out", default=None)
    args = parser.parse_args()

    mode = "env" if args.env else ("buffers" if args.buffers else "keys")
    model_exe = args.model or DEFAULT_MODELS[mode]
    args.tmux, reference = check_reference(args.tmux)
    if not args.tmux_only and not Path(model_exe).is_file():
        sys.exit(f"model executable not found: {model_exe}")
    known_rules = load_known_rules(args.skip_known)

    items = [(idx, args.seed + idx) for idx in range(args.random)]
    workers = max(1, min(args.jobs, len(items))) if items else 1
    if workers == 1:
        records = run_worker((mode, args.tmux, model_exe, args.tmux_only, items, args.steps, 0, known_rules))
    else:
        chunks = [items[i::workers] for i in range(workers)]
        records = []
        with concurrent.futures.ProcessPoolExecutor(workers) as pool:
            jobs = [
                (mode, args.tmux, model_exe, args.tmux_only, chunk, args.steps, widx, known_rules)
                for widx, chunk in enumerate(chunks)
            ]
            for part in pool.map(run_worker, jobs):
                records.extend(part)
    records.sort(key=lambda r: r["index"])

    steps_compared = sum(r["steps_compared"] for r in records)
    tmux_ok = sum(r["tmux_ok"] for r in records)
    tmux_err = sum(r["tmux_err"] for r in records)
    mismatches = [r for r in records if r["mismatch"] is not None]
    outsides = [r for r in records if r["outside"] is not None]
    server_gone = [r for r in records if r["server_gone"] is not None]

    for rec in mismatches:
        print_mismatch(rec)

    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(
            json.dumps(
                {
                    **reference,
                    "seeds": [args.seed],
                    "mode": mode,
                    "tmux_only": args.tmux_only,
                    "seed": args.seed,
                    "sequences": len(records),
                    "steps_limit": args.steps,
                    "steps_compared": steps_compared,
                    "mismatched": len(mismatches),
                    "outside_count": len(outsides),
                    "server_gone_count": len(server_gone),
                    "mismatches": mismatches,
                    "outside": outsides,
                    "server_gone": server_gone,
                },
                indent=1,
                ensure_ascii=False,
            )
            + "\n",
            encoding="utf-8",
        )

    if args.tmux_only:
        print(
            f"random: {len(records)} sequences, {tmux_ok} accepted, {tmux_err} refused, "
            f"{len(server_gone)} ended the tmux server (tmux-only)"
        )
    else:
        print(
            f"random: {len(records)} sequences, {steps_compared} steps compared, "
            f"{len(mismatches)} mismatched, {len(outsides)} outside, "
            f"{len(server_gone)} ended the tmux server"
        )
    sys.exit(1 if mismatches else 0)


if __name__ == "__main__":
    main()
