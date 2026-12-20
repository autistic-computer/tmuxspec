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

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
FORMAT_CONDITION = re.compile(rb"^[ \t]*%(?:if|elif)\b[^\n]*#", re.MULTILINE)
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import parse_observe
from reference import check_reference


COMMANDS = (
    ("attach-session", "attach", "c:dEf:rt:x", 0, 0, None),
    ("bind-key", "bind", "nrN:T:", 1, -1, "all"),
    ("break-pane", "breakp", "abdPF:n:s:t:Wx:X:y:Y:", 0, 0, None),
    ("capture-pane", "capturep", "ab:CeE:FHIJLMNpPqRS:Tt:", 0, 0, None),
    ("choose-buffer", None, "F:f:K:kNO:rt:yZ", 0, 1, "all"),
    ("choose-client", None, "F:f:hiK:kNO:rt:yZ", 0, 1, "all"),
    ("choose-tree", None, "F:f:GhK:kNO:rst:wyZ", 0, 1, "all"),
    ("clear-history", "clearhist", "Ht:", 0, 0, None),
    ("clear-prompt-history", "clearphist", "T:", 0, 0, None),
    ("clock-mode", None, "t:", 0, 0, None),
    ("command-prompt", None, "1CbeFiklI:NPp:t:T:", 0, 1, "all"),
    ("confirm-before", "confirm", "bc:p:t:y", 1, 1, "all"),
    ("copy-mode", None, "dekHMqSs:t:u", 0, 0, None),
    ("customize-mode", None, "F:f:kNt:yZ", 0, 0, None),
    ("delete-buffer", "deleteb", "b:", 0, 0, None),
    ("detach-client", "detach", "aE:s:t:P", 0, 0, None),
    ("display-menu", "menu", "b:c:C:H:s:S:MOt:T:x:y:", 1, -1, "menu"),
    ("display-message", "display", "aCc:d:jlINpt:F:v", 0, 1, None),
    ("display-popup", "popup", "Bb:Cc:d:e:Eh:kNs:S:t:T:w:x:y:", 0, -1, None),
    ("display-panes", "displayp", "d:kNs:t:Z", 0, 1, "all"),
    ("find-window", "findw", "CiNrt:TZ", 1, 1, None),
    ("has-session", "has", "t:", 0, 0, None),
    ("if-shell", "if", "bFt:", 2, 3, "if_shell"),
    ("join-pane", "joinp", "bdfhvp:l:s:t:", 0, 0, None),
    ("kill-pane", "killp", "af:t:", 0, 0, None),
    ("kill-server", None, "", 0, 0, None),
    ("kill-session", None, "aCgf:t:", 0, 0, None),
    ("kill-window", "killw", "af:t:", 0, 0, None),
    ("last-pane", "lastp", "det:Z", 0, 0, None),
    ("last-window", "last", "t:", 0, 0, None),
    ("link-window", "linkw", "abdks:t:", 0, 0, None),
    ("list-buffers", "lsb", "F:f:O:r", 0, 0, None),
    ("list-clients", "lsc", "F:f:O:rt:", 0, 0, None),
    ("list-commands", "lscm", "F:", 0, 1, None),
    ("list-keys", "lsk", "1aF:NO:P:rT:", 0, 1, None),
    ("list-panes", "lsp", "aF:f:O:rst:", 0, 0, None),
    ("list-sessions", "ls", "F:f:O:r", 0, 0, None),
    ("list-windows", "lsw", "aF:f:O:rt:", 0, 0, None),
    ("load-buffer", "loadb", "b:t:w", 1, 1, None),
    ("lock-client", "lockc", "t:", 0, 0, None),
    ("lock-server", "lock", "", 0, 0, None),
    ("lock-session", "locks", "t:", 0, 0, None),
    ("move-pane", "movep", "bdD::fhMvl:L::P:R::s:t:U::X:Y:z:", 0, 0, None),
    ("move-window", "movew", "abdkrs:t:", 0, 0, None),
    ("new-pane", "newp", "AbB:Cc:Dde:EfF:hIkl:KLMm:Op:PR:s:S:t:T:vWx:X:y:Y:Z", 0, -1, None),
    ("new-session", "new", "Ac:dDe:EF:f:n:Ps:t:x:Xy:", 0, -1, None),
    ("new-window", "neww", "abc:de:EF:kn:PSt:", 0, -1, None),
    ("next-layout", "nextl", "t:", 0, 0, None),
    ("next-window", "next", "at:", 0, 0, None),
    ("paste-buffer", "pasteb", "db:prSs:t:", 0, 0, None),
    ("pipe-pane", "pipep", "IOot:", 0, 1, None),
    ("previous-layout", "prevl", "t:", 0, 0, None),
    ("previous-window", "prev", "at:", 0, 0, None),
    ("refresh-client", "refresh", "A:B:cC:Df:r:F:lLRSt:U", 0, 1, None),
    ("rename-session", "rename", "t:", 1, 1, None),
    ("rename-window", "renamew", "t:", 1, 1, None),
    ("resize-pane", "resizep", "D::L::MR::Tt:U::x:y:Z", 0, 1, None),
    ("resize-window", "resizew", "aADLRt:Ux:y:", 0, 1, None),
    ("respawn-pane", "respawnp", "c:e:Ekt:", 0, -1, None),
    ("respawn-window", "respawnw", "c:e:Ekt:", 0, -1, None),
    ("rotate-window", "rotatew", "Dt:UZ", 0, 0, None),
    ("run-shell", "run", "bd:Ct:Es:c:", 0, -1, "run_shell"),
    ("save-buffer", "saveb", "ab:", 1, 1, None),
    ("select-layout", "selectl", "Enopt:", 0, 1, None),
    ("select-pane", "selectp", "DdegLlMmP:RT:t:UZ", 0, 0, None),
    ("select-window", "selectw", "lnpTt:", 0, 0, None),
    ("send-keys", "send", "c:FHKlMN:Rt:X", 0, -1, None),
    ("send-prefix", None, "2t:", 0, 0, None),
    ("server-access", None, "adglrw", 0, 1, None),
    ("set-buffer", "setb", "ab:t:n:w", 0, 1, None),
    ("set-environment", "setenv", "Fhgrt:u", 1, 2, None),
    ("set-hook", None, "agpERTt:uB:w", 0, 2, "set_opt"),
    ("set-option", "set", "aFgopqst:uUw", 1, 2, "set_opt"),
    ("set-window-option", "setw", "aFgoqt:u", 1, 2, "set_opt"),
    ("show-buffer", "showb", "b:", 0, 0, None),
    ("show-environment", "showenv", "hgst:", 0, 1, None),
    ("show-hooks", None, "BF:gpt:w", 0, 1, None),
    ("show-messages", "showmsgs", "JTt:", 0, 0, None),
    ("show-options", "show", "AgF:Hpqst:vw", 0, 1, None),
    ("show-prompt-history", "showphist", "T:", 0, 0, None),
    ("show-window-options", "showw", "F:gvt:", 0, 1, None),
    ("source-file", "source", "t:Fnqv", 1, -1, None),
    ("split-window", "splitw", "bB:c:de:EfF:hIkl:m:p:PR:s:S:t:T:vWZ", 0, -1, None),
    ("start-server", "start", "", 0, 0, None),
    ("suspend-client", "suspendc", "t:", 0, 0, None),
    ("swap-pane", "swapp", "dDs:t:UZ", 0, 0, None),
    ("swap-window", "swapw", "ds:t:", 0, 0, None),
    ("switch-client", "switchc", "c:EFlnO:pt:rT:Z", 0, 0, None),
    ("switch-mode", None, "F:kst:wZ", 0, 1, "all"),
    ("unbind-key", "unbind", "anqT:", 0, 1, None),
    ("unlink-window", "unlinkw", "kt:", 0, 0, None),
    ("wait-for", "wait", "EF:LSUlvw:", 1, 1, None),
)

CMD_BY_NAME = {entry[0]: entry for entry in COMMANDS}
DEFAULT_ALIASES = (
    ("split-pane", CMD_BY_NAME["split-window"]),
    ("splitp", CMD_BY_NAME["split-window"]),
    ("server-info", CMD_BY_NAME["show-messages"]),
    ("info", CMD_BY_NAME["show-messages"]),
    ("choose-window", CMD_BY_NAME["choose-tree"]),
    ("choose-session", CMD_BY_NAME["choose-tree"]),
)
BUILTIN_ALIASES = tuple((entry[1], entry) for entry in COMMANDS if entry[1] is not None)
ALL_ALIAS_NAMES = {name for name, _ in DEFAULT_ALIASES} | {name for name, _ in BUILTIN_ALIASES}
CANON_NAMES = tuple(entry[0] for entry in COMMANDS)


def parse_template(template):
    booleans = []
    required = []
    optional = []
    index = 0
    while index < len(template):
        ch = template[index]
        index += 1
        colons = 0
        while index < len(template) and template[index] == ":":
            colons += 1
            index += 1
        if colons == 0:
            booleans.append(ch)
        elif colons == 1:
            required.append(ch)
        else:
            optional.append(ch)
    return booleans, required, optional


PARSED_TEMPLATES = {entry[0]: parse_template(entry[2]) for entry in COMMANDS}


def build_prefix_tables():
    unique = []
    ambiguous = [""]
    seen_ambig = {""}
    for entry in COMMANDS:
        name = entry[0]
        for end in range(1, len(name)):
            prefix = name[:end]
            if prefix in ALL_ALIAS_NAMES:
                continue
            matches = [other for other in CANON_NAMES if other.startswith(prefix)]
            if len(matches) == 1:
                unique.append((prefix, entry))
            elif len(matches) > 1 and prefix not in seen_ambig:
                seen_ambig.add(prefix)
                ambiguous.append(prefix)
    return tuple(unique), tuple(sorted(ambiguous))


UNIQUE_PREFIXES, AMBIGUOUS_PREFIXES = build_prefix_tables()
BLOCK_CMDS = tuple(entry for entry in COMMANDS if entry[5] is not None)
STRING_ARG_CMDS = tuple(entry for entry in COMMANDS if entry[5] is None and entry[4] != 0)
MIN_ARG_CMDS = tuple(entry for entry in COMMANDS if entry[3] > 0)
MAX_ARG_CMDS = tuple(entry for entry in COMMANDS if entry[4] >= 0)
VAL_FLAG_CMDS = tuple(entry for entry in COMMANDS if PARSED_TEMPLATES[entry[0]][1])
OPT_FLAG_CMDS = tuple(entry for entry in COMMANDS if PARSED_TEMPLATES[entry[0]][2])
NO_FLAG_CMDS = tuple(entry for entry in COMMANDS if not entry[2])

ALL_ALNUM = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789"
BAD_FLAG_BYTES = (b"!", b"@", b"#", b"$", b"%", b"^", b"&", b"*", b"(", b")", b"=", b"+", b"/", b"~", b"\x80", b"\xfe")
UNKNOWN_CMD_NAMES = (
    b"no-such-cmd",
    b"bogus",
    b"split-p",
    b"inf",
    b"server-i",
    b"choose-w",
    b"list-sessions-extra",
    b"LIST-SESSIONS",
    b"-p",
    b"--",
    b"-",
    b"display-message hi",
    b"123",
    b"@cmd",
    b"\x80cmd",
)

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

TRICKY_BYTES = (
    b";", b"{", b"}", b"'", b'"', b"\\", b"$", b"~", b"#", b"%", b"=",
    b"\n", b"\r", b"\t", b" ", b"-", b"?", b"\x01", b"\x07", b"\x08",
    b"\x0b", b"\x0c", b"\x1b", b"\x7f", b"\x80", b"\xc2", b"\xc3",
    b"\xe0", b"\xf0", b"\xfe", b"\xff",
)
TRICKY_BYTES_NUL = TRICKY_BYTES + (b"\x00", b"\x00", b"\x00")
HIDDEN_NEW_VARS = (
    b"A", b"B", b"H", b"K", b"M", b"P", b"Z", b"_",
    b"a", b"z", b"A0", b"AA", b"A_", b"_0", b"h1",
)
HIDDEN_EXISTING_VARS = (b"HOME", b"PATH", b"PWD", b"USER")
HIDDEN_VALS = (
    b"",
    b"0",
    b"1",
    b"hello",
    b"a=b=c",
    b'"hello world"',
    b'"a\\nb"',
    b'"a\nB=fake"',
    b'"a\\"b\\\\c\\$d`e"',
    b"'x;y'",
    b"splitp",
    b"a\\000b",
)

STRING_CATEGORIES = (
    ("valid_cmd", 12),
    ("cmd_errors", 12),
    ("quotes_escapes", 14),
    ("semis_lines_comments", 12),
    ("blocks", 12),
    ("assignments", 10),
    ("conditionals", 12),
    ("mutations", 16),
)

ARGV_CATEGORIES = (
    ("valid_cmd", 22),
    ("cmd_errors", 20),
    ("semi_splitting", 20),
    ("literal_syntax_chars", 18),
    ("mutations", 20),
)

FILE_CATEGORIES = (
    ("multiline_cmds", 12),
    ("comments_continuations", 12),
    ("blocks", 14),
    ("aliases", 12),
    ("assignments", 12),
    ("conditionals", 12),
    ("positioned_errors", 12),
    ("mutations", 14),
)

SAFE_WORDS = (
    b"foo",
    b"bar",
    b"0",
    b"1",
    b"10",
    b"50%",
    b"hello",
    b"w:0.0",
    b"target",
    b"tiled",
    b"on",
    b"off",
    b"F1",
    b"C-a",
    b"KEY=VAL",
    b"a-b_c",
    b"a{b",
    b"foo#bar",
    b"%123",
    b"%1%2",
)

SPECIAL_ARGV_WORDS = (
    b"",
    b" ",
    b";",
    b"#",
    b"'",
    b'"',
    b"$",
    b"{",
    b"}",
    b"%",
    b"~",
    b"\\",
    b"-",
    b"--",
    b"-p",
    b"~root",
    b"~no_such_user_xyz",
    b"~ ",
    b"a~b",
    b"foo bar",
    b"a'b",
    b'a"b',
    b'a"b\'c',
    b"$HOME",
    b"${HOME}",
    b"${bad-var}",
    b"$1",
    b"$_x",
    b"$!",
    b"#{version}",
    b"a;b",
    b"a\\;b",
    b"a\nb",
    b"a\r\nb",
    b"a\tb",
    b"a\x07\x08\x1b\x0c\x0b",
    b"a\x01\x7fb",
    b"caf\xc3\xa9",
    b"\xf0\x9f\x98\x80",
    b"a\x80b",
    b"a\xfeb",
    b"a\xffb",
    b"\xc2\x80",
    b"\xed\xa0\x80",
    b"\xf4\x90\x80\x80",
    b"{ list-sessions }",
    b"FOO=bar",
    b"%if",
    b"%endif",
    b"# comment",
    b"\\400",
    b"\\u0041",
    b"\\",
)

NO_HASH_CONDS = (
    b"1",
    b"0",
    b"00",
    b"-1",
    b"true",
    b"false",
    b'""',
    b"''",
    b'"0"',
    b'"1"',
    b"'0'",
    b"'1'",
    b"abc",
    b"$HOME",
    b"$UNSET_XYZ_9",
    b"${UNSET_XYZ_9}",
)


def encode_hex(data):
    return data.hex() if data else "-"


def decode_hex(token):
    if token == "-":
        return b""
    return bytes.fromhex(token)


def pick_weighted(rng, table):
    total = sum(weight for _, weight in table)
    target = rng.randrange(total)
    acc = 0
    for name, weight in table:
        acc += weight
        if target < acc:
            return name
    return table[-1][0]


def format_bytes_field(data, always_hex=False):
    try:
        text = data.decode("utf-8")
        if always_hex:
            return {"text": text, "hex": data.hex()}
        return {"text": text}
    except UnicodeDecodeError:
        return {"text": data.decode("utf-8", "replace"), "hex": data.hex()}


def serialize_input(item, always_hex=False):
    if item["kind"] in ("string", "file"):
        return format_bytes_field(item["data"], always_hex=always_hex)
    texts = []
    hexes = []
    need_hex = always_hex
    for elem in item["argv"]:
        hexes.append(elem.hex())
        try:
            texts.append(elem.decode("utf-8"))
        except UnicodeDecodeError:
            texts.append(elem.decode("utf-8", "replace"))
            need_hex = True
    out = {"argv": texts}
    if need_hex:
        out["argv_hex"] = hexes
    return out


def serialize_answer(ans, always_hex=False):
    if ans.get("server_gone"):
        return {"ok": False, "server_gone": True}
    if ans.get("protocol_error"):
        return {"ok": False, "protocol_error": ans["protocol_error"]}
    if "output" in ans:
        data = ans["output"]
        info = format_bytes_field(data, always_hex=always_hex)
        out = {"ok": ans["ok"], "output": info["text"]}
        if "hex" in info:
            out["hex"] = info["hex"]
    elif ans["ok"]:
        data = ans["commands"]
        info = format_bytes_field(data, always_hex=always_hex)
        out = {"ok": True, "commands": info["text"]}
        if "hex" in info:
            out["hex"] = info["hex"]
    else:
        data = ans["error"]
        info = format_bytes_field(data, always_hex=always_hex)
        out = {"ok": False, "error": info["text"]}
        if "hex" in info:
            out["hex"] = info["hex"]
    if "hidden" in ans and (always_hex or ans["hidden"]):
        out["hidden"] = [item.decode("utf-8", "replace") for item in ans["hidden"]]
        if always_hex:
            out["hidden_hex"] = [item.hex() for item in ans["hidden"]]
    return out


def pick_cmd_and_name(rng, allow_alias=True, allow_prefix=True, subset=None):
    if subset is not None:
        entry = rng.choice(subset)
        choices = [entry[0]]
        if allow_alias and entry[1] is not None:
            choices.append(entry[1])
        return entry, rng.choice(choices).encode("ascii")
    roll = rng.random()
    if allow_alias and roll < 0.14:
        alias, entry = rng.choice(DEFAULT_ALIASES)
        return entry, alias.encode("ascii")
    if allow_alias and roll < 0.34:
        alias, entry = rng.choice(BUILTIN_ALIASES)
        return entry, alias.encode("ascii")
    if allow_prefix and roll < 0.50:
        prefix, entry = rng.choice(UNIQUE_PREFIXES)
        return entry, prefix.encode("ascii")
    entry = rng.choice(COMMANDS)
    return entry, entry[0].encode("ascii")


def rand_str_word(rng, allow_hash=True):
    roll = rng.random()
    if roll < 0.45:
        w = rng.choice(SAFE_WORDS)
        if not allow_hash and b"#" in w:
            w = b"foo"
        return w
    if roll < 0.65:
        choices = [b"'hello world'", b"'a \"b\" $HOME ~'", b"''", b"'foo;bar'", b"'#not'"]
        if not allow_hash:
            choices = [c for c in choices if b"#" not in c]
        return rng.choice(choices)
    if roll < 0.85:
        choices = [b'"hello world"', b'"a \'b\' c"', b'""', b'"foo;bar"', b'"\\t\\n\\s"', b'"\\u00e9"']
        return rng.choice(choices)
    return rng.choice((b"a\\ b", b"'foo'\"bar\"baz", b"\\;", b"\\~", b"\\$HOME", b"caf\xc3\xa9"))


def rand_valid_flags(rng, entry, for_argv=False):
    booleans, required, optional = PARSED_TEMPLATES[entry[0]]
    tokens = []
    used_flags = set()
    if booleans and rng.random() < 0.65:
        count = rng.randint(1, min(4, len(booleans) + 1))
        if rng.random() < 0.6:
            cluster = "".join(rng.choice(booleans) for _ in range(count))
            for ch in cluster:
                used_flags.add(ch)
            tokens.append(b"-" + cluster.encode("ascii"))
        else:
            for _ in range(count):
                ch = rng.choice(booleans)
                used_flags.add(ch)
                tokens.append(b"-" + ch.encode("ascii"))
    if required and rng.random() < 0.65:
        for _ in range(rng.randint(1, min(3, len(required)))):
            ch = rng.choice(required)
            used_flags.add(ch)
            val = rng.choice(SPECIAL_ARGV_WORDS) if for_argv else rand_str_word(rng)
            if for_argv and val.endswith(b";"):
                val = b"val"
            style = rng.random()
            if style < 0.35 and val and not for_argv and b" " not in val and b";" not in val and b"}" not in val:
                if booleans and rng.random() < 0.4:
                    bch = rng.choice(booleans)
                    used_flags.add(bch)
                    tokens.append(b"-" + bch.encode("ascii") + ch.encode("ascii") + val)
                else:
                    tokens.append(b"-" + ch.encode("ascii") + val)
            elif style < 0.50:
                tokens.append(b"-" + ch.encode("ascii"))
                tokens.append(rng.choice((b"-p", b"--", b"-", b"''" if not for_argv else b"", b"=val", b"-7")))
            else:
                tokens.append(b"-" + ch.encode("ascii"))
                tokens.append(val)
    if optional and rng.random() < 0.8:
        for _ in range(rng.randint(1, min(3, len(optional)))):
            ch = rng.choice(optional)
            used_flags.add(ch)
            mode = rng.randrange(5)
            if mode == 0:
                tokens.append(b"-" + ch.encode("ascii"))
            elif mode == 1:
                tokens.append(b"-" + ch.encode("ascii") + rng.choice((b"5", b"-3", b"10")))
            elif mode == 2:
                tokens.append(b"-" + ch.encode("ascii"))
                tokens.append(rng.choice((b"5", b"-7", b"-", b"-?", b"''" if not for_argv else b"")))
            elif mode == 3:
                tokens.append(b"-" + ch.encode("ascii"))
                if booleans:
                    bch = rng.choice(booleans)
                    used_flags.add(bch)
                    tokens.append(b"-" + bch.encode("ascii"))
            else:
                tokens.append(b"-" + ch.encode("ascii"))
                tokens.append(b"--")
                return tokens, used_flags, True
    if rng.random() < 0.2:
        tokens.append(b"--")
        return tokens, used_flags, True
    return tokens, used_flags, False


def accepts_block(entry, used_flags, idx, prev_args):
    cb = entry[5]
    if cb is None:
        return False
    if cb == "all":
        return True
    if cb == "if_shell":
        return idx in (1, 2)
    if cb == "run_shell":
        return "C" in used_flags
    if cb == "set_opt":
        return "B" in used_flags or idx == 1
    if cb == "menu":
        pos = 0
        while pos < idx:
            name = prev_args[pos]
            if name in (b"", b"''", b'""'):
                pos += 1
            else:
                if idx == pos + 2:
                    return True
                if idx < pos + 3:
                    return False
                pos += 3
        return False
    return False


def gen_simple_cmd_str(rng, depth=0, subset=None):
    entry, name = pick_cmd_and_name(rng, subset=subset)
    flags, used_flags, had_dd = rand_valid_flags(rng, entry, for_argv=False)
    lower, upper = entry[3], entry[4]
    hi = min(upper, 4) if upper >= 0 else 4
    lo = min(lower, hi)
    count = rng.randint(lo, hi)
    pos_args = []
    for idx in range(count):
        if depth < 2 and accepts_block(entry, used_flags, idx, pos_args) and rng.random() < 0.55:
            pos_args.append(gen_block(rng, depth + 1))
        elif idx == 0 and had_dd and rng.random() < 0.45:
            pos_args.append(rng.choice((b"-p", b"--", b"-", b"-?")))
        elif entry[5] == "menu" and idx % 3 == 0 and rng.random() < 0.35:
            pos_args.append(rng.choice((b"''", b'""', b"item")))
        else:
            w = rand_str_word(rng)
            if idx == 0 and not had_dd and w.startswith(b"-") and w != b"-":
                w = b"arg"
            pos_args.append(w)
    parts = [name, *flags, *pos_args]
    return b" ".join(parts)


def gen_block(rng, depth=1):
    style = rng.randrange(6)
    if style == 0:
        return rng.choice((b"{}", b"{ }", b"{\n}"))
    if style == 1:
        inner = gen_simple_cmd_str(rng, depth=depth)
        return rng.choice((b"{ " + inner + b" }", b"{" + inner + b"}"))
    if style == 2:
        c1 = gen_simple_cmd_str(rng, depth=depth)
        c2 = gen_simple_cmd_str(rng, depth=depth)
        return b"{ " + c1 + b" ; " + c2 + b" }"
    if style == 3:
        c1 = gen_simple_cmd_str(rng, depth=depth)
        c2 = gen_simple_cmd_str(rng, depth=depth)
        return b"{\n" + c1 + b"\n" + c2 + b"\n}"
    if style == 4 and depth < 3:
        c1 = gen_simple_cmd_str(rng, depth=depth, subset=BLOCK_CMDS)
        return b"{ " + c1 + b" }"
    c1 = gen_simple_cmd_str(rng, depth=depth)
    return b"{ A=1 ; " + c1 + b" }"


def gen_str_valid_cmd(rng):
    roll = rng.random()
    if roll < 0.12:
        return rng.choice((b"", b"   \t  ", b"   list-sessions  \t "))
    if roll < 0.24:
        return rng.choice((
            b"resize-pane -L -L 5",
            b"resize-pane -L 5 -L",
            b"resize-pane -L -D 5",
            b"resize-pane -D 5 -L",
            b"resize-pane -L -x 10",
            b"move-pane -D -D 3",
            b"move-pane -D 3 -D",
            b"display-message -p -p -v -F a -F b hi",
            b"split-window -e A=1 -e B=2 -hh",
        ))
    if roll < 0.36:
        entry = rng.choice(OPT_FLAG_CMDS)
        return gen_simple_cmd_str(rng, subset=(entry,))
    return gen_simple_cmd_str(rng)


def gen_str_cmd_errors(rng):
    kind = rng.randrange(11)
    if kind == 0:
        return rng.choice(UNKNOWN_CMD_NAMES)
    if kind == 1:
        prefix = rng.choice(AMBIGUOUS_PREFIXES)
        if prefix == "":
            return rng.choice((b"''", b'""', b"'' arg"))
        return prefix.encode("ascii") + (b" arg" if rng.random() < 0.3 else b"")
    if kind == 2:
        entry, name = pick_cmd_and_name(rng, subset=NO_FLAG_CMDS if rng.random() < 0.35 else None)
        booleans = PARSED_TEMPLATES[entry[0]][0]
        if booleans and rng.random() < 0.5:
            return name + b" -" + rng.choice(booleans).encode("ascii") + b"?"
        return name + b" -?"
    if kind == 3:
        _, name = pick_cmd_and_name(rng)
        return name + b" -" + rng.choice(BAD_FLAG_BYTES)
    if kind == 4:
        entry, name = pick_cmd_and_name(rng)
        booleans, required, optional = PARSED_TEMPLATES[entry[0]]
        known = set(booleans) | set(required) | set(optional)
        unknown = [ch for ch in ALL_ALNUM if ch not in known]
        ch = rng.choice(unknown)
        return name + b" -" + ch.encode("ascii")
    if kind == 5:
        entry, name = pick_cmd_and_name(rng, subset=VAL_FLAG_CMDS)
        ch = rng.choice(PARSED_TEMPLATES[entry[0]][1])
        return name + b" -" + ch.encode("ascii")
    if kind == 6:
        entry, name = pick_cmd_and_name(rng, subset=VAL_FLAG_CMDS + OPT_FLAG_CMDS)
        _, required, optional = PARSED_TEMPLATES[entry[0]]
        ch = rng.choice(required + optional)
        inner = b"{ no-such-cmd }" if rng.random() < 0.3 else b"{ list-sessions }"
        return name + b" -" + ch.encode("ascii") + b" " + inner
    if kind == 7:
        entry, name = pick_cmd_and_name(rng, subset=MIN_ARG_CMDS)
        n = rng.randrange(entry[3])
        args = [b"a"] * n
        return b" ".join([name, *args])
    if kind == 8:
        entry, name = pick_cmd_and_name(rng, subset=MAX_ARG_CMDS)
        n = entry[4] + rng.randint(1, 3)
        args = [b"a"] * n
        if rng.random() < 0.3 and entry[5] is None:
            args[-1] = b"{ list-sessions }"
        return b" ".join([name, *args])
    if kind == 9:
        roll = rng.randrange(5)
        if roll == 0:
            entry, name = pick_cmd_and_name(rng, subset=STRING_ARG_CMDS)
            return name + b" { list-sessions }"
        if roll == 1:
            return b"if-shell -F { list-sessions } { list-windows }"
        if roll == 2:
            return b"run-shell { list-sessions }"
        if roll == 3:
            return b"set-option { list-sessions } val"
        return b"display-menu a { list-sessions } b"
    return rng.choice((
        b"display-message -t { bad-cmd }",
        b"no-such-cmd { bad-inner }",
        b"list-sessions { bad-inner }",
        b"if-shell -F 1 { bad-inner } { list-sessions }",
        b"display-menu { list-sessions }",
    ))


def gen_str_quotes_escapes(rng):
    cmd = rng.choice((b"display-message", b"send-keys", b"set-buffer", b"display"))
    kind = rng.randrange(13)
    if kind == 0:
        escapes = (b"\\a", b"\\b", b"\\e", b"\\f", b"\\s", b"\\v", b"\\r", b"\\n", b"\\t",
                   b"\\q", b"\\8", b"\\9", b"\\\\", b'\\"', b"\\'", b"\\$", b"\\~", b"\\;",
                   b"\\{", b"\\}", b"\\#", b"\\ ")
        body = b"".join(rng.choice(escapes) for _ in range(rng.randint(1, 6)))
        wrap = rng.randrange(4)
        if wrap == 0:
            return cmd + b" " + body
        if wrap == 1:
            return cmd + b' "' + body + b'"'
        if wrap == 2:
            return cmd + b" '" + body + b"'"
        return cmd + b" a\\"
    if kind == 1:
        octals = (
            b"\\000", b"\\001", b"\\012", b"\\040", b"\\075", b"\\101", b"\\177", b"\\200", b"\\377",
            b"\\400", b"\\512", b"\\777", b"\\01", b"\\1xQ", b"\\0\nnext", b"\\3", b"\\08",
        )
        tok = b"".join(rng.choice(octals) for _ in range(rng.randint(1, 3)))
        if rng.random() < 0.5:
            return cmd + b' "a' + tok + b'b"'
        return cmd + b" a" + tok + b"b"
    if kind == 2:
        unis = (
            b"\\u0000", b"\\u0041", b"\\u00e9", b"\\u03bb", b"\\u0085", b"\\u4e2d", b"\\uffff",
            b"\\u00\\\n41", b"\\u123g", b"\\u00", b"\\u00\nx", b"\\ud800", b"\\udfff",
            b"\\U00000000", b"\\U00000041", b"\\U0001f600", b"\\U0001f980", b"\\U0010ffff",
            b"\\U00110000", b"\\Uffffffff", b"\\U0000d800", b"\\U1234", b"\\U1234567z", b"\\U0000\nx",
        )
        tok = b"".join(rng.choice(unis) for _ in range(rng.randint(1, 2)))
        return cmd + b' "' + tok + b'"'
    if kind == 3:
        cases = (
            b"$HOME",
            b"${HOME}",
            b"${HOME}/sub",
            b"$USER",
            b"${USER}_x",
            b"$UNSET_VAR_99",
            b"${UNSET_VAR_99}",
            b"${}",
            b"$1",
            b"${1}",
            b"'$HOME'",
            b'"$HOME"',
            b"\\$HOME",
            b"$",
            b"$\n",
            b"$ x",
            b"a$!",
            b"${bad-var}",
            b"${HOME",
            b"${HOME\nx",
            b"A=hello\ndisplay-message $A-${A}x",
            b"A=1\nB=\ndisplay-message $A$B$UNSET_99",
            b"A='a;b $HOME'\ndisplay-message $A",
            b"$" + b"a" * 1022,
            b"$" + b"a" * 1023,
            b"${" + b"a" * 1022 + b"}",
            b"${" + b"a" * 1023 + b"}",
        )
        chosen = rng.choice(cases)
        if b"\n" in chosen and b"display-message" in chosen:
            return chosen
        return cmd + b" " + chosen
    if kind == 4:
        cases = (
            b"~",
            b"~/sub",
            b"~root",
            b"~root/sub",
            b"~user",
            b"~user/x",
            b"~no_such_user_xyz_999",
            b"~no_such_user_xyz_999/x",
            b"a~b",
            b'"~"',
            b"'~'",
            b'a"~"',
            b"'a'~",
            b'a""~',
            b'""~',
            b"$UNSET_99~",
            b"\\~",
            b"~root;ls",
            b'"\n  ~"',
            b"~" + b"a" * 1022,
            b"~" + b"a" * 1023,
            b"HOME=/custom/dir\ndisplay-message ~ ~/x",
            b"HOME=\ndisplay-message ~",
        )
        chosen = rng.choice(cases)
        if b"display-message" in chosen:
            return chosen
        return cmd + b" " + chosen
    if kind == 5:
        q = rng.choice((b"'", b'"'))
        inner = rng.choice((
            b"line1\n  line2\n\tline3",
            b"line1\n  # comment\n  line2",
            b"line1\n  #\nDROP\n  line2",
            b"line1\n  #{fmt} #tail",
            b"line1\n  #,x #:y ##z #}w",
            b"line1\r\n  line2",
            b"line1\n  #!ignored",
        ))
        return cmd + b" " + q + inner + q
    if kind == 6:
        return rng.choice((
            cmd + b' "unterminated',
            cmd + b" 'unterminated",
            cmd + b' "unterminated\\',
            cmd + b" 'unterminated\\",
            cmd + b' "a\n  b',
            cmd + b" 'a\n  b",
        ))
    if kind == 7:
        ch = rng.choice((
            b";", b"#", b"'", b'"', b"$", b"{", b"}", b"%", b"~", b" ",
            b"\t", b"\n", b"\x01", b"\x1b", b"\x7f", b"\x80", b"\xfe",
        ))
        if ch in (b";", b"}", b" ", b"\t", b"\n", b"#", b"'"):
            return cmd + b' "' + ch + b'"'
        if ch == b'"':
            return cmd + b" '\"'"
        if ch in (b"$", b"~"):
            return cmd + b" '" + ch + b"'"
        return cmd + b" " + ch
    if kind == 8:
        return rng.choice((
            cmd + b" '' \"\"",
            cmd + b" 'foo'\"bar\"baz",
            cmd + b" a\"b'c\"'d\"e'f",
            cmd + b' "~a b"',
            cmd + b" '~a b'",
            cmd + b' "$a $1 $_ ${x} $!"',
            cmd + b" 'a\\b\\n'",
            cmd + b' "a\\b\\n"',
            cmd + b" 'a\"b\\nc'",
            cmd + b" 'a\"b\\c'",
            cmd + b" '\"~\"'",
            cmd + b" '~\"'",
        ))
    if kind == 9:
        if rng.random() < 0.45:
            return cmd + b" " + rng.choice((
                b"\xc2\x80\xc2\x9f",
                b"\xed\xa0\x80",
                b"\xe0\x9f\xbf",
                b"\xf4\x90\x80\x80",
                b"\xf4\xbf\xbf\xbf",
                b"\\u007f\\u0080\\u009f\\u00a0\\ufffd\\U0001f600",
            ))
        raw = bytes(rng.choice(range(0x80, 0xFF)) for _ in range(rng.randint(1, 4)))
        return cmd + b" a" + raw + b"b"
    if kind == 10:
        return rng.choice((
            cmd + b" a\xffb",
            cmd + b" a\xff\xffb",
            cmd + b' "a\xffb"',
            cmd + b" 'a\xffb'",
        ))
    if kind == 11:
        return rng.choice((
            b"send-keys ~/sub a~b \"~\" '~' '' \"\"",
            b"display-message \"a \\\"b\\\" \\$HOME ~ \\\\n\"",
            b"display-message '$A' \"${HOME}\" \\$HOME",
            b"display-message caf\xc3\xa9 \xf0\x9f\x98\x80",
        ))
    return rng.choice((
        cmd + b" a\\000b",
        cmd + b" a\\u0000b",
        cmd + b" a\\000\\400",
        b"list-sessions -\\000",
        b"display-message $\\000",
        b"display-message ${\\000}",
        b"display-message ~\\000",
        b"\\000",
        b"display-menu \"\\000x\" { list-sessions }",
        b"display-menu \"\\000x\" a k { list-sessions }",
        b"display-message \"a\n  #\\000\nb\"",
    ))


def gen_str_semis_lines_comments(rng):
    c1 = gen_simple_cmd_str(rng)
    c2 = gen_simple_cmd_str(rng)
    kind = rng.randrange(12)
    if kind == 0:
        return c1 + b" ; " + c2
    if kind == 1:
        return c1 + b";" + c2
    if kind == 2:
        return c1 + rng.choice((b" ;", b";", b" ;;", b" ; ; "))
    if kind == 3:
        return c1 + rng.choice((b" ;; ", b" ; ; ", b";;")) + c2
    if kind == 4:
        return rng.choice((b"; " + c1, b";" + c1, b";;", b";"))
    if kind == 5:
        return rng.choice((
            b"send-keys \\; list-sessions",
            b"send-keys ; list-sessions",
            b"send-keys \\\\; list-sessions",
            b"display-message a\\;b",
            b"display-message ';'",
            b'display-message ";"',
        ))
    if kind == 6:
        return rng.choice((
            b"# full line comment",
            c1 + b" # trailing comment",
            b"display-message foo#bar",
            b"display-message '#not a comment'",
            b'display-message "#not a comment"',
            c1 + b" ; # comment",
            b"# comment\\\nstill comment\n" + c1,
            b"#{not-a-format}\n" + c1,
        ))
    if kind == 7:
        return rng.choice((
            b"display-message \\\n-p \\\nhello",
            b"display-message foo\\\nbar",
            b"display-message foo\\\\\n" + c1,
            b"display-message foo\\\\\\\nbar",
            b"display-message 'a\\\nb'",
            b'display-message "a\\\nb"',
            b"display-message a\\\n\\\nb",
            b"display-message a\\\r\nb",
            b"\\\n" + c1,
            c1 + b"\\\n",
        ))
    if kind == 8:
        sep = rng.choice((b"\n", b"\r\n", b"\n\n", b"\r\n\r\n"))
        return c1 + sep + c2 + (sep if rng.random() < 0.5 else b"")
    if kind == 9:
        return rng.choice((
            b"display-message a\rb",
            b"\r",
            b"display-message a\x0b\x0c",
            c1 + b"\r\n" + c2 + b"\r\n",
        ))
    if kind == 10:
        return b"A=val\ndisplay-message $A\\\\\\\nq"
    return c1 + b"\n# mid comment\n" + c2 + b" ; " + gen_simple_cmd_str(rng)


def gen_str_blocks(rng):
    kind = rng.randrange(10)
    if kind == 0:
        return gen_simple_cmd_str(rng, subset=BLOCK_CMDS)
    if kind == 1:
        b1 = gen_block(rng, depth=1)
        b2 = gen_block(rng, depth=1)
        return b"if-shell -F 1 " + b1 + b" " + b2
    if kind == 2:
        depth = rng.randint(2, 8)
        return b"if-shell -F 1 { " * depth + b"list-sessions" + b" }" * depth
    if kind == 3:
        return rng.choice((
            b"bind-key F1 { run-shell -C { display-message hi } }",
            b"set-option -s default-client-command { list-sessions ; list-windows }",
            b"set-hook -B a:b:c { list-sessions } { list-windows }",
            b"set-hook { list-sessions }",
            b"run-shell -C { list-sessions } { list-windows }",
            b"display-menu a k { list-sessions } '' b k2 { list-windows }",
            b"display-menu '' a k { list-sessions }",
            b"display-menu ''",
            b"display-menu '' ''",
            b"display-menu a b {} c",
            b"choose-tree { list-sessions }",
            b"confirm-before { list-sessions }",
            b"command-prompt { display-message hi }",
        ))
    if kind == 4:
        return rng.choice((
            b"display-message { list-sessions }",
            b"list-sessions { list-windows }",
            b"if-shell -F { list-sessions } { list-windows }",
            b"run-shell { list-sessions }",
            b"set-option { list-sessions } on",
            b"display-menu { list-sessions }",
            b"display-menu a { list-sessions }",
        ))
    if kind == 5:
        return rng.choice((
            b"if-shell -F 1 { list-sessions",
            b"if-shell -F 1 list-sessions }",
            b"{ list-sessions }",
            b"{}",
            b"}",
            b"if-shell -F 1 { { list-sessions } }",
            b"if-shell -F 1 { ; list-sessions }",
        ))
    if kind == 6:
        return rng.choice((
            b"display-message a{b}",
            b"display-message a{b}c",
            b"display-message \\{a\\}",
            b"display-message '{a}'",
            b'display-message "{a}"',
            b"send-keys a{b c}d",
        ))
    if kind == 7:
        return rng.choice((
            b"if-shell -F 1 {\nA=fromblock\ndisplay-message $A\n}\ndisplay-message $A",
            b"if-shell -F 1 {\n%hidden H=blockhid\ndisplay-message $H\n}\ndisplay-message $H",
            b"if-shell -F 1 {\n%if 1\nlist-sessions\n%else\nbogus\n%endif\n}",
            b"if-shell -F 1 { %if 1\nlist-sessions\n%endif }",
            b"if-shell -F 1 { %if 1\nlist-sessions\n}\n%endif",
        ))
    if kind == 8:
        return rng.choice((
            b"choose-window { list-sessions }",
            b"choose-window { ls }",
            b"choose-window { splitp }",
            b"choose-window { choose-session }",
            b"choose-session { info }",
            b"splitp { list-sessions }",
            b"info { list-sessions }",
        ))
    return b"if-shell -F 1 {\n" + gen_simple_cmd_str(rng) + b"\n" + gen_simple_cmd_str(rng) + b"\n}"


def gen_str_assignments(rng):
    kind = rng.randrange(12)
    if kind == 0:
        return rng.choice((
            b"A=1",
            b"A=",
            b"A==x",
            b"_9=val",
            b'A="hello world"',
            b"A='x;y'",
            b'"A=B"',
            b"A\\=x",
            b"A\\075x",
            b"A\\u003dx",
        ))
    if kind == 1:
        return rng.choice((
            b"A=hello display-message $A",
            b"A=1 display-message ${A}2",
            b"A=hello\ndisplay-message -p $A",
            b"A=1\nB=2\ndisplay-message $A-$B",
            b"A=X=1\ndisplay-message $A",
        ))
    if kind == 2:
        return rng.choice((
            b"list-sessions ; DROP=1",
            b"list-sessions ; DROP=1 ; list-windows",
            b"A=1 ; display-message $A",
            b"list-sessions ; A=val ; display-message $A",
            b"list-sessions ; A=1 display-message $A",
            b"display-message a ; %if 1 A=1 %endif ; display-message b",
        ))
    if kind == 3:
        return rng.choice((
            b"%hidden SECRET=42\ndisplay-message $SECRET",
            b"%hidden H=\ndisplay-message $H",
            b"%hidden H=1\nH=2\ndisplay-message $H",
            b"H=1\n%hidden H=2\ndisplay-message $H",
        ))
    if kind == 4:
        return rng.choice((
            b"A=1 B=2 list-sessions",
            b"A=1 B=2",
            b"%hidden A=1 list-sessions",
            b"%hidden A=1 ; list-sessions",
            b"list-sessions ; %hidden A=1",
            b"%hidden notassign",
            b"%hidden 1A=x",
        ))
    if kind == 5:
        return rng.choice((
            b"1A=x",
            b"=x",
            b"A-B=x",
            b"display-message KEY=VAL",
            b"display-message A=1 B=2",
        ))
    if kind == 6:
        return rng.choice((
            b"A=leak\nno-such-cmd",
            b"A=leak ; no-such-cmd",
            b"%hidden H=leak\n%endif",
            b"A=leak\nlist-sessions -Z",
        ))
    if kind == 7:
        return rng.choice((
            b"HOME=/tmp/alt\ndisplay-message ~ ~/x",
            b"HOME=\ndisplay-message ~",
            b"USER=other\ndisplay-message $USER",
        ))
    if kind == 8:
        return b"A=B=1\n$A\ndisplay-message $B"
    if kind == 9:
        return b"A\\000=1"
    if kind == 10:
        return rng.choice((
            b"A=1\\0002\ndisplay-message $A",
            b"A=" + b"a" * 1000 + b"\nB=" + b"$A" * 17,
            b"A=" + b"a" * 1000 + b"\n%hidden B=" + b"$A" * 17,
            b"A=" + b"a" * 1000 + b"\n%if 0\nB=" + b"$A" * 17 + b"\n%endif",
        ))
    return b"A=splitp\n$A -h"


def gen_str_conditionals(rng):
    c1 = rng.choice(NO_HASH_CONDS)
    c2 = rng.choice(NO_HASH_CONDS)
    cmd1 = gen_simple_cmd_str(rng)
    cmd2 = gen_simple_cmd_str(rng)
    cmd3 = gen_simple_cmd_str(rng)
    kind = rng.randrange(12)
    if kind == 0:
        return b"%if " + c1 + b"\n" + cmd1 + b"\n%endif"
    if kind == 1:
        return b"%if " + c1 + b"\n" + cmd1 + b"\n%else\n" + cmd2 + b"\n%endif"
    if kind == 2:
        return b"%if " + c1 + b"\n" + cmd1 + b"\n%elif " + c2 + b"\n" + cmd2 + b"\n%else\n" + cmd3 + b"\n%endif"
    if kind == 3:
        return b"%if " + c1 + b"\n" + cmd1 + b"\n%elif " + c2 + b"\n" + cmd2 + b"\n%endif"
    if kind == 4:
        return b"%if " + c1 + b" " + cmd1 + b" %endif"
    if kind == 5:
        return b"%if " + c1 + b" " + cmd1 + b" %else " + cmd2 + b" %endif"
    if kind == 6:
        return b"%if " + c1 + b" " + cmd1 + b" %elif " + c2 + b" " + cmd2 + b" %else " + cmd3 + b" %endif"
    if kind == 7:
        return rng.choice((
            b"list-sessions ; %if " + c1 + b" " + cmd1 + b" %endif ; list-windows",
            b"%if " + c1 + b"\n%if " + c2 + b"\n" + cmd1 + b"\n%else\n" + cmd2 + b"\n%endif\n%endif",
            b"%if " + c1 + b" %if " + c2 + b" " + cmd1 + b" %endif %endif",
            b"%if " + c1 + b" if-shell -F 1 {\n" + cmd1 + b"\n} %endif",
        ))
    if kind == 8:
        return rng.choice((
            b"%if 1\nA=fromif\n%elif 1\nA=fromelif\n%endif\ndisplay-message $A",
            b"%if 1\nA=fromif\n%elif 0\nA=no\n%else\nA=fromelse\n%endif\ndisplay-message $A",
            b"%if 0\n%if 1\nA=no\n%endif\n%endif\ndisplay-message $A",
            b"%if 0\n%hidden H=no\n%else\n%hidden H=yes\n%endif\ndisplay-message $H",
            b"V=1\n%if $V\nlist-sessions\n%else\nbogus\n%endif",
            b"V=0\n%if $V\nbogus\n%else\nlist-windows\n%endif",
        ))
    if kind == 9:
        return rng.choice((
            b"%if 1\nlist-sessions\n%else\nno-such-cmd\n%endif",
            b"%if 0\nno-such-cmd\n%else\nlist-sessions\n%endif",
            b"%if 1\nlist-sessions\n%else\n; syntax-err\n%endif",
            b"%if 0\n; syntax-err\n%else\nlist-sessions\n%endif",
            b"%if 1\n\n%else\n\n%endif",
            b"%if 1\n# comment\n%endif",
        ))
    if kind == 10:
        return rng.choice((
            b"%if 1\nlist-sessions",
            b"%if 1\n%endif",
            b"%else",
            b"%endif",
            b"%elif 1\nlist-sessions\n%endif",
            b"%if\nlist-sessions\n%endif",
            b"%if 1 %hidden A=1 %endif",
            b"%if 1\nlist-sessions\n%endif;",
            b"%bogus 1",
            b"%if 1 ; list-sessions %endif",
            b"%if 1\nlist-sessions\n%else\nlist-windows\n%else\nls\n%endif",
            b"%if 1\nlist-sessions\n%else\n%elif 1\nls\n%endif",
            b"%if \\000\nlist-sessions\n%endif",
            b"%if 1\n" * 6 + b"list-sessions\n" + b"%endif\n" * 6,
        ))
    return rng.choice((
        b"display-message %123",
        b"display-message %1%2",
        b"display-message %%",
        b"%123",
        b"list-sessions ; %if 1\nlist-windows\n%endif",
    ))


def mutate_bytes(rng, data, forbid_cond_hash=False, max_len=14000, allow_nul=False):
    buf = bytearray(data)
    ops = rng.randint(1, 4)
    tricky = TRICKY_BYTES_NUL if allow_nul else TRICKY_BYTES
    lo = 0 if allow_nul else 1
    for _ in range(ops):
        op = rng.randrange(6)
        if op == 0 or not buf:
            b = rng.choice(tricky)[0] if rng.random() < 0.7 else rng.randint(lo, 255)
            pos = rng.randint(0, len(buf))
            buf.insert(pos, b)
        elif op == 1:
            start = rng.randrange(len(buf))
            end = min(len(buf), start + rng.randint(1, 4))
            del buf[start:end]
        elif op == 2:
            pos = rng.randrange(len(buf))
            buf[pos] = rng.choice(tricky)[0] if rng.random() < 0.7 else rng.randint(lo, 255)
        elif op == 3:
            start = rng.randrange(len(buf))
            end = min(len(buf), start + rng.randint(1, 6))
            pos = rng.randint(0, len(buf))
            buf[pos:pos] = buf[start:end]
        elif op == 4 and len(buf) >= 2:
            i = rng.randrange(len(buf))
            j = rng.randrange(len(buf))
            buf[i], buf[j] = buf[j], buf[i]
        else:
            pos = rng.randint(0, len(buf))
            del buf[pos:]
    out = bytes(buf) if allow_nul else bytes(b for b in buf if b != 0)
    if forbid_cond_hash and (b"%if" in out or b"%elif" in out) and b"#" in out:
        out = out.replace(b"#", b"@")
    if len(out) > max_len:
        out = out[:max_len]
    return out


def rand_hidden_var(rng, include_existing=True):
    if include_existing and rng.random() < 0.25:
        return rng.choice(HIDDEN_EXISTING_VARS)
    return rng.choice(HIDDEN_NEW_VARS)


def rand_hidden_assign_expr(rng, name, val):
    style = rng.randrange(6)
    if style == 0:
        return name + b"=" + val
    if style == 1:
        return b'"' + name + b"=" + b"v" + b'"'
    if style == 2:
        return name + b"\\=" + (val if val and b" " not in val and b"\n" not in val else b"v")
    if style == 3:
        return name + b"\\075" + (val if val and b" " not in val and b"\n" not in val else b"v")
    if style == 4:
        return name + b"\\u003d" + (val if val and b" " not in val and b"\n" not in val else b"v")
    return name + b"=" + val


def gen_hidden_lines(rng, for_file=False):
    kind = rng.randrange(10)
    if kind == 0:
        names = rng.sample(list(HIDDEN_NEW_VARS) + list(HIDDEN_EXISTING_VARS), rng.randint(2, 6))
        lines = [b"%hidden " + v + b"=" + rng.choice(HIDDEN_VALS) for v in names]
        reads = b"-".join(b"${" + v + b"}" if rng.random() < 0.5 else b"$" + v for v in names[:4])
        lines.append(b"display-message " + reads)
        return lines
    if kind == 1:
        v1 = rand_hidden_var(rng)
        v2 = rand_hidden_var(rng, include_existing=False)
        val1 = rng.choice(HIDDEN_VALS)
        val2 = rng.choice(HIDDEN_VALS)
        sub = rng.randrange(7)
        lines = [b"%hidden " + v1 + b"=" + val1, b"%hidden " + v2 + b"=" + val2]
        if sub == 0:
            lines.append(v1 + b"=" + val2)
        elif sub == 1:
            lines.append(v1 + b"=" + val2 + b" display-message $" + v1 + b"-$" + v2)
        elif sub == 2:
            lines.append(b"list-sessions ; " + v1 + b"=" + val2)
        elif sub == 3:
            lines.append(v1 + b"=")
        elif sub == 4:
            lines.append(rand_hidden_assign_expr(rng, v1, val2))
        elif sub == 5:
            lines.append(b"X=" + v1 + b"=plain")
            lines.append(b"$X")
        else:
            lines.append(b"if-shell -F 1 {\n" + v1 + b"=cleared\n}")
        lines.append(b"display-message $" + v1 + b"-$" + v2)
        return lines
    if kind == 2:
        sub = rng.randrange(6)
        if sub == 0:
            v = rng.choice(HIDDEN_EXISTING_VARS)
            if v == b"HOME":
                return [b"%hidden HOME=/tmp/hid_home", b"display-message ~ ~/sub $HOME"]
            return [b"%hidden " + v + b"=" + rng.choice(HIDDEN_VALS), b"display-message $" + v]
        v = rand_hidden_var(rng)
        val1 = rng.choice(HIDDEN_VALS)
        val2 = rng.choice(HIDDEN_VALS)
        if sub == 1:
            return [v + b"=" + val1, b"%hidden " + v + b"=" + val2, b"display-message $" + v]
        if sub == 2:
            return [v + b"=" + val1 + b" list-sessions", b"%hidden " + v + b"=" + val2, b"display-message $" + v]
        if sub == 3:
            return [v + b"=" + val1, b"%hidden " + rand_hidden_assign_expr(rng, v, val2), b"display-message $" + v]
        if sub == 4:
            return [v + b"=" + val1, b"X=" + v + b"=hid", b"%hidden $X", b"display-message $" + v]
        return [v + b"=" + val1, b"if-shell -F 1 {\n%hidden " + v + b"=" + val2 + b"\n}", b"display-message $" + v]
    if kind == 3:
        pool = rng.sample(list(HIDDEN_NEW_VARS) + list(HIDDEN_EXISTING_VARS), rng.randint(2, 4))
        lines = []
        for _ in range(rng.randint(3, 8)):
            v = rng.choice(pool)
            val = rng.choice(HIDDEN_VALS)
            mode = rng.randrange(4)
            if mode == 0:
                lines.append(b"%hidden " + v + b"=" + val)
            elif mode == 1:
                lines.append(v + b"=" + val)
            elif mode == 2:
                lines.append(v + b"=" + val + b" display-message $" + v)
            else:
                lines.append(b"list-sessions ; " + v + b"=" + val)
        lines.append(b"display-message " + b"-".join(b"$" + v for v in pool))
        return lines
    if kind == 4:
        v1 = rand_hidden_var(rng)
        v2 = rand_hidden_var(rng, include_existing=False)
        c1 = rng.choice((b"0", b"1"))
        c2 = rng.choice((b"0", b"1"))
        sub = rng.randrange(7)
        if sub == 0:
            return [b"%hidden " + v1 + b"=1", b"%if " + c1, v1 + b"=2", b"%endif", b"display-message $" + v1]
        if sub == 1:
            return [v1 + b"=1", b"%if " + c1, b"%hidden " + v1 + b"=2", b"%endif", b"display-message $" + v1]
        if sub == 2:
            return [
                b"%if 1",
                b"%hidden " + v1 + b"=fromif",
                b"%elif " + c1,
                b"%hidden " + v2 + b"=fromelif",
                v1 + b"=over",
                b"%else",
                b"%hidden " + v2 + b"=fromelse",
                b"%endif",
                b"display-message $" + v1 + b"-$" + v2,
            ]
        if sub == 3:
            return [
                b"%if " + c1,
                b"%if " + c2,
                b"%hidden " + v1 + b"=nested",
                b"%else",
                v1 + b"=else",
                b"%endif",
                b"%endif",
                b"display-message $" + v1,
            ]
        if sub == 4:
            hv = rng.choice((b"0", b"1", b""))
            return [
                b"%hidden " + v1 + b"=" + hv,
                b"%if $" + v1,
                b"list-sessions",
                b"%else",
                b"list-windows",
                b"%endif",
            ]
        if sub == 5:
            return [
                b"%if 1",
                b"list-sessions",
                b"%elif 0",
                b"list-windows",
                b"%else",
                b"%hidden " + v1 + b"=leaked",
                b"%endif",
                b"display-message $" + v1,
            ]
        return [
            b"%hidden " + v1 + b"=keep",
            b"%if 0",
            b"%if 1",
            v1 + b"=nope",
            b"%endif",
            b"%endif",
            b"display-message $" + v1,
        ]
    if kind == 5:
        v1 = rand_hidden_var(rng)
        v2 = rand_hidden_var(rng, include_existing=False)
        sub = rng.randrange(6)
        if sub == 0:
            return [
                b"if-shell -F 1 {\n%hidden " + v1 + b"=1\n} {\n" + v1 + b"=2\n}",
                b"display-message $" + v1,
            ]
        if sub == 1:
            return [
                b"if-shell -F 1 {\n" + v1 + b"=1\n} {\n%hidden " + v1 + b"=2\n}",
                b"display-message $" + v1,
            ]
        if sub == 2:
            return [
                b"bind-key F1 {\n%hidden " + v1 + b"=1\n%hidden " + v2 + b"=2\nlist-sessions\n}",
                b"display-message $" + v1 + b"-$" + v2,
            ]
        if sub == 3:
            return [
                b"display-menu a k {\n%hidden " + v1 + b"=1\n}",
                b"display-message $" + v1,
            ]
        if sub == 4:
            c1 = rng.choice((b"0", b"1"))
            return [
                b"%if " + c1 + b" if-shell -F 1 { %hidden " + v1 + b"=1 } %endif",
                b"display-message $" + v1,
            ]
        return [
            b"%if 1 list-sessions %elif 1 if-shell -F 1 { %hidden " + v1 + b"=1 } %endif",
            b"display-message $" + v1,
        ]
    if kind == 6:
        v = rand_hidden_var(rng)
        sub = rng.randrange(6)
        if sub == 0:
            return [b"%hidden " + v + b"=1", b"display-message " + v + b"=2"]
        if sub == 1:
            return [b"%hid\\\nden " + v + b"=1", b"display-message $" + v]
        if sub == 2:
            return [b"%hidden \\\n" + v + b"=1 # tail", b"display-message $" + v]
        if sub == 3:
            return [b"%hidden " + v + b'="a\n  # comment\n  B=2"', b"display-message $" + v]
        if sub == 4:
            return [b"%hidden " + v + b"=1\\0002", b"display-message $" + v]
        return [b"%hidden " + v + b"=splitp", b"$" + v + b" -h"]
    if kind == 7:
        if for_file and rng.random() < 0.35:
            return [
                rng.choice((
                    b"%hidden A=" + b"a" * 16382,
                    b"%hidden A=" + b"a" * 16383,
                    b"%if 0\n%hidden A=" + b"a" * 16383 + b"\n%endif",
                )),
                b"list-sessions",
            ]
        return [rng.choice((
            b"%hidden notassign",
            b"%hidden 1A=x",
            b"%hidden H=1 ; list-sessions",
            b"list-sessions ; %hidden H=1",
            b"%if 1 %hidden H=1 %endif",
            b"%hidden H\\000=1",
            b"%hidden H=1\nno-such-cmd",
            b"A=" + b"a" * 1000 + b"\n%hidden B=" + b"$A" * 16,
            b"A=" + b"a" * 1000 + b"\n%hidden B=" + b"$A" * 17,
        ))]
    if kind == 8:
        v = rand_hidden_var(rng)
        return [
            b"%hidden " + v + b"=1",
            b"%hidden " + v + b"=2",
            b"display-message $" + v,
        ]
    pool = rng.sample(list(HIDDEN_NEW_VARS), rng.randint(2, 5))
    lines = []
    for v in pool:
        if rng.random() < 0.65:
            lines.append(b"%hidden " + v + b"=" + rng.choice(HIDDEN_VALS))
        else:
            lines.append(v + b"=" + rng.choice(HIDDEN_VALS))
    for v in pool:
        if rng.random() < 0.45:
            lines.append(v + b"=" + rng.choice(HIDDEN_VALS))
        elif rng.random() < 0.45:
            lines.append(b"%hidden " + v + b"=" + rng.choice(HIDDEN_VALS))
    lines.append(gen_simple_cmd_str(rng, depth=1))
    return lines


def gen_str_hidden(rng):
    sep = b"\r\n" if rng.random() < 0.15 else b"\n"
    return sep.join(gen_hidden_lines(rng, for_file=False))


def gen_file_hidden(rng):
    return join_file_lines(rng, gen_hidden_lines(rng, for_file=True))


def gen_argv_hidden(rng):
    v = rand_hidden_var(rng)
    return list(rng.choice((
        (b"display-message", b"%hidden"),
        (b"send-keys", b"%hidden", v + b"=1"),
        (b"display-message", v + b"=1"),
        (b"%hidden", v + b"=1"),
        (b"list-sessions", b";", b"display-message", b"%hidden"),
    )))


def gen_str_nul(rng, with_hidden=False):
    if rng.random() < 0.40:
        esc = rng.choice((b"\\000", b"\\u0000", b"\\U00000000"))
        v = rand_hidden_var(rng)
        cases = [
            b"display-message a" + esc + b"b",
            b'display-message "a' + esc + b'b"',
            b"display-message " + esc + b"b",
            b"list-sessions" + esc + b"extra",
            b"list-sessions -r" + esc + b"Z",
            b"list-sessions -" + esc + b"r",
            b"A" + esc + b"=1",
            b"A=1" + esc + b"2\ndisplay-message $A",
            b"%hidden " + v + b"=1" + esc + b"2\ndisplay-message $" + v,
            b"%hidden " + v + esc + b"=1",
            b"%hidden " + v + b"=1\n" + v + b"=2" + esc + b"3\ndisplay-message $" + v,
            b"%if 0" + esc + b"1\nlist-sessions\n%endif",
            b"%if 1" + esc + b"0\nlist-sessions\n%endif",
            b"%if " + esc + b"1\nlist-sessions\n%endif",
            b"display-message a" + esc + b"\\400",
            b'display-message "a' + esc + b'${bad-var}"',
        ]
        return rng.choice(cases)
    tail = rng.choice((
        b"tail",
        b"; bogus",
        b" ; list-windows",
        b" %endif",
        b"}",
        b'"',
        b"'",
        b"\\400",
        b" ; H=2",
        b"",
    ))
    v = rand_hidden_var(rng)
    kind = rng.randrange(6)
    if kind == 0:
        prefix = rng.choice((
            b"bogus",
            b"list-sessions -Z",
            b"display-message -t",
            b";",
            b"if-shell -F 1 { list-sessions",
            b"%if 1 list-sessions",
            b"display-message \"\\400\"",
            b"display-message \"${bad-var}\"",
            b"display-message ~no_such_user_xyz_999",
            b"display-message a\\",
            b"%bogus",
            b"%hidden notassign",
            b"%if 1",
            b"list-sessions extra",
        ))
        return prefix + b"\x00" + tail
    if kind == 1:
        prefix = rng.choice((
            b" ",
            b"\t",
            b"# comment",
            b"A=1",
            b"%hidden " + v + b"=1",
            b"list-sessions ; A=1",
            b"%if 0 list-sessions %endif",
            b"if-shell -F 0 { %hidden " + v + b"=1 }",
        ))
        return prefix + b"\x00" + tail
    if kind == 2:
        if with_hidden:
            prefix = rng.choice((
                b"%hidden " + v + b"=1",
                b"%hidden " + v + b'="a',
                b"if-shell -F 0 { %hidden " + v + b"=1 }",
                b"if-shell -F 0 { %hidden " + v + b"=1 } ; " + v + b"=2",
                b"%hidden HOME=/tmp/hid",
            ))
            return prefix + b"\x00" + tail
        prefix = rng.choice((
            b"list-sessions",
            b"list-windows",
            b"list-panes",
            b"if-shell -F 0 { list-sessions }",
            b"set-option -s @x foo",
        ))
        return prefix + b"\x00" + tail
    if kind == 3:
        return rng.choice((
            b'set-option -s @x "a\x00b"',
            b"set-option -s @x 'a\x00b'",
            b"set-option -s @x a\x00b",
            b"set-option -s @x a\\\x00b",
            b"set-option -s @x $HOME\x00b",
            b"set-option -s @x ~\x00b",
            b"set-option -s @x ~root\x00b",
            b"set-option -s @x a\rb\x00c",
        ))
    if kind == 4:
        return rng.choice((
            b"list-sessions ;\x00 bogus",
            b"list-sessions ; set-option -s @x a\x00b",
            b"A=1 set-option -s @x $A\x00; bogus",
            b"if-shell -F 0 { list-sessions }\x00; bogus",
            b"%if 1 list-sessions %endif\x00; bogus",
            b"%if 1\x000 list-sessions %endif",
        ))
    return rng.choice((
        b"set-option -s @x \"unterminated\x00\"",
        b"set-option -s @x 'unterminated\x00'",
        b"set-option -s @x \\0\x00",
        b"set-option -s @x ${HOME\x00}",
        b"set-option -s @x $\x00b",
    ))


def gen_file_nul(rng, with_hidden=False):
    c1 = gen_simple_cmd_str(rng, depth=1)
    c2 = gen_simple_cmd_str(rng, depth=1)
    c3 = gen_simple_cmd_str(rng, depth=1)
    kind = rng.randrange(10)
    if kind == 0:
        cases = (
            b"display-message a\x00b",
            b"display-message \x00b",
            b"display-message a\x00",
            b"list-sessions\x00extra",
            b"list-s\x00extra",
            b"splitp\x00extra -h",
            b"ls\x00extra",
            b"list-sessions -r\x00Z",
            b"list-sessions -\x00r",
            b"A\x00=1",
            b"A=\x001",
            b"A=1\x002",
            b"A=1\x00" + b"a" * 16400,
            b"display-message a\x00b ; " + c1,
            b"display-message a\x00; " + c1,
            b"if-shell -F 1 { list-sessions\x00} extra",
            b"display-message a\x00'b'c",
            b'display-message a\x00"b"c',
            b"display-message a\x00\\400",
            b"display-message a\x00${bad-var}",
            b"display-message a\x00~no_such_user_xyz_999",
            b"display-message a\x00\\",
            b"display-message a\x00\xffb",
            b"display-message a\x00\r\n" + c1,
            b"display-message a\x00\\\n" + c1,
        )
        return join_file_lines(rng, [rng.choice(cases), c2])
    if kind == 1:
        cases = (
            b"display-message 'a\x00b'",
            b"display-message '\x00b'",
            b"display-message 'a\x00'",
            b"display-message '\x00'",
            b"display-message 'a\x00b\n  c'",
            b"display-message 'a\n  #\x00b'",
            b"display-message 'a\n  #c\x00\n  b'",
            b"display-message 'a\\\x00b'",
            b"display-message 'a\x00'b",
            b"display-message 'unterminated\x00tail",
        )
        chosen = rng.choice(cases)
        if b"unterminated" in chosen:
            return chosen
        return join_file_lines(rng, [c1, chosen, c2])
    if kind == 2:
        cases = (
            b'display-message "a\x00b"',
            b'display-message "\x00b"',
            b'display-message "a\x00"',
            b'display-message "\x00"',
            b'display-message "a\x00b\n  c"',
            b'display-message "a\n  #\x00b"',
            b'display-message "a\n  #c\x00\n  b"',
            b'display-message "a\x00\\400"',
            b'display-message "a\x00${bad-var}"',
            b'display-message "a\\000\x00b"',
            b'display-message "a\x00"b',
            b'display-message "unterminated\x00tail',
        )
        chosen = rng.choice(cases)
        if b"unterminated" in chosen:
            return chosen
        return join_file_lines(rng, [c1, chosen, c2])
    if kind == 3:
        cases = (
            b"display-message \\\x00b",
            b"display-message a\\\x00b",
            b'display-message "a\\\x00b"',
            b"display-message 'a\\\x00b'",
            b"display-message a\\\\\x00b",
            b"display-message a\\\\\\\x00b",
            b"display-message \\0\x00",
            b"display-message \\00\x00",
            b"display-message \\u\x00000",
            b"display-message \\u00\x000",
            b"display-message \\U0000\x00000",
            b"display-message \\\n\x00b",
            b"display-message a\\\n\x00b",
            b"display-message a\\000\x00b",
            b"display-message a\\\x00",
        )
        return join_file_lines(rng, [c1, rng.choice(cases), c2])
    if kind == 4:
        cases = (
            b"display-message $\x00b",
            b"display-message $HOME\x00b",
            b"display-message ${\x00}",
            b"display-message ${HOME\x00}",
            b"display-message ~\x00b",
            b"display-message ~root\x00b",
            b"display-message ~no_such_user_xyz_999\x00b",
            b'display-message "$HOME\x00b"',
            b'display-message "~\x00b"',
        )
        return join_file_lines(rng, [c1, rng.choice(cases), c2])
    if kind == 5:
        cases = (
            b"# comment\x00still comment\n" + c1 + b"\n",
            b"#\x00\n" + c1 + b"\n",
            c1 + b" # trailing\x00comment\n" + c2 + b"\n",
            c1 + b" # comment\x00",
            b"# a\x00\\\nb\n" + c1 + b"\n",
            b"if-shell -F 1 {\n# a\x00b\n" + c1 + b"\n}\n",
            b"# \x00\x00\x00\n" + c1 + b"\n",
        )
        return rng.choice(cases)
    if kind == 6:
        cases = (
            b"%if\x001\n" + c1 + b"\n%endif",
            b"%if\x00 1\n" + c1 + b"\n%endif",
            b"%if 1\x000\n" + c1 + b"\n%endif",
            b"%if 0\x001\n" + c1 + b"\n%endif",
            b"%if \x001\n" + c1 + b"\n%endif",
            b'%if "0\x001"\n' + c1 + b"\n%endif",
            b'%if "1\x000"\n' + c1 + b"\n%endif",
            b"%if 0\n" + c1 + b"\n%elif\x001\n" + c2 + b"\n%endif",
            b"%if 0\n" + c1 + b"\n%elif 1\x000\n" + c2 + b"\n%endif",
            b"%if 0\n" + c1 + b"\n%elif 0\x001\n" + c2 + b"\n%else\n" + c3 + b"\n%endif",
            b"%if 0\n" + c1 + b"\n%else\x00\n" + c2 + b"\n%endif",
            b"%if 1\n" + c1 + b"\n%endif\x00",
            b"%if 1 " + c1 + b" %endif\x00",
            b"%if 1\x000 " + c1 + b" %endif",
            b"%hidden\x00H=1\n" + c1,
            b"%hidden H\x00=1\n" + c1,
            b"%hidden H=1\x002\n" + c1,
            b"%bogus\x00\n" + c1,
            b"display-message %123\x00abc",
            b"display-message %\x00abc",
            b"%i\x00f 1\n" + c1 + b"\n%endif",
        )
        return join_file_lines(rng, [rng.choice(cases), c2])
    if kind == 7:
        cases = (
            b"\x00\n" + c1 + b"\n",
            b"\x00" + c1 + b"\n" + c2 + b"\n",
            b"  \x00" + c1 + b"\n",
            c1 + b"\n\x00\n" + c2 + b"\n",
            c1 + b"\n\x00# comment\n" + c2 + b"\n",
            c1 + b"\n\x00%if 1\n" + c2 + b"\n%endif\n",
            c1 + b"\n\x00; " + c2 + b"\n",
            b"if-shell -F 1 {\n\x00\n}\n",
            c1 + b"\r\n\x00" + c2 + b"\r\n",
        )
        return rng.choice(cases)
    if kind == 8:
        cases = (
            b"\x00",
            b"\x00\x00",
            c1 + b"\x00",
            c1 + b" \x00",
            c1 + b"\n\x00",
            c1 + b"\n# comment\x00",
            b'display-message "a\x00',
            b"display-message 'a\x00",
            b"display-message a\\\x00",
            c1 + b" ;\x00",
            b"%if 1\n" + c1 + b"\n%endif\x00",
            b"%hidden H=1\x00",
        )
        return rng.choice(cases)
    if with_hidden and rng.random() < 0.35:
        base = gen_file_hidden(rng)
    else:
        base = rng.choice(BASE_FILE_GENS)(rng)
    buf = bytearray(base)
    for _ in range(rng.randint(1, 4)):
        pos = rng.randint(0, len(buf))
        buf.insert(pos, 0)
    return sanitize_file_cond_hash(bytes(buf)[:32000])


BASE_STR_GENS = (
    gen_str_valid_cmd,
    gen_str_cmd_errors,
    gen_str_quotes_escapes,
    gen_str_semis_lines_comments,
    gen_str_blocks,
    gen_str_assignments,
    gen_str_conditionals,
)


def gen_str_mutations(rng):
    roll = rng.random()
    if roll < 0.15:
        n = rng.randint(1, 48)
        raw = bytes(
            rng.choice(TRICKY_BYTES)[0] if rng.random() < 0.65 else rng.randint(1, 255)
            for _ in range(n)
        )
        if (b"%if" in raw or b"%elif" in raw) and b"#" in raw:
            raw = raw.replace(b"#", b"@")
        return raw
    if roll < 0.35:
        a = rng.choice(BASE_STR_GENS)(rng)
        b = rng.choice(BASE_STR_GENS)(rng)
        sep = rng.choice((b"\n", b";", b" ", b""))
        base = a + sep + b
    else:
        base = rng.choice(BASE_STR_GENS)(rng)
    return mutate_bytes(rng, base, forbid_cond_hash=True)


STR_GEN_MAP = {
    "valid_cmd": gen_str_valid_cmd,
    "cmd_errors": gen_str_cmd_errors,
    "quotes_escapes": gen_str_quotes_escapes,
    "semis_lines_comments": gen_str_semis_lines_comments,
    "blocks": gen_str_blocks,
    "assignments": gen_str_assignments,
    "conditionals": gen_str_conditionals,
    "mutations": gen_str_mutations,
}


def gen_simple_cmd_argv(rng, subset=None):
    entry, name = pick_cmd_and_name(rng, subset=subset)
    flags, _, had_dd = rand_valid_flags(rng, entry, for_argv=True)
    lower, upper = entry[3], entry[4]
    hi = min(upper, 4) if upper >= 0 else 4
    lo = min(lower, hi)
    count = rng.randint(lo, hi)
    pos_args = []
    for idx in range(count):
        if idx == 0 and had_dd and rng.random() < 0.45:
            pos_args.append(rng.choice((b"-p", b"--", b"-", b"-?")))
        else:
            w = rng.choice(SPECIAL_ARGV_WORDS) if rng.random() < 0.5 else rng.choice(SAFE_WORDS)
            if idx == 0 and not had_dd and w.startswith(b"-") and w != b"-":
                w = b"arg"
            if w.endswith(b";"):
                w = w[:-1] + b"\\;"
            pos_args.append(w)
    return [name, *flags, *pos_args]


def gen_argv_valid_cmd(rng):
    roll = rng.random()
    if roll < 0.14:
        return list(rng.choice((
            (b"resize-pane", b"-L", b"-L", b"5"),
            (b"resize-pane", b"-L", b"5", b"-L"),
            (b"resize-pane", b"-L", b"-D", b"5"),
            (b"resize-pane", b"-L", b"-x", b"10"),
            (b"display-menu", b"", b"a", b"k", b"ls"),
            (b"display-message", b"--", b"-p"),
        )))
    if roll < 0.30:
        return gen_simple_cmd_argv(rng, subset=(rng.choice(OPT_FLAG_CMDS),))
    return gen_simple_cmd_argv(rng)


def gen_argv_cmd_errors(rng):
    kind = rng.randrange(9)
    if kind == 0:
        return [rng.choice(UNKNOWN_CMD_NAMES)]
    if kind == 1:
        prefix = rng.choice(AMBIGUOUS_PREFIXES).encode("ascii")
        return [prefix] if rng.random() < 0.6 else [prefix, b"arg"]
    if kind == 2:
        entry, name = pick_cmd_and_name(rng, subset=NO_FLAG_CMDS if rng.random() < 0.35 else None)
        booleans = PARSED_TEMPLATES[entry[0]][0]
        if booleans and rng.random() < 0.5:
            return [name, b"-" + rng.choice(booleans).encode("ascii") + b"?"]
        return [name, b"-?"]
    if kind == 3:
        _, name = pick_cmd_and_name(rng)
        return [name, b"-" + rng.choice(BAD_FLAG_BYTES)]
    if kind == 4:
        entry, name = pick_cmd_and_name(rng)
        booleans, required, optional = PARSED_TEMPLATES[entry[0]]
        known = set(booleans) | set(required) | set(optional)
        ch = rng.choice([c for c in ALL_ALNUM if c not in known])
        return [name, b"-" + ch.encode("ascii")]
    if kind == 5:
        entry, name = pick_cmd_and_name(rng, subset=VAL_FLAG_CMDS)
        ch = rng.choice(PARSED_TEMPLATES[entry[0]][1])
        return [name, b"-" + ch.encode("ascii")]
    if kind == 6:
        entry, name = pick_cmd_and_name(rng, subset=MIN_ARG_CMDS)
        n = rng.randrange(entry[3])
        return [name, *([b"a"] * n)]
    if kind == 7:
        entry, name = pick_cmd_and_name(rng, subset=MAX_ARG_CMDS)
        n = entry[4] + rng.randint(1, 3)
        return [name, *([b"a"] * n)]
    return [rng.choice((b"unknown\ncmd", b"unknown\x80cmd", b"list-sessions -r", b"display-message hi"))]


def gen_argv_semi_splitting(rng):
    kind = rng.randrange(10)
    if kind == 0:
        return rng.choice((
            [],
            [b";"],
            [b";", b";"],
            [b";;"],
            [b"\\;"],
            [b"\\\\;"],
            [b"\\\\\\;"],
            [b"list-sessions"],
            [b"list-sessions;"],
            [b"info"],
            [b"info;"],
            [b"bogus;"],
            [b";", b""],
            [b"", b";", b"list-sessions"],
        ))
    c1 = gen_simple_cmd_argv(rng)
    c2 = gen_simple_cmd_argv(rng)
    if kind == 1:
        return [*c1, b";", *c2]
    if kind == 2:
        c1[-1] = c1[-1] + b";"
        return [*c1, *c2]
    if kind == 3:
        return [*c1, b";", b";", *c2]
    if kind == 4:
        return [*c1, b";"]
    if kind == 5:
        return [b";", *c1]
    if kind == 6:
        return [b"display-message", rng.choice((b"foo\\;", b"foo\\\\;", b"foo;bar", b"foo;;", b"\\;", b"\\\\;"))]
    if kind == 7:
        return rng.choice((
            [b"send-keys", b"\\;", b"list-sessions"],
            [b"send-keys", b";", b"list-sessions"],
            [b"send-keys", b"\\\\;", b"list-sessions"],
            [b"send-keys", b";;", b"list-sessions"],
        ))
    if kind == 8:
        return [b"splitp", b"-h", b";", b"info"]
    return [*c1, b";", *c2, b";"]


def gen_argv_literal_syntax(rng):
    cmd = rng.choice((b"display-message", b"send-keys", b"set-buffer", b"if-shell"))
    if cmd == b"if-shell":
        return [
            b"if-shell",
            b"-F",
            b"1",
            rng.choice((b"{ list-sessions }", b"'foo'", b'"bar"', b"$HOME", b"~root")),
        ]
    n = 1 if cmd != b"send-keys" else rng.randint(1, 5)
    args = [rng.choice(SPECIAL_ARGV_WORDS) for _ in range(n)]
    if args and args[0].startswith(b"-") and args[0] != b"-":
        return [cmd, b"--", *args]
    return [cmd, *args]


BASE_ARGV_GENS = (
    gen_argv_valid_cmd,
    gen_argv_cmd_errors,
    gen_argv_semi_splitting,
    gen_argv_literal_syntax,
)


def gen_argv_mutations(rng):
    if rng.random() < 0.15:
        count = rng.randint(0, 6)
        return [
            bytes(
                rng.choice(TRICKY_BYTES)[0] if rng.random() < 0.65 else rng.randint(1, 255)
                for _ in range(rng.randint(0, 24))
            )
            for _ in range(count)
        ]
    argv = list(rng.choice(BASE_ARGV_GENS)(rng))
    ops = rng.randint(1, 3)
    for _ in range(ops):
        op = rng.randrange(6)
        if op == 0 and argv:
            idx = rng.randrange(len(argv))
            argv[idx] = mutate_bytes(rng, argv[idx], forbid_cond_hash=False)
        elif op == 1:
            pos = rng.randint(0, len(argv))
            argv.insert(pos, rng.choice(SPECIAL_ARGV_WORDS))
        elif op == 2 and argv:
            del argv[rng.randrange(len(argv))]
        elif op == 3 and argv:
            idx = rng.randrange(len(argv))
            argv[idx] = argv[idx] + rng.choice((b";", b"\\;", b"\\\\;", b";;"))
        elif op == 4 and len(argv) >= 2:
            i = rng.randrange(len(argv))
            j = rng.randrange(len(argv))
            argv[i], argv[j] = argv[j], argv[i]
        elif argv:
            idx = rng.randrange(len(argv))
            argv[idx] = b""
    argv = [bytes(b for b in elem if b != 0)[:2000] for elem in argv[:80]]
    total = 0
    capped = []
    for elem in argv:
        if total + len(elem) + 1 > 14000:
            break
        capped.append(elem)
        total += len(elem) + 1
    return capped


ARGV_GEN_MAP = {
    "valid_cmd": gen_argv_valid_cmd,
    "cmd_errors": gen_argv_cmd_errors,
    "semi_splitting": gen_argv_semi_splitting,
    "literal_syntax_chars": gen_argv_literal_syntax,
    "mutations": gen_argv_mutations,
}


def join_file_lines(rng, lines):
    sep = b"\r\n" if rng.random() < 0.2 else b"\n"
    body = sep.join(lines)
    if rng.random() < 0.75:
        return body + sep
    return body


def gen_file_line_cmd(rng, depth=0):
    if rng.random() < 0.65:
        return gen_simple_cmd_str(rng, depth=depth)
    count = rng.randint(2, 3)
    sep = rng.choice((b" ; ", b";", b" ; "))
    return sep.join(gen_simple_cmd_str(rng, depth=depth) for _ in range(count))


def gen_file_default_alias_cmd(rng, depth=0):
    alias, entry = rng.choice(DEFAULT_ALIASES)
    name = alias.encode("ascii")
    flags, used_flags, had_dd = rand_valid_flags(rng, entry, for_argv=False)
    lower, upper = entry[3], entry[4]
    hi = min(upper, 3) if upper >= 0 else 3
    lo = min(lower, hi)
    count = rng.randint(lo, hi)
    pos_args = []
    for idx in range(count):
        if depth < 2 and accepts_block(entry, used_flags, idx, pos_args) and rng.random() < 0.55:
            pos_args.append(gen_block(rng, depth + 1))
        else:
            w = rand_str_word(rng)
            if idx == 0 and not had_dd and w.startswith(b"-") and w != b"-":
                w = b"arg"
            pos_args.append(w)
    return b" ".join([name, *flags, *pos_args])


def gen_file_valid_line(rng, depth=0):
    roll = rng.random()
    if roll < 0.55:
        return gen_file_line_cmd(rng, depth=depth)
    if roll < 0.70:
        return gen_file_default_alias_cmd(rng, depth=depth)
    if roll < 0.85:
        return rng.choice((b"", b"   \t ", b"# comment line", b"  # indented comment"))
    return rng.choice((
        b"if-shell -F 1 {\n" + gen_simple_cmd_str(rng, depth=depth + 1) + b"\n" + gen_simple_cmd_str(rng, depth=depth + 1) + b"\n}",
        b"display-message \\\n-p \\\nhello",
        b'display-message "line1\n  line2"',
        b"display-message 'a\n  b'",
    ))


def gen_file_error_line(rng, err_kind):
    if err_kind == 0:
        if rng.random() < 0.8:
            return rng.choice((
                b"; list-sessions",
                b";",
                b"}",
                b"if-shell -F 1 list-sessions }",
                b'display-message "\\400"',
                b'display-message "\\01"',
                b'display-message "\\u123g"',
                b'display-message "\\Uffffffff"',
                b'display-message "${bad-var}"',
                b"display-message ~no_such_user_xyz_999",
                b"%endif",
                b"%else",
                b"%bogus 1",
                b"%hidden notassign",
                b"%hidden 1A=x",
                b"A=" + b"a" * 16385,
            ))
        return rng.choice((
            b"if-shell -F 1 { list-sessions",
            b"%if 1\nlist-sessions",
            b"%if 1\n%endif",
            b"%if 1\nlist-sessions\n%else\nlist-windows\n%else\nls\n%endif",
            b"if-shell -F 1 { ; list-sessions }",
        ))
    if err_kind == 1:
        if rng.random() < 0.8:
            name = rng.choice(UNKNOWN_CMD_NAMES)
            if b" " in name:
                return b'"' + name + b'"'
            if rng.random() < 0.35:
                return name + b" " + rand_str_word(rng)
            return name
        prefix = rng.choice(AMBIGUOUS_PREFIXES)
        if prefix == "":
            return rng.choice((b"''", b'""'))
        return prefix.encode("ascii") + (b" arg" if rng.random() < 0.3 else b"")
    if err_kind == 2:
        sub = rng.randrange(5)
        if sub == 0:
            entry, name = pick_cmd_and_name(rng)
            booleans, required, optional = PARSED_TEMPLATES[entry[0]]
            known = set(booleans) | set(required) | set(optional)
            ch = rng.choice([c for c in ALL_ALNUM if c not in known])
            return name + b" -" + ch.encode("ascii")
        if sub == 1:
            _, name = pick_cmd_and_name(rng)
            return name + b" -" + rng.choice(BAD_FLAG_BYTES)
        if sub == 2:
            entry, name = pick_cmd_and_name(rng, subset=NO_FLAG_CMDS if rng.random() < 0.35 else None)
            booleans = PARSED_TEMPLATES[entry[0]][0]
            if booleans and rng.random() < 0.5:
                return name + b" -" + rng.choice(booleans).encode("ascii") + b"?"
            return name + b" -?"
        if sub == 3:
            entry, name = pick_cmd_and_name(rng, subset=VAL_FLAG_CMDS)
            ch = rng.choice(PARSED_TEMPLATES[entry[0]][1])
            return name + b" -" + ch.encode("ascii")
        entry, name = pick_cmd_and_name(rng, subset=VAL_FLAG_CMDS + OPT_FLAG_CMDS)
        _, required, optional = PARSED_TEMPLATES[entry[0]]
        ch = rng.choice(required + optional)
        block = b"{\nlist-sessions\n}" if rng.random() < 0.4 else b"{ list-sessions }"
        return name + b" -" + ch.encode("ascii") + b" " + block
    if err_kind == 3:
        if rng.random() < 0.5:
            entry, name = pick_cmd_and_name(rng, subset=MIN_ARG_CMDS)
            n = rng.randrange(entry[3])
            return b" ".join([name, *([b"a"] * n)])
        entry, name = pick_cmd_and_name(rng, subset=MAX_ARG_CMDS)
        n = entry[4] + rng.randint(1, 3)
        return b" ".join([name, *([b"a"] * n)])
    sub = rng.randrange(7)
    if sub == 0:
        entry, name = pick_cmd_and_name(rng, subset=STRING_ARG_CMDS)
        block = b"{\nlist-sessions\nlist-windows\n}" if rng.random() < 0.4 else b"{ list-sessions }"
        return name + b" " + block
    if sub == 1:
        return b"if-shell -F { list-sessions } { list-windows }"
    if sub == 2:
        return b"run-shell " + (b"{\nlist-sessions\n}" if rng.random() < 0.5 else b"{ list-sessions }")
    if sub == 3:
        return b"set-option { list-sessions } on"
    if sub == 4:
        return rng.choice((b"display-menu { list-sessions }", b"display-menu a { list-sessions } b"))
    if sub == 5:
        return b"display-message {\nlist-sessions\nlist-windows\n}"
    return rng.choice((b"splitp { list-sessions }", b"info { list-sessions }"))


def gen_file_multiline_cmds(rng):
    kind = rng.randrange(6)
    if kind == 0:
        return rng.choice((b"", b"\n", b"\r\n", b"   \t \n\n  \n"))
    if kind == 1:
        lines = [gen_simple_cmd_str(rng) for _ in range(rng.randint(2, 7))]
        return join_file_lines(rng, lines)
    if kind == 2:
        lines = []
        for _ in range(rng.randint(2, 5)):
            count = rng.randint(2, 4)
            sep = rng.choice((b" ; ", b";", b" ; ; "))
            line = sep.join(gen_simple_cmd_str(rng) for _ in range(count))
            if rng.random() < 0.25:
                line = line + rng.choice((b" ;", b";"))
            lines.append(line)
        return join_file_lines(rng, lines)
    if kind == 3:
        pool = (
            b"resize-pane -L -L 5",
            b"resize-pane -L -D 5",
            b"move-pane -D 3 -D",
            b"display-message -- -p",
            b"display-message -p -v -F a -F b hi",
            b"send-keys \\; list-sessions",
            b"send-keys ; list-sessions",
        )
        lines = [rng.choice(pool) for _ in range(rng.randint(2, 5))]
        return join_file_lines(rng, lines)
    if kind == 4:
        pad = rng.choice((b"  ", b"\t", b""))
        lines = [pad + gen_file_line_cmd(rng) + pad for _ in range(rng.randint(2, 6))]
        return join_file_lines(rng, lines)
    big = b"display-message " + b"a" * rng.randint(16500, 18000)
    return join_file_lines(rng, [gen_simple_cmd_str(rng), big, gen_simple_cmd_str(rng)])


def gen_file_comments_continuations(rng):
    kind = rng.randrange(8)
    c1 = gen_simple_cmd_str(rng)
    c2 = gen_simple_cmd_str(rng)
    c3 = gen_simple_cmd_str(rng)
    if kind == 0:
        lines = [
            b"# header comment",
            b"",
            c1,
            b"   # indented comment",
            b"   \t  ",
            c2,
            b"# trailing comment line",
            c3,
        ]
        return join_file_lines(rng, lines)
    if kind == 1:
        lines = [
            c1 + b" # trailing comment",
            c2,
            c3 + b" # second trailing",
        ]
        return join_file_lines(rng, lines)
    if kind == 2:
        return rng.choice((
            c1 + b" ; " + c2 + b" # comment after semi\n" + c3 + b"\n",
            c1 + b" # comment at eof",
            c1 + b"\n" + c2 + b" # comment at eof",
            b"# comment\\\nstill comment\n" + c1 + b"\n" + c2 + b"\n",
            b"display-message foo#bar\ndisplay-message '#not'\ndisplay-message \"#not\"\n",
        ))
    if kind == 3:
        return join_file_lines(rng, [
            c1,
            b"display-message \\\n-p \\\nhello",
            b"display-message foo\\\nbar",
            c2,
        ])
    if kind == 4:
        return join_file_lines(rng, [
            b"display-message foo\\\\\n" + c1,
            b"display-message foo\\\\\\\nbar",
            c2 + b" ; display-message \\\ncont",
            b"display-message \\\ncont ; " + c3,
        ])
    if kind == 5:
        q = rng.choice((b"'", b'"'))
        inner = rng.choice((
            b"line1\n  line2\n\tline3",
            b"line1\n  # comment\n  line2",
            b"line1\n  #\nDROP\n  line2",
            b"line1\n  #{fmt} #tail",
            b"line1\r\n  line2",
        ))
        return join_file_lines(rng, [c1, b"display-message " + q + inner + q, c2])
    if kind == 6:
        return join_file_lines(rng, [
            c1 + b' ; display-message "a\n  b"',
            b'display-message "c\n  d" ; ' + c2,
            c3,
        ])
    return rng.choice((
        c1 + b'\ndisplay-message "unterminated\n  line2',
        c1 + b"\ndisplay-message 'unterminated\n  line2",
        b"\\\n" + c1 + b"\n" + c2 + b"\\\n",
        b"display-message a\\\r\nb\n" + c1 + b"\n",
    ))


def gen_file_blocks(rng):
    kind = rng.randrange(8)
    c1 = gen_simple_cmd_str(rng, depth=1)
    c2 = gen_simple_cmd_str(rng, depth=1)
    c3 = gen_simple_cmd_str(rng, depth=1)
    if kind == 0:
        lines = [
            c1,
            b"if-shell -F 1 { " + c2 + b" ; " + c3 + b" }",
            b"bind-key F1 { " + gen_simple_cmd_str(rng, depth=1) + b" }",
        ]
        return join_file_lines(rng, lines)
    if kind == 1:
        lines = [
            c1,
            b"if-shell -F 1 {\n" + c2 + b"\n" + c3 + b"\n}",
            gen_simple_cmd_str(rng, depth=1),
        ]
        return join_file_lines(rng, lines)
    if kind == 2:
        return join_file_lines(rng, [
            b"if-shell -F 1 {\n" + c1 + b"\n} ; " + c2,
            c3 + b" ; if-shell -F 1 {\n" + gen_simple_cmd_str(rng, depth=1) + b"\n}",
        ])
    if kind == 3:
        b2 = b"{\n\n}" if rng.random() < 0.4 else b"{\n" + c2 + b"\n}"
        return join_file_lines(rng, [
            b"if-shell -F 1 {\n" + c1 + b"\n} " + b2,
            c3,
        ])
    if kind == 4:
        depth = rng.randint(2, 4)
        if rng.random() < 0.5:
            body = b"if-shell -F 1 { " * depth + c1 + b" }" * depth
        else:
            body = b"if-shell -F 1 {\n" * depth + c1 + b"\n" + c2 + b"\n}" * depth
        return join_file_lines(rng, [c3, body, gen_simple_cmd_str(rng, depth=1)])
    if kind == 5:
        return join_file_lines(rng, [
            b"bind-key F1 {\n  run-shell -C {\n    " + c1 + b"\n    " + c2 + b"\n  }\n}",
            b"display-menu a k {\n  " + c3 + b"\n} '' b k2 { list-sessions }",
            b"set-option -s default-client-command {\n  list-sessions\n  list-windows\n}",
        ])
    if kind == 6:
        return join_file_lines(rng, [
            b"if-shell -F 1 {}",
            b"if-shell -F 1 {\n\n}",
            b"if-shell -F 1 {\n# comment\n\n" + c1 + b" # inline\n" + c2 + b"\n}",
            c3,
        ])
    return join_file_lines(rng, [
        b"if-shell -F 1 {\nA=fromblock\n%hidden H=blockhid\ndisplay-message $A-$H\n%if 1\n" + c1 + b"\n%else\nbogus\n%endif\n}",
        b"display-message $A-$H",
    ])


def gen_file_aliases(rng):
    kind = rng.randrange(8)
    a1 = gen_file_default_alias_cmd(rng, depth=1)
    a2 = gen_file_default_alias_cmd(rng, depth=1)
    c1 = gen_simple_cmd_str(rng, depth=1)
    if kind == 0:
        lines = [gen_file_default_alias_cmd(rng, depth=1) for _ in range(rng.randint(2, 5))]
        return join_file_lines(rng, lines)
    if kind == 1:
        return join_file_lines(rng, [
            c1 + b" ; " + a1,
            a2 + b" ; " + gen_simple_cmd_str(rng, depth=1),
            b"info ; splitp -h ; choose-window",
        ])
    if kind == 2:
        return join_file_lines(rng, [
            b"choose-window { " + c1 + b" }",
            b"choose-window {\nlist-sessions\nlist-windows\n}",
            b"choose-session {\ninfo\n}",
        ])
    if kind == 3:
        return join_file_lines(rng, [
            b"choose-window { splitp -h }",
            b"choose-window {\n" + a1 + b"\n}",
            b"choose-session { ls ; splitp }",
        ])
    if kind == 4:
        return join_file_lines(rng, [
            b"if-shell -F 1 { " + a1 + b" }",
            b"if-shell -F 1 {\ninfo\nsplitp -h\n}",
            c1,
        ])
    if kind == 5:
        err = gen_file_error_line(rng, rng.randint(1, 4))
        return join_file_lines(rng, [a1 + b" ; " + err, c1])
    if kind == 6:
        return join_file_lines(rng, [
            b"splitp \\\n-h",
            b'splitp "a\n  b"',
            b"server-info -T # trailing",
            b"split-pane -v",
        ])
    return join_file_lines(rng, [
        b"ls",
        b"splitp -h",
        b"info",
        b"set -g mouse on",
        b"choose-window",
        b"choose-session",
    ])


def gen_file_assignments(rng):
    kind = rng.randrange(8)
    c1 = gen_simple_cmd_str(rng, depth=1)
    if kind == 0:
        return join_file_lines(rng, [
            b"FOO=hello",
            b"BAR=world",
            b"display-message $FOO-${BAR}",
            c1,
        ])
    if kind == 1:
        return join_file_lines(rng, [
            b"INLINE=99 display-message $INLINE",
            b"display-message $INLINE",
            b"A=1 ; display-message $A",
        ])
    if kind == 2:
        return join_file_lines(rng, [
            c1 + b" ; DROP=1",
            b"list-sessions ; DROP=1 ; list-windows",
            b"display-message $DROP",
        ])
    if kind == 3:
        return join_file_lines(rng, [
            b"%hidden SECRET=42",
            b"display-message $SECRET",
            b"%hidden H=",
            b"H=2",
            b"display-message $H",
        ])
    if kind == 4:
        return join_file_lines(rng, [
            b"HOME=/tmp/alt",
            b"USER=other",
            b"display-message ~ ~/sub $HOME $USER",
            b"FOO=x",
            b'display-message "$HOME:$FOO:${UNSET_XYZ_9}"',
        ])
    if kind == 5:
        return join_file_lines(rng, [
            b"A=splitp",
            b"$A -h",
            b"list-sessions",
        ])
    if kind == 6:
        return rng.choice((
            b"A=" + b"a" * 16382 + b"\nlist-sessions\n",
            b"A=" + b"a" * 16383 + b"\nlist-sessions\n",
            b"%hidden A=" + b"a" * 16383 + b"\nlist-sessions\n",
            b"%if 0\nA=" + b"a" * 16383 + b"\n%endif\nlist-sessions\n",
        ))
    return join_file_lines(rng, [
        rng.choice((
            b"%hidden notassign",
            b"%hidden 1A=x",
            b"%hidden A=1 list-sessions",
            b"list-sessions ; %hidden A=1",
            b"A=1 B=2 list-sessions",
            b"1A=x",
            b"display-message KEY=VAL",
        )),
        c1,
    ])


def gen_file_conditionals(rng):
    c1 = rng.choice(NO_HASH_CONDS)
    c2 = rng.choice(NO_HASH_CONDS)
    c3 = rng.choice(NO_HASH_CONDS)
    cmd1 = gen_file_line_cmd(rng, depth=1)
    cmd2 = gen_file_line_cmd(rng, depth=1)
    cmd3 = gen_file_line_cmd(rng, depth=1)
    cmd4 = gen_file_line_cmd(rng, depth=1)
    kind = rng.randrange(9)
    if kind == 0:
        return join_file_lines(rng, [
            cmd1,
            b"%if " + c1,
            cmd2,
            cmd3,
            b"%endif",
            cmd4,
        ])
    if kind == 1:
        return join_file_lines(rng, [
            b"%if " + c1,
            cmd1,
            b"%else",
            cmd2,
            b"%endif",
            cmd3,
        ])
    if kind == 2:
        return join_file_lines(rng, [
            b"%if " + c1,
            cmd1,
            b"%elif " + c2,
            cmd2,
            b"%elif " + c3,
            cmd3,
            b"%else",
            cmd4,
            b"%endif",
        ])
    if kind == 3:
        return join_file_lines(rng, [
            b"%if " + c1,
            b"%if " + c2,
            cmd1,
            b"%else",
            cmd2,
            b"%endif",
            b"%else",
            b"%if " + c3,
            cmd3,
            b"%endif",
            b"%endif",
            cmd4,
        ])
    if kind == 4:
        return join_file_lines(rng, [
            b"V=1",
            b"%if $V",
            cmd1,
            b"%else",
            cmd2,
            b"%endif",
            b"%if " + c1,
            b"A=fromif",
            b"%hidden H=fromhid",
            b"%else",
            b"A=fromelse",
            b"%endif",
            b"display-message $A-$H",
        ])
    if kind == 5:
        return join_file_lines(rng, [
            cmd1,
            b"%if 1",
            b"# comment inside if",
            b"",
            cmd2 + b" # trailing in if",
            cmd3,
            b"%else",
            b"no-such-cmd",
            b"%endif",
            cmd4,
        ])
    if kind == 6:
        return join_file_lines(rng, [
            cmd1,
            b"%if 0",
            b"no-such-cmd",
            b"%elif 1",
            cmd2,
            b"%else",
            b"still-bogus",
            b"%endif",
            b"list-sessions ; %if " + c1 + b" " + cmd3 + b" %else " + cmd4 + b" %endif",
        ])
    if kind == 7:
        return join_file_lines(rng, [
            cmd1,
            b"%if 1",
            gen_file_error_line(rng, rng.randint(1, 4)),
            b"%else",
            cmd2,
            b"%endif",
            cmd3,
        ])
    return rng.choice((
        join_file_lines(rng, [cmd1, b"%if 1", cmd2]),
        join_file_lines(rng, [cmd1, b"%if 1", b"%endif", cmd2]),
        join_file_lines(rng, [cmd1, b"%else", cmd2]),
        join_file_lines(rng, [cmd1, b"%endif", cmd2]),
        join_file_lines(rng, [cmd1, b"%elif 1", cmd2, b"%endif"]),
        join_file_lines(rng, [b"%if 1", cmd1, b"%else", cmd2, b"%else", cmd3, b"%endif"]),
        join_file_lines(rng, [b"%if 1", cmd1, b"%else", b"%elif 1", cmd2, b"%endif"]),
        join_file_lines(rng, [b"%if 0", b"; bad syntax", b"%else", cmd1, b"%endif"]),
    ))


def gen_file_positioned_errors(rng):
    err_kind = rng.randrange(5)
    pos = rng.randrange(3)
    err_line = gen_file_error_line(rng, err_kind)
    if err_kind != 0 and rng.random() < 0.25:
        wrap = rng.randrange(4)
        if wrap == 0:
            err_line = gen_simple_cmd_str(rng, depth=1) + b" ; " + err_line
        elif wrap == 1:
            err_line = gen_file_default_alias_cmd(rng, depth=1) + b" ; " + err_line
        elif wrap == 2:
            err_line = b"if-shell -F 1 { list-sessions } ; " + err_line
        else:
            err_line = err_line + b" # trailing"
    if pos == 0:
        after = [gen_file_valid_line(rng, depth=1) for _ in range(rng.randint(1, 4))]
        lines = [err_line, *after]
    elif pos == 1:
        before = [gen_file_valid_line(rng, depth=1) for _ in range(rng.randint(1, 3))]
        after = [gen_file_valid_line(rng, depth=1) for _ in range(rng.randint(1, 3))]
        lines = [*before, err_line, *after]
    else:
        before = [gen_file_valid_line(rng, depth=1) for _ in range(rng.randint(1, 4))]
        lines = [*before, err_line]
    return join_file_lines(rng, lines)


BASE_FILE_GENS = (
    gen_file_multiline_cmds,
    gen_file_comments_continuations,
    gen_file_blocks,
    gen_file_aliases,
    gen_file_assignments,
    gen_file_conditionals,
    gen_file_positioned_errors,
)


def sanitize_file_cond_hash(data):
    if (b"%if" in data or b"%elif" in data or (b"%" in data and b"\\\n" in data)) and b"#" in data:
        return data.replace(b"#", b"@")
    return data


def gen_file_mutations(rng, allow_nul=False):
    roll = rng.random()
    tricky = TRICKY_BYTES_NUL if allow_nul else TRICKY_BYTES
    lo = 0 if allow_nul else 1
    if roll < 0.15:
        lines = [
            bytes(
                rng.choice(tricky)[0] if rng.random() < 0.65 else rng.randint(lo, 255)
                for _ in range(rng.randint(0, 32))
            )
            for _ in range(rng.randint(1, 6))
        ]
        return sanitize_file_cond_hash(join_file_lines(rng, lines))
    if roll < 0.40:
        a = rng.choice(BASE_FILE_GENS)(rng)
        b = rng.choice(BASE_FILE_GENS)(rng)
        sep = rng.choice((b"\n", b"\r\n", b"\n\n", b""))
        base = a + sep + b
    else:
        base = rng.choice(BASE_FILE_GENS)(rng)
    out = mutate_bytes(rng, base, forbid_cond_hash=True, max_len=32000, allow_nul=allow_nul)
    return sanitize_file_cond_hash(out)


FILE_GEN_MAP = {
    "multiline_cmds": gen_file_multiline_cmds,
    "comments_continuations": gen_file_comments_continuations,
    "blocks": gen_file_blocks,
    "aliases": gen_file_aliases,
    "assignments": gen_file_assignments,
    "conditionals": gen_file_conditionals,
    "positioned_errors": gen_file_positioned_errors,
    "mutations": gen_file_mutations,
}


def generate_random_inputs(count, seed, kind, nul=False, hidden=False):
    items = []
    str_cats = list(STRING_CATEGORIES)
    argv_cats = list(ARGV_CATEGORIES)
    file_cats = list(FILE_CATEGORIES)
    if nul:
        str_cats.append(("nul", 22))
        file_cats.append(("nul", 40))
    if hidden:
        str_cats.append(("hidden", 35))
        argv_cats.append(("hidden", 15))
        file_cats.append(("hidden", 30))
    for index in range(count):
        rng = random.Random(seed * 0x9E3779B97F4A7C15 + index)
        if kind == "string":
            item_kind = "string"
        elif kind == "argv":
            item_kind = "argv"
        elif kind == "file":
            item_kind = "file"
        elif kind == "all":
            roll = rng.random()
            if roll < 0.40:
                item_kind = "string"
            elif roll < 0.70:
                item_kind = "argv"
            else:
                item_kind = "file"
        else:
            item_kind = "string" if rng.random() < 0.60 else "argv"
        if item_kind == "string":
            category = pick_weighted(rng, str_cats)
            if category == "nul":
                data = gen_str_nul(rng, with_hidden=hidden)[:14000]
            elif category == "hidden":
                data = gen_str_hidden(rng)
                data = bytes(b for b in data if b != 0)[:14000]
            else:
                data = STR_GEN_MAP[category](rng)
                data = bytes(b for b in data if b != 0)[:14000]
            items.append({
                "index": index,
                "kind": "string",
                "category": category,
                "data": data,
            })
        elif item_kind == "argv":
            category = pick_weighted(rng, argv_cats)
            if category == "hidden":
                argv = gen_argv_hidden(rng)
            else:
                argv = ARGV_GEN_MAP[category](rng)
            argv = [bytes(b for b in elem if b != 0) for elem in argv]
            items.append({
                "index": index,
                "kind": "argv",
                "category": category,
                "argv": argv,
            })
        else:
            category = pick_weighted(rng, file_cats)
            if category == "nul":
                data = gen_file_nul(rng, with_hidden=hidden)
            elif category == "hidden":
                data = gen_file_hidden(rng)
                if not nul:
                    data = bytes(b for b in data if b != 0)
            elif category == "mutations" and nul:
                data = gen_file_mutations(rng, allow_nul=True)
            else:
                data = FILE_GEN_MAP[category](rng)
                if not nul:
                    data = bytes(b for b in data if b != 0)
            if nul and category != "nul" and rng.random() < 0.25:
                buf = bytearray(data)
                for _ in range(rng.randint(1, 2)):
                    buf.insert(rng.randint(0, len(buf)), 0)
                data = sanitize_file_cond_hash(bytes(buf)[:32000])
            items.append({
                "index": index,
                "kind": "file",
                "category": category,
                "data": data,
            })
    return items


def resolve_corpus_paths(corpus_arg):
    if corpus_arg:
        scenarios = Path(corpus_arg)
        example = None
    else:
        if not os.environ.get("TMUXSPEC_CORPUS"):
            raise SystemExit("a bare --corpus needs TMUXSPEC_CORPUS, the directory that holds the scenario files")
        scenarios = Path(os.environ["TMUXSPEC_CORPUS"])
        ex_candidates = (
            Path.home() / "src/tmux/example_tmux.conf",
            REPO.parent / ".ref/tmux/example_tmux.conf",
        )
        example = next((p for p in ex_candidates if p.exists()), None)
    return scenarios, example


def scenario_lines(path):
    for lineno, raw in enumerate(path.read_text(errors="replace").splitlines(), 1):
        line = raw.strip()
        if not line or line.startswith("#") or line.startswith(DIRECTIVES) or OTHER_ONLY.match(line):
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
            argv = None
        yield lineno, line, argv


def load_corpus_inputs(corpus_arg, kind):
    scenarios_dir, example_path = resolve_corpus_paths(corpus_arg)
    items = []
    index = 0
    want_string = kind in ("string", "both", "all")
    want_argv = kind in ("argv", "both", "all")
    want_file = kind in ("file", "all")
    if scenarios_dir.is_file():
        files = [scenarios_dir]
        base = scenarios_dir.parent
    elif scenarios_dir.is_dir():
        files = sorted(scenarios_dir.rglob("*.txt"))
        base = scenarios_dir
    else:
        sys.exit(f"corpus path not found: {scenarios_dir}")
    if want_string or want_argv:
        for path in files:
            rel = str(path.relative_to(base))
            for lineno, line, argv in scenario_lines(path):
                source = f"{rel}:{lineno}"
                raw_bytes = line.encode("utf-8")
                if b"\x00" not in raw_bytes and want_string:
                    items.append({
                        "index": index,
                        "kind": "string",
                        "source": source,
                        "data": raw_bytes,
                    })
                    index += 1
                if argv is not None and want_argv:
                    argv_bytes = [tok.encode("utf-8") for tok in argv]
                    if all(b"\x00" not in tok for tok in argv_bytes):
                        items.append({
                            "index": index,
                            "kind": "argv",
                            "source": source,
                            "argv": argv_bytes,
                        })
                        index += 1
    if example_path is not None and example_path.is_file() and want_string:
        for lineno, raw in enumerate(example_path.read_text(errors="replace").splitlines(), 1):
            raw_bytes = raw.encode("utf-8")
            if b"\x00" in raw_bytes:
                continue
            items.append({
                "index": index,
                "kind": "string",
                "source": f"example_tmux.conf:{lineno}",
                "data": raw_bytes,
            })
            index += 1
    if want_file:
        for path in files:
            rel = str(path.relative_to(base))
            raw_bytes = path.read_bytes()
            if b"\x00" in raw_bytes:
                continue
            items.append({
                "index": index,
                "kind": "file",
                "source": rel,
                "data": raw_bytes,
            })
            index += 1
        if example_path is not None and example_path.is_file():
            raw_bytes = example_path.read_bytes()
            if b"\x00" not in raw_bytes and not FORMAT_CONDITION.search(raw_bytes):
                items.append({
                    "index": index,
                    "kind": "file",
                    "source": "example_tmux.conf",
                    "data": raw_bytes,
                })
                index += 1
    return items, scenarios_dir, example_path


class Model:
    def __init__(self, exe):
        self.exe = str(exe)
        self.proc = None
        self.start()

    def start(self):
        self.proc = subprocess.Popen(
            [self.exe],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            encoding="ascii",
            bufsize=1,
        )

    def restart(self):
        self.close()
        self.start()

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

    def send_batch_ok(self, lines):
        idx = 0
        while idx < len(lines):
            chunk = []
            size = 0
            while idx < len(lines) and (not chunk or size + len(lines[idx]) < 4096):
                chunk.append(lines[idx])
                size += len(lines[idx]) + 1
                idx += 1
            self.proc.stdin.write("\n".join(chunk) + "\n")
            self.proc.stdin.flush()
            for req in chunk:
                out = self.proc.stdout.readline()
                if not out:
                    raise RuntimeError(f"model exited during setup on: {req[:80]}")
                resp = out.rstrip("\r\n")
                if resp != "ok":
                    raise RuntimeError(f"unexpected setup response {resp!r} for {req[:80]}")

    def reset_state(self, env_items, home_dir, user_homes, aliases):
        lines = ["reset"]
        for name, value in env_items:
            lines.append(f"env {encode_hex(name)} {encode_hex(value)}")
        if home_dir is not None:
            lines.append(f"home {encode_hex(home_dir)}")
        for user, path in user_homes:
            lines.append(f"userhome {encode_hex(user)} {encode_hex(path)}")
        for alias in aliases:
            lines.append(f"alias {encode_hex(alias)}")
        self.send_batch_ok(lines)

    def request(self, request_line):
        self.proc.stdin.write(request_line + "\n")
        self.proc.stdin.flush()
        out = self.proc.stdout.readline()
        if not out:
            raise RuntimeError("model exited on request")
        resp = out.rstrip("\r\n")
        parts = resp.split(" ")
        if len(parts) != 2 or parts[0] not in ("ok", "error"):
            raise RuntimeError(f"bad model response: {resp!r}")
        return parts[0], decode_hex(parts[1])

    def query(self, request_line):
        tag, payload = self.request(request_line)
        if tag == "ok":
            return {"ok": True, "commands": payload}
        return {"ok": False, "error": payload}

    def parse_string(self, data):
        return self.query(f"string {encode_hex(data)}")

    def parse_argv(self, argv):
        if not argv:
            return self.query("argv")
        return self.query("argv " + " ".join(encode_hex(arg) for arg in argv))

    def parse_file(self, name, data):
        tag, payload = self.request(f"file {encode_hex(name)} {encode_hex(data)}")
        if tag != "ok":
            raise RuntimeError(f"bad model response: {tag!r}")
        return {"ok": True, "output": payload}

    def hidden(self):
        self.proc.stdin.write("hidden\n")
        self.proc.stdin.flush()
        out = self.proc.stdout.readline()
        if not out:
            raise RuntimeError("model exited on hidden")
        resp = out.rstrip("\r\n")
        parts = resp.split(" ")
        if not parts or parts[0] != "ok":
            raise RuntimeError(f"bad model hidden response: {resp!r}")
        return [decode_hex(tok) for tok in parts[1:]]


def answers_match(tmux_ans, model_ans):
    if model_ans.get("protocol_error"):
        return False
    if "output" in tmux_ans or "output" in model_ans:
        if not (
            "output" in tmux_ans
            and "output" in model_ans
            and tmux_ans["output"] == model_ans["output"]
        ):
            return False
    else:
        if tmux_ans["ok"] != model_ans["ok"]:
            return False
        if tmux_ans["ok"]:
            if tmux_ans["commands"] != model_ans["commands"]:
                return False
        else:
            return tmux_ans["error"] == model_ans["error"]
    if tmux_ans["ok"] and model_ans["ok"]:
        if "hidden" in tmux_ans or "hidden" in model_ans:
            return tmux_ans.get("hidden") == model_ans.get("hidden")
    return True


def run_worker(job):
    tmux_bin, model_exe, tmux_only, chunk = job
    records = []
    with tempfile.TemporaryDirectory(prefix="tmuxspec-parse-") as sock_dir:
        observer = parse_observe.Observer(tmux_bin, sock_dir)
        observer.start()
        model = None if tmux_only else Model(model_exe)
        try:
            for item in chunk:
                state = (
                    observer.env_items,
                    observer.home_dir,
                    observer.user_homes,
                    observer.aliases,
                )
                if item["kind"] == "string":
                    tmux_ans = observer.observe_string_bytes(item["data"])
                elif item["kind"] == "argv":
                    tmux_ans = observer.observe_argv_bytes(item["argv"])
                else:
                    tmux_ans = observer.observe_file_bytes(item["data"])
                if tmux_ans.get("server_gone"):
                    records.append({
                        "item": item,
                        "tmux": tmux_ans,
                        "model": None,
                        "matched": None,
                    })
                    continue
                if tmux_only:
                    records.append({
                        "item": item,
                        "tmux": tmux_ans,
                        "model": None,
                        "matched": None,
                    })
                    continue
                try:
                    model.reset_state(*state)
                    if item["kind"] == "string":
                        model_ans = model.parse_string(item["data"])
                    elif item["kind"] == "argv":
                        model_ans = model.parse_argv(item["argv"])
                    else:
                        model_ans = model.parse_file(observer.file_name, item["data"])
                    if tmux_ans["ok"] and model_ans["ok"]:
                        model_ans["hidden"] = model.hidden()
                except (OSError, RuntimeError, ValueError) as exc:
                    model_ans = {"ok": False, "protocol_error": str(exc)}
                    model.restart()
                records.append({
                    "item": item,
                    "tmux": tmux_ans,
                    "model": model_ans,
                    "matched": answers_match(tmux_ans, model_ans),
                })
        finally:
            if model is not None:
                model.close()
            observer.stop()
    return records


def execute_items(items, tmux_bin, model_exe, tmux_only, jobs):
    if not items:
        return []
    workers = max(1, min(jobs, len(items)))
    chunks = [items[i::workers] for i in range(workers)]
    all_records = []
    if workers == 1:
        all_records = run_worker((tmux_bin, model_exe, tmux_only, chunks[0]))
    else:
        with concurrent.futures.ProcessPoolExecutor(workers) as pool:
            work = [(tmux_bin, model_exe, tmux_only, chunk) for chunk in chunks]
            for part in pool.map(run_worker, work):
                all_records.extend(part)
    all_records.sort(key=lambda rec: rec["item"]["index"])
    return all_records


def summarize_and_write(mode, records, out_path, meta, tmux_only):
    total = len(records)
    server_gone = []
    mismatches = []
    results = []
    tmux_ok = 0
    tmux_error = 0
    compared = 0
    matched = 0
    hidden_compared = 0
    hidden_nonempty = 0
    hidden_set_mismatches = 0
    hidden_order_mismatches = 0
    kinds = {}
    categories = {}
    for rec in records:
        item = rec["item"]
        tmux_ans = rec["tmux"]
        model_ans = rec["model"]
        kinds[item["kind"]] = kinds.get(item["kind"], 0) + 1
        label_key = "category" if "category" in item else "source"
        if label_key == "category":
            cat_key = f"{item['kind']}:{item['category']}"
            categories[cat_key] = categories.get(cat_key, 0) + 1
        entry_meta = {
            "index": item["index"],
            "kind": item["kind"],
            label_key: item[label_key],
        }
        if tmux_ans.get("server_gone"):
            server_gone.append({
                **entry_meta,
                "input": serialize_input(item, always_hex=True),
            })
            if tmux_only:
                results.append({
                    **entry_meta,
                    "input": serialize_input(item),
                    "tmux": serialize_answer(tmux_ans),
                })
            continue
        if tmux_ans["ok"]:
            tmux_ok += 1
        else:
            tmux_error += 1
        if tmux_only:
            results.append({
                **entry_meta,
                "input": serialize_input(item),
                "tmux": serialize_answer(tmux_ans),
            })
            continue
        compared += 1
        hidden_extra = {}
        if (
            tmux_ans["ok"]
            and model_ans["ok"]
            and "hidden" in tmux_ans
            and "hidden" in model_ans
        ):
            hidden_compared += 1
            th = tmux_ans["hidden"]
            mh = model_ans["hidden"]
            if th or mh:
                hidden_nonempty += 1
            if th != mh:
                set_match = set(th) == set(mh)
                if not set_match:
                    hidden_set_mismatches += 1
                else:
                    hidden_order_mismatches += 1
                hidden_extra = {
                    "hidden_set_match": set_match,
                    "hidden_order_match": False,
                }
        if rec["matched"]:
            matched += 1
        else:
            mismatches.append({
                **entry_meta,
                "input": serialize_input(item, always_hex=True),
                "tmux": serialize_answer(tmux_ans, always_hex=True),
                "model": serialize_answer(model_ans, always_hex=True),
                **hidden_extra,
            })
    payload = {
        "mode": mode,
        "tmux_only": tmux_only,
        **meta,
        "inputs": total,
        "kinds": kinds,
        "tmux_ok": tmux_ok,
        "tmux_error": tmux_error,
        "compared": compared,
        "matched": matched,
        "mismatched": len(mismatches),
        "hidden_compared": hidden_compared,
        "hidden_nonempty": hidden_nonempty,
        "hidden_set_mismatches": hidden_set_mismatches,
        "hidden_order_mismatches": hidden_order_mismatches,
        "server_gone_count": len(server_gone),
        "server_gone": server_gone,
        "mismatches": mismatches,
    }
    if categories:
        payload["categories"] = categories
    if tmux_only:
        payload["results"] = results
    out_path.write_text(json.dumps(payload, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    if tmux_only:
        print(
            f"{mode}: {total} inputs, {tmux_ok} accepted, {tmux_error} refused, "
            f"{len(server_gone)} ended the tmux server (tmux-only)"
        )
    else:
        print(
            f"{mode}: {total} inputs, {compared} compared, {len(mismatches)} mismatched, "
            f"{len(server_gone)} ended the tmux server"
        )
    return bool(mismatches)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("--model", default=str(REPO / ".lake/build/bin/tmuxspec-parse"))
    parser.add_argument("--tmux-only", action="store_true")
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--kind", choices=("string", "argv", "both", "file", "all"), default="both")
    parser.add_argument("--nul", action="store_true")
    parser.add_argument("--hidden", action="store_true")
    parser.add_argument("--corpus", nargs="?", const="", default=None)
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    parser.add_argument("--out", default=str(REPO / "compat/results"))
    args = parser.parse_args()

    if not args.random and args.corpus is None:
        parser.error("specify --random N and/or --corpus")
    args.tmux, reference = check_reference(args.tmux)
    if not args.tmux_only and not Path(args.model).is_file():
        sys.exit(f"model executable not found: {args.model}")

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    failed = False

    if args.random:
        items = generate_random_inputs(
            args.random, args.seed, args.kind, nul=args.nul, hidden=args.hidden
        )
        records = execute_items(items, args.tmux, args.model, args.tmux_only, args.jobs)
        bad = summarize_and_write(
            "random",
            records,
            out_dir / "parse-random.json",
            {**reference, "seeds": [args.seed], "seed": args.seed, "kind": args.kind,
             "nul": args.nul, "hidden": args.hidden},
            args.tmux_only,
        )
        failed = failed or bad

    if args.corpus is not None:
        items, scenarios_dir, example_path = load_corpus_inputs(args.corpus, args.kind)
        records = execute_items(items, args.tmux, args.model, args.tmux_only, args.jobs)
        bad = summarize_and_write(
            "corpus",
            records,
            out_dir / "parse-corpus.json",
            {
                "kind": args.kind,
                **reference,
                "seeds": [],
                "scenarios_dir": str(scenarios_dir),
                "example_conf": str(example_path) if example_path else None,
            },
            args.tmux_only,
        )
        failed = failed or bad

    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
