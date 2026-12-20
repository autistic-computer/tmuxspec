#!/usr/bin/env python3
import argparse
import concurrent.futures
import ctypes
import functools
import json
import locale
import os
import pty
import random
import re
import select
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from reference import check_reference

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
SPEC_PATH = REPO / "docs/spec/format-engine.md"
FORMAT_LOCALE = "C.UTF-8"

SEP_ENTRY = b"\x1e"
SEP_FIELD = b"\x1f"
SEP_ENTRY_STR = "\x1e"
SEP_FIELD_STR = "\x1f"

KNOWN_TEXT_BUILTINS = (
    "session_name",
    "session_id",
    "session_windows",
    "session_attached",
    "session_many_attached",
    "session_marked",
    "session_grouped",
    "session_stack",
    "session_active",
    "active_window_index",
    "last_window_index",
    "server_sessions",
    "next_session_id",
    "version",
    "sixel_support",
    "config_files",
    "host",
    "host_short",
    "window_index",
    "window_name",
    "window_id",
    "window_active",
    "window_panes",
    "window_width",
    "window_height",
    "window_flags",
    "window_raw_flags",
    "window_last_flag",
    "window_start_flag",
    "window_end_flag",
    "window_linked",
    "window_linked_sessions",
    "window_marked_flag",
    "window_zoomed_flag",
    "window_stack_index",
    "pane_index",
    "pane_id",
    "pane_title",
    "pane_active",
    "pane_last",
    "pane_marked",
    "pane_marked_set",
    "pane_width",
    "pane_height",
    "pane_left",
    "pane_top",
    "pane_right",
    "pane_bottom",
    "pane_at_top",
    "pane_at_bottom",
    "pane_at_left",
    "pane_at_right",
    "pane_flags",
    "pane_floating_flag",
    "pane_z",
    "pane_zoomed_flag",
    "pane_synchronized",
    "pane_dead",
    "pane_in_mode",
    "client_name",
    "client_session",
    "client_control_mode",
    "client_readonly",
    "client_utf8",
    "client_key_table",
    "session_group",
    "pane_mode",
    "buffer_name",
)

KNOWN_TIME_BUILTINS = (
    "session_created",
    "start_time",
    "client_created",
)

KNOWN_TIME_SET = frozenset(KNOWN_TIME_BUILTINS)

USER_OPTION_NAMES = (
    "@u_empty",
    "@u_zero",
    "@u_one",
    "@u_truthy",
    "@u_num",
    "@u_neg",
    "@u_float",
    "@u_punct",
    "@u_fmt",
    "@u_self",
    "@u_style",
    "@u_wide",
    "@u_path",
    "@u_col",
    "@u_word",
    "@u_ts",
    "@u_badutf8",
    "@u_tfmt0",
    "@u_tfmt1",
    "@u_tfmt2",
    "@u_tfmt3",
    "@u_shadow",
    "@u_srv",
    "@u_sess",
    "@u_win",
    "@u_pane",
    "@tag",
)

ENV_VAR_NAMES = (
    "FMT_G1",
    "FMT_G2",
    "FMT_SHADOW",
    "FMT_SESS",
    "FMT_HIDDEN",
)

ENV_VAR_SET = frozenset(ENV_VAR_NAMES)

UNKNOWN_NAMES = (
    "missing_var",
    "@no_such_opt",
    "NO_SUCH_ENV",
    "1",
    "00",
)

ALL_OBSERVED_NAMES = (
    USER_OPTION_NAMES + KNOWN_TEXT_BUILTINS + KNOWN_TIME_BUILTINS + ENV_VAR_NAMES + UNKNOWN_NAMES
)

ONE_LETTER_ALIASES = ("D", "F", "H", "I", "P", "S", "T", "W", "h")

PLAIN_NAMES = (
    "alpha",
    "zed",
    "main",
    "alt",
    "work",
    "tab",
    "dev",
    "edit",
)

SPACE_NAMES = (
    "my win",
    " lead",
    "trail ",
    "a  b",
)

PUNCT_NAMES = (
    "a:b",
    "a.b",
    "a;b",
    "a/b",
    "a=b",
    "a*b?",
    "[a]",
    "a'b",
    'a"b',
    "a\\b",
    "$foo",
    "@bar",
    "a|b",
    "x-y_z",
)

HASH_NAMES = (
    "a#b",
    "##x",
    "#[fg=red]hi",
    "#{session_name}",
    "#W",
    "a#,b",
    "a#}b",
    "trail#",
)

COMMA_BRACE_NAMES = (
    "a,b",
    "x,y,z",
    "{a}",
    "a}b",
    "a{b",
    "a{b,c}d",
)

NON_ASCII_NAMES = (
    "café",
    "日本",
    "A界éZ",
    "e\u0301x",
    "αβ",
    "über",
    "π1",
    "👩‍💻",
    "🇺🇸",
)

OPT_VALUE_POOLS = {
    "@u_empty": (b"",),
    "@u_zero": (b"0",),
    "@u_one": (b"1",),
    "@u_truthy": (b"00", b" ", b"yes", b"-0", b"01"),
    "@u_num": (b"0", b"1", b"2", b"3", b"7", b"10", b"42", b"65", b"97", b"126", b"31", b"100"),
    "@u_neg": (b"-1", b"-3", b"-7", b"-42", b"-100", b"-10001"),
    "@u_float": (b"1.25", b"2.5", b"0.0", b"-3.75", b"1.0000000001", b" 42", b"42 ", b"bogus"),
    "@u_punct": (
        b"a,b,c",
        b"a{b}c",
        b"x}y",
        b"a#,b#}c",
        b"a:b;c",
        b"a b#c]",
        b"O'Reilly",
        b"~user",
        b"$foo;bar\tbaz",
        b'a"b\\c',
        b"a\x01b\x7fc",
    ),
    "@u_fmt": (
        b"#{@u_num}",
        b"#{session_name}:#{window_index}",
        b"#{?@u_one,Y,N}",
        b"#{l:1}",
        b"#S/#W",
        b"#{==:#{@u_one},1}",
    ),
    "@u_self": (
        b"pre#{E:@u_self}post",
        b"x#{E:@u_self}y",
    ),
    "@u_style": (
        b"#[fg=red]AB#[default]C",
        b"##[x]",
        b"A#[bad",
        b"A###[bad",
        b"###x",
        b"#[align=right]AB#[align=left]CD",
        b"#[align=centre]ab#[default]cd",
        b"#[align=absolute-centre]AB#[noalign]CD",
        b"#[align=centre,bold|italics]A#[align=left]BC",
        b"####[fg=blue]Z",
        b"#[fg=red,bg=blue]hi",
    ),
    "@u_wide": (
        "A界éZ".encode("utf-8"),
        "e\u0301x".encode("utf-8"),
        "日本語abc".encode("utf-8"),
        "café\u0301".encode("utf-8"),
        "漢a字".encode("utf-8"),
        "a\u0301\u0302b".encode("utf-8"),
        "A👩‍💻Z".encode("utf-8"),
        "☝🇺🇸".encode("utf-8"),
    ),
    "@u_path": (
        b"/one/two/file.txt",
        b"/",
        b"//",
        b"//a",
        b"///a/b///",
        b"file.txt",
        b"",
        b"a/b/",
        b"/dir/sub/",
    ),
    "@u_col": (
        b"red",
        b"brightred",
        b"colour42",
        b"#12ab34",
        b"default",
        b"terminal",
        b"none",
        b"grey",
        b"grey50",
        b"grey0",
        b"grey100",
        b"gray50",
        b"0",
        b"90",
        b"themeblack",
        b"themered",
        b"themewhite",
        b"AliceBlue",
        b"blue",
        b"bogus",
    ),
    "@u_word": (
        b"Ababa",
        b"hello world",
        b"foo_bar-baz",
        b"AlphaBeta",
        b"a*b?c[d]",
        b"12345",
        b"bb_aa_bb",
    ),
    "@u_ts": (
        b"1704067200",
        b"1704067322",
        b"1",
        b"0",
        b"-5",
        b"253402300799",
        b"253402300800",
        b"notatime",
    ),
    "@u_badutf8": (
        b"\xc2A!",
        b"x\xffy",
        b"\xe0\x80A",
        b"\xf0\x90\x80",
        b"a\x80b",
        b"A\xed\xa0\x80Z",
        b"A\xf4\x90\x80\x80Z",
    ),
    "@tag": (
        b"A",
        b"B",
        b"C",
        b"tag,1",
        b"tag#2",
        "界tag".encode("utf-8"),
    ),
}

FORMAT_CATEGORIES = (
    ("plain_and_escapes", 60),
    ("lookup_and_unknown", 65),
    ("conditionals", 95),
    ("comparisons_and_bool", 85),
    ("match_nonregex", 75),
    ("regex", 90),
    ("arithmetic", 80),
    ("custom_time", 50),
    ("scalar_modifiers", 105),
    ("trim_and_pad", 95),
    ("loops", 105),
    ("modifier_chains_and_malformed", 85),
    ("deep_nesting", 55),
    ("mutations", 75),
    ("outside_rare", 20),
)

MUTATION_BYTES = (
    b"#",
    b"{",
    b"}",
    b",",
    b":",
    b";",
    b"/",
    b"[",
    b"]",
    b"?",
    b"!",
    b"=",
    b"<",
    b">",
    b"|",
    b"&",
    b" ",
    b"\t",
    b"\n",
    b"\x7f",
    b"\xc2",
    b"\xff",
    b"0",
    b"1",
    b"l",
    b"E",
    b"p",
    b"w",
    b"n",
    b"q",
    b"b",
    b"d",
    b"S",
    b"W",
    b"P",
    b"L",
    b"R",
    b"a",
    b"c",
    b"N",
    b"m",
    b"e",
    b"t",
    b"@",
    b"-",
    b"+",
    b"*",
)

BATCH_SIZE = 32


def encode_hex(data):
    return data.hex() if data else "-"


def decode_hex(token):
    if token == "-":
        return b""
    return bytes.fromhex(token)


def format_bytes_field(data):
    if data is None:
        return {"text": None, "hex": None}
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        text = data.decode("utf-8", "replace")
    return {"text": text, "hex": data.hex()}


def serialize_argv_list(commands):
    out = []
    for argv in commands:
        texts = []
        hexes = []
        need_hex = False
        for item in argv:
            raw = item.encode("utf-8") if isinstance(item, str) else item
            hexes.append(raw.hex())
            try:
                texts.append(raw.decode("utf-8"))
            except UnicodeDecodeError:
                texts.append(raw.decode("utf-8", "replace"))
                need_hex = True
        entry = {"argv": texts}
        if need_hex:
            entry["argv_hex"] = hexes
        out.append(entry)
    return out


def tmux_quote_bytes(raw):
    out = [b'"']
    for b in raw:
        if 0x20 <= b <= 0x7D and b not in (0x22, 0x24, 0x5C):
            out.append(bytes((b,)))
        else:
            out.append(f"\\{b:03o}".encode("ascii"))
    out.append(b'"')
    return b"".join(out)


def tmux_quote(text):
    return tmux_quote_bytes(text.encode("utf-8")).decode("ascii")


def escape_semi_cli(raw):
    if raw != b";" and raw.endswith(b";"):
        return raw[:-1] + b"\\;"
    return raw


def strip_nul(raw):
    return bytes(b for b in raw if b != 0)


def pick_weighted(rng, table):
    total = sum(w for _, w in table)
    roll = rng.randrange(total)
    acc = 0
    for name, w in table:
        acc += w
        if roll < acc:
            return name
    return table[-1][0]


def draw_entity_name(rng):
    kind = pick_weighted(
        rng,
        (
            ("plain", 25),
            ("space", 15),
            ("punct", 15),
            ("hash", 15),
            ("comma_brace", 15),
            ("non_ascii", 15),
        ),
    )
    if kind == "plain":
        return rng.choice(PLAIN_NAMES)
    if kind == "space":
        return rng.choice(SPACE_NAMES)
    if kind == "punct":
        return rng.choice(PUNCT_NAMES)
    if kind == "hash":
        return rng.choice(HASH_NAMES)
    if kind == "comma_brace":
        return rng.choice(COMMA_BRACE_NAMES)
    return rng.choice(NON_ASCII_NAMES)


def clean_name_key(name):
    return name.replace("\\", "\\\\")


def generate_state_spec(state_index, seed):
    rng = random.Random(seed * 0x9E3779B97F4A7C15 + state_index)
    num_sessions = pick_weighted(rng, ((1, 25), (2, 45), (3, 30)))
    setup = []
    used_sess_keys = set()
    sessions_info = []
    windows_info = {}
    next_wid = 0
    next_pid = 0

    for sid in range(num_sessions):
        sname = None
        for _ in range(40):
            cand = draw_entity_name(rng)
            if clean_name_key(cand) not in used_sess_keys:
                sname = cand
                break
        if sname is None:
            sname = f"sess{sid}_{rng.randrange(1000)}"
        used_sess_keys.add(clean_name_key(sname))

        w_count = pick_weighted(rng, ((1, 20), (2, 35), (3, 30), (4, 15)))
        idx_pool = [0, 1, 2, 3, 5, 7, 10]
        chosen_idxs = sorted(rng.sample(idx_pool, w_count))
        if rng.random() < 0.5 and 0 not in chosen_idxs:
            chosen_idxs[0] = 0
        rng.shuffle(chosen_idxs)

        w_names = [draw_entity_name(rng) for _ in range(w_count)]
        idx0 = chosen_idxs[0]
        setup.append([b"set-option", b"-s", b"@_tmp_s", sname.encode("utf-8")])
        setup.append([b"set-option", b"-s", b"@_tmp_w", w_names[0].encode("utf-8")])
        setup.append(
            [
                b"new-session",
                b"-d",
                b"-s",
                b"#{@_tmp_s}",
                b"-n",
                b"#{@_tmp_w}",
                b"-x",
                b"80",
                b"-y",
                b"24",
            ]
        )
        setup.append([b"set-option", b"-su", b"@_tmp_s"])
        setup.append([b"set-option", b"-su", b"@_tmp_w"])
        wid0 = next_wid
        pid0 = next_pid
        next_wid += 1
        next_pid += 1
        if idx0 != 0:
            setup.append(
                [b"move-window", b"-d", b"-s", f"${sid}:0".encode("ascii"), b"-t", f"${sid}:{idx0}".encode("ascii")]
            )
        winlinks = {idx0: wid0}
        windows_info[wid0] = {
            "id": wid0,
            "name": w_names[0],
            "owner_ref": f"${sid}:{idx0}",
            "panes": [pid0],
            "cells": {pid0: [80, 24]},
        }
        for wi in range(1, w_count):
            widx = chosen_idxs[wi]
            setup.append([b"set-option", b"-s", b"@_tmp_w", w_names[wi].encode("utf-8")])
            setup.append(
                [
                    b"new-window",
                    b"-d",
                    b"-t",
                    f"${sid}:{widx}".encode("ascii"),
                    b"-n",
                    b"#{@_tmp_w}",
                ]
            )
            setup.append([b"set-option", b"-su", b"@_tmp_w"])
            wid = next_wid
            pid = next_pid
            next_wid += 1
            next_pid += 1
            winlinks[widx] = wid
            windows_info[wid] = {
                "id": wid,
                "name": w_names[wi],
                "owner_ref": f"${sid}:{widx}",
                "panes": [pid],
                "cells": {pid: [80, 24]},
            }
        sessions_info.append(
            {
                "id": sid,
                "name": sname,
                "winlinks": winlinks,
            }
        )

    for sinfo in sessions_info:
        bidx = rng.choice((0, 0, 1, 2))
        if bidx != 0:
            setup.append(
                [b"set-option", b"-t", f"${sinfo['id']}".encode("ascii"), b"base-index", str(bidx).encode("ascii")]
            )

    floating_count = 0
    for wid, winfo in windows_info.items():
        pbase = rng.choice((0, 0, 1, 2))
        if pbase != 0:
            setup.append(
                [
                    b"set-window-option",
                    b"-t",
                    winfo["owner_ref"].encode("ascii"),
                    b"pane-base-index",
                    str(pbase).encode("ascii"),
                ]
            )
        target_panes = pick_weighted(rng, ((1, 30), (2, 35), (3, 25), (4, 10)))
        for _ in range(target_panes - 1):
            splittable = []
            for pid, (csx, csy) in winfo["cells"].items():
                dirs = []
                if csx >= 5:
                    dirs.append(b"-h")
                if csy >= 6:
                    dirs.append(b"-v")
                if dirs:
                    splittable.append((pid, dirs))
            if not splittable:
                break
            pick_pid, dirs = rng.choice(splittable)
            flag = rng.choice(dirs)
            before = rng.random() < 0.35
            cmd = [b"split-window", b"-d", flag]
            if before:
                cmd.append(b"-b")
            cmd.extend([b"-t", f"%{pick_pid}".encode("ascii")])
            setup.append(cmd)
            csx, csy = winfo["cells"][pick_pid]
            if flag == b"-h":
                s2 = ((csx + 1) // 2) - 1
                s1 = csx - s2 - 1
                winfo["cells"][pick_pid] = [s2 if before else s1, csy]
                winfo["cells"][next_pid] = [s1 if before else s2, csy]
            else:
                s2 = ((csy + 1) // 2) - 1
                s1 = csy - s2 - 1
                winfo["cells"][pick_pid] = [csx, s2 if before else s1]
                winfo["cells"][next_pid] = [csx, s1 if before else s2]
            winfo["panes"].append(next_pid)
            next_pid += 1

        if len(winfo["panes"]) >= 2 and rng.random() < 0.30:
            fp = rng.choice(winfo["panes"][1:])
            setup.append([b"break-pane", b"-W", b"-s", f"%{fp}".encode("ascii")])
            floating_count += 1

        for pid in winfo["panes"]:
            ptitle = draw_entity_name(rng)
            setup.append([b"set-option", b"-s", b"@_tmp_p", ptitle.encode("utf-8")])
            setup.append(
                [b"select-pane", b"-t", f"%{pid}".encode("ascii"), b"-T", b"#{@_tmp_p}"]
            )
            setup.append([b"set-option", b"-su", b"@_tmp_p"])

        if len(winfo["panes"]) >= 2:
            pick_active = rng.choice(winfo["panes"])
            setup.append([b"select-pane", b"-t", f"%{pick_active}".encode("ascii")])

    for sinfo in sessions_info:
        widxs = list(sinfo["winlinks"].keys())
        if len(widxs) >= 2:
            pick_w = rng.choice(widxs)
            setup.append([b"select-window", b"-t", f"${sinfo['id']}:{pick_w}".encode("ascii")])

    if rng.random() < 0.65:
        all_links = [
            (sinfo["id"], widx, wid)
            for sinfo in sessions_info
            for widx, wid in sinfo["winlinks"].items()
        ]
        m_sid, m_widx, m_wid = rng.choice(all_links)
        m_pid = rng.choice(windows_info[m_wid]["panes"])
        setup.append([b"select-pane", b"-m", b"-t", f"${m_sid}:{m_widx}.%{m_pid}".encode("ascii")])

    for opt_name in (
        "@u_empty",
        "@u_zero",
        "@u_one",
        "@u_truthy",
        "@u_num",
        "@u_neg",
        "@u_float",
        "@u_punct",
        "@u_fmt",
        "@u_self",
        "@u_style",
        "@u_wide",
        "@u_path",
        "@u_col",
        "@u_word",
        "@u_ts",
        "@u_badutf8",
    ):
        val = rng.choice(OPT_VALUE_POOLS[opt_name])
        setup.append([b"set-option", b"-s", opt_name.encode("ascii"), val])

    setup.append([b"set-option", b"-s", b"@u_srv", b"from_server"])
    if rng.random() < 0.7:
        setup.append([b"set-option", b"-s", b"@u_shadow", b"shadow_server"])
    for sinfo in sessions_info:
        stgt = f"${sinfo['id']}".encode("ascii")
        setup.append([b"set-option", b"-t", stgt, b"@u_sess", f"sess_{sinfo['id']}".encode("ascii")])
        if rng.random() < 0.6:
            setup.append([b"set-option", b"-t", stgt, b"@u_shadow", f"shadow_s{sinfo['id']}".encode("ascii")])
        if rng.random() < 0.4:
            setup.append([b"set-option", b"-t", stgt, b"@u_num", rng.choice(OPT_VALUE_POOLS["@u_num"])])
    for wid, winfo in windows_info.items():
        wtgt = winfo["owner_ref"].encode("ascii")
        setup.append([b"set-window-option", b"-t", wtgt, b"@tag", rng.choice(OPT_VALUE_POOLS["@tag"])])
        if rng.random() < 0.75:
            setup.append([b"set-window-option", b"-t", wtgt, b"@u_win", f"win_{wid}".encode("ascii")])
        if rng.random() < 0.5:
            setup.append([b"set-window-option", b"-t", wtgt, b"@u_shadow", f"shadow_w{wid}".encode("ascii")])
        for pid in winfo["panes"]:
            ptgt = f"%{pid}".encode("ascii")
            if rng.random() < 0.6:
                setup.append([b"set-option", b"-p", b"-t", ptgt, b"@u_pane", f"pane_{pid}".encode("ascii")])
            if rng.random() < 0.4:
                setup.append([b"set-option", b"-p", b"-t", ptgt, b"@u_shadow", f"shadow_p{pid}".encode("ascii")])

    setup.append([b"set-environment", b"-g", b"FMT_G1", rng.choice((b"gval", b"a,b", b"42", b"hello#world"))])
    setup.append([b"set-environment", b"-g", b"FMT_G2", b"1704067200"])
    setup.append([b"set-environment", b"-g", b"FMT_SHADOW", b"env_global"])
    for idx_s, sinfo in enumerate(sessions_info):
        stgt = f"${sinfo['id']}".encode("ascii")
        if idx_s % 3 == 0:
            setup.append([b"set-environment", b"-t", stgt, b"-r", b"FMT_SHADOW"])
        elif idx_s % 3 == 1:
            setup.append([b"set-environment", b"-t", stgt, b"FMT_SHADOW", f"env_s{sinfo['id']}".encode("ascii")])
        if rng.random() < 0.7:
            setup.append([b"set-environment", b"-t", stgt, b"FMT_SESS", f"only_s{sinfo['id']}".encode("ascii")])
        if rng.random() < 0.6:
            setup.append([b"set-environment", b"-t", stgt, b"-h", b"FMT_HIDDEN", b"secret_val"])

    attach_sid = f"${rng.randrange(num_sessions)}"
    extra_client_sid = None
    if rng.random() < 0.40:
        extra_client_sid = f"${rng.randrange(num_sessions)}"

    time_rng = random.Random(seed * 87962831 + state_index)
    for i in range(4):
        setup.append([b"set-option", b"-s", f"@u_tfmt{i}".encode(), random_time_text(time_rng)])

    return {
        "index": state_index,
        "seed": seed,
        "setup": setup,
        "attach_sid": attach_sid,
        "extra_client_sid": extra_client_sid,
        "meta": {
            "sessions": num_sessions,
            "windows": len(windows_info),
            "panes": next_pid,
            "floating_panes": floating_count,
            "clients": 2 if extra_client_sid is not None else 1,
        },
    }


def character_points(data):
    for char in data.decode("utf-8", "surrogateescape"):
        point = ord(char)
        if point >= 128 and not 0xDC80 <= point <= 0xDCFF:
            yield point


@functools.cache
def locale_characters():
    locale.setlocale(locale.LC_CTYPE, FORMAT_LOCALE)
    libc = ctypes.CDLL(None)
    lower = libc.towlower
    upper = libc.towupper
    wctype = libc.wctype
    iswctype = libc.iswctype
    for function in (lower, upper):
        function.argtypes = [ctypes.c_uint32]
        function.restype = ctypes.c_uint32
    wctype.argtypes = [ctypes.c_char_p]
    wctype.restype = ctypes.c_ulong
    iswctype.argtypes = [ctypes.c_uint32, ctypes.c_ulong]
    iswctype.restype = ctypes.c_int
    classes = [wctype(name) for name in b"alnum alpha blank cntrl digit graph lower print punct space upper xdigit combining".split()]
    return lower, upper, iswctype, classes


@functools.cache
def character_info(point):
    lower, upper, iswctype, classes = locale_characters()
    mask = sum(1 << bit for bit, cls in enumerate(classes) if cls and iswctype(point, cls))
    return lower(point), upper(point), mask


class FormatModel:
    def __init__(self, exe):
        self.exe = str(exe)
        self.proc = None
        self.start()

    def start(self):
        self.character_points = set()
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
                    raise RuntimeError(f"model exited on: {req[:80]}")
                resp = out.rstrip("\r\n")
                if resp != "ok":
                    raise RuntimeError(f"unexpected model reply {resp!r} for: {req[:80]}")

    def send_ok(self, line):
        self.send_batch_ok([line])

    def supply_characters(self, values):
        points = {point for data in values for point in character_points(data)}
        new_points = points - self.character_points
        lines = []
        for point in sorted(new_points):
            lower, upper, classes = character_info(point)
            lines.append(f"character {point:#x} {lower:#x} {upper:#x} {classes:#x}")
        self.send_batch_ok(lines)
        self.character_points.update(new_points)

    def load_snapshot(self, scopes, now_sec, flags_mask=1, origin_ms=0, globs=()):
        self.character_points.clear()
        values = []
        lines = ["reset", f"flags {flags_mask}", f"now {now_sec}", f"origin {origin_ms}", f"zone 0 {encode_hex(b'UTC')}"]
        for sc in scopes:
            sid = sc["id"]
            lines.append(f"scope {sid}")
            s_obj, w_obj, p_obj = sc.get("objects", (1, 1, 1))
            lines.append(f"objects {sid} {s_obj} {w_obj} {p_obj}")
            if "index" in sc:
                lines.append(f"index {sid} {sc['index']}")
            if "terminal" in sc:
                lines.append(f"terminal {sid} {1 if sc['terminal'] else 0}")
            for field in ("vars", "envs", "window_options"):
                values.extend(sc.get(field, {}).values())
                values.extend(name.encode("utf-8") for name in sc.get(field, {}))
            for name, raw_val in sc.get("vars", {}).items():
                lines.append(f"var {sid} {encode_hex(name.encode('utf-8'))} {encode_hex(raw_val)}")
            for name, sec in sc.get("times", {}).items():
                lines.append(f"time {sid} {encode_hex(name.encode('utf-8'))} {sec}")
            for name, raw_val in sc.get("envs", {}).items():
                lines.append(f"env {sid} {encode_hex(name.encode('utf-8'))} {encode_hex(raw_val)}")
            for name, raw_val in sc.get("window_options", {}).items():
                lines.append(f"window-option {sid} {encode_hex(name.encode('utf-8'))} {encode_hex(raw_val)}")
            for kind, raw_name in sc.get("exists", ()):
                nb = raw_name.encode("utf-8") if isinstance(raw_name, str) else raw_name
                values.append(nb)
                lines.append(f"exists {sid} {kind} {encode_hex(nb)}")
            for ckind, cname, cval in sc.get("client", ()):
                nb = cname.encode("utf-8") if isinstance(cname, str) else cname
                vb = cval.encode("utf-8") if isinstance(cval, str) else cval
                values.extend((nb, vb))
                lines.append(f"client {sid} {ckind} {encode_hex(nb)} {encode_hex(vb)}")
            for tidx, code in sc.get("theme", ()):
                lines.append(f"theme {sid} {tidx} {code}")
        for sc in scopes:
            sid = sc["id"]
            for kind, items in sc.get("loops", {}).items():
                if items:
                    tokens = " ".join(f"{item_id}*" if is_cur else str(item_id) for item_id, is_cur in items)
                    lines.append(f"loop {sid} {kind} {tokens}")
                else:
                    lines.append(f"loop {sid} {kind}")
            for (kind, order, rev), items in sc.get("loop_sorts", {}).items():
                if items:
                    tokens = " ".join(f"{item_id}*" if is_cur else str(item_id) for item_id, is_cur in items)
                    lines.append(f"loop-sort {sid} {kind} {order} {rev} {tokens}")
                else:
                    lines.append(f"loop-sort {sid} {kind} {order} {rev}")
        for fold, pat, text, hit in globs:
            lines.append(
                f"glob {1 if fold else 0} {encode_hex(pat)} {encode_hex(text)} {1 if hit else 0}"
            )
        self.send_batch_ok(lines)
        self.supply_characters(values)

    def set_flags(self, flags_mask):
        self.send_ok(f"flags {flags_mask}")

    def set_now(self, now_sec):
        self.send_ok(f"now {now_sec}")

    def expand_batch(self, scope_id, formats):
        if not formats:
            return []
        self.supply_characters(formats)
        reqs = [f"expand {scope_id} {encode_hex(fmt)}" for fmt in formats]
        self.proc.stdin.write("\n".join(reqs) + "\n")
        self.proc.stdin.flush()
        results = []
        for _ in reqs:
            line = self.proc.stdout.readline()
            if not line:
                raise RuntimeError("model exited during expand")
            stripped = line.rstrip("\r\n")
            if stripped == "outside":
                results.append({"outside": True, "reason": b""})
            elif stripped.startswith("outside "):
                results.append({"outside": True, "reason": decode_hex(stripped[8:])})
            elif stripped.startswith("ok "):
                results.append({"outside": False, "value": decode_hex(stripped[3:])})
            else:
                raise RuntimeError(f"bad model expand response: {stripped!r}")
        return results


class FormatServer:
    def __init__(self, binary, sock_name, scratch_dir, setup, attach_sid, extra_client_sid=None):
        self.binary = binary
        self.binary_bytes = binary.encode("utf-8")
        self.sock_name = sock_name
        self.sock_bytes = sock_name.encode("utf-8")
        self.home = Path(scratch_dir) / "home"
        self.tmpdir = Path(scratch_dir) / "tmp"
        self.home.mkdir(parents=True, exist_ok=True)
        self.tmpdir.mkdir(parents=True, exist_ok=True)
        self.setup = setup
        self.attach_sid = attach_sid
        self.extra_client_sid = extra_client_sid
        self.env = {
            "HOME": str(self.home),
            "TMUX_TMPDIR": str(self.tmpdir),
            "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
            "LC_ALL": FORMAT_LOCALE,
            "TZ": "UTC",
        }
        self.ctrl = None
        self.extra_ctrl = None
        self.ctrl_buf = bytearray()
        self.gen = 0

    def cur_sock_bytes(self):
        return f"{self.sock_name}-{self.gen}".encode("utf-8")

    def run_cli(self, argv_bytes, start=False, timeout=20, extra_env=None):
        e = dict(self.env)
        if extra_env:
            e.update(extra_env)
        cmd = [self.binary_bytes, b"-u"]
        if not start:
            cmd.append(b"-N")
        cmd.extend([b"-L", self.cur_sock_bytes(), b"-f", b"/dev/null"])
        cmd.extend(argv_bytes)
        return subprocess.run(
            cmd,
            capture_output=True,
            stdin=subprocess.DEVNULL,
            env=e,
            cwd=str(self.home),
            timeout=timeout,
        )

    def alive(self):
        if self.gen == 0:
            return False
        try:
            proc = self.run_cli([b"show-options", b"-sv", b"exit-empty"], timeout=10)
            return proc.returncode == 0
        except (OSError, subprocess.TimeoutExpired):
            return False

    def _close_proc(self, proc):
        if proc is None:
            return
        try:
            if proc.stdin is not None and not proc.stdin.closed:
                try:
                    proc.stdin.write(b"\n")
                    proc.stdin.flush()
                except OSError:
                    pass
                try:
                    proc.stdin.close()
                except OSError:
                    pass
            try:
                proc.wait(timeout=3)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=3)
        except OSError:
            pass

    def close_ctrls(self):
        self.ctrl_buf.clear()
        self._close_proc(self.extra_ctrl)
        self.extra_ctrl = None
        self._close_proc(self.ctrl)
        self.ctrl = None

    def stop(self):
        self.close_ctrls()
        if self.gen == 0:
            return
        try:
            self.run_cli([b"kill-server"], timeout=10)
        except (OSError, subprocess.TimeoutExpired):
            pass

    def _readline_fd(self, fd, buf, timeout=15):
        while True:
            idx = buf.find(b"\n")
            if idx != -1:
                raw = bytes(buf[:idx])
                del buf[: idx + 1]
                return raw
            ready, _, _ = select.select([fd], [], [], timeout)
            if not ready:
                raise TimeoutError("control client read timeout")
            chunk = os.read(fd, 8192)
            if not chunk:
                if buf:
                    raw = bytes(buf)
                    buf.clear()
                    return raw
                return None
            buf.extend(chunk)

    def _read_block_from(self, proc, buf, expected_flag=b"1", timeout=15):
        if proc is None or proc.stdout is None:
            return ("gone", [])
        fd = proc.stdout.fileno()
        begin_id = None
        lines = []
        while True:
            try:
                line = self._readline_fd(fd, buf, timeout=timeout)
            except TimeoutError:
                return ("timeout", lines)
            if line is None:
                return ("gone", lines)
            if begin_id is None:
                if line.startswith(b"%exit"):
                    return ("gone", [line])
                if line.startswith(b"%begin "):
                    parts = line.split(b" ")
                    if len(parts) >= 4 and (expected_flag is None or parts[3] == expected_flag):
                        begin_id = b" ".join(parts[1:4])
                continue
            if line == b"%end " + begin_id:
                return ("ok", lines)
            if line == b"%error " + begin_id:
                return ("error", lines)
            lines.append(line)

    def _spawn_ctrl(self, target_sid):
        proc = subprocess.Popen(
            [
                self.binary_bytes,
                b"-u",
                b"-N",
                b"-L",
                self.cur_sock_bytes(),
                b"-f",
                b"/dev/null",
                b"-C",
                b"attach-session",
                b"-t",
                target_sid.encode("ascii"),
                b"-f",
                b"no-output,ignore-size,new-layouts",
            ],
            env=self.env,
            cwd=str(self.home),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            bufsize=0,
        )
        buf = bytearray()
        status, lines = self._read_block_from(proc, buf, expected_flag=b"0", timeout=15)
        if status != "ok":
            self._close_proc(proc)
            raise RuntimeError(f"failed to attach control client to {target_sid}: {status} {lines!r}")
        return proc, buf

    def start(self):
        self.gen += 1
        proc = self.run_cli(
            [
                b"start-server",
                b";",
                b"set-option",
                b"-s",
                b"exit-empty",
                b"off",
                b";",
                b"set-option",
                b"-g",
                b"default-command",
                b"cat",
                b";",
                b"set-option",
                b"-g",
                b"automatic-rename",
                b"off",
                b";",
                b"set-option",
                b"-g",
                b"update-environment",
                b"",
            ],
            start=True,
        )
        if proc.returncode != 0:
            err = (proc.stderr or proc.stdout).decode("utf-8", "replace").strip()
            raise RuntimeError(f"start-server failed: {err}")

        chunk = []
        count = 0
        for argv in self.setup:
            if chunk:
                chunk.append(b";")
            chunk.extend(escape_semi_cli(a) for a in argv)
            count += 1
            if count >= 40:
                res = self.run_cli(chunk)
                if res.returncode != 0:
                    err = (res.stderr or res.stdout).decode("utf-8", "replace").strip()
                    raise RuntimeError(f"setup batch failed: {err}")
                chunk = []
                count = 0
        if chunk:
            res = self.run_cli(chunk)
            if res.returncode != 0:
                err = (res.stderr or res.stdout).decode("utf-8", "replace").strip()
                raise RuntimeError(f"setup batch failed: {err}")

        self.ctrl, self.ctrl_buf = self._spawn_ctrl(self.attach_sid)
        if self.extra_client_sid is not None:
            self.extra_ctrl, _ = self._spawn_ctrl(self.extra_client_sid)

    def rebuild(self):
        self.stop()
        self.start()

    def ctrl_cmd(self, cmd_bytes, timeout=15):
        if self.ctrl is None or self.ctrl.stdin is None:
            return ("gone", [])
        try:
            self.ctrl.stdin.write(cmd_bytes + b"\n")
            self.ctrl.stdin.flush()
        except OSError:
            return ("gone", [])
        return self._read_block_from(self.ctrl, self.ctrl_buf, expected_flag=b"1", timeout=timeout)

    def display_one(self, target, fmt_bytes, timeout=15):
        cmd = (
            b"display-message -p -t "
            + tmux_quote_bytes(target.encode("ascii"))
            + b" -- "
            + tmux_quote_bytes(fmt_bytes)
        )
        status, lines = self.ctrl_cmd(cmd, timeout=timeout)
        if status == "ok":
            return ("ok", b"\n".join(lines))
        if status == "error":
            return ("error", b"\n".join(lines))
        gone_server = not self.alive()
        self.rebuild()
        if gone_server:
            return ("server_gone", b"")
        return ("error", b"control client disconnected")

    def display_timed_batch(self, target, formats):
        clock = b"#{start_time}:#{td:start_time}"
        for _ in range(4):
            readings = self.display_batch(target, [clock, *formats, clock])
            first, *results, last = readings
            if any(status == "server_gone" for status, _ in readings):
                return None, results
            if first[0] != "ok" or last[0] != "ok":
                raise RuntimeError(f"cannot read tmux's clock: {first!r}, {last!r}")
            if first == last:
                start, elapsed = first[1].split(b":")
                return int(start) + int(elapsed), results
        raise RuntimeError("tmux's clock changed during four readings of the same batch")

    def display_batch(self, target, fmt_list, timeout=20):
        if not fmt_list:
            return []
        if self.ctrl is None or self.ctrl.stdin is None:
            self.rebuild()
        t_q = tmux_quote_bytes(target.encode("ascii"))
        cmds = [
            b"display-message -p -t " + t_q + b" -- " + tmux_quote_bytes(fmt)
            for fmt in fmt_list
        ]
        try:
            self.ctrl.stdin.write(b"\n".join(cmds) + b"\n")
            self.ctrl.stdin.flush()
        except OSError:
            self.rebuild()
            return [self.display_one(target, fmt) for fmt in fmt_list]

        out = []
        for idx, _ in enumerate(fmt_list):
            status, lines = self._read_block_from(self.ctrl, self.ctrl_buf, expected_flag=b"1", timeout=timeout)
            if status == "ok":
                out.append(("ok", b"\n".join(lines)))
            elif status == "error":
                out.append(("error", b"\n".join(lines)))
            else:
                self.rebuild()
                for rem_fmt in fmt_list[idx:]:
                    out.append(self.display_one(target, rem_fmt))
                return out
        return out


def build_var_read_format(names):
    return SEP_ENTRY_STR.join(f"#{{{n}}}{SEP_FIELD_STR}#{{qs:{n}}}" for n in names).encode("utf-8")


VAR_READ_FORMAT = build_var_read_format(ALL_OBSERVED_NAMES)


def parse_var_read_payload(raw, names):
    parts = raw.split(SEP_ENTRY)
    if len(parts) != len(names):
        raise RuntimeError(f"var read mismatch: {len(parts)} != {len(names)}")
    text_vars = {}
    time_vars = {}
    env_vars = {}
    for name, item in zip(names, parts):
        idx = item.find(SEP_FIELD)
        if idx == -1:
            raise RuntimeError(f"missing field separator for {name}")
        val = item[:idx]
        qs = item[idx + 1 :]
        if not qs:
            continue
        if name in KNOWN_TIME_SET:
            time_vars[name] = int(val.decode("ascii"))
        elif name in ENV_VAR_SET:
            env_vars[name] = val
        else:
            text_vars[name] = val
    return text_vars, time_vars, env_vars


LOOP_SORT_SPECS = (
    ("sessions", "index", 0, b"S", True, True),
    ("sessions", "index", 1, b"Sr", True, False),
    ("sessions", "name", 0, b"Sn", True, False),
    ("sessions", "name", 1, b"Snr", True, False),
    ("sessions", "activity", 0, b"St", True, False),
    ("sessions", "activity", 1, b"Str", True, False),
    ("sessions", "natural", 0, b"S;W", True, False),
    ("sessions", "natural", 1, b"S;Wr", True, False),
    ("sessions", "creation", 0, b"S;P", True, False),
    ("sessions", "creation", 1, b"S;Pr", True, False),
    ("sessions", "z", 0, b"S;Pz", True, False),
    ("sessions", "z", 1, b"S;Pzr", True, False),
    ("windows", "natural", 0, b"W", True, True),
    ("windows", "natural", 1, b"Wr", True, False),
    ("windows", "name", 0, b"Wn", True, False),
    ("windows", "name", 1, b"Wnr", True, False),
    ("windows", "activity", 0, b"Wt", True, False),
    ("windows", "activity", 1, b"Wtr", True, False),
    ("windows", "index", 0, b"W;Pi", True, False),
    ("windows", "index", 1, b"W;Pir", True, False),
    ("windows", "creation", 0, b"W;P", True, False),
    ("windows", "creation", 1, b"W;Pr", True, False),
    ("windows", "z", 0, b"W;Pz", True, False),
    ("windows", "z", 1, b"W;Pzr", True, False),
    ("panes", "creation", 0, b"P", True, True),
    ("panes", "creation", 1, b"Pr", True, False),
    ("panes", "index", 0, b"Pi", True, False),
    ("panes", "index", 1, b"Pir", True, False),
    ("panes", "z", 0, b"Pz", True, False),
    ("panes", "z", 1, b"Pzr", True, False),
    ("panes", "natural", 0, b"P;L", True, False),
    ("panes", "natural", 1, b"P;Lr", True, False),
    ("panes", "name", 0, b"P;Ln", True, False),
    ("panes", "name", 1, b"P;Lnr", True, False),
    ("panes", "activity", 0, b"P;Lt", True, False),
    ("panes", "activity", 1, b"P;Ltr", True, False),
    ("clients", "natural", 0, b"L", False, True),
    ("clients", "natural", 1, b"Lr", False, False),
    ("clients", "name", 0, b"Ln", False, False),
    ("clients", "name", 1, b"Lnr", False, False),
    ("clients", "activity", 0, b"Lt", False, False),
    ("clients", "activity", 1, b"Ltr", False, False),
)

OPT_ROW_FMT = (
    b"#{option_name}\x1f#{option_value}\x1f#{option_is_array}\x1f"
    b"#{option_array_key}\x1f#{option_array_index}\x1f#{option_array_first}\x1f"
    b"#{option_array_last}\x1f#{option_array_count}\x1f#{option_is_hook}\x1f"
    b"#{option_is_user}\x1e"
)

OPT_ROW_FIELDS = (
    "option_name",
    "option_value",
    "option_is_array",
    "option_array_key",
    "option_array_index",
    "option_array_first",
    "option_array_last",
    "option_array_count",
    "option_is_hook",
    "option_is_user",
)

ENV_ROW_FMT = b"#{environ_name}\x1f#{environ_value}\x1f#{environ_hidden}\x1f#{environ_removed}\x1e"

ENV_ROW_FIELDS = (
    "environ_name",
    "environ_value",
    "environ_hidden",
    "environ_removed",
)


def observe_state(server):
    st_s, s_lines = server.ctrl_cmd(b"list-sessions -F '#{session_id}\x1f#{session_name}'")
    if st_s != "ok":
        raise RuntimeError(f"list-sessions failed: {st_s} {s_lines!r}")
    sessions = []
    session_names = []
    for l in s_lines:
        if not l:
            continue
        p = l.find(SEP_FIELD)
        sid = l[:p].decode("ascii")
        sessions.append(sid)
        session_names.append(l[p + 1 :])

    st_w, w_lines = server.ctrl_cmd(b"list-windows -a -F '#{session_id}\x1f#{window_index}\x1f#{window_name}'")
    if st_w != "ok":
        raise RuntimeError(f"list-windows failed: {st_w} {w_lines!r}")
    windows = []
    win_names_by_sess = {}
    for l in w_lines:
        if not l:
            continue
        p1 = l.find(SEP_FIELD)
        p2 = l.find(SEP_FIELD, p1 + 1)
        sid = l[:p1].decode("ascii")
        widx = int(l[p1 + 1 : p2].decode("ascii"))
        wname = l[p2 + 1 :]
        windows.append((sid, widx))
        win_names_by_sess.setdefault(sid, []).append(wname)

    st_p, p_lines = server.ctrl_cmd(b"list-panes -a -F '#{session_id}\x1f#{window_index}\x1f#{pane_id}'")
    if st_p != "ok":
        raise RuntimeError(f"list-panes failed: {st_p} {p_lines!r}")
    panes = []
    for l in p_lines:
        if not l:
            continue
        p1 = l.find(SEP_FIELD)
        p2 = l.find(SEP_FIELD, p1 + 1)
        sid = l[:p1].decode("ascii")
        widx = int(l[p1 + 1 : p2].decode("ascii"))
        pid = l[p2 + 1 :].decode("ascii")
        panes.append((sid, widx, pid))

    win_user_opts = {}
    win_opt_q = b"#{Ow:#{?#{option_is_user},#{option_name}\x1f#{option_value}\x1e,}}"
    for sid, widx in windows:
        st_wo, raw_wo = server.display_one(f"{sid}:{widx}", win_opt_q)
        opts_map = {}
        if st_wo == "ok":
            for rec in raw_wo.split(SEP_ENTRY):
                if not rec:
                    continue
                idx_f = rec.find(SEP_FIELD)
                if idx_f != -1:
                    opts_map[rec[:idx_f].decode("utf-8")] = rec[idx_f + 1 :]
        win_user_opts[(sid, widx)] = opts_map

    contexts = []
    for sid in sessions:
        contexts.append({"kind": "session", "target": sid})
    for sid, widx in windows:
        contexts.append({"kind": "window", "target": f"{sid}:{widx}"})
    for sid, widx, pid in panes:
        contexts.append({"kind": "pane", "target": f"{sid}:{widx}.{pid}"})

    tuple_fmt = b"#{client_name}\x1f#{session_id}\x1f#{window_index}\x1f#{pane_id}"
    scope_by_tuple = {}
    scopes = []

    def ensure_scope(tup, vars_dict, times_dict, envs_dict):
        if tup in scope_by_tuple:
            return scope_by_tuple[tup]
        cname, sid, widx, pid = tup
        sc_id = len(scopes)
        exists_list = [("session", nm) for nm in session_names]
        for wnm in win_names_by_sess.get(sid, ()):
            exists_list.append(("window", wnm))
        sc = {
            "id": sc_id,
            "tuple": tup,
            "objects": (1, 1, 1),
            "index": widx,
            "terminal": False,
            "theme": [(i, 8) for i in range(10)],
            "vars": vars_dict,
            "times": times_dict,
            "envs": envs_dict,
            "window_options": win_user_opts.get((sid, widx), {}),
            "exists": exists_list,
            "loops": {},
            "loop_sorts": {},
        }
        scopes.append(sc)
        scope_by_tuple[tup] = sc_id
        return sc_id

    for ctx in contexts:
        st_t, raw_t = server.display_one(ctx["target"], tuple_fmt)
        if st_t != "ok":
            raise RuntimeError(f"tuple read failed for {ctx['target']}: {st_t} {raw_t!r}")
        cname, sid, widx, pid = raw_t.decode("utf-8").split(SEP_FIELD_STR)
        tup = (cname, sid, int(widx), pid)
        if tup not in scope_by_tuple:
            st_v, raw_v = server.display_one(ctx["target"], VAR_READ_FORMAT)
            if st_v != "ok":
                raise RuntimeError(f"var read failed for {ctx['target']}: {st_v}")
            tvars, ttimes, tenvs = parse_var_read_payload(raw_v, ALL_OBSERVED_NAMES)
            ensure_scope(tup, tvars, ttimes, tenvs)
        ctx["scope"] = scope_by_tuple[tup]
        ctx["tuple"] = tup

    loop_item_fmt_0 = b"#{client_name}\x1f#{session_id}\x1f#{window_index}\x1f#{pane_id}\x1f0\x1e"
    loop_item_fmt_1 = b"#{client_name}\x1f#{session_id}\x1f#{window_index}\x1f#{pane_id}\x1f1\x1e"

    full_var_item = (
        b"#{client_name}\x1f#{session_id}\x1f#{window_index}\x1f#{pane_id}\x1f"
        + SEP_FIELD.join(f"#{{{n}}}\x1d#{{qs:{n}}}".encode("utf-8") for n in ALL_OBSERVED_NAMES)
        + b"\x1e"
    )

    def fetch_missing_via_loop(target, loop_char, wrap_cname=None):
        q = b"#{" + loop_char + b":" + full_var_item + b"}"
        if wrap_cname is not None:
            q = b"#{L:#{?#{==:#{client_name}," + wrap_cname.encode("utf-8") + b"}," + q + b",}}"
        st, raw = server.display_one(target, q)
        if st != "ok":
            return
        for rec in raw.split(SEP_ENTRY):
            if not rec:
                continue
            fields = rec.split(SEP_FIELD)
            if len(fields) != 4 + len(ALL_OBSERVED_NAMES):
                continue
            tup = (
                fields[0].decode("utf-8"),
                fields[1].decode("utf-8"),
                int(fields[2].decode("ascii")),
                fields[3].decode("utf-8"),
            )
            if tup in scope_by_tuple:
                continue
            tvars = {}
            ttimes = {}
            tenvs = {}
            for name, pair in zip(ALL_OBSERVED_NAMES, fields[4:]):
                pidx = pair.find(b"\x1d")
                if pidx == -1:
                    continue
                val, qs = pair[:pidx], pair[pidx + 1 :]
                if not qs:
                    continue
                if name in KNOWN_TIME_SET:
                    ttimes[name] = int(val.decode("ascii"))
                elif name in ENV_VAR_SET:
                    tenvs[name] = val
                else:
                    tvars[name] = val
            ensure_scope(tup, tvars, ttimes, tenvs)

    target_by_scope = {}
    default_client_by_target = {}
    for ctx in contexts:
        target_by_scope.setdefault(ctx["scope"], ctx["target"])
        default_client_by_target[ctx["target"]] = ctx["tuple"][0]

    idx_sc = 0
    while idx_sc < len(scopes):
        sc = scopes[idx_sc]
        cname, sid, widx, pid = sc["tuple"]
        tgt = target_by_scope.get(sc["id"], f"{sid}:{widx}.{pid}")
        def_c = default_client_by_target.get(tgt)
        need_wrap = def_c != cname
        batch_fmts = []
        for kind, order, rev, mod_prefix, has_active, _ in LOOP_SORT_SPECS:
            if has_active:
                qfmt = b"#{" + mod_prefix + b":" + loop_item_fmt_0 + b"," + loop_item_fmt_1 + b"}"
            else:
                qfmt = b"#{" + mod_prefix + b":" + loop_item_fmt_0 + b"}"
            if need_wrap and kind != "clients":
                run_q = b"#{L:#{?#{==:#{client_name}," + cname.encode("utf-8") + b"}," + qfmt + b",}}"
            else:
                run_q = qfmt
            batch_fmts.append(run_q)
        batch_res = server.display_batch(tgt, batch_fmts)
        for (kind, order, rev, _, _, is_default), (st_l, raw_l) in zip(LOOP_SORT_SPECS, batch_res):
            if st_l != "ok":
                if is_default:
                    sc["loops"][kind] = []
                sc["loop_sorts"][(kind, order, rev)] = []
                continue
            parsed_items = []
            missing_any = False
            for rec in raw_l.split(SEP_ENTRY):
                if not rec:
                    continue
                f = rec.split(SEP_FIELD)
                if len(f) != 5:
                    continue
                item_tup = (
                    f[0].decode("utf-8"),
                    f[1].decode("utf-8"),
                    int(f[2].decode("ascii")),
                    f[3].decode("utf-8"),
                )
                is_cur = (f[4] == b"1") if kind != "clients" else (item_tup[0] == cname)
                if item_tup not in scope_by_tuple:
                    missing_any = True
                parsed_items.append((item_tup, is_cur))
            if missing_any:
                loop_ch = {"sessions": b"S", "windows": b"W", "panes": b"P", "clients": b"L"}[kind]
                fetch_missing_via_loop(tgt, loop_ch, cname if (need_wrap and kind != "clients") else None)
            mapped = [
                (scope_by_tuple[itup], is_cur)
                for itup, is_cur in parsed_items
                if itup in scope_by_tuple
            ]
            if is_default:
                sc["loops"][kind] = mapped
            sc["loop_sorts"][(kind, order, rev)] = mapped
        idx_sc += 1

    base_scope_count = len(scopes)
    ov_cache = {}

    def read_row_scopes(cache_key, target, query_bytes, field_names):
        if cache_key in ov_cache:
            return ov_cache[cache_key]
        st_r, raw_r = server.display_one(target, query_bytes)
        items = []
        if st_r == "ok":
            for rec in raw_r.split(SEP_ENTRY):
                if not rec:
                    continue
                parts = rec.split(SEP_FIELD)
                if len(parts) != len(field_names):
                    continue
                row_id = len(scopes)
                scopes.append(
                    {
                        "id": row_id,
                        "objects": (1, 1, 1),
                        "vars": {k: v for k, v in zip(field_names, parts)},
                        "times": {},
                        "envs": {},
                        "loops": {},
                        "loop_sorts": {},
                    }
                )
                items.append((row_id, False))
        ov_cache[cache_key] = items
        return items

    any_tgt = contexts[0]["target"]
    srv_opt_rows = read_row_scopes(("opt", "server"), any_tgt, b"#{Ov:" + OPT_ROW_FMT + b"}", OPT_ROW_FIELDS)
    gs_opt_rows = read_row_scopes(("opt", "gs"), any_tgt, b"#{Ogs:" + OPT_ROW_FMT + b"}", OPT_ROW_FIELDS)
    gw_opt_rows = read_row_scopes(("opt", "gw"), any_tgt, b"#{Ogw:" + OPT_ROW_FMT + b"}", OPT_ROW_FIELDS)
    g_env_rows = read_row_scopes(("env", "global"), any_tgt, b"#{Vg:" + ENV_ROW_FMT + b"}", ENV_ROW_FIELDS)
    c_env_rows = read_row_scopes(("env", "client"), any_tgt, b"#{Vc:" + ENV_ROW_FMT + b"}", ENV_ROW_FIELDS)

    for idx_b in range(base_scope_count):
        sc = scopes[idx_b]
        _, sid, widx, pid = sc["tuple"]
        stgt = sid
        wtgt = f"{sid}:{widx}"
        ptgt = f"{sid}:{widx}.{pid}"
        sc["loops"]["options-server"] = srv_opt_rows
        sc["loops"]["options-global-session"] = gs_opt_rows
        sc["loops"]["options-global-window"] = gw_opt_rows
        sc["loops"]["options-session"] = read_row_scopes(
            ("opt", "session", sid), stgt, b"#{Os:" + OPT_ROW_FMT + b"}", OPT_ROW_FIELDS
        )
        sc["loops"]["options-window"] = read_row_scopes(
            ("opt", "window", sid, widx), wtgt, b"#{Ow:" + OPT_ROW_FMT + b"}", OPT_ROW_FIELDS
        )
        sc["loops"]["options-pane"] = read_row_scopes(
            ("opt", "pane", pid), ptgt, b"#{Op:" + OPT_ROW_FMT + b"}", OPT_ROW_FIELDS
        )
        sc["loops"]["environment-global"] = g_env_rows
        sc["loops"]["environment-client"] = c_env_rows
        sc["loops"]["environment-session"] = read_row_scopes(
            ("env", "session", sid), stgt, b"#{Vs:" + ENV_ROW_FMT + b"}", ENV_ROW_FIELDS
        )

    now_sec = int(time.time())
    return contexts, scopes, now_sec


def pick_var(rng, group="any"):
    if group == "bool":
        return rng.choice(
            (
                "@u_empty",
                "@u_zero",
                "@u_one",
                "@u_truthy",
                "window_active",
                "pane_active",
                "pane_marked",
                "pane_floating_flag",
                "missing_var",
                "1",
                "00",
            )
        )
    if group == "num":
        return rng.choice(
            (
                "@u_zero",
                "@u_one",
                "@u_num",
                "@u_neg",
                "@u_float",
                "@u_empty",
                "window_index",
                "pane_index",
                "session_windows",
                "window_panes",
                "pane_width",
                "pane_height",
            )
        )
    if group == "text":
        return rng.choice(
            (
                "@u_word",
                "@u_punct",
                "@u_style",
                "@u_wide",
                "@u_path",
                "@u_badutf8",
                "@u_empty",
                "@u_shadow",
                "session_name",
                "window_name",
                "pane_title",
                "FMT_G1",
                "FMT_SHADOW",
            )
        )
    if group == "time":
        return rng.choice(
            (
                "session_created",
                "start_time",
                "client_created",
                "@u_ts",
                "@u_zero",
                "@u_empty",
                "FMT_G2",
                "missing_var",
            )
        )
    roll = rng.random()
    if roll < 0.45:
        return rng.choice(USER_OPTION_NAMES)
    if roll < 0.78:
        return rng.choice(KNOWN_TEXT_BUILTINS)
    if roll < 0.86:
        return rng.choice(KNOWN_TIME_BUILTINS)
    if roll < 0.94:
        return rng.choice(ENV_VAR_NAMES)
    return rng.choice(UNKNOWN_NAMES)


def gen_atom(rng, depth=0):
    if depth >= 2:
        return f"#{{{pick_var(rng)}}}".encode("utf-8")
    kind = rng.randrange(6)
    if kind == 0:
        return f"#{{{pick_var(rng)}}}".encode("utf-8")
    if kind == 1:
        return f"#{rng.choice(ONE_LETTER_ALIASES)}".encode("ascii")
    if kind == 2:
        return rng.choice(
            (
                b"",
                b"0",
                b"1",
                b"00",
                b"abc",
                b"Ababa",
                b"a#,b",
                b"x#}y",
                b"##",
                "界é".encode("utf-8"),
                "é👩‍💻".encode("utf-8"),
                b"X\xe0\x80Y",
            )
        )
    if kind == 3:
        v = pick_var(rng, "bool")
        return f"#{{?{v},Y,N}}".encode("utf-8")
    if kind == 4:
        return f"#{{l:{rng.choice(('1', '0', 'a#,b', 'x##', '#{window_index}'))}}}".encode("utf-8")
    v1, v2 = pick_var(rng), pick_var(rng)
    return f"#{{==:#{{{v1}}},#{{{v2}}}}}".encode("utf-8")


def gen_plain_and_escapes(rng):
    sub = rng.randrange(8)
    if sub == 0:
        specials = [
            b"a",
            b"Z",
            b"0",
            b" ",
            b"\t",
            b"\n",
            b"\r",
            b"\x01",
            b"\x07",
            b"\x1b",
            b"\x7f",
            b"!",
            b'"',
            b"$",
            b"&",
            b"'",
            b"(",
            b")",
            b"*",
            b"+",
            b",",
            b"-",
            b".",
            b"/",
            b":",
            b";",
            b"<",
            b"=",
            b">",
            b"?",
            b"@",
            b"[",
            b"\\",
            b"]",
            b"^",
            b"_",
            b"`",
            b"{",
            b"|",
            b"}",
            b"~",
            "界".encode("utf-8"),
            "é".encode("utf-8"),
            "e\u0301".encode("utf-8"),
            b"\xc2A!",
            b"\x80",
            b"\xfe",
            b"\xff",
        ]
        return b"".join(rng.choice(specials) for _ in range(rng.randint(1, 20)))
    if sub == 1:
        n = rng.randint(1, 7)
        tail = rng.choice((b"", b"W", b"S", b"D", b"[fg=red]#W", b"{@u_one}", b",", b"}", b":", b"]", b"q"))
        return b"#" * n + tail
    if sub == 2:
        return b"/".join(f"#{a}".encode("ascii") for a in rng.sample(ONE_LETTER_ALIASES, rng.randint(2, 9)))
    if sub == 3:
        parts = rng.sample((b"##", b"#,", b"#}", b"#:", b"#]", b"#q", b"# ", b"#\xc3\xa9", b"trail#"), rng.randint(2, 5))
        return b"/".join(parts)
    if sub == 4:
        hashes = b"#" * rng.randint(1, 4)
        a = rng.choice(ONE_LETTER_ALIASES).encode("ascii")
        inner = rng.choice((b"fg=#" + a, b"fg=#{l:red}", b"fg=#{l:x]y}", b"fg=red,bg=blue", b"default"))
        close = b"]#" + a if rng.random() < 0.75 else b":#" + a
        return hashes + b"[" + inner + close
    if sub == 5:
        return b"p#{" + pick_var(rng).encode("utf-8") + rng.choice((b"", b"#}q", b"#{@u_one}"))
    if sub == 6:
        return b""
    return b"pre" + b"#" * rng.randint(1, 5) + b"[a]mid#" + rng.choice(ONE_LETTER_ALIASES).encode("ascii") + b"#"


def gen_lookup_and_unknown(rng):
    sub = rng.randrange(7)
    v = pick_var(rng)
    if sub == 0:
        return f"#{{{v}}}".encode("utf-8")
    if sub == 1:
        u = rng.choice(UNKNOWN_NAMES)
        return f"pre#{{{u}}}.after".encode("utf-8")
    if sub == 2:
        return rng.choice(
            (
                b"#{}.after",
                b"#{:" + v.encode("utf-8") + b"}",
                b"#{;l:ok}",
                b"#{l;;:" + v.encode("utf-8") + b"}!",
                b"#{junk:#{" + v.encode("utf-8") + b"}}",
                b"#{##{" + v.encode("utf-8") + b"}}",
            )
        )
    if sub == 3:
        return b"x#{#{" + v.encode("utf-8") + b"}}y"
    if sub == 4:
        v2 = pick_var(rng)
        return f"#{{{v}}}|#{{{v2}}}".encode("utf-8")
    if sub == 5:
        return b"#{@u_fmt}"
    return b"#{:" + f"#{{{v}}}".encode("utf-8") + b"}"


def gen_conditionals(rng):
    sub = rng.randrange(7)
    if sub == 0:
        c = pick_var(rng, "bool")
        return b"#{?" + c.encode("utf-8") + b"," + gen_atom(rng, 1) + b"," + gen_atom(rng, 1) + b"}"
    if sub == 1:
        c = pick_var(rng, "bool")
        return b"x#{?" + c.encode("utf-8") + b"," + gen_atom(rng, 1) + b"}y"
    if sub == 2:
        return b"#{?" + gen_atom(rng, 1) + b"}"
    if sub == 3:
        pairs = []
        for _ in range(rng.randint(2, 4)):
            cond = rng.choice((pick_var(rng, "bool").encode("utf-8"), b"#{l:1}", b"#{l:0}", gen_atom(rng, 1)))
            pairs.append(cond)
            pairs.append(gen_atom(rng, 1))
        if rng.random() < 0.7:
            pairs.append(gen_atom(rng, 1))
        return b"#{?" + b",".join(pairs) + b"}"
    if sub == 4:
        c1, c2, c3 = pick_var(rng, "bool"), pick_var(rng, "bool"), pick_var(rng, "bool")
        return (
            f"#{{?{c1},#{{?{c2},a#,b,c#}}d}},#{{?{c3},x{{y#}},#[fg=red,bg=blue]z}}}}".encode("utf-8")
        )
    if sub == 5:
        c = rng.choice((b"1", b"00", b"#{l:1}", b"#{l:0}", b"#{==:#{@u_one},1}", b"#{!:#{@u_zero}}"))
        return b"#{?" + c + b",a#,b{c#},x#{l:#,}y}"
    mod = rng.choice((b"b", b"d", b"q", b"qs", b"qa", b"t", b"tr", b"td", b"tp"))
    c = pick_var(rng, "bool")
    return b"#{" + mod + b";?" + c.encode("utf-8") + b",Y,N}"


def gen_comparisons_and_bool(rng):
    sub = rng.randrange(6)
    if sub == 0:
        op = rng.choice((b"==", b"!=", b"<", b">", b"<=", b">="))
        left = rng.choice((gen_atom(rng, 1), b"10", b"2", b"a#,b", b"", b"Ababa"))
        right = rng.choice((gen_atom(rng, 1), b"2", b"10", b"a#,b", b"", b"x,y"))
        return b"#{" + op + b":" + left + b"," + right + b"}"
    if sub == 1:
        op = rng.choice((b"==", b"!=", b"<", b">", b"<=", b">="))
        return b"pre#{" + op + b":nosplit}post"
    if sub == 2:
        op = rng.choice((b"!", b"!!"))
        body = rng.choice((gen_atom(rng, 1), b"", b"0", b"00", b" ", b"no", b"#{@u_zero}", b"#{@u_one}"))
        return b"#{" + op + b":" + body + b"}"
    if sub == 3:
        op = rng.choice((b"||", b"&&"))
        n = rng.randint(1, 5)
        items = [rng.choice((b"0", b"1", b"00", b"", gen_atom(rng, 1), b"#{@u_zero}", b"#{@u_one}")) for _ in range(n)]
        if rng.random() < 0.35:
            items.append(b"#{R:bad}")
        return b"#{" + op + b":" + b",".join(items) + b"}"
    if sub == 4:
        return b"#{==:" + gen_atom(rng, 1) + b"," + gen_atom(rng, 1) + b"," + gen_atom(rng, 1) + b"}"
    op1 = rng.choice((b"!", b"!!", b"||", b"&&"))
    op2 = rng.choice((b"==", b"!=", b"<", b">", b"<=", b">="))
    return b"#{" + op1 + b";#{" + op2 + b":1,2}:0,1}"


def gen_match_nonregex(rng):
    sub = rng.randrange(8)
    if sub >= 6:
        pat, target = rng.choice((
            ("[É]?", "é界"), ("[!é]*", "Éclair"), ("[ä-ö]*", "Ö3"),
            ("[[:alpha:]]?", "界3"), ("[[:upper:]]*", "Éclair"),
            ("[[:lower:]]*", "Éclair"), ("[[=A=]]?", "a界"),
            ("[[:space:]][[:alpha:]]", "\u3000é"), ("K?", "k界"),
            ("[A-Z]", "ı"), ("[Z-a]*", "Éclair"), ("Σ?", "σ界"),
        ))
        return (f"#{{m{'i' if sub == 6 else ''}:{pat},{target}}}").encode()
    target = f"#{{{pick_var(rng, 'text')}}}".encode("utf-8")
    if sub == 0:
        flag = rng.choice((b"", b"i", b"/i/", b"/x/", b"/i/extra/"))
        pat = rng.choice(
            (
                b"A*a",
                b"a*a",
                b"*b*",
                b"?",
                b"[a-z]*",
                b"[!0-9]*",
                b"[^a]*",
                b"[]a]*",
                b"[a-]*",
                b"[[:alpha:]]*",
                b"[[:digit:]]*",
                b"*#*]",
                b"",
                b"*",
                b"a\\*b",
            )
        )
        return b"#{m" + flag + b":" + pat + b"," + target + b"}"
    if sub == 1:
        flag = rng.choice((b"z", b"p", b"zp", b"pz", b"/z/", b"/p/"))
        pat = rng.choice(
            (
                b"bb",
                b"A",
                b"ab",
                b"absent",
                b"",
                b"   ",
                b" | ",
                b"a|b",
                b"a||b",
                b"^A",
                b"a$",
                b"'ba",
                b"!z a",
                b"!^A",
                b"!a$",
                b"^Ababa$",
                "界".encode("utf-8"),
            )
        )
        return b"#{m" + flag + b":" + pat + b"," + target + b"}"
    if sub == 2:
        flag = rng.choice((b"z", b"p"))
        pat = rng.choice((b"AB", b"AC", b"C", b"CD", b"ad", b"x"))
        return b"#{m" + flag + b":" + pat + b",#{@u_style}}"
    if sub == 3:
        flag = rng.choice((b"z", b"p"))
        pat = rng.choice((b"AZ", "界".encode("utf-8"), "é".encode("utf-8"), b"ex"))
        return b"#{m" + flag + b":" + pat + b",#{@u_wide}}"
    if sub == 4:
        return b"pre#{m:nosplit}post"
    flag = rng.choice((b"", b"i", b"z", b"p"))
    return b"#{m" + flag + b":#{@u_word},#{@u_word}}"


REGEX_HARD = (
    rb"#{s/(a|ab)(c|bc)/\1-\2/;l:abc}",
    rb"#{s/((a)|(b))+/\1-\2-\3/;l:aba}",
    rb"#{s/(|a)(|a)/\1-\2/;l:a}",
    rb"#{s/(a|b?){2#}/\1/;l:a}",
    rb"#{s/(a()+)*/\1/;l:aaa}",
    rb"#{m/r:^(()|a)+x\2$,ax}",
    rb"#{m/r:([abcde]){0#,5#}\1,abb}",
    rb"#{s/(a*){2#}\1/X/;l:aa}",
    rb"#{s/(^a)+/X/;l:aa}",
    rb"#{s/a|^b/X/;l:bab}",
    rb"#{s/\</X/;l:a}",
    rb"#{s/\b/X/;l:a }",
    b"#{s/a*/X/;l:\xc3\xa9}",
    b"#{s/./X/;l:a\x80b}",
    b"#{m/r:^.$,\xed\xa0\x80}",
    b"#{m/r:\xc3,\xc3\xa9}",
    "#{m/ri:[[:lower:]],א}".encode(),
    "#{s/(ı)\\1/X/i;l:ıI}".encode(),
)


def regex_pattern(rng, depth):
    atom = rng.choice((b"a", b"b", b".", b"[a-z]", b"[^]a]", b"[[:alpha:]]",
                       rb"\w", rb"\S", b"^", b"$", rb"\b", b"", b"\x80",
                       "é".encode(), "Σ".encode(), "界".encode()))
    if depth:
        shape = rng.randrange(6)
        if shape == 0:
            return regex_pattern(rng, depth - 1) + b"|" + regex_pattern(rng, depth - 1)
        if shape == 1:
            return regex_pattern(rng, depth - 1) + regex_pattern(rng, depth - 1)
        if shape == 2:
            atom = b"(" + regex_pattern(rng, depth - 1) + b")"
    return atom + rng.choice((b"", b"", b"", b"*", b"+", b"?", b"+?", b"{2#}",
                              b"{#,2#}", b"{1#,3#}", b"{0#,0#}"))


def gen_regex(rng):
    if rng.random() < 0.4:
        return rng.choice(REGEX_HARD)
    pattern = regex_pattern(rng, rng.randrange(4))
    flag = rng.choice((b"", b"", b"i", b"x"))
    literal = rng.choice((b"", b"a", b"aaa", b"abc", b"A A", b"0_1", b"a\nb",
                          b"a\x80b", b"\xf8\x88\x80\x80\x80",
                          "é_É".encode(), "界😀".encode(), "σΣς".encode()))
    if rng.random() < 0.5:
        value = rng.choice((literal, b"#{@u_word}", b"#{@u_wide}", b"#{@u_invalid}"))
        return b"#{m/r" + flag + b":" + pattern + b"," + value + b"}"
    with_text = rng.choice((b"", b"X", b"&", rb"[\0]", rb"\1-\2", rb"\\\1"))
    return b"#{s/" + pattern + b"/" + with_text + b"/" + flag + b";l:" + literal + b"}"


def random_number(rng):
    sign = rng.choice((b"", b"+", b"-"))
    family = rng.randrange(6)
    if family == 0:
        return sign + rng.choice((b"inf", b"INFINITY", b"NaN", b"nan(0x40)", b"nAn(3)", b"nan(payload)"))
    if family == 1:
        return sign + f"0x{rng.randrange(65536):x}.{rng.randrange(65536):04x}p{rng.randint(-1300, 1200)}".encode()
    width = rng.randint(1, 24)
    digits = bytes(rng.randint(48, 57) for _ in range(width))
    cut = rng.randint(0, width)
    literal = sign + digits[:cut] + b"." + digits[cut:]
    if family in (2, 3, 4):
        literal += rng.choice((b"e", b"E")) + str(rng.randint(-430, 360)).encode()
    if family == 4:
        literal += rng.choice((b"junk", b" ", b"e+", b"e"))
    if family == 5 and rng.randrange(2):
        literal = b"  " + literal
    return literal


def random_time_text(rng):
    fields = b"aAbBcCdDeFgGhHIjklmMnprPRsStTuUVwWxXyYzZ"
    conversions = [bytes([code]) for code in fields] + [b"%", b"+", b"Q", b"EY", b"Od", b"Ec", b"Ez"]
    parts = []
    for _ in range(rng.randint(1, 5)):
        flags = rng.choice((b"", b"", b"-", b"_", b"0", b"^", b"#", b"#^"))
        width = rng.choice((b"", b"", b"", b"5", b"10", b"18"))
        parts.append(b"%" + flags + width + rng.choice(conversions))
    if rng.randrange(7) == 0:
        parts.append(b"%")
    return b"-".join(parts)


def gen_time_format(rng):
    name = rng.choice((b"start_time", b"session_created", b"client_created", b"@u_ts"))
    if rng.randrange(4) == 0:
        return random_time_text(rng) + b":#{session_name}"
    field = f"@u_tfmt{rng.randrange(4)}".encode()
    return b"#{t/f/#{" + field + b"}/:" + name + b"}"


def gen_arithmetic(rng):
    sub = rng.randrange(10)
    ops = (b"+", b"-", b"*", b"/", b"m", b"%%", b"==", b"!=", b">", b">=", b"<", b"<=")
    if sub >= 7:
        op = rng.choice(ops)
        flags = rng.choice((b"f", b"f", b"f", b"", b"x"))
        precision = str(rng.choice((rng.randint(0, 100), 0, 17, 100, -1, 101))).encode()
        return b"#{e|" + op + b"|" + flags + b"|" + precision + b"|:" + random_number(rng) + b"," + random_number(rng) + b"}"
    if sub == 0:
        op = rng.choice(ops)
        a = rng.choice(
            (b"0", b"-0", b"1", b"2", b"7", b"10", b"-3", b"2.9", b"5.2", b".5", b"5.", b"#{@u_num}", b"#{@u_neg}", b"")
        )
        b = rng.choice((b"1", b"2", b"3", b"4", b"-2", b"5.2", b"1.5", b"#{@u_one}"))
        if op in (b"/", b"m") and b in (b"0", b""):
            b = b"2"
        wrap = rng.choice((b"/", b"@", b"|", b"!"))
        if wrap == op:
            wrap = b"@"
        return b"#{e" + wrap + op + wrap + b":" + a + b"," + b + b"}"
    if sub == 1:
        op = rng.choice(ops)
        prec = rng.choice((b"", b"0", b"1", b"2", b"4", b"-1", b"-100", b"100", b"101", b"bogus"))
        flags = rng.choice((b"f", b"", b"x"))
        a = rng.choice(
            (b"1.25", b"0.5", b"1.5", b"-0.25", b"0.125", b"1", b"-3.5", b"7", b"1.0000000001", b"#{@u_float}")
        )
        b = rng.choice((b"2.5", b"0", b"1", b"2", b"-1", b"1.0000000001", b"0.5"))
        if op in (b"/", b"m") and b == b"0":
            b = b"2"
        wrap = b"@" if op == b"/" else b"/"
        if prec == b"":
            return b"#{e" + wrap + op + wrap + flags + wrap + b":" + a + b"," + b + b"}"
        return b"#{e" + wrap + op + wrap + flags + wrap + prec + wrap + b":" + a + b"," + b + b"}"
    if sub == 2:
        return rng.choice(
            (
                b"#{e/+/:,2}",
                b"#{e/+/:2,}",
                b"#{e/+/:   ,2}",
                b"#{e/+/:1,2 }X",
                b"#{e/x/:1,2}X",
                b"#{e/+/f/101:1,2}X",
                b"#{e/+//:1,2}",
                b"#{e/+//2:1,2}",
                b"#{e/+//-1:1,2}",
                b"#{e/+/f/-1:1,2}",
                b"#{e/+/-1:1,2}",
                b"#{e/*/:67108864,67108864}",
                b"#{e/*/f/2:0,-1}",
                b"#{e/m/f/2:-7.5,2.5}",
                b"#{e:@u_one}",
                b"#{e/+/f/2/extra:@u_one}",
                b"#{e/+/:nosplit}X",
            )
        )
    if sub == 3:
        op = rng.choice((b"==", b"!=", b"<", b"<=", b">", b">="))
        a = rng.choice((b"1", b"1.0", b"1.0000000001", b"1.000000001", b"1.9", b"1.1"))
        b = rng.choice((b"1", b"1.0000000001", b"1.000000001", b"1.1"))
        f = rng.choice((b"/f", b""))
        return b"#{e/" + op + f + b":" + a + b"," + b + b"}"
    if sub == 4:
        return b"#{e/+/:1,2,3}X"
    if sub == 5:
        v1 = pick_var(rng, "num")
        v2 = pick_var(rng, "num")
        op = rng.choice((b"+", b"-", b"*", b"==", b"!=", b"<", b">"))
        return f"#{{e/{op.decode()}/:#{{{v1}}},#{{{v2}}}}}".encode("utf-8")
    return b"#{e/+/:1,#{e/*/:2,3}}"


def gen_scalar_modifiers(rng):
    sub = rng.randrange(12)
    if sub == 0:
        mod = rng.choice((b"b", b"d", b"b;d", b"d;b"))
        v = rng.choice(("@u_path", "@u_empty", "missing_var", "session_created", "@u_word"))
        return b"#{" + mod + b":" + v.encode("utf-8") + b"}"
    if sub == 1:
        flag = rng.choice((b"", b"s", b"e", b"h", b"a", b"se", b"ae", b"z", b"/s/", b"/a/", b"/e/", b"/h/"))
        if rng.random() < 0.25:
            mod = b"q" + flag + b";q" + rng.choice((b"s", b"e", b"a"))
        else:
            mod = b"q" + flag
        v = rng.choice(("@u_punct", "@u_empty", "@u_fmt", "@u_badutf8", "@u_wide", "missing_var", "session_name"))
        return b"#{" + mod + b":" + v.encode("utf-8") + b"}"
    if sub == 2:
        body = rng.choice(
            (
                b"a##b#,c#}d#:e",
                b"#{@u_one}",
                b"x##",
                b"a#b",
                b"#{l:nested}",
                b"a#{b#}c##d}e",
                b"#{a#}##}",
                b"trail#",
            )
        )
        return b"#{l:" + body + b"}"
    if sub == 3:
        return rng.choice(
            (
                b"#{E:@u_fmt}",
                b"#{E;l:#{@u_one}}",
                b"#{E;l:pre#{==:bad}after}tail",
                b"#{E:@u_style}",
                b"#{E:#{@u_fmt}}",
                b"#{T:@u_fmt}",
                b"#{T;E:@u_fmt}",
            )
        )
    if sub == 4:
        mod = rng.choice((b"n", b"w", b"n;w", b"w;n"))
        v = rng.choice(("@u_wide", "@u_style", "@u_punct", "@u_badutf8", "@u_empty", "@u_word", "session_name", "window_name"))
        return b"#{" + mod + b":" + v.encode("utf-8") + b"}"
    if sub == 5:
        body = rng.choice((b"31", b"32", b"65", b"97", b"126", b"127", b"065", b"+65", b"bogus", b"#{@u_num}", b"#{l:126}", b""))
        return b"#{a:" + body + b"}"
    if sub == 6:
        flag = rng.choice((b"", b"f", b"b", b"fb", b"bf", b"x", b"/f/", b"/b/"))
        body = rng.choice(
            (
                b"#{@u_col}",
                b"red",
                b"brightred",
                b"colour42",
                b"color0",
                b"#12ab34",
                b"default",
                b"terminal",
                b"none",
                b"NONE",
                b"grey",
                b"grey0",
                b"grey50",
                b"grey100",
                b"grey101",
                b"gray50",
                b"0",
                b"90",
                b"themeblack",
                b"themered",
                b"themewhite",
                b"AliceBlue",
                b"blue",
                b"bogus",
            )
        )
        return b"#{c" + flag + b":" + body + b"}"
    if sub == 7:
        flag = rng.choice((b"", b"w", b"s", b"ws", b"sw", b"z", b"/w/", b"/s/"))
        body = rng.choice((b"#{window_name}", b"#{session_name}", b"alpha", b"no_such_name", b""))
        return b"#{N" + flag + b":" + body + b"}"
    if sub == 8:
        piece = rng.choice((b"ha", b"a#,b", b"", b"#{@u_one}", "界".encode("utf-8"), b"1234567"))
        cnt = rng.choice((b"1", b"2", b"3", b"0", b"-1", b"10000", b"10001", b"bogus", b"#{@u_num}"))
        if rng.random() < 0.15:
            return b"a#{R:" + piece + b"}z"
        return b"a#{R:" + piece + b"," + cnt + b"}z"
    if sub == 9:
        step = rng.choice((b"", b"1", b"2", b"0", b"101", b"bogus"))
        return b"#{A" + step + b":one,two,three}"
    if sub == 10:
        return rng.choice(
            (
                b"#{Ic:cup}",
                b"#{If:utf8}",
                b"#{Ie:TERM}",
                b"#{Iecf:TERM}",
                b"#{I:@u_one}",
                b"#{Ix:@u_one}",
            )
        )
    flag = rng.choice((b"", b"p", b"r", b"d", b"prd", b"rd", b"z", b"/r/", b"/d/", b"/p/"))
    if rng.random() < 0.25:
        mod = rng.choice((b"td;tr;tp", b"t;b", b"t;q"))
    else:
        mod = b"t" + flag
    v = pick_var(rng, "time")
    return b"#{" + mod + b":" + v.encode("utf-8") + b"}"


def gen_trim_and_pad(rng):
    sub = rng.randrange(7)
    v = rng.choice(("@u_word", "@u_wide", "@u_style", "@u_badutf8", "@u_empty", "@u_punct", "window_name"))
    w = rng.choice((b"0", b"1", b"2", b"3", b"4", b"5", b"9", b"-1", b"-2", b"-3", b"-4", b"-9", b"10001", b"-10001", b"bogus"))
    if sub == 0:
        return b"#{=" + w + b":" + v.encode("utf-8") + b"}"
    if sub == 1:
        marker = rng.choice((b"+", b"!", b"...", b"", b"#{@u_one}", "…".encode("utf-8")))
        wrap = rng.choice((b"/", b"@", b"|", b"#"))
        return b"#{=" + wrap + w + wrap + marker + wrap + b":" + v.encode("utf-8") + b"}"
    if sub == 2:
        pw = rng.choice((b"0", b"1", b"4", b"6", b"10", b"25", b"-1", b"-4", b"-6", b"-10", b"-25", b"10001", b"bogus"))
        return b"#{p" + pw + b":" + v.encode("utf-8") + b"}"
    if sub == 3:
        pw = rng.choice((b"5", b"-5", b"8", b"-8"))
        tw = rng.choice((b"2", b"3", b"-2", b"-3"))
        extra = rng.choice((b"", b";n", b";w", b";n;w"))
        return b"#{p" + pw + b";=" + tw + extra + b":" + v.encode("utf-8") + b"}"
    if sub == 4:
        return b"#{=/2/!;=" + rng.choice((b"3", b"-2", b"bogus", b"0")) + b":" + v.encode("utf-8") + b"}"
    if sub == 5:
        return b"#{=/9/!/:@u_style}"
    text = rng.choice(OPT_VALUE_POOLS["@u_wide"] + OPT_VALUE_POOLS["@u_badutf8"])
    if rng.randrange(2):
        text += b"#[fg=red]" + "界".encode("utf-8")
    op = rng.choice((b"=2", b"=-2", b"p12", b"p-12", b"w", b"n"))
    return b"#{" + op + b";l:" + text + b"}"


def gen_loops(rng):
    sub = rng.randrange(12)
    if sub >= 9:
        token, flags, body = rng.choice((
            (b"S", (b"", b"n", b"nr", b"tr", b"ir"), b"#S"),
            (b"W", (b"", b"n", b"nr", b"ir"), b"#I"),
            (b"P", (b"", b"z", b"zr", b"ir"), b"#D"),
            (b"L", (b"", b"n", b"nr", b"ir"), b"#{client_name}"),
        ))
        outer, inner = rng.choices(flags, k=2)
        nested = b"#{" + token + inner + b":" + body + b"}"
        if sub == 11:
            return b"#{" + token + outer + b":[" + body + b"(" + nested + b"):" + b"#{next_window_index}" + b"]}"
        return b"#{" + token + outer + b":" + body + b"(" + nested + b")}"
    if sub == 0:
        flag = rng.choice((b"", b"i", b"n", b"t", b"r", b"ir", b"nr", b"tr", b"/n/", b"z"))
        if rng.random() < 0.65:
            body = b"<#{loop_index}:#S:#{loop_last_flag}>,[#{loop_index}:#S!]"
        else:
            body = b"(#{session_id}:#S:#{@u_sess})"
        return b"#{S" + flag + b":" + body + b"}"
    if sub == 1:
        flag = rng.choice((b"", b"i", b"n", b"t", b"r", b"ir", b"nr", b"tr", b"/n/"))
        if rng.random() < 0.5:
            body = b"<#I:#W>,[#I:#W]"
        else:
            body = b"#{loop_index}/#{loop_last_flag}/#{window_before_active}/#{window_after_active}/#{next_window_index}/#{prev_window_index}/#{next_window_active}/#{prev_window_active}."
        return b"#{W" + flag + b":" + body + b"}"
    if sub == 2:
        flag = rng.choice((b"", b"i", b"n", b"r"))
        return b"#{W" + flag + b":#{next_@tag}/#{prev_@tag}.}"
    if sub == 3:
        flag = rng.choice((b"", b"i", b"z", b"r", b"ir", b"zr", b"/z/"))
        if rng.random() < 0.6:
            body = b"<#D:#P:#{pane_z}>,[#D:#P!]"
        else:
            body = b"#{loop_index}:#D(#{pane_active}):#{loop_last_flag};"
        return b"#{P" + flag + b":" + body + b"}"
    if sub == 4:
        flag = rng.choice((b"", b"i", b"n", b"t", b"r", b"ir", b"nr", b"tr"))
        return b"#{L" + flag + b":#{loop_index}:#{client_name}:#{loop_last_flag};}"
    if sub == 5:
        sf = rng.choice((b"", b"n", b"r"))
        wf = rng.choice((b"", b"n", b"r"))
        pf = rng.choice((b"", b"i", b"z"))
        return b"#{S" + sf + b":#S(#{W" + wf + b":#I[#{P" + pf + b":#D.}]});}"
    if sub == 6:
        return rng.choice(
            (
                b"#{L:#{client_name}(#{S:<#S>,[#S]});}",
                b"#{L:#{client_name}(#{W:<#I>,[#I]});}",
                b"#{S:#S(#{L:#{client_name};});}",
                b"#{W:#I(#{L:#{client_name};});}",
            )
        )
    if sub == 7:
        return rng.choice(
            (
                b"#{O:#{option_name}=#{option_value}:#{loop_last_flag};}",
                b"#{Os:#{loop_index}:#{option_name}=#{option_is_user};}",
                b"#{Ow:#{option_name}=#{option_value};}",
                b"#{Op:#{option_name}=#{option_value};}",
                b"#{Ov:#{?#{==:#{option_name},@u_one},#{option_value},}}",
                b"#{Ogs:#{?#{==:#{option_name},status},#{option_value},}}",
                b"#{Ogw:#{?#{==:#{option_name},automatic-rename},#{option_value},}}",
                b"#{Ogp:#{option_name}}",
                b"#{Ovg:#{?#{==:#{option_name},exit-empty},#{option_value},}}",
                b"#{Os;O:#{option_name};}",
                b"#{V:#{environ_name}:#{environ_hidden}#{environ_removed};}",
                b"#{Vs:#{loop_index}:#{environ_name}=#{environ_value};}",
                b"#{Vg:#{?#{==:#{environ_name},FMT_G1},#{environ_value},}}",
                b"#{Vc:#{?#{==:#{environ_name},HOME},ok,}}",
                b"#{Vsg:#{environ_name}}",
            )
        )
    wf = rng.choice((b"", b"n"))
    return b"#{W" + wf + b":#{?window_active,*,}#I=#{=2:window_name};}"


def gen_modifier_chains_and_malformed(rng):
    sub = rng.randrange(8)
    v = pick_var(rng)
    if sub == 0:
        return rng.choice(
            (
                b"#{l;a:65}",
                b"#{a;c:65}",
                b"#{!;==:1,1}",
                b"#{&&;||:0,1}",
                b"#{==;!=:a,a}",
                b"#{<;>:1,2}",
                b"#{b;l:/a/b}",
                b"#{b;d;q;qs;qe;qa:@u_path}",
                b"#{S;W:#S}",
                b"#{W;P:#I}",
                b"#{E;w;=2:@u_fmt}",
                b"#{p6;=3;n:@u_wide}",
            )
        )
    if sub == 1:
        return b"#{=#{@u_num}:" + v.encode("utf-8") + b"}"
    if sub == 2:
        wrap = rng.choice((b"!", b"@", b"|", b",", b".", b"+", b"?", b"/"))
        return b"#{=" + wrap + b"2" + wrap + b"+" + rng.choice((wrap, b"")) + b":" + v.encode("utf-8") + b"}"
    if sub == 3:
        return rng.choice(
            (
                b"#{;:" + v.encode("utf-8") + b"}",
                b"#{;;:" + v.encode("utf-8") + b"}",
                b"#{l;:" + v.encode("utf-8") + b"}",
                b"#{Z:" + v.encode("utf-8") + b"}",
                b"#{=2;Z:" + v.encode("utf-8") + b"}",
                b"#{=/2/unclosed:" + v.encode("utf-8") + b"}",
                b"#{=:" + v.encode("utf-8") + b"}",
                b"#{p:" + v.encode("utf-8") + b"}",
                b"#{m/:" + v.encode("utf-8") + b"}",
                b"#{e//:" + v.encode("utf-8") + b"}",
                b"#{q/z/:" + v.encode("utf-8") + b"}",
                b"#{N/z/:" + v.encode("utf-8") + b"}",
                b"#{c/z/:" + v.encode("utf-8") + b"}",
            )
        )
    if sub == 4:
        return b"#{=/" + rng.choice((b"2", b"-2")) + b"//:" + v.encode("utf-8") + b"}"
    if sub == 5:
        return b"#{m//a,a}"
    if sub == 6:
        mods = rng.sample((b"b", b"d", b"q", b"qs", b"qe", b"qa", b"=3", b"p5", b"n", b"w", b"E"), rng.randint(2, 4))
        return b"#{" + b";".join(mods) + b":" + v.encode("utf-8") + b"}"
    return b"#{#{l:n}:" + v.encode("utf-8") + b"}"


def gen_deep_nesting(rng):
    sub = rng.randrange(5)
    if sub == 0:
        return b"#{E:@u_self}"
    if sub == 1:
        depth = rng.choice((5, 15, 50, 95, 99, 100, 101, 105))
        return (b"#{?@u_one," * depth) + b"ok" + (b",no}" * depth)
    if sub == 2:
        depth = rng.choice((5, 20, 98, 99, 100, 102))
        return (b"#{E;l:" * depth) + b"hi" + (b"}" * depth)
    if sub == 3:
        depth = rng.choice((10, 40, 50))
        one = (b"#{?@u_one," * depth) + b"A" + (b",B}" * depth)
        return one + b"-" + one + b"-" + one
    depth = rng.choice((8, 25, 60))
    return (b"#{!!:" * depth) + b"1" + (b"}" * depth)


def gen_outside_rare(rng):
    bucket = rng.randrange(4)
    if bucket == 0:
        return rng.choice(
            (
                b"p#(true)q",
                b"p#(false)q",
                b"p#(a(b)c)q",
                b"p#(a(b)q",
                b"p#(')')q",
                b"#[x#(true)y]",
            )
        )
    if bucket == 1:
        return rng.choice(
            (
                b"#{mr:b+,#{@u_word}}",
                b"#{mri:^aba,#{@u_word}}",
                b"#{mr:[,#{@u_word}}",
                b"#{s/b/X/:@u_word}",
                b"#{s/(b)/<\\1>/i:@u_word}",
                b"#{s/a/X/i;s/X/Y/:@u_word}",
                b"#{s/b*/X/:@u_word}",
                b"#{s/[/Q/:@u_word}",
                b"#{s/a:@u_word}",
                b"#{s//X/:@u_word}",
                b"#{s/^/X/:@u_word}",
                b"#{s/$/X/:@u_word}",
                b"#{s/^/X/:@u_empty}",
            )
        )
    if bucket == 2:
        return rng.choice(
            (
                b"#{t/f/%%Y-%%m-%%d/:session_created}",
                b"#{t/f/%%H#:%%M/:@u_ts}",
                b"#{T:@u_fmt}",
                b"#{T;E:@u_fmt}",
                b"%Y:#{@u_one}",
                b"#{e/%/:7,2}",
            )
        )
    return rng.choice(
        (
            b"#{C:a}",
            b"#{Ci:A}",
            b"#{Cr:^a}",
            b"#{Cr:[}",
            b"#{C:}",
            b"#{S:#S(#{Sn:#S})}",
            b"#{W:#I(#{Wr:#I})}",
            b"#{P:#D(#{Pi:#D})}",
            b"#{L:#{client_name}(#{Ln:#{client_name}})}",
        )
    )


IN_SCOPE_GENERATORS = {
    "plain_and_escapes": gen_plain_and_escapes,
    "lookup_and_unknown": gen_lookup_and_unknown,
    "conditionals": gen_conditionals,
    "comparisons_and_bool": gen_comparisons_and_bool,
    "match_nonregex": gen_match_nonregex,
    "regex": gen_regex,
    "arithmetic": gen_arithmetic,
    "custom_time": gen_time_format,
    "scalar_modifiers": gen_scalar_modifiers,
    "trim_and_pad": gen_trim_and_pad,
    "loops": gen_loops,
    "modifier_chains_and_malformed": gen_modifier_chains_and_malformed,
    "deep_nesting": gen_deep_nesting,
}

IN_SCOPE_TABLE = tuple((name, w) for name, w in FORMAT_CATEGORIES if name in IN_SCOPE_GENERATORS)


def mutate_bytes(rng, raw):
    buf = bytearray(raw)
    ops = rng.randint(1, 3)
    for _ in range(ops):
        op = rng.randrange(5)
        if op == 0 or not buf:
            pos = rng.randint(0, len(buf))
            buf[pos:pos] = rng.choice(MUTATION_BYTES)
        elif op == 1:
            pos = rng.randrange(len(buf))
            del buf[pos]
        elif op == 2:
            pos = rng.randrange(len(buf))
            buf[pos : pos + 1] = rng.choice(MUTATION_BYTES)
        elif op == 3 and len(buf) >= 2:
            pos = rng.randrange(len(buf) - 1)
            buf[pos], buf[pos + 1] = buf[pos + 1], buf[pos]
        else:
            pos = rng.randrange(len(buf))
            end = min(len(buf), pos + rng.randint(1, 4))
            ins = rng.randint(0, len(buf))
            buf[ins:ins] = buf[pos:end]
    cleaned = bytes(b for b in buf if b not in (0, ord("%")))
    if b"#(" in cleaned:
        cleaned = cleaned.replace(b"#(", b"#{")
    return cleaned


def generate_format(rng):
    category = pick_weighted(rng, FORMAT_CATEGORIES)
    if category == "outside_rare":
        raw = gen_outside_rare(rng)
    elif category == "mutations":
        base_cat = pick_weighted(rng, IN_SCOPE_TABLE)
        raw = mutate_bytes(rng, IN_SCOPE_GENERATORS[base_cat](rng))
    else:
        raw = IN_SCOPE_GENERATORS[category](rng)
    raw = strip_nul(raw)
    if category not in ("outside_rare", "custom_time", "arithmetic") and b"%" in raw:
        raw = raw.replace(b"%", b"_")
    return category, raw


MODIFIER_PATTERNS = (
    ("alias", re.compile(rb"#[DFHIPSTWh]")),
    ("style", re.compile(rb"#+\[")),
    ("job", re.compile(rb"#\(")),
    ("cond_?", re.compile(rb"#\{[^}:]*\?")),
    ("cmp_==", re.compile(rb"#\{[^}:]*==[;:]")),
    ("cmp_!=", re.compile(rb"#\{[^}:]*!=[;:]")),
    ("cmp_<=", re.compile(rb"#\{[^}:]*<=[;:]")),
    ("cmp_>=", re.compile(rb"#\{[^}:]*>=[;:]")),
    ("cmp_<", re.compile(rb"(?:#\{|;)<[;:]")),
    ("cmp_>", re.compile(rb"(?:#\{|;)>[;:]")),
    ("bool_!", re.compile(rb"(?:#\{|;)![;:]")),
    ("bool_!!", re.compile(rb"(?:#\{|;)!![;:]")),
    ("bool_||", re.compile(rb"(?:#\{|;)\|\|[;:]")),
    ("bool_&&", re.compile(rb"(?:#\{|;)&&[;:]")),
    ("mod_l", re.compile(rb"(?:#\{|;)l[;:]")),
    ("mod_a", re.compile(rb"(?:#\{|;)a[;:]")),
    ("mod_b", re.compile(rb"(?:#\{|;)b[;:]")),
    ("mod_d", re.compile(rb"(?:#\{|;)d[;:]")),
    ("mod_n", re.compile(rb"(?:#\{|;)n[;:]")),
    ("mod_w", re.compile(rb"(?:#\{|;)w[;:]")),
    ("mod_E", re.compile(rb"(?:#\{|;)E[;:]")),
    ("mod_T", re.compile(rb"(?:#\{|;)T[;:]")),
    ("mod_q", re.compile(rb"(?:#\{|;)q(?:[;:a-z]|[^a-zA-Z0-9])")),
    ("mod_c", re.compile(rb"(?:#\{|;)c(?:[;:fbx]|/)")),
    ("mod_N", re.compile(rb"(?:#\{|;)N(?:[;:wsz]|/)")),
    ("mod_R", re.compile(rb"(?:#\{|;)R[;:]")),
    ("mod_A", re.compile(rb"(?:#\{|;)A(?:[;:0-9a-z]|/)")),
    ("mod_m", re.compile(rb"(?:#\{|;)m(?:[;:irzp]|/)")),
    ("mod_e", re.compile(rb"(?:#\{|;)e(?:[;:]|[^a-zA-Z0-9])")),
    ("mod_t", re.compile(rb"(?:#\{|;)t(?:[;:prdfz]|/)")),
    ("mod_s", re.compile(rb"(?:#\{|;)s/")),
    ("mod_=", re.compile(rb"(?:#\{|;)=")),
    ("mod_p", re.compile(rb"(?:#\{|;)p(?:[-0-9a-z]|/|;|:)")),
    ("mod_S", re.compile(rb"(?:#\{|;)S(?:[;:intrz]|/)")),
    ("mod_W", re.compile(rb"(?:#\{|;)W(?:[;:intrz]|/)")),
    ("mod_P", re.compile(rb"(?:#\{|;)P(?:[;:izr]|/)")),
    ("mod_L", re.compile(rb"(?:#\{|;)L(?:[;:intr]|/)")),
    ("mod_O", re.compile(rb"(?:#\{|;)O(?:[;:vgwsp]|/)")),
    ("mod_V", re.compile(rb"(?:#\{|;)V(?:[;:sgc]|/)")),
    ("mod_I", re.compile(rb"(?:#\{|;)I(?:[;:cfe]|/)")),
    ("mod_C", re.compile(rb"(?:#\{|;)C(?:[;:ir]|/)")),
)


def tally_modifiers(fmt_bytes, counts):
    for label, pat in MODIFIER_PATTERNS:
        if pat.search(fmt_bytes):
            counts[label] = counts.get(label, 0) + 1


def load_known_rules(path):
    if not path:
        return []
    raw = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(raw, list):
        raise ValueError("skip-known file must contain a JSON list")
    rules = []
    for idx, entry in enumerate(raw):
        if not isinstance(entry, dict):
            raise ValueError(f"skip-known entry {idx} must be an object")
        mode = entry.get("mode", "mismatch")
        if mode not in ("mismatch", "skip"):
            raise ValueError(f"invalid skip-known mode {mode!r} in entry {idx}")
        compiled = {
            "name": entry.get("name") or f"rule_{idx}",
            "mode": mode,
            "categories": set(entry["categories"]) if "categories" in entry else None,
            "protocol_error": entry.get("protocol_error"),
        }
        for key in (
            "format_regex",
            "format_hex_regex",
            "tmux_regex",
            "tmux_hex_regex",
            "model_regex",
            "model_hex_regex",
        ):
            if key in entry:
                compiled[key] = re.compile(entry[key], re.DOTALL)
        rules.append(compiled)
    return rules


def format_matches_skip_rule(cat, raw_fmt, rules):
    fmt_text = None
    fmt_hex = None
    for rule in rules:
        if rule["mode"] != "skip":
            continue
        if rule["categories"] is not None and cat not in rule["categories"]:
            continue
        if "format_regex" in rule:
            if fmt_text is None:
                fmt_text = raw_fmt.decode("utf-8", "replace")
            if not rule["format_regex"].search(fmt_text):
                continue
        if "format_hex_regex" in rule:
            if fmt_hex is None:
                fmt_hex = raw_fmt.hex()
            if not rule["format_hex_regex"].search(fmt_hex):
                continue
        return rule["name"]
    return None


def mismatch_matches_rule(cat, raw_fmt, t_val, m_ans, rule):
    if rule["mode"] != "mismatch":
        return False
    if rule["categories"] is not None and cat not in rule["categories"]:
        return False
    is_perr = bool(m_ans.get("protocol_error"))
    if rule["protocol_error"] is not None and bool(rule["protocol_error"]) != is_perr:
        return False
    if "format_regex" in rule and not rule["format_regex"].search(raw_fmt.decode("utf-8", "replace")):
        return False
    if "format_hex_regex" in rule and not rule["format_hex_regex"].search(raw_fmt.hex()):
        return False
    if "tmux_regex" in rule and not rule["tmux_regex"].search(t_val.decode("utf-8", "replace")):
        return False
    if "tmux_hex_regex" in rule and not rule["tmux_hex_regex"].search(t_val.hex()):
        return False
    if "model_regex" in rule:
        if is_perr:
            m_txt = str(m_ans["protocol_error"])
        else:
            m_txt = m_ans["value"].decode("utf-8", "replace")
        if not rule["model_regex"].search(m_txt):
            return False
    if "model_hex_regex" in rule:
        if is_perr:
            return False
        if not rule["model_hex_regex"].search(m_ans["value"].hex()):
            return False
    return True


def mismatch_is_known(cat, raw_fmt, t_val, m_ans, rules):
    for rule in rules:
        if mismatch_matches_rule(cat, raw_fmt, t_val, m_ans, rule):
            return rule["name"]
    return None


def run_state_worker(job):
    tmux_bin, model_exe, tmux_only, formats_per_ctx, chunk, worker_tag, known_rules = job
    model = None if tmux_only else FormatModel(model_exe)
    out = {
        "states": 0,
        "contexts": 0,
        "formats_total": 0,
        "compared": 0,
        "matched": 0,
        "known_skipped": 0,
        "known_skipped_by_rule": {},
        "outside": 0,
        "outside_reasons": {},
        "errors": 0,
        "error_samples": [],
        "categories": {},
        "modifier_hits": {},
        "mismatches": [],
        "server_gone": [],
        "state_metas": [],
    }
    try:
        for spec in chunk:
            sock_name = f"fmt-{os.getpid()}-{worker_tag}-{spec['index']}"
            with tempfile.TemporaryDirectory(prefix="tmuxspec-fmt-") as scratch_dir:
                server = FormatServer(
                    tmux_bin,
                    sock_name,
                    scratch_dir,
                    spec["setup"],
                    spec["attach_sid"],
                    spec["extra_client_sid"],
                )
                try:
                    server.start()
                    contexts, scopes, now_sec = observe_state(server)
                    if model is not None:
                        model.load_snapshot(scopes, now_sec, flags_mask=1)
                    out["states"] += 1
                    out["state_metas"].append(spec["meta"])
                    fmt_rng = random.Random(spec["seed"] * 0xBF58476D1CE4E5B9 + spec["index"] * 1315423911 + 7)
                    last_now = now_sec

                    for ctx in contexts:
                        out["contexts"] += 1
                        generated = [generate_format(fmt_rng) for _ in range(formats_per_ctx)]
                        to_run = []
                        for cat, raw_fmt in generated:
                            out["categories"][cat] = out["categories"].get(cat, 0) + 1
                            tally_modifiers(raw_fmt, out["modifier_hits"])
                            skip_name = format_matches_skip_rule(cat, raw_fmt, known_rules) if known_rules else None
                            if skip_name is not None:
                                out["formats_total"] += 1
                                out["known_skipped"] += 1
                                out["known_skipped_by_rule"][skip_name] = (
                                    out["known_skipped_by_rule"].get(skip_name, 0) + 1
                                )
                            else:
                                to_run.append((cat, raw_fmt))

                        for start in range(0, len(to_run), BATCH_SIZE):
                            batch = to_run[start : start + BATCH_SIZE]
                            batch_fmts = [raw_fmt for _, raw_fmt in batch]
                            if model is None:
                                tmux_res = server.display_batch(ctx["target"], batch_fmts)
                            else:
                                tmux_now, tmux_res = server.display_timed_batch(ctx["target"], batch_fmts)
                                if tmux_now is not None and tmux_now != last_now:
                                    model.set_now(tmux_now)
                                    last_now = tmux_now
                            model_res = None
                            if model is not None:
                                try:
                                    model_res = model.expand_batch(ctx["scope"], batch_fmts)
                                except (OSError, RuntimeError, ValueError) as exc:
                                    model.restart()
                                    model.load_snapshot(scopes, last_now, flags_mask=1)
                                    model_res = [{"protocol_error": str(exc)} for _ in batch_fmts]

                            for i, (cat, raw_fmt) in enumerate(batch):
                                out["formats_total"] += 1
                                t_status, t_val = tmux_res[i]
                                if t_status == "server_gone":
                                    out["server_gone"].append(
                                        {
                                            "state_index": spec["index"],
                                            "seed": spec["seed"],
                                            "setup": serialize_argv_list(spec["setup"]),
                                            "context": {
                                                "kind": ctx["kind"],
                                                "target": ctx["target"],
                                                "scope": ctx["scope"],
                                            },
                                            "category": cat,
                                            "format": format_bytes_field(raw_fmt),
                                        }
                                    )
                                    continue
                                if t_status != "ok":
                                    out["errors"] += 1
                                    if len(out["error_samples"]) < 20:
                                        out["error_samples"].append(
                                            {
                                                "state_index": spec["index"],
                                                "context": ctx["target"],
                                                "category": cat,
                                                "format": format_bytes_field(raw_fmt),
                                                "error": format_bytes_field(t_val),
                                            }
                                        )
                                    continue
                                if model_res is None:
                                    continue
                                m_ans = model_res[i]
                                if m_ans.get("protocol_error"):
                                    out["compared"] += 1
                                    rule_name = (
                                        mismatch_is_known(cat, raw_fmt, t_val, m_ans, known_rules)
                                        if known_rules
                                        else None
                                    )
                                    if rule_name is not None:
                                        out["known_skipped"] += 1
                                        out["known_skipped_by_rule"][rule_name] = (
                                            out["known_skipped_by_rule"].get(rule_name, 0) + 1
                                        )
                                    else:
                                        out["mismatches"].append(
                                            {
                                                "state_index": spec["index"],
                                                "seed": spec["seed"],
                                                "setup": serialize_argv_list(spec["setup"]),
                                                "context": {
                                                    "kind": ctx["kind"],
                                                    "target": ctx["target"],
                                                    "scope": ctx["scope"],
                                                },
                                                "category": cat,
                                                "format": format_bytes_field(raw_fmt),
                                                "tmux": format_bytes_field(t_val),
                                                "model": {"protocol_error": m_ans["protocol_error"]},
                                            }
                                        )
                                    continue
                                if m_ans["outside"]:
                                    out["outside"] += 1
                                    rtxt = m_ans["reason"].decode("utf-8", "replace") or "(empty)"
                                    out["outside_reasons"][rtxt] = out["outside_reasons"].get(rtxt, 0) + 1
                                    continue
                                out["compared"] += 1
                                if m_ans["value"] == t_val:
                                    out["matched"] += 1
                                else:
                                    rule_name = (
                                        mismatch_is_known(cat, raw_fmt, t_val, m_ans, known_rules)
                                        if known_rules
                                        else None
                                    )
                                    if rule_name is not None:
                                        out["known_skipped"] += 1
                                        out["known_skipped_by_rule"][rule_name] = (
                                            out["known_skipped_by_rule"].get(rule_name, 0) + 1
                                        )
                                    else:
                                        out["mismatches"].append(
                                            {
                                                "state_index": spec["index"],
                                                "seed": spec["seed"],
                                                "setup": serialize_argv_list(spec["setup"]),
                                                "context": {
                                                    "kind": ctx["kind"],
                                                    "target": ctx["target"],
                                                    "scope": ctx["scope"],
                                                },
                                                "category": cat,
                                                "format": format_bytes_field(raw_fmt),
                                                "tmux": format_bytes_field(t_val),
                                                "model": format_bytes_field(m_ans["value"]),
                                            }
                                        )
                finally:
                    server.stop()
    finally:
        if model is not None:
            model.close()
    return out


def split_md_row(line):
    cols = []
    cur = []
    i = 0
    s = line.strip()[1:-1]
    while i < len(s):
        if s[i] == "\\" and i + 1 < len(s) and s[i + 1] == "|":
            cur.append("|")
            i += 2
        elif s[i] == "|":
            cols.append("".join(cur).strip())
            cur = []
            i += 1
        else:
            cur.append(s[i])
            i += 1
    cols.append("".join(cur).strip())
    return cols


def parse_memo_expected(text):
    inner = text.strip()[1:-1]
    if inner == '"pre"^99 ++ "post"^99':
        return b"pre" * 99 + b"post" * 99
    body = inner[1:-1]
    out = bytearray()
    i = 0
    while i < len(body):
        if body[i] == "\\":
            nxt = body[i + 1]
            if nxt == "x":
                out.append(int(body[i + 2 : i + 4], 16))
                i += 4
            elif nxt == "u":
                out.extend(chr(int(body[i + 2 : i + 6], 16)).encode("utf-8"))
                i += 6
            elif nxt == "n":
                out.append(10)
                i += 2
            elif nxt == "\\":
                out.append(92)
                i += 2
            elif nxt == '"':
                out.append(34)
                i += 2
            else:
                raise ValueError(f"unknown escape \\{nxt} in {inner!r}")
        else:
            out.extend(body[i].encode("utf-8"))
            i += 1
    return bytes(out)


def load_memo_cases(spec_path=SPEC_PATH):
    cases = []
    section = ""
    for lineno, line in enumerate(spec_path.read_text(encoding="utf-8").splitlines(), 1):
        if line.startswith("### "):
            section = line[4:].strip()
        if "DERIVED" in line and line.startswith("|"):
            cols = split_md_row(line)
            m = re.fullmatch(r"`(.*)`(?:\s*\(([^)]+)\))?", cols[0])
            if not m:
                raise ValueError(f"cannot parse format column at line {lineno}: {cols[0]!r}")
            cases.append(
                {
                    "index": len(cases) + 1,
                    "line": lineno,
                    "section": section,
                    "format": m.group(1),
                    "note": m.group(2),
                    "expected": parse_memo_expected(cols[1]),
                    "derivation": cols[2],
                }
            )
    return cases


def regex_memo_bytes(column):
    match = re.fullmatch(r"(`+)(.*?)\1", column)
    if match:
        fence, column = match.groups()
        if len(fence) > 1:
            column = column.strip()
    result = bytearray()
    for part in re.split(r"(<(?:empty|LF|0x[0-9A-F]{2}|[0-9A-F]{2}(?: [0-9A-F]{2})+)>)", column):
        if part == "<LF>":
            result.append(10)
        elif part.startswith("<0x"):
            result.append(int(part[3:-1], 16))
        elif re.fullmatch(r"<[0-9A-F]{2}(?: [0-9A-F]{2})+>", part):
            result.extend(bytes.fromhex(part[1:-1]))
        elif part != "<empty>":
            result.extend(part.encode())
    return bytes(result)


def load_regex_cases(first):
    rows = []
    memo = REPO / "docs/spec/regex.md"
    for lineno, line in enumerate(memo.read_text(encoding="utf-8").splitlines(), 1):
        if not re.match(r"^\| \d+ \| `", line):
            continue
        number, fmt, expected, *details = split_md_row(line)
        rows.append({
            "index": first + len(rows),
            "line": lineno,
            "section": "regex.md",
            "format": fmt,
            "raw": regex_memo_bytes(fmt),
            "regex_row": int(number),
            "note": "regex",
            "expected": regex_memo_bytes(expected),
            "derivation": "|".join(details),
        })
    raw = bytes.fromhex("237b732f5c537b32237d7c802f5c5c5c312f783b6c3af8888080807d")
    rows.append({
        "index": first + len(rows),
        "line": 0,
        "section": "regex regression",
        "format": repr(raw),
        "raw": raw,
        "regex_row": 142,
        "note": "regex",
        "expected": bytes.fromhex("f888808080"),
        "derivation": "The space class keeps the search in multibyte mode.",
    })
    return rows


def run_fixture_mode(args, out_dir):
    cases = load_memo_cases()
    cases.extend(load_regex_cases(len(cases) + 1))
    sock_name = f"fmt-fix-{os.getpid()}"
    with tempfile.TemporaryDirectory(prefix="tmuxspec-fmt-fix-") as scratch_dir:
        home = Path(scratch_dir) / "home"
        tmpdir = Path(scratch_dir) / "tmp"
        home.mkdir(parents=True, exist_ok=True)
        tmpdir.mkdir(parents=True, exist_ok=True)
        env = {
            "HOME": str(home),
            "TMUX_TMPDIR": str(tmpdir),
            "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
            "LC_ALL": FORMAT_LOCALE,
            "TZ": "UTC",
            "TERM": "xterm-256color",
        }

        def run_tmux(*argv, start=False, extra_env=None):
            e = dict(env)
            if extra_env:
                e.update(extra_env)
            cmd = [args.tmux.encode("utf-8"), b"-u"]
            if not start:
                cmd.append(b"-N")
            cmd.extend([b"-L", sock_name.encode("utf-8"), b"-f", b"/dev/null"])
            cmd.extend(a.encode("utf-8") if isinstance(a, str) else a for a in argv)
            return subprocess.run(
                cmd,
                capture_output=True,
                stdin=subprocess.DEVNULL,
                env=e,
                cwd=str(home),
                timeout=120,
            )

        def must(*argv, start=False, extra_env=None):
            res = run_tmux(*argv, start=start, extra_env=extra_env)
            if res.returncode != 0:
                err = (res.stderr or res.stdout).decode("utf-8", "replace").strip()
                raise RuntimeError(f"fixture setup failed for {argv!r}: {err}")
            return res.stdout

        ctrl1 = None
        pty_proc = None
        mfd = None
        model = None if args.tmux_only else FormatModel(args.model)
        try:
            must(
                "start-server",
                ";",
                "set-option",
                "-s",
                "exit-empty",
                "off",
                ";",
                "set-option",
                "-g",
                "automatic-rename",
                "off",
                ";",
                "set-option",
                "-g",
                "update-environment",
                "",
                start=True,
            )
            must("new-session", "-d", "-s", "dummy", "sleep", "3600")
            must("new-session", "-d", "-s", "zed", "-n", "main", "-x", "80", "-y", "24", "sleep", "3600")
            must("set-option", "-u", "-t", "$1", "default-size")
            must("move-window", "-d", "-s", "$1:0", "-t", "$1:2")
            must("new-window", "-d", "-t", "$1:7", "-n", "alt", "sleep", "3600")
            must(
                "split-window",
                "-d",
                "-b",
                "-t",
                "%1",
                "sh",
                "-c",
                "printf 'front\\nAlpha  \\nomega'; sleep 3600",
            )
            must("break-pane", "-W", "-s", "%1")
            must("select-pane", "-t", "%3")
            must("select-pane", "-T", "sh", "-t", "%3")
            must("new-session", "-d", "-s", "alpha", "-n", "w", "sleep", "3600")
            must("kill-session", "-t", "$0")

            must("set-option", "-s", "@shadow", "server")
            must("set-option", "-s", "user-keys[2]", "two")
            must("set-option", "-s", "user-keys[10]", "ten")
            must("set-option", "-s", "user-keys[aa]", "letter")
            must("set-window-option", "-t", "$1:2", "@shadow", "window")
            must("set-window-option", "-t", "$1:2", "@tag", "A")
            must("set-window-option", "-t", "$1:7", "@tag", "B")
            must("set-option", "-t", "$1", "@local", "local")

            cur_env = must("show-environment", "-t", "$1").decode("utf-8", "replace").splitlines()
            for line in cur_env:
                if not line:
                    continue
                k = line[1:] if line.startswith("-") else line.split("=", 1)[0]
                run_tmux("set-environment", "-t", "$1", "-u", k)
            must("set-environment", "-t", "$1", "-r", "FOO")
            must("set-environment", "-t", "$1", "-h", "SECRET", "hidden")
            must("set-environment", "-t", "$1", "VISIBLE", "visible")
            must("set-environment", "-g", "FOO", "global")
            must("set-environment", "-g", "WALL", "1704067200")

            scalars = {
                "yes": b"1",
                "no": b"0",
                "empty": b"",
                "word": b"Ababa",
                "path": b"/one/two/file.txt",
                "shell": b"a b#c]",
                "apost": b"O'Reilly",
                "sigil": b"#{yes}",
                "subpat": b"#{l:b}",
                "clockfmt": b"%Y %%",
                "datefmt": b"%Y##,%m#",
                "wide": "A界éZ".encode("utf-8"),
                "comb": "e\u0301x".encode("utf-8"),
                "sty": b"#[fg=red]AB#[default]C",
                "escsty": b"##[x]",
                "badsty": b"A#[bad",
                "hash3": b"###x",
                "self": b"pre#{E:self}post",
                "badutf8": b"\xc2A!",
            }
            for k, v in scalars.items():
                must(b"set-environment", b"-g", k.encode("ascii"), v)

            env1 = dict(env, JOB="origin")
            ctrl1 = subprocess.Popen(
                [
                    args.tmux,
                    "-u",
                    "-N",
                    "-L",
                    sock_name,
                    "-f",
                    "/dev/null",
                    "-C",
                    "attach-session",
                    "-t",
                    "$2",
                    "-f",
                    "no-output,ignore-size,new-layouts",
                ],
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                env=env1,
                cwd=str(home),
            )
            time.sleep(0.15)
            mfd, sfd = pty.openpty()
            pty_proc = subprocess.Popen(
                [args.tmux, "-u", "-N", "-L", sock_name, "-f", "/dev/null", "attach-session", "-t", "$1"],
                stdin=sfd,
                stdout=sfd,
                stderr=sfd,
                env=dict(env, TERM="xterm-256color"),
                cwd=str(home),
                close_fds=True,
            )
            os.close(sfd)
            time.sleep(0.35)

            cli_lines = must("list-clients", "-F", "#{client_name}\t#{client_session}").decode("utf-8").splitlines()
            ann_name = next(l.split("\t")[0] for l in cli_lines if l.split("\t")[1] == "zed")
            zoe_name = next(l.split("\t")[0] for l in cli_lines if l.split("\t")[1] == "alpha")

            def strip_nl(raw):
                return raw[:-1] if raw.endswith(b"\n") else raw

            def eval_plain_pane(fmt_str):
                return strip_nl(must("list-panes", "-t", "$1:2", "-f", "#{==:#{pane_id},%3}", "-F", fmt_str))

            def eval_plain_win(fmt_str):
                return strip_nl(must("list-windows", "-t", "$1", "-f", "#{==:#{window_index},2}", "-F", fmt_str))

            def eval_disp_ann(fmt_str, extra_env=None):
                return strip_nl(
                    must("display-message", "-p", "-c", ann_name, "-t", "%3", "--", fmt_str, extra_env=extra_env)
                )

            def eval_clocked(evaluate, fmt):
                clock = "#{start_time}:#{td:start_time}"
                while True:
                    before = evaluate(clock)
                    output = evaluate(fmt)
                    if before == evaluate(clock):
                        start, elapsed = before.split(b":")
                        return output, int(start) + int(elapsed)

            def eval_nocontext(fmt_str):
                return strip_nl(must("list-commands", "-F", fmt_str, "display-message"))

            must("set-option", "-s", "@stamp", "1704067200")

            checked = 0
            matched_memo = 0
            contradictions = []
            unbuildable = []
            adapted_cases = []
            model_compared = 0
            model_outside = 0
            model_outside_reasons = {}
            model_mismatches = []

            if model is not None:
                live_host = socket.gethostname().encode("utf-8")
                live_host_short = live_host.split(b".")[0]
                fix_envs = dict(scalars)
                fix_envs.update(
                    {
                        "SECRET": b"hidden",
                        "VISIBLE": b"visible",
                        "WALL": b"1704067200",
                    }
                )
                nocontext_envs = dict(scalars)
                nocontext_envs.update({"FOO": b"global", "WALL": b"1704067200"})
                fix_vars = {
                    "pane_id": b"%3",
                    "window_flags": b"*",
                    "host": live_host,
                    "window_index": b"2",
                    "pane_index": b"0",
                    "session_name": b"zed",
                    "pane_title": b"sh",
                    "window_name": b"main",
                    "host_short": live_host_short,
                    "@shadow": b"server",
                    "@tag": b"A",
                    "@local": b"local",
                    "@stamp": b"1704067200",
                    "status": b"on",
                    "status[x]": b"on",
                    "user-keys": b"two ten letter",
                    "user-keys[002]": b"two",
                    "user-keys[aa]": b"letter",
                    "user-keys[3]": b"",
                    "client_name": ann_name.encode("utf-8"),
                    "line": b"0",
                }
                cli_sorted = sorted([(7, zoe_name), (8, ann_name)], key=lambda x: x[1])
                fix_scopes = [
                    {
                        "id": 0,
                        "objects": (1, 1, 1),
                        "index": 2,
                        "terminal": True,
                        "vars": fix_vars,
                        "times": {"stamp": 1704067200},
                        "envs": fix_envs,
                        "window_options": {"@shadow": b"window", "@tag": b"A"},
                        "exists": [
                            ("session", "zed"),
                            ("session", "alpha"),
                            ("window", "main"),
                            ("window", "alt"),
                        ],
                        "client": [
                            ("capability", "cup", "1"),
                            ("feature", "utf8", "1"),
                            ("environment", "TERM", "xterm-256color"),
                        ],
                        "loops": {
                            "sessions": [(1, True), (2, False)],
                            "windows": [(3, True), (4, False)],
                            "panes": [(5, False), (6, True)],
                            "clients": [(7, False), (8, True)],
                            "options-session": [(10, False)],
                            "options-server": [(11, False), (12, False), (13, False), (14, False)],
                            "options-window": [],
                            "options-pane": [],
                            "options-global-session": [],
                            "options-global-window": [],
                            "environment-session": [(15, False), (16, False), (17, False)],
                            "environment-global": [],
                            "environment-client": [(18, False)],
                        },
                        "loop_sorts": {
                            ("sessions", "name", 0): [(2, False), (1, True)],
                            ("sessions", "name", 1): [(1, True), (2, False)],
                            ("windows", "name", 0): [(4, False), (3, True)],
                            ("windows", "name", 1): [(3, True), (4, False)],
                            ("panes", "index", 0): [(6, True), (5, False)],
                            ("panes", "index", 1): [(5, False), (6, True)],
                            ("panes", "z", 0): [(5, False), (6, True)],
                            ("panes", "z", 1): [(6, True), (5, False)],
                            ("clients", "name", 0): [(cid, cid == 8) for cid, _ in cli_sorted],
                            ("clients", "name", 1): [(cid, cid == 8) for cid, _ in reversed(cli_sorted)],
                        },
                    },
                    {
                        "id": 1,
                        "objects": (1, 1, 1),
                        "vars": {"session_name": b"zed", "session_id": b"$1", "window_index": b"2"},
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 2,
                        "objects": (1, 0, 0),
                        "vars": {"session_name": b"alpha", "session_id": b"$2"},
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 3,
                        "objects": (1, 1, 1),
                        "index": 2,
                        "vars": {"window_index": b"2", "window_name": b"main", "@tag": b"A"},
                        "window_options": {"@shadow": b"window", "@tag": b"A"},
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 4,
                        "objects": (1, 1, 1),
                        "index": 7,
                        "vars": {"window_index": b"7", "window_name": b"alt", "@tag": b"B"},
                        "window_options": {"@tag": b"B"},
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 5,
                        "objects": (1, 1, 1),
                        "index": 1,
                        "vars": {"pane_id": b"%1", "pane_index": b"1", "pane_z": b"0"},
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 6,
                        "objects": (1, 1, 1),
                        "index": 0,
                        "vars": {"pane_id": b"%3", "pane_index": b"0", "pane_z": b"2"},
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 7,
                        "objects": (1, 1, 1),
                        "vars": {"client_name": zoe_name.encode("utf-8")},
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 8,
                        "objects": (1, 1, 1),
                        "vars": {"client_name": ann_name.encode("utf-8")},
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 9,
                        "objects": (0, 0, 0),
                        "terminal": False,
                        "vars": {"@shadow": b"server", "status": b"on"},
                        "times": {"stamp": 1704067200},
                        "envs": nocontext_envs,
                        "exists": [("session", "zed"), ("session", "alpha")],
                        "loops": {"sessions": [(1, False), (2, False)]},
                    },
                    {
                        "id": 10,
                        "objects": (1, 1, 1),
                        "vars": {
                            "option_name": b"@local",
                            "option_value": b"local",
                            "option_is_array": b"0",
                            "option_array_key": b"",
                            "option_array_index": b"",
                            "option_array_first": b"0",
                            "option_array_last": b"0",
                            "option_array_count": b"0",
                            "option_is_hook": b"0",
                            "option_is_user": b"1",
                        },
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 11,
                        "objects": (1, 1, 1),
                        "vars": {
                            "option_name": b"@shadow",
                            "option_value": b"server",
                            "option_is_array": b"0",
                            "option_array_key": b"",
                            "option_array_index": b"",
                            "option_array_first": b"0",
                            "option_array_last": b"0",
                            "option_array_count": b"0",
                            "option_is_hook": b"0",
                            "option_is_user": b"1",
                        },
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 12,
                        "objects": (1, 1, 1),
                        "vars": {
                            "option_name": b"user-keys",
                            "option_value": b"two",
                            "option_is_array": b"1",
                            "option_array_key": b"2",
                            "option_array_index": b"2",
                            "option_array_first": b"1",
                            "option_array_last": b"0",
                            "option_array_count": b"3",
                            "option_is_hook": b"0",
                            "option_is_user": b"0",
                        },
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 13,
                        "objects": (1, 1, 1),
                        "vars": {
                            "option_name": b"user-keys",
                            "option_value": b"ten",
                            "option_is_array": b"1",
                            "option_array_key": b"10",
                            "option_array_index": b"10",
                            "option_array_first": b"0",
                            "option_array_last": b"0",
                            "option_array_count": b"3",
                            "option_is_hook": b"0",
                            "option_is_user": b"0",
                        },
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 14,
                        "objects": (1, 1, 1),
                        "vars": {
                            "option_name": b"user-keys",
                            "option_value": b"letter",
                            "option_is_array": b"1",
                            "option_array_key": b"aa",
                            "option_array_index": b"aa",
                            "option_array_first": b"0",
                            "option_array_last": b"1",
                            "option_array_count": b"3",
                            "option_is_hook": b"0",
                            "option_is_user": b"0",
                        },
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 15,
                        "objects": (1, 1, 1),
                        "vars": {
                            "environ_name": b"FOO",
                            "environ_value": b"",
                            "environ_hidden": b"0",
                            "environ_removed": b"1",
                        },
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 16,
                        "objects": (1, 1, 1),
                        "vars": {
                            "environ_name": b"SECRET",
                            "environ_value": b"hidden",
                            "environ_hidden": b"1",
                            "environ_removed": b"0",
                        },
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 17,
                        "objects": (1, 1, 1),
                        "vars": {
                            "environ_name": b"VISIBLE",
                            "environ_value": b"visible",
                            "environ_hidden": b"0",
                            "environ_removed": b"0",
                        },
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                    {
                        "id": 18,
                        "objects": (1, 1, 1),
                        "vars": {
                            "environ_name": b"JOB",
                            "environ_value": b"origin",
                            "environ_hidden": b"0",
                            "environ_removed": b"0",
                        },
                        "times": {},
                        "envs": {},
                        "loops": {},
                    },
                ]
                model.load_snapshot(fix_scopes, 1704067261, flags_mask=0)

            for case in cases:
                idx = case["index"]
                fmt = case["format"]
                note = case["note"]
                exp = case["expected"]
                adaptation = None
                actual_fmt = fmt
                case_flags = 0
                case_now = None

                if note == "status":
                    unbuildable.append(
                        {
                            "index": idx,
                            "line": case["line"],
                            "format": fmt,
                            "memo": format_bytes_field(exp),
                            "reason": "requires FORMAT_STATUS and fixed 250ms timer origin",
                        }
                    )
                    continue

                checked += 1
                expected_set = None
                if note == "regex":
                    raw_fmt = case["raw"]
                    if case["regex_row"] == 127:
                        raw_fmt = raw_fmt.replace(b";l:0}", b";l:zed}")
                        adaptation = "fixture uses session zed for the alias rescan"
                    got = eval_plain_pane(raw_fmt)
                elif note == "no context":
                    got = eval_nocontext(fmt)
                elif note == "time entry":
                    case_flags = 1
                    got, case_now = eval_clocked(eval_disp_ann, fmt)
                    expected_set = {time.strftime("%Y:%S:1", time.gmtime(case_now)).encode("ascii")}
                    adaptation = "live UTC clock instead of 1704067261"
                elif idx == 8:
                    got = eval_plain_pane(fmt)
                    h = socket.gethostname().encode("utf-8")
                    hs = h.split(b".")[0]
                    exp_adj = b"%3/*/" + h + b"/2/0/zed/sh/main/" + hs
                    expected_set = {exp_adj}
                    adaptation = "host and host_short read live machine hostname"
                elif idx == 125:
                    got, case_now = eval_clocked(eval_plain_pane, fmt)
                    expected_set = {time.strftime("%Y %", time.gmtime(case_now)).encode("ascii")}
                    adaptation = "live UTC year instead of 2024"
                elif idx == 126:
                    got = eval_plain_pane(fmt)
                elif idx in (128, 129, 135, 136):
                    actual_fmt = fmt.replace("stamp", "@stamp")
                    got = eval_plain_pane(actual_fmt)
                    adaptation = "stamp stored in server option @stamp (t skips env)"
                elif idx == 130:
                    while True:
                        t_now = int(time.time())
                        t_rel = t_now - 61
                        must("set-option", "-s", "@stamp_rel", str(t_rel))
                        actual_fmt = "#{tp:@stamp_rel}"
                        got = eval_plain_pane(actual_fmt)
                        if int(time.time()) == t_now:
                            break
                    case_now = t_now
                    if model is not None:
                        model.send_ok(f"var 0 {encode_hex(b'@stamp_rel')} {encode_hex(str(t_rel).encode('ascii'))}")
                    expected_set = {time.strftime("%H:%M", time.gmtime(t_rel)).encode("ascii")}
                    adaptation = "@stamp_rel = now - 61, checked against UTC %H:%M"
                elif idx in (131, 134):
                    while True:
                        t_now = int(time.time())
                        t_rel = t_now - 61
                        must("set-option", "-s", "@stamp_rel", str(t_rel))
                        actual_fmt = fmt.replace("stamp", "@stamp_rel")
                        got = eval_plain_pane(actual_fmt)
                        if int(time.time()) == t_now:
                            break
                    case_now = t_now
                    if model is not None:
                        model.send_ok(f"var 0 {encode_hex(b'@stamp_rel')} {encode_hex(str(t_rel).encode('ascii'))}")
                    expected_set = {b"1m1s", b"1m2s"}
                    adaptation = "@stamp_rel = now - 61 (allowing 1s tick)"
                elif idx == 132:
                    while True:
                        t_now = int(time.time())
                        t_fut = t_now + 61
                        must("set-option", "-s", "@future_rel", str(t_fut))
                        actual_fmt = "#{td:@future_rel}"
                        got = eval_plain_pane(actual_fmt)
                        if int(time.time()) == t_now:
                            break
                    case_now = t_now
                    if model is not None:
                        model.send_ok(f"var 0 {encode_hex(b'@future_rel')} {encode_hex(str(t_fut).encode('ascii'))}")
                    expected_set = {b"-61", b"-60"}
                    adaptation = "@future_rel = now + 61 (allowing 1s tick)"
                elif idx == 133:
                    while True:
                        t_now = int(time.time())
                        t_fut = t_now + 61
                        must("set-option", "-s", "@future_rel", str(t_fut))
                        actual_fmt = "#{tr:@future_rel}x"
                        got = eval_plain_pane(actual_fmt)
                        if int(time.time()) == t_now:
                            break
                    case_now = t_now
                    if model is not None:
                        model.send_ok(f"var 0 {encode_hex(b'@future_rel')} {encode_hex(str(t_fut).encode('ascii'))}")
                    adaptation = "@future_rel = now + 61"
                elif idx in (190, 191):
                    got = eval_disp_ann(fmt)
                    if idx == 191:
                        expected_set = {b"xterm-256color"}
                        adaptation = "PTY client TERM=xterm-256color instead of xterm-test"
                elif idx in (196, 197, 198):
                    got = eval_disp_ann(fmt)
                elif idx == 199:
                    actual_fmt = "#{S:(#{line})}"
                    got = eval_plain_pane(actual_fmt)
                    adaptation = "outer-tree extra 'line' substitutes for outer-only 'yes'"
                elif idx in (204, 205, 206):
                    got = eval_plain_win(fmt)
                elif idx == 208:
                    got = eval_plain_pane(fmt)
                    expected_set = {f"{zoe_name},{ann_name},".encode("utf-8")}
                    adaptation = "live tmux client names in attach queue order"
                elif idx == 209:
                    got = eval_plain_pane(fmt)
                    snames = sorted([zoe_name, ann_name])
                    expected_set = {f"{snames[0]}:0;{snames[1]}:1;".encode("utf-8")}
                    adaptation = "live tmux client names in sorted order"
                elif idx == 214:
                    actual_fmt = "#{Vc:#{?#{==:#{environ_name},JOB},#{environ_name}=#{environ_value},}}"
                    got = eval_disp_ann(actual_fmt, extra_env={"JOB": "origin"})
                    adaptation = "filtered Vc to JOB=origin on invoking client"
                else:
                    got = eval_plain_pane(fmt)

                if adaptation is not None:
                    adapted_cases.append(
                        {
                            "index": idx,
                            "line": case["line"],
                            "format": fmt,
                            "actual_format": actual_fmt,
                            "adaptation": adaptation,
                        }
                    )

                ok = (got in expected_set) if expected_set is not None else (got == exp)
                if ok:
                    matched_memo += 1
                else:
                    contradictions.append(
                        {
                            "index": idx,
                            "line": case["line"],
                            "section": case["section"],
                            "format": fmt,
                            "actual_format": actual_fmt,
                            "memo": format_bytes_field(exp),
                            "tmux": format_bytes_field(got),
                            "derivation": case["derivation"],
                        }
                    )

                if model is not None:
                    sc_id = 9 if note == "no context" else 0
                    if case_flags != 0:
                        model.set_flags(case_flags)
                    if case_now is not None:
                        model.set_now(case_now)
                    model_input = raw_fmt if note == "regex" else actual_fmt.encode("utf-8")
                    m_res = model.expand_batch(sc_id, [model_input])[0]
                    if case_flags != 0:
                        model.set_flags(0)
                    if case_now is not None:
                        model.set_now(1704067261)
                    if m_res["outside"]:
                        model_outside += 1
                        rtxt = m_res["reason"].decode("utf-8", "replace") or "(empty)"
                        model_outside_reasons[rtxt] = model_outside_reasons.get(rtxt, 0) + 1
                    else:
                        model_compared += 1
                        if m_res["value"] != got:
                            model_mismatches.append(
                                {
                                    "index": idx,
                                    "line": case["line"],
                                    "format": fmt,
                                    "actual_format": actual_fmt,
                                    "tmux": format_bytes_field(got),
                                    "model": format_bytes_field(m_res["value"]),
                                }
                            )

            payload = {
                **args.reference,
                "seeds": [],
                "mode": "fixture",
                "tmux_only": args.tmux_only,
                "total": len(cases),
                "checked": checked,
                "matched_memo": matched_memo,
                "contradicted_memo": len(contradictions),
                "unbuildable_count": len(unbuildable),
                "adapted_count": len(adapted_cases),
                "model_compared": model_compared,
                "model_outside": model_outside,
                "model_outside_reasons": dict(sorted(model_outside_reasons.items(), key=lambda kv: (-kv[1], kv[0]))),
                "model_mismatched": len(model_mismatches),
                "contradictions": contradictions,
                "unbuildable": unbuildable,
                "adapted": adapted_cases,
                "model_mismatches": model_mismatches,
            }
            out_path = out_dir / "format-fixture.json"
            out_path.write_text(json.dumps(payload, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")

            for c in contradictions:
                print(
                    f"fixture contradiction #{c['index']} (L{c['line']}): {c['format']} | "
                    f"memo={c['memo']['text']!r} | tmux={c['tmux']['text']!r}"
                )
            for mm in model_mismatches:
                print(
                    f"fixture model mismatch #{mm['index']} (L{mm['line']}): {mm['actual_format']} | "
                    f"tmux={mm['tmux']['text']!r} | model={mm['model']['text']!r}"
                )
            if args.tmux_only:
                print(
                    f"fixture: {len(cases)} derived cases, {checked} checked, "
                    f"{matched_memo} matched, {len(contradictions)} contradicted, "
                    f"{len(unbuildable)} unbuildable (tmux-only)"
                )
            else:
                print(
                    f"fixture: {len(cases)} derived cases, {checked} checked, "
                    f"{model_compared} compared, {len(model_mismatches)} mismatched, "
                    f"{model_outside} outside, {len(contradictions)} contradicted memo"
                )
            return bool(model_mismatches)
        finally:
            if model is not None:
                model.close()
            if ctrl1 is not None:
                try:
                    ctrl1.kill()
                    ctrl1.wait(timeout=3)
                except OSError:
                    pass
            if pty_proc is not None:
                try:
                    pty_proc.kill()
                    pty_proc.wait(timeout=3)
                except OSError:
                    pass
            if mfd is not None:
                try:
                    os.close(mfd)
                except OSError:
                    pass
            try:
                run_tmux("kill-server")
            except (OSError, subprocess.TimeoutExpired):
                pass


def merge_counts(dst, src):
    for k, v in src.items():
        dst[k] = dst.get(k, 0) + v


def run_random_mode(args, out_dir):
    known_rules = load_known_rules(args.skip_known)
    specs = [generate_state_spec(i, args.seed + i) for i in range(args.random)]
    workers = max(1, min(args.jobs, len(specs)))
    chunks = [specs[i::workers] for i in range(workers)]
    if workers == 1:
        parts = [run_state_worker((args.tmux, args.model, args.tmux_only, args.formats, chunks[0], 0, known_rules))]
    else:
        with concurrent.futures.ProcessPoolExecutor(workers) as pool:
            work = [
                (args.tmux, args.model, args.tmux_only, args.formats, chunk, idx, known_rules)
                for idx, chunk in enumerate(chunks)
            ]
            parts = list(pool.map(run_state_worker, work))

    total_states = 0
    total_contexts = 0
    formats_total = 0
    compared = 0
    matched = 0
    known_skipped = 0
    known_skipped_by_rule = {}
    outside = 0
    outside_reasons = {}
    errors = 0
    error_samples = []
    categories = {}
    modifier_hits = {}
    mismatches = []
    server_gone = []
    state_metas = []

    for part in parts:
        total_states += part["states"]
        total_contexts += part["contexts"]
        formats_total += part["formats_total"]
        compared += part["compared"]
        matched += part["matched"]
        known_skipped += part["known_skipped"]
        merge_counts(known_skipped_by_rule, part["known_skipped_by_rule"])
        outside += part["outside"]
        merge_counts(outside_reasons, part["outside_reasons"])
        errors += part["errors"]
        error_samples.extend(part["error_samples"])
        merge_counts(categories, part["categories"])
        merge_counts(modifier_hits, part["modifier_hits"])
        mismatches.extend(part["mismatches"])
        server_gone.extend(part["server_gone"])
        state_metas.extend(part["state_metas"])

    mismatches.sort(key=lambda r: (r["state_index"], r["context"]["target"]))
    server_gone.sort(key=lambda r: (r["state_index"], r["context"]["target"]))

    state_stats = {
        "sessions_total": sum(m["sessions"] for m in state_metas),
        "windows_total": sum(m["windows"] for m in state_metas),
        "panes_total": sum(m["panes"] for m in state_metas),
        "floating_panes_total": sum(m["floating_panes"] for m in state_metas),
        "clients_total": sum(m["clients"] for m in state_metas),
    }

    payload = {
        **args.reference,
        "seeds": [args.seed],
        "mode": "random",
        "tmux_only": args.tmux_only,
        "seed": args.seed,
        "skip_known": args.skip_known,
        "states": total_states,
        "formats_per_context": args.formats,
        "contexts_total": total_contexts,
        "formats_total": formats_total,
        "compared": compared,
        "matched": matched,
        "mismatched": len(mismatches),
        "known_skipped": known_skipped,
        "known_skipped_by_rule": dict(sorted(known_skipped_by_rule.items(), key=lambda kv: (-kv[1], kv[0]))),
        "outside": outside,
        "outside_reasons": dict(sorted(outside_reasons.items(), key=lambda kv: (-kv[1], kv[0]))),
        "errors": errors,
        "error_samples": error_samples[:20],
        "server_gone_count": len(server_gone),
        "categories": dict(sorted(categories.items())),
        "modifier_hits": dict(sorted(modifier_hits.items())),
        "state_stats": state_stats,
        "mismatches": mismatches,
        "server_gone": server_gone,
    }
    out_path = out_dir / "format-random.json"
    out_path.write_text(json.dumps(payload, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")

    if args.tmux_only:
        print(
            f"random: {total_states} states, {total_contexts} contexts, {formats_total} formats expanded, "
            f"{errors} errors, {len(server_gone)} ended the tmux server (tmux-only)"
        )
    else:
        skip_note = f", {known_skipped} known-skipped" if known_skipped else ""
        print(
            f"random: {total_states} states, {compared} formats compared, {len(mismatches)} mismatched"
            f"{skip_note}, {outside} outside, {len(server_gone)} ended the tmux server"
        )
    return bool(mismatches)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("--model", default=str(REPO / ".lake/build/bin/tmuxspec-format"))
    parser.add_argument("--tmux-only", action="store_true")
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--formats", type=int, default=200)
    parser.add_argument("--fixture", action="store_true")
    parser.add_argument("--skip-known", default=None)
    parser.add_argument("--jobs", type=int, default=min(2, os.cpu_count() or 2))
    parser.add_argument("--out", default=str(REPO / "compat/results"))
    args = parser.parse_args()

    if not args.random and not args.fixture:
        parser.error("specify --random N and/or --fixture")
    args.tmux, args.reference = check_reference(args.tmux)
    if not args.tmux_only and not Path(args.model).is_file():
        sys.exit(f"model executable not found: {args.model}")

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    failed = False

    if args.fixture:
        failed = run_fixture_mode(args, out_dir) or failed
    if args.random:
        failed = run_random_mode(args, out_dir) or failed

    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
