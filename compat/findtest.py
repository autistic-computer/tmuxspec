#!/usr/bin/env python3
import argparse
import concurrent.futures
import json
import os
import random
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import find_observe
from reference import check_reference

INT_MAX = 2147483647
UINT_MAX = 4294967295

CMD_FIND_PREFER_UNATTACHED = 1
CMD_FIND_QUIET = 2
CMD_FIND_WINDOW_INDEX = 4
CMD_FIND_DEFAULT_MARKED = 8
CMD_FIND_EXACT_SESSION = 16
CMD_FIND_EXACT_WINDOW = 32
CMD_FIND_CANFAIL = 64

SKIP_SERVER_ENDING = {b"@", b"{active}", b"{current}"}

ORACLE_CLASS_TOKENS = (
    b"[:alpha:]",
    b"[:lower:]",
    b"[:upper:]",
    b"[:punct:]",
    b"[:combining:]",
    b"[:alnum:]",
    b"[:graph:]",
    b"[:print:]",
)

NON_ORACLE_CLASSES = (
    b"digit",
    b"xdigit",
    b"blank",
    b"space",
    b"cntrl",
)

ALL_CLASSES = (
    b"alnum",
    b"alpha",
    b"blank",
    b"cntrl",
    b"digit",
    b"graph",
    b"lower",
    b"print",
    b"punct",
    b"space",
    b"upper",
    b"xdigit",
    b"combining",
)

PREFIX_FAMILIES = (
    ("work", "work2", "worker", "work-log", "work_a"),
    ("alpha", "alphabet", "alp", "alpha1", "alpha-2"),
    ("ed", "edit", "editor", "edit2", "ed-log"),
    ("tab", "table", "tab1", "tab2", "tabs"),
    ("dev", "dev1", "dev2", "devops", "de"),
    ("s", "s0", "s1", "s2", "srv"),
)

GLOB_NAMES = (
    "w*k",
    "w?rk",
    "ed*r",
    "g*lob",
    "glob",
    "a[b]c",
    "[!a]x",
    "f*",
    "*x",
    "a?b",
    "a\\b",
    "[a-z]1",
)

DIGIT_NAMES = ("0", "1", "2", "3", "5", "8", "10", "00", "42")

SIGIL_NAMES = (
    "$0",
    "$99",
    "$foo",
    "@0",
    "@9",
    "@bar",
    "%0",
    "%9",
    "%baz",
    "=eq",
    "=work",
    "=",
    "+0",
    "+1",
    "+foo",
    "-0",
    "-1",
    "-bar",
    "!",
    "!win",
    "^",
    "^top",
    "~",
    "~mark",
    "{last}",
    "{next}",
    "{previous}",
    "{start}",
    "{end}",
    "{top}",
    "{up-of}",
    "{marked}",
    "{active}",
    "{current}",
    "{mouse}",
    "{foo}",
)

PUNCT_SPACE_NAMES = (
    "a b",
    "my win",
    " lead",
    "trail ",
    "a:b",
    "work:0",
    ":colon",
    "a.b",
    "0.1",
    ".dot",
    "a:b.c",
    "x.y:z",
)

NON_ASCII_NAMES = (
    "café",
    "naïve",
    "β",
    "αβ",
    "über",
    "日本",
    "π1",
    "π2",
    "é",
    "é1",
)

POSITION_WORDS = (
    "top",
    "bottom",
    "left",
    "right",
    "top-left",
    "top-right",
    "bottom-left",
    "bottom-right",
)

DIRECTION_WORDS = (
    "{up-of}",
    "{down-of}",
    "{left-of}",
    "{right-of}",
)

WINDOW_SIZES = (
    (80, 24),
    (84, 25),
    (90, 28),
    (96, 30),
    (81, 24),
)

BORDER_STATUSES = (
    ("off", 40),
    ("top", 30),
    ("bottom", 30),
)

TARGET_CATEGORIES = (
    ("empty_and_special", 10),
    ("ids", 12),
    ("names_and_patterns", 16),
    ("exact_eq", 10),
    ("indexes", 10),
    ("offsets", 10),
    ("special_tokens", 8),
    ("positions_and_dirs", 10),
    ("compound_and_extra_sep", 7),
    ("mutations", 7),
)

TRICKY_TARGET_BYTES = (
    b":",
    b".",
    b"=",
    b"$",
    b"@",
    b"%",
    b"*",
    b"?",
    b"[",
    b"]",
    b"!",
    b"^",
    b"~",
    b"{",
    b"}",
    b"+",
    b"-",
    b"\\",
    b";",
    b" ",
    b"\t",
    b"\n",
    b"\r",
    b'"',
    b"'",
    b"\x01",
    b"\x07",
    b"\x7f",
    b"\x80",
    b"\xc3",
    b"\xa9",
    b"\xfe",
    b"\xff",
)

FNMATCH_CATEGORIES = (
    ("empty_literal_slash_dot", 10),
    ("wildcards", 11),
    ("escapes", 10),
    ("bracket_basic_ranges", 13),
    ("unterminated_brackets", 9),
    ("char_classes", 13),
    ("equiv_and_collsym", 10),
    ("wide_ranges_fallthrough", 11),
    ("invalid_utf8_rfc2279", 7),
    ("mutations", 6),
)

FNMATCH_TRICKY_BYTES = (
    b"*",
    b"?",
    b"[",
    b"]",
    b"!",
    b"^",
    b"-",
    b"\\",
    b":",
    b"=",
    b".",
    b"/",
    b"a",
    b"b",
    b"z",
    b"A",
    b"0",
    b" ",
    b"\t",
    b"\x01",
    b"\x7f",
    b"\x80",
    b"\xc3",
    b"\xa9",
    b"\xce",
    b"\xb2",
    b"\xfe",
    b"\xff",
)


def encode_hex(data):
    return data.hex() if data else "-"


def decode_hex(token):
    if token == "-":
        return b""
    return bytes.fromhex(token)


def encode_target(target):
    if target is None:
        return "none"
    return encode_hex(target)


def format_bytes_field(data):
    if data is None:
        return {"text": None, "hex": None}
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError:
        text = data.decode("utf-8", "replace")
    return {"text": text, "hex": data.hex()}


def pick_weighted(rng, table):
    total = sum(weight for _, weight in table)
    roll = rng.randrange(total)
    acc = 0
    for name, weight in table:
        acc += weight
        if roll < acc:
            return name
    return table[-1][0]


def decode_glibc_utf8(bs):
    out = []
    i = 0
    n = len(bs)
    while i < n:
        b0 = bs[i]
        if b0 == 0:
            return None
        if b0 < 0x80:
            out.append(b0)
            i += 1
        elif 0xC2 <= b0 <= 0xDF:
            if i + 1 >= n:
                return None
            b1 = bs[i + 1]
            if (b1 & 0xC0) != 0x80:
                return None
            out.append(((b0 & 0x1F) << 6) | (b1 & 0x3F))
            i += 2
        elif 0xE0 <= b0 <= 0xEF:
            if i + 2 >= n:
                return None
            b1, b2 = bs[i + 1], bs[i + 2]
            if (b1 & 0xC0) != 0x80 or (b2 & 0xC0) != 0x80:
                return None
            cp = ((b0 & 0x0F) << 12) | ((b1 & 0x3F) << 6) | (b2 & 0x3F)
            if cp < 0x800 or (0xD800 <= cp <= 0xDFFF):
                return None
            out.append(cp)
            i += 3
        elif 0xF0 <= b0 <= 0xF7:
            if i + 3 >= n:
                return None
            b1, b2, b3 = bs[i + 1], bs[i + 2], bs[i + 3]
            if (b1 & 0xC0) != 0x80 or (b2 & 0xC0) != 0x80 or (b3 & 0xC0) != 0x80:
                return None
            cp = (
                ((b0 & 0x07) << 18)
                | ((b1 & 0x3F) << 12)
                | ((b2 & 0x3F) << 6)
                | (b3 & 0x3F)
            )
            if cp < 0x10000:
                return None
            out.append(cp)
            i += 4
        elif 0xF8 <= b0 <= 0xFB:
            if i + 4 >= n:
                return None
            b1, b2, b3, b4 = bs[i + 1], bs[i + 2], bs[i + 3], bs[i + 4]
            if (
                (b1 & 0xC0) != 0x80
                or (b2 & 0xC0) != 0x80
                or (b3 & 0xC0) != 0x80
                or (b4 & 0xC0) != 0x80
            ):
                return None
            cp = (
                ((b0 & 0x03) << 24)
                | ((b1 & 0x3F) << 18)
                | ((b2 & 0x3F) << 12)
                | ((b3 & 0x3F) << 6)
                | (b4 & 0x3F)
            )
            if cp < 0x200000:
                return None
            out.append(cp)
            i += 5
        elif 0xFC <= b0 <= 0xFD:
            if i + 5 >= n:
                return None
            b1, b2, b3, b4, b5 = bs[i + 1], bs[i + 2], bs[i + 3], bs[i + 4], bs[i + 5]
            if (
                (b1 & 0xC0) != 0x80
                or (b2 & 0xC0) != 0x80
                or (b3 & 0xC0) != 0x80
                or (b4 & 0xC0) != 0x80
                or (b5 & 0xC0) != 0x80
            ):
                return None
            cp = (
                ((b0 & 0x01) << 30)
                | ((b1 & 0x3F) << 24)
                | ((b2 & 0x3F) << 18)
                | ((b3 & 0x3F) << 12)
                | ((b4 & 0x3F) << 6)
                | (b5 & 0x3F)
            )
            if cp < 0x4000000:
                return None
            out.append(cp)
            i += 6
        else:
            return None
    return out


def is_safe_fnmatch_pair(pat, name):
    if b"\x00" in pat or b"\x00" in name:
        return False
    wp = decode_glibc_utf8(pat)
    ws = decode_glibc_utf8(name)
    if wp is not None and ws is not None:
        if any(cp >= 0x100 for cp in ws) and pat.endswith(b"-") and b"[" in pat:
            return False
        if any(cp >= 0x80 for cp in ws) and any(tok in pat for tok in ORACLE_CLASS_TOKENS):
            return False
    return True


def strip_nul(bs):
    return bytes(b for b in bs if b != 0)


def draw_name(rng, family, allow_empty=True):
    kind = pick_weighted(
        rng,
        (
            ("prefix", 24),
            ("glob", 14),
            ("digit", 12),
            ("sigil", 18),
            ("punct_space", 12),
            ("non_ascii", 12),
            ("pos", 5),
            ("empty", 3 if allow_empty else 0),
        ),
    )
    if kind == "prefix":
        return rng.choice(family)
    if kind == "glob":
        return rng.choice(GLOB_NAMES)
    if kind == "digit":
        return rng.choice(DIGIT_NAMES)
    if kind == "sigil":
        return rng.choice(SIGIL_NAMES)
    if kind == "punct_space":
        return rng.choice(PUNCT_SPACE_NAMES)
    if kind == "non_ascii":
        return rng.choice(NON_ASCII_NAMES)
    if kind == "pos":
        w = rng.choice(POSITION_WORDS[:4])
        return w.upper() if rng.random() < 0.3 else w
    return ""


def stored_key(name):
    return name.replace("\\", "\\\\")


def generate_state_spec(state_index, seed):
    rng = random.Random(seed)
    num_sessions = pick_weighted(rng, ((1, 15), (2, 30), (3, 35), (4, 20)))
    family = rng.choice(PREFIX_FAMILIES)
    wsx, wsy = rng.choice(WINDOW_SIZES)

    setup = []
    used_session_keys = set()
    session_names = []
    for s_idx in range(num_sessions):
        if s_idx == 0 and rng.random() < 0.55:
            cand = family[0]
        elif s_idx == 1 and rng.random() < 0.60:
            cand = family[1]
        else:
            cand = None
            for _ in range(40):
                trial = draw_name(rng, family, allow_empty=(s_idx > 0))
                if stored_key(trial) not in used_session_keys:
                    cand = trial
                    break
            if cand is None:
                cand = f"sess{s_idx}"
        while stored_key(cand) in used_session_keys:
            cand = f"s{s_idx}_{rng.randrange(1000)}"
        used_session_keys.add(stored_key(cand))
        session_names.append(cand)

    next_wid = 0
    next_pid = 0
    sessions_info = []
    windows_info = {}

    for sid in range(num_sessions):
        w_count = rng.randint(1, 5)
        w_family = rng.choice(PREFIX_FAMILIES)
        idx_pool = list(range(0, 14)) + [16, 20, 30]
        chosen_idxs = sorted(rng.sample(idx_pool, w_count))
        if rng.random() < 0.5 and 0 not in chosen_idxs:
            chosen_idxs[0] = 0
        rng.shuffle(chosen_idxs)
        w_names = []
        for wi in range(w_count):
            if wi == 0 and rng.random() < 0.4:
                nm = w_family[0]
            elif wi == 1 and rng.random() < 0.45:
                nm = w_family[1]
            elif wi >= 1 and rng.random() < 0.25:
                nm = rng.choice(w_names)
            elif rng.random() < 0.12 and session_names:
                nm = rng.choice(session_names)
            else:
                nm = draw_name(rng, w_family, allow_empty=True)
            w_names.append(nm)
        if w_count >= 2 and len(set(w_names)) == w_count and rng.random() < 0.45:
            w_names[-1] = w_names[0]

        idx0 = chosen_idxs[0]
        setup.append([
            "new-session",
            "-d",
            "-s",
            session_names[sid],
            "-n",
            w_names[0],
            "-x",
            str(wsx),
            "-y",
            str(wsy),
        ])
        wid0 = next_wid
        pid0 = next_pid
        next_wid += 1
        next_pid += 1
        if idx0 != 0:
            setup.append(["move-window", "-d", "-s", f"${sid}:0", "-t", f"${sid}:{idx0}"])
        winlinks = {idx0: wid0}
        windows_info[wid0] = {
            "id": wid0,
            "name": w_names[0],
            "owner_ref": f"${sid}:{idx0}",
            "panes": [pid0],
            "cells": {pid0: [wsx, wsy]},
        }
        for wi in range(1, w_count):
            widx = chosen_idxs[wi]
            setup.append(["new-window", "-d", "-t", f"${sid}:{widx}", "-n", w_names[wi]])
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
                "cells": {pid: [wsx, wsy]},
            }
        sessions_info.append({
            "id": sid,
            "name": session_names[sid],
            "winlinks": winlinks,
            "initial_idx": idx0,
        })

    linked_across = False
    if num_sessions >= 2 and rng.random() < 0.80:
        dst_cands = [i for i in range(num_sessions) if len(sessions_info[i]["winlinks"]) < 5]
        if dst_cands:
            s_dst = rng.choice(dst_cands)
            other_sids = [i for i in range(num_sessions) if i != s_dst]
            s_src = rng.choice(other_sids)
            src_idx = rng.choice(list(sessions_info[s_src]["winlinks"].keys()))
            src_wid = sessions_info[s_src]["winlinks"][src_idx]
            free_dst = [i for i in range(0, 20) if i not in sessions_info[s_dst]["winlinks"]]
            if free_dst:
                dst_idx = rng.choice(free_dst)
                setup.append(["link-window", "-d", "-s", f"${s_src}:{src_idx}", "-t", f"${s_dst}:{dst_idx}"])
                sessions_info[s_dst]["winlinks"][dst_idx] = src_wid
                linked_across = True

    linked_twice_same = False
    if rng.random() < 0.70:
        same_cands = [i for i in range(num_sessions) if len(sessions_info[i]["winlinks"]) < 5]
        if same_cands:
            s_same = rng.choice(same_cands)
            src_idx = rng.choice(list(sessions_info[s_same]["winlinks"].keys()))
            src_wid = sessions_info[s_same]["winlinks"][src_idx]
            free_same = [i for i in range(0, 20) if i not in sessions_info[s_same]["winlinks"]]
            if free_same:
                dst_idx = rng.choice(free_same)
                setup.append(["link-window", "-d", "-s", f"${s_same}:{src_idx}", "-t", f"${s_same}:{dst_idx}"])
                sessions_info[s_same]["winlinks"][dst_idx] = src_wid
                linked_twice_same = True

    for sinfo in sessions_info:
        bidx = rng.choice((0, 0, 1, 2, 3, 5, 10))
        if bidx != 0:
            setup.append(["set-option", "-t", f"${sinfo['id']}", "base-index", str(bidx)])
        sinfo["base_index"] = bidx

    zorder = {}
    status_counts = {"off": 0, "top": 0, "bottom": 0}
    for wid, winfo in windows_info.items():
        pbase = rng.choice((0, 0, 1, 2, 3, 5))
        if pbase != 0:
            setup.append(["set-window-option", "-t", winfo["owner_ref"], "pane-base-index", str(pbase)])
        status = pick_weighted(rng, BORDER_STATUSES)
        status_counts[status] += 1
        if status != "off":
            setup.append(["set-window-option", "-t", winfo["owner_ref"], "pane-border-status", status])
        winfo["pane_base_index"] = pbase
        winfo["status"] = status

        target_panes = pick_weighted(rng, ((1, 15), (2, 25), (3, 25), (4, 20), (5, 15)))
        for _ in range(target_panes - 1):
            splittable = []
            for pid, (csx, csy) in winfo["cells"].items():
                dirs = []
                if csx >= 5:
                    dirs.append("-h")
                if csy >= 6:
                    dirs.append("-v")
                if dirs:
                    splittable.append((pid, dirs))
            if not splittable:
                break
            pick_pid, dirs = rng.choice(splittable)
            flag = rng.choice(dirs)
            before = rng.random() < 0.30
            cmd = ["split-window", "-d", flag]
            if before:
                cmd.append("-b")
            cmd.extend(["-t", f"%{pick_pid}"])
            setup.append(cmd)
            csx, csy = winfo["cells"][pick_pid]
            if flag == "-h":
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
        zorder[f"@{wid}"] = [f"%{p}" for p in winfo["panes"]]

    next_active_point = 0
    active_points = {}
    win_ids_order = list(windows_info.keys())
    rng.shuffle(win_ids_order)
    for wid in win_ids_order:
        pids = windows_info[wid]["panes"]
        if len(pids) == 1:
            active_points[f"%{pids[0]}"] = 0
            continue
        order = list(pids)
        rng.shuffle(order)
        cur_active = pids[0]
        if order[0] == cur_active:
            setup.append(["select-pane", "-t", f"%{order[1]}"])
            active_points[f"%{order[1]}"] = next_active_point
            next_active_point += 1
            cur_active = order[1]
        for pid in order:
            setup.append(["select-pane", "-t", f"%{pid}"])
            active_points[f"%{pid}"] = next_active_point
            next_active_point += 1
            cur_active = pid

    for sinfo in sessions_info:
        widxs = list(sinfo["winlinks"].keys())
        if len(widxs) >= 2 and rng.random() < 0.82:
            seq_len = rng.randint(2, len(widxs))
            seq = rng.sample(widxs, seq_len)
            for idx in seq:
                setup.append(["select-window", "-t", f"${sinfo['id']}:{idx}"])

    marked = False
    if rng.random() < 0.72:
        all_links = [
            (sinfo["id"], widx, wid)
            for sinfo in sessions_info
            for widx, wid in sinfo["winlinks"].items()
        ]
        wid_ref_counts = {}
        for _, _, wid in all_links:
            wid_ref_counts[wid] = wid_ref_counts.get(wid, 0) + 1
        shared_links = [entry for entry in all_links if wid_ref_counts[entry[2]] > 1]
        if shared_links and rng.random() < 0.45:
            m_sid, m_widx, m_wid = rng.choice(shared_links)
        else:
            m_sid, m_widx, m_wid = rng.choice(all_links)
        m_pid = rng.choice(windows_info[m_wid]["panes"])
        setup.append(["select-pane", "-m", "-t", f"${m_sid}:{m_widx}.%{m_pid}"])
        marked = True

    attach_sid = rng.randrange(num_sessions)
    return {
        "index": state_index,
        "seed": seed,
        "setup": setup,
        "current": f"${attach_sid}",
        "active_points": active_points,
        "zorder": zorder,
        "meta": {
            "sessions": num_sessions,
            "windows_unique": len(windows_info),
            "winlinks": sum(len(s["winlinks"]) for s in sessions_info),
            "panes": sum(len(w["panes"]) for w in windows_info.values()),
            "linked_across": linked_across,
            "linked_twice_same": linked_twice_same,
            "marked": marked,
            "border_statuses": status_counts,
        },
    }


def state_has_non_ascii_names(state):
    for s in state["sessions"]:
        if any(b >= 0x80 for b in s["name"].encode("utf-8")):
            return True
        for w in s["windows"]:
            if any(b >= 0x80 for b in w["name"].encode("utf-8")):
                return True
    return False


def state_has_wide_gt_ff_names(state):
    for s in state["sessions"]:
        if any(ord(ch) >= 0x100 for ch in s["name"]):
            return True
        for w in s["windows"]:
            if any(ord(ch) >= 0x100 for ch in w["name"]):
                return True
    return False


def has_huge_offset_piece(raw):
    if not raw:
        return False
    ci = raw.find(b":")
    if ci != -1:
        after = raw[ci + 1:]
        pi = after.find(b".")
        pieces = (after[:pi], after[pi + 1:]) if pi != -1 else (after,)
    else:
        pi = raw.find(b".")
        pieces = (raw[:pi], raw[pi + 1:]) if pi != -1 else (raw,)
    for piece in pieces:
        if piece.startswith(b"="):
            piece = piece[1:]
        if len(piece) > 1 and piece[0] in (ord("+"), ord("-")):
            rest = piece[1:].lstrip(b" \t\n\r\x0b\x0c")
            if rest.startswith(b"+"):
                rest = rest[1:]
            if rest and all(ord("0") <= b <= ord("9") for b in rest):
                val = int(rest)
                if 10000 < val <= INT_MAX:
                    return True
    return False


def sanitize_target_for_state(target, has_non_ascii, has_gt_ff):
    if target is None:
        return None
    raw = strip_nul(target)
    if has_non_ascii and any(tok in raw for tok in ORACLE_CLASS_TOKENS):
        for tok in ORACLE_CLASS_TOKENS:
            raw = raw.replace(tok, b"[:digit:]")
    if has_gt_ff and raw.endswith(b"-") and b"[" in raw:
        raw = raw + b"a"
    if has_huge_offset_piece(raw):
        raw = raw + b"9999999999"
    return raw


def make_glob_from_name(rng, name_bytes):
    if not name_bytes:
        return rng.choice((b"*", b"?", b""))
    style = rng.randrange(7)
    if style == 0:
        cut = rng.randint(1, len(name_bytes))
        return name_bytes[:cut] + b"*"
    if style == 1:
        cut = rng.randint(0, len(name_bytes) - 1)
        return b"*" + name_bytes[cut:]
    if style == 2:
        pos = rng.randrange(len(name_bytes))
        return name_bytes[:pos] + b"?" + name_bytes[pos + 1:]
    if style == 3:
        pos = rng.randrange(len(name_bytes))
        ch = name_bytes[pos:pos + 1]
        if ch in (b"]", b"-", b"\\") or ch[0] >= 0x80:
            return name_bytes[:pos] + b"*" + name_bytes[pos + 1:]
        return name_bytes[:pos] + b"[" + ch + b"]" + name_bytes[pos + 1:]
    if style == 4:
        pos = rng.randrange(len(name_bytes))
        ch = name_bytes[pos:pos + 1]
        if ch in (b"]", b"-", b"\\") or ch[0] >= 0x80:
            return b"*" + name_bytes
        return name_bytes[:pos] + b"[!" + ch + b"]" + name_bytes[pos + 1:]
    if style == 5:
        out = bytearray()
        for b in name_bytes:
            if b in (ord("*"), ord("?"), ord("["), ord("\\")):
                out.append(ord("\\"))
            out.append(b)
        return bytes(out)
    return rng.choice((b"*", b"?", b"??", b"[0-9]*", b"[[:digit:]]*", b"[a-z]*"))


def mutate_target_bytes(rng, base):
    if base is None:
        base = b"work:0.0"
    buf = bytearray(base)
    ops = rng.randint(1, 3)
    for _ in range(ops):
        op = rng.randrange(5)
        if op == 0 or not buf:
            pos = rng.randint(0, len(buf))
            byte = rng.choice(TRICKY_TARGET_BYTES)[0] if rng.random() < 0.75 else rng.randint(1, 255)
            buf.insert(pos, byte)
        elif op == 1 and buf:
            pos = rng.randrange(len(buf))
            del buf[pos]
        elif op == 2 and buf:
            pos = rng.randrange(len(buf))
            byte = rng.choice(TRICKY_TARGET_BYTES)[0] if rng.random() < 0.75 else rng.randint(1, 255)
            buf[pos] = byte
        elif op == 3 and buf:
            pos = rng.randrange(len(buf))
            buf.insert(pos, buf[pos])
        else:
            cut = rng.randint(0, len(buf))
            buf = buf[:cut]
    return bytes(buf[:96])


def gen_target_for_state(rng, state, category):
    sessions = state["sessions"]
    all_sids = [s["id"].encode("ascii") for s in sessions]
    all_snames = [s["name"].encode("utf-8") for s in sessions]
    all_winlinks = [(s, w) for s in sessions for w in s["windows"]]
    all_wids = list(dict.fromkeys(w["id"].encode("ascii") for _, w in all_winlinks))
    all_wnames = [w["name"].encode("utf-8") for _, w in all_winlinks]
    all_pids = list(dict.fromkeys(p["id"].encode("ascii") for _, w in all_winlinks for p in w["panes"]))
    client_names = [c["name"].encode("utf-8") for c in state["clients"]]

    def pick_sess_tok():
        r = rng.random()
        if r < 0.45:
            return rng.choice(all_snames)
        if r < 0.80:
            return rng.choice(all_sids)
        if client_names and r < 0.90:
            return rng.choice(client_names)
        return b"nosuch"

    def pick_win_tok(sess=None):
        ws = sess["windows"] if sess is not None else [w for _, w in all_winlinks]
        w = rng.choice(ws)
        r = rng.random()
        if r < 0.35:
            return str(w["index"]).encode("ascii")
        if r < 0.65:
            return w["name"].encode("utf-8")
        if r < 0.85:
            return w["id"].encode("ascii")
        return rng.choice((b"!", b"^", b"$", b"+", b"-", b"{last}", b"99"))

    def pick_pane_tok(win=None):
        ps = win["panes"] if win is not None else [p for _, w in all_winlinks for p in w["panes"]]
        p = rng.choice(ps)
        r = rng.random()
        if r < 0.35:
            return str(p["index"]).encode("ascii")
        if r < 0.65:
            return p["id"].encode("ascii")
        if r < 0.80:
            return rng.choice((b"!", b"+", b"-", b"{last}", b"{next}", b"{previous}", b"99"))
        return rng.choice(
            [w.encode("ascii") for w in POSITION_WORDS]
            + [d.encode("ascii") for d in DIRECTION_WORDS]
        )

    if category == "empty_and_special":
        return rng.choice((
            None,
            b"",
            b":",
            b".",
            b":.",
            b"@",
            b"{active}",
            b"{current}",
            b"~",
            b"{marked}",
            b"=",
            b"{mouse}",
            b"~:",
            b":~",
            b".~",
            b"~extra",
            b"{marked}:0",
            b"=:",
            b":=",
            b"=:=",
            b"=.0",
            b"=.1",
            b"{mouse}:0",
            b"@:",
            b":@",
            b".@",
            b"{ACTIVE}",
            b"{CURRENT}",
            b"{MARKED}",
            b"{MOUSE}",
        ))

    if category == "ids":
        mode = rng.randrange(10)
        if mode == 0:
            return rng.choice(all_sids)
        if mode == 1:
            return rng.choice(all_wids)
        if mode == 2:
            return rng.choice(all_pids)
        if mode == 3:
            sig = rng.choice((b"$", b"@", b"%"))
            num = rng.choice((b"00", b"0", b" 0", b"+0", b"-0", b" 1", b"+01", b"99", b"999", b"4294967295", b"4294967296", b"-1", b"", b"abc", b"0 ", b"0x1", b"1a"))
            return sig + num
        if mode == 4:
            s = rng.choice(sessions)
            wid = rng.choice(all_wids)
            return s["id"].encode("ascii") + b":" + wid
        if mode == 5:
            s = rng.choice(sessions)
            pid = rng.choice(all_pids)
            return s["id"].encode("ascii") + b":." + pid
        if mode == 6:
            s, w = rng.choice(all_winlinks)
            pid = rng.choice(all_pids)
            return s["id"].encode("ascii") + b":" + str(w["index"]).encode("ascii") + b"." + pid
        if mode == 7:
            return b":" + rng.choice(all_wids)
        if mode == 8:
            return b"." + rng.choice(all_pids)
        return rng.choice(all_wids) + b"." + rng.choice(all_pids)

    if category == "names_and_patterns":
        mode = rng.randrange(10)
        if mode == 0:
            return rng.choice(all_snames)
        if mode == 1:
            return rng.choice(all_wnames)
        if mode == 2:
            nm = rng.choice(all_snames + all_wnames)
            if len(nm) > 1:
                return nm[: rng.randint(1, len(nm) - 1)]
            return nm
        if mode == 3:
            nm = rng.choice(all_snames + all_wnames)
            return make_glob_from_name(rng, nm)
        if mode == 4:
            s = rng.choice(sessions)
            w = rng.choice(s["windows"])
            wn = w["name"].encode("utf-8")
            part = wn if rng.random() < 0.4 else (wn[: max(1, len(wn) // 2)] if rng.random() < 0.5 else make_glob_from_name(rng, wn))
            return s["name"].encode("utf-8") + b":" + part
        if mode == 5:
            w = rng.choice(all_wnames)
            part = make_glob_from_name(rng, w) if rng.random() < 0.5 else w
            return b":" + part
        if mode == 6:
            if client_names:
                cn = rng.choice(client_names)
                return rng.choice((cn, cn + b":", cn + b"::", b"=" + cn, b"=" + cn + b":"))
            return b"client-0"
        if mode == 7:
            nm = rng.choice(all_snames + all_wnames)
            if nm:
                return rng.choice((nm + b"x", b"x" + nm, nm.swapcase(), nm[:-1] + b"Z"))
            return b"nope"
        if mode == 8:
            return rng.choice((b"nope", b"no_such", b"*", b"?", b"??", b"a*", b"*2", b"[a-z]*"))
        s = rng.choice(sessions)
        return make_glob_from_name(rng, s["name"].encode("utf-8")) + b":"

    if category == "exact_eq":
        s = rng.choice(sessions)
        w = rng.choice(s["windows"])
        sn = s["name"].encode("utf-8")
        wn = w["name"].encode("utf-8")
        spref = sn[: max(1, len(sn) - 1)] if sn else b"x"
        wpref = wn[: max(1, len(wn) - 1)] if wn else b"x"
        choices = (
            b"=" + sn,
            b"=" + sn + b":",
            b"=" + spref,
            b"=" + spref + b":",
            b"=" + make_glob_from_name(rng, sn),
            b"=" + make_glob_from_name(rng, sn) + b":",
            b"=" + wn,
            b":=" + wn,
            sn + b":=" + wn,
            b"=" + wpref,
            b":=" + wpref,
            sn + b":=" + make_glob_from_name(rng, wn),
            b"=" + sn + b":=" + wn,
            b"=" + sn + b":=" + wn + b"." + str(rng.choice(w["panes"])["index"]).encode("ascii"),
            b"==" + sn + b":",
            sn + b":==" + wn,
            b"=" + s["id"].encode("ascii") + b":",
            b"=" + w["id"].encode("ascii"),
            sn + b":=" + w["id"].encode("ascii"),
            b"=" + str(w["index"]).encode("ascii"),
            sn + b":=" + str(w["index"]).encode("ascii"),
            b"=!",
            sn + b":=!",
            b"=+",
            sn + b":=+",
            b"=+0",
            sn + b":={last}",
            b"=" + str(rng.choice(w["panes"])["index"]).encode("ascii"),
            sn + b":" + str(w["index"]).encode("ascii") + b".=0",
        )
        return rng.choice(choices)

    if category == "indexes":
        s = rng.choice(sessions)
        w = rng.choice(s["windows"])
        p = rng.choice(w["panes"])
        used_w = {win["index"] for win in s["windows"]}
        free_w = next((i for i in range(0, 40) if i not in used_w), 99)
        bidx = s["base_index"]
        pbase = w["pane_base_index"]
        edge_num = rng.choice((
            b"0",
            b"00",
            b" 0",
            b"+0",
            b"-0",
            b" 1",
            b"1 ",
            b"-1",
            b"2147483647",
            b"2147483648",
            b"4294967295",
            b"0x1",
            str(free_w).encode("ascii"),
            str(bidx).encode("ascii"),
            str(max(0, bidx - 1)).encode("ascii"),
            str(pbase).encode("ascii"),
            str(max(0, pbase - 1)).encode("ascii"),
            str(pbase + len(w["panes"])).encode("ascii"),
        ))
        mode = rng.randrange(9)
        if mode == 0:
            return str(w["index"]).encode("ascii")
        if mode == 1:
            return str(p["index"]).encode("ascii")
        if mode == 2:
            return edge_num
        if mode == 3:
            return s["id"].encode("ascii") + b":" + edge_num
        if mode == 4:
            return b":" + edge_num
        if mode == 5:
            return b"." + edge_num
        if mode == 6:
            return str(w["index"]).encode("ascii") + b"."
        if mode == 7:
            return str(w["index"]).encode("ascii") + b"." + str(p["index"]).encode("ascii")
        return s["id"].encode("ascii") + b":" + str(w["index"]).encode("ascii") + b"." + edge_num

    if category == "offsets":
        s = rng.choice(sessions)
        w = rng.choice(s["windows"])
        off = rng.choice((
            b"+",
            b"-",
            b"+1",
            b"-1",
            b"+2",
            b"-2",
            b"+3",
            b"-3",
            b"+5",
            b"-5",
            b"+10",
            b"-10",
            b"+100",
            b"-100",
            b"+0",
            b"-0",
            b"++1",
            b"++2",
            b"-+2",
            b"+-2",
            b"--2",
            b"+ 1",
            b"- 1",
            b"+1000",
            b"-1000",
            b"+2147483648",
            b"-2147483648",
            b"+foo",
            b"-bar",
        ))
        mode = rng.randrange(7)
        if mode == 0:
            return off
        if mode == 1:
            return b":" + off
        if mode == 2:
            return s["id"].encode("ascii") + b":" + off
        if mode == 3:
            return b"." + off
        if mode == 4:
            return s["id"].encode("ascii") + b":." + off
        if mode == 5:
            return s["id"].encode("ascii") + b":" + str(w["index"]).encode("ascii") + b"." + off
        return off + b".0"

    if category == "special_tokens":
        s = rng.choice(sessions)
        w = rng.choice(s["windows"])
        tok = rng.choice((b"!", b"^", b"$", b"{last}", b"{next}", b"{previous}", b"{start}", b"{end}"))
        mode = rng.randrange(8)
        if mode == 0:
            return tok
        if mode == 1:
            return b":" + tok
        if mode == 2:
            return b"." + tok
        if mode == 3:
            return s["id"].encode("ascii") + b":" + tok
        if mode == 4:
            return s["id"].encode("ascii") + b":." + tok
        if mode == 5:
            return s["id"].encode("ascii") + b":" + str(w["index"]).encode("ascii") + b"." + tok
        if mode == 6:
            return b":" + tok + b"."
        return tok + b"." + tok

    if category == "positions_and_dirs":
        s, w = rng.choice(all_winlinks)
        if rng.random() < 0.65:
            base = rng.choice(POSITION_WORDS)
            style = rng.randrange(5)
            if style == 0:
                tok = base.encode("ascii")
            elif style == 1:
                tok = base.upper().encode("ascii")
            elif style == 2:
                tok = "".join(
                    ch.upper() if i % 2 == 0 else ch.lower() for i, ch in enumerate(base)
                ).encode("ascii")
            elif style == 3:
                tok = ("{" + base + "}").encode("ascii")
            else:
                tok = ("{" + base.upper() + "}").encode("ascii")
        else:
            d = rng.choice(DIRECTION_WORDS)
            style = rng.randrange(4)
            if style < 2:
                tok = d.encode("ascii")
            elif style == 2:
                tok = d[1:-1].encode("ascii")
            else:
                tok = d.upper().encode("ascii")
        place = rng.randrange(6)
        if place == 0:
            return tok
        if place == 1:
            return b"." + tok
        if place == 2:
            return s["id"].encode("ascii") + b":." + tok
        if place == 3:
            return s["id"].encode("ascii") + b":" + str(w["index"]).encode("ascii") + b"." + tok
        if place == 4:
            return str(w["index"]).encode("ascii") + b"." + tok
        return b":" + str(w["index"]).encode("ascii") + b"." + tok

    if category == "compound_and_extra_sep":
        s, w = rng.choice(all_winlinks)
        st = pick_sess_tok()
        wt = pick_win_tok(s)
        pt = pick_pane_tok(w)
        choices = (
            st + b":",
            b":" + wt,
            b"." + pt,
            st + b":" + wt,
            st + b":." + pt,
            wt + b"." + pt,
            wt + b".",
            st + b":" + wt + b".",
            st + b":" + wt + b"." + pt,
            st + b":" + wt + b":0",
            st + b":" + wt + b"." + pt + b".0",
            st + b".0:" + wt,
            wt + b"." + pt + b".1",
            b"::",
            b"..",
            b".:",
            b":.:",
            st + b"::" + wt,
            st + b":" + wt + b".." + pt,
            b"a:b:c.d.e",
        )
        return rng.choice(choices)

    base_cat = pick_weighted(rng, TARGET_CATEGORIES[:-1])
    base = gen_target_for_state(rng, state, base_cat)
    return mutate_target_bytes(rng, base)


def generate_targets_for_state(seed, state, count):
    rng = random.Random(seed * 0x9E3779B97F4A7C15 + 1)
    has_non_ascii = state_has_non_ascii_names(state)
    has_gt_ff = state_has_wide_gt_ff_names(state)
    targets = []
    for idx in range(count):
        cat = pick_weighted(rng, TARGET_CATEGORIES)
        raw = gen_target_for_state(rng, state, cat)
        raw = sanitize_target_for_state(raw, has_non_ascii, has_gt_ff)
        do_win_idx = rng.random() < 0.25
        do_def_mark = rng.random() < 0.25
        targets.append({
            "index": idx,
            "category": cat,
            "target": raw,
            "do_window_index": do_win_idx,
            "do_default_marked": do_def_mark,
        })
    return targets


def build_state_index(state):
    session_curw = {}
    session_base_index = {}
    session_indices = {}
    winlink_window = {}
    window_active_pane = {}
    pane_window = {}
    all_panes = []
    seen_panes = set()
    for s in state["sessions"]:
        sid = s["id"]
        session_curw[sid] = s["current_window"]
        session_base_index[sid] = s["base_index"]
        idxs = set()
        for w in s["windows"]:
            widx = w["index"]
            wid = w["id"]
            idxs.add(widx)
            winlink_window[(sid, widx)] = wid
            window_active_pane[wid] = w["active_pane"]
            for p in w["panes"]:
                pid = p["id"]
                pane_window[pid] = wid
                if pid not in seen_panes:
                    seen_panes.add(pid)
                    all_panes.append(pid)
        session_indices[sid] = idxs
    return {
        "session_curw": session_curw,
        "session_base_index": session_base_index,
        "session_indices": session_indices,
        "winlink_window": winlink_window,
        "window_active_pane": window_active_pane,
        "pane_window": pane_window,
        "all_panes": all_panes,
        "client_session": state["current"]["session"] if state["clients"] else None,
        "marked": state["marked"],
        "current_pane": state["current"]["pane"],
    }


def pick_sentinel_winlink(state):
    marked = state["marked"]
    wid_counts = {}
    for s in state["sessions"]:
        for w in s["windows"]:
            wid_counts[w["id"]] = wid_counts.get(w["id"], 0) + 1
    candidates = []
    for s in state["sessions"]:
        for w in s["windows"]:
            if marked is not None and marked["session"] == s["id"] and marked["index"] == w["index"]:
                continue
            candidates.append((wid_counts[w["id"]], s["id"], w["index"], w["id"]))
    if not candidates:
        return None
    candidates.sort(key=lambda item: (item[0], int(item[1][1:]), item[2]))
    _, sid, widx, wid = candidates[0]
    return (f"{sid}:{widx}", wid)


def first_free_index(used_indices, base_index):
    i = base_index
    while True:
        if i not in used_indices:
            return i
        i = 0 if i == INT_MAX else i + 1
        if i == base_index:
            return -1


def apply_display_message_format_defaults(idx_info, s, link, wp):
    wl = link
    if wl is None and s is not None:
        curw = idx_info["session_curw"].get(s)
        if curw is not None:
            wl = (s, curw)
    w = None
    if wl is not None:
        w = idx_info["winlink_window"].get(wl)
        if wp is None and w is not None:
            wp = idx_info["window_active_pane"].get(w)
    if w is None and wp is not None:
        w = idx_info["pane_window"].get(wp)
    return {
        "session": s,
        "window": w,
        "index": wl[1] if wl is not None else None,
        "pane": wp,
    }


def parse_opt_link(tok):
    if tok == "-":
        return None
    s_part, i_part = tok.split(":", 1)
    return (f"${int(s_part)}", int(i_part))


def parse_resolve_response(line):
    if line == "fatal":
        return {"kind": "fatal"}
    parts = line.split(" ")
    if len(parts) == 6 and parts[0] == "found":
        return {
            "kind": "found",
            "s": None if parts[1] == "-" else parts[1],
            "link": parse_opt_link(parts[2]),
            "w": None if parts[3] == "-" else parts[3],
            "p": None if parts[4] == "-" else parts[4],
            "idx": int(parts[5]),
        }
    if len(parts) == 8 and parts[0] == "failed":
        return {
            "kind": "failed",
            "reported": int(parts[1]),
            "message": decode_hex(parts[2]),
            "s": None if parts[3] == "-" else parts[3],
            "link": parse_opt_link(parts[4]),
            "w": None if parts[5] == "-" else parts[5],
            "p": None if parts[6] == "-" else parts[6],
            "idx": int(parts[7]),
        }
    raise RuntimeError(f"bad resolve response: {line!r}")


class FindModel:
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

    def read_stderr_tail(self):
        if self.proc is None or self.proc.stderr is None:
            return ""
        try:
            self.proc.wait(timeout=1)
            return self.proc.stderr.read().strip()[:200]
        except (OSError, subprocess.TimeoutExpired):
            return ""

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
                    err = self.read_stderr_tail()
                    suffix = f" ({err})" if err else ""
                    raise RuntimeError(f"model exited during setup on: {req[:80]}{suffix}")
                resp = out.rstrip("\r\n")
                if resp != "ok":
                    raise RuntimeError(f"unexpected setup response {resp!r} for {req[:80]}")

    def send_state(self, state, active_points, zorder):
        act_list = state["sessions_by_activity"]
        sess_rank = {sid: len(act_list) - i for i, sid in enumerate(act_list)}
        lines = ["reset"]
        for s in state["sessions"]:
            sid_num = int(s["id"][1:])
            rank = sess_rank.get(s["id"], 0)
            name_hex = encode_hex(s["name"].encode("utf-8"))
            lines.append(f"session {sid_num} {name_hex} {s['attached']} {rank} 0")

        unique_windows = {}
        for s in state["sessions"]:
            for w in s["windows"]:
                if w["id"] not in unique_windows:
                    unique_windows[w["id"]] = w

        for wid in sorted(unique_windows.keys(), key=lambda x: int(x[1:])):
            w = unique_windows[wid]
            wid_num = int(wid[1:])
            wname_hex = encode_hex(w["name"].encode("utf-8"))
            lines.append(
                f"window {wid_num} {wname_hex} {w['width']} {w['height']} "
                f"{w['pane_base_index']} {w['pane_border_status']}"
            )
            for p in w["panes"]:
                pid_num = int(p["id"][1:])
                pt = active_points.get(p["id"], 0)
                tty_hex = encode_hex(p["tty"].encode("utf-8"))
                pty = 0 if p["dead"] else 1
                lines.append(
                    f"pane {wid_num} {pid_num} {p['left']} {p['top']} "
                    f"{p['width']} {p['height']} {pt} {tty_hex} {pty}"
                )
            if w["active_pane"] is not None:
                lines.append(f"active {wid_num} {int(w['active_pane'][1:])}")
            pstack = w["pane_stack"] or []
            last_ps = [str(int(pid[1:])) for pid in pstack[1:]]
            lines.append(f"lastp {wid_num}" + (" " + " ".join(last_ps) if last_ps else ""))
            zlist = zorder.get(wid) or [p["id"] for p in w["panes"]]
            znums = [str(int(pid[1:])) for pid in zlist]
            lines.append(f"zorder {wid_num} " + " ".join(znums))

        for s in state["sessions"]:
            sid_num = int(s["id"][1:])
            for w in sorted(s["windows"], key=lambda x: x["index"]):
                wid_num = int(w["id"][1:])
                lines.append(f"link {sid_num} {w['index']} {wid_num}")
            if s["current_window"] is not None:
                lines.append(f"current {sid_num} {s['current_window']}")
            last_ws = [str(idx) for idx in s["window_stack"][1:]]
            lines.append(f"lastw {sid_num}" + (" " + " ".join(last_ws) if last_ws else ""))

        clients = state["clients"]
        for i, c in enumerate(clients):
            cname_hex = encode_hex(c["name"].encode("utf-8"))
            ctty_hex = encode_hex(c["tty"].encode("utf-8"))
            csess = "-" if c["session"] is None else str(int(c["session"][1:]))
            crank = len(clients) - i
            lines.append(f"client {cname_hex} {ctty_hex} {csess} {crank} 0 none")

        marked = state["marked"]
        if marked is not None:
            lines.append(
                f"marked {int(marked['session'][1:])} {marked['index']} {int(marked['pane'][1:])}"
            )
        else:
            lines.append("unmarked")

        lines.append("context 0" if clients else "context -")
        self.send_batch_ok(lines)

    def resolve(self, ptype, flags, target_bytes):
        req = f"resolve {ptype} {flags} {encode_target(target_bytes)}"
        self.proc.stdin.write(req + "\n")
        self.proc.stdin.flush()
        out = self.proc.stdout.readline()
        if not out:
            err = self.read_stderr_tail()
            suffix = f" ({err})" if err else ""
            raise RuntimeError(f"model exited on {req[:80]}{suffix}")
        return parse_resolve_response(out.rstrip("\r\n"))

    def fnmatch_batch(self, pairs):
        results = []
        idx = 0
        while idx < len(pairs):
            chunk = []
            size = 0
            while idx < len(pairs) and (not chunk or size + len(pairs[idx][0]) * 2 + len(pairs[idx][1]) * 2 < 4096):
                pat, name = pairs[idx]
                line = f"fnmatch {encode_hex(pat)} {encode_hex(name)}"
                chunk.append(line)
                size += len(line) + 1
                idx += 1
            self.proc.stdin.write("\n".join(chunk) + "\n")
            self.proc.stdin.flush()
            for req in chunk:
                out = self.proc.stdout.readline()
                if not out:
                    raise RuntimeError(f"model exited on {req[:80]}")
                resp = out.rstrip("\r\n")
                if resp == "match":
                    results.append(True)
                elif resp == "nomatch":
                    results.append(False)
                else:
                    raise RuntimeError(f"bad fnmatch response {resp!r} on {req[:80]}")
        return results


def compare_probe(kind, idx_info, tmux_ans, model_ans, sentinel_wid=None):
    if model_ans.get("protocol_error"):
        return False
    mk = model_ans["kind"]
    if mk == "fatal":
        return False
    if kind == "session":
        if mk == "found":
            return tmux_ans["ok"] and tmux_ans.get("session") == model_ans["s"]
        return (
            not tmux_ans["ok"]
            and model_ans["reported"] == 1
            and tmux_ans.get("error") == model_ans["message"]
        )
    if kind == "window":
        if mk == "found":
            exp_s = model_ans["s"] if model_ans["s"] is not None else idx_info["client_session"]
            exp_link = model_ans["link"]
            exp_idx = exp_link[1] if exp_link is not None else None
            link_sess_ok = exp_link is None or exp_link[0] == exp_s
            return (
                tmux_ans["ok"]
                and link_sess_ok
                and tmux_ans.get("session") == exp_s
                and tmux_ans.get("window") == model_ans["w"]
                and tmux_ans.get("index") == exp_idx
            )
        return (
            not tmux_ans["ok"]
            and model_ans["reported"] == 1
            and tmux_ans.get("error") == model_ans["message"]
        )
    if kind == "pane":
        if mk == "found":
            exp_link = model_ans["link"]
            exp_idx = exp_link[1] if exp_link is not None else None
            return (
                tmux_ans["ok"]
                and tmux_ans.get("session") == model_ans["s"]
                and tmux_ans.get("window") == model_ans["w"]
                and tmux_ans.get("index") == exp_idx
                and tmux_ans.get("pane") == model_ans["p"]
            )
        return (
            not tmux_ans["ok"]
            and model_ans["reported"] == 1
            and tmux_ans.get("error") == model_ans["message"]
        )
    if kind == "canfail":
        filled = apply_display_message_format_defaults(
            idx_info, model_ans["s"], model_ans["link"], model_ans["p"]
        )
        expected = {"ok": True, **filled}
        if mk == "failed" and model_ans["reported"] == 1:
            expected["reported_error"] = model_ans["message"]
        return tmux_ans == expected
    if kind == "window_index":
        if mk == "failed":
            return (
                not tmux_ans["ok"]
                and model_ans["reported"] == 1
                and tmux_ans.get("error") == model_ans["message"]
            )
        dst_s = model_ans["s"]
        dst_idx = model_ans["idx"]
        if dst_s is None:
            return False
        if dst_idx == -1:
            used = idx_info["session_indices"].get(dst_s, set())
            bidx = idx_info["session_base_index"].get(dst_s, 0)
            new_idx = first_free_index(used, bidx)
            expected = {"ok": True, "outcome": "linked", "session": dst_s, "index": new_idx}
        elif (dst_s, dst_idx) not in idx_info["winlink_window"]:
            expected = {"ok": True, "outcome": "linked", "session": dst_s, "index": dst_idx}
        elif idx_info["winlink_window"][(dst_s, dst_idx)] == sentinel_wid:
            expected = {"ok": True, "outcome": "same_index", "index": dst_idx}
        else:
            expected = {"ok": True, "outcome": "in_use", "index": dst_idx}
        return tmux_ans == expected
    if kind == "default_marked":
        if mk == "failed":
            return (
                not tmux_ans["ok"]
                and model_ans["reported"] == 1
                and tmux_ans.get("error") == model_ans["message"]
            )
        return tmux_ans["ok"] and tmux_ans.get("pane") == model_ans["p"]
    raise ValueError(f"unknown probe kind: {kind!r}")


def serialize_tmux_ans(ans):
    out = {}
    for k, v in ans.items():
        if isinstance(v, bytes):
            info = format_bytes_field(v)
            out[k] = info["text"]
            out[f"{k}_hex"] = info["hex"]
        else:
            out[k] = v
    return out


def serialize_model_ans(ans):
    if ans is None:
        return None
    out = {}
    for k, v in ans.items():
        if isinstance(v, bytes):
            info = format_bytes_field(v)
            out[k] = info["text"]
            out[f"{k}_hex"] = info["hex"]
        elif k == "link" and v is not None:
            out[k] = f"{v[0]}:{v[1]}"
        else:
            out[k] = v
    return out


def verify_active_points_order(state, active_points):
    checked = set()
    for s in state["sessions"]:
        for w in s["windows"]:
            wid = w["id"]
            if wid in checked:
                continue
            checked.add(wid)
            if len(w["panes"]) >= 2:
                expected = sorted(
                    (p["id"] for p in w["panes"]),
                    key=lambda pid: active_points[pid],
                )
                if w["panes_by_activity"] != expected:
                    raise RuntimeError(
                        f"pane activity order mismatch on {wid}: "
                        f"expected {expected!r}, got {w['panes_by_activity']!r}"
                    )


def run_state_worker(job):
    tmux_bin, model_exe, tmux_only, targets_per_state, state_specs = job
    model = None if tmux_only else FindModel(model_exe)
    worker_out = {
        "states": 0,
        "probes_total": 0,
        "probes_by_kind": {},
        "resolved_by_kind": {},
        "refused_by_kind": {},
        "window_index_outcomes": {},
        "target_categories": {},
        "tmux_resolved": 0,
        "tmux_refused": 0,
        "error_counts": {},
        "compared": 0,
        "matched": 0,
        "skipped": 0,
        "skipped_by_kind": {},
        "server_gone": [],
        "mismatches": [],
        "state_invariant_failures": [],
        "state_metas": [],
    }
    try:
        with tempfile.TemporaryDirectory(prefix="tmuxspec-find-") as sock_dir:
            for spec in state_specs:
                worker_out["states"] += 1
                worker_out["state_metas"].append(spec["meta"])
                observer = find_observe.Observer(
                    tmux_bin, sock_dir, spec["setup"], spec["current"], batch_setup=True
                )
                try:
                    observer.start()
                    state = observer.read_state()
                    verify_active_points_order(state, spec["active_points"])
                    base_snap = find_observe.structural_snapshot(state)
                    idx_info = build_state_index(state)
                    sentinel_info = pick_sentinel_winlink(state)
                    existing_winlinks = set(idx_info["winlink_window"].keys())
                    valid_pane = idx_info["all_panes"][0]
                    if model is not None:
                        model.send_state(state, spec["active_points"], spec["zorder"])

                    targets = generate_targets_for_state(spec["seed"], state, targets_per_state)

                    def refresh_after_rebuild():
                        nonlocal state, base_snap, idx_info, sentinel_info, existing_winlinks, valid_pane
                        state = observer.read_state()
                        verify_active_points_order(state, spec["active_points"])
                        base_snap = find_observe.structural_snapshot(state)
                        idx_info = build_state_index(state)
                        sentinel_info = pick_sentinel_winlink(state)
                        existing_winlinks = set(idx_info["winlink_window"].keys())
                        valid_pane = idx_info["all_panes"][0]
                        if model is not None:
                            model.send_state(state, spec["active_points"], spec["zorder"])

                    for titem in targets:
                        raw = titem["target"]
                        cat = titem["category"]
                        worker_out["target_categories"][cat] = (
                            worker_out["target_categories"].get(cat, 0) + 1
                        )
                        probe_plan = ["session", "window", "pane", "canfail"]
                        if titem["do_window_index"] and sentinel_info is not None:
                            probe_plan.append("window_index")
                        if titem["do_default_marked"]:
                            probe_plan.append("default_marked")

                        for kind in probe_plan:
                            if kind in ("session", "window_index") and raw in SKIP_SERVER_ENDING:
                                worker_out["skipped"] += 1
                                worker_out["skipped_by_kind"][kind] = (
                                    worker_out["skipped_by_kind"].get(kind, 0) + 1
                                )
                                continue

                            worker_out["probes_total"] += 1
                            worker_out["probes_by_kind"][kind] = (
                                worker_out["probes_by_kind"].get(kind, 0) + 1
                            )

                            model_ans = None
                            if model is not None:
                                rtype, rflags = {
                                    "session": ("session", 0),
                                    "window": ("window", 0),
                                    "pane": ("pane", 0),
                                    "canfail": ("pane", CMD_FIND_CANFAIL),
                                    "window_index": ("window", CMD_FIND_WINDOW_INDEX),
                                    "default_marked": ("pane", CMD_FIND_DEFAULT_MARKED),
                                }[kind]
                                try:
                                    model_ans = model.resolve(rtype, rflags, raw)
                                except (OSError, RuntimeError, ValueError) as exc:
                                    model_ans = {"kind": "error", "protocol_error": str(exc)}
                                    model.restart()
                                    model.send_state(state, spec["active_points"], spec["zorder"])

                            if kind in ("session", "window", "pane"):
                                tmux_ans = observer.probe_bytes(kind, raw)
                            elif kind == "canfail":
                                tmux_ans = observer.probe_canfail_bytes(raw)
                            elif kind == "window_index":
                                sentinel_ref, sentinel_wid = sentinel_info
                                tmux_ans = observer.probe_window_index_bytes(
                                    sentinel_ref, existing_winlinks, raw
                                )
                                if tmux_ans.get("ok") and tmux_ans.get("outcome") == "linked":
                                    after_snap = find_observe.structural_snapshot(observer.read_state())
                                    if after_snap != base_snap:
                                        worker_out["state_invariant_failures"].append({
                                            "state_index": spec["index"],
                                            "state_seed": spec["seed"],
                                            "probe_kind": kind,
                                            "target": format_bytes_field(raw),
                                        })
                                        observer.rebuild()
                                        refresh_after_rebuild()
                            else:
                                cands = []
                                if model_ans is not None and model_ans.get("kind") == "found" and model_ans.get("p"):
                                    cands.append(model_ans["p"])
                                if idx_info["marked"] is not None:
                                    cands.append(idx_info["marked"]["pane"])
                                if idx_info["current_pane"] is not None:
                                    cands.append(idx_info["current_pane"])
                                for pid in idx_info["all_panes"]:
                                    if pid not in cands:
                                        cands.append(pid)
                                cands = list(dict.fromkeys(cands))
                                tmux_ans = observer.probe_default_marked_bytes(valid_pane, cands, raw)

                            if tmux_ans.get("server_gone"):
                                worker_out["server_gone"].append({
                                    "state_index": spec["index"],
                                    "state_seed": spec["seed"],
                                    "setup": spec["setup"],
                                    "current": spec["current"],
                                    "probe_kind": kind,
                                    "category": cat,
                                    "target": format_bytes_field(raw),
                                })
                                refresh_after_rebuild()
                                continue

                            if tmux_ans.get("rebuilt"):
                                refresh_after_rebuild()

                            if tmux_ans["ok"]:
                                worker_out["tmux_resolved"] += 1
                                worker_out["resolved_by_kind"][kind] = (
                                    worker_out["resolved_by_kind"].get(kind, 0) + 1
                                )
                                if kind == "window_index" and "outcome" in tmux_ans:
                                    oc = tmux_ans["outcome"]
                                    worker_out["window_index_outcomes"][oc] = (
                                        worker_out["window_index_outcomes"].get(oc, 0) + 1
                                    )
                            else:
                                worker_out["tmux_refused"] += 1
                                worker_out["refused_by_kind"][kind] = (
                                    worker_out["refused_by_kind"].get(kind, 0) + 1
                                )
                                err_b = tmux_ans.get("error", b"")
                                err_key = err_b.decode("utf-8", "replace")
                                if ": " in err_key and err_key.startswith("can't find "):
                                    err_bucket = err_key.split(": ", 1)[0] + ": <target>"
                                else:
                                    err_bucket = err_key
                                worker_out["error_counts"][err_bucket] = (
                                    worker_out["error_counts"].get(err_bucket, 0) + 1
                                )

                            if model is not None:
                                worker_out["compared"] += 1
                                sent_wid = sentinel_info[1] if sentinel_info is not None else None
                                ok = compare_probe(kind, idx_info, tmux_ans, model_ans, sent_wid)
                                if ok:
                                    worker_out["matched"] += 1
                                else:
                                    worker_out["mismatches"].append({
                                        "state_index": spec["index"],
                                        "state_seed": spec["seed"],
                                        "setup": spec["setup"],
                                        "current": spec["current"],
                                        "probe_kind": kind,
                                        "category": cat,
                                        "target": format_bytes_field(raw),
                                        "tmux": serialize_tmux_ans(tmux_ans),
                                        "model": serialize_model_ans(model_ans),
                                    })

                    end_snap = find_observe.structural_snapshot(observer.read_state())
                    if end_snap != base_snap:
                        worker_out["state_invariant_failures"].append({
                            "state_index": spec["index"],
                            "state_seed": spec["seed"],
                            "probe_kind": "end_of_state",
                            "target": None,
                        })
                finally:
                    observer.stop()
    finally:
        if model is not None:
            model.close()
    return worker_out


def gen_fnmatch_pair(rng, category):
    if category == "empty_literal_slash_dot":
        return rng.choice((
            (b"", b""),
            (b"", b"a"),
            (b"a", b""),
            (b"abc", b"abc"),
            (b"abc", b"ab"),
            (b"ab", b"abc"),
            (b"a", b"A"),
            (b"a b", b"a b"),
            (b"a:b.c", b"a:b.c"),
            (b"$0", b"$0"),
            ("é".encode("utf-8"), "é".encode("utf-8")),
            ("é".encode("utf-8"), b"e"),
            (b"*", b".a"),
            (b"?", b"."),
            (b"?a", b".a"),
            (b"[!a]*", b".a"),
            (b"*", b"a/b"),
            (b"*", b"/"),
            (b"a?b", b"a/b"),
            (b"a[!x]b", b"a/b"),
            (b"a[/]b", b"a/b"),
            (b"a/*", b"a/.b"),
            (b"a/?", b"a/."),
            (b"foo*", b"foo/bar"),
        ))

    if category == "wildcards":
        if rng.random() < 0.45:
            return rng.choice((
                (b"*", b""),
                (b"**", b""),
                (b"*", b"abc"),
                (b"?", b""),
                (b"?", b"a"),
                (b"?", b"ab"),
                (b"*?", b""),
                (b"*?", b"a"),
                (b"?*", b"a"),
                (b"*?*?*", b"a"),
                (b"*?*?*", b"ab"),
                (b"*?*?*", b"abc"),
                (b"*a", b"ba"),
                (b"*a", b"baa"),
                (b"*a", b"bab"),
                (b"a*b*c", b"axbxbxc"),
                (b"*ab*ab", b"abab"),
                (b"*ab*ab", b"aba"),
                (b"a*", b"a"),
                (b"*([a])", b"(a)"),
                (b"?(a)", b"a"),
                (b"+(a)", b"a"),
                (b"@(a)", b"a"),
                (b"!(a)", b"b"),
            ))
        alpha = (b"a", b"b", b"c", b"/", b".")
        name = b"".join(rng.choice(alpha) for _ in range(rng.randint(0, 8)))
        pat = b"".join(rng.choice((*alpha, b"*", b"?")) for _ in range(rng.randint(1, 7)))
        return pat, name

    if category == "escapes":
        if rng.random() < 0.65:
            return rng.choice((
                (b"\\", b""),
                (b"\\", b"\\"),
                (b"a\\", b"a"),
                (b"a\\", b"a\\"),
                (b"*\\", b"a"),
                (b"*\\", b"a\\"),
                (b"\\\\", b"\\"),
                (b"\\*", b"*"),
                (b"\\*", b"a"),
                (b"\\?", b"?"),
                (b"\\?", b"a"),
                (b"\\[a]", b"[a]"),
                (b"\\[a]", b"a"),
                (b"\\a", b"a"),
                (b"\\" + "é".encode("utf-8"), "é".encode("utf-8")),
                (b"\\\xff", b"\xff"),
                (b"[\\]]", b"]"),
                (b"[\\-]", b"-"),
                (b"[\\\\]", b"\\"),
                (b"[\\!a]", b"!"),
                (b"[\\!a]", b"b"),
                (b"[\\^a]", b"^"),
                (b"[a\\-z]", b"m"),
                (b"[a\\-z]", b"-"),
                (b"[\\a-c]", b"b"),
                (b"[A-\\\\]", b"\\"),
                (b"[A-\\]]", b"B"),
                (b"[A-\\]]", b"]"),
                (b"[A-\\]", b"B"),
                (b"[A-\\]", b"[A-]"),
                (b"[a-\\-]", b"a"),
                (b"[a-\\-]", b"-"),
                (b"[a\\]", b"a"),
                (b"[a\\]", b"[a]"),
                (b"[\\", b"[\\"),
                (b"[a-\\", b"[a-\\"),
            ))
        ch = rng.choice((b"a", b"*", b"?", b"[", b"]", b"-", b"!", b"^", b"\\", b"/", b"."))
        pat = b"\\" + ch + (b"*" if rng.random() < 0.4 else b"")
        name = ch + (b"x" if rng.random() < 0.4 else b"")
        return pat, name

    if category == "bracket_basic_ranges":
        if rng.random() < 0.55:
            return rng.choice((
                (b"[abc]", b"b"),
                (b"[abc]", b"d"),
                (b"[abc]", b""),
                (b"[!abc]", b"d"),
                (b"[!abc]", b"a"),
                (b"[!abc]", b""),
                (b"[^abc]", b"d"),
                (b"[^abc]", b"a"),
                (b"[^abc]", b"^"),
                (b"[a^]", b"^"),
                (b"[a!]", b"!"),
                (b"[!!]", b"!"),
                (b"[!!]", b"a"),
                (b"[]a]", b"]"),
                (b"[]a]", b"a"),
                (b"[!]a]", b"]"),
                (b"[!]a]", b"b"),
                (b"[^]a]", b"]"),
                (b"[]-a]", b"_"),
                (b"[-a]", b"-"),
                (b"[-a]", b"a"),
                (b"[a-]", b"a"),
                (b"[a-]", b"-"),
                (b"[!-a]", b"-"),
                (b"[--0]", b"."),
                (b"[+--]", b","),
                (b"[a-c-e]", b"b"),
                (b"[a-c-e]", b"d"),
                (b"[a-c-e]", b"-"),
                (b"[a-z]", b"B"),
                (b"[A-z]", b"_"),
                (b"[z-a]", b"m"),
            ))
        neg = rng.choice((b"", b"!", b"^"))
        lead = rng.choice((b"", b"]", b"-"))
        lo = rng.randint(0x21, 0x7E)
        hi = rng.randint(0x21, 0x7E)
        if lo in (ord("]"), ord("\\")) or hi in (ord("]"), ord("\\")):
            lo, hi = ord("a"), ord("f")
        body = lead + bytes((lo, ord("-"), hi))
        pat = b"[" + neg + body + b"]"
        cand = rng.choice((lo, hi, (lo + hi) // 2, ord("-"), ord("]"), ord("A"), ord("z")))
        return pat, bytes((cand,))

    if category == "unterminated_brackets":
        return rng.choice((
            (b"[", b"["),
            (b"[", b""),
            (b"[a", b"[a"),
            (b"[a", b"a"),
            (b"[a*", b"[aXYZ"),
            (b"[]", b"[]"),
            (b"[]", b"]"),
            (b"[!]", b"[!]"),
            (b"[^]", b"[^]"),
            (b"[!a", b"[!a"),
            (b"[!a", b"b"),
            (b"[![", b"[![",),
            (b"[!a-c", b"[!a-c"),
            (b"[a-", b"[a-"),
            (b"[a\\", b"[a\\"),
            (b"[!a-\\", b"[!a-\\"),
            (b"*[a", b"xx[a"),
            (b"*[a*b", b"x[aZZb"),
            (b"[[:digit:]", b"[[:digit:]"),
            (b"[[:digit:]", b"5"),
        ))

    if category == "char_classes":
        roll = rng.random()
        if roll < 0.40:
            cls = rng.choice(ALL_CLASSES)
            neg = rng.choice((b"", b"!", b"^"))
            ch = bytes((rng.randint(1, 0x7F),))
            return b"[" + neg + b"[:" + cls + b":]]", ch
        if roll < 0.70:
            cls = rng.choice(NON_ORACLE_CLASSES)
            neg = rng.choice((b"", b"!"))
            non_ascii_pool = (
                "\t",
                " ",
                "\n",
                "\x01",
                "\x7f",
                "5",
                "f",
                "\u0080",
                "\u009f",
                "\u00a0",
                "\u0301",
                "\u0660",
                "\u1680",
                "\u2000",
                "\u2007",
                "\u2028",
                "\u2029",
                "\u202f",
                "\u3000",
                "\uff21",
                "é",
                "β",
                "漢",
                "😀",
            )
            ch = rng.choice(non_ascii_pool).encode("utf-8")
            return b"[" + neg + b"[:" + cls + b":]]", ch
        return rng.choice((
            (b"[[:combining_level3:]]", "a".encode("utf-8")),
            (b"[[:combining_level3:]]", b":]"),
            (b"[[:foo:]]", b"a"),
            (b"[[:foo:]a]", b"a"),
            (b"[a[:foo:]]", b"a"),
            (b"[[::]]", b"a"),
            (b"[a[::]]", b"a"),
            (b"[[:z:]]", b"z]"),
            (b"[a[:z:]]", b"a]"),
            (b"[a[:A:]]", b"a]"),
            (b"[[:digit:]-z]", b"-"),
            (b"[A-[:digit:]]", b"B]"),
            (b"[a[:" + b"a" * 2046 + b":]]", b"a"),
            (b"[a[:" + b"a" * 2047 + b":]]", b"a"),
        ))

    if category == "equiv_and_collsym":
        return rng.choice((
            (b"[[=a=]]", b"a"),
            (b"[[=a=]]", "á".encode("utf-8")),
            (b"[[=a=]]", b"A"),
            (b"[[=" + "é".encode("utf-8") + b"=]]", "é".encode("utf-8")),
            (b"[[=\\=]]", b"\\"),
            (b"[[=]=]]", b"]"),
            (b"[[===]]", b"="),
            (b"[[==]]", b"[]"),
            (b"[[==]]", b"=]"),
            (b"[[=xy=]a]", b"[a]"),
            (b"[a[==]]", b"a"),
            (b"[a[=xy=]]", b"a"),
            (b"[a[=a]", b"a"),
            (b"[[=a=]-c]", b"b"),
            (b"[[=a=]-c]", b"-"),
            (b"[a-[=c=]]", b"=]"),
            (b"[A-[=c=]]", b"B]"),
            (b"[![=a=]]", b"b"),
            (b"[[.a.]]", b"a"),
            (b"[[.a.]]", b"b"),
            (b"[[." + "é".encode("utf-8") + b".]]", "é".encode("utf-8")),
            (b"[[...]]", b"."),
            (b"[[.].]]", b"]"),
            (b"[[.\\.]]", b"\\"),
            (b"[[.a.]-c]", b"b"),
            (b"[a-[.c.]]", b"b"),
            (b"[[.a.]-[.c.]]", b"b"),
            (b"[[.a.]-]", b"a"),
            (b"[[.a.]-]", b"-"),
            (b"[[.ab.]]", b"ab"),
            (b"[[.ab.]a]", b"a"),
            (b"[[..]]", b"."),
            (b"[a[.ab.]]", b"a"),
            (b"[a[..]]", b"a"),
            (b"[[.a", b"[[.a"),
            (b"[a[.b", b"a"),
        ))

    if category == "wide_ranges_fallthrough":
        return rng.choice((
            ("[à-ÿ]".encode("utf-8"), "é".encode("utf-8")),
            (b"[\x01-" + "ÿ".encode("utf-8") + b"]", "ÿ".encode("utf-8")),
            (b"[\x01-" + "ÿ".encode("utf-8") + b"]", "Ā".encode("utf-8")),
            ("[α-ω]".encode("utf-8"), "β".encode("utf-8")),
            ("[α-ω]".encode("utf-8"), "α".encode("utf-8")),
            ("[α-α]".encode("utf-8"), "α".encode("utf-8")),
            ("[é-α]".encode("utf-8"), "é".encode("utf-8")),
            ("[é-α]".encode("utf-8"), "ê".encode("utf-8")),
            ("[é-α]".encode("utf-8"), "α".encode("utf-8")),
            ("[ÿ-Ā]".encode("utf-8"), "ÿ".encode("utf-8")),
            ("[ÿ-Ā]".encode("utf-8"), "Ā".encode("utf-8")),
            ("[a-α]".encode("utf-8"), b"a"),
            ("[a-α]".encode("utf-8"), b"b"),
            ("[a-α]".encode("utf-8"), "é".encode("utf-8")),
            ("[Ā-z]".encode("utf-8"), b"a"),
            ("[Ā-z]".encode("utf-8"), "Ā".encode("utf-8")),
            ("[α-a]".encode("utf-8"), b"a"),
            (b"[!a-\\]", "β".encode("utf-8")),
            (b"[!a-\\]", b"x"),
            (b"[!a-\\]]", "β".encode("utf-8")),
            (b"[!a-\\]]", "β]".encode("utf-8")),
            (b"[!a-[.c.]]", "β".encode("utf-8")),
            (b"[!a-[.c.]]", "β]".encode("utf-8")),
            (b"[!a-[.ab.]]", "β]".encode("utf-8")),
            (b"[!a-[.ab.]]", b"x"),
            (b"[!a-\\]" + "β]".encode("utf-8"), "ββ]".encode("utf-8")),
            (b"?", "é".encode("utf-8")),
            (b"??", "é".encode("utf-8")),
            (b"???", "é".encode("utf-8")),
            (b"?", "€".encode("utf-8")),
            (b"??", "€".encode("utf-8")),
            (b"???", "€".encode("utf-8")),
            (b"?", "😀".encode("utf-8")),
            (b"????", "😀".encode("utf-8")),
            ("[é]?".encode("utf-8"), "é".encode("utf-8")),
            (b"[!a][!a]", "é".encode("utf-8")),
            ("[!é]".encode("utf-8"), "é".encode("utf-8")),
            ("[!β][!β]".encode("utf-8"), "é".encode("utf-8")),
            ("[!α][!α]".encode("utf-8"), "β".encode("utf-8")),
            ("[α-ω]?".encode("utf-8"), "β".encode("utf-8")),
            (b"[[:digit:]][[:digit:]]", "é".encode("utf-8")),
        ))

    if category == "invalid_utf8_rfc2279":
        return rng.choice((
            (b"?", b"\xff"),
            (b"?", b"\xc3"),
            (b"??", b"\xc0\xaf"),
            (b"?", b"\xc0\xaf"),
            (b"?", b"\xed\xa0\x80"),
            (b"???", b"\xed\xa0\x80"),
            (b"?", b"\xf4\x90\x80\x80"),
            (b"????", b"\xf4\x90\x80\x80"),
            (b"?", b"\xf8\x88\x80\x80\x80"),
            (b"?", b"\xf8\x87\xbf\xbf\xbf"),
            (b"?", b"\xfc\x84\x80\x80\x80\x80"),
            (b"?", b"\xfd\xbf\xbf\xbf\xbf\xbf"),
            (b"[\xc0-\xff][\x80-\xbf]", "é".encode("utf-8")),
            (b"[[:alpha:]]*", "é".encode("utf-8") + b"\xff"),
            (b"[[:alpha:]]*", b"a\xff"),
            (b"*\xff", "é".encode("utf-8") + b"\xff"),
            (b"\xff[[:alpha:]]", b"\xff" + "é".encode("utf-8")),
            (b"\xff[![:combining:]]", b"\xffa"),
            (b"\xff[[:combining:]]", b"\xff\x80"),
            (b"[\x80-\xff]", b"\xff"),
            (b"\\" + "é".encode("utf-8") + b"\xff", "é".encode("utf-8") + b"\xff"),
        ))

    if rng.random() < 0.45:
        pat = b"".join(rng.choice(FNMATCH_TRICKY_BYTES) for _ in range(rng.randint(0, 10)))
        name = b"".join(rng.choice(FNMATCH_TRICKY_BYTES) for _ in range(rng.randint(0, 8)))
        return pat, name
    base_cat = pick_weighted(rng, FNMATCH_CATEGORIES[:-1])
    pat, name = gen_fnmatch_pair(rng, base_cat)
    if rng.random() < 0.6:
        pat = mutate_target_bytes(rng, pat)
    if rng.random() < 0.6:
        name = mutate_target_bytes(rng, name)
    return pat, name


def generate_fnmatch_pairs(count, seed):
    items = []
    for index in range(count):
        rng = random.Random(seed * 0x9E3779B97F4A7C15 + index)
        category = pick_weighted(rng, FNMATCH_CATEGORIES)
        pat, name = b"", b""
        for _ in range(40):
            cand_p, cand_n = gen_fnmatch_pair(rng, category)
            cand_p = strip_nul(cand_p)
            cand_n = strip_nul(cand_n)
            if is_safe_fnmatch_pair(cand_p, cand_n):
                pat, name = cand_p, cand_n
                break
        items.append({
            "index": index,
            "category": category,
            "pattern": pat,
            "name": name,
        })
    return items


def run_fnmatch_worker(job):
    model_exe, tmux_only, chunk = job
    obs_env = {k: v for k, v in os.environ.items() if k != "POSIXLY_CORRECT"}
    obs_input = "".join(
        f"{encode_hex(item['pattern'])} {encode_hex(item['name'])}\n" for item in chunk
    )
    proc = subprocess.run(
        [sys.executable, str(HERE / "fnmatch_observe.py")],
        input=obs_input,
        capture_output=True,
        text=True,
        encoding="ascii",
        env=obs_env,
        timeout=120,
    )
    if proc.returncode != 0:
        raise RuntimeError(f"fnmatch_observe failed: {proc.stderr.strip()}")
    c_lines = proc.stdout.splitlines()
    if len(c_lines) != len(chunk):
        raise RuntimeError(f"fnmatch_observe count mismatch: {len(c_lines)} != {len(chunk)}")
    c_results = [int(line) == 0 for line in c_lines]

    model_results = None
    if not tmux_only:
        model = FindModel(model_exe)
        try:
            model_results = model.fnmatch_batch([(it["pattern"], it["name"]) for it in chunk])
        finally:
            model.close()

    out = {
        "pairs": len(chunk),
        "categories": {},
        "c_match": 0,
        "c_nomatch": 0,
        "compared": 0,
        "matched": 0,
        "mismatches": [],
    }
    for i, item in enumerate(chunk):
        cat = item["category"]
        out["categories"][cat] = out["categories"].get(cat, 0) + 1
        c_hit = c_results[i]
        if c_hit:
            out["c_match"] += 1
        else:
            out["c_nomatch"] += 1
        if model_results is not None:
            m_hit = model_results[i]
            out["compared"] += 1
            if c_hit == m_hit:
                out["matched"] += 1
            else:
                out["mismatches"].append({
                    "index": item["index"],
                    "category": cat,
                    "pattern": format_bytes_field(item["pattern"]),
                    "name": format_bytes_field(item["name"]),
                    "libc": "match" if c_hit else "nomatch",
                    "model": "match" if m_hit else "nomatch",
                })
    return out


def merge_counts(dst, src):
    for k, v in src.items():
        dst[k] = dst.get(k, 0) + v


def run_random_mode(args, out_dir):
    specs = [generate_state_spec(i, args.seed + i) for i in range(args.random)]
    workers = max(1, min(args.jobs, len(specs)))
    chunks = [specs[i::workers] for i in range(workers)]
    parts = []
    if workers == 1:
        parts = [run_state_worker((args.tmux, args.model, args.tmux_only, args.targets, chunks[0]))]
    else:
        with concurrent.futures.ProcessPoolExecutor(workers) as pool:
            work = [
                (args.tmux, args.model, args.tmux_only, args.targets, chunk)
                for chunk in chunks
            ]
            for part in pool.map(run_state_worker, work):
                parts.append(part)

    total_states = 0
    probes_total = 0
    probes_by_kind = {}
    resolved_by_kind = {}
    refused_by_kind = {}
    window_index_outcomes = {}
    target_categories = {}
    tmux_resolved = 0
    tmux_refused = 0
    error_counts = {}
    compared = 0
    matched = 0
    skipped = 0
    skipped_by_kind = {}
    server_gone = []
    mismatches = []
    state_inv_failures = []
    state_metas = []

    for part in parts:
        total_states += part["states"]
        probes_total += part["probes_total"]
        merge_counts(probes_by_kind, part["probes_by_kind"])
        merge_counts(resolved_by_kind, part["resolved_by_kind"])
        merge_counts(refused_by_kind, part["refused_by_kind"])
        merge_counts(window_index_outcomes, part["window_index_outcomes"])
        merge_counts(target_categories, part["target_categories"])
        tmux_resolved += part["tmux_resolved"]
        tmux_refused += part["tmux_refused"]
        merge_counts(error_counts, part["error_counts"])
        compared += part["compared"]
        matched += part["matched"]
        skipped += part["skipped"]
        merge_counts(skipped_by_kind, part["skipped_by_kind"])
        server_gone.extend(part["server_gone"])
        mismatches.extend(part["mismatches"])
        state_inv_failures.extend(part["state_invariant_failures"])
        state_metas.extend(part["state_metas"])

    server_gone.sort(key=lambda r: (r["state_index"], r["probe_kind"]))
    mismatches.sort(key=lambda r: (r["state_index"], r["probe_kind"]))

    state_stats = {
        "sessions_total": sum(m["sessions"] for m in state_metas),
        "windows_unique_total": sum(m["windows_unique"] for m in state_metas),
        "winlinks_total": sum(m["winlinks"] for m in state_metas),
        "panes_total": sum(m["panes"] for m in state_metas),
        "states_linked_across": sum(1 for m in state_metas if m["linked_across"]),
        "states_linked_twice_same": sum(1 for m in state_metas if m["linked_twice_same"]),
        "states_marked": sum(1 for m in state_metas if m["marked"]),
        "border_status_windows": {
            st: sum(m["border_statuses"][st] for m in state_metas)
            for st in ("off", "top", "bottom")
        },
    }

    payload = {
        **args.reference,
        "seeds": [args.seed],
        "mode": "random",
        "tmux_only": args.tmux_only,
        "seed": args.seed,
        "states": total_states,
        "targets_per_state": args.targets,
        "probes_total": probes_total,
        "probes_by_kind": probes_by_kind,
        "resolved_by_kind": resolved_by_kind,
        "refused_by_kind": refused_by_kind,
        "window_index_outcomes": window_index_outcomes,
        "target_categories": target_categories,
        "state_stats": state_stats,
        "tmux_resolved": tmux_resolved,
        "tmux_refused": tmux_refused,
        "error_counts": dict(sorted(error_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "compared": compared,
        "matched": matched,
        "mismatched": len(mismatches),
        "skipped": skipped,
        "skipped_by_kind": skipped_by_kind,
        "server_gone_count": len(server_gone),
        "server_gone": server_gone,
        "state_invariant_failures": state_inv_failures,
        "mismatches": mismatches,
    }
    out_path = out_dir / "find-random.json"
    out_path.write_text(json.dumps(payload, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")

    if args.tmux_only:
        print(
            f"random: {total_states} states, {tmux_resolved} resolved, {tmux_refused} refused, "
            f"{skipped} skipped, {len(server_gone)} ended the tmux server (tmux-only)"
        )
    else:
        print(
            f"random: {total_states} states, {compared} probes compared, {len(mismatches)} mismatched, "
            f"{skipped} skipped, {len(server_gone)} ended the tmux server"
        )
    return bool(mismatches or state_inv_failures)


def run_fnmatch_mode(args, out_dir):
    items = generate_fnmatch_pairs(args.fnmatch, args.seed)
    workers = max(1, min(args.jobs, len(items)))
    chunks = [items[i::workers] for i in range(workers)]
    parts = []
    if workers == 1:
        parts = [run_fnmatch_worker((args.model, args.tmux_only, chunks[0]))]
    else:
        with concurrent.futures.ProcessPoolExecutor(workers) as pool:
            work = [(args.model, args.tmux_only, chunk) for chunk in chunks]
            for part in pool.map(run_fnmatch_worker, work):
                parts.append(part)

    total = 0
    categories = {}
    c_match = 0
    c_nomatch = 0
    compared = 0
    matched = 0
    mismatches = []
    for part in parts:
        total += part["pairs"]
        merge_counts(categories, part["categories"])
        c_match += part["c_match"]
        c_nomatch += part["c_nomatch"]
        compared += part["compared"]
        matched += part["matched"]
        mismatches.extend(part["mismatches"])
    mismatches.sort(key=lambda r: r["index"])

    payload = {
        **args.reference,
        "seeds": [args.seed],
        "mode": "fnmatch",
        "tmux_only": args.tmux_only,
        "seed": args.seed,
        "pairs": total,
        "categories": categories,
        "c_match": c_match,
        "c_nomatch": c_nomatch,
        "compared": compared,
        "matched": matched,
        "mismatched": len(mismatches),
        "mismatches": mismatches,
    }
    out_path = out_dir / "find-fnmatch.json"
    out_path.write_text(json.dumps(payload, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")

    if args.tmux_only:
        print(
            f"fnmatch: {total} pairs, {c_match} matched, {c_nomatch} nomatch (tmux-only)"
        )
    else:
        print(
            f"fnmatch: {total} pairs, {compared} compared, {len(mismatches)} mismatched"
        )
    return bool(mismatches)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("--model", default=str(REPO / ".lake/build/bin/tmuxspec-find"))
    parser.add_argument("--tmux-only", action="store_true")
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--targets", type=int, default=150)
    parser.add_argument("--fnmatch", type=int, default=0)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    parser.add_argument("--out", default=str(REPO / "compat/results"))
    args = parser.parse_args()

    if not args.random and not args.fnmatch:
        parser.error("specify --random N and/or --fnmatch N")
    args.tmux, args.reference = check_reference(args.tmux)
    if not args.tmux_only and not Path(args.model).is_file():
        sys.exit(f"model executable not found: {args.model}")

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    failed = False

    if args.random:
        failed = run_random_mode(args, out_dir) or failed
    if args.fnmatch:
        failed = run_fnmatch_mode(args, out_dir) or failed

    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
