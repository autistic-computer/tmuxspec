#!/usr/bin/env python3
import argparse
import concurrent.futures
import gzip
import json
import os
import pwd
import random
import re
import select
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import server_observe
from reference import check_reference

POSSIBLE_INVARIANT_REJECTIONS = frozenset((
    "server state invariant check", "command invariant", "invariant", "not yet modelled", "invalid buffer store",
))

OPT_FMT_SUFFIX = server_observe.OPT_FMT_SUFFIX
ENV_LOOP = server_observe.ENV_LOOP
KEY_DUMP_FMT = server_observe.KEY_FMT

META_FMT = "M:#{next_session_id}:#{server_sessions}:#{pane_marked_set}"

SESS_DUMP_FMT = (
    "S:#{session_id}:"
    "#{n:session_name}:#{session_name}:"
    "#{session_windows}:"
    "#{active_window_index}:#{last_window_index}:"
    "#{n:session_stack}:#{session_stack}:"
    "#{session_marked}:"
    "#{session_attached}:#{session_many_attached}:"
    "#{n:session_attached_list}:#{session_attached_list}:"
    "#{session_grouped}:"
    "#{n:session_group}:#{session_group}:"
    "#{session_group_size}:#{session_group_attached}:#{session_group_many_attached}:"
    "#{n:session_group_attached_list}:#{session_group_attached_list}:"
    "#{n:session_group_list}:#{session_group_list}:"
    "#{n:session_path}:#{session_path}:"
    "#{session_activity_flag}:#{session_bell_flag}:#{session_silence_flag}:"
    "#{n:session_alert}:#{session_alert}:"
    "#{n:session_alerts}:#{session_alerts}:"
    "#{session_active}:"
    "#{session_format}"
)

WIN_DUMP_FMT = (
    "W:#{session_id}:#{window_index}:#{window_id}:"
    "#{n:window_name}:#{window_name}:"
    "#{window_width}:#{window_height}:"
    "#{window_cell_width}:#{window_cell_height}:"
    "#{window_manual_width}:#{window_manual_height}:"
    "#{window_active}:#{window_last_flag}:#{window_start_flag}:#{window_end_flag}:"
    "#{window_stack_index}:"
    "#{window_marked_flag}:"
    "#{window_activity_flag}:#{window_bell_flag}:#{window_silence_flag}:"
    "#{window_zoomed_flag}:"
    "#{window_linked}:#{window_linked_sessions}:"
    "#{window_active_sessions}:"
    "#{window_active_clients}:"
    "#{n:window_active_clients_list}:#{window_active_clients_list}:"
    "#{window_panes}:#{window_modal_pane}:"
    "#{n:window_flags}:#{window_flags}:"
    "#{n:window_raw_flags}:#{window_raw_flags}:"
    "#{window_format}:"
    "#{n:window_layout}:#{window_layout}:"
    "#{n:window_visible_layout}:#{window_visible_layout}"
)

PANE_DUMP_FMT = (
    "P:#{session_id}:#{window_index}:#{window_id}:#{pane_id}:#{pane_index}:"
    "#{pane_left}:#{pane_top}:#{pane_right}:#{pane_bottom}:#{pane_x}:#{pane_y}:"
    "#{pane_width}:#{pane_height}:#{pane_unzoomed_width}:#{pane_unzoomed_height}:"
    "#{pane_at_top}:#{pane_at_bottom}:#{pane_at_left}:#{pane_at_right}:"
    "#{pane_z}:"
    "#{pane_active}:#{pane_last}:#{pane_marked}:#{pane_marked_set}:"
    "#{pane_floating_flag}:#{pane_modal_flag}:#{pane_zoomed_flag}:"
    "#{pane_input_off}:#{pane_synchronized}:"
    "#{pane_pipe}:"
    "#{n:pane_flags}:#{pane_flags}:#{pane_format}:"
    "#{n:pane_start_command}:#{pane_start_command}:"
    "#{n:pane_start_path}:#{pane_start_path}"
)

BUF_DUMP_FMT = (
    "B:#{n:buffer_name}:#{buffer_name}:#{buffer_size}:"
    "#{n:buffer_sample}:#{buffer_sample}:"
    "#{n:buffer_full}:#{buffer_full}"
)

CLIENT_DUMP_FMT = (
    "C:#{n:client_name}:#{client_name}:"
    "#{session_id}:"
    "#{n:client_session}:#{client_session}:"
    "#{n:client_last_session}:#{client_last_session}:"
    "#{n:client_flags}:#{client_flags}:"
    "#{n:client_key_table}:#{client_key_table}:"
    "#{client_width}:#{client_height}:"
    "#{client_readonly}:#{client_control_mode}:#{client_utf8}:#{client_prefix}:"
    "#{session_active}"
)

ALL_TMUX_COMMANDS = (
    ("attach-session", "attach"),
    ("bind-key", "bind"),
    ("break-pane", "breakp"),
    ("capture-pane", "capturep"),
    ("choose-buffer", None),
    ("choose-client", None),
    ("choose-tree", None),
    ("clear-history", "clearhist"),
    ("clear-prompt-history", "clearphist"),
    ("clock-mode", None),
    ("command-prompt", None),
    ("confirm-before", "confirm"),
    ("copy-mode", None),
    ("customize-mode", None),
    ("delete-buffer", "deleteb"),
    ("detach-client", "detach"),
    ("display-menu", "menu"),
    ("display-message", "display"),
    ("display-panes", "displayp"),
    ("display-popup", "popup"),
    ("find-window", "findw"),
    ("has-session", "has"),
    ("if-shell", "if"),
    ("join-pane", "joinp"),
    ("kill-pane", "killp"),
    ("kill-server", None),
    ("kill-session", None),
    ("kill-window", "killw"),
    ("last-pane", "lastp"),
    ("last-window", "last"),
    ("link-window", "linkw"),
    ("list-buffers", "lsb"),
    ("list-clients", "lsc"),
    ("list-commands", "lscm"),
    ("list-keys", "lsk"),
    ("list-panes", "lsp"),
    ("list-sessions", "ls"),
    ("list-windows", "lsw"),
    ("load-buffer", "loadb"),
    ("lock-client", "lockc"),
    ("lock-server", "lock"),
    ("lock-session", "locks"),
    ("move-pane", "movep"),
    ("move-window", "movew"),
    ("new-pane", "newp"),
    ("new-session", "new"),
    ("new-window", "neww"),
    ("next-layout", "nextl"),
    ("next-window", "next"),
    ("paste-buffer", "pasteb"),
    ("pipe-pane", "pipep"),
    ("previous-layout", "prevl"),
    ("previous-window", "prev"),
    ("refresh-client", "refresh"),
    ("rename-session", "rename"),
    ("rename-window", "renamew"),
    ("resize-pane", "resizep"),
    ("resize-window", "resizew"),
    ("respawn-pane", "respawnp"),
    ("respawn-window", "respawnw"),
    ("rotate-window", "rotatew"),
    ("run-shell", "run"),
    ("save-buffer", "saveb"),
    ("select-layout", "selectl"),
    ("select-pane", "selectp"),
    ("select-window", "selectw"),
    ("send-keys", "send"),
    ("send-prefix", None),
    ("server-access", None),
    ("set-buffer", "setb"),
    ("set-environment", "setenv"),
    ("set-hook", None),
    ("set-option", "set"),
    ("set-window-option", "setw"),
    ("show-buffer", "showb"),
    ("show-environment", "showenv"),
    ("show-hooks", None),
    ("show-messages", "showmsgs"),
    ("show-options", "show"),
    ("show-prompt-history", "showphist"),
    ("show-window-options", "showw"),
    ("source-file", "source"),
    ("split-window", "splitw"),
    ("start-server", "start"),
    ("suspend-client", "suspendc"),
    ("swap-pane", "swapp"),
    ("swap-window", "swapw"),
    ("switch-client", "switchc"),
    ("switch-mode", None),
    ("unbind-key", "unbind"),
    ("unlink-window", "unlinkw"),
    ("wait-for", "wait"),
)

ALIAS_TO_CANON = {}
ALL_CANON_NAMES = []
for _canon, _alias in ALL_TMUX_COMMANDS:
    ALL_CANON_NAMES.append(_canon)
    ALIAS_TO_CANON[_canon] = _canon
    if _alias is not None:
        ALIAS_TO_CANON[_alias] = _canon

COVERED_COMMANDS = frozenset((
    "new-session",
    "kill-session",
    "rename-session",
    "has-session",
    "list-sessions",
    "new-window",
    "kill-window",
    "rename-window",
    "select-window",
    "next-window",
    "previous-window",
    "last-window",
    "move-window",
    "link-window",
    "unlink-window",
    "swap-window",
    "list-windows",
    "split-window",
    "kill-pane",
    "select-pane",
    "last-pane",
    "swap-pane",
    "rotate-window",
    "resize-pane",
    "resize-window",
    "select-layout",
    "next-layout",
    "previous-layout",
    "break-pane",
    "join-pane",
    "move-pane",
    "list-panes",
    "display-message",
    "set-option",
    "set-window-option",
    "set-hook",
    "show-options",
    "show-window-options",
    "show-hooks",
    "set-environment",
    "show-environment",
    "set-buffer",
    "show-buffer",
    "delete-buffer",
    "list-buffers",
    "attach-session",
    "switch-client",
    "detach-client",
    "list-clients",
    "refresh-client",
    "list-commands",
    "show-messages",
    "start-server",
    "if-shell",
    "run-shell",
    "source-file",
    "wait-for",
))

READ_ONLY_CMDS = frozenset((
    "has-session",
    "list-sessions",
    "list-windows",
    "list-panes",
    "list-buffers",
    "list-keys",
    "list-clients",
    "list-commands",
    "display-message",
    "show-options",
    "show-window-options",
    "show-hooks",
    "show-environment",
    "show-buffer",
    "show-messages",
    "start-server",
))

QUEUE_WRAPPER_CMDS = frozenset((
    "if-shell",
    "run-shell",
    "source-file",
))

OPTION_TOUCH_CMDS = frozenset((
    "set-option",
    "set-window-option",
    "set-hook",
    "new-session",
    "new-window",
    "rename-window",
    "resize-window",
    "select-pane",
    "split-window",
    "new-pane",
    "break-pane",
    "join-pane",
    "move-pane",
    "swap-pane",
    "select-layout",
    "next-layout",
    "previous-layout",
))

ENV_TOUCH_CMDS = frozenset((
    "set-environment",
    "new-session",
    "new-window",
    "split-window",
    "new-pane",
    "respawn-pane",
    "respawn-window",
    "attach-session",
    "switch-client",
    "kill-session",
))

BUF_TOUCH_CMDS = frozenset((
    "set-buffer",
    "delete-buffer",
    "load-buffer",
    "paste-buffer",
    "capture-pane",
))

KEY_TOUCH_CMDS = frozenset((
    "bind-key",
    "unbind-key",
))

ALL_OPT_SCOPES = frozenset(("server", "gsess", "gwin", "sess", "win", "pane"))

DEFAULT_UPDATE_ENV = frozenset((
    "DISPLAY",
    "KRB5CCNAME",
    "MSYSTEM",
    "SSH_AGENT_PID",
    "SSH_ASKPASS",
    "SSH_AUTH_SOCK",
    "SSH_CONNECTION",
    "WAYLAND_DISPLAY",
    "WINDOWID",
    "XAUTHORITY",
    "XDG_CURRENT_DESKTOP",
    "XDG_SESSION_DESKTOP",
    "XDG_SESSION_TYPE",
))

DUMP_HOOK_NAMES = frozenset((
    "after-display-message",
    "after-list-sessions",
    "after-list-windows",
    "after-list-panes",
    "after-list-clients",
    "after-list-buffers",
    "after-show-options",
    "after-show-environment",
    "after-show-buffer",
))

CMD_VALUE_FLAGS = {
    "new-session": "ceFfnstxy",
    "new-window": "ceFnt",
    "split-window": "BceFlmpRsStTxXyY",
    "new-pane": "BceFlmpRsStTxXyY",
    "respawn-pane": "cet",
    "respawn-window": "cet",
    "display-message": "cdtF",
    "show-options": "Ft",
    "show-window-options": "Ft",
    "show-hooks": "Ft",
    "set-option": "t",
    "set-window-option": "t",
    "set-hook": "Bt",
    "set-environment": "t",
    "show-environment": "t",
    "list-sessions": "FfO",
    "list-windows": "FfOt",
    "list-panes": "FfOt",
    "list-clients": "FfOt",
    "list-commands": "F",
    "list-buffers": "FfO",
    "list-keys": "FOPT",
    "kill-session": "ft",
    "kill-window": "ft",
    "kill-pane": "ft",
    "break-pane": "FnstxXyY",
    "join-pane": "plst",
    "move-pane": "lPstXYz",
    "move-window": "st",
    "link-window": "st",
    "swap-pane": "st",
    "swap-window": "st",
    "select-pane": "PTt",
    "resize-pane": "txy",
    "resize-window": "txy",
    "select-window": "t",
    "next-window": "t",
    "previous-window": "t",
    "last-window": "t",
    "last-pane": "t",
    "rename-session": "t",
    "rename-window": "t",
    "has-session": "t",
    "unlink-window": "t",
    "rotate-window": "t",
    "select-layout": "t",
    "next-layout": "t",
    "previous-layout": "t",
    "set-buffer": "btn",
    "show-buffer": "b",
    "delete-buffer": "b",
    "paste-buffer": "bst",
    "load-buffer": "bt",
    "save-buffer": "b",
    "bind-key": "NT",
    "unbind-key": "T",
    "attach-session": "cft",
    "switch-client": "cOtT",
    "detach-client": "Est",
    "refresh-client": "ABCFft",
    "if-shell": "t",
    "run-shell": "cdt",
    "source-file": "",
    "wait-for": "w",
    "lock-server": "",
    "lock-session": "t",
    "lock-client": "t",
}

PERSISTENT_SPAWN_CMDS = frozenset((
    "cat",
    "sleep",
    "tail",
    "/bin/cat",
    "/usr/bin/cat",
    "/bin/sleep",
    "/usr/bin/sleep",
))

SKIP_CORPUS_DIRECTIVES = ("corpus:", "expect-warn:", "stage:", "shim:")
STOP_CORPUS_DIRECTIVES = ("launcher:", "startup-config:", "conf:", "keys:", "fmt:")
OTHER_ONLY = re.compile(r"(?!tmux-only:)[a-z][a-z0-9]*-only:")


def stops_corpus(line):
    return line.startswith(STOP_CORPUS_DIRECTIVES) or OTHER_ONLY.match(line) is not None


LAYOUT_PRESETS = (
    "even-horizontal",
    "even-vertical",
    "main-horizontal",
    "main-vertical",
    "main-horizontal-mirrored",
    "main-vertical-mirrored",
    "tiled",
)

INITIAL_SIZES = (
    (80, 24),
    (80, 24),
    (90, 28),
    (100, 30),
    (60, 20),
    (120, 36),
    (40, 14),
    (30, 10),
    (20, 8),
)

CLIENT_SIZES = (
    (80, 24),
    (90, 28),
    (100, 30),
    (110, 32),
    (120, 36),
    (70, 22),
)

ASCII_SESSION_NAMES = (
    "s0", "s1", "s2", "work", "work2", "worker", "dev", "dev1", "dev2",
    "alpha", "beta", "gamma", "ed", "edit", "0", "1", "a-b", "a_b", "my sess",
)

ASCII_WINDOW_NAMES = (
    "w0", "w1", "w2", "main", "ed", "edit", "editor", "log", "logs",
    "build", "tab", "table", "0", "1", "2", "a-b", "a_b", "my win", "w*k",
)

ASCII_TITLES = (
    "title0", "title1", "pane-a", "pane-b", "my pane", "a:b", "x,y",
    "#{session_name}:#{window_index}", "#{pane_id}", "",
)

SAFE_SERVER_OPTIONS = (
    ("escape-time", ("0", "10", "50", "250")),
    ("buffer-limit", ("1", "3", "5", "50")),
    ("message-limit", ("10", "100", "1000")),
    ("focus-events", ("off",)),
    ("set-clipboard", ("off", "external", "on")),
    ("extended-keys", ("off", "on", "always")),
    ("backspace", ("C-h", "BSpace", "C-?")),
)

SAFE_SESSION_OPTIONS = (
    ("base-index", ("0", "1", "2", "5")),
    ("renumber-windows", ("off", "on")),
    ("default-size", ("80x24", "100x30", "60x18", "40x12")),
    ("status", ("off", "on", "2")),
    ("status-left", ("[#S] ", "left", "")),
    ("status-right", ("#W", "right", "")),
    ("status-position", ("top", "bottom")),
    ("mouse", ("off", "on")),
    ("prefix", ("C-b", "C-a", "M-b")),
    ("prefix2", ("None", "C-q", "M-a")),
    ("repeat-time", ("0", "250", "500")),
    ("display-time", ("500", "750", "1500")),
    ("word-separators", (" ", " -_@", "")),
    ("status-bg", ("green", "blue", "colour42", "#112233", "default")),
    ("status-fg", ("black", "white", "red", "default")),
    ("detach-on-destroy", ("on", "off", "no-detached", "previous", "next")),
)

SAFE_WINDOW_OPTIONS = (
    ("pane-base-index", ("0", "1", "2", "5")),
    ("synchronize-panes", ("off", "on")),
    ("window-size", ("largest", "smallest")),
    ("main-pane-width", ("50%", "30", "40", "20")),
    ("main-pane-height", ("50%", "10", "12", "6")),
    ("other-pane-width", ("0", "20", "30%")),
    ("other-pane-height", ("0", "6", "30%")),
    ("tiled-layout-max-columns", ("0", "2", "3")),
    ("pane-border-status", ("off", "top", "bottom")),
    ("pane-border-lines", ("single", "double", "heavy", "simple", "number", "none")),
    ("aggressive-resize", ("off", "on")),
    ("remain-on-exit", ("off", "on", "failed")),
    ("mode-keys", ("emacs", "vi")),
    ("wrap-search", ("on", "off")),
    ("allow-rename", ("off", "on")),
    ("allow-set-title", ("off", "on")),
    ("cursor-style", ("default", "block", "bar", "underline")),
    ("pane-border-style", ("fg=red", "fg=blue,bold", "default")),
)

SAFE_PANE_OPTIONS = (
    ("synchronize-panes", ("off", "on")),
    ("allow-rename", ("off", "on")),
    ("allow-set-title", ("off", "on")),
    ("remain-on-exit", ("off", "on", "failed")),
    ("cursor-style", ("default", "block", "bar")),
    ("cursor-colour", ("red", "#00ff00", "default")),
    ("pane-border-style", ("fg=green", "fg=yellow", "default")),
    ("window-style", ("fg=white,bg=black", "default")),
)

SAFE_ARRAY_OPTIONS = (
    ("server", "command-alias", ("10", "11", "a"), ("zz1=list-buffers", "zz2=has-session")),
    ("session", "status-format", ("0", "2", "x"), ("#S", "bar", "")),
    ("window", "pane-colours", ("0", "1"), ("red", "colour12", "#123456")),
)

PASSIVE_HOOKS = (
    "after-lock-server",
    "after-capture-pane",
    "after-copy-mode",
    "after-display-panes",
    "after-load-buffer",
    "after-paste-buffer",
    "after-pipe-pane",
    "after-save-buffer",
    "after-send-keys",
)

ACTIVE_AFTER_HOOKS = (
    "after-rename-window",
    "after-rename-session",
    "after-new-window",
    "after-split-window",
    "after-select-window",
    "after-select-pane",
    "after-swap-window",
    "after-resize-pane",
    "after-resize-window",
    "after-select-layout",
    "after-next-layout",
    "after-previous-layout",
    "after-set-buffer",
    "after-delete-buffer",
    "after-set-environment",
    "after-set-option",
    "after-refresh-client",
    "command-error",
)

HOOK_BODIES = (
    'display-message -p "H:#{hook}"',
    'display-message -p "HE:#{hook_event}:#{window_id}"',
    'display-message -p "HA:#{hook_argument_0}"',
    "set-option -g @hval fired",
    "set-buffer -b hbuf hookdata",
    "has-session -t $0",
    'display-message -p "H1" ; display-message -p "H2"',
)

USER_OPT_NAMES = ("@u0", "@u1", "@tag", "@opt-a", "@v")
ENV_VAR_NAMES = ("MY_A", "MY_B", "MY_C", "S_VAR", "TMP_K")
BUF_NAMES = ("b0", "b1", "named", "clip", "my buf")
WAIT_CHANNELS = ("ch0", "ch1", "ch2")
CUSTOM_KEY_TABLES = ("kt1", "kt2")
CUSTOM_KEYS = ("M-a", "M-b", "M-c", "M-x", "M-y", "M-z", "F10", "F11", "F12")
KEY_COMMANDS = (
    ("list-sessions",),
    ("next-window",),
    ("previous-window",),
    ("last-window",),
    ("display-message", "-p", "hi"),
    ("display-message -p a ; display-message -p b",),
)

STEP_CATEGORIES = (
    ("session", 8),
    ("window_lifecycle", 10),
    ("window_nav", 8),
    ("window_links", 9),
    ("pane_lifecycle", 10),
    ("pane_nav_mark", 9),
    ("pane_move_layout", 10),
    ("clients", 11),
    ("formats", 6),
    ("options", 8),
    ("env_buf_keys", 9),
    ("queue_ops", 14),
    ("edge_invalid", 5),
)

CHAINED_WEIGHT = 10
EDGE_PROBE_WEIGHT = 7
ALL_FORMS_WEIGHT = 9

WIDE_EVENT_HOOKS = (
    "session-created",
    "session-renamed",
    "session-closed",
    "session-window-changed",
    "session-added-to-group",
    "session-removed-from-group",
    "window-created",
    "window-closed",
    "window-linked",
    "window-unlinked",
    "window-renamed",
    "window-resized",
    "window-layout-changed",
    "window-pane-changed",
    "window-zoomed",
    "window-unzoomed",
    "pane-created",
    "pane-resized",
    "pane-moved",
    "pane-bell",
    "client-attached",
    "client-detached",
    "client-closed",
    "client-session-changed",
    "marked-pane-changed",
    "pane-title-changed",
    "alert-activity",
    "alert-bell",
    "alert-silence",
)

WIDE_FLOAT_POSITIONS = (
    "top-left",
    "top-centre",
    "top-right",
    "centre-left",
    "centre",
    "centre-right",
    "bottom-left",
    "bottom-centre",
    "bottom-right",
    "top-left-centre",
    "bottom-right-centre",
    "front",
    "back",
    "forward",
    "backward",
    "forward-loop",
    "backward-loop",
    "bogus-pos",
)

WIDE_BORDER_LINES = ("single", "double", "heavy", "simple", "number", "none")

WIDE_TIMESTAMPS = ("1700000000", "1735689600", "946684800", "86400")

WIDE_GROUP_NAMES = ("grp0", "grp1", "g_alpha", "g_beta")

WIDE_STEP_CATEGORIES = (
    ("wide_groups", 10),
    ("wide_floating", 10),
    ("wide_zoom", 10),
    ("wide_sizes", 10),
    ("wide_lock", 8),
    ("wide_hooks_alerts", 11),
    ("wide_formats", 10),
    ("session", 6),
    ("window_lifecycle", 6),
    ("window_nav", 5),
    ("window_links", 6),
    ("pane_lifecycle", 6),
    ("pane_nav_mark", 6),
    ("pane_move_layout", 6),
    ("clients", 7),
    ("options", 5),
    ("env_buf_keys", 6),
    ("wide_client_keys", 5),
    ("queue_ops", 7),
    ("edge_invalid", 4),
)


def resolve_command_name(raw_name):
    if isinstance(raw_name, bytes):
        try:
            name = raw_name.decode("ascii")
        except UnicodeDecodeError:
            return None
    else:
        name = raw_name
    if not name:
        return None
    if name in ALIAS_TO_CANON:
        return ALIAS_TO_CANON[name]
    matches = [c for c in ALL_CANON_NAMES if c.startswith(name)]
    if len(matches) == 1:
        return matches[0]
    return None


def encode_hex(data):
    return data.hex() if data else "-"


def decode_hex(token):
    if token == "-":
        return b""
    return bytes.fromhex(token)


def strip_trailing_nl(data):
    return data[:-1] if data.endswith(b"\n") else data


def to_bytes(val):
    if isinstance(val, bytes):
        return val
    return str(val).encode("utf-8")


def escape_semi(val):
    raw = to_bytes(val)
    if raw.endswith(b";"):
        return raw[:-1] + b"\\;"
    return raw


def split_argv_chain(argv):
    cmds = []
    cur = []
    for raw in argv:
        tok = to_bytes(raw)
        if tok.endswith(b";"):
            if len(tok) >= 2 and tok[-2:-1] == b"\\":
                cur.append(tok[:-2] + b";")
            else:
                if len(tok) > 1:
                    cur.append(tok[:-1])
                if cur:
                    cmds.append(cur)
                    cur = []
        else:
            cur.append(tok)
    if cur:
        cmds.append(cur)
    return cmds


def quote_ctrl_token(tok):
    raw = to_bytes(tok)
    if not raw:
        return b"''"
    parts = raw.split(b"'")
    out = []
    for i, part in enumerate(parts):
        if i > 0:
            out.append(b"\"'\"")
        if part:
            out.append(b"'" + part + b"'")
    return b"".join(out) if out else b"''"


def quote_ctrl_argv(argv, allow_chains=False):
    if not allow_chains:
        return b" ".join(quote_ctrl_token(tok) for tok in argv), 1
    subcmds = split_argv_chain(argv)
    rendered = []
    for cmd in subcmds:
        rendered.append(b" ".join(quote_ctrl_token(tok) for tok in cmd))
    return b" ; ".join(rendered), len(subcmds)


def argv_safe_for_ctrl(argv):
    for tok in argv:
        raw = to_bytes(tok)
        if b"\n" in raw or b"\r" in raw or b"\x00" in raw:
            return False
    return bool(argv)


def text_to_approx_subcmds(text_bytes):
    try:
        s = text_bytes.decode("utf-8", "replace")
    except Exception:
        return []
    subs = []
    for line in s.splitlines():
        line = line.strip()
        if not line or line.startswith("#") or line.startswith("%"):
            continue
        try:
            toks = shlex.split(line)
        except ValueError:
            toks = line.split()
        cur = []
        for t in toks:
            if t == ";":
                if cur:
                    subs.append([x.encode("utf-8") for x in cur])
                    cur = []
            elif t.endswith(";") and not t.endswith("\\;"):
                if len(t) > 1:
                    cur.append(t[:-1])
                if cur:
                    subs.append([x.encode("utf-8") for x in cur])
                    cur = []
            else:
                cur.append(t)
        if cur:
            subs.append([x.encode("utf-8") for x in cur])
    return subs


def format_bytes_field(data, always_hex=False):
    try:
        text = data.decode("utf-8")
        if always_hex:
            return {"text": text, "hex": data.hex()}
        return {"text": text}
    except UnicodeDecodeError:
        return {"text": data.decode("utf-8", "replace"), "hex": data.hex()}


def serialize_argv(argv, always_hex=False):
    texts = []
    hexes = []
    need_hex = always_hex
    for elem in argv:
        raw = to_bytes(elem)
        hexes.append(raw.hex())
        try:
            texts.append(raw.decode("utf-8"))
        except UnicodeDecodeError:
            texts.append(raw.decode("utf-8", "replace"))
            need_hex = True
    out = {"argv": texts}
    if need_hex:
        out["argv_hex"] = hexes
    return out


def serialize_step_payload(step_kind, payload, files=(), always_hex=False):
    if step_kind == "text":
        out = {"kind": "text", "text": format_bytes_field(payload, always_hex=always_hex)}
    elif step_kind in ("alert_activity", "alert_bell"):
        out = {"kind": step_kind, "pane": payload["pane"], "window": payload["window"]}
        if step_kind == "alert_bell":
            out["tag"] = payload["tag"]
    elif step_kind == "disconnect":
        out = {"kind": "disconnect"}
    elif step_kind == "attach":
        out = {"kind": "attach", **serialize_argv(payload, always_hex=always_hex)}
    else:
        out = {"kind": "argv", **serialize_argv(payload, always_hex=always_hex)}
    if files:
        out["files"] = [
            {
                "path": p.decode("utf-8", "replace"),
                "contents": format_bytes_field(c, always_hex=always_hex),
            }
            for p, c in files
        ]
    return out


def read_recorded_bytes(field):
    return bytes.fromhex(field["hex"]) if "hex" in field else field["text"].encode("utf-8")


def read_recorded_argv(item):
    if "argv_hex" in item:
        return [bytes.fromhex(arg) for arg in item["argv_hex"]]
    return [arg.encode("utf-8") for arg in item["argv"]]


def load_replay_sequences(path, index):
    open_file = gzip.open if path.endswith(".gz") else open
    with open_file(path, "rt", encoding="utf-8") as source:
        entries = json.load(source)
    if not isinstance(entries, dict) or not entries:
        raise ValueError("expected an object keyed by recorded sequence index")
    if index is not None:
        entries = {str(index): entries[str(index)]}
    specs = []
    for key, entry in entries.items():
        spec = entry["spec"]
        recorded = spec["recorded"]
        setup = recorded.get("setup", entry["setup"])
        clients = recorded.get("clients", entry["clients"])
        prefix = recorded["prefix"]
        if isinstance(prefix, dict):
            prefix = sorted(prefix.values(), key=lambda step: step["step_index"])
        if not prefix:
            raise ValueError(f"sequence {key} has an empty prefix")
        steps = []
        for item in prefix:
            kind = item["kind"]
            if kind in ("argv", "attach"):
                payload = read_recorded_argv(item)
            elif kind == "text":
                payload = read_recorded_bytes(item["text"])
            elif kind in ("alert_activity", "alert_bell"):
                payload = {
                    "pane": item["pane"],
                    "pane_id": int(item["pane"][1:]),
                    "window": item["window"],
                    "tag": item.get("tag", item["step_index"]),
                }
            elif kind == "disconnect":
                payload = []
            else:
                raise ValueError(f"unknown recorded step kind {kind!r}")
            steps.append({
                "category": item["category"],
                "client": item["client"],
                "kind": kind,
                "payload": payload,
                "files": [(os.fsencode(f["path"]), read_recorded_bytes(f["contents"]))
                          for f in item.get("files", ())],
                "waiting_client": item.get("waiting_client"),
            })
        scratch = Path(setup["home"]).parent
        work_sub = Path(setup["cwd"]).relative_to(scratch)
        client_specs = setup["client_specs"]
        for sub in [work_sub, *(Path(c.get("cwd_sub") or work_sub) for c in client_specs)]:
            if sub.is_absolute() or ".." in sub.parts:
                raise ValueError(f"invalid recorded directory {sub}")
        specs.append({
            **{k: spec[k] for k in ("surface", "seed") if k in spec},
            "index": int(key),
            "mode": "replay",
            "source": path,
            "require_comparison": True,
            "setup": [read_recorded_argv(cmd) for cmd in setup["commands"]],
            "shell": setup["shell"],
            "editor": setup["editor"],
            "cli_env_extra": setup["cli_env_extra"],
            "work_sub": work_sub,
            "client_specs": client_specs,
            "recorded_names": {c["id"]: os.fsencode(c["name"]) for c in clients},
            "recorded_scratch": os.fsencode(scratch),
            "steps": steps,
        })
    return specs


def replay_step(item, old_scratch, scratch, old_names, clients_info):
    names = {old_names[c["id"]]: os.fsencode(c["name"]) for c in clients_info}
    name_pattern = None
    if names:
        alternatives = b"|".join(map(re.escape, names))
        name_pattern = re.compile(rb"(?<![\w-])(?:" + alternatives + rb")(?![\w-])")

    def rebase(data):
        data = data.replace(old_scratch + b"/", os.fsencode(scratch) + b"/")
        return name_pattern.sub(lambda m: names[m[0]], data) if name_pattern else data

    payload = item["payload"]
    if item["kind"] == "argv":
        payload = [rebase(arg) for arg in payload]
    elif item["kind"] == "text":
        payload = rebase(payload)
    files = []
    for path, contents in item["files"]:
        path = rebase(path)
        if not Path(os.fsdecode(path)).resolve().is_relative_to(scratch.resolve()):
            raise ValueError(f"recorded file is outside the scratch directory: {os.fsdecode(path)}")
        files.append((path, rebase(contents)))
    return {**item, "payload": payload, "files": files}


def serialize_notes(notes_map, always_hex=False):
    if not notes_map:
        return {}
    return {
        str(cid): [format_bytes_field(ln, always_hex=always_hex) for ln in lines]
        for cid, lines in sorted(notes_map.items())
    }


def serialize_tmux_answer(ans, always_hex=False):
    out = {"exit": ans["exit"]}
    if ans.get("timeout"):
        out["timeout"] = True
    out["stdout"] = format_bytes_field(ans["stdout"], always_hex=always_hex)
    out["stderr"] = format_bytes_field(ans["stderr"], always_hex=always_hex)
    if ans.get("notes"):
        out["notes"] = serialize_notes(ans["notes"], always_hex=always_hex)
    return out


def serialize_model_answer(ans, always_hex=False):
    if ans is None:
        return None
    if ans.get("protocol_error"):
        return {"protocol_error": ans["protocol_error"]}
    if ans.get("outside"):
        return {"outside": True, "reason": ans.get("reason", "")}
    out = {
        "ok": ans["ok"],
        "lines": [format_bytes_field(line, always_hex=always_hex) for line in ans["lines"]],
    }
    if ans.get("sent"):
        out["sent"] = [
            {"pane": pid, **format_bytes_field(data, always_hex=always_hex)}
            for pid, data in ans["sent"]
        ]
    if ans.get("notes"):
        out["notes"] = serialize_notes(ans["notes"], always_hex=always_hex)
    if not ans["ok"]:
        out["error"] = format_bytes_field(ans["error"], always_hex=always_hex)
    return out


def pick_weighted(rng, table):
    total = sum(weight for _, weight in table)
    roll = rng.randrange(total)
    acc = 0
    for item, weight in table:
        acc += weight
        if roll < acc:
            return item
    return table[-1][0]


def checkshell(path_bytes, prog_name=b"tmux"):
    if not path_bytes or not path_bytes.startswith(b"/"):
        return False
    base = path_bytes.rsplit(b"/", 1)[-1]
    prog = prog_name[1:] if prog_name.startswith(b"-") else prog_name
    if base == prog:
        return False
    try:
        return os.access(path_bytes, os.X_OK)
    except OSError:
        return False


def compute_startup_shell(env_shell, prog_name=b"tmux"):
    if env_shell is not None and checkshell(env_shell, prog_name):
        return env_shell
    try:
        pw_shell = os.fsencode(pwd.getpwuid(os.getuid()).pw_shell)
        if checkshell(pw_shell, prog_name):
            return pw_shell
    except KeyError:
        pass
    return b"/bin/sh"


def parse_guard_line(line):
    for tag in (b"%begin ", b"%end ", b"%error "):
        if line.startswith(tag):
            parts = line.split(b" ")
            if len(parts) == 4 and parts[2].isdigit() and parts[3] in (b"0", b"1"):
                return parts[0], int(parts[2]), parts[3]
    return None


def normalize_notes_map(notes_map, num_clients):
    nums = []
    for lines in notes_map.values():
        for ln in lines:
            parsed = parse_guard_line(ln)
            if parsed is not None:
                nums.append(parsed[1])
    base = min(nums) if nums else 0
    out = {}
    all_ids = set(range(num_clients)) | set(notes_map.keys())
    for cid in sorted(all_ids):
        norm = []
        detach_run = []
        for ln in notes_map.get(cid, ()):
            parsed = parse_guard_line(ln)
            if parsed is not None:
                if detach_run:
                    detach_run.sort()
                    norm.extend(detach_run)
                    detach_run = []
                tag, num, flag = parsed
                norm.append(tag + b" * " + str(num - base).encode("ascii") + b" " + flag)
            elif ln.startswith(b"%client-detached "):
                detach_run.append(ln)
            else:
                if detach_run:
                    detach_run.sort()
                    norm.extend(detach_run)
                    detach_run = []
                norm.append(ln)
        if detach_run:
            detach_run.sort()
            norm.extend(detach_run)
        out[cid] = norm
    return out


def notes_match(tmux_notes, model_notes, num_clients):
    t_norm = normalize_notes_map(tmux_notes or {}, num_clients)
    m_norm = normalize_notes_map(model_notes or {}, num_clients)
    return t_norm == m_norm


def answers_match(tmux_ans, model_ans):
    if model_ans is None or model_ans.get("protocol_error"):
        return False
    if tmux_ans.get("timeout"):
        return False
    if model_ans.get("raw_stdout"):
        model_stdout = b"".join(model_ans["lines"])
    else:
        model_stdout = b"".join(line + b"\n" for line in model_ans["lines"])
    if tmux_ans["stdout"] != model_stdout:
        return False
    tmux_ok = tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b""
    if tmux_ok:
        return bool(model_ans["ok"])
    if model_ans["ok"] or tmux_ans["exit"] == 0:
        return False
    return strip_trailing_nl(tmux_ans["stderr"]) == model_ans["error"]


def query_coverage(exe):
    done = subprocess.run(
        [str(exe)],
        input="coverage\n",
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
    )
    if done.returncode != 0:
        raise RuntimeError(f"coverage query failed: {done.stderr.strip()}")
    cov = {}
    for line in done.stdout.splitlines():
        parts = line.split(" ", 3)
        if len(parts) < 3:
            continue
        name, alias, status = parts[0], parts[1], parts[2]
        detail = parts[3] if len(parts) > 3 else ""
        cov[name] = {"alias": None if alias == "-" else alias, "status": status, "detail": detail}
    return cov


def session_id_to_proto(session_id):
    if session_id is None or session_id == "-":
        return "-"
    s = str(session_id)
    if s.startswith("$"):
        s = s[1:]
    return s


class ServerModel:
    def __init__(self, exe):
        self.exe = str(exe)
        self.proc = None
        self.start()

    def start(self):
        self.proc = subprocess.Popen(
            [self.exe],
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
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

    def send_ok(self, line):
        self.proc.stdin.write(line + "\n")
        self.proc.stdin.flush()
        out = self.proc.stdout.readline()
        if not out:
            raise RuntimeError(f"model exited on: {line[:80]}")
        resp = out.rstrip("\r\n")
        if resp != "ok":
            raise RuntimeError(f"unexpected model response {resp!r} for: {line[:80]}")

    def reset(self, shell_bytes, editor_bytes, global_env=()):
        editor_tok = "none" if editor_bytes is None else encode_hex(editor_bytes)
        parts = ["reset", encode_hex(shell_bytes), editor_tok]
        parts.extend(encode_hex(assignment) for assignment in global_env)
        self.send_ok(" ".join(parts))

    def set_notes(self, enabled):
        self.send_ok("notes on" if enabled else "notes off")

    def add_file(self, path_bytes, contents_bytes):
        self.send_ok(f"file {encode_hex(to_bytes(path_bytes))} {encode_hex(to_bytes(contents_bytes))}")

    def set_caller(self, client_spec, directory, home):
        c_tok = "-" if client_spec is None or client_spec == "-" else str(client_spec)
        d_tok = "-" if directory is None else encode_hex(to_bytes(directory))
        h_tok = "-" if home is None else encode_hex(to_bytes(home))
        self.send_ok(f"caller {c_tok} {d_tok} {h_tok}")

    def set_caller_env(self, client_spec, env_dict):
        c_tok = "-" if client_spec is None or client_spec == "-" else str(client_spec)
        parts = ["caller-env", c_tok]
        for k, v in sorted(env_dict.items()):
            parts.append(encode_hex(f"{k}={v}".encode("utf-8")))
        self.send_ok(" ".join(parts))

    def add_client(self, name_bytes, session_id, utf8=True):
        sid = session_id_to_proto(session_id)
        verb = "client" if utf8 else "client-bytes"
        line = f"{verb} {encode_hex(name_bytes)} {sid}"
        self.proc.stdin.write(line + "\n")
        self.proc.stdin.flush()
        out = self.proc.stdout.readline()
        if not out:
            raise RuntimeError(f"model exited on: {line[:80]}")
        resp = out.rstrip("\r\n")
        parts = resp.split(" ")
        if len(parts) != 2 or parts[0] != "ok" or not parts[1].isdigit():
            raise RuntimeError(f"unexpected model response {resp!r} for: {line[:80]}")
        return int(parts[1])

    def state(self):
        self.proc.stdin.write("state\n")
        self.proc.stdin.flush()
        lines = []
        while True:
            raw = self.proc.stdout.readline()
            if not raw:
                raise RuntimeError("model exited during state")
            ln = raw.rstrip("\r\n")
            if ln == ".":
                break
            lines.append(ln)
        return "\n".join(lines)

    def _read_command_reply(self, req_tag):
        header = self.proc.stdout.readline()
        if not header:
            raise RuntimeError(f"model exited on {req_tag}")
        stripped = header.rstrip("\r\n")
        if stripped.startswith("rejected "):
            return {"outside": True, "reason": "invariant", "rejection": stripped[9:]}
        if stripped == "outside":
            return {"outside": True, "reason": ""}
        if stripped.startswith("outside "):
            return {"outside": True, "reason": stripped[8:]}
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
            raise RuntimeError(f"bad model response: {stripped!r}")
        if count < 0:
            raise RuntimeError(f"negative line count: {count}")
        lines = []
        for _ in range(count):
            raw = self.proc.stdout.readline()
            if not raw:
                raise RuntimeError("model exited mid-output")
            lines.append(decode_hex(raw.rstrip("\r\n")))
        sent = []
        notes = {}
        raw_stdout = False
        while True:
            raw = self.proc.stdout.readline()
            if not raw:
                raise RuntimeError("model exited before terminator")
            ln = raw.rstrip("\r\n")
            if ln == ".":
                break
            sp = ln.split(" ")
            if len(sp) == 3 and sp[0] == "sent":
                sent.append((int(sp[1]), decode_hex(sp[2])))
            elif len(sp) == 3 and sp[0] == "note":
                cid = int(sp[1])
                line = decode_hex(sp[2])
                if line.startswith(b"%message "):
                    notes.setdefault(cid, []).extend(line.split(b"\n"))
                else:
                    notes.setdefault(cid, []).append(line)
            elif ln == "stdout-raw":
                raw_stdout = True
            else:
                raise RuntimeError(f"unexpected model trailer: {ln!r}")
        if ok:
            return {"ok": True, "lines": lines, "sent": sent, "notes": notes, "raw_stdout": raw_stdout}
        return {"ok": False, "lines": lines, "error": err, "sent": sent, "notes": notes, "raw_stdout": raw_stdout}

    def run(self, client_spec, argv):
        c_tok = "-" if client_spec is None or client_spec == "-" else str(client_spec)
        parts = ["run", c_tok]
        parts.extend(encode_hex(to_bytes(arg)) for arg in argv)
        req = " ".join(parts)
        self.proc.stdin.write(req + "\n")
        self.proc.stdin.flush()
        return self._read_command_reply("run")

    def text(self, client_spec, text_bytes):
        c_tok = "-" if client_spec is None or client_spec == "-" else str(client_spec)
        req = f"text {c_tok} {encode_hex(to_bytes(text_bytes))}"
        self.proc.stdin.write(req + "\n")
        self.proc.stdin.flush()
        return self._read_command_reply("text")

    def alert_activity(self, pane_id):
        self.proc.stdin.write(f"alert-activity {int(pane_id)}\n")
        self.proc.stdin.flush()
        return self._read_command_reply("alert-activity")

    def alert_bell(self, pane_id):
        self.proc.stdin.write(f"alert-bell {int(pane_id)}\n")
        self.proc.stdin.flush()
        return self._read_command_reply("alert-bell")

    def alert_tick(self, seconds):
        self.proc.stdin.write(f"alert-tick {int(seconds)}\n")
        self.proc.stdin.flush()
        return self._read_command_reply("alert-tick")

    def disconnect(self, client_id):
        self.proc.stdin.write(f"disconnect {int(client_id)}\n")
        self.proc.stdin.flush()
        return self._read_command_reply("disconnect")

    def submit_event(self, name_bytes):
        self.proc.stdin.write(f"event {encode_hex(to_bytes(name_bytes))}\n")
        self.proc.stdin.flush()
        return self._read_command_reply("event")


def parse_ctrl_issuer_lines(raw_lines):
    out_lines = []
    err_lines = []
    note_lines = []
    rc = 0
    in_bid = None
    block = []
    for ln in raw_lines:
        if in_bid is None:
            parsed = parse_guard_line(ln)
            if parsed is not None and parsed[0] == b"%begin":
                in_bid = ln.split(b" ")[1:]
                block = []
                note_lines.append(ln)
            else:
                note_lines.append(ln)
        else:
            if ln == b"%end " + b" ".join(in_bid):
                out_lines.extend(block)
                note_lines.append(ln)
                in_bid = None
                block = []
            elif ln == b"%error " + b" ".join(in_bid):
                rc = 1
                if len(block) == 1 and block[0].startswith(b"parse error: "):
                    note_lines.append(block[0])
                    err_lines.append(block[0][13:])
                elif len(block) == 1:
                    err_lines.append(block[0])
                elif len(block) > 1:
                    out_lines.extend(block[:-1])
                    err_lines.append(block[-1])
                note_lines.append(ln)
                in_bid = None
                block = []
            else:
                block.append(ln)
    if in_bid is not None:
        out_lines.extend(block)
    stdout_bytes = b"".join(x + b"\n" for x in out_lines)
    stderr_bytes = b"".join(x + b"\n" for x in err_lines)
    return rc, stdout_bytes, stderr_bytes, note_lines


class TmuxServer:
    def __init__(
        self,
        binary,
        scratch_dir,
        *,
        shell_path="/bin/sh",
        editor=None,
        work_sub="work",
        cli_env_extra=None,
        tz_utc=False,
    ):
        self.binary = binary
        self.binary_bytes = binary.encode("utf-8")
        self.prog_name = os.path.basename(binary).encode("utf-8")
        self.scratch_dir = Path(scratch_dir).resolve()
        self.socket_path = self.scratch_dir / "s"
        self.home = self.scratch_dir / "home"
        self.tmpdir = self.scratch_dir / "tmp"
        self.workdir = self.scratch_dir / work_sub
        self.confdir = self.scratch_dir / "conf"
        self.home.mkdir(parents=True, exist_ok=True)
        self.tmpdir.mkdir(parents=True, exist_ok=True)
        self.workdir.mkdir(parents=True, exist_ok=True)
        self.confdir.mkdir(parents=True, exist_ok=True)
        self.env = {
            "HOME": str(self.home),
            "TMUX_TMPDIR": str(self.tmpdir),
            "PATH": os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin"),
            "LANG": "C.UTF-8",
            "LC_ALL": "C.UTF-8",
            "TERM": "xterm-256color",
            "SHELL": shell_path,
        }
        if editor is not None:
            self.env["EDITOR"] = editor
        if tz_utc:
            self.env["TZ"] = "UTC"
        self.cli_env_extra = dict(cli_env_extra or {})
        self.cli_env = dict(self.env)
        self.cli_env.update(self.cli_env_extra)
        self.shell_bytes = compute_startup_shell(shell_path.encode("utf-8"), self.prog_name)
        self.editor_bytes = None if editor is None else editor.encode("utf-8")
        self.clients = []
        self.server_pid = None
        self.timed_out = False
        self.sync_seq = 0
        self.baseline_global_env = set()
        self.baseline_global_env_names = set()
        self.model_global_env = set()

    def _run_raw(self, argv_bytes, start=False, timeout=15):
        cmd = [self.binary_bytes, b"-u"]
        if not start:
            cmd.append(b"-N")
        cmd.extend([b"-S", os.fsencode(self.socket_path), b"-f", b"/dev/null"])
        cmd.extend(to_bytes(a) for a in argv_bytes)
        use_env = self.env if start else self.cli_env
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                stdin=subprocess.DEVNULL,
                env=use_env,
                cwd=str(self.workdir),
                timeout=timeout,
            )
            return {
                "exit": proc.returncode,
                "stdout": proc.stdout,
                "stderr": proc.stderr,
                "timeout": False,
            }
        except subprocess.TimeoutExpired as exc:
            self.timed_out = True
            return {
                "exit": -1,
                "stdout": exc.stdout or b"",
                "stderr": (exc.stderr or b"") + b"timeout\n",
                "timeout": True,
            }

    def start_empty(self):
        res = self._run_raw(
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
                b"automatic-rename",
                b"off",
                b";",
                b"display-message",
                b"-p",
                b"#{pid}",
            ],
            start=True,
            timeout=30,
        )
        if res["exit"] != 0:
            err = res["stderr"].decode("utf-8", "replace").strip()
            raise RuntimeError(f"failed to start tmux server: {err}")
        pid_txt = res["stdout"].strip()
        if pid_txt.isdigit():
            self.server_pid = int(pid_txt)
        env_res = self.run_cli([b"show-environment", b"-g"])
        if env_res["exit"] == 0:
            self.baseline_global_env = set(env_res["stdout"].splitlines())
            self.model_global_env = {ln for ln in self.baseline_global_env if ln.startswith(b"TZ=")}
            self.baseline_global_env_names = {
                ln.split(b"=", 1)[0] for ln in self.baseline_global_env if b"=" in ln
            }

    def run_cli(self, argv_bytes, timeout=15):
        return self._run_raw(argv_bytes, start=False, timeout=timeout)

    def alive(self, quiet=False):
        if self.timed_out:
            return False
        if quiet and self.server_pid is not None and self.server_pid > 1:
            try:
                os.kill(self.server_pid, 0)
            except OSError:
                return False
            return True
        res = self._run_raw([b"show-options", b"-sv", b"exit-empty"], start=False, timeout=10)
        return res["exit"] == 0

    def _close_client_obj(self, client_obj):
        client_obj["alive"] = False
        client_obj["buf"].clear()
        proc = client_obj.get("proc")
        client_obj["proc"] = None
        if proc is None:
            return
        try:
            if proc.stdin is not None and not proc.stdin.closed:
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

    def close_all_clients(self):
        for c in list(self.clients):
            self._close_client_obj(c)
        self.clients.clear()

    def _close_stdin_obj(self, client_obj):
        proc = client_obj.get("proc")
        if proc is None or proc.stdin is None:
            return
        try:
            proc.stdin.close()
        except OSError:
            pass

    def _drain_until_eof(self, client_obj, lines, timeout=1.0):
        proc = client_obj.get("proc")
        if proc is None or proc.stdout is None:
            return
        self._close_stdin_obj(client_obj)
        buf = client_obj["buf"]
        fd = proc.stdout.fileno()
        deadline = time.monotonic() + timeout
        while True:
            while b"\n" in buf:
                idx = buf.find(b"\n")
                lines.append(bytes(buf[:idx]))
                del buf[: idx + 1]
            rem = deadline - time.monotonic()
            if rem <= 0:
                break
            try:
                ready, _, _ = select.select([fd], [], [], rem)
            except (OSError, ValueError):
                break
            if not ready:
                break
            try:
                chunk = os.read(fd, 4096)
            except OSError:
                break
            if not chunk:
                if buf:
                    lines.append(bytes(buf))
                    buf.clear()
                break
            buf.extend(chunk)

    def _wait_ctrl_issuer_cmd(self, client_obj, timeout=10.0):
        proc = client_obj.get("proc")
        if proc is None or proc.stdout is None:
            return [], True, False
        buf = client_obj["buf"]
        fd = proc.stdout.fileno()
        lines = []
        in_bid = None
        in_flag = None
        deadline = time.monotonic() + timeout
        while True:
            while b"\n" in buf:
                idx = buf.find(b"\n")
                ln = bytes(buf[:idx])
                del buf[: idx + 1]
                lines.append(ln)
                if in_bid is None:
                    if ln == b"%exit" or ln.startswith(b"%exit "):
                        self._drain_until_eof(client_obj, lines, timeout=1.0)
                        self._close_client_obj(client_obj)
                        return lines, True, False
                    parsed = parse_guard_line(ln)
                    if parsed is not None and parsed[0] == b"%begin":
                        in_bid = ln.split(b" ")[1:]
                        in_flag = parsed[2]
                else:
                    if ln == b"%end " + b" ".join(in_bid) or ln == b"%error " + b" ".join(in_bid):
                        was_top = in_flag == b"1"
                        in_bid = None
                        in_flag = None
                        if was_top:
                            return lines, False, False
            rem = deadline - time.monotonic()
            if rem <= 0:
                self.timed_out = True
                return lines, False, True
            try:
                ready, _, _ = select.select([fd], [], [], rem)
            except (OSError, ValueError):
                self._close_client_obj(client_obj)
                return lines, True, False
            if not ready:
                self.timed_out = True
                return lines, False, True
            try:
                chunk = os.read(fd, 4096)
            except OSError:
                self._close_client_obj(client_obj)
                return lines, True, False
            if not chunk:
                if buf:
                    lines.append(bytes(buf))
                    buf.clear()
                self._close_client_obj(client_obj)
                return lines, True, False
            buf.extend(chunk)

    def _wait_clients_gone(self, exited_names, timeout=0.5):
        if not exited_names:
            return
        want = set(exited_names)
        deadline = time.monotonic() + timeout
        while True:
            res = self.run_cli([b"list-clients", b"-F", b"#{client_name}"], timeout=5)
            if res.get("exit") != 0:
                return
            cur = set(res["stdout"].splitlines())
            if not (want & cur):
                return
            if time.monotonic() >= deadline:
                return
            time.sleep(0.005)

    def _sync_collect_client(self, client_obj, timeout=10.0):
        proc = client_obj.get("proc")
        if proc is None or proc.stdout is None:
            return [], True, False
        buf = client_obj["buf"]
        fd = proc.stdout.fileno()
        lines = []
        waiting = client_obj.get("waiting", False)
        while True:
            try:
                ready, _, _ = select.select([fd], [], [], 0.03 if waiting else 0.0)
            except (OSError, ValueError):
                ready = []
            if not ready:
                break
            try:
                chunk = os.read(fd, 4096)
            except OSError:
                chunk = b""
            if not chunk:
                while b"\n" in buf:
                    idx = buf.find(b"\n")
                    lines.append(bytes(buf[:idx]))
                    del buf[: idx + 1]
                if buf:
                    lines.append(bytes(buf))
                    buf.clear()
                self._close_client_obj(client_obj)
                return lines, True, False
            buf.extend(chunk)
        saw_exit = False
        while b"\n" in buf:
            idx = buf.find(b"\n")
            ln = bytes(buf[:idx])
            del buf[: idx + 1]
            lines.append(ln)
            if ln == b"%exit" or ln.startswith(b"%exit "):
                saw_exit = True
        if saw_exit or proc.poll() is not None:
            self._drain_until_eof(client_obj, lines, timeout=1.0)
            self._close_client_obj(client_obj)
            return lines, True, False
        if waiting:
            return lines, False, False
        self.sync_seq += 1
        tok = f"__SYNC_{self.sync_seq}__".encode("ascii")
        try:
            proc.stdin.write(b"display-message -p -l " + tok + b"\n")
            proc.stdin.flush()
        except OSError:
            self._drain_until_eof(client_obj, lines, timeout=1.0)
            self._close_client_obj(client_obj)
            return lines, True, False
        in_bid = None
        blk = []
        deadline = time.monotonic() + timeout
        while True:
            while b"\n" in buf:
                idx = buf.find(b"\n")
                ln = bytes(buf[:idx])
                del buf[: idx + 1]
                lines.append(ln)
                if in_bid is None:
                    if ln == b"%exit" or ln.startswith(b"%exit "):
                        self._drain_until_eof(client_obj, lines, timeout=0.5)
                        self._close_client_obj(client_obj)
                        return lines, True, False
                    parsed = parse_guard_line(ln)
                    if parsed is not None and parsed[0] == b"%begin":
                        in_bid = ln.split(b" ")[1:]
                        blk = []
                else:
                    if ln == b"%end " + b" ".join(in_bid) or ln == b"%error " + b" ".join(in_bid):
                        if blk == [tok]:
                            return lines[:-3], False, False
                        in_bid = None
                        blk = []
                    else:
                        blk.append(ln)
            rem = deadline - time.monotonic()
            if rem <= 0:
                self.timed_out = True
                return lines, False, True
            try:
                ready, _, _ = select.select([fd], [], [], rem)
            except (OSError, ValueError):
                self._close_client_obj(client_obj)
                return lines, True, False
            if not ready:
                self.timed_out = True
                return lines, False, True
            try:
                chunk = os.read(fd, 4096)
            except OSError:
                self._close_client_obj(client_obj)
                return lines, True, False
            if not chunk:
                if buf:
                    lines.append(bytes(buf))
                    buf.clear()
                self._close_client_obj(client_obj)
                return lines, True, False
            buf.extend(chunk)

    def drain_all_clients(self, passes=1):
        for _ in range(passes):
            still = []
            for c in self.clients:
                _, exited, _ = self._sync_collect_client(c, timeout=5.0)
                if not exited and c["alive"]:
                    still.append(c)
            self.clients = still

    def attach_ctrl(self, session_id, flags="no-output", utf8=True, cwd=None, env_extra=None):
        before_names = set(self.run_cli([b"list-clients", b"-F", b"#{client_name}"])["stdout"].splitlines())
        cdir = Path(cwd) if cwd is not None else self.workdir
        cdir.mkdir(parents=True, exist_ok=True)
        cenv = dict(self.env)
        if not utf8:
            cenv["LANG"] = "C"
            cenv["LC_ALL"] = "C"
        if env_extra:
            cenv.update(env_extra)
        cmd = [self.binary]
        if utf8:
            cmd.append("-u")
        cmd.extend([
            "-N",
            "-S",
            str(self.socket_path),
            "-f",
            "/dev/null",
            "-C",
            "attach-session",
            "-E",
            "-t",
            session_id,
            "-f",
            flags,
        ])
        proc = subprocess.Popen(
            cmd,
            env=cenv,
            cwd=str(cdir),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.DEVNULL,
            bufsize=0,
        )
        cobj = {
            "proc": proc,
            "buf": bytearray(),
            "name": b"",
            "session": session_id,
            "flags": flags,
            "utf8": utf8,
            "cwd": cdir,
            "env": cenv,
            "alive": True,
        }
        bid = None
        lines = []
        fd = proc.stdout.fileno()
        deadline = time.monotonic() + 10.0
        while True:
            while b"\n" in cobj["buf"]:
                idx = cobj["buf"].find(b"\n")
                ln = bytes(cobj["buf"][:idx])
                del cobj["buf"][: idx + 1]
                if bid is None:
                    if ln.startswith(b"%begin "):
                        parts = ln.split(b" ")
                        if len(parts) >= 4 and parts[3] == b"0":
                            bid = b" ".join(parts[1:4])
                    continue
                if ln == b"%end " + bid:
                    bid = b"DONE"
                    break
                if ln == b"%error " + bid:
                    self._close_client_obj(cobj)
                    raise RuntimeError(f"failed to attach control client: {lines!r}")
                lines.append(ln)
            if bid == b"DONE":
                break
            rem = deadline - time.monotonic()
            if rem <= 0:
                self._close_client_obj(cobj)
                raise RuntimeError("control client attach timeout")
            ready, _, _ = select.select([fd], [], [], rem)
            if not ready:
                self._close_client_obj(cobj)
                raise RuntimeError("control client attach timeout")
            chunk = os.read(fd, 4096)
            if not chunk:
                self._close_client_obj(cobj)
                raise RuntimeError(f"control client exited during attach: {lines!r}")
            cobj["buf"].extend(chunk)
        after_names = self.run_cli([b"list-clients", b"-F", b"#{client_name}"])["stdout"].splitlines()
        new_names = [n for n in after_names if n not in before_names]
        cname = new_names[0] if new_names else (after_names[-1] if after_names else f"ctrl{len(self.clients)}".encode("ascii"))
        cobj["name"] = cname
        self.clients.append(cobj)
        self.drain_all_clients()
        return cname

    def run_step(self, client_spec, step_kind, payload, collect_notes=True, timeout=10.0, waiting_client=None):
        before_clients = list(self.clients)
        for idx, client in enumerate(before_clients):
            client["waiting"] = idx == waiting_client
        notes = {}
        if step_kind in ("alert_activity", "alert_bell"):
            pane_b = payload["pane"].encode("ascii")
            capture_pane = [b"capture-pane", b"-p", b"-S", b"-", b"-t", pane_b]

            def observe(argv):
                for idx, client in enumerate(before_clients):
                    if not client["alive"]:
                        continue
                    line, _ = quote_ctrl_argv(argv)
                    try:
                        client["proc"].stdin.write(line + b"\n")
                        client["proc"].stdin.flush()
                    except OSError:
                        self._close_client_obj(client)
                        continue
                    lines, _, _ = self._wait_ctrl_issuer_cmd(client, timeout=10)
                    _, stdout, _, notices = parse_ctrl_issuer_lines(lines)
                    if collect_notes:
                        notes.setdefault(idx, []).extend(ln for ln in notices if parse_guard_line(ln) is None)
                    return stdout
                return self.run_cli(argv, timeout=10)["stdout"]

            if step_kind == "alert_activity":
                before_cap = observe(capture_pane)
                before_count = before_cap.count(b"x")
                res = self.run_cli([b"send-keys", b"-t", pane_b, b"-l", b"x"], timeout=max(15, int(timeout)))
                if res.get("exit") == 0 and not res.get("timeout"):
                    deadline = time.monotonic() + 0.5
                    while time.monotonic() < deadline:
                        cur_cap = observe(capture_pane)
                        if cur_cap.count(b"x") > before_count:
                            break
                        time.sleep(0.005)
                    observe([b"has-session"])
            else:
                marker = f"b{payload['tag']}".encode("ascii")
                hex_args = [b"07"] + [f"{b:02x}".encode("ascii") for b in marker] + [b"0a"]
                res = self.run_cli([b"send-keys", b"-t", pane_b, b"-H", *hex_args], timeout=max(15, int(timeout)))
                if res.get("exit") == 0 and not res.get("timeout"):
                    deadline = time.monotonic() + 0.5
                    while time.monotonic() < deadline:
                        cur_cap = observe(capture_pane)
                        if any(ln.strip() == marker for ln in cur_cap.splitlines()):
                            break
                        time.sleep(0.005)
                    observe([b"has-session"])
            if collect_notes and before_clients and not res.get("timeout"):
                alive_pairs = []
                exited_names = []
                synced_once = False
                for idx, cobj in enumerate(before_clients):
                    clines, exited, timed_out = self._sync_collect_client(cobj, timeout=timeout)
                    if not exited and not timed_out and cobj["alive"] and not synced_once:
                        synced_once = True
                        extra, exited, timed_out = self._sync_collect_client(cobj, timeout=timeout)
                        clines.extend(extra)
                    notes.setdefault(idx, []).extend(clines)
                    if timed_out:
                        res["timeout"] = True
                    if not exited and cobj["alive"]:
                        alive_pairs.append((idx, cobj))
                    elif cobj.get("name"):
                        exited_names.append(cobj["name"])
                if exited_names and alive_pairs and not res.get("timeout"):
                    self._wait_clients_gone(exited_names)
                    final_pairs = []
                    for idx, cobj in alive_pairs:
                        extra, exited, timed_out = self._sync_collect_client(cobj, timeout=timeout)
                        notes[idx].extend(extra)
                        if timed_out:
                            res["timeout"] = True
                        if not exited and cobj["alive"]:
                            final_pairs.append((idx, cobj))
                    alive_pairs = final_pairs
                self.clients = [cobj for _, cobj in alive_pairs]
            res["notes"] = notes
            return res
        if step_kind == "attach":
            before_names = set(self.run_cli([b"list-clients", b"-F", b"#{client_name}"])["stdout"].splitlines())
            cmd = [os.fsencode(self.binary), b"-u", b"-N", b"-S", os.fsencode(self.socket_path),
                   b"-f", b"/dev/null", b"-C", *payload]
            proc = subprocess.Popen(cmd, env=self.env, cwd=str(self.workdir),
                                    stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                    stderr=subprocess.DEVNULL, bufsize=0)
            cobj = {"proc": proc, "buf": bytearray(), "name": b"", "session": "",
                    "flags": "no-output", "utf8": True, "cwd": self.workdir, "env": dict(self.env), "alive": True}
            fd = proc.stdout.fileno()
            deadline = time.monotonic() + timeout
            while b"%session-changed " not in cobj["buf"]:
                rem = deadline - time.monotonic()
                if rem <= 0:
                    self._close_client_obj(cobj)
                    self.timed_out = True
                    return {"exit": -1, "stdout": b"", "stderr": b"attach timeout\n", "timeout": True, "notes": {}}
                ready, _, _ = select.select([fd], [], [], rem)
                if not ready:
                    self._close_client_obj(cobj)
                    self.timed_out = True
                    return {"exit": -1, "stdout": b"", "stderr": b"attach timeout\n", "timeout": True, "notes": {}}
                chunk = os.read(fd, 4096)
                if not chunk:
                    break
                cobj["buf"].extend(chunk)
            ilines, iexited, itimed = self._sync_collect_client(cobj, timeout=timeout)
            if not iexited and not itimed and cobj["alive"]:
                extra, iexited, post_timed = self._sync_collect_client(cobj, timeout=timeout)
                ilines.extend(extra)
                if post_timed:
                    itimed = True
            after_names = self.run_cli([b"list-clients", b"-F", b"#{client_name}"])["stdout"].splitlines()
            new_names = [n for n in after_names if n not in before_names]
            cobj["name"] = new_names[0] if new_names else (after_names[-1] if after_names else f"ctrl{len(before_clients)}".encode("ascii"))
            if cobj["alive"]:
                self.clients.append(cobj)
            rc, stdout_bytes, stderr_bytes, inotes = parse_ctrl_issuer_lines(ilines)
            notes[len(before_clients)] = inotes
            if itimed:
                self.timed_out = True
                return {"exit": -1, "stdout": stdout_bytes, "stderr": stderr_bytes + b"timeout\n",
                        "timeout": True, "notes": notes}
            return {"exit": rc, "stdout": stdout_bytes, "stderr": stderr_bytes, "timeout": False, "notes": notes}
        if client_spec is None or client_spec == "-" or step_kind == "disconnect":
            if step_kind == "disconnect":
                self._close_client_obj(before_clients[int(client_spec)])
                res = {"exit": 0, "stdout": b"", "stderr": b"", "timeout": False}
            else:
                res = self.run_cli(payload, timeout=max(15, int(timeout)))
            if collect_notes and before_clients and not res.get("timeout"):
                alive_pairs = []
                exited_names = []
                synced_once = False
                for idx, cobj in enumerate(before_clients):
                    clines, exited, timed_out = self._sync_collect_client(cobj, timeout=timeout)
                    if not exited and not timed_out and cobj["alive"] and not synced_once:
                        synced_once = True
                        extra, exited, timed_out = self._sync_collect_client(cobj, timeout=timeout)
                        clines.extend(extra)
                    notes[idx] = clines
                    if timed_out:
                        res["timeout"] = True
                    if not exited and cobj["alive"]:
                        alive_pairs.append((idx, cobj))
                    elif cobj.get("name"):
                        exited_names.append(cobj["name"])
                if exited_names and alive_pairs and not res.get("timeout"):
                    self._wait_clients_gone(exited_names)
                    final_pairs = []
                    for idx, cobj in alive_pairs:
                        extra, exited, timed_out = self._sync_collect_client(cobj, timeout=timeout)
                        notes[idx].extend(extra)
                        if timed_out:
                            res["timeout"] = True
                        if not exited and cobj["alive"]:
                            final_pairs.append((idx, cobj))
                    alive_pairs = final_pairs
                self.clients = [cobj for _, cobj in alive_pairs]
            res["notes"] = notes
            return res
        cid = int(client_spec)
        if cid < 0 or cid >= len(before_clients):
            raise RuntimeError(f"invalid control client index {cid}")
        issuer = before_clients[cid]
        if step_kind == "text":
            line_bytes = to_bytes(payload)
        else:
            line_bytes, _ = quote_ctrl_argv(payload, allow_chains=True)
        try:
            issuer["proc"].stdin.write(line_bytes + b"\n")
            issuer["proc"].stdin.flush()
        except OSError:
            self._close_client_obj(issuer)
            self.clients = [c for c in before_clients if c["alive"]]
            return {
                "exit": -1,
                "stdout": b"",
                "stderr": b"control write failed\n",
                "timeout": False,
                "notes": {},
            }
        stripped = line_bytes.strip()
        if stripped and not stripped.startswith(b"#"):
            pre_lines, iexited, itimed = self._wait_ctrl_issuer_cmd(issuer, timeout=timeout)
        else:
            pre_lines, iexited, itimed = [], False, False
        alive_by_idx = {}
        exited_names = []
        if not iexited and not itimed and issuer["alive"]:
            post_lines, iexited, post_timed = self._sync_collect_client(issuer, timeout=timeout)
            if post_timed:
                itimed = True
            ilines = pre_lines + post_lines
        else:
            ilines = pre_lines
        if not iexited and issuer["alive"]:
            alive_by_idx[cid] = issuer
        elif issuer.get("name"):
            exited_names.append(issuer["name"])
        for idx, cobj in enumerate(before_clients):
            if idx == cid:
                continue
            if itimed:
                if cobj["alive"]:
                    alive_by_idx[idx] = cobj
                continue
            clines, exited, timed_out = self._sync_collect_client(cobj, timeout=timeout)
            notes[idx] = clines
            if timed_out:
                itimed = True
            if not exited and cobj["alive"]:
                alive_by_idx[idx] = cobj
            elif cobj.get("name"):
                exited_names.append(cobj["name"])
        if exited_names and alive_by_idx and not itimed:
            self._wait_clients_gone(exited_names)
            for idx in sorted(list(alive_by_idx.keys())):
                cobj = alive_by_idx[idx]
                extra, exited, timed_out = self._sync_collect_client(cobj, timeout=timeout)
                if idx == cid:
                    ilines.extend(extra)
                else:
                    notes[idx].extend(extra)
                if timed_out:
                    itimed = True
                if exited or not cobj["alive"]:
                    del alive_by_idx[idx]
        rc, stdout_bytes, stderr_bytes, inotes = parse_ctrl_issuer_lines(ilines)
        notes[cid] = inotes
        self.clients = [alive_by_idx[idx] for idx in sorted(alive_by_idx.keys())]
        if itimed:
            self.timed_out = True
            return {
                "exit": -1,
                "stdout": stdout_bytes,
                "stderr": stderr_bytes + b"timeout\n",
                "timeout": True,
                "notes": notes,
            }
        return {
            "exit": rc,
            "stdout": stdout_bytes,
            "stderr": stderr_bytes,
            "timeout": False,
            "notes": notes,
        }

    def stop(self):
        self.close_all_clients()
        if not self.timed_out:
            try:
                self._run_raw([b"kill-server"], start=False, timeout=5)
            except OSError:
                pass
        if self.server_pid is None or self.server_pid <= 1:
            return
        deadline = time.monotonic() + 2
        while time.monotonic() < deadline:
            try:
                os.kill(self.server_pid, 0)
            except OSError:
                return
            time.sleep(0.05)
        try:
            os.kill(self.server_pid, signal.SIGKILL)
        except OSError:
            pass


def apply_dump_omissions(fmt, omit_vars, dump_name=None):
    if not omit_vars:
        return fmt
    out = fmt
    for spec in omit_vars:
        if ":" in spec:
            scope, var = spec.split(":", 1)
            if dump_name != scope:
                continue
        else:
            var = spec
        if var in MARK_FORMAT_FLAGS:
            out = mask_mark_format(out.encode("ascii"), (var,)).decode("ascii")
        else:
            out = out.replace(f"#{{n:{var}}}:#{{{var}}}", "0:")
            out = out.replace(f"#{{{var}}}", "")
    return out


def cmd_is_covered(coverage, name):
    if coverage is None:
        return True
    row = coverage.get(name)
    return row is not None and row["status"] != "outside"


def parse_cmd_args(argv):
    flags = set()
    flag_vals = {}
    pos = []
    if not argv:
        return flags, flag_vals, pos
    canon = resolve_command_name(argv[0])
    val_flags = CMD_VALUE_FLAGS.get(canon, "t")
    after_dd = False
    idx = 1
    while idx < len(argv):
        raw = argv[idx]
        s = raw.decode("utf-8", "replace") if isinstance(raw, bytes) else str(raw)
        if not after_dd and s == "--":
            after_dd = True
            idx += 1
            continue
        if not after_dd and len(s) >= 2 and s[0] == "-":
            pos_in_tok = 1
            while pos_in_tok < len(s):
                ch = s[pos_in_tok]
                flags.add(ch)
                if ch in val_flags:
                    if pos_in_tok + 1 < len(s):
                        flag_vals.setdefault(ch, []).append(s[pos_in_tok + 1:])
                        break
                    if idx + 1 < len(argv):
                        idx += 1
                        nxt = argv[idx]
                        ns = nxt.decode("utf-8", "replace") if isinstance(nxt, bytes) else str(nxt)
                        flag_vals.setdefault(ch, []).append(ns)
                    break
                pos_in_tok += 1
            idx += 1
            continue
        pos.append(s)
        idx += 1
    return flags, flag_vals, pos


def parse_short_flags_and_pos(argv):
    flags, _flag_vals, pos = parse_cmd_args(argv)
    return flags, pos


def is_ephemeral_spawn(argv):
    if not argv:
        return False
    canon = resolve_command_name(argv[0])
    if canon not in ("new-session", "new-window", "split-window", "respawn-pane", "respawn-window"):
        return False
    _flags, _flag_vals, pos = parse_cmd_args(argv)
    if not pos:
        return False
    if len(pos) == 1:
        parts = pos[0].split()
        if not parts:
            return False
        head = parts[0]
        if head in ("sh", "/bin/sh") and len(parts) == 1:
            return False
        return head not in PERSISTENT_SPAWN_CMDS
    head = pos[0]
    if head in ("sh", "/bin/sh") and len(pos) == 1:
        return False
    return head not in PERSISTENT_SPAWN_CMDS


def extract_step_subcmds(step_kind, payload, allow_chains=True):
    if step_kind in ("alert_activity", "alert_bell", "disconnect"):
        return []
    if step_kind == "text":
        return text_to_approx_subcmds(payload)
    return split_argv_chain(payload) if allow_chains else [payload]


def needs_coverage_probe(step_kind, payload, coverage, allow_chains):
    subs = extract_step_subcmds(step_kind, payload, allow_chains=allow_chains)
    if len(subs) != 1 or not subs[0]:
        return True
    name = resolve_command_name(subs[0][0])
    return coverage.get(name, {}).get("status") != "modelled"


def run_model_probe(model, client, kind, payload, notes):
    model.set_notes(notes)
    try:
        if kind == "disconnect":
            result = model.disconnect(client)
        else:
            result = model.text(client, payload) if kind == "text" else model.run(client, payload)
    except (OSError, RuntimeError, ValueError) as exc:
        result = {"protocol_error": str(exc)}
        model.restart()
    model.set_notes(False)
    return result


def is_readonly_step(step_kind, payload, allow_chains=True, has_active_hooks=False):
    if step_kind in ("alert_activity", "alert_bell", "disconnect"):
        return False
    if has_active_hooks:
        return False
    subs = extract_step_subcmds(step_kind, payload, allow_chains=allow_chains)
    if not subs:
        return True
    for sub in subs:
        if not sub:
            continue
        canon = resolve_command_name(sub[0])
        if canon in READ_ONLY_CMDS:
            continue
        if canon == "select-pane":
            flags, _ = parse_short_flags_and_pos(sub)
            if "g" in flags and not (flags & {"P", "m", "M", "l"}):
                continue
        return False
    return True


def load_skip_known(path):
    if not path:
        return []
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(data, list):
        raise ValueError("skip-known file must contain a JSON list")
    return data


def collect_omit_dump_vars(skip_rules):
    omit = []
    for rule in skip_rules:
        if rule.get("remembered_session_gone") or rule.get("marked_winlink_reuse"):
            continue
        for var in rule.get("omit_dump_vars", ()):
            if var not in omit:
                omit.append(var)
    return omit


def active_omit_dump_vars(skip_rules, dump_name, fallback_omit_vars=(), mark_reuse=False):
    if not skip_rules:
        return list(fallback_omit_vars), []
    omit = []
    hits = []
    for rule in skip_rules:
        vars_ = rule.get("omit_dump_vars", ())
        if not vars_:
            continue
        if rule.get("remembered_session_gone") or (rule.get("marked_winlink_reuse") and not mark_reuse):
            continue
        matched_scope = False
        for var in vars_:
            if ":" in var:
                scope, _ = var.split(":", 1)
                if scope != dump_name:
                    continue
            matched_scope = True
            if var not in omit:
                omit.append(var)
        if matched_scope:
            rid = rule.get("id", "omit")
            if rid not in hits:
                hits.append(rid)
    return omit, hits


def collect_skip_dumps(skip_rules):
    out = set()
    for rule in skip_rules:
        for name in rule.get("skip_dumps", ()):
            out.add(name)
    return out


def skip_target_client(state, client_spec, target=None):
    clients = state["clients"]
    if target is not None:
        return next((client for client in clients if client["name"] == target.removesuffix(":")), None)
    if client_spec not in (None, "-"):
        names = state["client_names"]
        index = int(client_spec)
        if 0 <= index < len(names):
            return next((client for client in clients if client["name"] == names[index]), None)
    elif len(clients) == 1:
        return clients[0]
    return None


def remembered_session_gone(state, client_spec, flags, flag_vals):
    if state is None or flags.intersection(("n", "p", "T")):
        return False
    client = skip_target_client(state, client_spec, flag_vals.get("c", [None])[-1])
    return client is not None and client.get("last_session_reuse", False)


MARK_DEFAULT_SOURCE = frozenset(("join-pane", "move-pane", "swap-pane", "swap-window"))
MARK_FORMAT_FLAGS = frozenset(("window_flags", "window_raw_flags"))
MARK_FORMAT_COMMANDS = frozenset((
    "display-message", "list-sessions", "list-windows", "list-panes", "list-clients",
    "list-buffers", "list-keys", "list-commands", "show-options", "show-window-options",
    "show-hooks", "new-session", "new-window", "new-pane", "split-window", "break-pane",
))


def mask_mark_format(fmt, variables):
    for variable in variables:
        name = variable.encode("ascii")
        if variable in MARK_FORMAT_FLAGS:
            if variable == "window_flags":
                fmt = re.sub(rb"(?<!#)((?:##)*)#F", rb"\1#{window_flags}", fmt)
            modifier = b"s/M//:"
        else:
            fmt = re.sub(rb"(?<!#)((?:##)*#\{\?)" + name + rb"(?=,)", rb"\1#{l:0}", fmt)
            modifier = b"l:"
        pattern = rb"(?<!#)((?:##)*#\{)([^#{}:,?]+:)?" + name + rb"(?=\})"

        def replace(match):
            modifiers = match[2].removesuffix(b":") + b";" if match[2] else b""
            return match[1] + modifiers + modifier + (name if variable in MARK_FORMAT_FLAGS else b"0")

        fmt = re.sub(pattern, replace, fmt)
    return fmt


def mark_format_variables(rule):
    return tuple(dict.fromkeys(field.split(":", 1)[-1] for field in rule["omit_dump_vars"]))


def mark_format_args(sub):
    name = resolve_command_name(sub[0])
    if name not in MARK_FORMAT_COMMANDS:
        return []
    flags, values, pos = parse_cmd_args(sub)
    if name == "display-message" and "l" in flags:
        return []
    return values.get("F", []) + values.get("f", []) + (pos if name == "display-message" else [])


def mask_mark_step(rule, kind, payload, allow_chains):
    if not rule or kind not in ("argv", "text"):
        return payload
    subs = extract_step_subcmds(kind, payload, allow_chains=allow_chains)
    variables = mark_format_variables(rule)
    formats = {}
    for sub in subs:
        for arg in mark_format_args(sub):
            value = arg.encode("utf-8")
            normalized = mask_mark_format(value, variables)
            if normalized != value:
                formats[value] = normalized
    if not formats:
        return payload
    if kind == "text":
        for original, normalized in formats.items():
            payload = payload.replace(original, normalized)
        return payload
    return [formats.get(arg, arg) for arg in payload]


def omit_final_mark_reply(rule, sub, tmux_ans, model_ans):
    if resolve_command_name(sub[0]) != "display-message":
        return tmux_ans, model_ans
    flags, _, _ = parse_cmd_args(sub)
    formats = mark_format_args(sub)
    fields = {"#{" + v + "}" for v in mark_format_variables(rule) if v not in MARK_FORMAT_FLAGS}
    if "p" not in flags or len(formats) != 1 or formats[0] not in fields:
        return tmux_ans, model_ans
    output = tmux_ans["stdout"]
    if tmux_ans["exit"] != 0 or not model_ans.get("ok") or not output.endswith(b"\n"):
        return tmux_ans, model_ans
    prefix, sep, line = output[:-1].rpartition(b"\n")
    lines = model_ans["lines"]
    if line not in (b"0", b"1") or not lines or lines[-1] not in (b"0", b"1") or model_ans.get("raw_stdout"):
        return tmux_ans, model_ans
    return {**tmux_ans, "stdout": prefix + sep}, {**model_ans, "lines": lines[:-1]}


def uses_mark_target(sub):
    name = resolve_command_name(sub[0])
    flags, values, _ = parse_cmd_args(sub)
    return (
        any(values.get(flag, [None])[-1] in ("~", "{marked}") for flag in ("s", "t"))
        or (name in MARK_DEFAULT_SOURCE and "s" not in flags and not (name == "swap-pane" and flags & {"U", "D"}))
    )


def marked_window_links(view, window):
    return {(link["session"], link["index"]) for link in all_winlinks(view) if link["window"] == window}


def follow_foreign_link(foreign, before, after):
    if foreign is None:
        return None
    sid, index = foreign
    prior = sorted(i for s, i in before if s == sid)
    current = sorted(i for s, i in after if s == sid)
    if len(prior) == len(current) and index in prior:
        return sid, current[prior.index(index)]
    return foreign if foreign in after else None


def observe_mark_relink(server, view, history, commands):
    if history is None or history["active"]:
        return
    relinks = [index for index, name in enumerate(commands) if name in ("link-window", "move-window", "break-pane")]
    if not relinks:
        return
    mark = history["mark"]
    before = marked_window_links(view, mark["window"])
    if history["foreign"] in before and relinks[-1] == 0:
        return
    reply = server.run_cli([b"list-windows", b"-a", b"-F", b"#{session_id}:#{window_index}:#{window_id}"])
    if reply["exit"] != 0:
        return
    after = set()
    for line in reply["stdout"].decode("ascii").splitlines():
        sid, idx, wid = line.split(":")
        if wid == mark["window"]:
            after.add((sid, int(idx)))
    if follow_foreign_link(history["foreign"], before, after) is None:
        history["active"] = any(sid == mark["session"] for sid, _ in after - before)


def update_mark_link_history(before, after, history, commands):
    if history is not None and history["active"]:
        return history
    if after["marked_set"]:
        return None
    if "link-window" in commands and before["marked"] is not None:
        mark = before["marked"]
        window = mark["window"]
        new_links = marked_window_links(after, window) - marked_window_links(before, window)
        foreign = {link for link in new_links if link[0] != mark["session"]}
        if len(foreign) == 1:
            history = {"mark": mark, "foreign": foreign.pop(), "active": False}
    if history is not None:
        mark = history["mark"]
        pane = after["panes"].get(mark["pane"])
        if mark["session"] not in after["sessions_by_id"] or pane is None or pane["window"] != mark["window"]:
            return None
        window = mark["window"]
        history["foreign"] = follow_foreign_link(
            history["foreign"], marked_window_links(before, window), marked_window_links(after, window),
        )
    return history


def replaces_marked_link(state, client_spec, flags, flag_vals):
    if state is None or not state["marked_set"] or flags.intersection(("a", "b", "S")):
        return False
    target = flag_vals.get("t", [""])[-1]
    if not target or "." in target:
        return False
    name, colon, window = target.partition(":")
    if not colon:
        if not name.startswith("@"):
            return False
        links = [link for link in all_winlinks(state) if link["window"] == name]
        return len(links) == 1 and links[0]["marked"]
    if name:
        sess = next((s for s in state["sessions"] if name in (s["id"], s["name"], "=" + s["name"])), None)
    else:
        client = skip_target_client(state, client_spec)
        sessions = state["sessions"]
        sess = state["sessions_by_id"].get(client["session"]) if client else (
            sessions[0] if len(sessions) == 1 else None
        )
    if sess is None or not window:
        return False
    links = sess["winlinks"]
    if not links:
        return False
    if window in ("{start}", "^"):
        index = min(link["index"] for link in links)
    elif window in ("{end}", "$"):
        index = max(link["index"] for link in links)
    elif window in ("{last}", "!"):
        index = next(iter(sess["stack"]), None)
    elif window[0] in "+-" and (len(window) == 1 or window[1:].isascii() and window[1:].isdigit()):
        offset = int(window[1:] or "1")
        if offset == 0:
            return False
        index = sess["current_window"] + (offset if window[0] == "+" else -offset)
    elif window.isascii() and window.isdigit():
        index = int(window)
    else:
        if window.startswith("@"):
            matching = [link for link in links if link["window"] == window]
            if len(matching) > 1:
                matching = [link for link in matching if link["active"]] or matching[:1]
        else:
            exact = window.startswith("=")
            pattern = window[1:] if exact else window
            matching = [link for link in links if link["name"] == pattern]
            if not matching and not exact:
                matching = [link for link in links if link["name"].startswith(pattern)]
        return len(matching) == 1 and matching[0]["marked"]
    return any(link["index"] == index and link["marked"] for link in links)


def matches_skip_rule(rule, client_spec, step_kind, payload, state, files=(), allow_chains=True, notes_only=False):
    if bool(rule.get("notes_only")) != notes_only:
        return False
    if rule.get("marked_winlink_reuse"):
        if state is None or not state.get("mark_reuse"):
            return False
        subs = extract_step_subcmds(step_kind, payload, allow_chains=allow_chains)
        for _, contents in files:
            subs.extend(text_to_approx_subcmds(contents))
        return any(uses_mark_target(sub) for sub in subs if sub)
    if not notes_only:
        if rule.get("omit_dump_vars") and not rule.get("cmd") and not rule.get("any_arg_contains") and not rule.get("text_contains"):
            return False
        if rule.get("skip_dumps") and not rule.get("cmd") and not rule.get("any_arg_contains") and not rule.get("text_contains"):
            return False
    cl_want = rule.get("client")
    is_ctrl = client_spec is not None and client_spec != "-"
    if cl_want == "ctrl" and not is_ctrl:
        return False
    if cl_want == "cli" and is_ctrl:
        return False
    if rule.get("step_kind") and rule["step_kind"] != step_kind:
        return False
    if rule.get("has_sessions") is True and (state is None or not state.get("sessions")):
        return False
    if rule.get("has_sessions") is False and state is not None and state.get("sessions"):
        return False
    if rule.get("has_marked") is True and (state is None or not state.get("marked_set")):
        return False
    if rule.get("has_buffers") is True and (state is None or not state.get("buffers")):
        return False
    if rule.get("has_ctrl") is True and (state is None or not any(s.get("attached", 0) > 0 for s in state.get("sessions", []))):
        return False
    if rule.get("has_nondefault_size") is True:
        if state is None:
            return False
        nondef = any(
            (c.get("width"), c.get("height")) not in ((80, 24), (80, None), (None, None))
            for c in state.get("clients", [])
        ) or any(
            (w.get("width"), w.get("height")) != (80, 24)
            for w in state.get("windows", {}).values()
        )
        if not nondef:
            return False
    if rule.get("has_inactive_window") is True:
        if state is None:
            return False
        has_inact = any(
            not wl.get("active", False)
            for s in state.get("sessions", [])
            for wl in s.get("winlinks", [])
        ) or any(
            w.get("linked_sessions", 1) > 1
            for w in state.get("windows", {}).values()
        )
        if not has_inact:
            return False
    if rule.get("has_per_window_size") is True:
        if state is None or not state.get("has_per_window_size"):
            return False
    if rule.get("has_non_utf8_client") is True:
        if state is None or not any("UTF-8" not in c.get("flags", "") for c in state.get("clients", [])):
            return False
    min_sess = rule.get("min_sessions")
    if min_sess is not None and (state is None or len(state.get("sessions", [])) < min_sess):
        return False
    min_clients = rule.get("min_clients")
    if min_clients is not None and (state is None or len(state.get("clients", [])) < min_clients):
        return False
    if rule.get("has_dup_window_name") is True:
        has_dup = False
        if state is not None:
            for s in state.get("sessions", []):
                names = [wl.get("name") for wl in s.get("winlinks", [])]
                if len(names) != len(set(names)):
                    has_dup = True
                    break
        if not has_dup:
            return False
    if step_kind in ("alert_activity", "alert_bell"):
        raw_text = f"{step_kind} {payload['pane']}"
    else:
        raw_text = (
            payload.decode("utf-8", "replace")
            if step_kind == "text"
            else " ".join(to_bytes(x).decode("utf-8", "replace") for x in payload)
        )
    if files:
        raw_text += "\n" + "\n".join(c.decode("utf-8", "replace") for _, c in files)
    tc = rule.get("text_contains", [])
    if tc and not all(needle in raw_text for needle in tc):
        return False
    any_tc = rule.get("any_text_contains", [])
    if any_tc and not any(needle in raw_text for needle in any_tc):
        return False
    if (
        not rule.get("cmd")
        and not rule.get("flags")
        and not rule.get("any_flag")
        and not rule.get("no_flag")
        and not rule.get("args_contains")
        and not rule.get("any_arg_contains")
        and not rule.get("args_exact")
        and not rule.get("pos_exact")
        and not rule.get("flag_arg_contains")
        and not rule.get("flag_arg_exact")
        and not rule.get("flag_arg_startswith")
        and rule.get("min_positionals") is None
        and rule.get("max_positionals") is None
    ):
        return bool(tc or any_tc or cl_want or rule.get("step_kind") or rule.get("has_ctrl") is not None)
    subs = extract_step_subcmds(step_kind, payload, allow_chains=allow_chains)
    for _, fcontent in files:
        subs.extend(text_to_approx_subcmds(fcontent))
    if rule.get("is_chained") is True and len(subs) <= 1:
        return False
    def sub_matches(sub):
        canon = resolve_command_name(sub[0])
        want_cmd = rule.get("cmd")
        if want_cmd is not None:
            if isinstance(want_cmd, list):
                if canon not in want_cmd:
                    return False
            elif canon != want_cmd:
                return False
        flags, flag_vals, pos = parse_cmd_args(sub)
        if rule.get("replaces_marked_link") and not replaces_marked_link(state, client_spec, flags, flag_vals):
            return False
        if rule.get("remembered_session_gone") and not remembered_session_gone(state, client_spec, flags, flag_vals):
            return False
        req_flags = rule.get("flags", [])
        if any(f not in flags for f in req_flags):
            return False
        any_flag = rule.get("any_flag", [])
        if any_flag and not any(f in flags for f in any_flag):
            return False
        no_flag = rule.get("no_flag", [])
        if any(f in flags for f in no_flag):
            return False
        flag_arg_contains = rule.get("flag_arg_contains", {})
        if flag_arg_contains:
            for fk, needles in flag_arg_contains.items():
                vals = flag_vals.get(fk, [])
                if not any(any(n in v for n in needles) for v in vals):
                    return False
        flag_arg_exact = rule.get("flag_arg_exact", {})
        if flag_arg_exact:
            for fk, needles in flag_arg_exact.items():
                vals = flag_vals.get(fk, [])
                if not any(v in needles for v in vals):
                    return False
        flag_arg_startswith = rule.get("flag_arg_startswith", {})
        if flag_arg_startswith:
            for fk, needles in flag_arg_startswith.items():
                vals = flag_vals.get(fk, [])
                if not any(any(v.startswith(n) for n in needles) for v in vals):
                    return False
        if rule.get("min_positionals") is not None and len(pos) < rule["min_positionals"]:
            return False
        if rule.get("max_positionals") is not None and len(pos) > rule["max_positionals"]:
            return False
        texts = [a.decode("utf-8", "replace") if isinstance(a, bytes) else str(a) for a in sub]
        all_sub = rule.get("args_contains", [])
        if any(not any(needle in t for t in texts) for needle in all_sub):
            return False
        any_sub = rule.get("any_arg_contains", [])
        if any_sub and not any(any(needle in t for t in texts) for needle in any_sub):
            return False
        exact_args = rule.get("args_exact", [])
        if any(needle not in texts for needle in exact_args):
            return False
        pos_exact = rule.get("pos_exact", [])
        if pos_exact and not any(p in pos_exact for p in pos):
            return False
        return True

    if rule.get("replaces_marked_link") or rule.get("remembered_session_gone"):
        return bool(subs and subs[0] and sub_matches(subs[0]))
    return any(sub_matches(sub) for sub in subs if sub)


def step_matches_skip_rules(skip_rules, client_spec, step_kind, payload, state, files=(), allow_chains=True, notes_only=False):
    for rule in skip_rules:
        if matches_skip_rule(
            rule,
            client_spec,
            step_kind,
            payload,
            state,
            files=files,
            allow_chains=allow_chains,
            notes_only=notes_only,
        ):
            return rule.get("id", rule.get("cmd", "rule"))
    return None


def parse_meta_dump(stdout_bytes, view):
    st = server_observe.Stream(stdout_bytes)
    while not st.eof():
        tag = st.read_until(b":")
        if tag == b"M":
            view["next_session_id"] = st.read_until(b":").decode("ascii")
            view["server_sessions"] = st.read_int(b":")
            mset = st.read_until(b"\n")
            view["marked_set"] = mset == b"1"
        else:
            raise ValueError(f"unexpected tag in meta dump: {tag!r}")


def parse_sessions_dump(stdout_bytes, view):
    st = server_observe.Stream(stdout_bytes)
    while not st.eof():
        tag = st.read_until(b":")
        if tag == b"S":
            sid = st.read_until(b":").decode("ascii")
            sname = st.read_lstr(b":")
            win_count = st.read_int(b":")
            cur_widx = st.read_int(b":")
            max_widx = st.read_int(b":")
            stack_raw = st.read_lstr(b":")
            stack = [int(x) for x in stack_raw.split(",") if x]
            s_marked = st.read_bool(b":")
            attached = st.read_int(b":")
            _many_att = st.read_bool(b":")
            _att_list = st.read_lstr(b":")
            grouped = st.read_bool(b":")
            group = st.read_lstr(b":")
            _gsize = st.read_opt_int(b":")
            _gatt = st.read_opt_int(b":")
            _gmany = st.read_until(b":")
            _gatt_list = st.read_lstr(b":")
            _glist = st.read_lstr(b":")
            _spath = st.read_lstr(b":")
            _af = st.read_bool(b":")
            _bf = st.read_bool(b":")
            _sf = st.read_bool(b":")
            _al = st.read_lstr(b":")
            _als = st.read_lstr(b":")
            _sact = st.read_until(b":")
            _sfmt = st.read_until(b"\n")
            sobj = {
                "id": sid,
                "name": sname,
                "windows_count": win_count,
                "current_window": cur_widx,
                "max_window_index": max_widx,
                "stack": stack,
                "marked": s_marked,
                "attached": attached,
                "grouped": grouped,
                "group": group if grouped else None,
                "winlinks": [],
            }
            view["sessions"].append(sobj)
            view["sessions_by_id"][sid] = sobj
        else:
            raise ValueError(f"unexpected tag in sessions dump: {tag!r}")


def parse_buffers_dump(stdout_bytes, view):
    st = server_observe.Stream(stdout_bytes)
    while not st.eof():
        tag = st.read_until(b":")
        if tag == b"B":
            raw_bname = st.read_lbytes(b":")
            bname = server_observe.encode_bytes(raw_bname)
            bsize = st.read_int(b":")
            _bsample = st.read_lstr(b":")
            _bfull = st.read_lstr(b"\n")
            view["buffers"].append({"name": bname, "raw_name": raw_bname, "size": bsize})
        else:
            raise ValueError(f"unexpected tag in buffers dump: {tag!r}")


def parse_keys_dump(stdout_bytes, view):
    st = server_observe.Stream(stdout_bytes)
    while not st.eof():
        tag = st.read_until(b":")
        if tag == b"K":
            ktbl = st.read_lstr(b":")
            kstr = st.read_lstr(b":")
            _krep = st.read_bool(b":")
            _knote = st.read_lstr(b":")
            _kcmd = st.read_lstr(b"\n")
            view["key_tables"].setdefault(ktbl, []).append(kstr)
        else:
            raise ValueError(f"unexpected tag in keys dump: {tag!r}")


def parse_windows_dump(stdout_bytes, view):
    st = server_observe.Stream(stdout_bytes)
    while not st.eof():
        tag = st.read_until(b":")
        if tag == b"W":
            sid = st.read_until(b":").decode("ascii")
            widx = st.read_int(b":")
            wid = st.read_until(b":").decode("ascii")
            wname = st.read_lstr(b":")
            ww = st.read_int(b":")
            wh = st.read_int(b":")
            _cw = st.read_opt_int(b":")
            _ch = st.read_opt_int(b":")
            _mw = st.read_opt_int(b":")
            _mh = st.read_opt_int(b":")
            wact = st.read_bool(b":")
            wlast = st.read_bool(b":")
            _wstart = st.read_bool(b":")
            _wend = st.read_bool(b":")
            _wsidx = st.read_int(b":")
            wmark = st.read_bool(b":")
            _waf = st.read_bool(b":")
            _wbf = st.read_bool(b":")
            _wsf = st.read_bool(b":")
            wzoom = st.read_bool(b":")
            wlinked = st.read_bool(b":")
            wlsess = st.read_int(b":")
            _wasess = st.read_int(b":")
            _wacli = st.read_int(b":")
            _waclist = st.read_lstr(b":")
            _wpanes = st.read_int(b":")
            _wmodal = st.read_until(b":")
            _wflags = st.read_lstr(b":")
            _wrflags = st.read_lstr(b":")
            _wfmt = st.read_until(b":")
            layout_v2 = st.read_lstr(b":")
            _vis_v2 = st.read_lstr(b"\n")
            sobj = view["sessions_by_id"].get(sid)
            if sobj is not None:
                sobj["winlinks"].append({
                    "session": sid,
                    "index": widx,
                    "window": wid,
                    "name": wname,
                    "active": wact,
                    "last": wlast,
                    "marked": wmark,
                })
            if wid not in view["windows"]:
                view["windows"][wid] = {
                    "id": wid,
                    "name": wname,
                    "width": ww,
                    "height": wh,
                    "zoomed": wzoom,
                    "linked": wlinked,
                    "linked_sessions": wlsess,
                    "layout_v2": layout_v2,
                    "panes": [],
                    "active_pane": None,
                    "last_pane": None,
                }
        else:
            raise ValueError(f"unexpected tag in windows dump: {tag!r}")


def parse_panes_dump(stdout_bytes, view):
    st = server_observe.Stream(stdout_bytes)
    seen_pane_wids = {}
    while not st.eof():
        tag = st.read_until(b":")
        if tag == b"P":
            sid = st.read_until(b":").decode("ascii")
            widx = st.read_int(b":")
            wid = st.read_until(b":").decode("ascii")
            pid = st.read_until(b":").decode("ascii")
            pidx = st.read_int(b":")
            pleft = st.read_int(b":")
            ptop = st.read_int(b":")
            _pright = st.read_int(b":")
            _pbot = st.read_int(b":")
            _px = st.read_int(b":")
            _py = st.read_int(b":")
            pw = st.read_int(b":")
            ph = st.read_int(b":")
            _puw = st.read_opt_int(b":")
            _puh = st.read_opt_int(b":")
            _pat_top = st.read_bool(b":")
            _pat_bot = st.read_bool(b":")
            _pat_left = st.read_bool(b":")
            _pat_right = st.read_bool(b":")
            _pz = st.read_opt_int(b":")
            pact = st.read_bool(b":")
            plast = st.read_bool(b":")
            pmark = st.read_bool(b":")
            _pmset = st.read_bool(b":")
            pfloat = st.read_bool(b":")
            pmodal = st.read_bool(b":")
            pzoom = st.read_bool(b":")
            _pinoff = st.read_bool(b":")
            _psync = st.read_bool(b":")
            _ppipe = st.read_bool(b":")
            _pflags = st.read_lstr(b":")
            _pfmt = st.read_until(b":")
            _pscmd = st.read_lstr(b":")
            _pspath = st.read_lstr(b"\n")
            sobj = view["sessions_by_id"].get(sid)
            marked_link = sobj is not None and sobj["marked"] and any(
                link["index"] == widx and link["marked"] for link in sobj["winlinks"]
            )
            if pmark and marked_link:
                view["marked"] = {
                    "session": sid,
                    "window": wid,
                    "index": widx,
                    "pane": pid,
                }
            first_key = seen_pane_wids.setdefault(wid, (sid, widx))
            if first_key == (sid, widx):
                pobj = {
                    "id": pid,
                    "index": pidx,
                    "window": wid,
                    "session": sid,
                    "window_index": widx,
                    "left": pleft,
                    "top": ptop,
                    "width": pw,
                    "height": ph,
                    "active": pact,
                    "last": plast,
                    "marked": pmark,
                    "floating": pfloat,
                    "modal": pmodal,
                    "zoomed": pzoom,
                    "input_off": _pinoff,
                    "start_command": _pscmd,
                }
                view["windows"][wid]["panes"].append(pobj)
                view["panes"][pid] = pobj
                if pact:
                    view["windows"][wid]["active_pane"] = pid
                if plast:
                    view["windows"][wid]["last_pane"] = pid
        else:
            raise ValueError(f"unexpected tag in panes dump: {tag!r}")


def parse_clients_dump(stdout_bytes, view, omitted=()):
    st = server_observe.Stream(stdout_bytes)
    chunks = []
    last_end = 0
    while not st.eof():
        tag = st.read_until(b":")
        if tag == b"C":
            cname = st.read_lstr(b":")
            csid = st.read_until(b":").decode("ascii")
            csess = st.read_lstr(b":")
            last_start = st.pos
            clast = st.read_lstr(b":")
            if cname in omitted:
                chunks.extend((stdout_bytes[last_end:last_start], b"0::"))
                last_end = st.pos
            cflags = st.read_lstr(b":")
            cktab = st.read_lstr(b":")
            cwidth = st.read_opt_int(b":")
            cheight = st.read_opt_int(b":")
            cro = st.read_bool(b":")
            _cctrl = st.read_bool(b":")
            _cutf8 = st.read_bool(b":")
            _cpref = st.read_bool(b":")
            _csact = st.read_until(b"\n")
            view["clients"].append({
                "name": cname,
                "session": csid,
                "session_name": csess,
                "last_session": clast,
                "flags": cflags,
                "key_table": cktab,
                "width": cwidth,
                "height": cheight,
                "readonly": cro,
            })
        else:
            raise ValueError(f"unexpected tag in clients dump: {tag!r}")
    chunks.append(stdout_bytes[last_end:])
    return b"".join(chunks)


def track_client_sessions(stdout_bytes, view, previous):
    parse_clients_dump(stdout_bytes, view)
    live = view["sessions_by_id"]
    names = {session["name"]: session["id"] for session in view["sessions"]}
    current = {}
    live_ids = {int(sid.removeprefix("$")) for sid in live}
    latest_live = max(live_ids, default=-1)
    next_id = int(view["next_session_id"].removeprefix("$"))
    before = previous.get("next_id", next_id)
    for client in view["clients"]:
        name = client["name"]
        session = client["session"]
        old_session, old_last, reuse_from = previous.get("clients", {}).get(name, (None, None, None))
        observed = names.get(client["last_session"])
        if session != old_session:
            last = observed
            reuse_from = None
            if observed is None and old_session is not None and old_session not in live:
                last = old_session
                reuse_from = before
        elif old_last is not None and old_last not in live:
            last = old_last
            if reuse_from is None:
                reuse_from = before
        else:
            last = observed if observed is not None else old_last
            reuse_from = None
        client["last_session_reuse"] = reuse_from is not None and reuse_from <= latest_live
        current[name] = (session, last, reuse_from)
    previous.update(clients=current, next_id=next_id)


def update_touched_and_counts(step_kind, payload, files, touched, command_counts, allow_chains=True):
    step_flags = {
        "options": False,
        "opt_scopes": set(),
        "env": False,
        "global_env": False,
        "buffers": False,
        "keys": False,
    }
    if step_kind in ("alert_activity", "alert_bell"):
        command_counts[step_kind] = command_counts.get(step_kind, 0) + 1
        if touched["active_hooks"]:
            touched["options"] = True
            step_flags["options"] = True
            step_flags["opt_scopes"].update(("gsess", "gwin", "sess", "win"))
            step_flags["buffers"] = True
            step_flags["env"] = True
            step_flags["global_env"] = True
        return step_flags
    subs = extract_step_subcmds(step_kind, payload, allow_chains=allow_chains)
    for _, fcontent in files:
        subs.extend(text_to_approx_subcmds(fcontent))
    any_wrapper = bool(files)
    active_hooks = touched["active_hooks"]
    hook_can_fire = any(not h.startswith("after-") and h != "command-error" for h in active_hooks)
    for sub in subs:
        if not sub:
            continue
        canon = resolve_command_name(sub[0])
        key = canon if canon is not None else sub[0].decode("utf-8", "replace")
        command_counts[key] = command_counts.get(key, 0) + 1
        if canon in QUEUE_WRAPPER_CMDS:
            any_wrapper = True
        if canon is not None and f"after-{canon}" in active_hooks:
            hook_can_fire = True
        if canon == "refresh-client":
            _rflags, rvals, _rpos = parse_cmd_args(sub)
            if any("@" in v for v in rvals.get("C", ())):
                touched["per_window_size"] = True
        if canon in OPTION_TOUCH_CMDS:
            touched["options"] = True
            step_flags["options"] = True
            if canon == "set-option":
                flags, _fv, _pos = parse_cmd_args(sub)
                if "s" in flags:
                    step_flags["opt_scopes"].add("server")
                elif "p" in flags:
                    step_flags["opt_scopes"].add("pane")
                elif "w" in flags:
                    if "g" in flags:
                        step_flags["opt_scopes"].add("gwin")
                    else:
                        step_flags["opt_scopes"].add("win")
                    if "U" in flags:
                        step_flags["opt_scopes"].add("pane")
                elif "g" in flags:
                    step_flags["opt_scopes"].update(("gsess", "gwin"))
                else:
                    step_flags["opt_scopes"].update(("sess", "win", "pane"))
            elif canon == "set-window-option":
                flags, _fv, _pos = parse_cmd_args(sub)
                if "g" in flags:
                    step_flags["opt_scopes"].add("gwin")
                else:
                    step_flags["opt_scopes"].add("win")
                if "U" in flags:
                    step_flags["opt_scopes"].add("pane")
            elif canon == "set-hook":
                flags, _fv, pos = parse_cmd_args(sub)
                if "g" in flags:
                    step_flags["opt_scopes"].add("gwin" if "w" in flags else "gsess")
                else:
                    step_flags["opt_scopes"].update(("sess", "win", "pane"))
                if "E" in flags or "R" in flags:
                    hook_can_fire = True
                elif pos:
                    hname = pos[0].split("[", 1)[0]
                    if "u" in flags:
                        touched["active_hooks"].discard(hname)
                    else:
                        touched["active_hooks"].add(hname)
            elif canon in ("rename-window", "resize-window", "select-layout", "next-layout", "previous-layout"):
                step_flags["opt_scopes"].add("win")
            elif canon == "select-pane":
                flags, _fv, _pos = parse_cmd_args(sub)
                if "P" in flags:
                    step_flags["opt_scopes"].add("pane")
                else:
                    step_flags["options"] = bool(step_flags["opt_scopes"])
            else:
                step_flags["opt_scopes"].update(("sess", "win", "pane"))
        if canon in ENV_TOUCH_CMDS:
            if canon == "set-environment":
                flags, _flag_vals, pos = parse_cmd_args(sub)
                if "g" in flags:
                    if pos and pos[0] and "=" not in pos[0]:
                        touched["global_env_vars"].add(pos[0])
                    step_flags["global_env"] = True
                else:
                    if pos and pos[0] and "=" not in pos[0] and pos[0] not in DEFAULT_UPDATE_ENV:
                        touched["session_env_vars"].add(pos[0])
                    touched["env"] = True
                    step_flags["env"] = True
            else:
                _flags, flag_vals, _pos = parse_cmd_args(sub)
                evals = flag_vals.get("e", [])
                if evals:
                    for item in evals:
                        if "=" in item:
                            vn = item.split("=", 1)[0]
                            if vn and vn not in DEFAULT_UPDATE_ENV:
                                touched["session_env_vars"].add(vn)
                    touched["env"] = True
                    step_flags["env"] = True
                elif canon in ("new-session", "attach-session", "switch-client", "kill-session"):
                    step_flags["env"] = True
        if canon in BUF_TOUCH_CMDS:
            touched["buffers"] = True
            step_flags["buffers"] = True
        if canon in KEY_TOUCH_CMDS:
            touched["keys"] = True
            step_flags["keys"] = True
    if "command-error" in active_hooks:
        step_flags["options"] = True
        step_flags["opt_scopes"].add("gsess")
    if any_wrapper or hook_can_fire:
        step_flags["options"] = True
        step_flags["opt_scopes"].update(("gsess", "sess", "win", "pane"))
        step_flags["env"] = True
        step_flags["global_env"] = True
        step_flags["buffers"] = True
    return step_flags


def fetch_model_state(model):
    if model is None:
        return None
    try:
        return model.state()
    except (OSError, RuntimeError, ValueError):
        return None


def compare_dump_step(server, model, dump_name, dump_argv, tmux_only, filter_baseline_env=None,
                      client_comparison=None):
    tmux_res = server.run_cli(dump_argv)
    if tmux_res["exit"] != 0 and not server.alive():
        return {"status": "server_gone", "dump_name": dump_name, "argv": dump_argv, "tmux": tmux_res}
    if filter_baseline_env is not None and tmux_res["exit"] == 0:
        baseline_lines, touched_names = filter_baseline_env
        kept = []
        for ln in tmux_res["stdout"].splitlines():
            vname = ln.split(b"=", 1)[0] if b"=" in ln else (ln[1:] if ln.startswith(b"-") else ln)
            if ln in baseline_lines and vname.decode("utf-8", "replace") not in touched_names:
                continue
            kept.append(ln)
        tmux_res = {
            **tmux_res,
            "stdout": b"".join(x + b"\n" for x in kept),
        }
    omitted = client_comparison(tmux_res["stdout"]) if client_comparison and tmux_res["exit"] == 0 else ()
    if tmux_only:
        return {"status": "ok", "tmux": tmux_res}
    try:
        model_res = model.run("-", dump_argv)
    except (OSError, RuntimeError, ValueError) as exc:
        model.restart()
        return {
            "status": "mismatch",
            "dump_name": dump_name,
            "argv": dump_argv,
            "tmux": tmux_res,
            "model": {"protocol_error": str(exc)},
            "model_state": None,
        }
    if model_res.get("outside"):
        mstate = fetch_model_state(model) if model_res.get("reason") == "invariant" else None
        return {
            "status": "outside",
            "dump_name": dump_name,
            "argv": dump_argv,
            "reason": model_res.get("reason", ""),
            "model_state": mstate,
        }
    tmux_comparison, model_comparison = tmux_res, model_res
    if omitted and model_res["ok"]:
        tmux_comparison = {**tmux_res, "stdout": parse_clients_dump(tmux_res["stdout"], {"clients": []}, omitted)}
        model_stdout = b"".join(line + b"\n" for line in model_res["lines"])
        model_comparison = {
            **model_res,
            "lines": parse_clients_dump(model_stdout, {"clients": []}, omitted).split(b"\n")[:-1],
        }
    if not answers_match(tmux_comparison, model_comparison):
        return {
            "status": "mismatch",
            "dump_name": dump_name,
            "argv": dump_argv,
            "tmux": tmux_res,
            "model": model_res,
            "model_state": fetch_model_state(model),
        }
    return {"status": "ok", "tmux": tmux_res}


def dump_and_compare_state(
    server,
    model,
    touched,
    step_flags,
    had_ctrl,
    tmux_only,
    coverage=None,
    omit_vars=(),
    skip_dumps=frozenset(),
    prev_buffers=(),
    skip_rules=(),
    dump_omitted_counts=None,
    dump_stats=None,
    mark_reuse=False,
):
    dumps_done = 0
    view = {
        "next_session_id": "$0",
        "server_sessions": 0,
        "marked_set": False,
        "top_auto_buffer": None,
        "sessions": [],
        "sessions_by_id": {},
        "windows": {},
        "panes": {},
        "buffers": list(prev_buffers),
        "key_tables": {},
        "clients": [],
        "marked": None,
        "mark_reuse": mark_reuse,
        "has_per_window_size": bool(touched.get("per_window_size")),
        "client_names": [server_observe.encode_bytes(client["name"]) for client in server.clients],
    }

    def fmt_for(base_fmt, name):
        cur_omit, hits = active_omit_dump_vars(skip_rules, name, omit_vars, mark_reuse)
        if dump_omitted_counts is not None:
            for rid in hits:
                dump_omitted_counts[rid] = dump_omitted_counts.get(rid, 0) + 1
        return apply_dump_omissions(base_fmt, cur_omit, name)

    meta_fmt = fmt_for(META_FMT, "meta")
    meta_out = compare_dump_step(
        server, model, "meta", [b"display-message", b"-p", meta_fmt.encode("ascii")], tmux_only
    )
    if meta_out["status"] != "ok":
        return meta_out, None, dumps_done
    dumps_done += 1
    parse_meta_dump(meta_out["tmux"]["stdout"], view)

    sess_fmt = fmt_for(SESS_DUMP_FMT, "sessions")
    sess_out = compare_dump_step(
        server,
        model,
        "sessions",
        [b"list-sessions", b"-O", b"index", b"-F", sess_fmt.encode("ascii")],
        tmux_only,
    )
    if sess_out["status"] != "ok":
        return sess_out, view, dumps_done
    dumps_done += 1
    parse_sessions_dump(sess_out["tmux"]["stdout"], view)

    sids = [s["id"] for s in view["sessions"]]
    wids = []
    pids = []
    if sids:
        win_fmt = fmt_for(WIN_DUMP_FMT, "windows")
        win_out = compare_dump_step(
            server,
            model,
            "windows",
            [b"list-windows", b"-a", b"-F", win_fmt.encode("ascii")],
            tmux_only,
        )
        if win_out["status"] != "ok":
            return win_out, view, dumps_done
        dumps_done += 1
        parse_windows_dump(win_out["tmux"]["stdout"], view)

        pane_fmt = fmt_for(PANE_DUMP_FMT, "panes")
        pane_out = compare_dump_step(
            server,
            model,
            "panes",
            [b"list-panes", b"-a", b"-F", pane_fmt.encode("ascii")],
            tmux_only,
        )
        if pane_out["status"] != "ok":
            return pane_out, view, dumps_done
        dumps_done += 1
        parse_panes_dump(pane_out["tmux"]["stdout"], view)
        wids = sorted(view["windows"].keys(), key=lambda x: int(x[1:]))
        pids = sorted(view["panes"].keys(), key=lambda x: int(x[1:]))

    if (had_ctrl or server.clients) and cmd_is_covered(coverage, "list-clients") and "clients" not in skip_dumps:
        def client_comparison(stdout):
            track_client_sessions(stdout, view, touched["client_sessions"])
            omitted = {c["name"] for c in view["clients"] if c["last_session_reuse"]}
            for rule in skip_rules:
                if rule.get("remembered_session_gone") and "clients:client_last_session" in rule.get("omit_dump_vars", ()):
                    if omitted and dump_omitted_counts is not None:
                        rid = rule["id"]
                        dump_omitted_counts[rid] = dump_omitted_counts.get(rid, 0) + 1
                    return omitted
            return ()

        if dump_stats is not None:
            dump_stats["clients_dumps"] = dump_stats.get("clients_dumps", 0) + 1
        cli_fmt = fmt_for(CLIENT_DUMP_FMT, "clients")
        cli_out = compare_dump_step(
            server,
            model,
            "clients",
            [b"list-clients", b"-O", b"name", b"-F", cli_fmt.encode("ascii")],
            tmux_only,
            client_comparison=client_comparison,
        )
        if cli_out["status"] != "ok":
            return cli_out, view, dumps_done
        dumps_done += 1

    if step_flags["buffers"] and cmd_is_covered(coverage, "list-buffers") and "buffers" not in skip_dumps:
        view["buffers"] = []
        buf_fmt = fmt_for(BUF_DUMP_FMT, "buffers")
        buf_out = compare_dump_step(
            server,
            model,
            "buffers",
            [b"list-buffers", b"-O", b"creation", b"-F", buf_fmt.encode("ascii")],
            tmux_only,
        )
        if buf_out["status"] != "ok":
            return buf_out, view, dumps_done
        dumps_done += 1
        parse_buffers_dump(buf_out["tmux"]["stdout"], view)
        if "buffer_contents" not in skip_dumps and cmd_is_covered(coverage, "show-buffer"):
            for bobj in view["buffers"]:
                raw_bn = bobj.get("raw_name", bobj["name"].encode("utf-8"))
                sb_out = compare_dump_step(
                    server,
                    model,
                    f"buffer_content:{bobj['name']}",
                    [b"show-buffer", b"-b", escape_semi(raw_bn)],
                    tmux_only,
                )
                if sb_out["status"] != "ok":
                    return sb_out, view, dumps_done
                dumps_done += 1

    if step_flags["keys"] and cmd_is_covered(coverage, "list-keys") and "keys" not in skip_dumps:
        key_out = compare_dump_step(
            server,
            model,
            "keys",
            [b"list-keys", b"-F", KEY_DUMP_FMT.encode("ascii")],
            tmux_only,
        )
        if key_out["status"] != "ok":
            return key_out, view, dumps_done
        dumps_done += 1
        parse_keys_dump(key_out["tmux"]["stdout"], view)

    if step_flags["env"] and sids and "env_sessions" not in skip_dumps:
        for sid in sids:
            sb = sid.encode("ascii")
            for suffix, flag_list in (("", [b"-t", sb]), ("_h", [b"-t", sb, b"-h"])):
                es_out = compare_dump_step(
                    server,
                    model,
                    f"env_sess{suffix}:{sid}",
                    [b"show-environment"] + flag_list,
                    tmux_only,
                )
                if es_out["status"] != "ok":
                    return es_out, view, dumps_done
                dumps_done += 1

    if step_flags["global_env"] and "env_global" not in skip_dumps:
        for suffix, flag_list in (("", [b"-g"]), ("_h", [b"-g", b"-h"])):
            eg_out = compare_dump_step(
                server,
                model,
                f"env_global{suffix}",
                [b"show-environment"] + flag_list,
                tmux_only,
                filter_baseline_env=(server.baseline_global_env - server.model_global_env, touched["global_env_vars"]),
            )
            if eg_out["status"] != "ok":
                return eg_out, view, dumps_done
            dumps_done += 1

    if step_flags["options"] and "options" not in skip_dumps:
        scopes = step_flags.get("opt_scopes") or ALL_OPT_SCOPES
        opt_cmds = []
        if "server" in scopes:
            opt_cmds.append(("opt_server", [b"show-options", b"-sH", b"-F", ("OS::" + OPT_FMT_SUFFIX).encode("ascii")]))
        if "gsess" in scopes:
            opt_cmds.append(("opt_gsess", [b"show-options", b"-gH", b"-F", ("OGS::" + OPT_FMT_SUFFIX).encode("ascii")]))
        if "gwin" in scopes:
            opt_cmds.append(("opt_gwin", [b"show-options", b"-gwH", b"-F", ("OGW::" + OPT_FMT_SUFFIX).encode("ascii")]))
        if "sess" in scopes:
            for sid in sids:
                opt_cmds.append((
                    f"opt_sess:{sid}",
                    [b"show-options", b"-H", b"-t", sid.encode("ascii"), b"-F", (f"OSE:{sid}:" + OPT_FMT_SUFFIX).encode("ascii")],
                ))
        if "win" in scopes:
            for wid in wids:
                opt_cmds.append((
                    f"opt_win:{wid}",
                    [b"show-options", b"-wH", b"-t", wid.encode("ascii"), b"-F", (f"OWI:{wid}:" + OPT_FMT_SUFFIX).encode("ascii")],
                ))
        if "pane" in scopes:
            for pid in pids:
                opt_cmds.append((
                    f"opt_pane:{pid}",
                    [b"show-options", b"-pH", b"-t", pid.encode("ascii"), b"-F", (f"OPA:{pid}:" + OPT_FMT_SUFFIX).encode("ascii")],
                ))
        for oname, oargv in opt_cmds:
            o_out = compare_dump_step(server, model, oname, oargv, tmux_only)
            if o_out["status"] != "ok":
                return o_out, view, dumps_done
            dumps_done += 1

    if server.clients:
        server.drain_all_clients(passes=2)
    return {"status": "ok"}, view, dumps_done


def all_winlinks(state):
    out = []
    for s in state["sessions"]:
        out.extend(s["winlinks"])
    return out


def all_panes(state):
    return list(state["panes"].values())


def window_safe_to_remove(state, wid, sid=None):
    for s in state["sessions"]:
        if sid is not None and s["id"] != sid:
            continue
        if s.get("attached", 0) == 0:
            continue
        remaining = [wl for wl in s["winlinks"] if wl["window"] != wid]
        if not remaining:
            return False
    return True


def winlink_safe_to_detach(state, sid, widx):
    s = state["sessions_by_id"].get(sid)
    if s is None or s.get("attached", 0) == 0:
        return True
    return len(s["winlinks"]) > 1


def pane_safe_to_remove(state, pobj):
    w = state["windows"].get(pobj["window"])
    if w is None or len(w["panes"]) > 1:
        return True
    return window_safe_to_remove(state, pobj["window"])


def pick_session_target(rng, state, allow_bad=True, allow_none=True):
    sessions = state["sessions"]
    if not sessions or (allow_bad and rng.random() < 0.14):
        return rng.choice(("$99", "nosuch", "=nosuch", "s*", ""))
    if allow_none and rng.random() < 0.12:
        return None
    s = rng.choice(sessions)
    roll = rng.random()
    if roll < 0.30:
        return s["id"]
    if roll < 0.58:
        return s["name"]
    if roll < 0.74:
        return "=" + s["name"]
    if roll < 0.84 and len(s["name"]) >= 2:
        return s["name"][:2]
    if roll < 0.92 and len(s["name"]) >= 1:
        return s["name"][:1] + "*"
    return rng.choice(("{last}", "{next}", "{previous}"))


def pick_window_target(rng, state, allow_bad=True, allow_none=True, safe_remove=False):
    links = all_winlinks(state)
    if safe_remove:
        safe_links = [wl for wl in links if winlink_safe_to_detach(state, wl["session"], wl["index"]) and window_safe_to_remove(state, wl["window"])]
        if safe_links:
            links = safe_links
        else:
            return "@999"
    if not links or (allow_bad and rng.random() < 0.14):
        base = state["sessions"][0]["name"] if state["sessions"] else "nosuch"
        return rng.choice(("@999", f"{base}:99", "nosuch:0", f"{base}:-foo", f"{base}:+99"))
    if allow_none and not safe_remove and rng.random() < 0.12:
        return None
    wl = rng.choice(links)
    sobj = state["sessions_by_id"][wl["session"]]
    roll = rng.random()
    if safe_remove:
        return f"{wl['session']}:{wl['index']}" if roll < 0.6 else f"{sobj['name']}:{wl['index']}"
    if roll < 0.20:
        return f"{wl['session']}:{wl['index']}"
    if roll < 0.36:
        return f"{sobj['name']}:{wl['index']}"
    if roll < 0.48:
        return wl["window"]
    if roll < 0.58:
        return f"{sobj['name']}:{wl['name']}"
    if roll < 0.66:
        return f"={sobj['name']}:={wl['name']}"
    if roll < 0.74:
        return f"{sobj['name']}:{rng.choice(('!', '^', '$', '+', '-', '+1', '-1'))}"
    if roll < 0.84:
        return f"{sobj['name']}:{rng.choice(('{last}', '{next}', '{previous}', '{start}', '{end}'))}"
    if roll < 0.92:
        return rng.choice(("{last}", "{next}", "{previous}", "{start}", "{end}", "{marked}", ":!", ":^", ":$", ":+", ":-"))
    return sobj["name"]


def pick_winidx_target(rng, state, allow_bad=True, prefer_free=False):
    sessions = state["sessions"]
    if not sessions or (allow_bad and rng.random() < 0.12):
        base = sessions[0]["name"] if sessions else "nosuch"
        return rng.choice(("nosuch:0", f"{base}:0.0", f"{base}:-1", "@999"))
    s = rng.choice(sessions)
    used = {wl["index"] for wl in s["winlinks"]}
    free = [i for i in range(0, 14) if i not in used]
    roll = rng.random()
    if prefer_free and free and roll < 0.55:
        idx = rng.choice(free)
        return f"{s['id']}:{idx}" if rng.random() < 0.5 else f"{s['name']}:{idx}"
    if roll < 0.25:
        return f"{s['name']}:"
    if roll < 0.50 and free:
        idx = rng.choice(free)
        return f"{s['id']}:{idx}"
    if roll < 0.75 and s["winlinks"]:
        wl = rng.choice(s["winlinks"])
        return f"{s['id']}:{wl['index']}" if rng.random() < 0.6 else f"{s['name']}:{wl['name']}"
    if roll < 0.88:
        return f"{s['name']}:{rng.choice(('+', '-', '{end}', '{start}'))}"
    return s["id"]


def pick_pane_target(rng, state, allow_bad=True, allow_none=True, safe_remove=False):
    panes = all_panes(state)
    if safe_remove:
        safe_panes = [p for p in panes if pane_safe_to_remove(state, p)]
        if safe_panes:
            panes = safe_panes
        else:
            return "%999"
    if not panes or (allow_bad and rng.random() < 0.14):
        base = state["sessions"][0]["name"] if state["sessions"] else "nosuch"
        return rng.choice(("%999", f"{base}:0.99", "nosuch:0.0", f"{base}:99.0", "{mouse}"))
    if allow_none and not safe_remove and rng.random() < 0.12:
        return None
    p = rng.choice(panes)
    sobj = state["sessions_by_id"][p["session"]]
    roll = rng.random()
    if safe_remove:
        return p["id"] if roll < 0.65 else f"{p['session']}:{p['window_index']}.{p['index']}"
    if roll < 0.24:
        return p["id"]
    if roll < 0.40:
        return f"{p['session']}:{p['window_index']}.{p['index']}"
    if roll < 0.54:
        return f"{sobj['name']}:{p['window_index']}.{p['index']}"
    if roll < 0.62:
        return f"{p['window']}.{p['index']}"
    if roll < 0.72:
        return f"{sobj['name']}:{p['window_index']}.{rng.choice(('+', '-', '!', '{top}', '{bottom}', '{left}', '{right}', '{top-left}', '{bottom-right}'))}"
    if roll < 0.84:
        return rng.choice((
            "{last}", "{next}", "{previous}", "{marked}",
            "{up-of}", "{down-of}", "{left-of}", "{right-of}",
            "{top}", "{bottom}", "{left}", "{right}",
        ))
    if roll < 0.92:
        return f"{p['session']}:{p['window_index']}"
    return sobj["name"]


def pick_ascii_name(rng, pool, used=None, want_dup=False):
    if want_dup and used:
        return rng.choice(sorted(used))
    for _ in range(12):
        cand = rng.choice(pool)
        if used is None or cand not in used:
            return cand
    return f"n{rng.randrange(1000)}"


def gen_stable_format(rng, row_prefix=""):
    geometry = ("#{window_width}x#{window_height}" if row_prefix
                else "#{window_cell_width}x#{window_cell_height}")
    client_field = "#{client_readonly}" if row_prefix else "#{client_width}"
    template = rng.choice((
        "#{session_id}|#{session_name}|#{session_windows}|#{active_window_index}|#{last_window_index}|#{session_stack}",
        "#{window_id}|#{window_index}|#{window_name}|#{window_width}x#{window_height}|#{window_panes}|#{window_flags}|#{window_stack_index}",
        "#{pane_id}|#{pane_index}|#{pane_left},#{pane_top},#{pane_right},#{pane_bottom}|#{pane_width}x#{pane_height}|#{pane_active}#{pane_last}#{pane_marked}#{pane_marked_set}",
        "#{pane_at_top}#{pane_at_bottom}#{pane_at_left}#{pane_at_right}|#{pane_input_off}|#{pane_synchronized}|#{pane_flags}",
        "#S:#I:#W.#P:#D:#F",
        "#{?window_linked,L:#{window_linked_sessions},U}|#{window_active_sessions}:#{window_active_clients}",
        "#{session_attached}:#{session_attached_list}|#{window_active_clients_list}|" + geometry,
        "#{==:#{window_panes},1}:#{!=:#{session_windows},0}:#{e|+:#{window_width},#{window_height}}:#{e|-:#{pane_width},1}:#{e|*:#{pane_width},#{pane_height}}",
        "#{n:session_name}:#{w:window_name}:#{=3:window_name}:#{p6:session_name}:#{R:ab,3}",
        "#{l:#{session_name}#,a#:b}|#{&&:#{pane_active},#{window_active}}|#{||:#{pane_marked},#{pane_last}}|#{!:#{pane_input_off}}",
        "#{m:w*,#{window_name}}:#{m/i:S*,#{session_name}}:#{?#{m:w*,#{window_name}},Y,N}",
        "#{N/s:s0}:#{N/w:w0}:#{next_session_id}:#{server_sessions}",
        "#{S:#{session_id}=#{session_name}(#{loop_index}/#{loop_last_flag});}",
        "#{W:#{window_index}:#{window_name};,*#{window_index}:#{window_name};}",
        "#{P:#{pane_id};,*#{pane_id};}",
        "#{base-index}|#{pane-base-index}|#{renumber-windows}|#{@u0}",
        "#{V|s:#{environ_name}=#{environ_removed};}",
        "#{O/s:#{option_name}=#{option_value};}",
        "#{client_session}|#{client_control_mode}|" + client_field + "|#{session_active}|#{command}",
    ))
    return row_prefix + template


def gen_filter_expr(rng, row_filters=()):
    filters = (
        "1",
        "0",
        "",
        "#{window_active}",
        "#{pane_active}",
        "#{pane_last}",
        "#{pane_marked}",
        "#{window_linked}",
        "#{window_format}",
        "#{session_format}",
        "#{pane_format}",
        "#{==:#{pane_index},0}",
        "#{!=:#{window_index},0}",
        "#{m:w*,#{window_name}}",
        "#{e|>:#{pane_width},20}",
    )
    return rng.choice(filters[:len(filters) - len(row_filters)] + row_filters)


def gen_session_cmd(rng, state, tracker):
    sessions = state["sessions"]
    existing_names = {s["name"] for s in sessions}
    if not sessions or (len(sessions) < 4 and rng.random() < 0.34):
        argv = ["new-session", "-d"]
        if rng.random() < 0.80:
            want_dup = bool(existing_names) and rng.random() < 0.16
            sname = pick_ascii_name(rng, ASCII_SESSION_NAMES, existing_names, want_dup=want_dup)
            argv.extend(["-s", sname])
        if rng.random() < 0.65:
            argv.extend(["-n", pick_ascii_name(rng, ASCII_WINDOW_NAMES)])
        if rng.random() < 0.50:
            if rng.random() < 0.12:
                argv.extend(["-x", rng.choice(("0", "99999", "abc", "-5"))])
            else:
                w, h = rng.choice(INITIAL_SIZES)
                argv.extend(["-x", str(w), "-y", str(h)])
        if rng.random() < 0.25:
            argv.append("-P")
            if rng.random() < 0.60:
                argv.extend(["-F", "#{session_id}:#{session_name}:#{window_id}:#{pane_id}"])
        argv.extend(["cat", "-"])
        return argv
    choice = rng.randrange(4)
    if choice == 0:
        argv = ["kill-session"]
        if rng.random() < 0.18:
            argv.append("-C")
        elif rng.random() < 0.22:
            argv.append("-a")
            if rng.random() < 0.55:
                argv.extend(["-f", gen_filter_expr(rng)])
        elif rng.random() < 0.08:
            argv.extend(["-f", "1"])
        unattached = [s for s in sessions if s.get("attached", 0) == 0]
        if len(sessions) > 1 and unattached and rng.random() < 0.65:
            argv.extend(["-t", rng.choice(unattached)["id"]])
        else:
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        return argv
    if choice == 1:
        argv = ["rename-session"]
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        want_dup = bool(existing_names) and rng.random() < 0.25
        new_name = (
            "#{session_name}_#{?mouse_pane,mouse,r}"
            if rng.random() < 0.15
            else pick_ascii_name(rng, ASCII_SESSION_NAMES, existing_names, want_dup=want_dup)
        )
        argv.append(new_name)
        return argv
    if choice == 2:
        argv = ["has-session"]
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    argv = ["list-sessions", "-F", gen_stable_format(rng, "#{session_name}|")]
    if rng.random() < 0.40:
        argv.extend(["-f", gen_filter_expr(rng, (
            "#{session_active}", "#{session_attached}", "#{e|>:#{session_windows},1}",
        ))])
    if rng.random() < 0.55:
        argv.extend(["-O", rng.choice(("index", "name", "order", "size", "bogus"))])
        if rng.random() < 0.45:
            argv.append("-r")
    return argv


def gen_window_lifecycle_cmd(rng, state, tracker):
    links = all_winlinks(state)
    choice = pick_weighted(rng, (("new", 42), ("kill", 22), ("rename", 20), ("list", 16)))
    if choice == "new":
        argv = ["new-window"]
        if rng.random() < 0.55:
            argv.append("-d")
        ab = rng.random()
        if ab < 0.22:
            argv.append("-a")
        elif ab < 0.42:
            argv.append("-b")
        if rng.random() < 0.22:
            argv.append("-k")
        if rng.random() < 0.18:
            argv.append("-S")
        if rng.random() < 0.72:
            want_dup = bool(links) and rng.random() < 0.25
            wname = rng.choice(links)["name"] if want_dup else pick_ascii_name(rng, ASCII_WINDOW_NAMES)
            argv.extend(["-n", wname])
        if rng.random() < 0.25:
            argv.append("-P")
            if rng.random() < 0.65:
                argv.extend(["-F", "#{session_id}:#{window_index}:#{window_id}:#{pane_id}"])
        if rng.random() < 0.80:
            argv.extend(["-t", pick_winidx_target(rng, state, allow_bad=True, prefer_free=(len(links) < 6))])
        argv.extend(["cat", "-"])
        return argv
    if choice == "kill":
        argv = ["kill-window"]
        safe_all_targets = [
            wl
            for s in state["sessions"]
            for wl in s["winlinks"]
            if all(
                other["window"] == wl["window"] or window_safe_to_remove(state, other["window"])
                for other in s["winlinks"]
            )
        ]
        if safe_all_targets and rng.random() < 0.25:
            argv.append("-a")
            if rng.random() < 0.50:
                argv.extend(["-f", gen_filter_expr(rng)])
            wl = rng.choice(safe_all_targets)
            t = f"{wl['session']}:{wl['index']}"
        else:
            if rng.random() < 0.08:
                argv.extend(["-f", "1"])
            t = pick_window_target(rng, state, allow_bad=True, allow_none=False, safe_remove=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    if choice == "rename":
        argv = ["rename-window"]
        t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        wname = (
            "#{window_index}_#{?mouse_x,mouse,w}"
            if rng.random() < 0.15
            else pick_ascii_name(rng, ASCII_WINDOW_NAMES)
        )
        argv.append(wname)
        return argv
    argv = ["list-windows"]
    if rng.random() < 0.45:
        argv.append("-a")
    else:
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
    if rng.random() < 0.75:
        argv.extend(["-F", gen_stable_format(rng, "#{window_id}|")])
    if rng.random() < 0.35:
        argv.extend(["-f", gen_filter_expr(rng, (
            "#{window_active}", "#{!=:#{window_index},0}", "#{e|>:#{window_panes},1}",
        ))])
    if rng.random() < 0.45:
        argv.extend(["-O", rng.choice(("index", "name", "size", "order", "bogus"))])
        if rng.random() < 0.45:
            argv.append("-r")
    return argv


def gen_window_nav_cmd(rng, state, tracker):
    choice = pick_weighted(rng, (("select", 48), ("next", 18), ("prev", 18), ("last", 16)))
    if choice == "select":
        argv = ["select-window"]
        roll = rng.random()
        if roll < 0.16:
            argv.append("-l")
        elif roll < 0.32:
            argv.append("-n")
        elif roll < 0.48:
            argv.append("-p")
        elif roll < 0.66:
            argv.append("-T")
        elif roll < 0.72:
            argv.extend(["-n", "-p"])
        t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    if choice == "next":
        argv = ["next-window"]
        if rng.random() < 0.10:
            argv.append("-a")
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    if choice == "prev":
        argv = ["previous-window"]
        if rng.random() < 0.10:
            argv.append("-a")
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    argv = ["last-window"]
    t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
    if t is not None:
        argv.extend(["-t", t])
    return argv


def gen_window_links_cmd(rng, state, tracker):
    choice = pick_weighted(rng, (("move", 32), ("link", 28), ("unlink", 20), ("swap", 20)))
    if choice == "move":
        argv = ["move-window"]
        if rng.random() < 0.25:
            sessions = state["sessions"]
            distinct = [s for s in sessions
                        if len(s["winlinks"]) == len({wl["window"] for wl in s["winlinks"]})]
            if len(distinct) == len(sessions):
                argv.append("-r")
                t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
                if t is not None:
                    argv.extend(["-t", t])
                return argv
            if distinct:
                return ["move-window", "-r", "-t", rng.choice(distinct)["id"]]
        if rng.random() < 0.45:
            argv.append("-d")
        ab = rng.random()
        if ab < 0.20:
            argv.append("-a")
        elif ab < 0.38:
            argv.append("-b")
        if rng.random() < 0.25:
            argv.append("-k")
        s = pick_window_target(rng, state, allow_bad=True, allow_none=False, safe_remove=True)
        if s is not None:
            argv.extend(["-s", s])
        if rng.random() < 0.85:
            argv.extend(["-t", pick_winidx_target(rng, state, allow_bad=True)])
        return argv
    if choice == "link":
        argv = ["link-window"]
        if rng.random() < 0.50:
            argv.append("-d")
        ab = rng.random()
        if ab < 0.18:
            argv.append("-a")
        elif ab < 0.34:
            argv.append("-b")
        if rng.random() < 0.25:
            argv.append("-k")
        s = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if s is not None:
            argv.extend(["-s", s])
        if rng.random() < 0.85:
            argv.extend(["-t", pick_winidx_target(rng, state, allow_bad=True)])
        return argv
    if choice == "unlink":
        argv = ["unlink-window"]
        if rng.random() < 0.50:
            argv.append("-k")
        t = pick_window_target(rng, state, allow_bad=True, allow_none=False, safe_remove=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    argv = ["swap-window"]
    if rng.random() < 0.45:
        argv.append("-d")
    s = pick_window_target(rng, state, allow_bad=True, allow_none=True)
    if s is not None:
        argv.extend(["-s", s])
    t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
    if t is not None:
        argv.extend(["-t", t])
    return argv


def window_can_respawn(window):
    return not window["zoomed"] and not any(p["floating"] for p in window["panes"])


def gen_pane_lifecycle_cmd(rng, state, tracker, maintenance=False):
    choices = (("split", 54), ("kill", 28), ("list", 18))
    if maintenance:
        choices += (("clear-history", 5), ("respawn", 5))
    choice = pick_weighted(rng, choices)
    if choice == "clear-history":
        target = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        return ["clear-history"] + ([] if target is None else ["-t", target])
    if choice == "respawn":
        panes = all_panes(state)
        if not panes:
            return ["respawn-pane", "-t", "%999"]
        pane = rng.choice(panes)
        if rng.random() < 0.5 or not window_can_respawn(state["windows"][pane["window"]]):
            cmd = ["respawn-pane", "-t", pane["id"]]
        else:
            cmd = ["respawn-window", "-t", pane["window"]]
        if rng.random() < 0.6:
            cmd.append("-k")
        if rng.random() < 0.3:
            cmd.extend(["-c", "/tmp", "-e", "TMUXSPEC_RESPAWN=1"])
        return cmd + ["cat", "-"]
    if choice == "split":
        argv = ["split-window"]
        if rng.random() < 0.55:
            argv.append("-h")
        elif rng.random() < 0.50:
            argv.append("-v")
        if rng.random() < 0.45:
            argv.append("-d")
        if rng.random() < 0.28:
            argv.append("-b")
        if rng.random() < 0.18:
            argv.append("-f")
        sz_roll = rng.random()
        if sz_roll < 0.32:
            argv.extend(["-l", rng.choice(("1", "2", "4", "8", "15", "200", "0", "30%", "50%", "120%", "abc"))])
        elif sz_roll < 0.42:
            argv.extend(["-p", rng.choice(("10", "25", "50", "80", "0", "105"))])
        elif sz_roll >= 0.90:
            argv.extend(["-c", "/tmp", "-e", "TMUXSPEC_SPLIT=1"])
        if rng.random() < 0.18:
            argv.extend(["-T", rng.choice(ASCII_TITLES)])
        if rng.random() < 0.22:
            argv.append("-P")
            if rng.random() < 0.65:
                argv.extend(["-F", "#{pane_id}:#{pane_index}:#{pane_width}x#{pane_height}"])
        t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        argv.extend(["cat", "-"])
        return argv
    if choice == "kill":
        argv = ["kill-pane"]
        if rng.random() < 0.24:
            argv.append("-a")
            if rng.random() < 0.50:
                argv.extend(["-f", gen_filter_expr(rng)])
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        else:
            if rng.random() < 0.08:
                argv.extend(["-f", "1"])
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=False, safe_remove=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    argv = ["list-panes", "-F", gen_stable_format(rng, "#{pane_id}|")]
    scope = rng.random()
    if scope < 0.35:
        argv.append("-a")
    elif scope < 0.60:
        argv.append("-s")
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
    else:
        t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
    if rng.random() < 0.35:
        argv.extend(["-f", gen_filter_expr(rng, (
            "#{pane_active}", "#{pane_last}", "#{==:#{pane_index},0}",
        ))])
    if rng.random() < 0.45:
        argv.extend(["-O", rng.choice(("index", "creation", "size", "order", "bogus"))])
        if rng.random() < 0.45:
            argv.append("-r")
    return argv


def gen_pane_nav_mark_cmd(rng, state, tracker):
    choice = pick_weighted(rng, (("select", 50), ("last", 14), ("swap", 22), ("rotate", 14)))
    if choice == "select":
        argv = ["select-pane"]
        mode = pick_weighted(rng, (
            ("target", 22),
            ("dir", 22),
            ("last", 10),
            ("mark", 14),
            ("unmark", 8),
            ("input", 10),
            ("title", 10),
            ("style", 4),
        ))
        if mode == "dir":
            argv.append(rng.choice(("-D", "-L", "-R", "-U")))
        elif mode == "last":
            argv.append("-l")
        elif mode == "mark":
            argv.append("-m")
        elif mode == "unmark":
            argv.append("-M")
        elif mode == "input":
            argv.append(rng.choice(("-d", "-e")))
        elif mode == "title":
            argv.extend(["-T", rng.choice((*ASCII_TITLES, "pane-#{version}"))])
        elif mode == "style":
            if rng.random() < 0.5:
                argv.append("-g")
            else:
                argv.extend(["-P", rng.choice(("fg=red", "bg=blue", "default"))])
        t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None and mode != "unmark":
            argv.extend(["-t", t])
        elif t is not None and rng.random() < 0.4:
            argv.extend(["-t", t])
        return argv
    if choice == "last":
        argv = ["last-pane"]
        if rng.random() < 0.16:
            argv.append("-d")
        elif rng.random() < 0.16:
            argv.append("-e")
        t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    if choice == "swap":
        argv = ["swap-pane"]
        if rng.random() < 0.40:
            argv.append("-d")
        du = rng.random()
        if du < 0.22:
            argv.append("-D")
        elif du < 0.44:
            argv.append("-U")
        else:
            s = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
            if s is not None:
                argv.extend(["-s", s])
        t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    argv = ["rotate-window"]
    if rng.random() < 0.45:
        argv.append("-D")
    elif rng.random() < 0.45:
        argv.append("-U")
    t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
    if t is not None:
        argv.extend(["-t", t])
    return argv


def gen_pane_move_layout_cmd(rng, state, tracker):
    choice = pick_weighted(rng, (
        ("break", 18),
        ("join", 18),
        ("move", 14),
        ("resizep", 18),
        ("resizew", 12),
        ("selectl", 12),
        ("nextl", 4),
        ("prevl", 4),
    ))
    if choice == "break":
        argv = ["break-pane"]
        if rng.random() < 0.50:
            argv.append("-d")
        ab = rng.random()
        if ab < 0.20:
            argv.append("-a")
        elif ab < 0.38:
            argv.append("-b")
        if rng.random() < 0.55:
            argv.extend(["-n", pick_ascii_name(rng, ASCII_WINDOW_NAMES)])
        if rng.random() < 0.22:
            argv.append("-P")
            if rng.random() < 0.60:
                argv.extend(["-F", "#{session_id}:#{window_index}:#{window_id}:#{pane_id}"])
        s = pick_pane_target(rng, state, allow_bad=True, allow_none=False, safe_remove=True)
        if s is not None:
            argv.extend(["-s", s])
        if rng.random() < 0.75:
            argv.extend(["-t", pick_winidx_target(rng, state, allow_bad=True)])
        return argv
    if choice in ("join", "move"):
        argv = ["join-pane" if choice == "join" else "move-pane"]
        if rng.random() < 0.50:
            argv.append("-h")
        elif rng.random() < 0.50:
            argv.append("-v")
        if rng.random() < 0.45:
            argv.append("-d")
        if rng.random() < 0.28:
            argv.append("-b")
        if rng.random() < 0.18:
            argv.append("-f")
        if rng.random() < 0.32:
            argv.extend(["-l", rng.choice(("1", "3", "8", "30%", "50%", "0", "abc"))])
        elif choice == "join" and rng.random() < 0.15:
            argv.extend(["-p", rng.choice(("25", "50", "110"))])
        s = pick_pane_target(rng, state, allow_bad=True, allow_none=False, safe_remove=True)
        if s is not None:
            argv.extend(["-s", s])
        t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv
    if choice == "resizep":
        argv = ["resize-pane"]
        t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        if rng.random() < 0.45:
            if rng.random() < 0.65:
                argv.extend(["-x", rng.choice(("10", "20", "35", "50%", "1", "0", "99999", "bad"))])
            if rng.random() < 0.65 or len(argv) <= 3:
                argv.extend(["-y", rng.choice(("5", "10", "15", "50%", "1", "0"))])
        else:
            dflag = rng.choice(("-D", "-L", "-R", "-U"))
            amt = rng.choice((None, "1", "2", "5", "10", "0", "-3", "bad"))
            if amt is None:
                argv.append(dflag)
            elif rng.random() < 0.55:
                argv.extend([dflag, amt])
            else:
                argv.append(dflag)
                argv.append(amt)
        return argv
    if choice == "resizew":
        argv = ["resize-window"]
        t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        mode = rng.random()
        if mode >= 0.975:
            argv.append("-A")
        elif mode >= 0.95:
            argv.append("-a")
        elif mode < 0.65:
            if rng.random() < 0.75:
                argv.extend(["-x", rng.choice(("40", "60", "80", "100", "120", "10", "0", "bad"))])
            if rng.random() < 0.75 or len(argv) <= 3:
                argv.extend(["-y", rng.choice(("12", "20", "24", "30", "40", "5", "0"))])
        else:
            argv.append(rng.choice(("-D", "-L", "-R", "-U")))
            if rng.random() < 0.70:
                argv.append(rng.choice(("1", "3", "5", "10", "0")))
        return argv
    if choice == "selectl":
        argv = ["select-layout"]
        t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        mode = rng.random()
        if mode < 0.50:
            preset = rng.choice(LAYOUT_PRESETS)
            if rng.random() < 0.25:
                preset = preset[:6]
            argv.append(preset)
        elif mode < 0.68:
            argv.append("-E")
        elif mode < 0.78:
            argv.append("-n")
        elif mode < 0.88:
            argv.append("-p")
        elif mode < 0.94:
            argv.append("-o")
        else:
            invalid = rng.choice(("bogus-layout", "0000,10x5,0,0,0", ""))
            for window in state["windows"].values():
                panes = window["panes"]
                if len(panes) == 1 and not panes[0]["floating"] and not window["zoomed"]:
                    leaf = {"t": "p", "w": window["width"], "h": window["height"],
                            "x": 0, "y": 0, "i": 0, "l": 0}
                    return ["select-layout", "-t", window["id"],
                            json.dumps({"V": 2, "L": leaf}, separators=(",", ":"))]
            argv.append(invalid)
        return argv
    argv = ["next-layout" if choice == "nextl" else "previous-layout"]
    t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
    if t is not None:
        argv.extend(["-t", t])
    return argv


def gen_clients_cmd(rng, state, tracker, clients_live=(), allow_chains=True):
    sessions = state["sessions"]
    panes = all_panes(state)
    wids = list(state["windows"].keys())
    if not clients_live:
        choice = rng.choice(("list_cmds", "show_msgs", "list_clients"))
        if choice == "list_cmds":
            argv = ["list-commands"]
            if rng.random() < 0.55:
                argv.extend(["-F", "#{command_list_name}|#{command_list_alias}|#{version}"])
            if rng.random() < 0.75:
                argv.append(rng.choice(("list-clients", "split-window", "new-session", "bogus-cmd")))
            return argv, "-"
        if choice == "show_msgs":
            return ["show-messages", "-T"], "-"
        argv = ["list-clients", "-F", "#{client_name}:#{client_session}"]
        if rng.random() < 0.45:
            argv.extend(["-O", rng.choice(("name", "size", "order", "bogus"))])
        return argv, "-"
    cid = rng.randrange(len(clients_live))
    cname = clients_live[cid]["name"].decode("utf-8", "replace")
    weights = [
        ("refresh_C", 22),
        ("refresh_f", 14),
        ("refresh_AB", 10),
        ("switch", 24),
        ("attach", 10),
        ("list_clients", 10),
        ("list_cmds", 6),
        ("display_target", 3),
        ("show_msgs", 4),
    ]
    if len(clients_live) >= 2:
        weights.append(("detach", 6))
    choice = pick_weighted(rng, weights)
    if choice == "refresh_C":
        argv = ["refresh-client"]
        if rng.random() < 0.35:
            argv.extend(["-t", cname])
        if rng.random() < 0.14:
            argv.extend(["-C", rng.choice(("0x0", "bad", "20000x20"))])
        elif wids and rng.random() < 0.25:
            wid = rng.choice(wids)
            w, h = rng.choice(CLIENT_SIZES)
            argv.extend(["-C", f"{wid}:{w}x{h}" if rng.random() < 0.75 else f"{wid}:"])
        else:
            w, h = rng.choice(CLIENT_SIZES)
            sep = "," if rng.random() < 0.30 else "x"
            argv.extend(["-C", f"{w}{sep}{h}"])
        return argv, cid
    if choice == "refresh_f":
        argv = ["refresh-client"]
        if rng.random() < 0.35:
            argv.extend(["-t", cname])
        flag_choice = rng.choice((
            "no-output",
            "ignore-size",
            "!ignore-size",
            "new-layouts",
            "!new-layouts",
            "no-detach-on-destroy",
            "!no-detach-on-destroy",
            "pause-after=5",
            "!pause-after",
        ))
        argv.extend(["-f", flag_choice])
        return argv, cid
    if choice == "refresh_AB":
        argv = ["refresh-client"]
        if panes and rng.random() < 0.55:
            pid = rng.choice(panes)["id"]
            op = rng.choice(("pause", "continue", "off", "on"))
            argv.extend(["-A", f"{pid}:{op}"])
        else:
            if rng.random() < 0.65:
                argv.extend(["-B", "sub0:%*:#{pane_id}"])
            else:
                argv.extend(["-B", "sub0"])
        return argv, cid
    if choice == "switch":
        argv = ["switch-client"]
        if rng.random() < 0.30:
            argv.extend(["-c", cname])
        mode = rng.random()
        if mode >= 0.90 and len(sessions) > 1:
            caller = skip_target_client(state, cid)
            source = state["sessions_by_id"].get(caller["session"]) if caller else None
            if source and source["attached"] == 1:
                destination = rng.choice([s for s in sessions if s["id"] != source["id"]])
                return ["set-option", "-t", source["id"], "destroy-unattached", "on", ";",
                        "switch-client", "-t", destination["id"]], cid
        if mode < 0.16:
            argv.append("-n")
        elif mode < 0.32:
            argv.append("-p")
        elif mode < 0.48:
            argv.append("-l")
        elif mode < 0.64:
            argv.extend(["-T", rng.choice(("root", "prefix", "copy-mode", "copy-mode-vi", "bogus-tbl"))])
        else:
            if rng.random() < 0.30:
                argv.append("-E")
            if sessions:
                if rng.random() < 0.30 and all_winlinks(state):
                    wl = rng.choice(all_winlinks(state))
                    argv.extend(["-t", f"{wl['session']}:{wl['index']}"])
                else:
                    argv.extend(["-t", rng.choice(sessions)["id"]])
        return argv, cid
    if choice == "attach":
        attach_roll = rng.random()
        if sessions and attach_roll >= 0.90:
            name = pick_ascii_name(rng, ["attached", "attached-extra"], {s["name"] for s in sessions})
            argv = ["new-session", "-s", name, "-n", "first", "-x", "83", "-y", "27", "-P", "-F",
                    "#{client_session}|#{window_width}x#{window_height}", "cat"]
            if allow_chains:
                mode = rng.choice(("largest", "smallest", "manual", "latest"))
                argv = ["set-window-option", "-g", "window-size", mode, ";", *argv]
            return argv, cid
        if sessions and attach_roll >= 0.70:
            argv = ["new-session", "-A", "-s", rng.choice(sessions)["name"],
                    "-c", "/tmp", "-e", "ATTACH_IGNORED=1", "-P"]
            if rng.random() < 0.25:
                return argv, "-"
            if rng.random() < 0.50:
                argv.append("-E")
            if rng.random() < 0.25:
                argv.append(rng.choice(("-D", "-X")))
            return argv, cid
        argv = ["attach-session"] + (["-E"] if attach_roll < 0.50 else [])
        if sessions:
            argv.extend(["-t", rng.choice(sessions)["id"]])
        if rng.random() < 0.25:
            argv.extend(["-f", rng.choice(("no-output", "no-output,new-layouts", "no-output,ignore-size"))])
        return argv, cid
    if choice == "detach":
        victim_idx = rng.randrange(len(clients_live))
        vname = clients_live[victim_idx]["name"].decode("utf-8", "replace")
        argv = ["detach-client", "-t", vname]
        roll = rng.random()
        if roll < 0.10:
            argv.extend(["-E", ""])
        elif roll < 0.20 and victim_idx != cid and allow_chains:
            argv.extend([";", "display-message", "-p", "#{session_name}"])
        return argv, cid
    if choice == "list_clients":
        argv = ["list-clients", "-F", "#{client_name}|#{client_session}|#{client_flags}|#{client_readonly}|#{client_key_table}"]
        if rng.random() < 0.40 and sessions:
            argv.extend(["-t", rng.choice(sessions)["id"]])
        if rng.random() < 0.40:
            argv.extend(["-O", rng.choice(("name", "size", "order", "bogus"))])
            if rng.random() < 0.40:
                argv.append("-r")
        if rng.random() < 0.25:
            argv.extend(["-f", rng.choice((
                "#{==:#{client_name}," + cname + "}", "#{client_readonly}", "#{==:#{line},0}",
            ))])
        return argv, (cid if rng.random() < 0.5 else "-")
    if choice == "list_cmds":
        argv = ["list-commands"]
        if rng.random() < 0.65:
            argv.extend(["-F", "#{command_list_name}|#{command_list_alias}|#{command_list_usage}|#{version}"])
        argv.append(rng.choice(("list-clients", "split-window", "refresh-client", "wait-for", "bogus-cmd")))
        return argv, (cid if rng.random() < 0.5 else "-")
    if choice == "display_target":
        recipient = clients_live[(cid + 1) % len(clients_live)]["name"].decode("utf-8", "replace")
        return ["display-message", "-c", recipient, "#{client_name}|#{session_name}"], cid
    return ["show-messages", "-T"], (cid if rng.random() < 0.5 else "-")


def gen_formats_cmd(rng, state, tracker):
    form = rng.randrange(40)
    if form == 0:
        return ["display-message", "-pj", '{ "z": "#{version}", "a": true }']
    if form == 1:
        return ["display-message", "-p", "-c", "tmuxspec-missing", "#{version}|#{client_name}"]
    if form == 2:
        return ["display-message", "-pv", "#{version} 100%% ready"]
    if form == 3:
        panes = all_panes(state)
        target = rng.choice(panes)["id"] if panes and rng.random() < 0.5 else "%999999"
        return ["display-message", "-pI", "-t", target]
    if form == 4:
        return ["display-message", "-l", "-c", "tmuxspec-missing", "literal"]
    if form == 5:
        return ["server-access", "-a", "tmuxspec-missing-#{version}"]
    if form == 6:
        return ["display-message", "-p", "#{pane_start_command_list}|#{version}"]
    if form == 7:
        return ["display-message", "-p", "#{buffer_name}:#{buffer_size}"]
    argv = ["display-message", "-p"]
    if rng.random() < 0.12:
        argv.append("-l")
    t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
    if t is not None:
        argv.extend(["-t", t])
    argv.append(gen_stable_format(rng))
    return argv


def gen_options_cmd(rng, state, tracker):
    choice = pick_weighted(rng, (
        ("set_opt", 34),
        ("setw", 16),
        ("set_hook", 16),
        ("show_opt", 16),
        ("showw", 9),
        ("show_hook", 9),
    ))
    if choice == "set_opt":
        if rng.random() < 0.10:
            return ["set-option", "-gF", "display-time", "#{?version,1234,0}"]
        argv = ["set-option"]
        sub = rng.random()
        if 0.60 <= sub < 0.62 and state["windows"]:
            target = rng.choice(tuple(state["windows"]))
            return ["set-option", "-w", "-t", target, "automatic-rename-format", "named-#{pane_id}",
                    ";", "set-option", "-w", "-t", target, "automatic-rename", "on",
                    ";", "display-message", "-p", "-t", target, "#{window_name}"]
        if 0.58 <= sub < 0.60 and (panes := all_panes(state)):
            pane = rng.choice(panes)
            return ["set-hook", "-p", "-t", pane["id"], "pane-resized",
                    f"rename-window -t {pane['window']} resized",
                    ";", "set-option", "-w", "-t", pane["window"], "pane-border-status",
                    rng.choice(("off", "top", "bottom"))]
        if 0.55 <= sub < 0.58 and (panes := all_panes(state)):
            pane = rng.choice(panes)
            return rng.choice((
                ["set-option", "-w", "-t", pane["window"], "pane-scrollbars", rng.choice(("on", "off", "modal", "auto-hide"))],
                ["set-option", "-w", "-t", pane["window"], "pane-scrollbars-position", rng.choice(("left", "right"))],
                ["set-option", "-p", "-t", pane["id"], "pane-scrollbars-style", rng.choice(("width=3,pad=2", "width=20%", "default"))],
            ))
        if 0.53 <= sub < 0.55 and state["sessions"]:
            target = rng.choice(state["sessions"])["id"]
            if rng.random() < 0.5:
                return ["set-option", "-t", target, "history-limit", rng.choice(("0", "11", "17")),
                        ";", "list-panes", "-t", target + ":", "-F", "#{pane_id}:#{history_limit}"]
            change = ["-u", "-t", target, "key-table"] if rng.random() < 0.4 else [
                "-t", target, "key-table", rng.choice(("custom", "root", ""))]
            return ["set-option", *change, ";", "list-clients", "-F", "#{client_session}:#{client_key_table}"]
        if sub < 0.18:
            name, vals = rng.choice(SAFE_SERVER_OPTIONS)
            argv.append("-s")
            if rng.random() < 0.20:
                argv.append("-u")
                argv.append(name)
            else:
                if rng.random() < 0.15:
                    argv.append("-o")
                argv.extend([name, rng.choice(vals)])
            return argv
        if sub < 0.42:
            name, vals = rng.choice(SAFE_SESSION_OPTIONS)
            if rng.random() < 0.45:
                argv.append("-g")
            else:
                t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
                if t is not None:
                    argv.extend(["-t", t])
            if rng.random() < 0.22:
                argv.append(rng.choice(("-u", "-U")))
                argv.append(name)
            else:
                if rng.random() < 0.15:
                    argv.append("-o")
                argv.extend([name, rng.choice(vals)])
            return argv
        if sub < 0.62:
            name, vals = rng.choice(SAFE_WINDOW_OPTIONS)
            argv.append("-w")
            if rng.random() < 0.40:
                argv.append("-g")
            else:
                t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
                if t is not None:
                    argv.extend(["-t", t])
            if rng.random() < 0.22:
                argv.append("-u")
                argv.append(name)
            else:
                argv.extend([name, rng.choice(vals)])
            return argv
        if sub < 0.74:
            name, vals = rng.choice(SAFE_PANE_OPTIONS)
            argv.append("-p")
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
            if rng.random() < 0.25:
                argv.append("-u")
                argv.append(name)
            else:
                argv.extend([name, rng.choice(vals)])
            return argv
        if sub < 0.86:
            uname = rng.choice(USER_OPT_NAMES)
            scope = rng.choice(("s", "g", "sess", "w", "p"))
            if scope == "s":
                argv.append("-s")
            elif scope == "g":
                argv.append("-g")
            elif scope == "sess":
                t = pick_session_target(rng, state, allow_bad=False, allow_none=True)
                if t is not None:
                    argv.extend(["-t", t])
            elif scope == "w":
                argv.append("-w")
                t = pick_window_target(rng, state, allow_bad=False, allow_none=True)
                if t is not None:
                    argv.extend(["-t", t])
            else:
                argv.append("-p")
                t = pick_pane_target(rng, state, allow_bad=False, allow_none=True)
                if t is not None:
                    argv.extend(["-t", t])
            if rng.random() < 0.25:
                argv.append("-u")
                argv.append(uname)
            else:
                if rng.random() < 0.25:
                    argv.append("-a")
                if rng.random() < 0.20:
                    argv.append("-F")
                    val = "#{session_name}:#{window_index}:#{version}"
                else:
                    val = rng.choice(("hello", "val1", "x y", "", "42"))
                argv.extend([uname, val])
            return argv
        if sub < 0.94:
            sc, arr_name, keys, vals = rng.choice(SAFE_ARRAY_OPTIONS)
            if sc == "server":
                argv.append("-s")
            elif sc == "session":
                argv.append("-g")
            else:
                argv.append("-gw")
            k = rng.choice(keys)
            if rng.random() < 0.30:
                argv.extend(["-u", f"{arr_name}[{k}]"])
            else:
                argv.extend([f"{arr_name}[{k}]", rng.choice(vals)])
            return argv
        argv.append(rng.choice(("-g", "-s", "-w")))
        if rng.random() < 0.5:
            argv.extend(["no-such-option", "1"])
        else:
            argv.extend(["base-index", "notanumber"])
        return argv
    if choice == "setw":
        if rng.random() < 0.10:
            return ["set-window-option", "-gF", "@arg_version", "#{version}"]
        argv = ["set-window-option"]
        name, vals = rng.choice(SAFE_WINDOW_OPTIONS)
        if rng.random() < 0.45:
            argv.append("-g")
        else:
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.25:
            argv.extend(["-u", name])
        else:
            argv.extend([name, rng.choice(vals)])
        return argv
    if choice == "set_hook":
        if rng.random() < 0.10:
            return ["set-hook", "-gF", "after-rename-session", "display-message -p hook-#{version}"]
        argv = ["set-hook"]
        hname = rng.choice(ACTIVE_AFTER_HOOKS) if rng.random() < 0.70 else rng.choice(PASSIVE_HOOKS)
        sc = rng.choice(("g", "sess", "gw", "w", "p"))
        if sc == "g":
            argv.append("-g")
        elif sc == "gw":
            argv.append("-gw")
        elif sc == "sess":
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        elif sc == "w":
            argv.append("-w")
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        else:
            argv.append("-p")
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.35:
            argv.extend(["-u", hname])
        else:
            if rng.random() < 0.25:
                argv.append("-a")
            idx_suffix = f"[{rng.choice((0, 1))}]" if rng.random() < 0.25 else ""
            argv.extend([hname + idx_suffix, rng.choice(HOOK_BODIES)])
        return argv
    if choice == "show_opt":
        argv = ["show-options"]
        sc = rng.choice(("s", "g", "gw", "sess", "w", "p"))
        if sc == "s":
            argv.append("-s")
        elif sc == "g":
            argv.append("-g")
        elif sc == "gw":
            argv.append("-gw")
        elif sc == "sess":
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        elif sc == "w":
            argv.append("-w")
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        else:
            argv.append("-p")
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.35:
            argv.append("-v")
        if rng.random() < 0.25:
            argv.append("-q")
        if rng.random() < 0.20:
            argv.append("-A")
        if rng.random() < 0.25:
            argv.extend(["-F", "#{option_name}=#{option_value}|#{version}"])
        if rng.random() < 0.70:
            if sc == "s":
                argv.append(rng.choice([x[0] for x in SAFE_SERVER_OPTIONS] + ["@u0", "bogus"]))
            elif sc in ("g", "sess"):
                argv.append(rng.choice([x[0] for x in SAFE_SESSION_OPTIONS] + ["@u0", "bogus"]))
            else:
                argv.append(rng.choice([x[0] for x in SAFE_WINDOW_OPTIONS] + ["@u0", "bogus"]))
        return argv
    if choice == "showw":
        argv = ["show-window-options"]
        if rng.random() < 0.15:
            argv.extend(["-F", "#{option_name}=#{option_value}|#{version}"])
        if rng.random() < 0.45:
            argv.append("-g")
        else:
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.45:
            argv.append("-v")
        if rng.random() < 0.70:
            argv.append(rng.choice([x[0] for x in SAFE_WINDOW_OPTIONS] + ["@u0"]))
        return argv
    argv = ["show-hooks"]
    if rng.random() < 0.15:
        argv.extend(["-F", "#{option_name}=#{option_value}|#{version}"])
    sc = rng.choice(("g", "gw", "sess", "w", "p"))
    if sc == "g":
        argv.append("-g")
    elif sc == "gw":
        argv.append("-gw")
    elif sc == "sess":
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
    elif sc == "w":
        argv.append("-w")
        t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
    else:
        argv.append("-p")
        t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
    if rng.random() < 0.45:
        argv.append(rng.choice(ACTIVE_AFTER_HOOKS + PASSIVE_HOOKS))
    return argv


def gen_env_buf_keys_cmd(rng, state, tracker, coverage=None):
    weights = [
        ("setenv", 18),
        ("showenv", 14),
        ("setb", 18),
        ("showb", 8),
        ("deleteb", 12),
        ("lsb", 10),
    ]
    if cmd_is_covered(coverage, "bind-key"):
        weights.append(("bind", 12))
    if cmd_is_covered(coverage, "unbind-key"):
        weights.append(("unbind", 6))
    if cmd_is_covered(coverage, "list-keys"):
        weights.append(("lsk", 6))
    choice = pick_weighted(rng, weights)
    if choice == "setenv":
        argv = ["set-environment"]
        is_global = rng.random() < 0.45
        if is_global:
            argv.append("-g")
        else:
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        mode = rng.random()
        vname = rng.choice(ENV_VAR_NAMES)
        if mode < 0.10:
            argv.extend([rng.choice(("", "A=B")), "val"])
            return argv
        if mode < 0.28:
            argv.append("-u")
            argv.append(vname)
            if rng.random() < 0.15:
                argv.append("extra")
            return argv
        if mode < 0.44:
            argv.append("-r")
            argv.append(vname)
            if rng.random() < 0.15:
                argv.append("extra")
            return argv
        if rng.random() < 0.25:
            argv.append("-h")
        if rng.random() < 0.20:
            argv.append("-F")
            val = "#{session_name}_env_#{version}"
        else:
            val = rng.choice(("v1", "hello world", "", "a=b", "line1"))
        if rng.random() < 0.08:
            argv.append(vname)
        else:
            argv.extend([vname, val])
        return argv
    if choice == "showenv":
        argv = ["show-environment"]
        is_global = rng.random() < 0.45
        if is_global:
            argv.append("-g")
        else:
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.30:
            argv.append("-h")
        if rng.random() < 0.25:
            argv.append("-s")
        if is_global or rng.random() < 0.55:
            argv.append(rng.choice(ENV_VAR_NAMES + ("NO_SUCH_VAR",)))
        return argv
    if choice == "setb":
        argv = ["set-buffer"]
        bufs = state["buffers"]
        mode = rng.random()
        if mode < 0.22 and (bufs or rng.random() < 0.35):
            if bufs and rng.random() < 0.70:
                argv.extend(["-b", rng.choice(bufs)["name"]])
            elif rng.random() < 0.40:
                argv.extend(["-b", "no-such-buf"])
            argv.extend(["-n", rng.choice(BUF_NAMES + ("",))])
            return argv
        if rng.random() < 0.55:
            bname = (
                rng.choice(bufs)["name"]
                if bufs and rng.random() < 0.45
                else rng.choice(BUF_NAMES + ("",))
            )
            argv.extend(["-b", bname])
        if rng.random() < 0.28:
            argv.append("-a")
        if rng.random() < 0.08:
            return argv
        argv.append(rng.choice(("hello", "world!", "buf data 123", "", "a:b", "x\\y", "caf\u00e9")))
        return argv
    if choice == "showb":
        argv = ["show-buffer"]
        bufs = state["buffers"]
        if bufs and rng.random() < 0.75:
            argv.extend(["-b", rng.choice(bufs)["name"]])
        elif rng.random() < 0.50:
            argv.extend(["-b", "no-such-buf"])
        return argv
    if choice == "deleteb":
        argv = ["delete-buffer"]
        bufs = state["buffers"]
        if rng.random() < 0.60:
            if bufs and rng.random() < 0.75:
                argv.extend(["-b", rng.choice(bufs)["name"]])
            else:
                argv.extend(["-b", "no-such-buf"])
        return argv
    if choice == "lsb":
        argv = ["list-buffers"]
        if rng.random() < 0.55:
            argv.extend(["-F", "#{buffer_name}:#{buffer_size}:#{buffer_full}"])
        if rng.random() < 0.30:
            argv.extend(["-f", rng.choice((
                "#{e|>:#{buffer_size},0}", "#{e|>:#{buffer_size},3}", "#{m:b*,#{buffer_name}}",
            ))])
        if rng.random() < 0.50:
            argv.extend(["-O", rng.choice(("name", "creation", "size", "order", "bogus"))])
            if rng.random() < 0.45:
                argv.append("-r")
        return argv
    if choice == "bind":
        argv = ["bind-key"]
        tbl_roll = rng.random()
        if tbl_roll < 0.45:
            argv.extend(["-T", rng.choice(CUSTOM_KEY_TABLES)])
        elif tbl_roll < 0.75:
            argv.extend(["-T", rng.choice(("prefix", "root"))])
        elif tbl_roll < 0.90:
            argv.append("-n")
        if rng.random() < 0.30:
            argv.append("-r")
        if rng.random() < 0.35:
            argv.extend(["-N", rng.choice(("my note", "go", ""))])
        key = "BadKeyName" if rng.random() < 0.12 else rng.choice(CUSTOM_KEYS)
        argv.append(key)
        if rng.random() < 0.12:
            return argv
        cmd = rng.choice(KEY_COMMANDS)
        if rng.random() < 0.30:
            argv.append(" ".join(cmd))
        else:
            argv.extend(cmd)
        return argv
    if choice == "unbind":
        argv = ["unbind-key"]
        if rng.random() < 0.25:
            argv.append("-q")
        if rng.random() < 0.30:
            tbl = rng.choice(CUSTOM_KEY_TABLES + ("no-such-tbl",))
            argv.extend(["-a", "-T", tbl])
            if rng.random() < 0.15:
                argv.append("M-a")
            return argv
        if rng.random() < 0.55:
            argv.extend(["-T", rng.choice(CUSTOM_KEY_TABLES + ("prefix", "root", "no-such-tbl"))])
        elif rng.random() < 0.40:
            argv.append("-n")
        if rng.random() < 0.10:
            return argv
        argv.append("BadKey" if rng.random() < 0.12 else rng.choice(CUSTOM_KEYS))
        return argv
    argv = ["list-keys"]
    tbl = rng.choice(CUSTOM_KEY_TABLES + ("prefix", "root", "no-such-tbl"))
    argv.extend(["-T", tbl])
    if rng.random() < 0.30:
        argv.append("-1")
    if rng.random() < 0.25:
        argv.append("-N")
        if rng.random() < 0.45:
            argv.append("-a")
    if rng.random() < 0.55:
        argv.extend(["-F", "#{key_table}:#{key_string}:#{key_repeat}:#{key_note}:#{key_command}"])
    if rng.random() < 0.35:
        argv.extend(["-O", rng.choice(("key", "name", "modifier", "order", "bogus"))])
        if rng.random() < 0.45:
            argv.append("-r")
    if rng.random() < 0.40:
        argv.append(rng.choice(CUSTOM_KEYS + ("BadKey",)))
    return argv


def gen_queue_op_step(rng, state, tracker, clients_live, confdir, workdir=None):
    has_ctrl = bool(clients_live)
    use_ctrl = has_ctrl and rng.random() < 0.72
    cid = rng.randrange(len(clients_live)) if use_ctrl else "-"
    choice = pick_weighted(rng, (
        ("if_shell", 24),
        ("run_shell_C", 22),
        ("source_file", 22),
        ("hook_fire", 18),
        ("wait_for", 14),
    ))
    if choice == "if_shell":
        cond = rng.choice((
            "1",
            "0",
            "",
            "#{==:#{session_windows},1}",
            "#{!=:#{pane_index},0}",
            "#{window_linked}",
            "#{pane_marked_set}",
            "#{e|>:#{server_sessions},1}",
        ))
        yes_b = rng.choice((
            'display-message -p "if:yes:#{window_index}"',
            "set-option -g @ifv yes",
            'set-buffer -b ifb yes ; display-message -p "if:chain"',
            "has-session -t nosuch",
        ))
        no_b = rng.choice((
            'display-message -p "if:no:#{session_name}"',
            "set-option -g @ifv no",
            'if-shell -F "1" "display-message -p nested:yes"',
        ))
        if use_ctrl:
            style = rng.random()
            if style < 0.45:
                line = f"if-shell -F '{cond}' {{ {yes_b} }} {{ {no_b} }}"
            elif style < 0.80:
                line = f"if-shell -F '{cond}' '{yes_b}' '{no_b}'"
            else:
                line = f"if-shell -F '{cond}' '{yes_b}'"
            return "text", cid, line.encode("utf-8"), ()
        argv = ["if-shell", "-F", cond, yes_b]
        if rng.random() < 0.75:
            argv.append(no_b)
        return "argv", "-", [x.encode("utf-8") for x in argv], ()

    if choice == "run_shell_C":
        sub = rng.random()
        if sub < 0.14:
            if use_ctrl:
                return "text", cid, b"run-shell -d bad 'display-message -p x'", ()
            return "argv", "-", [b"run-shell", b"-d", b"bad", b"display-message -p x"], ()
        if sub < 0.24:
            if use_ctrl:
                return "text", cid, b"run-shell", ()
            return "argv", "-", [b"run-shell"], ()
        body = rng.choice((
            'display-message -p "rc:#{session_name}:#{window_index}"',
            'display-message -p "cmd:#{command}"',
            "set-option -g @rcv ran",
            'set-buffer -b rcb rdata ; display-message -p "rc:buf"',
            "rename-window rw_rc",
            "has-session -t nosuch",
        ))
        if use_ctrl:
            if rng.random() < 0.40:
                line = f"run-shell -C {{ {body} }}"
            else:
                line = f"run-shell -C '{body}'"
            return "text", cid, line.encode("utf-8"), ()
        return "argv", "-", [b"run-shell", b"-C", body.encode("utf-8")], ()

    if choice == "source_file":
        tracker["file_seq"] = tracker.get("file_seq", 0) + 1
        fidx = tracker["file_seq"]
        fpath = str(confdir / f"f{fidx}.conf").encode("utf-8")
        mode = rng.random()
        files = []
        if mode < 0.14:
            missing = str(confdir / f"missing{fidx}.conf")
            flag = "-q " if rng.random() < 0.55 else ""
            if use_ctrl:
                return "text", cid, f"source-file {flag}{missing}".encode("utf-8"), ()
            argv = [b"source-file"] + ([b"-q"] if flag else []) + [missing.encode("utf-8")]
            return "argv", "-", argv, ()
        if mode < 0.30:
            bad_content = b"display-message -p before_bad\nno-such-cmd-xyz\ndisplay-message -p after_bad\n"
            files.append((fpath, bad_content))
            nflag = "-n " if rng.random() < 0.65 else ""
            if use_ctrl:
                return "text", cid, f"source-file {nflag}{fpath.decode('utf-8')}".encode("utf-8"), tuple(files)
            argv = [b"source-file"] + ([b"-n"] if nflag else []) + [fpath]
            return "argv", "-", argv, tuple(files)
        if mode < 0.55:
            cond = rng.choice(("1", "0", "#{==:1,1}", "#{==:1,2}"))
            content = (
                f"%if \"{cond}\"\n"
                f"set-option -g @sfv branch_yes\n"
                f"display-message -p \"sf:yes:#{{current_file}}\"\n"
                f"%else\n"
                f"set-option -g @sfv branch_no\n"
                f"display-message -p \"sf:no\"\n"
                f"%endif\n"
            ).encode("utf-8")
            files.append((fpath, content))
        elif mode < 0.78:
            content = (
                b"SF_VAR=from_conf\n"
                b"%hidden SF_HID=secret\n"
                b"set-option -g @sfv $SF_VAR\n"
                b"has-session -t nosuch ; display-message -p pruned_never\n"
                b"display-message -p \"sf:nextgroup:$SF_HID\"\n"
            )
            files.append((fpath, content))
        elif mode < 0.88:
            g1 = str(confdir / f"g{fidx}_a.conf").encode("utf-8")
            g2 = str(confdir / f"g{fidx}_b.conf").encode("utf-8")
            files.append((g1, b"set-option -g @sfg a\n"))
            files.append((g2, b"set-option -ga @sfg b\n"))
            gpat = str(confdir / f"g{fidx}_*.conf").encode("utf-8")
            if use_ctrl:
                return "text", cid, f"source-file {gpat.decode('utf-8')}".encode("utf-8"), tuple(files)
            return "argv", "-", [b"source-file", gpat], tuple(files)
        else:
            sub_path = str(confdir / f"sub{fidx}.conf").encode("utf-8")
            sub_content = b"set-option -g @sfsub nested_ok\ndisplay-message -p sub_ok\n"
            content = (
                f"display-message -p outer_before\n"
                f"source-file {sub_path.decode('utf-8')}\n"
                f"display-message -p outer_after\n"
            ).encode("utf-8")
            files.append((sub_path, sub_content))
            files.append((fpath, content))
        caller_dir = clients_live[cid]["cwd"] if (use_ctrl and clients_live[cid].get("cwd")) else workdir
        if caller_dir is not None and len(files) == 1 and rng.random() < 0.25:
            rel_name = f"rel{fidx}.conf"
            abs_rel = str(Path(caller_dir) / rel_name).encode("utf-8")
            files = [(abs_rel, files[0][1])]
            if use_ctrl:
                return "text", cid, f"source-file {rel_name}".encode("utf-8"), tuple(files)
            return "argv", "-", [b"source-file", rel_name.encode("utf-8")], tuple(files)
        if use_ctrl:
            if rng.random() < 0.25:
                line = f"source-file -F '{fpath.decode('utf-8')}'"
            else:
                line = f"source-file {fpath.decode('utf-8')}"
            return "text", cid, line.encode("utf-8"), tuple(files)
        if rng.random() < 0.25:
            return "argv", "-", [b"source-file", b"-F", fpath], tuple(files)
        return "argv", "-", [b"source-file", fpath], tuple(files)

    if choice == "hook_fire":
        sub = rng.random()
        if sub < 0.30:
            line = (
                "set-hook -g after-rename-window 'display-message -p \"H:#{hook}:#{window_name}\"' ; "
                f"rename-window rw_{rng.randrange(100)}"
            )
        elif sub < 0.55:
            line = (
                "set-hook -g after-set-buffer 'display-message -p \"HB:#{hook}:#{hook_argument_0}\"' ; "
                "set-buffer -b htest hval"
            )
        elif sub < 0.78:
            line = (
                "set-hook -g command-error 'set-option -g @hcerr \"#{hook}\"' ; "
                "has-session -t nosuch"
            )
        else:
            line = (
                "set-hook -g after-list-clients 'list-commands -F \"HLC:#{hook}\" list-clients' ; "
                "list-clients -F row ; "
                "set-hook -gu after-list-clients"
            )
        if use_ctrl:
            return "text", cid, line.encode("utf-8"), ()
        subs = text_to_approx_subcmds(line.encode("utf-8"))
        argv = []
        for idx, s in enumerate(subs):
            if idx > 0:
                argv.append(b";")
            argv.extend(s)
        return "argv", "-", argv, ()

    ch = rng.choice(WAIT_CHANNELS)
    op = rng.random()
    if op < 0.25:
        if use_ctrl:
            return "text", cid, f"wait-for -S {ch} ; wait-for {ch}".encode("utf-8"), ()
        return "argv", "-", [b"wait-for", b"-S", ch.encode("utf-8"), b";", b"wait-for", ch.encode("utf-8")], ()
    if op < 0.50:
        if use_ctrl:
            return "text", cid, f"wait-for -L {ch} ; wait-for -l {ch} ; wait-for -U {ch}".encode("utf-8"), ()
        return "argv", "-", [b"wait-for", b"-L", ch.encode("utf-8"), b";", b"wait-for", b"-U", ch.encode("utf-8")], ()
    if op < 0.70:
        if use_ctrl:
            return "text", cid, f"wait-for -U {ch}".encode("utf-8"), ()
        return "argv", "-", [b"wait-for", b"-U", ch.encode("utf-8")], ()
    if op < 0.86:
        if use_ctrl:
            return "text", cid, f"wait-for -l {ch}".encode("utf-8"), ()
        return "argv", "-", [b"wait-for", b"-l", ch.encode("utf-8")], ()
    if op < 0.94:
        ev = rng.choice(("@ev0", "window-renamed", "bad-no-event"))
        if rng.random() < 0.50:
            if use_ctrl:
                return "text", cid, f"wait-for -E -l {ev}".encode("utf-8"), ()
            return "argv", "-", [b"wait-for", b"-E", b"-l", ev.encode("utf-8")], ()
        if use_ctrl:
            return "text", cid, f"wait-for -E -w nosuch {ev}".encode("utf-8"), ()
        return "argv", "-", [b"wait-for", b"-E", b"-w", b"nosuch", ev.encode("utf-8")], ()
    if use_ctrl:
        return "text", cid, f"wait-for -w nosuch {ch}".encode("utf-8"), ()
    return "argv", "-", [b"wait-for", b"-w", b"nosuch", ch.encode("utf-8")], ()


def gen_edge_invalid_cmd(rng, state, tracker, coverage=None):
    sessions = state["sessions"]
    links = all_winlinks(state)
    panes = all_panes(state)
    if not sessions:
        return rng.choice((
            ["has-session"],
            ["has-session", "-t", "missing"],
            ["list-windows", "-a"],
            ["list-panes", "-a"],
            ["select-window", "-t", "0"],
            ["new-window", "cat", "-"],
            ["kill-session"],
            ["display-message", "-p", "#{next_session_id}:#{server_sessions}"],
        ))
    kind = rng.randrange(10)
    if kind == 0 and links:
        wl = rng.choice(links)
        t = f"{wl['session']}:{wl['index']}"
        return rng.choice((
            ["move-window", "-s", t, "-t", t],
            ["link-window", "-s", t, "-t", t],
            ["swap-window", "-s", t, "-t", t],
        ))
    if kind == 1 and panes:
        p = rng.choice(panes)
        return rng.choice((
            ["join-pane", "-s", p["id"], "-t", p["id"]],
            ["move-pane", "-s", p["id"], "-t", p["id"]],
            ["swap-pane", "-s", p["id"], "-t", p["id"]],
        ))
    if kind == 2 and links:
        wl = rng.choice(links)
        t = f"{wl['session']}:{wl['index']}"
        cands = [
            ["new-window", "-d", "-t", t, "cat", "-"],
            ["break-pane", "-d", "-s", rng.choice(panes)["id"], "-t", t],
        ]
        if winlink_safe_to_detach(state, wl["session"], wl["index"]):
            cands.append(["unlink-window", "-t", t])
        return rng.choice(cands)
    if kind == 3 and panes:
        safe_single = [
            p for p in panes
            if len(state["windows"][p["window"]]["panes"]) == 1 and pane_safe_to_remove(state, p)
        ]
        if safe_single:
            return ["kill-pane", "-t", rng.choice(safe_single)["id"]]
        return ["kill-pane", "-t", "%999"]
    if kind == 4:
        s = rng.choice(sessions)
        return ["new-session", "-d", "-s", s["name"], "cat", "-"]
    if kind == 5:
        s = rng.choice(sessions)
        return ["rename-session", "-t", s["id"], s["name"]]
    if kind == 6:
        cands = [
            ["select-window", "-Z"],
            ["kill-pane", "-f", "1"],
            ["kill-window", "-f", "1"],
            ["kill-session", "-f", "1"],
            ["move-pane", "-p", "50"],
            ["has-session", "extra"],
            ["set-environment", "-u", "MY_A", "val"],
            ["set-environment", "-r", "MY_A", "val"],
            ["list-sessions", "-O", "invalid-order", "-F", "#{session_id}"],
            ["unknown-cmd-xyz"],
        ]
        if cmd_is_covered(coverage, "unbind-key"):
            cands.append(["unbind-key", "-a", "-T", "kt1", "M-a"])
        if cmd_is_covered(coverage, "bind-key"):
            cands.append(["bind-key", "-T", "kt1", "M-a", "select-window -Z"])
        return rng.choice(cands)
    if kind == 7:
        return rng.choice((
            ["select-window", "-t", "@999"],
            ["select-pane", "-t", "%999"],
            ["kill-session", "-t", "$99"],
            ["rename-window", "-t", "nosuch:0", "x"],
            ["move-window", "-r", "-t", "nosuch"],
            ["show-environment", "-t", "nosuch"],
        ))
    if kind == 8 and links:
        wl = rng.choice(links)
        s = state["sessions_by_id"][wl["session"]]
        if len(s["winlinks"]) == 1 and s.get("attached", 0) == 0 and window_safe_to_remove(state, wl["window"]):
            return ["kill-window", "-t", f"{wl['session']}:{wl['index']}"]
        return ["select-window", "-T", "-t", f"{wl['session']}:{s['current_window']}"]
    return ["new-window", "-d", "-t", f"{sessions[0]['name']}:0.0", "cat", "-"]


def gen_edge_probe_cmd(rng, state, tracker, coverage=None):
    sessions = state["sessions"]
    links = all_winlinks(state)
    panes = all_panes(state)
    cands = [
        ["display-message", "-p", "%Y"],
        ["display-message", "-p", "#{buffer_name}"],
        ["display-message", "no-p-flag"],
        ["set-option", "-g", "history-limit", "2000"],
        ["set-option", "-g", "key-table", "root"],
        ["set-hook", "-g", "-B", "@mon:%*:#{pane_dead}", "display-message ok"],
        ["show-hooks", "-gB"],
        ["wait-for", "-E", "ch0"],
        ["source-file", "/tmp/*.conf"],
    ]
    if cmd_is_covered(coverage, "clear-prompt-history"):
        cands.extend((
            ["clear-prompt-history"],
            ["clear-prompt-history", "-T", "search"],
        ))
    if cmd_is_covered(coverage, "show-prompt-history"):
        cands.extend((
            ["show-prompt-history"],
            ["show-prompt-history", "-T", "command"],
            ["show-prompt-history", "-T", "missing"],
        ))
    if cmd_is_covered(coverage, "suspend-client"):
        cands.append(["suspend-client", "-t", "missing"])
    if coverage is not None:
        if not cmd_is_covered(coverage, "bind-key"):
            cands.append(["bind-key", "-T", "kt1", "M-a", "next-window"])
        if not cmd_is_covered(coverage, "unbind-key"):
            cands.append(["unbind-key", "-T", "kt1", "M-a"])
        if not cmd_is_covered(coverage, "list-keys"):
            cands.append(["list-keys", "-T", "prefix"])
        if not cmd_is_covered(coverage, "new-pane"):
            cands.append(["new-pane", "-x", "20", "-y", "6", "cat", "-"])
        if not cmd_is_covered(coverage, "send-keys"):
            cands.append(["send-keys", "a"])
    if sessions:
        s = rng.choice(sessions)
        cands.extend([
            ["new-session", "-d", "-t", s["name"], "-s", f"grp{rng.randrange(100)}"],
            ["next-window", "-a", "-t", s["id"]],
            ["previous-window", "-a", "-t", s["id"]],
            ["new-session", "-d", "-c", "/tmp", "-s", f"cd{rng.randrange(100)}", "cat", "-"],
        ])
    if links:
        wl = rng.choice(links)
        t = f"{wl['session']}:{wl['index']}"
        cands.extend([
            ["resize-window", "-t", t, rng.choice(("-a", "-A"))],
            ["new-window", "-d", "-e", "EDGE_V=1", "-t", wl["session"], "cat", "-"],
            ["rename-window", "-t", wl["window"], "café"],
        ])
        if tracker["saved_layouts"]:
            cands.append(["select-layout", "-t", t, rng.choice(tracker["saved_layouts"])])
    if panes:
        p = rng.choice(panes)
        cands.extend([
            ["resize-pane", "-Z", "-t", p["id"]],
            ["split-window", "-Z", "-h", "-t", p["id"], "cat", "-"],
            ["rotate-window", "-Z", "-t", p["window"]],
            ["break-pane", "-W", "-s", p["id"]],
            ["move-pane", "-P", "centre", "-t", p["id"]],
        ])
    return rng.choice(cands)


def gen_all_forms_cmd(rng, state, tracker):
    sessions = state["sessions"]
    links = all_winlinks(state)
    panes = all_panes(state)
    kind = rng.randrange(11)
    if kind == 0 and sessions:
        s = rng.choice(sessions)
        return ["new-session", "-d", "-t", s["name"], "-s", f"grp{rng.randrange(100)}"]
    if kind == 1 and sessions:
        s = rng.choice(sessions)
        return rng.choice((
            ["attach-session", "-t", s["name"]],
            ["switch-client", "-t", s["name"]],
        ))
    if kind == 2 and panes:
        p = rng.choice(panes)
        return rng.choice((
            ["resize-pane", "-Z", "-t", p["id"]],
            ["split-window", "-Z", "-h", "-t", p["id"], "cat", "-"],
            ["select-pane", "-l", "-Z", "-t", p["id"]],
            ["rotate-window", "-Z", "-t", p["window"]],
        ))
    if kind == 3 and panes:
        p = rng.choice(panes)
        return rng.choice((
            ["new-pane", "-t", p["window"], "-x", "20", "-y", "6", "cat", "-"],
            ["break-pane", "-W", "-s", p["id"]],
            ["move-pane", "-P", "centre", "-t", p["id"]],
        ))
    if kind == 4 and links:
        wl = rng.choice(links)
        non_ascii = rng.choice(("café", "β", "日本", "a\x01b"))
        return rng.choice((
            ["rename-window", "-t", wl["window"], non_ascii],
            ["rename-session", "-t", wl["session"], non_ascii],
            ["set-buffer", "-b", non_ascii, "hi"],
        ))
    if kind == 5 and panes:
        p = rng.choice(panes)
        return rng.choice((
            ["new-session", "-d", "-c", "/tmp", "-e", "CE_VAR=1", "-s", f"ce{rng.randrange(100)}", "cat", "-"],
            ["new-window", "-d", "-c", "/tmp", "-e", "CE_W=2", "-t", p["session"], "cat", "-"],
            ["split-window", "-d", "-c", "/tmp", "-e", "CE_P=3", "-t", p["id"], "cat", "-"],
        ))
    if kind == 6 and panes:
        p = rng.choice(panes)
        if rng.randrange(2) == 1 and window_can_respawn(state["windows"][p["window"]]):
            return ["respawn-window", "-k", "-t", p["window"], "cat", "-"]
        return ["respawn-pane", "-k", "-t", p["id"], "cat", "-"]
    if kind == 7 and panes:
        p = rng.choice(panes)
        return rng.choice((
            ["copy-mode", "-t", p["id"]],
            ["clock-mode", "-t", p["id"]],
            ["choose-tree", "-t", p["id"]],
            ["display-panes", "-N", "-t", p["id"]],
            ["find-window", "-t", p["id"], "w"],
        ))
    if kind == 8:
        return ["display-message", "-p", "#(echo hi)"]
    if kind == 9:
        return rng.choice((
            ["set-hook", "-g", "-B", "@mon:%*:#{pane_dead}", "display-message ok"],
            ["show-hooks", "-gB"],
            ["set-hook", "-g", "after-select-window", "display-message ok"],
            ["set-hook", "-gR", "after-lock-server"],
        ))
    return ["display-message", "-p", "-t", "@", "#{window_id}"]


SUB_GENERATORS = {
    "session": gen_session_cmd,
    "window_lifecycle": gen_window_lifecycle_cmd,
    "window_nav": gen_window_nav_cmd,
    "window_links": gen_window_links_cmd,
    "pane_lifecycle": gen_pane_lifecycle_cmd,
    "pane_nav_mark": gen_pane_nav_mark_cmd,
    "pane_move_layout": gen_pane_move_layout_cmd,
    "formats": gen_formats_cmd,
    "options": gen_options_cmd,
    "env_buf_keys": gen_env_buf_keys_cmd,
    "edge_invalid": gen_edge_invalid_cmd,
}


def gen_runtime_fail_cmd(rng, state):
    sessions = state["sessions"]
    links = all_winlinks(state)
    panes = all_panes(state)
    if not sessions:
        return rng.choice((
            ["has-session", "-t", "missing"],
            ["list-windows", "-a"],
            ["select-window", "-t", "0"],
            ["kill-session", "-t", "missing"],
        ))
    cands = [
        ["has-session", "-t", "nosuch"],
        ["select-window", "-t", "@999"],
        ["select-pane", "-t", "%999"],
        ["kill-session", "-t", "$99"],
        ["show-environment", "-t", "nosuch"],
        ["delete-buffer", "-b", "no-such-buf"],
    ]
    if links:
        wl = rng.choice(links)
        t = f"{wl['session']}:{wl['index']}"
        cands.extend([
            ["move-window", "-s", t, "-t", t],
            ["new-window", "-d", "-t", t, "cat", "-"],
        ])
    if panes:
        p = rng.choice(panes)
        cands.append(["join-pane", "-s", p["id"], "-t", p["id"]])
    return rng.choice(cands)


def gen_chained_cmd(rng, state, tracker, coverage=None):
    count = rng.choice((2, 2, 3))
    parts = []
    safe_cats = (
        "session",
        "window_lifecycle",
        "window_nav",
        "window_links",
        "pane_lifecycle",
        "pane_nav_mark",
        "pane_move_layout",
        "formats",
        "options",
        "env_buf_keys",
    )
    inject_fail_at = rng.randrange(count) if rng.random() < 0.45 else -1
    for idx in range(count):
        if idx > 0:
            parts.append(";")
        if idx == inject_fail_at:
            sub = gen_runtime_fail_cmd(rng, state)
        else:
            cat = rng.choice(safe_cats)
            if cat == "env_buf_keys":
                sub = gen_env_buf_keys_cmd(rng, state, tracker, coverage)
            else:
                sub = SUB_GENERATORS[cat](rng, state, tracker)
        parts.extend(sub)
    return parts


def sanitize_argv(raw_argv, allow_chains=True):
    argv = []
    for tok in raw_argv:
        b = to_bytes(tok)
        b = bytes(x for x in b if x != 0)
        if allow_chains and b == b";":
            argv.append(b";")
        else:
            argv.append(escape_semi(b))
    return argv


def gen_unattached_disposition(state, name, sweep=False):
    sessions = state["sessions"]
    if len(sessions) < 2 or any(s.get("group") for s in sessions):
        return None
    links = all_winlinks(state)
    for source in sessions:
        if source["attached"] == 0 or len(source["winlinks"]) != 1:
            continue
        link = source["winlinks"][0]
        if sum(wl["window"] == link["window"] for wl in links) != 1:
            continue
        target = next(s for s in sessions if s["id"] != source["id"])
        source_window = state["windows"][link["window"]]
        target_link = target["winlinks"][0]
        target_window = state["windows"][target_link["window"]]
        source_name = f"{source['id']}:{link['index']}"
        target_index = max(wl["index"] for wl in target["winlinks"]) + 1
        target_name = f"{target['id']}:{target_index}"
        commands = {
            "kill-window": [name, "-t", source_name],
            "unlink-window": [name, "-k", "-t", source_name],
            "move-window": [name, "-s", source_name, "-t", target_name],
        }
        if len(source_window["panes"]) == 1 and target_window["panes"] and not source_window["zoomed"]:
            source_pane = source_window["panes"][0]
            target_pane = target_window["panes"][0]
            if not target_window["zoomed"] and all(
                not pane.get("floating") and not pane.get("modal") for pane in (source_pane, target_pane)
            ):
                commands.update({
                    "kill-pane": [name, "-t", source_pane["id"]],
                    "break-pane": [name, "-d", "-s", source_pane["id"], "-t", target_name],
                    "join-pane": [name, "-d", "-s", source_pane["id"], "-t", target_pane["id"]],
                    "move-pane": [name, "-d", "-s", source_pane["id"], "-t", target_pane["id"]],
                })
        if name in commands:
            options = []
            if sweep:
                options.extend(("set-option", "-t", source["id"], "detach-on-destroy", "off", ";"))
            mode = "on" if sweep else "keep-last"
            return [*options, "set-option", "-t", source["id"], "destroy-unattached", mode, ";", *commands[name]]
    return None


def generate_online_step(rng, state, clients_live, tracker, confdir, all_forms, coverage=None, allow_chains=True, workdir=None):
    table = list(STEP_CATEGORIES)
    if allow_chains:
        table.append(("chained", CHAINED_WEIGHT))
    if coverage is not None:
        table.append(("edge_probe", EDGE_PROBE_WEIGHT))
    if all_forms:
        table.append(("all_forms", ALL_FORMS_WEIGHT))
    if not state["sessions"] and rng.random() < 0.65:
        category = "session"
    else:
        category = pick_weighted(rng, table)
    if category == "queue_ops":
        if allow_chains:
            skind, client_spec, payload, files = gen_queue_op_step(rng, state, tracker, clients_live, confdir, workdir=workdir)
            return category, client_spec, skind, payload, files
        category = "formats"
    if category == "clients":
        raw_argv, client_spec = gen_clients_cmd(rng, state, tracker, clients_live, allow_chains)
        argv = sanitize_argv(raw_argv, allow_chains=allow_chains)
        if client_spec != "-" and argv_safe_for_ctrl(argv):
            line_bytes, _ = quote_ctrl_argv(argv, allow_chains=allow_chains)
            return category, client_spec, "text", line_bytes, ()
        return category, "-", "argv", argv, ()
    if category == "chained":
        raw_argv = gen_chained_cmd(rng, state, tracker, coverage)
    elif category == "edge_probe":
        raw_argv = gen_edge_probe_cmd(rng, state, tracker, coverage)
    elif category == "all_forms":
        raw_argv = gen_all_forms_cmd(rng, state, tracker)
    elif category == "env_buf_keys":
        raw_argv = gen_env_buf_keys_cmd(rng, state, tracker, coverage)
    elif category == "edge_invalid":
        raw_argv = gen_edge_invalid_cmd(rng, state, tracker, coverage)
    elif category == "pane_lifecycle":
        raw_argv = gen_pane_lifecycle_cmd(rng, state, tracker, maintenance=True)
    else:
        raw_argv = SUB_GENERATORS[category](rng, state, tracker)
    if allow_chains and clients_live and raw_argv:
        name = resolve_command_name(raw_argv[0])
        if name in {"break-pane", "join-pane", "kill-pane", "kill-window", "move-pane", "move-window", "unlink-window"}:
            disposition = gen_unattached_disposition(state, name)
            if disposition is not None:
                chance = rng.random()
                if chance < 0.10:
                    if chance < 0.05:
                        disposition = gen_unattached_disposition(state, name, sweep=True)
                    return category, "-", "argv", sanitize_argv(disposition), ()
    argv = sanitize_argv(raw_argv, allow_chains=allow_chains)
    use_ctrl = False
    cid = "-"
    if (
        clients_live
        and category not in ("all_forms", "edge_probe")
        and argv_safe_for_ctrl(argv)
        and rng.random() < 0.50
    ):
        use_ctrl = True
        cid = rng.randrange(len(clients_live))
    if use_ctrl:
        line_bytes, _ = quote_ctrl_argv(argv, allow_chains=allow_chains)
        return category, cid, "text", line_bytes, ()
    return category, "-", "argv", argv, ()


def build_random_setup(rng):
    w, h = rng.choice(INITIAL_SIZES[:6])
    n_sessions = pick_weighted(rng, ((1, 15), (2, 50), (3, 35)))
    setup = []
    used_names = set()
    for si in range(n_sessions):
        sname = pick_ascii_name(rng, ASCII_SESSION_NAMES[:10], used_names)
        used_names.add(sname)
        wname = pick_ascii_name(rng, ASCII_WINDOW_NAMES[:10])
        setup.append([
            b"new-session",
            b"-d",
            b"-s",
            sname.encode("utf-8"),
            b"-n",
            wname.encode("utf-8"),
            b"-x",
            str(w).encode("ascii"),
            b"-y",
            str(h).encode("ascii"),
            b"cat",
            b"-",
        ])
    if rng.random() < 0.65:
        wname = pick_ascii_name(rng, ASCII_WINDOW_NAMES[:10])
        setup.append([
            b"new-window",
            b"-d",
            b"-t",
            b"$0",
            b"-n",
            wname.encode("utf-8"),
            b"cat",
            b"-",
        ])
    linked_two = False
    if n_sessions >= 2 and rng.random() < 0.50:
        setup.append([
            b"link-window",
            b"-d",
            b"-s",
            b"$0:0",
            b"-t",
            b"$1:1",
        ])
        linked_two = True
    if rng.random() < 0.55:
        setup.append([
            b"split-window",
            b"-d",
            b"-h" if rng.random() < 0.5 else b"-v",
            b"-t",
            b"$0:0",
            b"cat",
            b"-",
        ])
    n_clients = pick_weighted(rng, ((0, 10), (1, 20), (2, 45), (3, 25)))
    if n_clients >= 2:
        ws_mode = rng.choice((b"largest", b"smallest"))
        setup.append([b"set-window-option", b"-g", b"window-size", ws_mode])
    work_sub = rng.choice(("work", "proj", "dir_a"))
    cli_env_extra = (
        rng.choice((
            {"DISPLAY": ":9"},
            {"DISPLAY": ":9", "WINDOWID": "42"},
            {"SSH_AUTH_SOCK": "/tmp/tmuxspec-sock0"},
        ))
        if rng.random() < 0.60
        else {}
    )
    if n_clients >= 2 and rng.random() < 0.50:
        non_utf8_idx = n_clients - 1
    elif n_clients == 1 and rng.random() < 0.30:
        non_utf8_idx = 0
    else:
        non_utf8_idx = -1
    client_specs = []
    for ci in range(n_clients):
        sid = f"${ci % n_sessions}"
        flags = "no-output,new-layouts" if (ci == 1 and rng.random() < 0.50) else "no-output"
        size = rng.choice(CLIENT_SIZES) if rng.random() < 0.75 else None
        utf8 = ci != non_utf8_idx
        cwd_sub = rng.choice((work_sub, f"cdir{ci}"))
        env_extra = rng.choice((
            {},
            {"DISPLAY": f":{10 + ci}"},
            {"DISPLAY": f":{10 + ci}", "WINDOWID": str(100 + ci)},
        ))
        client_specs.append({
            "session": sid,
            "flags": flags,
            "size": size,
            "utf8": utf8,
            "cwd_sub": cwd_sub,
            "env_extra": env_extra,
        })
    return setup, client_specs, work_sub, linked_two, cli_env_extra


def gen_wide_groups_cmd(rng, state, tracker):
    sessions = state["sessions"]
    existing_names = {s["name"] for s in sessions}
    grouped_sessions = [s for s in sessions if s.get("grouped")]
    existing_groups = sorted({s["group"] for s in grouped_sessions if s.get("group")})
    weights = []
    if len(sessions) < 8:
        weights.append(("new_group_sess", 72 if not grouped_sessions else 26))
    if grouped_sessions:
        weights.append(("group_win_cmd", 44))
        weights.append(("kill_group", 12))
    else:
        weights.append(("kill_group", 8))
    weights.append(("query_groups", 16))
    choice = pick_weighted(rng, weights)
    if choice == "new_group_sess":
        argv = ["new-session", "-d"]
        if rng.random() < 0.25:
            argv.append("-A")
        if rng.random() < 0.70:
            want_dup = bool(existing_names) and rng.random() < 0.12
            sname = pick_ascii_name(rng, ASCII_SESSION_NAMES, existing_names, want_dup=want_dup)
            argv.extend(["-s", sname])
        err_roll = rng.random()
        if err_roll < 0.14:
            bad_kind = rng.randrange(3)
            if bad_kind == 0:
                argv.extend(["-t", rng.choice(("bad:grp", "bad.grp", ""))])
            elif bad_kind == 1:
                t = rng.choice(sessions)["name"] if sessions else rng.choice(WIDE_GROUP_NAMES)
                argv.extend(["-t", t, "-n", "errwin"])
            else:
                t = rng.choice(sessions)["id"] if sessions else rng.choice(WIDE_GROUP_NAMES)
                argv.extend(["-t", t, "cat", "-"])
            return argv
        t_roll = rng.random()
        if existing_groups and t_roll < 0.28:
            t = rng.choice(existing_groups)
        elif sessions and t_roll < 0.56:
            t = rng.choice(sessions)["name"]
        elif sessions and t_roll < 0.76:
            t = rng.choice(sessions)["id"]
        elif sessions and t_roll < 0.86:
            t = "=" + rng.choice(sessions)["name"]
        else:
            t = rng.choice(WIDE_GROUP_NAMES)
        argv.extend(["-t", t])
        if rng.random() < 0.22:
            w, h = rng.choice(INITIAL_SIZES[:6])
            argv.extend(["-x", str(w), "-y", str(h)])
        if rng.random() < 0.30:
            argv.append("-P")
            if rng.random() < 0.70:
                argv.extend([
                    "-F",
                    "#{session_id}|#{session_name}|#{session_grouped}|#{session_group}|#{session_group_size}|#{session_group_list}",
                ])
        return argv
    if choice == "group_win_cmd":
        gs = rng.choice(grouped_sessions)
        glinks = gs["winlinks"]
        op = pick_weighted(rng, (
            ("neww", 16),
            ("selectw", 16),
            ("nav", 12),
            ("renamew", 10),
            ("movew", 12),
            ("linkw", 12),
            ("unlinkw", 8),
            ("swapw", 10),
            ("killw", 8),
            ("rotatew", 6),
            ("listw", 10),
        ))
        if op == "neww":
            argv = ["new-window"]
            if rng.random() < 0.50:
                argv.append("-d")
            if rng.random() < 0.25:
                argv.append(rng.choice(("-a", "-b", "-k")))
            used = {wl["index"] for wl in glinks}
            free = [i for i in range(0, 10) if i not in used]
            if free and rng.random() < 0.65:
                argv.extend(["-t", f"{gs['id']}:{rng.choice(free)}"])
            else:
                argv.extend(["-t", f"{gs['name']}:"])
            if rng.random() < 0.60:
                argv.extend(["-n", pick_ascii_name(rng, ASCII_WINDOW_NAMES)])
            argv.extend(["cat", "-"])
            return argv
        if op == "selectw":
            argv = ["select-window"]
            if rng.random() < 0.30:
                argv.append(rng.choice(("-n", "-p", "-l", "-T")))
            if glinks and rng.random() < 0.85:
                wl = rng.choice(glinks)
                argv.extend(["-t", f"{gs['id']}:{wl['index']}" if rng.random() < 0.6 else f"{gs['name']}:{wl['index']}"])
            else:
                argv.extend(["-t", f"{gs['id']}:99"])
            return argv
        if op == "nav":
            cmd = rng.choice(("next-window", "previous-window", "last-window"))
            argv = [cmd]
            if cmd != "last-window" and rng.random() < 0.25:
                argv.append("-a")
            argv.extend(["-t", gs["id"] if rng.random() < 0.6 else gs["name"]])
            return argv
        if op == "renamew":
            argv = ["rename-window"]
            if glinks:
                wl = rng.choice(glinks)
                argv.extend(["-t", f"{gs['id']}:{wl['index']}"])
            argv.append(pick_ascii_name(rng, ASCII_WINDOW_NAMES))
            return argv
        if op == "movew":
            argv = ["move-window"]
            if rng.random() < 0.45:
                argv.append("-d")
            if rng.random() < 0.25:
                argv.append("-r")
                argv.extend(["-t", gs["id"]])
                return argv
            if rng.random() < 0.20:
                argv.append("-k")
            if glinks:
                wl = rng.choice(glinks)
                argv.extend(["-s", f"{gs['id']}:{wl['index']}"])
            used = {wl["index"] for wl in glinks}
            free = [i for i in range(0, 12) if i not in used]
            if free and rng.random() < 0.65:
                argv.extend(["-t", f"{gs['id']}:{rng.choice(free)}"])
            else:
                argv.extend(["-t", pick_winidx_target(rng, state, allow_bad=True, prefer_free=True)])
            return argv
        if op == "linkw":
            argv = ["link-window"]
            if rng.random() < 0.50:
                argv.append("-d")
            if rng.random() < 0.25:
                argv.append("-k")
            other_links = [wl for wl in all_winlinks(state) if wl["session"] != gs["id"]]
            if other_links and rng.random() < 0.60:
                src = rng.choice(other_links)
                argv.extend(["-s", f"{src['session']}:{src['index']}"])
                used = {wl["index"] for wl in glinks}
                free = [i for i in range(0, 12) if i not in used]
                t = f"{gs['id']}:{rng.choice(free)}" if free else f"{gs['id']}:"
                argv.extend(["-t", t])
            elif glinks:
                src = rng.choice(glinks)
                argv.extend(["-s", f"{gs['id']}:{src['index']}", "-t", pick_winidx_target(rng, state, allow_bad=True, prefer_free=True)])
            else:
                argv.extend(["-s", "@999", "-t", f"{gs['id']}:"])
            return argv
        if op == "unlinkw":
            argv = ["unlink-window"]
            if rng.random() < 0.30:
                argv.append("-k")
            same_grp = [s for s in sessions if s["group"] == gs["group"]]
            safe_g = [
                wl for wl in glinks
                if all(len(s["winlinks"]) > 1 or s.get("attached", 0) == 0 for s in same_grp)
                and window_safe_to_remove(state, wl["window"])
            ]
            if safe_g:
                wl = rng.choice(safe_g)
                argv.extend(["-t", f"{gs['id']}:{wl['index']}"])
            else:
                argv.extend(["-t", f"{gs['id']}:99"])
            return argv
        if op == "swapw":
            argv = ["swap-window"]
            if rng.random() < 0.40:
                argv.append("-d")
            if len(glinks) >= 2:
                w1, w2 = rng.sample(glinks, 2)
                argv.extend(["-s", f"{gs['id']}:{w1['index']}", "-t", f"{gs['id']}:{w2['index']}"])
            elif glinks:
                w1 = glinks[0]
                argv.extend(["-s", f"{gs['id']}:{w1['index']}", "-t", pick_window_target(rng, state, allow_bad=True, allow_none=False)])
            else:
                argv.extend(["-s", "@999", "-t", "@998"])
            return argv
        if op == "killw":
            argv = ["kill-window"]
            same_grp = [s for s in sessions if s["group"] == gs["group"]]
            safe_g = [
                wl for wl in glinks
                if all(len(s["winlinks"]) > 1 or s.get("attached", 0) == 0 for s in same_grp)
                and window_safe_to_remove(state, wl["window"])
            ]
            if safe_g:
                wl = rng.choice(safe_g)
                argv.extend(["-t", f"{gs['id']}:{wl['index']}"])
            else:
                argv.extend(["-t", f"{gs['id']}:99"])
            return argv
        if op == "rotatew":
            argv = ["rotate-window", rng.choice(("-D", "-U"))]
            if glinks:
                wl = rng.choice(glinks)
                argv.extend(["-t", f"{gs['id']}:{wl['index']}"])
            return argv
        return [
            "list-windows",
            "-t",
            gs["id"],
            "-F",
            "#{session_id}|#{session_group}|#{window_index}|#{window_id}|#{window_active}|#{window_linked}|#{window_linked_sessions}",
        ]
    if choice == "kill_group":
        safe_grp = [
            s for s in grouped_sessions
            if any(o["group"] != s["group"] for o in sessions)
            and all(o.get("attached", 0) == 0 for o in sessions if o["group"] == s["group"])
        ]
        argv = ["kill-session", "-g"]
        if safe_grp and rng.random() < 0.75:
            s = rng.choice(safe_grp)
            argv.extend(["-t", s["id"] if rng.random() < 0.6 else s["name"]])
        else:
            argv.extend(["-t", rng.choice(("nosuch", "$99", "grp99"))])
        return argv
    if rng.random() < 0.60:
        return [
            "list-sessions",
            "-F",
            "#{session_id}|#{session_name}|#{session_grouped}|#{session_group}|#{session_group_size}|#{session_group_list}|#{session_group_attached}|#{session_group_attached_list}|#{session_group_many_attached}",
        ]
    t = rng.choice(grouped_sessions)["id"] if grouped_sessions else pick_session_target(rng, state, allow_bad=True, allow_none=False)
    return [
        "display-message",
        "-p",
        "-t",
        t,
        "#{session_id}|#{session_grouped}|#{session_group}|#{session_group_size}|#{session_group_list}",
    ]


def gen_wide_floating_cmd(rng, state, tracker):
    panes = all_panes(state)
    floating_panes = [p for p in panes if p.get("floating")]
    tiled_panes = [p for p in panes if not p.get("floating")]
    weights = [
        ("new_pane", 65 if not floating_panes else (32 if len(floating_panes) < 2 else 20)),
        ("break_W", 14),
        ("move_pane", 24 if floating_panes else 10),
        ("float_ops", 34 if floating_panes else 10),
    ]
    choice = pick_weighted(rng, weights)
    if choice == "new_pane":
        argv = ["new-pane"]
        if rng.random() < 0.35:
            argv.append("-d")
        if rng.random() < 0.25:
            argv.append("-A")
        is_modal = rng.random() < 0.20
        if is_modal:
            argv.append("-O")
            if rng.random() < 0.35:
                argv.append(rng.choice(("-K", "-C", "-D")))
        elif rng.random() < 0.12:
            argv.append("-L")
        if rng.random() < 0.18:
            argv.append("-Z")
        if rng.random() < 0.15:
            argv.append(rng.choice(("-k", "-m")))
        if rng.random() < 0.60:
            if rng.random() < 0.10:
                argv.extend(["-x", "0", "-y", "0"])
            else:
                argv.extend(["-x", rng.choice(("20", "30", "40", "50%")), "-y", rng.choice(("6", "10", "14", "40%"))])
        if rng.random() < 0.45:
            if rng.random() < 0.08:
                argv.extend(["-X", "badpos", "-Y", "0"])
            else:
                argv.extend(["-X", rng.choice(("0", "4", "10", "15%", "50%")), "-Y", rng.choice(("0", "2", "6", "20%", "50%"))])
        if rng.random() < 0.30:
            argv.extend(["-B", rng.choice(WIDE_BORDER_LINES + ("bogus-border",))])
        if rng.random() < 0.25:
            argv.extend([rng.choice(("-s", "-S", "-R")), rng.choice(("fg=red", "bg=blue", "default"))])
        if rng.random() < 0.30:
            argv.extend(["-T", rng.choice(("flt0", "pop1", "#{window_name}"))])
        if rng.random() < 0.30:
            argv.append("-P")
            if rng.random() < 0.70:
                argv.extend(["-F", "#{pane_id}|#{pane_floating}|#{pane_modal}|#{pane_z}|#{pane_width}x#{pane_height}"])
        if rng.random() < 0.85:
            t = pick_window_target(rng, state, allow_bad=True, allow_none=False)
            argv.extend(["-t", t])
        if rng.random() < 0.35:
            argv.append("-E")
        else:
            argv.extend(["cat", "-"])
        return argv
    if choice == "break_W":
        argv = ["break-pane", "-W"]
        if rng.random() < 0.40:
            argv.append("-d")
        if rng.random() < 0.35:
            argv.extend(["-x", "28", "-y", "8"])
        if rng.random() < 0.30:
            argv.extend(["-X", "3", "-Y", "2"])
        if rng.random() < 0.30:
            argv.extend(["-P", "-F", "#{pane_id}|#{pane_floating}|#{pane_width}x#{pane_height}"])
        cands = [p for p in tiled_panes if len(state["windows"].get(p["window"], {}).get("panes", [])) >= 2]
        if cands and rng.random() < 0.80:
            argv.extend(["-s", rng.choice(cands)["id"]])
        else:
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=False)
            argv.extend(["-s", t])
        return argv
    if choice == "move_pane":
        target_p = rng.choice(floating_panes) if floating_panes else (rng.choice(panes) if panes else None)
        t_id = target_p["id"] if (target_p is not None and rng.random() < 0.88) else "%999"
        mode = pick_weighted(rng, (("pos", 34), ("xy", 22), ("rel", 18), ("z", 14), ("tile", 12)))
        if mode == "pos":
            return ["move-pane", "-P", rng.choice(WIDE_FLOAT_POSITIONS), "-t", t_id]
        if mode == "xy":
            argv = ["move-pane"]
            if rng.random() < 0.10:
                argv.extend(["-X", "badpos"])
            else:
                if rng.random() < 0.80:
                    argv.extend(["-X", rng.choice(("0", "5", "12", "20%", "50%"))])
                if rng.random() < 0.80:
                    argv.extend(["-Y", rng.choice(("0", "3", "8", "20%", "50%"))])
            argv.extend(["-t", t_id])
            return argv
        if mode == "rel":
            d = rng.choice(("-U", "-D", "-L", "-R"))
            flag = d + rng.choice(("", "2", "4"))
            return ["move-pane", flag, "-t", t_id]
        if mode == "z":
            return ["move-pane", "-z", rng.choice(("0", "1", "3", "10")), "-t", t_id]
        argv = ["move-pane"]
        if rng.random() < 0.40:
            argv.append("-d")
        argv.append(rng.choice(("-h", "-v")))
        if rng.random() < 0.25:
            argv.append(rng.choice(("-b", "-f")))
        if floating_panes and tiled_panes:
            src = rng.choice(floating_panes)
            dst = rng.choice(tiled_panes)
            argv.extend(["-s", src["id"], "-t", dst["id"]])
        else:
            argv.extend(["-s", t_id, "-t", pick_pane_target(rng, state, allow_bad=True, allow_none=False)])
        return argv
    fp = rng.choice(floating_panes) if floating_panes else (rng.choice(panes) if panes else None)
    fp_id = fp["id"] if fp is not None else "%999"
    op = pick_weighted(rng, (
        ("select", 20),
        ("resize", 20),
        ("swap", 14),
        ("split", 12),
        ("join", 12),
        ("kill", 10),
        ("break", 8),
        ("list", 14),
    ))
    if op == "select":
        argv = ["select-pane"]
        if rng.random() < 0.25:
            argv.append("-Z")
        sub = rng.random()
        if sub < 0.30:
            argv.extend(["-T", rng.choice(("ftitle", "pop_t", ""))])
        elif sub < 0.50:
            argv.append(rng.choice(("-m", "-M")))
        elif sub < 0.70:
            argv.append(rng.choice(("-U", "-D", "-L", "-R", "-l")))
        argv.extend(["-t", fp_id])
        return argv
    if op == "resize":
        argv = ["resize-pane", "-t", fp_id]
        if rng.random() < 0.25:
            argv.append("-Z")
        elif rng.random() < 0.55:
            width = rng.choice(("16", "24", "36"))
            height = rng.choice(("5", "9", "13"))
            if fp is not None and fp["floating"] and state["windows"][fp["window"]]["zoomed"] and height == "13":
                height = "bad"
            argv.extend(["-x", width, "-y", height])
        else:
            argv.extend([rng.choice(("-U", "-D", "-L", "-R")), rng.choice(("1", "3"))])
        return argv
    if op == "swap":
        argv = ["swap-pane"]
        if rng.random() < 0.35:
            argv.append("-d")
        if rng.random() < 0.25:
            argv.append("-Z")
        if rng.random() < 0.30:
            argv.extend([rng.choice(("-D", "-U")), "-t", fp_id])
        else:
            others = [p for p in panes if p["id"] != fp_id]
            other_id = rng.choice(others)["id"] if others else "%999"
            argv.extend(["-s", fp_id, "-t", other_id])
        return argv
    if op == "split":
        argv = ["split-window", rng.choice(("-h", "-v"))]
        if rng.random() < 0.35:
            argv.append("-d")
        target = fp_id
        mode = rng.random()
        if mode < 0.25:
            argv.append("-Z")
        elif mode >= 0.80 and fp is not None and fp.get("floating"):
            tiled = next((p for p in tiled_panes if p["window"] == fp["window"]), None)
            if tiled is not None:
                argv.append("-f")
                target = tiled["id"]
        argv.extend(["-t", target, "cat", "-"])
        return argv
    if op == "join":
        argv = ["join-pane", rng.choice(("-h", "-v"))]
        if rng.random() < 0.35:
            argv.append("-d")
        others = [p for p in panes if p["id"] != fp_id]
        other_id = rng.choice(others)["id"] if others else "%999"
        direction = rng.random()
        if direction < 0.55:
            if direction < 0.12:
                argv.append("-f")
            argv.extend(["-s", fp_id, "-t", other_id])
        else:
            argv.extend(["-s", other_id, "-t", fp_id])
        return argv
    if op == "kill":
        if fp is not None and pane_safe_to_remove(state, fp):
            return ["kill-pane", "-t", fp_id]
        return ["kill-pane", "-t", "%999"]
    if op == "break":
        if fp is not None and pane_safe_to_remove(state, fp):
            argv = ["break-pane"]
            if rng.random() < 0.45:
                argv.append("-d")
            argv.extend(["-s", fp_id])
            return argv
        return ["break-pane", "-s", "%999"]
    if rng.random() < 0.55:
        return [
            "list-panes",
            "-a",
            "-F",
            "#{pane_id}|#{pane_index}|#{pane_floating}|#{pane_modal}|#{pane_z}|#{pane_left},#{pane_top},#{pane_width}x#{pane_height}|#{window_modal_pane}",
        ]
    return [
        "display-message",
        "-p",
        "-t",
        fp_id,
        "#{pane_id}|#{pane_floating}|#{pane_modal}|#{pane_z}|#{pane_title}|#{window_modal_pane}",
    ]


def gen_wide_zoom_cmd(rng, state, tracker, clients_live=()):
    panes = all_panes(state)
    wins = list(state["windows"].values())
    zoomed_wins = [w for w in wins if w.get("zoomed")]
    multi_wins = [w for w in wins if len(w["panes"]) >= 2]
    weights = [
        ("resize_Z", 36 if not zoomed_wins else 20),
        ("split_Z", 14),
        ("select_Z", 16),
        ("last_Z", 10),
        ("swap_Z", 12),
        ("rotate_Z", 10),
        ("unzoom_select", 10 if zoomed_wins else 4),
        ("query_zoom", 10),
    ]
    if clients_live:
        weights.append(("switch_Z", 12))
    choice = pick_weighted(rng, weights)
    if choice == "resize_Z":
        if not zoomed_wins and multi_wins and rng.random() < 0.80:
            w = rng.choice(multi_wins)
            p = rng.choice(w["panes"])
            return ["resize-pane", "-Z", "-t", p["id"]], "-"
        if zoomed_wins:
            mode = rng.random()
            if mode < 0.65:
                w = rng.choice(zoomed_wins)
                p = rng.choice(w["panes"])
                return ["resize-pane", "-TZ" if mode < 0.10 else "-Z", "-t", p["id"]], "-"
        t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        argv = ["resize-pane", "-Z"]
        if t is not None:
            argv.extend(["-t", t])
        return argv, "-"
    if choice == "split_Z":
        argv = ["split-window", "-Z", rng.choice(("-h", "-v"))]
        if rng.random() < 0.40:
            argv.append("-d")
        if zoomed_wins and rng.random() < 0.65:
            t = rng.choice(rng.choice(zoomed_wins)["panes"])["id"]
        else:
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=False)
        argv.extend(["-t", t, "cat", "-"])
        return argv, "-"
    if choice == "select_Z":
        argv = ["select-pane", "-Z"]
        if zoomed_wins and rng.random() < 0.70:
            w = rng.choice(zoomed_wins)
            if rng.random() < 0.55 and len(w["panes"]) >= 2:
                argv.extend(["-t", rng.choice(w["panes"])["id"]])
            else:
                argv.extend([rng.choice(("-U", "-D", "-L", "-R", "-l")), "-t", w["id"]])
        else:
            if rng.random() < 0.50:
                argv.append(rng.choice(("-U", "-D", "-L", "-R", "-l")))
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        return argv, "-"
    if choice == "last_Z":
        argv = ["last-pane", "-Z"]
        if zoomed_wins and rng.random() < 0.70:
            argv.extend(["-t", rng.choice(zoomed_wins)["id"]])
        else:
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        return argv, "-"
    if choice == "swap_Z":
        argv = ["swap-pane", "-Z"]
        if rng.random() < 0.40:
            argv.append("-d")
        target_w = rng.choice(zoomed_wins) if zoomed_wins else (rng.choice(multi_wins) if multi_wins else None)
        if target_w is not None and len(target_w["panes"]) >= 2 and rng.random() < 0.65:
            p1, p2 = rng.sample(target_w["panes"], 2)
            argv.extend(["-s", p1["id"], "-t", p2["id"]])
        else:
            argv.append(rng.choice(("-D", "-U")))
            if target_w is not None:
                argv.extend(["-t", target_w["panes"][0]["id"]])
        return argv, "-"
    if choice == "rotate_Z":
        argv = ["rotate-window", "-Z", rng.choice(("-D", "-U"))]
        target_w = rng.choice(zoomed_wins) if zoomed_wins else (rng.choice(multi_wins) if multi_wins else None)
        if target_w is not None and rng.random() < 0.85:
            argv.extend(["-t", target_w["id"]])
        else:
            argv.extend(["-t", "@999"])
        return argv, "-"
    if choice == "switch_Z":
        cid = rng.randrange(len(clients_live))
        cname = clients_live[cid]["name"].decode("utf-8", "replace")
        argv = ["switch-client", "-Z"]
        if rng.random() < 0.35:
            argv.extend(["-c", cname])
        if rng.random() < 0.40:
            argv.append(rng.choice(("-n", "-p", "-l")))
        elif zoomed_wins and rng.random() < 0.60:
            w = rng.choice(zoomed_wins)
            p = rng.choice(w["panes"])
            argv.extend(["-t", p["id"] if rng.random() < 0.5 else f"{p['session']}:{p['window_index']}"])
        elif state["sessions"]:
            argv.extend(["-t", rng.choice(state["sessions"])["id"]])
        return argv, cid
    if choice == "unzoom_select":
        if zoomed_wins:
            w = rng.choice(zoomed_wins)
            inactive = [p for p in w["panes"] if not p["active"]]
            p = rng.choice(inactive) if inactive else rng.choice(w["panes"])
            return ["select-pane", "-t", p["id"]], "-"
        t = pick_pane_target(rng, state, allow_bad=True, allow_none=False)
        return ["select-pane", "-t", t], "-"
    if rng.random() < 0.50:
        return ["list-windows", "-a", "-F", "#{window_id}|#{window_zoomed_flag}|#{window_flags}|#{window_panes}"], "-"
    return ["list-panes", "-a", "-F", "#{pane_id}|#{pane_zoomed}|#{pane_active}|#{pane_width}x#{pane_height}"], "-"


def gen_wide_sizes_cmd(rng, state, tracker, clients_live=()):
    sessions = state["sessions"]
    wids = list(state["windows"].keys())
    weights = [
        ("window_size_opt", 22),
        ("aggressive_opt", 16),
        ("default_size_opt", 12),
        ("resize_win", 14),
        ("query_sizes", 10),
    ]
    if clients_live:
        weights.extend((
            ("refresh_C", 28),
            ("ignore_size", 14),
            ("switch_sess", 12),
        ))
    choice = pick_weighted(rng, weights)
    if choice == "refresh_C":
        cid = rng.randrange(len(clients_live))
        cname = clients_live[cid]["name"].decode("utf-8", "replace")
        argv = ["refresh-client"]
        if rng.random() < 0.40:
            argv.extend(["-t", cname])
        if rng.random() < 0.12:
            argv.extend(["-C", rng.choice(("0x0", "bad", "20000x20"))])
        elif wids and rng.random() < 0.28:
            wid = rng.choice(wids)
            w, h = rng.choice(CLIENT_SIZES)
            argv.extend(["-C", f"{wid}:{w}x{h}" if rng.random() < 0.72 else f"{wid}:"])
        else:
            w, h = rng.choice(CLIENT_SIZES)
            sep = "," if rng.random() < 0.28 else "x"
            argv.extend(["-C", f"{w}{sep}{h}"])
        return argv, cid
    if choice == "window_size_opt":
        argv = ["set-window-option"]
        if rng.random() < 0.55:
            argv.append("-g")
        else:
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.18:
            argv.extend(["-u", "window-size"])
        else:
            argv.extend(["window-size", rng.choice(("largest", "smallest", "latest", "manual", "bogus"))])
        return argv, "-"
    if choice == "aggressive_opt":
        argv = ["set-window-option"]
        if rng.random() < 0.55:
            argv.append("-g")
        else:
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.20:
            argv.extend(["-u", "aggressive-resize"])
        else:
            argv.extend(["aggressive-resize", rng.choice(("on", "off"))])
        return argv, "-"
    if choice == "default_size_opt":
        argv = ["set-option"]
        if rng.random() < 0.55:
            argv.append("-g")
        else:
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.20:
            argv.extend(["-u", "default-size"])
        else:
            argv.extend(["default-size", rng.choice(("80x24", "100x30", "60x20", "120x35", "bad"))])
        return argv, "-"
    if choice == "ignore_size":
        cid = rng.randrange(len(clients_live))
        cname = clients_live[cid]["name"].decode("utf-8", "replace")
        argv = ["refresh-client"]
        if rng.random() < 0.40:
            argv.extend(["-t", cname])
        argv.extend(["-f", rng.choice(("ignore-size", "!ignore-size", "no-output,ignore-size"))])
        return argv, cid
    if choice == "resize_win":
        argv = ["resize-window"]
        t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        mode = rng.random()
        if mode < 0.28:
            argv.append(rng.choice(("-a", "-A")))
        elif mode < 0.72:
            w, h = rng.choice(CLIENT_SIZES)
            argv.extend(["-x", str(w), "-y", str(h)])
        else:
            argv.extend([rng.choice(("-U", "-D", "-L", "-R")), rng.choice(("2", "5"))])
        return argv, "-"
    if choice == "switch_sess":
        cid = rng.randrange(len(clients_live))
        cname = clients_live[cid]["name"].decode("utf-8", "replace")
        argv = ["switch-client", "-E"]
        if rng.random() < 0.35:
            argv.extend(["-c", cname])
        links = all_winlinks(state)
        if links and rng.random() < 0.45:
            wl = rng.choice(links)
            argv.extend(["-t", f"{wl['session']}:{wl['index']}"])
        elif sessions:
            argv.extend(["-t", rng.choice(sessions)["id"]])
        return argv, cid
    t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
    argv = ["display-message", "-p"]
    if t is not None:
        argv.extend(["-t", t])
    argv.append("#{window_id}|#{window_width}x#{window_height}|#{window_size}|#{aggressive-resize}|#{window_active_clients}")
    return argv, "-"


def gen_wide_lock_cmd(rng, state, tracker, clients_live=()):
    choice = pick_weighted(rng, (
        ("lock_server", 26),
        ("lock_session", 28),
        ("lock_client", 24),
        ("lock_opt", 12),
        ("lock_hook", 10),
    ))
    if choice == "lock_server":
        if rng.random() < 0.12:
            return ["lock-server", "extra"], "-"
        cid = rng.randrange(len(clients_live)) if (clients_live and rng.random() < 0.45) else "-"
        return ["lock-server"], cid
    if choice == "lock_session":
        argv = ["lock-session"]
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        cid = rng.randrange(len(clients_live)) if (clients_live and rng.random() < 0.45) else "-"
        return argv, cid
    if choice == "lock_client":
        argv = ["lock-client"]
        if clients_live and rng.random() < 0.72:
            cid = rng.randrange(len(clients_live))
            cname = clients_live[cid]["name"].decode("utf-8", "replace")
            if rng.random() < 0.60:
                argv.extend(["-t", cname])
                return argv, (cid if rng.random() < 0.50 else "-")
            return argv, cid
        if rng.random() < 0.65:
            argv.extend(["-t", "nosuch-cli"])
        return argv, "-"
    if choice == "lock_opt":
        argv = ["set-option"]
        if rng.random() < 0.60:
            argv.append("-g")
        else:
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.65:
            argv.extend(["lock-after-time", rng.choice(("0", "60", "300"))])
        else:
            argv.extend(["lock-command", "true"])
        return argv, "-"
    hname = rng.choice(("after-lock-server", "after-lock-session", "after-lock-client"))
    if rng.random() < 0.30:
        return ["set-hook", "-gu", hname], "-"
    return ["set-hook", "-g", hname, f"set-option -g @lk {hname}"], "-"


def pick_alert_pane(rng, state, tracker, is_bell):
    active_hooks = tracker.get("active_hooks") or set()
    if active_hooks & {"after-send-keys", "after-capture-pane", "pane-activity"}:
        return None
    modal_windows = {
        wid for wid, wobj in state.get("windows", {}).items()
        if any(p.get("modal") for p in wobj.get("panes", []))
    }
    attached_active_windows = {
        wl["window"]
        for s in state.get("sessions", [])
        if s.get("attached", 0) > 0
        for wl in s.get("winlinks", [])
        if wl.get("active")
    }
    cands = []
    for p in all_panes(state):
        if p.get("start_command") != "cat -" or p.get("input_off") or p.get("modal"):
            continue
        if p["window"] in modal_windows:
            continue
        if is_bell and p["window"] in attached_active_windows:
            continue
        pid_str = p["id"]
        if not pid_str.startswith("%") or not pid_str[1:].isdigit():
            continue
        cands.append(p)
    if not cands:
        return None
    return rng.choice(cands)


def gen_wide_hooks_alerts_cmd(rng, state, tracker, clients_live=()):
    leaf_bodies = (
        "set-option -gF @hk_ev '#{hook}:#{hook_session_name}:#{hook_window_name}'",
        "set-option -gF @hk_id '#{hook}|#{hook_session}|#{hook_window}|#{hook_pane}'",
        "set-option -gF @hk_leaf '#{hook}:#{hook_event}:#{hook_window_index}'",
    )
    client_bodies = (
        "set-option -gF @hk_cli '#{hook}:#{hook_client}:#{hook_session_name}'",
        "set-option -gF @hk_ev '#{hook}:#{hook_session_name}:#{hook_window_name}'",
    )
    choice = pick_weighted(rng, (
        ("set_event_hook", 24),
        ("fire_event_E", 12),
        ("monitor_hook_B", 12),
        ("run_hook_R", 10),
        ("array_hook", 10),
        ("show_hooks", 10),
        ("alert_opts", 14),
        ("alert_cmds", 10),
        ("pane_alert", 12),
    ))
    if choice == "pane_alert":
        is_bell = rng.random() < 0.50
        p = pick_alert_pane(rng, state, tracker, is_bell)
        if p is not None:
            tracker["bell_seq"] = tracker.get("bell_seq", 0) + 1
            kind = "alert_bell" if is_bell else "alert_activity"
            return (kind, {
                "pane": p["id"],
                "pane_id": int(p["id"][1:]),
                "window": p["window"],
                "tag": tracker["bell_seq"],
            }), "-"
        choice = "alert_cmds"
    if choice == "set_event_hook":
        argv = ["set-hook"]
        hname = rng.choice(WIDE_EVENT_HOOKS + ("@ev0", "@ev1", "@ev_chain"))
        sc = rng.choice(("g", "g", "sess", "gw", "w"))
        if sc == "g":
            argv.append("-g")
        elif sc == "gw":
            argv.append("-gw")
        elif sc == "sess":
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        else:
            argv.append("-w")
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.25:
            argv.extend(["-u", hname])
            return argv, "-"
        if rng.random() < 0.20:
            argv.append("-a")
        if hname in ("session-created", "window-linked") and rng.random() < 0.30:
            body = rng.choice((
                "set-hook -g -E @ev_chain",
                "rename-window -t '#{hook_window}' hk_ren",
            ))
        elif hname in ("client-attached", "client-detached", "client-closed", "client-session-changed"):
            body = rng.choice(client_bodies)
        elif hname not in ("window-renamed", "@ev_chain", "@ev0", "@ev1", "alert-activity", "alert-bell", "alert-silence", "pane-bell") and rng.random() < 0.22:
            body = "set-hook -g -E @ev_chain"
        else:
            body = rng.choice(leaf_bodies)
        argv.extend([hname, body])
        return argv, "-"
    if choice == "fire_event_E":
        argv = ["set-hook"]
        sc = rng.choice(("g", "sess", "w", "p"))
        if sc == "g":
            argv.append("-g")
        elif sc == "sess":
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        elif sc == "w":
            argv.append("-w")
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        else:
            argv.append("-p")
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        ev = rng.choice(("@ev0", "@ev1", "@ev_chain", "bad-no-at"))
        argv.extend(["-E", ev])
        client_spec = rng.randrange(len(clients_live)) if (clients_live and rng.random() < 0.50) else "-"
        return argv, client_spec
    if choice == "monitor_hook_B":
        argv = ["set-hook"]
        if rng.random() < 0.70:
            argv.append("-g")
        else:
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        if rng.random() < 0.30:
            argv.extend(["-u", "-B", rng.choice(("@mon0", "@mon1", "@mon2", "badmon"))])
            return argv, "-"
        if rng.random() < 0.35:
            argv.append("-T")
        mon_spec = rng.choice((
            "@mon0:%*:#{pane_dead}",
            "@mon1::#{?#{==:1,1},1,0}",
            "@mon2:@*:#{window_format}",
            "badmon",
        ))
        argv.extend(["-B", mon_spec, "set-option -gF @hk_mon '#{hook}'"])
        return argv, "-"
    if choice == "run_hook_R":
        argv = ["set-hook"]
        if rng.random() < 0.65:
            argv.append("-g")
        else:
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        argv.extend(["-R", rng.choice(("@ev0", "@ev_chain", "window-renamed", "after-new-window", "session-created"))])
        return argv, "-"
    if choice == "array_hook":
        hname = rng.choice(("session-created", "window-renamed", "window-linked", "@ev0", "after-new-window"))
        argv = ["set-hook", "-g"]
        idx = rng.choice((0, 1))
        if rng.random() < 0.28:
            argv.extend(["-u", f"{hname}[{idx}]"])
        elif rng.random() < 0.45:
            argv.extend(["-a", hname, rng.choice(leaf_bodies)])
        else:
            argv.extend([f"{hname}[{idx}]", rng.choice(leaf_bodies)])
        return argv, "-"
    if choice == "show_hooks":
        argv = ["show-hooks"]
        sc = rng.choice(("g", "gw", "sess", "w"))
        if sc == "g":
            argv.append("-g")
        elif sc == "gw":
            argv.append("-gw")
        elif sc == "sess":
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        else:
            argv.append("-w")
            t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        mode = rng.random()
        if mode < 0.35:
            argv.append("-B")
        elif mode < 0.60:
            argv.extend([
                "-F",
                "#{option_name}:#{hook_fire_count}",
                rng.choice(WIDE_EVENT_HOOKS[:12] + ("@ev0", "@ev_chain", "after-new-window")),
            ])
        elif mode < 0.85:
            argv.append(rng.choice(WIDE_EVENT_HOOKS[:8] + ("@ev0", "@ev_chain")))
        return argv, "-"
    if choice == "alert_opts":
        if rng.random() < 0.55:
            argv = ["set-window-option"]
            if rng.random() < 0.50:
                argv.append("-g")
            else:
                t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
                if t is not None:
                    argv.extend(["-t", t])
            opt, vals = rng.choice((
                ("monitor-activity", ("on", "off")),
                ("monitor-bell", ("on", "off")),
                ("monitor-silence", ("0", "60", "300")),
            ))
            if rng.random() < 0.22:
                argv.extend(["-u", opt])
            else:
                argv.extend([opt, rng.choice(vals)])
            return argv, "-"
        argv = ["set-option"]
        if rng.random() < 0.55:
            argv.append("-g")
        else:
            t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
        opt, vals = rng.choice((
            ("activity-action", ("none", "any", "current", "other")),
            ("bell-action", ("none", "any", "current", "other")),
            ("silence-action", ("none", "any", "current", "other")),
            ("visual-activity", ("on", "off", "both")),
            ("visual-bell", ("on", "off", "both")),
            ("visual-silence", ("on", "off", "both")),
        ))
        argv.extend([opt, rng.choice(vals)])
        return argv, "-"
    sub = rng.random()
    if sub < 0.30:
        cmd = rng.choice(("next-window", "previous-window"))
        argv = [cmd, "-a"]
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv, "-"
    if sub < 0.50:
        flag = rng.choice(("-n", "-p"))
        argv = ["select-window", flag, "-a"]
        t = pick_window_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv, "-"
    if sub < 0.75:
        argv = ["kill-session", "-C"]
        t = pick_session_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        return argv, "-"
    return [
        "list-windows",
        "-a",
        "-F",
        "#{window_id}|#{window_activity_flag}|#{window_bell_flag}|#{window_silence_flag}|#{window_flags}|#{session_alerts}",
    ], "-"


def gen_wide_formats_cmd(rng, state, tracker):
    choice = pick_weighted(rng, (
        ("float_arith", 38),
        ("float_cmp_filter", 18),
        ("time_list", 24),
        ("time_disp", 12),
        ("set_ts", 8),
    ))
    if choice == "float_arith":
        sep = "|" if rng.random() < 0.70 else "/"
        op = rng.choice(("+", "-", "*", "/", "%", "m"))
        prec = rng.choice(("", f"{sep}0", f"{sep}1", f"{sep}2", f"{sep}4", f"{sep}6"))
        pair = rng.choice((
            "0.1,0.2",
            "1.5,2.25",
            "1,3",
            "2,3",
            "-3.5,2.25",
            "7.5,2.2",
            "-7.5,2.2",
            "10.05,0.05",
            "2.5,1",
            "3.5,1",
            "#{window_width},#{window_height}",
            "#{pane_width},0.5",
            "#{e|*|f|3:1.2,3.4},#{e|/|f|3:5,2}",
            "1,0",
            "abc,1",
        ))
        expr = f"#{{e{sep}{op}{sep}f{prec}:{pair}}}"
        if rng.random() < 0.55:
            argv = ["display-message", "-p"]
            t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
            if t is not None:
                argv.extend(["-t", t])
            argv.append(expr)
            return argv
        return [rng.choice(("list-sessions", "list-windows", "list-panes")), "-F", f"#{{session_id}}|{expr}"]
    if choice == "float_cmp_filter":
        sep = "|" if rng.random() < 0.70 else "/"
        op = rng.choice(("==", "!=", "<", ">", "<=", ">="))
        pair = rng.choice((
            "1.0,1",
            "0.1,0.2",
            "-1.5,-1.25",
            "2.5,2.50",
            "3.14,3.15",
            "#{e|/|f|2:#{pane_width},#{pane_height}},2.0",
        ))
        expr = f"#{{e{sep}{op}{sep}f:{pair}}}"
        if rng.random() < 0.50:
            return ["list-panes", "-a", "-f", expr, "-F", "#{pane_id}|#{pane_width}x#{pane_height}"]
        return ["display-message", "-p", expr]
    if choice == "time_list":
        fmt = rng.choice((
            "#{t/f/%Y-%m-%d/:@ts}",
            "#{t/f/%Y-%m-%d %H#:%M#:%S/:@ts}",
            "#{t|f|%Y/%m/%d %H#:%M|:@ts}",
            "#{t/f/%a %b %e %Z %Y/:@ts}",
            "#{t/f/%u %j %W/:@ts}",
            "#{t/f/%s/:@ts}",
            "#{t:@ts}",
        ))
        cmd = rng.choice(("list-sessions", "list-windows", "list-panes"))
        argv = [cmd]
        if cmd != "list-sessions":
            argv.append("-a")
        argv.extend(["-F", f"#{{session_id}}|{fmt}"])
        return argv
    if choice == "time_disp":
        if rng.random() < 0.55:
            fmt = rng.choice((
                "#{t/f/%Y-%m-%d/:@ts}",
                "#{t|f|%Y-%m-%d %H#:%M#:%S|:@ts}",
                "#{t/f/%a %b %e %Z %Y/:@ts}",
            ))
            return ["set-option", "-g", "-F", "@ts_fmt", fmt]
        argv = ["display-message", "-p"]
        t = pick_pane_target(rng, state, allow_bad=True, allow_none=True)
        if t is not None:
            argv.extend(["-t", t])
        argv.append("#{t:@ts}")
        return argv
    ts_val = rng.choice(WIDE_TIMESTAMPS + ("0", "notats"))
    return ["set-option", "-g", "@ts", ts_val]


def generate_wide_step(rng, state, clients_live, tracker, confdir, all_forms, coverage=None, allow_chains=True, workdir=None):
    table = list(WIDE_STEP_CATEGORIES)
    if allow_chains:
        table.append(("chained", 8))
    if all_forms:
        table.append(("all_forms", ALL_FORMS_WEIGHT))
    if not state["sessions"] and rng.random() < 0.70:
        category = "session"
    else:
        category = pick_weighted(rng, table)
    if category == "wide_client_keys":
        if clients_live:
            cid = rng.randrange(len(clients_live))
            keys = rng.choice(((b"u",), (b"F12",), (b"C-b",), (b"C-b", b"z")))
            argv = [b"send-keys", b"-K", b"-c", clients_live[cid]["name"], *keys]
            line, _ = quote_ctrl_argv(argv)
            return category, cid, "text", line, ()
        category = "wide_formats"
    if category == "queue_ops":
        if allow_chains:
            skind, client_spec, payload, files = gen_queue_op_step(rng, state, tracker, clients_live, confdir, workdir=workdir)
            return category, client_spec, skind, payload, files
        category = "wide_formats"
    if category in ("clients", "wide_zoom", "wide_sizes", "wide_lock", "wide_hooks_alerts"):
        if category == "clients":
            raw_argv, client_spec = gen_clients_cmd(rng, state, tracker, clients_live)
        elif category == "wide_zoom":
            raw_argv, client_spec = gen_wide_zoom_cmd(rng, state, tracker, clients_live)
        elif category == "wide_sizes":
            raw_argv, client_spec = gen_wide_sizes_cmd(rng, state, tracker, clients_live)
        elif category == "wide_lock":
            raw_argv, client_spec = gen_wide_lock_cmd(rng, state, tracker, clients_live)
        else:
            raw_argv, client_spec = gen_wide_hooks_alerts_cmd(rng, state, tracker, clients_live)
            if isinstance(raw_argv, tuple) and len(raw_argv) == 2 and raw_argv[0] in ("alert_activity", "alert_bell"):
                return category, "-", raw_argv[0], raw_argv[1], ()
        argv = sanitize_argv(raw_argv, allow_chains=allow_chains)
        if client_spec != "-" and argv_safe_for_ctrl(argv):
            line_bytes, _ = quote_ctrl_argv(argv, allow_chains=allow_chains)
            return category, client_spec, "text", line_bytes, ()
        if client_spec == "-" and clients_live and argv_safe_for_ctrl(argv) and rng.random() < 0.45:
            cid = rng.randrange(len(clients_live))
            line_bytes, _ = quote_ctrl_argv(argv, allow_chains=allow_chains)
            return category, cid, "text", line_bytes, ()
        return category, "-", "argv", argv, ()
    if category == "wide_groups":
        raw_argv = gen_wide_groups_cmd(rng, state, tracker)
    elif category == "wide_floating":
        raw_argv = gen_wide_floating_cmd(rng, state, tracker)
    elif category == "wide_formats":
        raw_argv = gen_wide_formats_cmd(rng, state, tracker)
    elif category == "chained":
        raw_argv = gen_chained_cmd(rng, state, tracker, coverage)
    elif category == "all_forms":
        raw_argv = gen_all_forms_cmd(rng, state, tracker)
    elif category == "env_buf_keys":
        raw_argv = gen_env_buf_keys_cmd(rng, state, tracker, coverage)
    elif category == "edge_invalid":
        raw_argv = gen_edge_invalid_cmd(rng, state, tracker, coverage)
    else:
        raw_argv = SUB_GENERATORS[category](rng, state, tracker)
    argv = sanitize_argv(raw_argv, allow_chains=allow_chains)
    if clients_live and category != "all_forms" and argv_safe_for_ctrl(argv) and rng.random() < 0.48:
        cid = rng.randrange(len(clients_live))
        line_bytes, _ = quote_ctrl_argv(argv, allow_chains=allow_chains)
        return category, cid, "text", line_bytes, ()
    return category, "-", "argv", argv, ()


def build_wide_setup(rng):
    w, h = rng.choice(INITIAL_SIZES[:6])
    n_sessions = pick_weighted(rng, ((2, 55), (3, 45)))
    setup = []
    used_names = set()
    for si in range(n_sessions):
        sname = pick_ascii_name(rng, ASCII_SESSION_NAMES[:10], used_names)
        used_names.add(sname)
        wname = pick_ascii_name(rng, ASCII_WINDOW_NAMES[:10])
        setup.append([
            b"new-session",
            b"-d",
            b"-s",
            sname.encode("utf-8"),
            b"-n",
            wname.encode("utf-8"),
            b"-x",
            str(w).encode("ascii"),
            b"-y",
            str(h).encode("ascii"),
            b"cat",
            b"-",
        ])
    if rng.random() < 0.70:
        wname = pick_ascii_name(rng, ASCII_WINDOW_NAMES[:10])
        setup.append([
            b"new-window",
            b"-d",
            b"-t",
            b"$0",
            b"-n",
            wname.encode("utf-8"),
            b"cat",
            b"-",
        ])
    linked_two = False
    if n_sessions >= 2 and rng.random() < 0.50:
        setup.append([
            b"link-window",
            b"-d",
            b"-s",
            b"$0:0",
            b"-t",
            b"$1:1",
        ])
        linked_two = True
    if rng.random() < 0.80:
        setup.append([
            b"split-window",
            b"-d",
            b"-h" if rng.random() < 0.5 else b"-v",
            b"-t",
            b"$0:0",
            b"cat",
            b"-",
        ])
    setup.append([b"set-option", b"-g", b"lock-command", b"true"])
    ts0 = rng.choice(WIDE_TIMESTAMPS).encode("ascii")
    setup.append([b"set-option", b"-g", b"@ts", ts0])
    n_clients = pick_weighted(rng, ((2, 50), (3, 50)))
    ws_mode = rng.choice((b"largest", b"smallest"))
    setup.append([b"set-window-option", b"-g", b"window-size", ws_mode])
    work_sub = rng.choice(("work", "proj", "dir_a"))
    cli_env_extra = (
        rng.choice((
            {"DISPLAY": ":9"},
            {"DISPLAY": ":9", "WINDOWID": "42"},
            {"SSH_AUTH_SOCK": "/tmp/tmuxspec-sock0"},
        ))
        if rng.random() < 0.55
        else {}
    )
    distinct_sizes = rng.sample(CLIENT_SIZES, n_clients)
    same_sess_pair = rng.random() < 0.55
    non_utf8_idx = (n_clients - 1) if rng.random() < 0.35 else -1
    client_specs = []
    for ci in range(n_clients):
        if same_sess_pair and ci < 2:
            sid = "$0"
        else:
            sid = f"${ci % n_sessions}"
        flags = "no-output,new-layouts" if (ci == 1 and rng.random() < 0.50) else "no-output"
        size = distinct_sizes[ci]
        utf8 = ci != non_utf8_idx
        cwd_sub = rng.choice((work_sub, f"cdir{ci}"))
        env_extra = rng.choice((
            {},
            {"DISPLAY": f":{10 + ci}"},
            {"DISPLAY": f":{10 + ci}", "WINDOWID": str(100 + ci)},
        ))
        client_specs.append({
            "session": sid,
            "flags": flags,
            "size": size,
            "utf8": utf8,
            "cwd_sub": cwd_sub,
            "env_extra": env_extra,
        })
    return setup, client_specs, work_sub, linked_two, cli_env_extra


def resolve_corpus_dir(corpus_arg):
    if corpus_arg:
        return Path(corpus_arg)
    if os.environ.get("TMUXSPEC_CORPUS"):
        return Path(os.environ["TMUXSPEC_CORPUS"])
    raise SystemExit("a bare --corpus needs TMUXSPEC_CORPUS, the directory that holds the scenario files")


def disposition_rekey_cases(first_index):
    setup = [
        b"new-session -d -s s1 -t g".split(),
        b"new-window -t s1 cat -".split(),
        b"new-session -d -s g cat -".split(),
        b"new-session -d -t g -s s3".split(),
        b"new-session -d -s anchor cat -".split(),
        b"new-session -d -s victim cat -".split(),
        b"link-window -d -s victim:0 -t anchor:1".split(),
    ]
    dispositions = (
        b"kill-window -a -t anchor:0",
        b"unlink-window -t victim:0",
        b"move-window -d -s victim:0 -t s1:6",
        b"kill-pane -t victim:0.0",
        b"break-pane -d -s victim:0.0 -t s1:6",
        b"join-pane -d -s victim:0.0 -t s1:0.0",
        b"move-pane -d -s victim:0.0 -t s1:0.0",
    )
    for index, disposition in enumerate(dispositions, first_index):
        source = f"disposition-rekey/{disposition.split()[0].decode('ascii')}"
        commands = [
            b"set-option -g base-index 5".split(),
            b"set-option -g renumber-windows on".split(),
            disposition.split(),
            [b"list-windows", b"-a", b"-F", b"#{session_name}:#{window_index}:#{window_id}:#{window_panes}"],
            [b"list-sessions", b"-F", b"#{session_name}:#{session_windows}:#{session_group}:#{session_attached}"],
        ]
        yield {
            "index": index,
            "mode": "corpus",
            "source": source,
            "stopped_on": None,
            "require_comparison": True,
            "setup": setup,
            "client_specs": [{"session": "victim"}],
            "steps": [
                {"source": source, "category": "corpus", "client": "-", "kind": "argv", "payload": argv, "files": ()}
                for argv in commands
            ],
        }


def unattached_disposition_cases(first_index):
    for index, swept in enumerate((b"other", b"spare"), first_index):
        source = f"disposition-unattached/{swept.decode('ascii')}"
        setup = [b"new-session -d -s main cat -".split(), b"new-session -d -s other cat -".split()]
        if swept == b"spare":
            setup.append(b"new-session -d -s spare cat -".split())
        sweep = [b"set-option", b"-t", swept, b"destroy-unattached", b"on"]
        kill = b"kill-window -t other:0".split()
        disposition = [sweep, kill] if swept == b"other" else [[*sweep, b";", *kill]]
        commands = [
            b"set-option -t other detach-on-destroy off".split(),
            *disposition,
            [b"list-sessions", b"-F", b"#{session_name}:#{session_windows}:#{session_attached}"],
            [b"list-clients", b"-F", b"#{client_session}"],
        ]
        yield {
            "index": index,
            "mode": "corpus",
            "source": source,
            "stopped_on": None,
            "require_comparison": True,
            "setup": setup,
            "client_specs": [{"session": "main"}, {"session": "other"}],
            "steps": [
                {"source": source, "category": "corpus", "client": 0, "kind": "text",
                 "payload": quote_ctrl_argv(argv, allow_chains=True)[0], "files": ()}
                for argv in commands
            ],
        }


def unattached_disposition_turn_case(index, name, clients, commands, sessions=("main", "other", "spare"),
                                     family="disposition-unattached"):
    source = f"{family}/{name}"
    listing = (b" ; list-sessions -F '#{session_name}:#{session_attached}'"
               b" ; list-clients -F '#{client_name}:#{client_session}'")
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "require_comparison": True,
        "setup": [[b"new-session", b"-d", b"-s", session.encode("ascii"), b"cat", b"-"] for session in sessions],
        "client_specs": [{"session": session} for session in clients],
        "steps": [
            {"source": source, "category": "corpus", "client": 0, "kind": "text",
             "payload": command + (listing if last else b""), "files": ()}
            for last, command in ((i == len(commands) - 1, c) for i, c in enumerate(commands))
        ],
    }


def unattached_disposition_exit_case(index):
    return unattached_disposition_turn_case(index, "pending-detach", ("main", "other", "spare"), [
        b"set-option -t other detach-on-destroy previous",
        b"detach-client -s spare ; set-option -t spare destroy-unattached on ; kill-window -t other:0",
    ])


def unattached_disposition_order_cases(first_index):
    yield unattached_disposition_turn_case(first_index, "second-client", ("main", "other", "other", "spare"), [
        b"set-option -t other detach-on-destroy previous ; set-option -t spare detach-on-destroy no-detached",
        b"detach-client -s spare ; set-option -t spare destroy-unattached on ; kill-window -t other:0",
    ])
    yield unattached_disposition_turn_case(first_index + 1, "nested-move", ("main", "other", "alpha"), [
        b"set-option -t other detach-on-destroy previous ; set-option -t alpha detach-on-destroy next",
        b"detach-client -s alpha ; set-option -t alpha destroy-unattached on"
        b" ; set-option -t bravo destroy-unattached on ; kill-window -t other:0",
    ], sessions=("alpha", "bravo", "main", "other"))
    yield from unattached_disposition_review_cases(first_index + 2)


def unattached_disposition_review_cases(first_index):
    yield unattached_disposition_turn_case(first_index, "swept-host", ("main", "a"), [
        b"set-option -t a detach-on-destroy next",
        b"link-window -s a:0 -t z:1 ; set-option -t z destroy-unattached on ; kill-window -t a:0",
    ], sessions=("main", "a", "z"))
    yield unattached_disposition_turn_case(first_index + 1, "exit-turn-sweep", ("main", "other"), [
        b"set-option -t spare destroy-unattached on ; kill-window -t other:0",
        b"list-windows -a -F '#{session_name}:#{window_index}'",
    ])
    yield unattached_disposition_turn_case(first_index + 2, "hook-moves", ("main", "other", "other", "spare"), [
        b"set-option -t other detach-on-destroy previous ; set-option -t spare detach-on-destroy no-detached"
        b" ; set-hook -g client-session-changed \"set-option -gaF @moves '#{hook_session_name},'\""
        b" ; switch-client -t other ; switch-client -t main",
        b"detach-client -s spare ; set-option -t spare destroy-unattached on ; kill-window -t other:0",
        b"show-options -gv @moves ; list-clients -F '#{client_name}:#{client_last_session}'",
    ])
    yield unattached_disposition_turn_case(first_index + 3, "swept-destination", ("main", "other"), [
        b"set-option -t other detach-on-destroy previous",
        b"set-option -t spare destroy-unattached on ; move-window -d -s other:0 -t spare:1",
    ])
    yield unattached_disposition_turn_case(first_index + 4, "notice-after-list", ("main", "other"), [
        b"kill-window -t other:0 ; display-message -p after-kill",
    ], sessions=("main", "other"), family="disposition-exit")


def disposition_walk_case(index, name, sessions, commands, expected_outside=None, clients=None):
    source = f"disposition-walk/{name}"
    case = {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "require_comparison": True,
        "setup": [[b"new-session", b"-d", b"-s", session.encode("ascii"), b"cat", b"-"] for session in sessions],
        "client_specs": [{"session": session} for session in clients or (sessions[0], sessions[-1])],
        "steps": [
            {"source": source, "category": "corpus", "client": 0, "kind": "text", "payload": command, "files": ()}
            for command in commands
        ],
    }
    if expected_outside is not None:
        case["expected_outside"] = expected_outside
    return case


def disposition_walk_cases(first_index):
    walk = "unattached sweep walk skips a session"
    swept = b"set-option -t bravo destroy-unattached on ; set-option -t charlie destroy-unattached on ; "
    dispositions = (
        b"kill-window -t zulu:0",
        b"kill-pane -t zulu:0.0",
        b"unlink-window -k -t zulu:0",
        b"move-window -d -s zulu:0 -t alpha:1",
        b"break-pane -d -s zulu:0.0 -t alpha:1",
        b"join-pane -d -s zulu:0.0 -t alpha:0.0",
        b"move-pane -d -s zulu:0.0 -t alpha:0.0",
    )
    for index, disposition in enumerate(dispositions, first_index):
        yield disposition_walk_case(index, disposition.split()[0].decode("ascii"), ("alpha", "bravo", "charlie", "zulu"),
                                    [swept + disposition + b" ; list-sessions -F '#{session_name}'"],
                                    {"reason": walk, "step_index": 0, "tmux_stdout": "alpha\ncharlie\n"})
    yield disposition_walk_case(first_index + len(dispositions), "three", ("alpha", "bravo", "zulu"), [
        b"set-option -t bravo destroy-unattached on ; kill-window -t zulu:0",
        b"list-sessions -F '#{session_name}:#{session_attached}' ; list-clients -F '#{client_session}'",
    ])
    yield disposition_walk_case(first_index + len(dispositions) + 1, "nested-move", ("main", "other", "spare", "zed"), [
        b"set-option -t other detach-on-destroy previous ; set-option -t spare detach-on-destroy next",
        b"detach-client -s spare ; set-option -t spare destroy-unattached on ; set-option -t zed destroy-unattached on"
        b" ; kill-window -t other:0 ; list-sessions -F '#{session_name}'",
    ], {"reason": walk, "step_index": 1, "tmux_stdout": "main\n"}, clients=("main", "other", "spare"))


def wait_loss_case(index, name, clients, steps):
    source = f"wait-loss/{name}"
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "require_comparison": True,
        "setup": [[b"new-session", b"-d", b"-s", session, b"cat", b"-"] for session in (b"main", b"other")],
        "client_specs": [{"session": session} for session in clients],
        "steps": [
            {"source": source, "category": "corpus", "client": client,
             "kind": "disconnect" if payload is None else "argv" if client == "-" else "text",
             "payload": [] if payload is None else payload.split() if client == "-" else payload,
             "files": files[0] if files else (), "waiting_client": waiting}
            for client, payload, waiting, *files in steps
        ],
    }


def wait_loss_cases(first_index):
    wait = (0, b"wait-for x ; display-message -p after", 0)
    resume = ("-", b"wait-for -S x", None)
    listing = ("-", b"list-clients -F #{client_name}:#{client_session}", None)
    yield wait_loss_case(first_index, "same-list", ("main", "other"), [
        (0, b"kill-window -t other:0 ; wait-for x ; display-message -p after", 0), resume, listing])
    yield wait_loss_case(first_index + 1, "kill-window", ("main", "other"), [
        wait, (1, b"kill-window -t other:0", 0), resume, listing])
    yield wait_loss_case(first_index + 2, "detach", ("main", "other"), [
        wait, (1, b"detach-client", 0), resume, listing])
    yield wait_loss_case(first_index + 3, "kill-session", ("main", "other"), [
        wait, ("-", b"kill-session -t other", 0), resume, listing])
    yield wait_loss_case(first_index + 4, "lower-index", ("other", "main"), [
        (1, b"wait-for x ; display-message -p after", 1), (0, b"kill-window -t other:0", 1), resume, listing])
    hook = (0, b"set-hook -g client-detached 'wait-for -S x'", None)
    third = (2, b"wait-for x ; display-message -p 'after #{client_name}'", 2)
    middle = ("main", "other", "main")
    yield wait_loss_case(first_index + 5, "middle-hook-detach", middle, [
        hook, third, (1, b"detach-client", None), listing])
    yield wait_loss_case(first_index + 6, "middle-hook-kill-session", middle, [
        hook, third, (1, b"kill-session", None), listing])
    yield wait_loss_case(first_index + 7, "middle-same-list", middle, [
        third, (1, b"wait-for -S x ; detach-client", None), listing])
    after = ("-", b"show-options -gv @after", None)
    pair = ("main", "other")
    held = (1, b"wait-for x ; set-option -g @after 1", 1)
    yield wait_loss_case(first_index + 8, "dead-detach-list", pair, [
        (1, b"detach-client ; wait-for x ; set-option -g @after 1", 1), resume, after, listing])
    yield wait_loss_case(first_index + 9, "dead-kill-session-list", pair, [
        (1, b"kill-session ; wait-for x ; set-option -g @after 1", 1), resume, after, listing])
    yield wait_loss_case(first_index + 10, "dead-detach-waiting", pair, [
        held, (0, b"detach-client -s other", 1), resume, after, listing])
    yield wait_loss_case(first_index + 11, "dead-kill-session-waiting", pair, [
        held, ("-", b"kill-session -t other", 1), resume, after, listing])
    yield wait_loss_case(first_index + 12, "middle-event-verbose", middle, [
        (2, b"wait-for -E -v client-detached ; display-message -p 'after #{client_name}'", 2),
        (1, b"detach-client", None), listing])
    sweep = ("-", b"set-option -t other destroy-unattached on", None)
    yield wait_loss_case(first_index + 13, "sweep-detach", pair, [sweep, (1, b"detach-client", None)])
    yield wait_loss_case(first_index + 14, "sweep-detach-waiting", pair, [
        sweep, held, (0, b"detach-client -s other", 1)])
    batch = ((b"@conf/wl-a.conf", b"wait-for x\nset-option -g @after 1\n"),
             (b"@conf/wl-b.conf", b"no-such-cmd-xyz\n"))
    sourced = (b"@conf/wl-a.conf @conf/wl-b.conf", 1, batch)
    later = (0, b"source-file @conf/wl-c.conf", None, ((b"@conf/wl-c.conf", b"display-message -p sourced\n"),))
    detach = (0, b"detach-client -s other", 1)
    killed = ("-", b"kill-session -t other", 1)
    yield wait_loss_case(first_index + 15, "source-detach", pair, [
        (1, b"source-file " + sourced[0], *sourced[1:]), detach, resume, after, later, listing])
    yield wait_loss_case(first_index + 16, "source-kill-session", pair, [
        (1, b"source-file " + sourced[0], *sourced[1:]), killed, resume, after, later, listing])
    yield wait_loss_case(first_index + 17, "source-disconnect", pair, [
        (1, b"source-file " + sourced[0], *sourced[1:]), (1, None, None), resume, after, later, listing])
    yield wait_loss_case(first_index + 18, "if-shell-source", pair, [
        (1, b"if-shell -F 1 { source-file " + sourced[0] + b" ; set-option -g @if 1 }", *sourced[1:]),
        detach, resume, after, ("-", b"show-options -gv @if", None), later, listing])
    yield wait_loss_case(first_index + 19, "run-shell-source", pair, [
        (1, b"run-shell -C 'source-file " + sourced[0] + b" ; set-option -g @rs 1'", *sourced[1:]),
        killed, resume, after, ("-", b"show-options -gv @rs", None), later, listing])
    yield wait_loss_case(first_index + 20, "run-shell-empty", pair, [
        (1, b"run-shell -b -C '' ; wait-for x ; set-option -g @after 1", 1), detach, resume, after, listing])
    remaining = ("-", b"list-sessions -F #{session_name}:#{session_attached}", None)
    followers = (
        ("sweep-recount-option", 0, b"set-option -g @x 1"),
        ("sweep-recount-select", 0, b"select-window -t main:0"),
        ("sweep-recount-self", 1, b"set-option -g @x 1"),
        ("sweep-quiet-display", 0, b"display-message -p shown"),
        ("sweep-quiet-window", 0, b"new-window -d -t main cat -"),
    )
    for offset, (name, client, follower) in enumerate(followers, first_index + 21):
        mark = b"detach-client" if client == 1 else b"detach-client -s other"
        yield wait_loss_case(offset, name, pair, [sweep, (client, mark + b" ; " + follower, None), remaining])
    pane_wait = b"split-window -W -d -t main cat - ; set-option -g @after 1"
    pane_kill = ("-", b"kill-pane -t main:0.1", None)
    yield wait_loss_case(first_index + 26, "pane-detach", pair, [
        (1, pane_wait, 1), detach, pane_kill, after, listing])
    yield wait_loss_case(first_index + 27, "pane-kill-session", pair, [
        (1, pane_wait, 1), killed, pane_kill, after, listing])
    yield wait_loss_case(first_index + 28, "pane-own-session", pair, [
        (1, b"split-window -W -d -t other cat - ; set-option -g @after 1", 1), killed, after, listing])
    yield wait_loss_case(first_index + 29, "job-own-queue", pair, [
        (1, b"detach-client ; run-shell -C 'set-option -g @after 1'", None), after, listing])
    yield wait_loss_case(first_index + 30, "job-target-client", pair, [
        (1, b"detach-client ; run-shell -b -C 'set-option -g @after 1'", None), after, listing])
    yield wait_loss_case(first_index + 31, "job-other-client", pair, [
        (0, b"detach-client -s other ; run-shell -b -C \"list-clients -F '##{client_session}'\"", None),
        listing])
    yield wait_loss_case(first_index + 32, "job-inert", pair, [
        (1, b"detach-client ; run-shell -b -d 1", None), listing])


def hook_queue_case(index, name, clients, steps, expected_outside=None, sessions=("main",)):
    source = f"hook-queue/{name}"
    case = {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "require_comparison": True,
        "setup": [[b"new-session", b"-d", b"-s", s.encode("ascii"), b"cat", b"-"] for s in sessions],
        "client_specs": [{"session": session} for session in clients],
        "steps": [
            {"source": source, "category": "corpus", "client": 0 if step[0] == "attach" else step[0],
             "kind": "attach" if step[0] == "attach" else ("argv" if step[0] == "-" else "text"),
             "payload": step[1],
             "files": step[2] if len(step) > 2 else (),
             **({"waiting_client": step[3]} if len(step) > 3 and step[3] is not None else {})}
            for step in steps
        ],
    }
    if expected_outside is not None:
        case["expected_outside"] = expected_outside
    return case


def hook_queue_cases(first_index):
    def hook(body):
        return ("-", [b"set-hook", b"-g", b"session-renamed", body])

    def cli(*argv):
        return ("-", list(argv))

    def attach_with(rsb_cmd, files=()):
        argv = [b"run-shell", b"-b", b"-C", rsb_cmd, b";",
                b"attach-session", b"-E", b"-t", b"main", b"-f", b"no-output"]
        return ("attach", argv, files) if files else ("attach", argv)

    rename = [b"rename-session", b"-t", b"main", b"renamed"]
    show = [b"show-options", b"-gv", b"@h"]
    held = "command-line commands behind a waiting hook"
    yield hook_queue_case(first_index, "wait-without-client", (), [
        hook(b"wait-for x ; set-option -g @h 1"), cli(*rename), cli(*show)])
    yield hook_queue_case(first_index + 1, "wait-signal-same-command", ("main",), [
        hook(b"wait-for x ; set-option -g @h 1"), cli(*rename, b";", b"wait-for", b"-S", b"x"), cli(*show)])
    yield hook_queue_case(first_index + 2, "wait-command-line-rename", ("main",), [
        hook(b"wait-for x ; set-option -g @h 1"), cli(*rename)],
        {"reason": held, "step_index": 1, "phase": "dump", "dump_name": "meta"})
    yield hook_queue_case(first_index + 3, "wait-control-rename", ("main",), [
        hook(b"wait-for x ; set-option -g @h 1"), (0, b"rename-session -t main renamed")],
        {"reason": held, "step_index": 1, "phase": "dump", "dump_name": "meta"})
    yield hook_queue_case(first_index + 4, "source-hook-later-commands", ("main",), [
        (*hook(b"source-file h.conf"), ((b"h.conf", b"set-option -g @h 1\n"),)),
        cli(*rename, b";", *show), cli(*show)])
    yield hook_queue_case(first_index + 5, "source-behind-hook", (), [
        hook(b"set-option -g @h 1"),
        (*cli(*rename, b";", b"source-file", b"f.conf"), ((b"f.conf", b"show-options -gv @h\n"),))],
        {"reason": "hook behind a command-line job", "step_index": 1, "tmux_stdout": "1\n"})
    after = [b"set-hook", b"-g", b"after-rename-session"]
    cli_waits = "CLI caller waits"
    yield hook_queue_case(first_index + 6, "after-hook-wait-woken", (), [
        cli(b"wait-for", b"-S", b"x"), cli(*after, b"wait-for x ; display-message -p hooked"), cli(*rename)])
    yield hook_queue_case(first_index + 7, "after-hook-lock", (), [
        cli(*after, b"wait-for -L lk ; display-message -p locked"), cli(*rename)])
    yield hook_queue_case(first_index + 8, "global-hook-relative-source", (), [
        hook(b"source-file h.conf"), cli(*rename)],
        {"reason": "relative source-file in a hook with no client", "step_index": 1, "tmux_stdout": ""})
    yield hook_queue_case(first_index + 9, "after-hook-wait-signalled", ("main",), [
        cli(*after, b"wait-for x ; display-message -p hooked"),
        cli(b"run-shell", b"-b", b"-C", b"wait-for -S x", b";", *rename)])
    yield hook_queue_case(first_index + 10, "after-hook-event-wait", (), [
        hook(b"set-hook -E @ev"), cli(*after, b"wait-for -E @ev ; display-message -p woke"), cli(*rename)],
        {"reason": cli_waits, "step_index": 2, "tmux_stdout": "woke\n"})
    yield hook_queue_case(first_index + 11, "cli-event-wait-woken", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"set-hook -E @ev", b";", b"wait-for", b"-E", b"-v", b"@ev", b";",
            b"display-message", b"-p", b"woke")])
    yield hook_queue_case(first_index + 12, "cli-hook-event-wait-woken", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"rename-session -t main renamed", b";",
            b"wait-for", b"-E", b"session-renamed", b";", b"display-message", b"-p", b"woke")])
    yield hook_queue_case(first_index + 13, "cli-event-wait-global-hook", (), [
        hook(b"set-hook -E @ev"), cli(*rename, b";", b"wait-for", b"-E", b"@ev", b";", b"display-message", b"-p", b"woke")],
        {"reason": cli_waits, "step_index": 1, "tmux_stdout": "woke\n"})
    yield hook_queue_case(first_index + 14, "cli-hook-event-wait-global-hook", (), [
        ("-", [b"set-hook", b"-g", b"window-renamed", b"rename-session -t main renamed"]),
        cli(b"rename-window", b"-t", b"main:0", b"w", b";", b"wait-for", b"-E", b"session-renamed", b";",
            b"display-message", b"-p", b"woke")],
        {"reason": cli_waits, "step_index": 1, "tmux_stdout": "woke\n"})
    after_opt = [b"set-hook", b"-g", b"after-set-option"]
    cmd_err = [b"set-hook", b"-g", b"command-error"]
    two = ("main", "other")
    extra_cases = [
        ("global-hook-client-format", ("main",), [
            hook(b"display-message -p \"#{client_name}:#{client_tty}\""),
            (0, b"rename-session -t main renamed")], None, ("main",)),
        ("global-hook-display-message", ("main",), [
            hook(b"display-message \"hi #{client_name}\""),
            (0, b"rename-session -t main renamed")], None, ("main",)),
        ("global-hook-error-control", ("main",), [
            hook(b"set-option -g @bad"),
            (0, b"rename-session -t main renamed")], None, ("main",)),
        ("global-hook-switch-client", ("main",), [
            hook(b"switch-client -t other"),
            (0, b"rename-session -t main renamed")], None, two),
        ("global-hook-set-hook-run", ("main",), [
            cli(b"set-hook", b"-g", b"@sub", b"display-message -p \"sub:#{client_name}:#{client_tty}\""),
            hook(b"set-hook -R @sub"),
            (0, b"rename-session -t main renamed")], None, ("main",)),
        ("global-hook-if-shell-format", ("main",), [
            hook(b"if-shell -F 1 \"display-message -p if:#{client_name}\""),
            (0, b"rename-session -t main renamed")], None, ("main",)),
        ("clientless-after-hook-no-client", (), [
            cli(*after_opt, b"display-message -p \"after:#{client_name}\" ; set-option -g @h 1"),
            cli(b"run-shell", b"-b", b"-C", b"set-option -g @x 1"), cli(*show)], None, ("main",)),
        ("clientless-error-hook-no-client", (), [
            cli(*cmd_err, b"display-message -p \"cerr:#{client_name}\" ; set-option -g @h 1"),
            cli(b"run-shell", b"-b", b"-C", b"set-option -g @bad"), cli(*show)], None, ("main",)),
        ("clientless-after-hook-wait-no-client", (), [
            cli(*after_opt, b"wait-for x ; set-option -g @h 1"),
            cli(b"run-shell", b"-b", b"-C", b"set-option -g @x 1"), cli(*show)], None, ("main",)),
        ("clientless-after-hook-lifecycle-no-client", (), [
            hook(b"set-option -g @life 1"),
            cli(*after_opt, b"rename-session -t main renamed"),
            cli(b"run-shell", b"-b", b"-C", b"set-option -g @x 1"),
            cli(b"show-options", b"-gv", b"@life")], None, ("main",)),
        ("clientless-source-after-no-client", (), [
            cli(*after_opt, b"display-message -p \"src:#{client_name}\" ; set-option -g @h 1"),
            (*cli(b"run-shell", b"-b", b"-C", b"source-file @conf/h.conf"), ((b"@conf/h.conf", b"set-option -g @x 1\n"),)),
            cli(*show)], None, ("main",)),
        ("clientless-source-bad-no-client", (), [
            (*cli(b"run-shell", b"-b", b"-C", b"source-file @conf/bad.conf"), ((b"@conf/bad.conf", b"no-such-cmd-xyz\n"),)),
            cli(*show)], None, ("main",)),
        ("clientless-after-hook-relative-source", (), [
            (*cli(*after_opt, b"source-file h.conf"), ((b"h.conf", b"set-option -g @h 1\n"),)),
            cli(b"run-shell", b"-b", b"-C", b"set-option -g @x 1")],
            {"reason": "relative source-file in a hook with no client", "step_index": 1, "tmux_stdout": ""}, ("main",)),
        ("clientless-after-hook-client-format", (), [
            cli(*after_opt, b"display-message -p \"after:#{client_name}:#{client_tty}\""),
            attach_with(b"set-option -g @x 1")], None, ("main",)),
        ("clientless-error-hook-client-format", (), [
            cli(*cmd_err, b"display-message -p \"cerr:#{client_name}:#{client_tty}\""),
            attach_with(b"set-option -g @bad")], None, ("main",)),
        ("clientless-after-hook-display-message", (), [
            cli(*after_opt, b"display-message \"after #{client_name}\""),
            attach_with(b"set-option -g @x 1")], None, ("main",)),
        ("clientless-error-hook-display-message", (), [
            cli(*cmd_err, b"display-message \"cerr #{client_name}\""),
            attach_with(b"set-option -g @bad")], None, ("main",)),
        ("clientless-after-hook-switch-client", (), [
            cli(*after_opt, b"switch-client -t other"),
            attach_with(b"set-option -g @x 1"),
            cli(b"list-clients", b"-F", b"#{client_name}:#{client_session}")], None, two),
        ("clientless-error-hook-switch-client", (), [
            cli(*cmd_err, b"switch-client -t other"),
            attach_with(b"set-option -g @bad"),
            cli(b"list-clients", b"-F", b"#{client_name}:#{client_session}")], None, two),
        ("clientless-after-hook-wait-woken", (), [
            cli(b"wait-for", b"-S", b"ch"),
            cli(*after_opt, b"wait-for ch ; display-message -p woke-after"),
            attach_with(b"set-option -g @x 1")], None, ("main",)),
        ("clientless-error-hook-wait-woken", (), [
            cli(b"wait-for", b"-S", b"ch"),
            cli(*cmd_err, b"wait-for ch ; display-message -p woke-cerr"),
            attach_with(b"set-option -g @bad")], None, ("main",)),
        ("clientless-after-hook-wait-lock", (), [
            cli(*after_opt, b"wait-for -L lk ; display-message -p locked-after"),
            attach_with(b"set-option -g @x 1")], None, ("main",)),
        ("clientless-error-hook-wait-lock", (), [
            cli(*cmd_err, b"wait-for -L lk ; display-message -p locked-cerr"),
            attach_with(b"set-option -g @bad")], None, ("main",)),
        ("clientless-source-after-client-format", (), [
            cli(*after_opt, b"display-message -p \"src-after:#{client_name}:#{client_tty}\""),
            attach_with(b"source-file @conf/s.conf", ((b"@conf/s.conf", b"set-option -g @x 1\n"),))], None, ("main",)),
        ("clientless-source-error-client-format", (), [
            cli(*cmd_err, b"display-message -p \"src-cerr:#{client_name}:#{client_tty}\""),
            attach_with(b"source-file @conf/s.conf", ((b"@conf/s.conf", b"set-option -g @bad\n"),))], None, ("main",)),
        ("clientless-after-hook-lifecycle-ctrl", (), [
            hook(b"set-option -g @life 1"),
            cli(*after_opt, b"rename-session -t main renamed"),
            attach_with(b"set-option -g @x 1"),
            cli(b"show-options", b"-gv", b"@life")], None, ("main",)),
        ("cli-after-hook-keeps-cli-client", ("main",), [
            cli(*after_opt, b"display-message -p \"cli-after:#{client_name}:#{client_tty}\""),
            cli(b"set-option", b"-g", b"@x", b"1")], None, ("main",)),
    ]
    for offset, (name, clients, steps, exp_out, sessions) in enumerate(extra_cases, 15):
        yield hook_queue_case(first_index + offset, name, clients, steps, exp_out, sessions=sessions)
    cli_waiter_name = "command-line waiter name unavailable"
    yield hook_queue_case(first_index + 42, "cli-wait-list", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"wait-for -l ch ; wait-for -S ch", b";",
            b"wait-for", b"ch", b";", b"display-message", b"-p", b"woke")],
        {"reason": cli_waiter_name, "step_index": 0, "tmux_stdout": "woke\n"})
    yield hook_queue_case(first_index + 43, "cli-lock-list", ("main",), [
        cli(b"wait-for", b"-L", b"lk"),
        cli(b"run-shell", b"-b", b"-C", b"wait-for -l lk ; wait-for -U lk", b";",
            b"wait-for", b"-L", b"lk", b";", b"display-message", b"-p", b"locked")],
        {"reason": cli_waiter_name, "step_index": 1, "tmux_stdout": "locked\n"})
    yield hook_queue_case(first_index + 44, "cli-event-wait-list", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"wait-for -E -l @ev ; set-hook -E @ev", b";",
            b"wait-for", b"-E", b"@ev", b";", b"display-message", b"-p", b"woke")],
        {"reason": cli_waiter_name, "step_index": 0, "tmux_stdout": "woke\n"})
    yield hook_queue_case(first_index + 45, "cli-wait-wake-named", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"wait-for -w client-1 ch ; wait-for -S ch", b";",
            b"wait-for", b"ch", b";", b"display-message", b"-p", b"woke")],
        {"reason": cli_waiter_name, "step_index": 0, "tmux_stdout": "woke\n"})
    yield hook_queue_case(first_index + 46, "cli-event-wait-wake-named", ("main",), [
        cli(b"set-hook", b"-g", b"command-error", b"set-hook -E @ev"),
        cli(b"run-shell", b"-b", b"-C", b"wait-for -E -w client-1 @ev ; set-option -g @wrong 1", b";",
            b"wait-for", b"-E", b"@ev", b";", b"display-message", b"-p", b"woke")],
        {"reason": cli_waiter_name, "step_index": 1, "tmux_stdout": "woke\n"})
    yield hook_queue_case(first_index + 47, "cli-wait-wake-empty", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"wait-for -w '' ch ; wait-for -S ch", b";",
            b"wait-for", b"ch", b";", b"display-message", b"-p", b"woke"),
        (0, b"wait-for ch ; set-option -g @after 1", (), 0),
        cli(b"wait-for", b"-l", b"ch", b";", b"wait-for", b"-S", b"ch"),
        cli(b"show-options", b"-gv", b"@after")])
    yield hook_queue_case(first_index + 48, "cli-lock-wake-empty", ("main",), [
        cli(b"wait-for", b"-L", b"lk"),
        cli(b"run-shell", b"-b", b"-C", b"wait-for -w '' lk ; wait-for -U lk", b";",
            b"wait-for", b"-L", b"lk", b";", b"display-message", b"-p", b"locked"),
        cli(b"wait-for", b"-U", b"lk")])
    yield hook_queue_case(first_index + 49, "cli-event-wait-wake-empty", ("main",), [
        cli(b"set-hook", b"-g", b"command-error", b"set-hook -E @ev"),
        cli(b"run-shell", b"-b", b"-C", b"wait-for -E -w '' @ev ; set-option -g @wrong 1", b";",
            b"wait-for", b"-E", b"@ev", b";", b"display-message", b"-p", b"woke"),
        cli(b"show-options", b"-gv", b"@wrong")])
    yield hook_queue_case(first_index + 50, "cli-event-filter-client-formats", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"set-hook -E @ev", b";",
            b"wait-for", b"-E", b"-F",
            b"#{&&:#{&&:#{==:#{client_name},},#{==:#{client_control_mode},}},#{&&:#{==:#{client_flags},},#{==:#{command},wait-for}}}",
            b"@ev", b";", b"display-message", b"-p", b"woke")])
    yield hook_queue_case(first_index + 51, "cli-event-filter-client-pid", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"set-hook -E @ev", b";",
            b"wait-for", b"-E", b"-F", b"#{==:#{client_pid},}",
            b"@ev", b";", b"display-message", b"-p", b"woke")],
        {"reason": "wait-for event filter expansion", "step_index": 0, "tmux_stdout": "woke\n"})
    yield hook_queue_case(first_index + 52, "cli-event-filter-reject-client-name", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"rename-session -t main first ; rename-session -t first second", b";",
            b"wait-for", b"-E", b"-v", b"-F", b"#{||:#{client_name},#{==:#{new_name},second}}",
            b"session-renamed", b";", b"display-message", b"-p", b"woke")])
    yield hook_queue_case(first_index + 53, "cli-event-filter-window-layout", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"set-hook -E @ev", b";",
            b"wait-for", b"-E", b"-F", b"#{m:*{*,#{S:#{window_layout}}}",
            b"@ev", b";", b"display-message", b"-p", b"json")])
    yield hook_queue_case(first_index + 54, "cli-event-filter-client-env", ("main",), [
        cli(b"run-shell", b"-b", b"-C", b"set-hook -E @ev", b";",
            b"wait-for", b"-E", b"-F", b"#{V/c:#{environ_name}}",
            b"@ev", b";", b"display-message", b"-p", b"woke")],
        {"reason": "wait-for event filter expansion", "step_index": 0, "tmux_stdout": "woke\n"})


def outside_guard_case(index, source, setup, clients, steps, expected_outside):
    built = []
    for step in steps:
        client, kind, payload = step[0], step[1], step[2]
        files = step[3] if len(step) > 3 else ()
        target = 0 if isinstance(payload, list) and b"@client" in payload else None
        built.append({
            "source": source,
            "category": "corpus",
            "client": client,
            "kind": kind,
            "payload": payload,
            "files": files,
            **({"key_target": target} if target is not None else {}),
        })
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "require_comparison": True,
        "setup": [command.split() for command in setup],
        "client_specs": [client if isinstance(client, dict) else {"session": client} for client in clients],
        "steps": built,
        "expected_outside": expected_outside,
    }


def outside_guard_cases(first_index):
    main = [b"new-session -d -s main cat -"]
    main_float = main + [b"new-pane -d -t %0 cat -"]
    split_two = [b"new-session -d -s main -x 80 -y 24 cat -", b"split-window -dv -t %0 cat -"]
    unary = b"80f0,80x24,0,0[80x11,0,0,0,80x12,0,12{80x12,0,12,1}]"
    grouped_float = [
        b"new-session -d -s s1 cat -",
        b"new-session -d -s s2 -t s1",
        b"new-window -d -t s1 cat -",
        b"link-window -d -s s1:0 -t s1:5",
        b"set-option -t s1 renumber-windows on",
        b"new-pane -d -t s1:1.0 cat -",
        b"kill-pane -t s1:1.0",
    ]
    cases = (
        ("client-guards/destroy-unattached",
         main + [b"new-session -d -s other cat -", b"new-session -d -s spare cat -"],
         ("main",),
         [(0, "text", b"set-option -t other destroy-unattached on ; kill-session -t spare")],
         {"reason": "destroy-unattached", "step_index": 0, "tmux_stdout": ""}),
        ("client-guards/target-session-unavailable", main, ("main",),
         [(0, "text", b"kill-session -a -f 0 -t @")],
         {"reason": "target session unavailable", "step_index": 0, "tmux_stdout": ""}),
        ("client-guards/terminal-colour-report", main, ("main",),
         [("-", "argv", [b"refresh-client", b"-r", b"%0:fg=rgb:0000/0000/0000"])],
         {"reason": "terminal colour report", "step_index": 0, "tmux_stdout": ""}),
        ("client-guards/terminal-offsets-redraw", main, ("main",),
         [(0, "text", b"refresh-client -c")],
         {"reason": "terminal offsets and redraw", "step_index": 0, "tmux_stdout": ""}),
        ("disposition-guards/grouped-floating-kill-renumber", grouped_float, (),
         [("-", "argv", [b"kill-pane", b"-t", b"s1:1.0"])],
         {"reason": "grouped floating kill with renumber collision", "step_index": 0, "tmux_stdout": ""}),
        ("disposition-guards/grouped-floating-transfer-renumber", grouped_float, (),
         [("-", "argv", [b"join-pane", b"-d", b"-s", b"s1:1.0", b"-t", b"s1:0.0"])],
         {"reason": "grouped floating transfer with renumber collision", "step_index": 0, "tmux_stdout": ""}),
        ("disposition-guards/move-window-group-relocation",
         main + [b"new-session -d -s other cat -"], ("main",),
         [("-", "argv", [b"set-option", b"-t", b"main", b"renumber-windows", b"on"]),
          (0, "text", b"move-window -t other:1")],
         {"reason": "move-window group relocation", "step_index": 1, "tmux_stdout": ""}),
        ("floating-guards/float-conversion-format", main, (),
         [("-", "argv", [b"break-pane", b"-W", b"-x", b"#{?#{==:#{pane_current_command},x},5,5}", b"-s", b"%0"])],
         {"reason": "float conversion format", "step_index": 0, "tmux_stdout": ""}),
        ("floating-guards/floating-coordinate-format", main_float, (),
         [("-", "argv", [b"move-pane", b"-X", b"#{?#{==:#{pane_current_command},x},5,5}", b"-t", b"%1"])],
         {"reason": "floating coordinate format", "step_index": 0, "tmux_stdout": ""}),
        ("floating-guards/floating-cwd-environment", main, (),
         [("-", "argv", [b"new-pane", b"-d", b"-c", b"#{session_name}", b"-t", b"%0", b"cat", b"-"])],
         {"reason": "floating cwd/environment", "step_index": 0, "tmux_stdout": ""}),
        ("floating-guards/floating-stdin-wait", main, (),
         [("-", "argv", [b"new-pane", b"-d", b"-I", b"-t", b"%0"])],
         {"reason": "floating stdin/wait", "step_index": 0, "tmux_stdout": ""}),
        ("floating-guards/mixed-tiled-cwd-environment", main_float, (),
         [("-", "argv", [b"split-window", b"-d", b"-c", b"#{pane_current_command}", b"-t", b"%0", b"cat", b"-"])],
         {"reason": "mixed tiled cwd/environment", "step_index": 0, "tmux_stdout": ""}),
        ("floating-guards/mixed-tiled-split-size-format", main_float, (),
         [("-", "argv", [b"split-window", b"-d", b"-l", b"#{?#{==:#{pane_current_command},x},5,5}", b"-t", b"%0", b"cat", b"-"])],
         {"reason": "mixed tiled split size format", "step_index": 0, "tmux_stdout": ""}),
        ("floating-guards/mixed-tiled-stdin-wait", main_float, (),
         [("-", "argv", [b"split-window", b"-d", b"-I", b"-t", b"%0"])],
         {"reason": "mixed tiled stdin/wait", "step_index": 0, "tmux_stdout": ""}),
        ("format-guards/list-filter-format", main, (),
         [("-", "argv", [b"list-panes", b"-F", b"#{pane_id}", b"-f", b"#{pane_current_command}"])],
         {"reason": "list filter format", "step_index": 0, "tmux_stdout": "%0\n"}),
        ("format-guards/split-directory-format", main, (),
         [("-", "argv", [b"split-window", b"-d", b"-c", b"#{pane_current_command}", b"-t", b"%0", b"cat", b"-"])],
         {"reason": "split directory format", "step_index": 0, "tmux_stdout": ""}),
        ("format-guards/split-title-format", main, (),
         [("-", "argv", [b"split-window", b"-d", b"-T", b"#{pane_current_command}", b"-t", b"%0", b"cat", b"-"])],
         {"reason": "split title format", "step_index": 0, "tmux_stdout": ""}),
        ("hook-guards/hook-event-timing", main, (),
         [("-", "argv", [b"set-hook", b"-g", b"-T", b"session-renamed", b"display-message -p hi"])],
         {"reason": "hook event, monitor or timing", "step_index": 0, "tmux_stdout": ""}),
        ("hook-guards/invalid-hook-option-value", main, (),
         [("-", "argv", [b"set-hook", b"-g", b"after-rename-session[foo]", b"has-session"]),
          ("-", "argv", [b"rename-session", b"-t", b"main", b"renamed"])],
         {"reason": "invalid hook option value", "step_index": 1, "tmux_stdout": ""}),
        ("hook-guards/option-changes-parser-env", main, (),
         [("-", "argv", [b"set-hook", b"-g", b"session-renamed", b"FOO=bar"])],
         {"reason": "option command changes the parser environment", "step_index": 0, "tmux_stdout": ""}),
        ("hook-guards/stored-hook-command-list", main, (),
         [("-", "argv", [b"set-hook", b"-g", b"session-renamed", b"display-message -p -- -z"]),
          ("-", "argv", [b"rename-session", b"-t", b"main", b"renamed"])],
         {"reason": "stored hook command list unavailable", "step_index": 1, "tmux_stdout": ""}),
        ("key-guards/client-key-prefix-timeout", main, ("main",),
         [("-", "argv", [b"set-option", b"-s", b"prefix-timeout", b"1000"]),
          (0, "text", [b"send-keys", b"-K", b"-c", b"@client", b"C-b"]),
          (0, "text", [b"send-keys", b"-K", b"-c", b"@client", b"a"])],
         {"reason": "client key prefix-timeout", "step_index": 2, "tmux_stdout": ""}),
        ("key-guards/client-key-repeat-time", main, ("main",),
         [("-", "argv", [b"bind-key", b"-r", b"x", b"display-message", b"-p", b"hi"]),
          (0, "text", [b"send-keys", b"-K", b"-c", b"@client", b"C-b"]),
          (0, "text", [b"send-keys", b"-K", b"-c", b"@client", b"x"])],
         {"reason": "client key repeat-time", "step_index": 2, "tmux_stdout": "hi\n"}),
        ("key-guards/display-width", main, (),
         [("-", "argv", [b"bind-key", b"-T", b"\x80", b"a", b"list-sessions", b";", b"list-keys", b"-T", b"\x80"])],
         {"reason": "display width", "step_index": 0, "tmux_stdout": "bind-key  -T \ufffd a list-sessions\n"}),
        ("key-guards/list-keys-format", main, (),
         [("-", "argv", [b"bind-key", b"-T", b"one", b"a", b"list-sessions"]),
          ("-", "argv", [b"list-keys", b"-T", b"one", b"-F", b"#{?#{==:#{pane_current_command},x},ok,ok}"])],
         {"reason": "format", "step_index": 1, "tmux_stdout": "ok\n"}),
        ("layout-guards/break-layout", split_two, (),
         [("-", "argv", [b"select-layout", b"-t", b"main:0", unary]),
          ("-", "argv", [b"break-pane", b"-d", b"-s", b"%1"])],
         {"reason": "break layout", "step_index": 1, "tmux_stdout": ""}),
        ("layout-guards/kill-layout", split_two, (),
         [("-", "argv", [b"select-layout", b"-t", b"main:0", unary]),
          ("-", "argv", [b"kill-pane", b"-t", b"%1"])],
         {"reason": "kill layout", "step_index": 1, "tmux_stdout": ""}),
        ("layout-guards/kill-mixed-layout", split_two, (),
         [("-", "argv", [b"select-layout", b"-t", b"main:0", unary]),
          ("-", "argv", [b"new-pane", b"-d", b"-t", b"%0", b"cat", b"-"]),
          ("-", "argv", [b"kill-pane", b"-t", b"%1"])],
         {"reason": "kill mixed layout", "step_index": 2, "tmux_stdout": ""}),
        ("layout-guards/move-layout", split_two, (),
         [("-", "argv", [b"select-layout", b"-t", b"main:0", unary]),
          ("-", "argv", [b"join-pane", b"-d", b"-s", b"%1", b"-t", b"%0"])],
         {"reason": "move layout", "step_index": 1, "tmux_stdout": ""}),
        ("layout-guards/move-source-layout", split_two + [b"new-window -d -t main cat -"], (),
         [("-", "argv", [b"select-layout", b"-t", b"main:0", unary]),
          ("-", "argv", [b"join-pane", b"-d", b"-s", b"%1", b"-t", b"%2"])],
         {"reason": "move source layout", "step_index": 1, "tmux_stdout": ""}),
        ("option-guards/automatic-rename-format-expansion", main, (),
         [("-", "argv", [b"set-window-option", b"-t", b"main:0", b"automatic-rename-format", b"#{C:a}"]),
          ("-", "argv", [b"set-window-option", b"-t", b"main:0", b"automatic-rename", b"on"])],
         {"reason": "automatic rename format expansion", "step_index": 1, "tmux_stdout": ""}),
        ("option-guards/scrollbar-style-expansion", main, (),
         [("-", "argv", [b"set-window-option", b"-g", b"pane-scrollbars-style", b"#{?#(true),default,default}"])],
         {"reason": "scrollbar style expansion", "step_index": 0, "tmux_stdout": ""}),
        ("queue-guards/cli-output-descriptor-reuse", main, (),
         [("-", "argv", [b"set-buffer", b"-b", b"b", b"hi"]),
          ("-", "argv", [b"source-file", b"reuse.conf"],
           ((b"reuse.conf", b"show-buffer -b b\nhas-session -t nope\ndisplay-message -p ok\n"),))],
         {"reason": "CLI output descriptor reuse", "step_index": 1, "tmux_stdout": "hi",
          "tmux_stderr": "ok\n", "tmux_exit": 1}),
        ("queue-guards/command-queue-exhausted", main, (),
         [("-", "argv", [b"source-file", b"many.conf"], ((b"many.conf", b"has-session\n" * 1001),))],
         {"reason": "command queue exhausted", "step_index": 0, "tmux_stdout": ""}),
        ("queue-guards/control-output-character-width", main, ({"session": "main", "utf8": False},),
         [(0, "text", "display-message -p -l \"中\"".encode("utf-8"))],
         {"reason": "control output character width", "step_index": 0, "tmux_stdout": "__\n"}),
    )
    for index, (source, setup, clients, steps, expected) in enumerate(cases, first_index):
        yield outside_guard_case(index, source, setup, clients, steps, expected)


def detach_p_cases(first_index):
    listing = ("-", b"list-clients -F #{client_name}:#{client_session}", None)
    remaining = ("-", b"list-sessions -F #{session_name}:#{session_attached}", None)
    sweep = ("-", b"set-option -t other destroy-unattached on", None)
    pair = ("main", "other")
    triple = ("main", "other", "other")
    cases = (
        ("self", pair, [(1, b"detach-client -P", None), listing]),
        ("session", pair, [(0, b"detach-client -P -s other", None), listing]),
        ("session-sweep", pair, [sweep, (0, b"detach-client -P -s other", None), remaining]),
        ("all", triple, [(0, b"detach-client -P -a", None), listing]),
        ("empty-exec", pair, [(1, b"detach-client -P -E ''", None), listing]),
    )
    for index, (name, clients, steps) in enumerate(cases, first_index):
        case = wait_loss_case(index, name, clients, steps)
        case["source"] = f"detach-p/{name}"
        for step in case["steps"]:
            step["source"] = case["source"]
        yield case


EXIT_SWEEP_LISTING = b"list-sessions -F #{session_name}:#{session_attached}:#{session_group}"


def exit_sweep_step(source, client, command, waiting=None):
    if command is None:
        kind, payload = "disconnect", []
    elif client != "-":
        kind = "text"
        payload = quote_ctrl_argv(command, allow_chains=True)[0] if isinstance(command, list) else command
    else:
        kind, payload = "argv", command if isinstance(command, list) else command.split()
    return {"source": source, "category": "corpus", "client": client, "kind": kind, "payload": payload, "files": (), "waiting_client": waiting}


def exit_sweep_case(index, name, setup, clients, commands, expected_outside=None, quiet_alive=False):
    source = f"cli-exit-sweep/{name}"
    steps = [command if isinstance(command, tuple) else ("-", command, None) for command in commands]
    steps = [(step[0], step[1], step[2] if len(step) > 2 else None) for step in steps]
    if expected_outside is None:
        steps.append(("-", EXIT_SWEEP_LISTING, None))
    case = {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "require_comparison": True,
        "setup": [command.split() for command in setup],
        "client_specs": [client if isinstance(client, dict) else {"session": client} for client in clients],
        "steps": [exit_sweep_step(source, client, command, waiting) for client, command, waiting in steps],
    }
    if expected_outside is not None:
        case["expected_outside"] = expected_outside
    if quiet_alive:
        case["quiet_alive"] = True
    return case


def exit_sweep_cases(first_index):
    pair = [b"new-session -d -s main cat -", b"new-session -d -s spare cat -"]
    grouped = pair + [b"new-session -d -s solo cat -", b"new-session -d -s twin -t spare"]
    yield exit_sweep_case(first_index, "plain", pair, (), [b"set-option -t spare destroy-unattached on"])
    yield exit_sweep_case(first_index + 1, "control-notices", pair + [b"new-window -d -t spare cat -"], ("main",),
                          [b"set-option -t spare destroy-unattached on"])
    yield exit_sweep_case(first_index + 2, "keep-last", grouped, ("main",),
                          [b"set-option -g destroy-unattached keep-last"])
    yield exit_sweep_case(first_index + 3, "keep-group", pair + [b"new-session -d -s twin -t spare"], ("main",),
                          [b"set-option -g destroy-unattached keep-group"])
    yield exit_sweep_case(first_index + 4, "hook-arms-later", pair + [b"new-session -d -s other cat -"], (),
                          [[b"set-hook", b"-g", b"session-closed", b"set-option -t other destroy-unattached on"],
                           b"set-option -t spare destroy-unattached on", EXIT_SWEEP_LISTING], quiet_alive=True)
    yield exit_sweep_case(first_index + 5, "disconnect-hook", pair, ("main",),
                          [[b"set-hook", b"-g", b"client-detached", b"set-option -t spare destroy-unattached on"],
                           (0, None), EXIT_SWEEP_LISTING], quiet_alive=True)
    yield exit_sweep_case(first_index + 6, "background-job", pair, (),
                          [[b"set-option", b"-t", b"spare", b"destroy-unattached", b"on", b";", b"run-shell", b"-b",
                            b"-d", b"1", b"-t", b"main", b"-C", b"set-option -g @x 1"]],
                          {"reason": "exit sweep and pending job order", "step_index": 0, "tmux_stdout": ""})
    yield exit_sweep_case(first_index + 7, "disconnect-shared-window",
                          pair + [b"link-window -d -s spare:0 -t main:1", b"set-option -g window-size smallest"],
                          ({"session": "spare", "size": (60, 20)}, {"session": "main", "size": (90, 28)}),
                          [b"set-option -t spare destroy-unattached on", b"select-window -t main:1", (0, None),
                           [b"list-windows", b"-a", b"-F", b"#{session_name}:#{window_index}:#{window_width}x#{window_height}"],
                           EXIT_SWEEP_LISTING], quiet_alive=True)
    walk = "unattached sweep walk skips a session"
    three = [b"new-session -d -s alpha cat -", b"new-session -d -s bravo cat -"]
    yield exit_sweep_case(first_index + 8, "walk-skip", grouped, ("main",),
                          [b"set-option -g destroy-unattached keep-group"],
                          {"reason": walk, "step_index": 0, "tmux_stdout": ""})
    yield exit_sweep_case(first_index + 9, "walk-three", three + [b"new-session -d -s main cat -"], ("main",),
                          [b"set-option -g destroy-unattached on"])
    yield exit_sweep_case(first_index + 10, "switch-walk", three + [b"new-session -d -s charlie cat -"], ("alpha",),
                          [(0, [b"set-option", b"-g", b"destroy-unattached", b"on", b";",
                                b"switch-client", b"-t", b"charlie"])])
    yield exit_sweep_case(first_index + 11, "switch-walk-skip", three + [b"new-session -d -s charlie cat -"], ("bravo",),
                          [(0, [b"set-option", b"-t", b"bravo", b"destroy-unattached", b"on", b";",
                                b"set-option", b"-t", b"charlie", b"destroy-unattached", b"on", b";",
                                b"switch-client", b"-t", b"alpha", b";", b"list-sessions", b"-F", b"#{session_name}"])],
                          {"reason": walk, "step_index": 0, "tmux_stdout": "alpha\ncharlie\n"})
    yield exit_sweep_case(first_index + 12, "recount-hook", pair, ("main", "spare"),
                          [[b"set-hook", b"-g", b"session-closed", b"set-option -g @closed 1"],
                           (0, [b"detach-client", b"-s", b"spare", b";",
                                b"set-option", b"-t", b"spare", b"destroy-unattached", b"on"])],
                          {"reason": "exit sweep and client exit order", "step_index": 1, "tmux_stdout": ""})
    shared_setup = pair + [b"link-window -d -s spare:0 -t main:1", b"set-option -g window-size smallest"]
    shared_clients = ({"session": "spare", "size": (60, 20)}, {"session": "main", "size": (90, 28)})
    win_listing = [b"list-windows", b"-a", b"-F", b"#{session_name}:#{window_index}:#{window_name}:#{window_width}x#{window_height}"]
    yield exit_sweep_case(first_index + 13, "disconnect-shared-window-hook", shared_setup, shared_clients,
                          [b"set-option -t spare destroy-unattached on", b"select-window -t main:1",
                           [b"set-hook", b"-g", b"client-detached", b"rename-window -t main:0 from_hook"],
                           (0, b"wait-for x ; rename-window -t main:0 dead_ran", 0), (0, None),
                           win_listing, EXIT_SWEEP_LISTING], quiet_alive=True)
    yield exit_sweep_case(first_index + 14, "disconnect-shared-window-waiter", shared_setup, shared_clients,
                          [b"select-window -t main:1",
                           (1, b"wait-for -E client-detached ; rename-window -t main:0 from_waiter", 1),
                           (0, None), win_listing], quiet_alive=True)
    yield exit_sweep_case(first_index + 15, "detach-queued-shared-window", shared_setup, shared_clients,
                          [b"select-window -t main:1",
                           (0, b"detach-client ; rename-window -t main:0 from_tail"),
                           win_listing], quiet_alive=True)


def resize_layout_cases(first_index):
    over_zoom = [
        ("-", b"split-window -d -E -t %0"),
        ("-", b"new-pane -AdE -t %0"),
        ("-", b"resize-pane -Z -t %0"),
    ]
    geometry = (
        "-",
        b"display-message -p -t %2 #{pane_left},#{pane_top},#{pane_width}x#{pane_height}|#{window_visible_layout}",
    )
    cases = (
        (
            "client-sizes",
            [b"new-session -d -s main cat -", b"new-session -d -s other cat -",
             b"link-window -d -s main:0 -t other:1", b"set-option -g lock-command true",
             b"set-window-option -g window-size largest"],
            [{"session": "main", "size": (90, 28)}, {"session": "other", "size": (70, 22)}],
            [(0, b"refresh-client -C @0:65x20"), (0, b"attach-session -E -t other"),
             (0, b"switch-client -E -t main"), (0, b"lock-client"),
             ("-", b"lock-session -t other"), ("-", b"lock-server"),
             ("-", b"kill-session -t other")],
        ),
        (
            "mixed-layout",
            [b"new-session -d -s main cat -", b"new-window -d -t main -n source cat -"],
            [],
            [("-", b"new-pane -d -c /tmp -e RESIZE_CASE=1 -x 28 -y 10 -t %0 cat -"),
             ("-", b"split-window -dhf -l 20 -t %0 cat -"),
             ("-", b"new-pane -dLh -t %0 cat -"),
             ("-", b"join-pane -dh -l 9 -s %1 -t %0"),
             ("-", b"move-pane -dv -l 5 -s %3 -t %1"),
             ("-", b"kill-pane -t %3"), ("-", b"respawn-window -t @0"),
             ("-", b"respawn-window -k -t @0 cat -")],
        ),
        (
            "respawn-first-float",
            [b"new-session -d -s main cat -"],
            [],
            [("-", b"new-pane -bd -x 22 -y 8 -t %0 cat -"),
             ("-", b"respawn-window -k -t @0 cat -")],
        ),
        (
            "select-hidden-pane",
            [b"new-session -d -s main cat -"],
            [{"session": "main", "flags": "no-output,new-layouts"}],
            [("-", b"new-pane -dE -t %0"), ("-", b"new-pane -dE -t %0"),
             ("-", b"resize-pane -Z -t %1"), ("-", b"select-pane -t %0"),
             ("-", b"resize-pane -Z -t %1"), ("-", b"select-pane -t %2"),
             ("-", b"list-panes -F #{pane_id}:#{pane_z}:#{pane_active}")],
        ),
        (
            "select-direction-saves-overlay-move",
            [b"new-session -d -s main -x 110 -y 32 cat -"],
            [],
            [("-", b"split-window -dhE -t %0"),
             ("-", b"new-pane -dE -x 42 -y 9 -X 28 -Y 1 -t %0"),
             ("-", b"new-pane -dE -x 42 -y 9 -X 3 -Y 10 -t %0"),
             ("-", b"new-pane -AOE -x 42 -y 9 -X 3 -Y 1 -t %0"),
             ("-", b"resize-pane -Z -t %1"),
             ("-", b"move-pane -L4 -t %4"),
             ("-", b"select-pane -Z -L -t @0"),
             ("-", b"display-message -p -t %4 #{pane_left},#{pane_top}|#{window_layout}|#{window_visible_layout}")],
        ),
        (
            "break-occupied-index",
            [b"new-session -d -s main cat -", b"new-session -d -s other cat -"],
            [{"session": "main", "flags": "no-output,new-layouts"}],
            [("-", b"new-pane -dE -t %0"), ("-", b"resize-pane -Z -t %0"),
             (0, b"break-pane -s %2 -t other:0"),
             ("-", b"display-message -p -t %0 #{window_zoomed_flag}")],
        ),
        (
            "split-hidden-float",
            [b"new-session -d -s main cat -"],
            [{"session": "main", "flags": "no-output,new-layouts"}],
            [("-", b"new-pane -dE -x 30 -y 14 -t %0"), ("-", b"resize-pane -Z -t %0"),
             ("-", b"new-pane -OE -t %0"), ("-", b"split-window -vbE -t %1"),
             ("-", b"display-message -p -t %0 #{window_zoomed_flag}")],
        ),
        (
            "kill-filter-after-unzoom",
            [b"new-session -d -s main cat -"],
            [{"session": "main", "flags": "no-output,new-layouts"}],
            [("-", b"new-pane -dE -t %0"), ("-", b"resize-pane -Z -t %0"),
             (0, b"kill-pane -a -f #{window_zoomed_flag} -t %0"),
             ("-", b"list-panes -F #{pane_id}:#{window_zoomed_flag}")],
        ),
        (
            "rotate-unfitted-float",
            [b"new-session -d -s main -x 80 -y 24 cat -"],
            [],
            [("-", b"new-pane -ZE -x 30 -y 14 -B number -t %0"),
             ("-", b"rotate-window -U -t main:0"),
             ("-", b"list-panes -t main:0 -F #{pane_id}:#{pane_floating_flag}:#{pane_width}x#{pane_height}:#{pane_unzoomed_width}x#{pane_unzoomed_height}")],
        ),
        (
            "rotate-unfitted-overlay",
            [b"new-session -d -s main -x 80 -y 24 cat -"],
            [],
            [("-", b"new-pane -ZAE -x 30 -y 14 -B number -t %0"),
             ("-", b"rotate-window -U -t main:0"),
             ("-", b"list-panes -t main:0 -F #{pane_id}:#{pane_floating_flag}:#{pane_width}x#{pane_height}:#{pane_unzoomed_width}x#{pane_unzoomed_height}")],
        ),
        (
            "swap-zoomed-into-back-float",
            [b"new-session -d -s main -x 80 -y 24 cat -"],
            [{"session": "main", "flags": "no-output,new-layouts"}],
            [("-", b"split-window -d -h -t %0 cat -"),
             ("-", b"new-pane -dE -t %0"), ("-", b"new-pane -dE -t %0"),
             ("-", b"list-panes -t main:0 -F #{pane_id}:#{pane_floating_flag}:#{pane_z}"),
             ("-", b"resize-pane -Z -t %0"),
             ("-", b"swap-pane -Z -s %2 -t %0"),
             ("-", b"list-panes -t main:0 -F #{pane_id}:#{pane_floating_flag}:#{pane_z}:#{window_zoomed_flag}")],
        ),
        (
            "over-zoom-partial-width",
            [b"new-session -d -s w cat -"],
            [],
            over_zoom + [
                ("-", b"resize-pane -x 30 -R bad -t %2"), geometry,
                ("-", b"resize-pane -t %2"), geometry,
            ],
        ),
        (
            "over-zoom-height-before-left",
            [b"new-session -d -s w cat -"],
            [],
            over_zoom + [
                ("-", b"resize-pane -L3 -y bad -t %2"), geometry,
                ("-", b"resize-pane -L3 -t %2"),
                ("-", b"resize-pane -y bad -t %2"), geometry,
                ("-", b"resize-pane -x 35 -y bad -t %2"), geometry,
            ],
        ),
        (
            "over-zoom-partial-left",
            [b"new-session -d -s w cat -"],
            [],
            over_zoom + [
                ("-", b"resize-pane -L3 -R bad -t %2"), geometry,
                ("-", b"resize-pane -L2 -R bad -t %2"), geometry,
                ("-", b"move-pane -P front -t %2"), geometry,
                ("-", b"set-window-option -t @0 pane-border-status top"), geometry,
                ("-", b"resize-pane -L2 -R bad -t %2"), geometry,
                ("-", b"resize-pane -Z -t %0"), geometry,
            ],
        ),
    )
    for index, (name, setup, client_specs, commands) in enumerate(cases, first_index):
        source = f"resize-layout/{name}"
        steps = []
        for client, command in commands:
            argv = command.split()
            kind, payload = ("argv", argv) if client == "-" else ("text", quote_ctrl_argv(argv)[0])
            steps.append({"source": source, "category": "corpus", "client": client,
                          "kind": kind, "payload": payload, "files": ()})
        yield {
            "index": index,
            "mode": "corpus",
            "source": source,
            "stopped_on": None,
            "require_comparison": True,
            "setup": [command.split() for command in setup],
            "client_specs": client_specs,
            "steps": steps,
        }


def key_input_case(index, queued_writes=False):
    source = "key-input/queued-writes" if queued_writes else "key-input/packing"
    setup = [b"new-session -d -s main cat -".split()]
    pane_logs = {}
    commands = [
        [b"bind-key", b"-T", b"packed", b"0xe9", b"display-message", b"-p", b"packed"],
        [b"list-keys", b"-T", b"packed", "é".encode()],
        [b"unbind-key", b"-T", b"packed", "é".encode()],
        [b"bind-key", b"-T", b"packed", b"0x41", b"display-message", b"-p", b"hex"],
        [b"list-keys", b"-T", b"packed", b"0x41"],
        [b"unbind-key", b"-T", b"packed", b"0x41"],
        [b"send-keys", b"-K", b"-c", b"missing-client", b"x"],
        [b"send-keys", b"-c", b"missing-client", b"-t", b"%0", b""],
        [b"send-keys", b"-X", b"cancel"],
        [b"send-keys", b"-N", b"0", b"x"],
        [b"send-keys", b"-N", b"4294967296", b"x"],
        [b"set-option", b"-t", b"main", b"prefix", b"0xe9"],
        [b"show-options", b"-t", b"main", b"-v", b"prefix"],
        [b"set-window-option", b"-g", b"prefix2", "中".encode()],
        [b"show-options", b"-g", b"-v", b"prefix2"],
    ]
    if queued_writes:
        pane_logs = {0: "key-input-0", 1: "key-input-1"}
        readers = {
            pane: [b"sh", b"-c", f"stty raw -echo; exec cat > {path}".encode()]
            for pane, path in pane_logs.items()
        }
        setup = [b"new-session -d -s main".split() + readers[0], b"split-window -dh -t %0".split() + readers[1]]
        commands.extend((
            [b"send-keys", b"-c", b"missing-client", b"-t", b"%0", "é".encode()],
            [b"send-keys", b"-t", b"%0", b"C-Up", b"M-F2", b"S-F10", b"Any"],
            b"set-window-option -t @0 synchronize-panes on".split(),
            [b"send-keys", b"-t", b"%0", b"-N", b"2", b"0xe9"],
            [b"send-keys", b"-l", b"-t", b"%0", b"x" * 8192],
            [b"send-prefix", b"-t", b"%0"],
            [b"send-prefix", b"-2", b"-t", b"%0"],
        ))
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "require_comparison": True,
        "setup": setup,
        "key_input_logs": pane_logs,
        "client_specs": [],
        "steps": [
            {"source": source, "category": "corpus", "client": "-", "kind": "argv", "payload": argv, "files": ()}
            for argv in commands
        ],
    }


def client_key_input_case(index):
    source = "key-input/attached-client"
    commands = (
        ("-", [b"bind-key", b"v", b"rename-window prefixed ; list-windows -F '#{window_name}'"]),
        ("-", b"bind-key -T extra v set-option @key-input custom".split()),
        ("-", [b"set-hook", b"-g", b"after-send-keys", b"display-message -p after-send"]),
        (0, b"send-keys -K -c @client C-b".split()),
        ("-", [b"list-clients", b"-F", b"#{client_key_table}"]),
        (0, b"send-keys -K -c @client v".split()),
        (0, b"switch-client -T extra".split()),
        ("-", [b"list-clients", b"-F", b"#{client_key_table}"]),
        ("-", b"send-keys -K -c @client v".split()),
        ("-", b"show-options -v -t main @key-input".split()),
        ("-", [b"list-clients", b"-F", b"#{client_key_table}"]),
        (0, b"send-keys -K -c @client -t %1 u".split()),
    )
    steps = []
    for client, argv in commands:
        target = 0 if b"@client" in argv else None
        kind = "text" if client != "-" else "argv"
        payload = quote_ctrl_argv(argv)[0] if kind == "text" and target is None else argv
        steps.append({"source": source, "category": "corpus", "client": client, "kind": kind,
                      "payload": payload, "files": (), "key_target": target})
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "require_comparison": True,
        "setup": [
            b"new-session -d -s main sh -c".split() + [b"stty raw -echo; exec cat > attached-key-input"],
            b"split-window -dh -t %0 sh -c".split() + [b"stty raw -echo; exec cat > other-key-input"],
        ],
        "key_input_logs": {0: "attached-key-input", 1: "other-key-input"},
        "client_specs": [{"session": "main"}],
        "steps": steps,
    }


def shifted_bell_case(index):
    source = "link-window/shifted-bell"
    steps = (
        ("alert_bell", {"pane": "%0", "pane_id": 0, "window": "@0", "tag": 1}),
        ("argv", b"link-window -d -b -s alpha:0 -t alpha:0".split()),
        ("argv", [b"list-windows", b"-t", b"alpha", b"-F",
                  b"#{window_index}:#{window_id}:#{window_bell_flag}"]),
    )
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "require_comparison": True,
        "setup": [b"new-session -d -s alpha cat -".split()],
        "client_specs": [],
        "steps": [
            {"source": source, "category": "corpus", "client": "-", "kind": kind, "payload": payload, "files": ()}
            for kind, payload in steps
        ],
    }


def zoomed_scrollbar_case(index):
    source = "set-option/zoomed-scrollbars"
    geometry = [b"list-panes", b"-t", b"main:0", b"-F", b"#{pane_id}:#{pane_left},#{pane_width}"]
    commands = (
        b"resize-pane -Z -t %0".split(),
        b"set-option -w -t main:0 pane-scrollbars on".split(),
        geometry,
        b"set-option -w -t main:0 pane-scrollbars-position left".split(),
        geometry,
        b"resize-pane -Z -t %0".split(),
        geometry,
        b"resize-pane -Z -t %1".split(),
        b"set-option -w -t main:0 pane-scrollbars off".split(),
        geometry,
        b"resize-pane -Z -t %1".split(),
        geometry,
    )
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "require_comparison": True,
        "setup": [b"new-session -d -s main -x 80 -y 24 cat -".split(), b"split-window -dh -t %0 cat -".split()],
        "client_specs": [],
        "steps": [
            {"source": source, "category": "corpus", "client": "-", "kind": "argv", "payload": argv, "files": ()}
            for argv in commands
        ],
    }


def swap_zoom_notes_cases(first_index):
    panes = b"list-panes -a -F #{pane_id}:#{window_id}:#{pane_left},#{pane_top},#{pane_width}x#{pane_height}:#{pane_flags}"
    clients = [{"session": "w", "size": (80, 24)},
               {"session": "w", "size": (80, 24), "flags": "no-output,new-layouts"}]
    cases = (
        (
            "cross-both",
            [b"new-session -d -s w -n main -x 80 -y 24 cat -", b"split-window -dh -t %0 cat -",
             b"new-pane -d -t %0 cat -", b"new-window -d -t w cat -", b"split-window -dh -t %3 cat -",
             b"resize-pane -Z -t %0", b"resize-pane -Z -t %3"],
            [("-", b"swap-pane -Z -s %0 -t %3"), ("-", panes),
             (0, b"swap-pane -Z -s %3 -t %0"), ("-", panes),
             (0, b"swap-pane -s %0 -t %3"), ("-", panes)],
        ),
        (
            "float-down",
            [b"new-session -d -s w -n main -x 80 -y 24 cat -", b"split-window -dh -t %0 cat -",
             b"split-window -dv -t %1 cat -", b"new-pane -d -t %0 cat -", b"resize-pane -Z -t %0"],
            [("-", b"swap-pane -Z -D -t %0"), ("-", panes),
             (0, b"swap-pane -D -t %1"), ("-", panes),
             ("-", b"resize-pane -Z -t %1"), (0, b"swap-pane -dZ -D -t %1"), ("-", panes)],
        ),
    )
    for index, (name, setup, commands) in enumerate(cases, first_index):
        source = f"swap-zoom-notes/{name}"
        steps = []
        for client, command in commands:
            argv = command.split()
            kind, payload = ("argv", argv) if client == "-" else ("text", quote_ctrl_argv(argv)[0])
            steps.append({"source": source, "category": "corpus", "client": client,
                          "kind": kind, "payload": payload, "files": ()})
        yield {
            "index": index,
            "mode": "corpus",
            "source": source,
            "stopped_on": None,
            "require_comparison": True,
            "setup": [command.split() for command in setup],
            "client_specs": clients,
            "steps": steps,
        }


def control_message_case(index):
    source = "display-message/control"
    commands = (
        (0, "text", b'display-message -l "first\\nsecond"'),
        (1, "text", 'display-message -l "café 中"'.encode()),
        ("-", "argv", [b"display-message", b"-l", b"from the command line"]),
    )
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "require_comparison": True,
        "setup": [b"new-session -d -s main cat -".split()],
        "client_specs": [{"session": "main"}, {"session": "main", "utf8": False}],
        "steps": [
            {"source": source, "category": "corpus", "client": client, "kind": kind, "payload": payload, "files": ()}
            for client, kind, payload in commands
        ],
    }


def split_wait_removal_case(index):
    source = "split-window/wait-pane-removal"
    commands = (
        (0, "text", b"split-window -W -d cat - ; set-option -ag @split-resumed yes", 0),
        ("-", "argv", b"show-options -gqv @split-resumed".split(), 0),
        ("-", "argv", b"kill-pane -t %1".split(), None),
        ("-", "argv", b"show-options -gqv @split-resumed".split(), None),
    )
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "require_comparison": True,
        "setup": [b"new-session -d -s main cat -".split()],
        "client_specs": [{"session": "main"}],
        "steps": [
            {"source": source, "category": "corpus", "client": client, "kind": kind, "payload": payload,
             "files": (), "waiting_client": waiting}
            for client, kind, payload, waiting in commands
        ],
    }


def observe_key_input(workdir, logs, expected):
    deadline = time.monotonic() + 2
    while True:
        captured = {}
        for pane, name in logs.items():
            path = workdir / name
            captured[pane] = path.read_bytes() if path.is_file() else b""
        if (
            all(len(captured.get(pane, b"")) >= len(data) for pane, data in expected.items())
            or time.monotonic() >= deadline
        ):
            return captured
        time.sleep(0.005)


def listing_filter_case(index):
    source = "listing-row-filters"
    setup = [
        ["new-session", "-d", "-s", "listing-a", "-n", "keep", "cat", "-"],
        ["new-window", "-d", "-t", "listing-a:1", "-n", "drop", "cat", "-"],
        ["new-window", "-d", "-t", "listing-a:2", "-n", "stay", "cat", "-"],
        ["new-session", "-d", "-s", "listing-b", "-n", "skip", "cat", "-"],
        ["split-window", "-d", "-t", "listing-b:0", "cat", "-"],
    ]
    commands = [
        ["list-panes", "-a", "-f", "#{pane_active}", "-F", "#{session_name}:#{pane_id}"],
        ["list-windows", "-a", "-f", "#{!=:#{window_name},skip}",
         "-F", "#{session_name}:#{window_index}:#{window_name}"],
        ["list-sessions", "-f", "#{e|>:#{session_windows},1}", "-F", "#{session_id}:#{session_name}"],
        ["kill-window", "-a", "-t", "listing-a:0", "-f", "#{==:#{window_name},drop}"],
        ["list-windows", "-a", "-F", "#{session_name}:#{window_index}:#{window_name}"],
    ]
    return {
        "index": index,
        "mode": "corpus",
        "source": source,
        "stopped_on": None,
        "setup": setup,
        "client_specs": [],
        "require_comparison": True,
        "steps": [
            {"source": source, "category": "corpus", "client": "-", "kind": "argv",
             "payload": [arg.encode("ascii") for arg in argv], "files": ()}
            for argv in commands
        ],
    }


def load_corpus_sequences(corpus_arg, allow_chains=True, coverage=None):
    scenarios_dir = resolve_corpus_dir(corpus_arg)
    fixed_cases_dir = REPO / "compat/server_cases"
    if scenarios_dir.is_file():
        files = [scenarios_dir]
        base = scenarios_dir.parent
    elif scenarios_dir.is_dir():
        files = sorted(scenarios_dir.rglob("*.txt"))
        base = scenarios_dir
    else:
        sys.exit(f"corpus path not found: {scenarios_dir}")
    sources = [(path, str(path.relative_to(base))) for path in files]
    if not corpus_arg:
        sources.extend((path, str(path.relative_to(REPO)))
                       for path in sorted(fixed_cases_dir.glob("*.txt")))
    sequences = []
    seq_index = 0
    for path, rel in sources:
        steps = []
        stopped_on = None
        for lineno, raw in enumerate(path.read_text(errors="replace").splitlines(), 1):
            line = raw.strip()
            if not line or line.startswith("#"):
                continue
            if line.startswith(SKIP_CORPUS_DIRECTIVES):
                continue
            if stops_corpus(line):
                stopped_on = f"{rel}:{lineno}:{line[:40]}"
                break
            for prefix in ("out:", "err:", "tmux-only:"):
                if line.startswith(prefix):
                    line = line[len(prefix):].strip()
                    break
            if not line or stops_corpus(line):
                stopped_on = f"{rel}:{lineno}:{line[:40]}"
                break
            try:
                toks = shlex.split(line)
            except ValueError:
                toks = line.split()
            if not toks:
                continue
            argv = [tok.encode("utf-8") for tok in toks]
            if any(b"\x00" in tok for tok in argv):
                stopped_on = f"{rel}:{lineno}:nul"
                break
            subcmds = split_argv_chain(argv)
            if not subcmds:
                continue
            if not allow_chains and len(subcmds) > 1:
                stopped_on = f"{rel}:{lineno}:chain"
                break
            all_covered = True
            for sub in subcmds:
                canon = resolve_command_name(sub[0])
                covered = (
                    cmd_is_covered(coverage, canon)
                    if (coverage is not None and canon is not None)
                    else (canon in COVERED_COMMANDS)
                )
                if not covered:
                    all_covered = False
                    stopped_on = f"{rel}:{lineno}:{sub[0].decode('utf-8', 'replace')}"
                    break
                if is_ephemeral_spawn(sub):
                    all_covered = False
                    stopped_on = f"{rel}:{lineno}:ephemeral-spawn"
                    break
            if not all_covered:
                break
            steps.append({
                "source": f"{rel}:{lineno}",
                "category": "corpus",
                "client": "-",
                "kind": "argv",
                "payload": argv,
                "files": (),
            })
        if steps:
            sequences.append({
                "index": seq_index,
                "mode": "corpus",
                "source": rel,
                "stopped_on": stopped_on,
                "setup": [
                    [
                        b"new-session",
                        b"-d",
                        b"-s",
                        b"w",
                        b"-n",
                        b"main",
                        b"-x",
                        b"80",
                        b"-y",
                        b"24",
                        b"cat",
                        b"-",
                    ]
                ],
                "client_specs": [],
                "work_sub": "work",
                "require_comparison": path.parent.resolve() == fixed_cases_dir,
                "steps": steps,
            })
            seq_index += 1
    if not corpus_arg:
        sequences.extend(disposition_rekey_cases(seq_index))
        sequences.extend(resize_layout_cases(len(sequences)))
        sequences.append(key_input_case(len(sequences)))
        sequences.append(listing_filter_case(len(sequences)))
        sequences.append(key_input_case(len(sequences), queued_writes=True))
        sequences.append(client_key_input_case(len(sequences)))
        sequences.append(shifted_bell_case(len(sequences)))
        sequences.append(zoomed_scrollbar_case(len(sequences)))
        sequences.extend(swap_zoom_notes_cases(len(sequences)))
        sequences.append(control_message_case(len(sequences)))
        sequences.extend(unattached_disposition_cases(len(sequences)))
        sequences.append(split_wait_removal_case(len(sequences)))
        if allow_chains:
            sequences.append(unattached_disposition_exit_case(len(sequences)))
            sequences.extend(unattached_disposition_order_cases(len(sequences)))
            sequences.extend(exit_sweep_cases(len(sequences)))
            sequences.extend(disposition_walk_cases(len(sequences)))
            sequences.extend(wait_loss_cases(len(sequences)))
            sequences.extend(hook_queue_cases(len(sequences)))
            sequences.extend(outside_guard_cases(len(sequences)))
            sequences.extend(detach_p_cases(len(sequences)))
    return sequences, scenarios_dir


def run_setup_on_both(server, model, setup_cmds, client_specs, tmux_only):
    base_cmds = [
        [b"set-option", b"-s", b"exit-empty", b"off"],
        [b"set-option", b"-g", b"automatic-rename", b"off"],
    ]
    if model is not None:
        model.reset(server.shell_bytes, server.editor_bytes, server.model_global_env)
        model.set_caller("-", os.fsencode(server.workdir), os.fsencode(server.home))
        model.set_caller_env("-", server.cli_env)
        model.set_notes(False)
        for cmd in base_cmds:
            mres = model.run("-", cmd)
            if mres.get("outside"):
                return {"status": "outside", "argv": cmd, "reason": mres.get("reason", "")}, []
            if not mres.get("ok"):
                return {"status": "mismatch", "phase": "setup", "argv": cmd, "tmux": None, "model": mres}, []
    for cmd in setup_cmds:
        tres = server.run_cli(cmd)
        if tres["exit"] != 0:
            err = tres["stderr"].decode("utf-8", "replace").strip()
            raise RuntimeError(f"tmux setup failed on {cmd!r}: {err}")
        if model is not None:
            mres = model.run("-", cmd)
            if mres.get("outside"):
                return {"status": "outside", "argv": cmd, "reason": mres.get("reason", "")}, []
            if not answers_match(tres, mres):
                return {
                    "status": "mismatch",
                    "phase": "setup",
                    "argv": cmd,
                    "tmux": tres,
                    "model": mres,
                    "model_state": fetch_model_state(model),
                }, []
    clients_info = []
    for cspec in client_specs:
        sid = cspec["session"]
        cflags = cspec.get("flags", "no-output")
        utf8 = cspec.get("utf8", True)
        cdir = (server.scratch_dir / cspec["cwd_sub"]) if cspec.get("cwd_sub") else server.workdir
        env_extra = cspec.get("env_extra")
        cname = server.attach_ctrl(sid, flags=cflags, utf8=utf8, cwd=cdir, env_extra=env_extra)
        cobj = server.clients[-1]
        cid = len(clients_info)
        if model is not None:
            cid = model.add_client(cname, None, utf8=utf8)
            model.set_caller(cid, os.fsencode(cobj["cwd"]), os.fsencode(server.home))
            model.set_caller_env(cid, cobj["env"])
            attach = [b"attach-session", b"-E", b"-t", to_bytes(sid), b"-f", cflags.encode("ascii")]
            mres = model.run(cid, attach)
            if mres.get("outside"):
                return {"status": "outside", "argv": attach, "reason": mres.get("reason", "")}, clients_info
            if not mres.get("ok"):
                return {"status": "mismatch", "phase": "setup", "argv": attach, "tmux": None, "model": mres}, clients_info
        cinfo = {
            "id": cid,
            "name": cname.decode("utf-8", "replace"),
            "session": sid,
            "flags": cflags,
            "utf8": utf8,
            "cwd": str(cobj["cwd"]),
            "env_extra": dict(env_extra or {}),
            "size": list(cspec["size"]) if cspec.get("size") else None,
        }
        clients_info.append(cinfo)
    for idx, cspec in enumerate(client_specs):
        sz = cspec.get("size")
        if sz is None:
            continue
        rcmd = [b"refresh-client", b"-C", f"{sz[0]}x{sz[1]}".encode("ascii")]
        tres = server.run_step(idx, "argv", rcmd, collect_notes=True)
        if tres["exit"] != 0:
            err = tres["stderr"].decode("utf-8", "replace").strip()
            raise RuntimeError(f"tmux setup resize failed on {rcmd!r}: {err}")
        if model is not None:
            mres = model.run(idx, rcmd)
            if mres.get("outside"):
                return {"status": "outside", "argv": rcmd, "reason": mres.get("reason", "")}, clients_info
            if not answers_match(tres, mres):
                return {
                    "status": "mismatch",
                    "phase": "setup",
                    "argv": rcmd,
                    "tmux": tres,
                    "model": mres,
                    "model_state": fetch_model_state(model),
                }, clients_info
    server.drain_all_clients()
    return {"status": "ok"}, clients_info


def run_sequence(
    tmux_bin,
    model,
    tmux_only,
    spec,
    all_forms,
    coverage=None,
    allow_chains=True,
    skip_rules=(),
    omit_vars=(),
    skip_dumps=frozenset(),
    check_notes=True,
):
    with tempfile.TemporaryDirectory(prefix="tmuxspec-srv-") as scratch_dir:
        is_random = spec["mode"] == "random"
        is_replay = spec["mode"] == "replay"
        surface = spec.get("surface", "default")
        prefer_covered = spec.get("prefer_covered", False)
        rng = random.Random(spec["seed"]) if is_random else None
        if is_random:
            if surface == "wide":
                setup_cmds, client_specs, work_sub, linked_two, cli_env_extra = build_wide_setup(rng)
            else:
                setup_cmds, client_specs, work_sub, linked_two, cli_env_extra = build_random_setup(rng)
            max_steps = spec["steps_limit"]
        else:
            setup_cmds = spec["setup"]
            client_specs = spec.get("client_specs", [])
            work_sub = spec.get("work_sub", "work")
            linked_two = False
            cli_env_extra = spec.get("cli_env_extra", {})
            max_steps = len(spec["steps"])
        server = TmuxServer(
            tmux_bin,
            scratch_dir,
            shell_path=spec.get("shell", "/bin/sh"),
            editor=spec.get("editor"),
            work_sub=work_sub,
            cli_env_extra=cli_env_extra,
            tz_utc=(surface == "wide"),
        )
        if is_replay:
            setup_cmds = [[arg.replace(spec["recorded_scratch"] + b"/", os.fsencode(server.scratch_dir) + b"/")
                           for arg in cmd] for cmd in setup_cmds]
        setup_record = {
            "shell": server.shell_bytes.decode("utf-8", "replace"),
            "editor": None if server.editor_bytes is None else server.editor_bytes.decode("utf-8", "replace"),
            "cwd": str(server.workdir),
            "home": str(server.home),
            "cli_env_extra": cli_env_extra,
            "commands": [serialize_argv(cmd) for cmd in setup_cmds],
            "client_specs": client_specs,
            "linked_two": linked_two,
        }
        touched = {
            "options": False,
            "env": False,
            "global_env_vars": set(),
            "session_env_vars": set(),
            "buffers": False,
            "keys": False,
            "active_hooks": set(),
            "client_sessions": {},
        }
        command_counts = {}
        categories = {}
        error_counts = {}
        skipped_counts = {}
        notes_skipped_counts = {}
        dump_omitted_counts = {}
        mark_rule = next((rule for rule in skip_rules if rule.get("marked_winlink_reuse")), None)
        mark_history = None
        dump_stats = {"clients_dumps": 0}
        client_steps = {"cli": 0, "ctrl": 0}
        step_kinds = {"argv": 0, "text": 0}
        prefix = []
        steps_total = 0
        steps_compared = 0
        dumps_compared = 0
        notes_compared = 0
        note_lines_compared = 0
        tmux_ok = 0
        tmux_error = 0
        probe_outsides = []
        clients_info = []
        tracker = {"saved_layouts": [], "file_seq": 0, "wait_locked": set(), "wait_woken": set()}
        try:
            server.start_empty()
            try:
                setup_res, clients_info = run_setup_on_both(server, model, setup_cmds, client_specs, tmux_only)
            except (OSError, RuntimeError, ValueError) as exc:
                if model is not None:
                    model.restart()
                return {
                    "spec": spec,
                    "setup": setup_record,
                    "clients": clients_info,
                    "steps_total": 0,
                    "steps_compared": 0,
                    "dumps_compared": 0,
                    "notes_compared": 0,
                    "note_lines_compared": 0,
                    "tmux_ok": 0,
                    "tmux_error": 0,
                    "categories": categories,
                    "command_counts": command_counts,
                    "error_counts": error_counts,
                    "skipped_counts": skipped_counts,
                    "notes_skipped_counts": notes_skipped_counts,
                    "dump_omitted_counts": dump_omitted_counts,
                    "clients_dumps": dump_stats["clients_dumps"],
                    "client_steps": client_steps,
                    "step_kinds": step_kinds,
                    "probe_outsides": probe_outsides,
                    "outside": None,
                    "server_gone": False,
                    "mismatch": {
                        "phase": "setup",
                        "step_index": -1,
                        "dump_name": None,
                        "prefix": [],
                        "client": "-",
                        "argv": [],
                        "tmux": None,
                        "model": {"protocol_error": str(exc)},
                    },
                }
            if setup_res["status"] == "outside":
                return {
                    "spec": spec,
                    "setup": setup_record,
                    "clients": clients_info,
                    "steps_total": 0,
                    "steps_compared": 0,
                    "dumps_compared": 0,
                    "notes_compared": 0,
                    "note_lines_compared": 0,
                    "tmux_ok": 0,
                    "tmux_error": 0,
                    "categories": categories,
                    "command_counts": command_counts,
                    "error_counts": error_counts,
                    "skipped_counts": skipped_counts,
                    "notes_skipped_counts": notes_skipped_counts,
                    "dump_omitted_counts": dump_omitted_counts,
                    "clients_dumps": dump_stats["clients_dumps"],
                    "client_steps": client_steps,
                    "step_kinds": step_kinds,
                    "probe_outsides": probe_outsides,
                    "outside": {
                        "step_index": -1,
                        "phase": "setup",
                        "reason": setup_res.get("reason", ""),
                        "client": "-",
                        **serialize_argv(setup_res["argv"]),
                        "prefix": [],
                    },
                    "server_gone": False,
                    "mismatch": None,
                }
            if setup_res["status"] == "mismatch":
                return {
                    "spec": spec,
                    "setup": setup_record,
                    "clients": clients_info,
                    "steps_total": 0,
                    "steps_compared": 0,
                    "dumps_compared": 0,
                    "notes_compared": 0,
                    "note_lines_compared": 0,
                    "tmux_ok": 0,
                    "tmux_error": 0,
                    "categories": categories,
                    "command_counts": command_counts,
                    "error_counts": error_counts,
                    "skipped_counts": skipped_counts,
                    "notes_skipped_counts": notes_skipped_counts,
                    "dump_omitted_counts": dump_omitted_counts,
                    "clients_dumps": dump_stats["clients_dumps"],
                    "client_steps": client_steps,
                    "step_kinds": step_kinds,
                    "probe_outsides": probe_outsides,
                    "outside": None,
                    "server_gone": False,
                    "mismatch": {
                        "phase": "setup",
                        "step_index": -1,
                        "dump_name": None,
                        "prefix": [],
                        "client": "-",
                        **serialize_argv(setup_res["argv"], always_hex=True),
                        "tmux": serialize_tmux_answer(setup_res["tmux"], always_hex=True)
                        if setup_res["tmux"] is not None
                        else None,
                        "model": serialize_model_answer(setup_res["model"], always_hex=True),
                        "model_state": setup_res.get("model_state"),
                    },
                }
            had_ctrl = bool(clients_info)
            key_input_logs = spec.get("key_input_logs", {})
            key_input_expected = dict.fromkeys(key_input_logs, b"")
            init_flags = {
                "options": False,
                "opt_scopes": set(),
                "env": bool(server.cli_env_extra),
                "global_env": False,
                "buffers": False,
                "keys": False,
            }
            dump_res, state_view, n_dumps = dump_and_compare_state(
                server,
                model,
                touched,
                init_flags,
                had_ctrl,
                tmux_only,
                coverage=coverage,
                omit_vars=omit_vars,
                skip_dumps=skip_dumps,
                skip_rules=skip_rules,
                dump_omitted_counts=dump_omitted_counts,
                dump_stats=dump_stats,
            )
            dumps_compared += n_dumps
            if dump_res["status"] != "ok":
                return _finish_non_ok(
                    dump_res,
                    spec,
                    setup_record,
                    clients_info,
                    -1,
                    "setup_dump",
                    prefix,
                    steps_total,
                    steps_compared,
                    dumps_compared,
                    notes_compared,
                    note_lines_compared,
                    tmux_ok,
                    tmux_error,
                    categories,
                    command_counts,
                    error_counts,
                    skipped_counts,
                    notes_skipped_counts,
                    client_steps,
                    step_kinds,
                    probe_outsides,
                    dump_omitted_counts,
                    dump_stats,
                )

            for step_idx in range(max_steps):
                tracker["active_hooks"] = touched["active_hooks"]
                active_mark_rule = mark_rule if state_view["mark_reuse"] else None
                pre_model_ans = None
                format_omitted = False
                if is_random:
                    cat = None
                    client_spec = "-"
                    step_kind = "argv"
                    payload = None
                    files = ()
                    for _ in range(40):
                        if surface == "wide":
                            cand_cat, cand_client, cand_kind, cand_payload, cand_files = generate_wide_step(
                                rng,
                                state_view,
                                server.clients,
                                tracker,
                                server.confdir,
                                all_forms,
                                coverage=coverage,
                                allow_chains=allow_chains,
                                workdir=server.workdir,
                            )
                        else:
                            cand_cat, cand_client, cand_kind, cand_payload, cand_files = generate_online_step(
                                rng,
                                state_view,
                                server.clients,
                                tracker,
                                server.confdir,
                                all_forms,
                                coverage=coverage,
                                allow_chains=allow_chains,
                                workdir=server.workdir,
                            )
                        if tmux_only and cand_cat == "edge_probe":
                            continue
                        hit = step_matches_skip_rules(
                            skip_rules,
                            cand_client,
                            cand_kind,
                            cand_payload,
                            state_view,
                            files=cand_files,
                            allow_chains=allow_chains,
                            notes_only=False,
                        )
                        if hit is not None:
                            skipped_counts[hit] = skipped_counts.get(hit, 0) + 1
                            continue
                        normalized = mask_mark_step(active_mark_rule, cand_kind, cand_payload, allow_chains)
                        if (
                            prefer_covered and cand_cat != "edge_probe" and not cand_files
                            and cand_kind in ("argv", "text")
                            and (tracker["active_hooks"] or needs_coverage_probe(
                                cand_kind, cand_payload, coverage, allow_chains
                            ))
                        ):
                            answer = run_model_probe(
                                model, cand_client, cand_kind, normalized, check_notes and bool(server.clients)
                            )
                            reason = answer.get("reason", "")
                            if answer.get("outside") and reason not in POSSIBLE_INVARIANT_REJECTIONS:
                                probe_outsides.append({"phase": "candidate", "reason": reason})
                                continue
                            pre_model_ans = answer
                        cat, client_spec, step_kind, payload, files = (
                            cand_cat, cand_client, cand_kind, normalized, cand_files
                        )
                        format_omitted = normalized != cand_payload
                        break
                    if payload is None:
                        cat, client_spec, step_kind, payload, files = "session", "-", "argv", [b"has-session"], ()
                    source_tag = None
                else:
                    item = spec["steps"][step_idx]
                    if is_replay:
                        item = replay_step(item, spec["recorded_scratch"], server.scratch_dir,
                                           spec["recorded_names"], clients_info)
                    cat = item["category"]
                    client_spec = item["client"]
                    step_kind = item.get("kind", "argv")
                    payload = item.get("payload", item.get("argv"))
                    if item.get("key_target") is not None:
                        target = server.clients[item["key_target"]]["name"]
                        payload = [target if arg == b"@client" else arg for arg in payload]
                        if step_kind == "text":
                            payload = quote_ctrl_argv(payload)[0]
                    files = item.get("files", ())
                    if files and not is_replay:
                        conf = os.fsencode(server.confdir)
                        files = [(path.replace(b"@conf", conf), contents) for path, contents in files]
                        payload = (payload.replace(b"@conf", conf) if step_kind == "text"
                                   else [arg.replace(b"@conf", conf) for arg in payload])
                    files = tuple(
                        (path if path.startswith(b"/") else os.fsencode(server.workdir / os.fsdecode(path)), contents)
                        for path, contents in files)
                    source_tag = item.get("source")
                    hit = step_matches_skip_rules(
                        skip_rules,
                        client_spec,
                        step_kind,
                        payload,
                        state_view,
                        files=files,
                        allow_chains=allow_chains,
                        notes_only=False,
                    )
                    if hit is not None:
                        skipped_counts[hit] = skipped_counts.get(hit, 0) + 1
                        if active_mark_rule and hit == active_mark_rule["id"]:
                            continue
                        break
                    normalized = mask_mark_step(active_mark_rule, step_kind, payload, allow_chains)
                    format_omitted = normalized != payload
                    payload = normalized

                is_edge_probe = cat == "edge_probe"
                if is_edge_probe and not tmux_only:
                    model_ans = run_model_probe(model, client_spec, step_kind, payload, check_notes and bool(server.clients))
                    if model_ans.get("outside"):
                        reason = model_ans.get("reason", "")
                        out_rec = {
                            "step_index": step_idx,
                            "phase": "edge_probe",
                            "reason": reason,
                            "client": client_spec,
                            **serialize_step_payload(step_kind, payload, files=files),
                        }
                        if reason == "invariant":
                            out_rec["prefix"] = prefix
                            out_rec["model_state"] = fetch_model_state(model)
                            return {
                                "spec": spec,
                                "setup": setup_record,
                                "clients": clients_info,
                                "steps_total": steps_total,
                                "steps_compared": steps_compared,
                                "dumps_compared": dumps_compared,
                                "notes_compared": notes_compared,
                                "note_lines_compared": note_lines_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_error": tmux_error,
                                "categories": categories,
                                "command_counts": command_counts,
                                "error_counts": error_counts,
                                "skipped_counts": skipped_counts,
                                "notes_skipped_counts": notes_skipped_counts,
                                "dump_omitted_counts": dump_omitted_counts,
                                "clients_dumps": dump_stats["clients_dumps"],
                                "client_steps": client_steps,
                                "step_kinds": step_kinds,
                                "probe_outsides": probe_outsides,
                                "outside": out_rec,
                                "server_gone": False,
                                "mismatch": None,
                            }
                        probe_outsides.append(out_rec)
                        categories[cat] = categories.get(cat, 0) + 1
                        continue
                    pre_model_ans = model_ans

                for fpath, fcontent in files:
                    Path(fpath.decode("utf-8")).write_bytes(fcontent)
                    if model is not None:
                        model.add_file(fpath, fcontent)

                categories[cat] = categories.get(cat, 0) + 1
                step_kinds[step_kind] = step_kinds.get(step_kind, 0) + 1
                if client_spec == "-":
                    client_steps["cli"] += 1
                else:
                    client_steps["ctrl"] += 1
                step_flags = update_touched_and_counts(
                    step_kind,
                    payload,
                    files,
                    touched,
                    command_counts,
                    allow_chains=allow_chains,
                )
                num_before_clients = len(server.clients)
                want_notes = check_notes and (num_before_clients > 0 or step_kind == "attach")
                waiting_client = item.get("waiting_client") if spec["mode"] in ("corpus", "replay") else None
                tmux_ans = server.run_step(client_spec, step_kind, payload, collect_notes=want_notes,
                                           waiting_client=waiting_client)
                steps_total += 1
                prefix_item = {
                    "step_index": step_idx,
                    "category": cat,
                    "client": client_spec,
                    **serialize_step_payload(step_kind, payload, files=files),
                }
                if source_tag is not None:
                    prefix_item["source"] = source_tag
                if waiting_client is not None:
                    prefix_item["waiting_client"] = waiting_client
                prefix.append(prefix_item)
                if not server.alive(quiet=spec.get("quiet_alive", False)):
                    return {
                        "spec": spec,
                        "setup": setup_record,
                        "clients": clients_info,
                        "steps_total": steps_total,
                        "steps_compared": steps_compared,
                        "dumps_compared": dumps_compared,
                        "notes_compared": notes_compared,
                        "note_lines_compared": note_lines_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_error": tmux_error,
                        "categories": categories,
                        "command_counts": command_counts,
                        "error_counts": error_counts,
                        "skipped_counts": skipped_counts,
                        "notes_skipped_counts": notes_skipped_counts,
                        "dump_omitted_counts": dump_omitted_counts,
                        "clients_dumps": dump_stats["clients_dumps"],
                        "client_steps": client_steps,
                        "step_kinds": step_kinds,
                        "probe_outsides": probe_outsides,
                        "outside": None,
                        "server_gone": True,
                        "server_gone_info": {
                            "step_index": step_idx,
                            "phase": "step",
                            "prefix": prefix,
                            "tmux": serialize_tmux_answer(tmux_ans, always_hex=True),
                        },
                        "mismatch": None,
                    }
                if tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b"":
                    tmux_ok += 1
                else:
                    tmux_error += 1
                    err_text = tmux_ans["stderr"].decode("utf-8", "replace").rstrip("\n")
                    if not err_text:
                        err_text = f"<empty stderr, exit {tmux_ans['exit']}>"
                    error_counts[err_text] = error_counts.get(err_text, 0) + 1
                readonly = is_readonly_step(
                    step_kind, payload, allow_chains=allow_chains,
                    has_active_hooks=bool(touched["active_hooks"]),
                )
                mark_reuse_started = False
                if mark_rule and not readonly:
                    subs = extract_step_subcmds(step_kind, payload, allow_chains=allow_chains)
                    for _, contents in files:
                        subs.extend(text_to_approx_subcmds(contents))
                    parsed = [(resolve_command_name(sub[0]), parse_cmd_args(sub)[0]) for sub in subs if sub]
                    commands = [name for name, _ in parsed]
                    if tmux_ans["exit"] == 0 and any(
                        name == "select-pane" and flags & {"m", "M"} and "l" not in flags
                        for name, flags in parsed
                    ):
                        mark_history = None
                    observe_mark_relink(server, state_view, mark_history, commands)
                    mark_reuse_started = active_mark_rule is None and bool(mark_history and mark_history["active"])
                if not tmux_only:
                    if pre_model_ans is not None:
                        model_ans = pre_model_ans
                    else:
                        model.set_notes(want_notes)
                        try:
                            if step_kind == "alert_activity":
                                model_ans = model.alert_activity(payload["pane_id"])
                            elif step_kind == "alert_bell":
                                act_ans = model.alert_activity(payload["pane_id"])
                                if act_ans.get("outside"):
                                    model_ans = act_ans
                                else:
                                    bell_ans = model.alert_bell(payload["pane_id"])
                                    if not bell_ans.get("outside"):
                                        merged_notes = {}
                                        for src in (act_ans.get("notes") or {}, bell_ans.get("notes") or {}):
                                            for k, v in src.items():
                                                merged_notes.setdefault(k, []).extend(v)
                                        bell_ans["notes"] = merged_notes
                                    model_ans = bell_ans
                            elif step_kind == "text":
                                model_ans = model.text(client_spec, payload)
                            elif step_kind == "disconnect":
                                model_ans = model.disconnect(int(client_spec))
                            elif step_kind == "attach":
                                cobj = server.clients[-1]
                                cid = model.add_client(cobj["name"], None, utf8=cobj["utf8"])
                                model.set_caller(cid, os.fsencode(cobj["cwd"]), os.fsencode(server.home))
                                model.set_caller_env(cid, cobj["env"])
                                clients_info.append({
                                    "id": cid,
                                    "name": cobj["name"].decode("utf-8", "replace"),
                                    "session": cobj["session"],
                                    "flags": cobj["flags"],
                                    "utf8": cobj["utf8"],
                                    "cwd": str(cobj["cwd"]),
                                    "env_extra": {},
                                    "size": None,
                                })
                                model_ans = model.run(cid, payload)
                            else:
                                model_ans = model.run(client_spec, payload)
                        except (OSError, RuntimeError, ValueError) as exc:
                            model_ans = {"protocol_error": str(exc)}
                            model.restart()
                        if not model_ans.get("protocol_error"):
                            model.set_notes(False)
                    if model_ans.get("outside"):
                        reason = model_ans.get("reason", "")
                        out_rec = {
                            "step_index": step_idx,
                            "phase": "step",
                            "reason": reason,
                            "client": client_spec,
                            **serialize_step_payload(step_kind, payload, files=files),
                            "prefix": prefix,
                        }
                        if reason == "invariant":
                            out_rec["model_state"] = fetch_model_state(model)
                        if spec.get("expected_outside"):
                            out_rec["tmux"] = serialize_tmux_answer(tmux_ans)
                        return {
                            "spec": spec,
                            "setup": setup_record,
                            "clients": clients_info,
                            "steps_total": steps_total,
                            "steps_compared": steps_compared,
                            "dumps_compared": dumps_compared,
                            "notes_compared": notes_compared,
                            "note_lines_compared": note_lines_compared,
                            "tmux_ok": tmux_ok,
                            "tmux_error": tmux_error,
                            "categories": categories,
                            "command_counts": command_counts,
                            "error_counts": error_counts,
                            "skipped_counts": skipped_counts,
                            "notes_skipped_counts": notes_skipped_counts,
                            "dump_omitted_counts": dump_omitted_counts,
                            "clients_dumps": dump_stats["clients_dumps"],
                            "client_steps": client_steps,
                            "step_kinds": step_kinds,
                            "probe_outsides": probe_outsides,
                            "outside": out_rec,
                            "server_gone": False,
                            "mismatch": None,
                        }
                    steps_compared += 1
                    compared_tmux, compared_model = tmux_ans, model_ans
                    if mark_reuse_started and subs and subs[-1] and not files and not touched["active_hooks"]:
                        compared_tmux, compared_model = omit_final_mark_reply(mark_rule, subs[-1], tmux_ans, model_ans)
                        if compared_tmux is not tmux_ans:
                            rid = mark_rule["id"]
                            dump_omitted_counts[rid] = dump_omitted_counts.get(rid, 0) + 1
                    key_input_match = True
                    if key_input_logs:
                        for pane, data in model_ans.get("sent", ()):
                            key_input_expected[pane] = key_input_expected.get(pane, b"") + data
                        captured_key_input = observe_key_input(server.workdir, key_input_logs, key_input_expected)
                        key_input_match = captured_key_input == key_input_expected
                    if not answers_match(compared_tmux, compared_model) or not key_input_match:
                        return {
                            "spec": spec,
                            "setup": setup_record,
                            "clients": clients_info,
                            "steps_total": steps_total,
                            "steps_compared": steps_compared,
                            "dumps_compared": dumps_compared,
                            "notes_compared": notes_compared,
                            "note_lines_compared": note_lines_compared,
                            "tmux_ok": tmux_ok,
                            "tmux_error": tmux_error,
                            "categories": categories,
                            "command_counts": command_counts,
                            "error_counts": error_counts,
                            "skipped_counts": skipped_counts,
                            "notes_skipped_counts": notes_skipped_counts,
                            "dump_omitted_counts": dump_omitted_counts,
                            "clients_dumps": dump_stats["clients_dumps"],
                            "client_steps": client_steps,
                            "step_kinds": step_kinds,
                            "probe_outsides": probe_outsides,
                            "outside": None,
                            "server_gone": False,
                            "mismatch": {
                                "phase": "step",
                                "step_index": step_idx,
                                "dump_name": None,
                                "prefix": prefix,
                                "client": client_spec,
                                **serialize_step_payload(step_kind, payload, files=files, always_hex=True),
                                "tmux": serialize_tmux_answer(tmux_ans, always_hex=True),
                                "model": serialize_model_answer(model_ans, always_hex=True),
                                **({"pane_input": {
                                    "tmux": {pane: data.hex() for pane, data in captured_key_input.items()},
                                    "model": {pane: data.hex() for pane, data in key_input_expected.items()},
                                }} if not key_input_match else {}),
                                "model_state": fetch_model_state(model),
                            },
                        }
                    if want_notes:
                        nhit = step_matches_skip_rules(
                            skip_rules,
                            client_spec,
                            step_kind,
                            payload,
                            state_view,
                            files=files,
                            allow_chains=allow_chains,
                            notes_only=True,
                        )
                        if nhit is not None:
                            notes_skipped_counts[nhit] = notes_skipped_counts.get(nhit, 0) + 1
                        else:
                            num_note_clients = max(num_before_clients, len(server.clients))
                            t_norm = normalize_notes_map(tmux_ans.get("notes") or {}, num_note_clients)
                            m_norm = normalize_notes_map(model_ans.get("notes") or {}, num_note_clients)
                            notes_compared += 1
                            note_lines_compared += sum(len(v) for v in t_norm.values())
                            if t_norm != m_norm:
                                return {
                                    "spec": spec,
                                    "setup": setup_record,
                                    "clients": clients_info,
                                    "steps_total": steps_total,
                                    "steps_compared": steps_compared,
                                    "dumps_compared": dumps_compared,
                                    "notes_compared": notes_compared,
                                    "note_lines_compared": note_lines_compared,
                                    "tmux_ok": tmux_ok,
                                    "tmux_error": tmux_error,
                                    "categories": categories,
                                    "command_counts": command_counts,
                                    "error_counts": error_counts,
                                    "skipped_counts": skipped_counts,
                                    "notes_skipped_counts": notes_skipped_counts,
                                    "dump_omitted_counts": dump_omitted_counts,
                                    "clients_dumps": dump_stats["clients_dumps"],
                                    "client_steps": client_steps,
                                    "step_kinds": step_kinds,
                                    "probe_outsides": probe_outsides,
                                    "outside": None,
                                    "server_gone": False,
                                    "mismatch": {
                                        "phase": "notes",
                                        "step_index": step_idx,
                                        "dump_name": "notes",
                                        "prefix": prefix,
                                        "client": client_spec,
                                        **serialize_step_payload(step_kind, payload, files=files, always_hex=True),
                                        "tmux": serialize_tmux_answer(tmux_ans, always_hex=True),
                                        "model": serialize_model_answer(model_ans, always_hex=True),
                                        "tmux_notes_norm": serialize_notes(
                                            normalize_notes_map(tmux_ans.get("notes") or {}, num_before_clients)
                                        ),
                                        "model_notes_norm": serialize_notes(
                                            normalize_notes_map(model_ans.get("notes") or {}, num_before_clients)
                                        ),
                                        "model_state": fetch_model_state(model),
                                    },
                                }
                if not readonly:
                    before = state_view
                    dump_res, state_view, n_dumps = dump_and_compare_state(
                        server,
                        model,
                        touched,
                        step_flags,
                        had_ctrl,
                        tmux_only,
                        coverage=coverage,
                        omit_vars=omit_vars,
                        skip_dumps=skip_dumps,
                        prev_buffers=state_view["buffers"] if state_view is not None else (),
                        skip_rules=skip_rules,
                        dump_omitted_counts=dump_omitted_counts,
                        dump_stats=dump_stats,
                        mark_reuse=bool(mark_history and mark_history["active"]),
                    )
                    dumps_compared += n_dumps
                    if dump_res["status"] != "ok":
                        return _finish_non_ok(
                            dump_res,
                            spec,
                            setup_record,
                            clients_info,
                            step_idx,
                            "dump",
                            prefix,
                            steps_total,
                            steps_compared,
                            dumps_compared,
                            notes_compared,
                            note_lines_compared,
                            tmux_ok,
                            tmux_error,
                            categories,
                            command_counts,
                            error_counts,
                            skipped_counts,
                            notes_skipped_counts,
                            client_steps,
                            step_kinds,
                            probe_outsides,
                            dump_omitted_counts,
                            dump_stats,
                        )
                    if state_view is not None:
                        if mark_rule:
                            mark_history = update_mark_link_history(before, state_view, mark_history, commands)
                        for wobj in state_view["windows"].values():
                            lv2 = wobj.get("layout_v2")
                            if lv2 and len(tracker["saved_layouts"]) < 8 and lv2 not in tracker["saved_layouts"]:
                                tracker["saved_layouts"].append(lv2)
                if format_omitted:
                    rid = active_mark_rule["id"]
                    dump_omitted_counts[rid] = dump_omitted_counts.get(rid, 0) + 1
            return {
                "spec": spec,
                "setup": setup_record,
                "clients": clients_info,
                "steps_total": steps_total,
                "steps_compared": steps_compared,
                "dumps_compared": dumps_compared,
                "notes_compared": notes_compared,
                "note_lines_compared": note_lines_compared,
                "tmux_ok": tmux_ok,
                "tmux_error": tmux_error,
                "categories": categories,
                "command_counts": command_counts,
                "error_counts": error_counts,
                "skipped_counts": skipped_counts,
                "notes_skipped_counts": notes_skipped_counts,
                "dump_omitted_counts": dump_omitted_counts,
                "clients_dumps": dump_stats["clients_dumps"],
                "client_steps": client_steps,
                "step_kinds": step_kinds,
                "probe_outsides": probe_outsides,
                "outside": None,
                "server_gone": False,
                "mismatch": None,
            }
        finally:
            server.stop()


def _finish_non_ok(
    dump_res,
    spec,
    setup_record,
    clients_info,
    step_idx,
    phase,
    prefix,
    steps_total,
    steps_compared,
    dumps_compared,
    notes_compared,
    note_lines_compared,
    tmux_ok,
    tmux_error,
    categories,
    command_counts,
    error_counts,
    skipped_counts,
    notes_skipped_counts,
    client_steps,
    step_kinds,
    probe_outsides,
    dump_omitted_counts=None,
    dump_stats=None,
):
    base = {
        "spec": spec,
        "setup": setup_record,
        "clients": clients_info,
        "steps_total": steps_total,
        "steps_compared": steps_compared,
        "dumps_compared": dumps_compared,
        "notes_compared": notes_compared,
        "note_lines_compared": note_lines_compared,
        "tmux_ok": tmux_ok,
        "tmux_error": tmux_error,
        "categories": categories,
        "command_counts": command_counts,
        "error_counts": error_counts,
        "skipped_counts": skipped_counts,
        "notes_skipped_counts": notes_skipped_counts,
        "dump_omitted_counts": dict(dump_omitted_counts or {}),
        "clients_dumps": int((dump_stats or {}).get("clients_dumps", 0)),
        "client_steps": client_steps,
        "step_kinds": step_kinds,
        "probe_outsides": probe_outsides,
        "outside": None,
        "server_gone": False,
        "mismatch": None,
    }
    if dump_res["status"] == "server_gone":
        base["server_gone"] = True
        base["server_gone_info"] = {
            "step_index": step_idx,
            "phase": phase,
            "dump_name": dump_res.get("dump_name"),
            "prefix": prefix,
            "tmux": serialize_tmux_answer(dump_res["tmux"], always_hex=True),
        }
        return base
    if dump_res["status"] == "outside":
        out_rec = {
            "step_index": step_idx,
            "phase": phase,
            "dump_name": dump_res.get("dump_name"),
            "reason": dump_res.get("reason", ""),
            "client": "-",
            **serialize_argv(dump_res["argv"]),
            "prefix": prefix,
        }
        if dump_res.get("model_state") is not None:
            out_rec["model_state"] = dump_res["model_state"]
        base["outside"] = out_rec
        return base
    base["mismatch"] = {
        "phase": phase,
        "step_index": step_idx,
        "dump_name": dump_res.get("dump_name"),
        "prefix": prefix,
        "client": "-",
        **serialize_argv(dump_res["argv"], always_hex=True),
        "tmux": serialize_tmux_answer(dump_res["tmux"], always_hex=True),
        "model": serialize_model_answer(dump_res["model"], always_hex=True),
        "model_state": dump_res.get("model_state"),
    }
    return base


def run_worker(job):
    (
        tmux_bin,
        model_exe,
        tmux_only,
        chunk,
        all_forms,
        coverage,
        allow_chains,
        skip_rules,
        omit_vars,
        skip_dumps,
        check_notes,
    ) = job
    model = None if tmux_only else ServerModel(model_exe)
    records = []
    try:
        for spec in chunk:
            rec = run_sequence(
                tmux_bin,
                model,
                tmux_only,
                spec,
                all_forms,
                coverage=coverage,
                allow_chains=allow_chains,
                skip_rules=skip_rules,
                omit_vars=omit_vars,
                skip_dumps=skip_dumps,
                check_notes=check_notes,
            )
            records.append(rec)
    finally:
        if model is not None:
            model.close()
    return records


def execute_sequences(
    specs,
    tmux_bin,
    model_exe,
    tmux_only,
    jobs,
    all_forms,
    coverage=None,
    allow_chains=True,
    skip_rules=(),
    omit_vars=(),
    skip_dumps=frozenset(),
    check_notes=True,
):
    if not specs:
        return []
    workers = max(1, min(jobs, len(specs)))
    chunks = [specs[i::workers] for i in range(workers)]
    all_records = []
    if workers == 1:
        all_records = run_worker((
            tmux_bin,
            model_exe,
            tmux_only,
            chunks[0],
            all_forms,
            coverage,
            allow_chains,
            skip_rules,
            omit_vars,
            skip_dumps,
            check_notes,
        ))
    else:
        with concurrent.futures.ProcessPoolExecutor(workers) as pool:
            work = [
                (
                    tmux_bin,
                    model_exe,
                    tmux_only,
                    chunk,
                    all_forms,
                    coverage,
                    allow_chains,
                    skip_rules,
                    omit_vars,
                    skip_dumps,
                    check_notes,
                )
                for chunk in chunks
            ]
            for part in pool.map(run_worker, work):
                all_records.extend(part)
    all_records.sort(key=lambda rec: rec["spec"]["index"])
    return all_records


def merge_counts(dst, src):
    for k, v in src.items():
        dst[k] = dst.get(k, 0) + v


def summarize_and_write(mode, records, out_path, meta, tmux_only):
    n_seq = len(records)
    steps_total = 0
    steps_compared = 0
    dumps_compared = 0
    notes_compared = 0
    note_lines_compared = 0
    tmux_ok = 0
    tmux_error = 0
    categories = {}
    command_counts = {}
    error_counts = {}
    skipped_counts = {}
    notes_skipped_counts = {}
    dump_omitted_counts = {}
    clients_dumps_total = 0
    outside_by_reason = {}
    probe_outside_total = 0
    candidate_outside_total = 0
    seq_outside_total = 0
    client_steps = {"cli": 0, "ctrl": 0}
    step_kinds = {"argv": 0, "text": 0}
    mismatches = []
    outside_list = []
    invariants = []
    server_gone = []
    for rec in records:
        spec = rec["spec"]
        steps_total += rec["steps_total"]
        steps_compared += rec["steps_compared"]
        dumps_compared += rec["dumps_compared"]
        notes_compared += rec.get("notes_compared", 0)
        note_lines_compared += rec.get("note_lines_compared", 0)
        tmux_ok += rec["tmux_ok"]
        tmux_error += rec["tmux_error"]
        merge_counts(categories, rec["categories"])
        merge_counts(command_counts, rec["command_counts"])
        merge_counts(error_counts, rec["error_counts"])
        merge_counts(skipped_counts, rec.get("skipped_counts", {}))
        merge_counts(notes_skipped_counts, rec.get("notes_skipped_counts", {}))
        merge_counts(dump_omitted_counts, rec.get("dump_omitted_counts", {}))
        clients_dumps_total += rec.get("clients_dumps", 0)
        merge_counts(client_steps, rec["client_steps"])
        merge_counts(step_kinds, rec.get("step_kinds", {}))
        seq_meta = {
            "index": spec["index"],
            "setup": rec["setup"],
            "clients": rec["clients"],
        }
        if "seed" in spec:
            seq_meta["seed"] = spec["seed"]
        if "source" in spec:
            seq_meta["source"] = spec["source"]
        if rec["server_gone"]:
            server_gone.append({**seq_meta, **rec["server_gone_info"]})
        for po in rec.get("probe_outsides", ()):
            if po["phase"] == "candidate":
                candidate_outside_total += 1
            else:
                probe_outside_total += 1
            reason = po.get("reason", "") or "<empty>"
            outside_by_reason[reason] = outside_by_reason.get(reason, 0) + 1
        if rec["outside"] is not None:
            seq_outside_total += 1
            oitem = {**seq_meta, **rec["outside"]}
            outside_list.append(oitem)
            reason = oitem.get("reason", "") or "<empty>"
            outside_by_reason[reason] = outside_by_reason.get(reason, 0) + 1
            if reason == "invariant":
                invariants.append(oitem)
        if rec["mismatch"] is not None:
            mismatches.append({**seq_meta, **rec["mismatch"]})
        elif spec.get("expected_outside") and not tmux_only:
            expected = spec["expected_outside"]
            phase = expected.get("phase", "step")
            actual = rec["outside"] or {}
            tmux_stdout = actual.get("tmux", {}).get("stdout", {}).get("text")
            tmux_stderr = actual.get("tmux", {}).get("stderr", {}).get("text")
            tmux_exit = actual.get("tmux", {}).get("exit")
            expected_ok = expected["step_index"] + (0 if "tmux_stderr" in expected else 1)
            if (actual.get("phase") != phase
                    or actual.get("dump_name") != expected.get("dump_name")
                    or actual.get("reason") != expected["reason"]
                    or actual.get("step_index") != expected["step_index"]
                    or tmux_stdout != expected.get("tmux_stdout")
                    or ("tmux_stderr" in expected and tmux_stderr != expected["tmux_stderr"])
                    or ("tmux_exit" in expected and tmux_exit != expected["tmux_exit"])
                    or rec["steps_compared"] != expected["step_index"] + (phase == "dump")
                    or rec["tmux_ok"] != expected_ok):
                mismatches.append({**seq_meta, "phase": "required outside", "expected": expected,
                                   "outside": rec["outside"], "compared_steps": rec["steps_compared"]})
        elif spec.get("require_comparison") and not tmux_only and rec["steps_compared"] != len(spec["steps"]):
            outside = rec["outside"] or {}
            last_step_outside = (
                spec["mode"] == "replay" and spec.get("surface") == "wide"
                and outside.get("step_index") == rec["steps_compared"] == len(spec["steps"]) - 1
            )
            if not last_step_outside:
                mismatches.append({**seq_meta, "phase": "required comparison", "outside": rec["outside"],
                                   "expected_steps": len(spec["steps"]), "compared_steps": rec["steps_compared"]})

    avg_len = (steps_compared / n_seq) if n_seq else 0.0
    total_outside = candidate_outside_total + probe_outside_total + seq_outside_total
    sorted_reasons = dict(sorted(outside_by_reason.items(), key=lambda kv: (-kv[1], kv[0])))
    payload = {
        "mode": mode,
        "tmux_only": tmux_only,
        **meta,
        "sequences": n_seq,
        "steps_total": steps_total,
        "steps_compared": steps_compared,
        "avg_steps_compared": round(avg_len, 2),
        "dumps_compared": dumps_compared,
        "notes_compared": notes_compared,
        "note_lines_compared": note_lines_compared,
        "tmux_ok": tmux_ok,
        "tmux_error": tmux_error,
        "mismatched": len(mismatches),
        "outside_count": total_outside,
        "outside_sequence_ends": seq_outside_total,
        "outside_edge_probes": probe_outside_total,
        "outside_candidates": candidate_outside_total,
        "outside_by_reason": sorted_reasons,
        "invariant_count": len(invariants),
        "server_gone_count": len(server_gone),
        "skipped_known_total": sum(skipped_counts.values()),
        "skipped_known_by_rule": dict(sorted(skipped_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "notes_skipped_total": sum(notes_skipped_counts.values()),
        "notes_skipped_by_rule": dict(sorted(notes_skipped_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "clients_dumps_total": clients_dumps_total,
        "dump_omitted_total": sum(dump_omitted_counts.values()),
        "dump_omitted_by_rule": dict(sorted(dump_omitted_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "client_steps": client_steps,
        "step_kinds": step_kinds,
        "categories": dict(sorted(categories.items(), key=lambda kv: (-kv[1], kv[0]))),
        "command_counts": dict(sorted(command_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "error_counts": dict(sorted(error_counts.items(), key=lambda kv: (-kv[1], kv[0]))),
        "dump_formats": {
            "meta": META_FMT,
            "sessions": SESS_DUMP_FMT,
            "windows": WIN_DUMP_FMT,
            "panes": PANE_DUMP_FMT,
            "buffers": BUF_DUMP_FMT,
            "keys": KEY_DUMP_FMT,
            "clients": CLIENT_DUMP_FMT,
            "options": OPT_FMT_SUFFIX,
            "env_loop": ENV_LOOP,
        },
        "mismatches": mismatches,
        "invariants": invariants,
        "outside": outside_list,
        "server_gone": server_gone,
    }
    out_path.write_text(json.dumps(payload, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    if tmux_only:
        print(
            f"{mode}: {n_seq} sequences, {tmux_ok} accepted, {tmux_error} refused, "
            f"{len(server_gone)} ended the tmux server (tmux-only)"
        )
    else:
        reason_txt = ""
        if sorted_reasons:
            reason_txt = " (" + ", ".join(f"{r}: {c}" for r, c in sorted_reasons.items()) + ")"
        print(
            f"{mode}: {n_seq} sequences, {steps_compared} steps compared (avg {avg_len:.2f}), "
            f"{note_lines_compared} note lines compared ({notes_compared} steps), {len(mismatches)} mismatched, "
            f"{total_outside} outside{reason_txt}, {len(invariants)} invariant, "
            f"{len(server_gone)} ended the tmux server"
        )
    return bool(mismatches) or bool(invariants)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("--model", default=str(REPO / ".lake/build/bin/tmuxspec-server"))
    parser.add_argument("--tmux-only", action="store_true")
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--steps", type=int, default=60)
    parser.add_argument("--corpus", nargs="?", const="", default=None)
    parser.add_argument("--replay", metavar="FILE", help="compare recorded sequences from JSON or JSON.gz")
    parser.add_argument("--index", type=int, help="compare only this sequence from --replay")
    parser.add_argument("--all-forms", action="store_true")
    parser.add_argument("--prefer-covered", action="store_true",
                        help="resample unsupported random candidates using the current model state")
    parser.add_argument("--surface", choices=("default", "wide"), default="default")
    parser.add_argument("--chains", dest="chains", action="store_true", default=True)
    parser.add_argument("--no-chains", dest="chains", action="store_false")
    parser.add_argument("--no-notes", dest="check_notes", action="store_false", default=True)
    parser.add_argument("--skip-known", default=None)
    parser.add_argument("--jobs", type=int, default=min(3, os.cpu_count() or 1))
    parser.add_argument("--out", default=str(REPO / "compat/results"))
    args = parser.parse_args()

    if args.replay and (args.random or args.corpus is not None):
        parser.error("--replay cannot be combined with --random or --corpus")
    if args.index is not None and not args.replay:
        parser.error("--index requires --replay")
    if not args.random and args.corpus is None and not args.replay:
        parser.error("specify --random N, --corpus, or --replay FILE")
    if args.replay:
        try:
            replay_specs = load_replay_sequences(args.replay, args.index)
        except (OSError, KeyError, TypeError, ValueError) as exc:
            parser.error(f"invalid replay file {args.replay}: {exc}")
    if args.prefer_covered and (not args.random or args.tmux_only):
        parser.error("--prefer-covered requires --random and the model")
    args.tmux, reference = check_reference(args.tmux)
    coverage = None
    if not args.tmux_only:
        if not Path(args.model).is_file():
            sys.exit(f"model executable not found: {args.model}")
        coverage = query_coverage(args.model)

    skip_rules = load_skip_known(args.skip_known)
    omit_vars = collect_omit_dump_vars(skip_rules)
    skip_dumps = collect_skip_dumps(skip_rules)

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    failed = False

    if args.replay:
        records = execute_sequences(
            replay_specs, args.tmux, args.model, args.tmux_only, args.jobs, args.all_forms,
            coverage=coverage, allow_chains=args.chains, skip_rules=skip_rules,
            omit_vars=omit_vars, skip_dumps=skip_dumps, check_notes=args.check_notes,
        )
        failed = summarize_and_write(
            "replay", records, out_dir / "server-replay.json",
            {**reference, "replay": args.replay, "index": args.index,
             "chains": args.chains, "check_notes": args.check_notes, "skip_known": args.skip_known},
            args.tmux_only,
        )

    if args.random:
        specs = [
            {
                "index": idx,
                "mode": "random",
                "surface": args.surface,
                "prefer_covered": args.prefer_covered,
                "seed": ((args.seed * 0x9E3779B97F4A7C15 + idx) & 0x7FFFFFFFFFFFFFFF),
                "steps_limit": args.steps,
            }
            for idx in range(args.random)
        ]
        records = execute_sequences(
            specs,
            args.tmux,
            args.model,
            args.tmux_only,
            args.jobs,
            args.all_forms,
            coverage=coverage,
            allow_chains=args.chains,
            skip_rules=skip_rules,
            omit_vars=omit_vars,
            skip_dumps=skip_dumps,
            check_notes=args.check_notes,
        )
        bad = summarize_and_write(
            "random",
            records,
            out_dir / "server-random.json",
            {
                **reference,
                "seeds": [args.seed],
                "seed": args.seed,
                "steps_limit": args.steps,
                "surface": args.surface,
                "prefer_covered": args.prefer_covered,
                "all_forms": args.all_forms,
                "chains": args.chains,
                "check_notes": args.check_notes,
                "skip_known": args.skip_known,
            },
            args.tmux_only,
        )
        failed = failed or bad

    if args.corpus is not None:
        specs, scenarios_dir = load_corpus_sequences(args.corpus, allow_chains=args.chains, coverage=coverage)
        records = execute_sequences(
            specs,
            args.tmux,
            args.model,
            args.tmux_only,
            args.jobs,
            args.all_forms,
            coverage=coverage,
            allow_chains=args.chains,
            skip_rules=skip_rules,
            omit_vars=omit_vars,
            skip_dumps=skip_dumps,
            check_notes=args.check_notes,
        )
        bad = summarize_and_write(
            "corpus",
            records,
            out_dir / "server-corpus.json",
            {
                **reference,
                "seeds": [],
                "scenarios_dir": str(scenarios_dir),
                "chains": args.chains,
                "check_notes": args.check_notes,
                "skip_known": args.skip_known,
            },
            args.tmux_only,
        )
        failed = failed or bad

    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
