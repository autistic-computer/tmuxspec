#!/usr/bin/env python3
import argparse
import concurrent.futures
import json
import os
import pwd
import random
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from reference import check_reference

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
DEFAULT_OUTSIDE_FILE = HERE / "options_outside.json"
UINT_MAX = 4294967295
INT_MAX = 2147483647
TARGET_FMT = (
    b"#{session_id}|#{window_id}|#{pane_id}"
    b"|#{session_format}|#{window_format}|#{pane_format}"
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

CHOICE_LISTS = {
    "mode_keys": ("emacs", "vi"),
    "clock_mode_style": ("12", "24", "12-with-seconds", "24-with-seconds"),
    "status": ("off", "on", "2", "3", "4", "5"),
    "message_line": ("0", "1", "2", "3", "4"),
    "status_keys": ("emacs", "vi"),
    "status_justify": ("left", "centre", "right", "absolute-centre"),
    "status_position": ("top", "bottom"),
    "bell_action": ("none", "any", "current", "other"),
    "visual_bell": ("off", "on", "both"),
    "cursor_style": (
        "default",
        "blinking-block",
        "block",
        "blinking-underline",
        "underline",
        "blinking-bar",
        "bar",
    ),
    "pane_scrollbars": ("off", "modal", "on", "auto-hide"),
    "pane_scrollbars_position": ("right", "left"),
    "pane_status": ("off", "top", "bottom", "top-floating", "bottom-floating"),
    "pane_border_indicators": ("off", "colour", "arrows", "both"),
    "pane_border_lines": ("single", "double", "heavy", "simple", "number", "spaces", "none"),
    "popup_border_lines": ("single", "double", "heavy", "simple", "rounded", "padded", "none"),
    "set_clipboard": ("off", "external", "on"),
    "get_clipboard": ("off", "buffer", "request", "both"),
    "window_size": ("largest", "smallest", "manual", "latest"),
    "remain_on_exit": ("off", "on", "failed", "key", "failed-key"),
    "destroy_unattached": ("off", "on", "keep-last", "keep-group"),
    "detach_on_destroy": ("off", "on", "no-detached", "previous", "next"),
    "extended_keys": ("off", "on", "always"),
    "extended_keys_format": ("csi-u", "xterm"),
    "allow_passthrough": ("off", "on", "all"),
    "theme": ("detect", "terminal", "light", "dark"),
    "copy_mode_line_numbers": ("off", "default", "absolute", "relative", "hybrid"),
}

OPTIONS_TABLE = (
    ("backspace", "KEY", "SERVER", "", None, None, None, None, None),
    ("buffer-limit", "NUMBER", "SERVER", "", 1, 2147483647, None, None, None),
    ("clear-on-attach", "FLAG", "SERVER", "", None, None, None, None, None),
    ("command-alias", "STRING", "SERVER", "IS_ARRAY", None, None, None, ",", None),
    ("codepoint-widths", "STRING", "SERVER", "IS_ARRAY", None, None, None, ",", None),
    ("copy-command", "STRING", "SERVER", "", None, None, None, None, None),
    ("cursor-colour", "STRING", "WINDOW|PANE", "IS_COLOUR", None, None, None, None, None),
    ("cursor-style", "CHOICE", "WINDOW|PANE", "", None, None, "cursor_style", None, None),
    ("default-client-command", "COMMAND", "SERVER", "", None, None, None, None, None),
    ("default-terminal", "STRING", "SERVER", "", None, None, None, None, None),
    ("editor", "STRING", "SERVER", "", None, None, None, None, None),
    ("escape-time", "NUMBER", "SERVER", "", 0, 2147483647, None, None, None),
    ("exit-empty", "FLAG", "SERVER", "", None, None, None, None, None),
    ("exit-unattached", "FLAG", "SERVER", "", None, None, None, None, None),
    ("extended-keys", "CHOICE", "SERVER", "", None, None, "extended_keys", None, None),
    ("extended-keys-format", "CHOICE", "SERVER", "", None, None, "extended_keys_format", None, None),
    ("focus-events", "FLAG", "SERVER", "", None, None, None, None, None),
    ("get-clipboard", "CHOICE", "SERVER", "", None, None, "get_clipboard", None, None),
    ("history-file", "STRING", "SERVER", "", None, None, None, None, None),
    ("input-buffer-size", "NUMBER", "SERVER", "", 1048576, 4294967295, None, None, None),
    ("menu-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("menu-selected-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("menu-border-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("menu-border-lines", "CHOICE", "WINDOW", "", None, None, "popup_border_lines", None, None),
    ("message-limit", "NUMBER", "SERVER", "", 0, 2147483647, None, None, None),
    ("prefix-timeout", "NUMBER", "SERVER", "", 0, 2147483647, None, None, None),
    ("prompt-history-limit", "NUMBER", "SERVER", "", 0, 2147483647, None, None, None),
    ("set-clipboard", "CHOICE", "SERVER", "", None, None, "set_clipboard", None, None),
    ("terminal-overrides", "STRING", "SERVER", "IS_ARRAY", None, None, None, ",", None),
    ("terminal-features", "STRING", "SERVER", "IS_ARRAY", None, None, None, ",", None),
    ("theme", "CHOICE", "SERVER", "", None, None, "theme", None, None),
    ("dark-theme-black", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("dark-theme-white", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("dark-theme-light-grey", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("dark-theme-dark-grey", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("dark-theme-green", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("dark-theme-yellow", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("dark-theme-red", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("dark-theme-blue", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("dark-theme-cyan", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("dark-theme-magenta", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-black", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-white", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-light-grey", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-dark-grey", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-green", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-yellow", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-red", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-blue", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-cyan", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("light-theme-magenta", "STRING", "SERVER", "IS_COLOUR", None, None, None, None, None),
    ("user-keys", "STRING", "SERVER", "IS_ARRAY", None, None, None, ",", None),
    ("variation-selector-always-wide", "FLAG", "SERVER", "", None, None, None, None, None),
    ("activity-action", "CHOICE", "SESSION", "", None, None, "bell_action", None, None),
    ("assume-paste-time", "NUMBER", "SESSION", "", 0, 2147483647, None, None, None),
    ("base-index", "NUMBER", "SESSION", "", 0, 2147483647, None, None, None),
    ("bell-action", "CHOICE", "SESSION", "", None, None, "bell_action", None, None),
    ("default-command", "STRING", "SESSION", "", None, None, None, None, None),
    ("default-shell", "STRING", "SESSION", "", None, None, None, None, None),
    ("default-size", "STRING", "SESSION", "", None, None, None, None, "[0-9]*x[0-9]*"),
    ("destroy-unattached", "CHOICE", "SESSION", "", None, None, "destroy_unattached", None, None),
    ("detach-on-destroy", "CHOICE", "SESSION", "", None, None, "detach_on_destroy", None, None),
    ("display-time", "NUMBER", "SESSION", "", 0, 2147483647, None, None, None),
    ("focus-follows-mouse", "FLAG", "SESSION", "", None, None, None, None, None),
    ("history-limit", "NUMBER", "SESSION", "", 0, 2147483647, None, None, None),
    ("initial-repeat-time", "NUMBER", "SESSION", "", 0, 2000000, None, None, None),
    ("key-table", "STRING", "SESSION", "", None, None, None, None, None),
    ("lock-after-time", "NUMBER", "SESSION", "", 0, 2147483647, None, None, None),
    ("lock-command", "STRING", "SESSION", "", None, None, None, None, None),
    ("message-command-style", "STRING", "SESSION", "IS_STYLE", None, None, None, ",", None),
    ("message-format", "STRING", "SESSION", "", None, None, None, None, None),
    ("message-line", "CHOICE", "SESSION", "", None, None, "message_line", None, None),
    ("message-style", "STRING", "SESSION", "IS_STYLE", None, None, None, ",", None),
    ("mouse", "FLAG", "SESSION", "", None, None, None, None, None),
    ("prefix", "KEY", "SESSION", "", None, None, None, None, None),
    ("prefix2", "KEY", "SESSION", "", None, None, None, None, None),
    ("renumber-windows", "FLAG", "SESSION", "", None, None, None, None, None),
    ("repeat-time", "NUMBER", "SESSION", "", 0, 2000000, None, None, None),
    ("set-titles", "FLAG", "SESSION", "", None, None, None, None, None),
    ("set-titles-string", "STRING", "SESSION", "", None, None, None, None, None),
    ("silence-action", "CHOICE", "SESSION", "", None, None, "bell_action", None, None),
    ("status", "CHOICE", "SESSION", "", None, None, "status", None, None),
    ("status-bg", "COLOUR", "SESSION", "", None, None, None, None, None),
    ("status-fg", "COLOUR", "SESSION", "", None, None, None, None, None),
    ("status-format", "STRING", "SESSION", "IS_ARRAY", None, None, None, None, None),
    ("status-interval", "NUMBER", "SESSION", "", 0, 2147483647, None, None, None),
    ("status-justify", "CHOICE", "SESSION", "", None, None, "status_justify", None, None),
    ("status-keys", "CHOICE", "SESSION", "", None, None, "status_keys", None, None),
    ("status-left", "STRING", "SESSION", "", None, None, None, None, None),
    ("status-left-length", "NUMBER", "SESSION", "", 0, 32767, None, None, None),
    ("status-left-style", "STRING", "SESSION", "IS_STYLE", None, None, None, ",", None),
    ("status-position", "CHOICE", "SESSION", "", None, None, "status_position", None, None),
    ("status-right", "STRING", "SESSION", "", None, None, None, None, None),
    ("status-right-length", "NUMBER", "SESSION", "", 0, 32767, None, None, None),
    ("status-right-style", "STRING", "SESSION", "IS_STYLE", None, None, None, ",", None),
    ("status-style", "STRING", "SESSION", "IS_STYLE", None, None, None, ",", None),
    ("pane-status-current-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("pane-status-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("prompt-cursor-colour", "STRING", "SESSION", "IS_COLOUR", None, None, None, None, None),
    ("prompt-command-cursor-colour", "STRING", "SESSION", "IS_COLOUR", None, None, None, None, None),
    ("prompt-cursor-style", "CHOICE", "SESSION", "", None, None, "cursor_style", None, None),
    ("prompt-command-cursor-style", "CHOICE", "SESSION", "", None, None, "cursor_style", None, None),
    ("session-status-current-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("session-status-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("update-environment", "STRING", "SESSION", "IS_ARRAY", None, None, None, None, None),
    ("visual-activity", "CHOICE", "SESSION", "", None, None, "visual_bell", None, None),
    ("visual-bell", "CHOICE", "SESSION", "", None, None, "visual_bell", None, None),
    ("visual-silence", "CHOICE", "SESSION", "", None, None, "visual_bell", None, None),
    ("word-separators", "STRING", "SESSION", "", None, None, None, None, None),
    ("aggressive-resize", "FLAG", "WINDOW", "", None, None, None, None, None),
    ("allow-passthrough", "CHOICE", "WINDOW|PANE", "", None, None, "allow_passthrough", None, None),
    ("allow-rename", "FLAG", "WINDOW|PANE", "", None, None, None, None, None),
    ("allow-set-title", "FLAG", "WINDOW|PANE", "", None, None, None, None, None),
    ("alternate-screen", "FLAG", "WINDOW|PANE", "", None, None, None, None, None),
    ("automatic-rename", "FLAG", "WINDOW", "", None, None, None, None, None),
    ("automatic-rename-format", "STRING", "WINDOW", "", None, None, None, None, None),
    ("clock-mode-colour", "STRING", "WINDOW", "IS_COLOUR", None, None, None, None, None),
    ("clock-mode-style", "CHOICE", "WINDOW", "", None, None, "clock_mode_style", None, None),
    ("display-panes-active-colour", "STRING", "WINDOW", "IS_COLOUR", None, None, None, None, None),
    ("display-panes-border-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("display-panes-colour", "STRING", "WINDOW", "IS_COLOUR", None, None, None, None, None),
    ("display-panes-format", "STRING", "WINDOW", "", None, None, None, None, None),
    ("display-panes-time", "NUMBER", "WINDOW", "", 1, 2147483647, None, None, None),
    ("copy-mode-match-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("copy-mode-current-match-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("copy-mode-mark-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("copy-mode-position-format", "STRING", "WINDOW|PANE", "", None, None, None, None, None),
    ("copy-mode-position-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("copy-mode-selection-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("copy-mode-current-line-number-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("copy-mode-current-line-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("copy-mode-line-number-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("copy-mode-line-numbers", "CHOICE", "WINDOW", "", None, None, "copy_mode_line_numbers", None, None),
    ("fill-character", "STRING", "WINDOW", "", None, None, None, None, None),
    ("main-pane-height", "STRING", "WINDOW", "", None, None, None, None, None),
    ("main-pane-width", "STRING", "WINDOW", "", None, None, None, None, None),
    ("mode-keys", "CHOICE", "WINDOW", "", None, None, "mode_keys", None, None),
    ("mode-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("monitor-activity", "FLAG", "WINDOW", "", None, None, None, None, None),
    ("monitor-bell", "FLAG", "WINDOW", "", None, None, None, None, None),
    ("monitor-silence", "NUMBER", "WINDOW", "", 0, 2147483647, None, None, None),
    ("other-pane-height", "STRING", "WINDOW", "", None, None, None, None, None),
    ("other-pane-width", "STRING", "WINDOW", "", None, None, None, None, None),
    ("pane-active-border-style", "STRING", "WINDOW|PANE", "IS_STYLE", None, None, None, ",", None),
    ("pane-base-index", "NUMBER", "WINDOW", "", 0, 65535, None, None, None),
    ("pane-border-format", "STRING", "WINDOW|PANE", "", None, None, None, None, None),
    ("pane-border-indicators", "CHOICE", "WINDOW", "", None, None, "pane_border_indicators", None, None),
    ("pane-border-lines", "CHOICE", "WINDOW|PANE", "", None, None, "pane_border_lines", None, None),
    ("pane-border-status", "CHOICE", "WINDOW|PANE", "", None, None, "pane_status", None, None),
    ("pane-border-style", "STRING", "WINDOW|PANE", "IS_STYLE", None, None, None, ",", None),
    ("pane-colours", "COLOUR", "WINDOW|PANE", "IS_ARRAY", None, None, None, None, None),
    ("pane-scrollbars", "CHOICE", "WINDOW", "", None, None, "pane_scrollbars", None, None),
    ("pane-scrollbars-timeout", "NUMBER", "WINDOW", "", 0, 2147483647, None, None, None),
    ("pane-scrollbars-style", "STRING", "WINDOW|PANE", "IS_STYLE", None, None, None, ",", None),
    ("pane-scrollbars-position", "CHOICE", "WINDOW", "", None, None, "pane_scrollbars_position", None, None),
    ("popup-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("popup-border-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("popup-border-lines", "CHOICE", "WINDOW", "", None, None, "popup_border_lines", None, None),
    ("remain-on-exit", "CHOICE", "WINDOW|PANE", "", None, None, "remain_on_exit", None, None),
    ("remain-on-exit-format", "STRING", "WINDOW|PANE", "", None, None, None, None, None),
    ("scroll-on-clear", "FLAG", "WINDOW|PANE", "", None, None, None, None, None),
    ("switch-mode-match-style", "STRING", "WINDOW|PANE", "IS_STYLE", None, None, None, ",", None),
    ("synchronize-panes", "FLAG", "WINDOW|PANE", "", None, None, None, None, None),
    ("tiled-layout-max-columns", "NUMBER", "WINDOW", "", 0, 65535, None, None, None),
    ("tree-mode-border-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("tree-mode-preview-format", "STRING", "WINDOW|PANE", "", None, None, None, None, None),
    ("tree-mode-preview-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("tree-mode-selection-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("window-active-style", "STRING", "WINDOW|PANE", "IS_STYLE", None, None, None, ",", None),
    ("window-pane-current-status-format", "STRING", "WINDOW", "", None, None, None, None, None),
    ("window-pane-status-format", "STRING", "WINDOW", "", None, None, None, None, None),
    ("window-size", "CHOICE", "WINDOW", "", None, None, "window_size", None, None),
    ("window-style", "STRING", "WINDOW|PANE", "IS_STYLE", None, None, None, ",", None),
    ("window-status-activity-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("window-status-bell-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("window-status-current-format", "STRING", "WINDOW", "", None, None, None, None, None),
    ("window-status-current-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("window-status-format", "STRING", "WINDOW", "", None, None, None, None, None),
    ("window-status-last-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("window-status-separator", "STRING", "WINDOW", "", None, None, None, None, None),
    ("window-status-style", "STRING", "WINDOW", "IS_STYLE", None, None, None, ",", None),
    ("wrap-search", "FLAG", "WINDOW", "", None, None, None, None, None),
    ("xterm-keys", "FLAG", "WINDOW", "", None, None, None, None, None),
    ("after-bind-key", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-capture-pane", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-copy-mode", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-display-message", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-display-panes", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-kill-pane", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-list-buffers", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-list-clients", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-list-keys", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-list-panes", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-list-sessions", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-list-windows", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-load-buffer", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-lock-server", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-new-session", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-new-window", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-paste-buffer", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-pipe-pane", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-refresh-client", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-rename-session", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-rename-window", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-resize-pane", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-resize-window", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-save-buffer", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-select-layout", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-select-pane", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-select-window", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-send-keys", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-set-buffer", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-set-environment", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-set-hook", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-set-option", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-show-environment", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-show-messages", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-show-options", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-split-window", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-swap-window", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("after-unbind-key", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("alert-activity", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("alert-bell", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("alert-silence", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-active", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-attached", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-created", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-closed", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-detached", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-focus-in", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-focus-out", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-resized", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-session-changed", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-light-theme", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("client-dark-theme", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("command-error", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("marked-pane-changed", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-activity", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-bell", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-command-finished", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-command-started", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-created", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-died", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-exited", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-focus-in", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-focus-out", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-mode-changed", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-mode-entered", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-mode-exited", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-moved", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-prompt-closed", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-prompt-opened", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-resized", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-set-clipboard", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-shell-prompt", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("pane-title-changed", "COMMAND", "WINDOW|PANE", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("session-closed", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("session-created", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("session-added-to-group", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("session-renamed", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("session-removed-from-group", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("session-window-changed", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-created", "COMMAND", "WINDOW", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-closed", "COMMAND", "WINDOW", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-layout-changed", "COMMAND", "WINDOW", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-linked", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-pane-changed", "COMMAND", "WINDOW", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-renamed", "COMMAND", "WINDOW", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-resized", "COMMAND", "WINDOW", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-unzoomed", "COMMAND", "WINDOW", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-zoomed", "COMMAND", "WINDOW", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
    ("window-unlinked", "COMMAND", "SESSION", "IS_ARRAY|IS_HOOK", None, None, None, "", None),
)

OTHER_NAMES = (
    ("display-panes-color", "display-panes-colour"),
    ("display-panes-active-color", "display-panes-active-colour"),
    ("clock-mode-color", "clock-mode-colour"),
    ("cursor-color", "cursor-colour"),
    ("prompt-cursor-color", "prompt-cursor-colour"),
    ("prompt-command-cursor-color", "prompt-command-cursor-colour"),
    ("pane-colors", "pane-colours"),
)
OTHER_NAMES_MAP = dict(OTHER_NAMES)
OTHER_NAMES_BY_CANON = {canon: old for old, canon in OTHER_NAMES}

UNSAFE_SET_OPTIONS = frozenset(
    (
        "exit-empty",
        "exit-unattached",
        "destroy-unattached",
        "history-file",
        "default-command",
        "after-set-option",
        "after-show-options",
        "after-display-message",
        "after-set-hook",
        "command-error",
        "after-list-buffers",
        "after-list-clients",
        "after-list-keys",
        "after-list-panes",
        "after-list-sessions",
        "after-list-windows",
        "after-show-environment",
        "after-show-messages",
        "window-renamed",
        "window-resized",
        "window-layout-changed",
        "pane-resized",
        "alert-silence",
    )
)

ARMED_HOOK_NAMES = frozenset(
    (
        "after-set-option",
        "after-set-hook",
        "after-show-options",
        "after-show-hooks",
        "command-error",
        "pane-resized",
        "window-layout-changed",
        "window-resized",
        "window-renamed",
        "alert-activity",
        "alert-bell",
        "alert-silence",
    )
)

OPTION_BY_NAME = {row[0]: row for row in OPTIONS_TABLE}
ARMED_HOOKS = tuple(row for row in OPTIONS_TABLE if row[0] in ARMED_HOOK_NAMES)
SAFE_OPTIONS = tuple(row for row in OPTIONS_TABLE if row[0] not in UNSAFE_SET_OPTIONS)
SAFE_SCALARS = tuple(row for row in SAFE_OPTIONS if "IS_ARRAY" not in row[3])
SAFE_NON_HOOK_ARRAYS = tuple(
    row for row in SAFE_OPTIONS if "IS_ARRAY" in row[3] and "IS_HOOK" not in row[3]
)
SAFE_HOOKS = tuple(
    row for row in SAFE_OPTIONS if "IS_HOOK" in row[3] and row[0] not in ARMED_HOOK_NAMES
)
SAFE_WIN_PANE_OPTIONS = tuple(row for row in SAFE_OPTIONS if row[2] == "WINDOW|PANE")
SAFE_BY_KIND = {
    "NUMBER": tuple(row for row in SAFE_SCALARS if row[1] == "NUMBER"),
    "FLAG": tuple(row for row in SAFE_SCALARS if row[1] == "FLAG"),
    "CHOICE": tuple(row for row in SAFE_SCALARS if row[1] == "CHOICE"),
    "COLOUR": tuple(row for row in SAFE_SCALARS if row[1] == "COLOUR"),
    "KEY": tuple(row for row in SAFE_SCALARS if row[1] == "KEY"),
    "COMMAND": tuple(row for row in SAFE_SCALARS if row[1] == "COMMAND"),
    "IS_STYLE": tuple(row for row in SAFE_SCALARS if row[3] == "IS_STYLE"),
    "IS_COLOUR": tuple(row for row in SAFE_SCALARS if row[3] == "IS_COLOUR"),
    "STRING_PLAIN": tuple(row for row in SAFE_SCALARS if row[1] == "STRING" and row[3] == ""),
}

OPT_COMMANDS = (
    (
        "set-option",
        "set",
        "aFgopqst:uUw",
        1,
        2,
        True,
        "pane",
        ("set-o", "set-op", "set-opt", "set-opti", "set-optio"),
    ),
    (
        "set-window-option",
        "setw",
        "aFgoqt:u",
        1,
        2,
        True,
        "window",
        (
            "set-w",
            "set-wi",
            "set-win",
            "set-wind",
            "set-windo",
            "set-window",
            "set-window-",
            "set-window-o",
            "set-window-op",
            "set-window-opt",
            "set-window-opti",
            "set-window-optio",
        ),
    ),
    (
        "set-hook",
        None,
        "agpERTt:uB:w",
        0,
        2,
        True,
        "pane",
        ("set-h", "set-ho", "set-hoo"),
    ),
    (
        "show-options",
        "show",
        "AgF:Hpqst:vw",
        0,
        1,
        False,
        "pane",
        ("show-o", "show-op", "show-opt", "show-opti", "show-optio", "show-option"),
    ),
    (
        "show-window-options",
        "showw",
        "F:gvt:",
        0,
        1,
        False,
        "window",
        (
            "show-w",
            "show-wi",
            "show-win",
            "show-wind",
            "show-windo",
            "show-window",
            "show-window-",
            "show-window-o",
            "show-window-op",
            "show-window-opt",
            "show-window-opti",
            "show-window-optio",
            "show-window-option",
        ),
    ),
    (
        "show-hooks",
        None,
        "BF:gpt:w",
        0,
        1,
        False,
        "pane",
        ("show-h", "show-ho", "show-hoo", "show-hook"),
    ),
)

CMD_BY_NAME = {entry[0]: entry for entry in OPT_COMMANDS}


def parse_flag_template(template):
    booleans = set()
    valued = set()
    idx = 0
    while idx < len(template):
        ch = template[idx]
        idx += 1
        if idx < len(template) and template[idx] == ":":
            valued.add(ch)
            while idx < len(template) and template[idx] == ":":
                idx += 1
        else:
            booleans.add(ch)
    return booleans, valued


CMD_FLAGS = {entry[0]: parse_flag_template(entry[2]) for entry in OPT_COMMANDS}
CMD_LOOKUP = {}
for _entry in OPT_COMMANDS:
    CMD_LOOKUP[_entry[0].encode("ascii")] = _entry
    if _entry[1] is not None:
        CMD_LOOKUP[_entry[1].encode("ascii")] = _entry
    for _pref in _entry[7]:
        CMD_LOOKUP[_pref.encode("ascii")] = _entry


def match_option_base(base):
    mapped = OTHER_NAMES_MAP.get(base, base)
    found = None
    for row in OPTIONS_TABLE:
        name = row[0]
        if name == mapped:
            return name, False
        if name.startswith(mapped):
            if found is not None:
                return None, True
            found = name
    return found, False


def build_option_prefixes():
    unique_by_opt = {}
    ambiguous = set()
    for row in OPTIONS_TABLE:
        name = row[0]
        for end in range(1, len(name)):
            pref = name[:end]
            matched, is_ambig = match_option_base(pref)
            if is_ambig:
                ambiguous.add(pref)
            elif matched == name and name not in UNSAFE_SET_OPTIONS:
                unique_by_opt.setdefault(name, []).append(pref)
    return (
        {k: tuple(v) for k, v in unique_by_opt.items()},
        tuple(sorted(ambiguous)),
    )


UNIQUE_OPT_PREFIXES, AMBIGUOUS_OPT_PREFIXES = build_option_prefixes()

UNKNOWN_OPT_NAMES = (
    "no-such-option",
    "Status",
    "CLOCK-MODE-COLOUR",
    "pane-color",
    "cursor-colo",
    "escape-time-extra",
    "123",
    "foo-bar",
    "default",
    "exit",
    "window-status-unknown",
    "a]b",
)

MALFORMED_OPT_NAMES = (
    "user-keys[]",
    "pane-colours[]",
    "status[]",
    "@u[]",
    "user-keys[0",
    "user-keys[0]x",
    "user-keys[0][1]",
    "update-environment[4294967296]",
    "pane-colours[99999999999999999999]",
    "",
)

USER_OPT_POOL = (
    "@",
    "@a",
    "@z",
    "@u_srv",
    "@u_gs",
    "@u_gw",
    "@u_s",
    "@u_w",
    "@u_p",
    "@opt1",
    "@foo-bar",
    "@0",
    "@ev",
    "@café",
    "@with space",
    "@a]b",
)

SHELL_CANDIDATES = (
    b"/bin/sh",
    b"/bin/bash",
    b"/usr/bin/sh",
    b"/usr/bin/bash",
    b"/usr/bin/dash",
    b"/bin/dash",
    b"/tmp",
)

INVALID_SHELL_CANDIDATES = (
    b"sh",
    b"relative/sh",
    b"/nonexistent/tmuxspec-shell",
    b"/usr/local/bin/tmux",
    b"/usr/bin/tmux",
    b"",
    b"/etc/passwd",
)

EDITOR_PROFILES = (
    (None, None),
    (None, None),
    (None, None),
    (None, "/usr/bin/vi"),
    (None, "vim"),
    (None, "/usr/bin/nvim"),
    (None, "emacs"),
    (None, "nano"),
    (None, ""),
    (None, "/dir/vi/nano"),
    ("vi", "emacs"),
    ("emacs", "vim"),
    ("", "vim"),
    ("/usr/local/bin/vim", None),
)

VALID_FLAGS = (
    b"1",
    b"0",
    b"on",
    b"off",
    b"yes",
    b"no",
    b"ON",
    b"OFF",
    b"Yes",
    b"No",
    b"oN",
    b"yEs",
    b"nO",
    b"",
)

INVALID_FLAGS = (
    b"true",
    b"false",
    b"2",
    b"-1",
    b" on",
    b"on ",
    b"01",
    b"maybe",
    b"y",
    b"n",
    b"both",
)

THEME_COLOURS = (
    b"themeblack",
    b"themewhite",
    b"themelightgrey",
    b"themedarkgrey",
    b"themegreen",
    b"themeyellow",
    b"themered",
    b"themeblue",
    b"themecyan",
    b"thememagenta",
    b"ThemeBlue",
    b"THEMEWHITE",
)

BASIC_COLOURS = (
    b"black",
    b"red",
    b"green",
    b"yellow",
    b"blue",
    b"magenta",
    b"cyan",
    b"white",
    b"RED",
    b"0",
    b"1",
    b"7",
    b"brightblack",
    b"brightred",
    b"brightgreen",
    b"brightyellow",
    b"brightblue",
    b"brightmagenta",
    b"brightcyan",
    b"brightwhite",
    b"BrightCyan",
    b"90",
    b"97",
    b"default",
    b"DEFAULT",
    b"terminal",
    b"Terminal",
)

GREY_COLOURS = (
    b"grey",
    b"gray",
    b"GREY",
    b"grey0",
    b"gray0",
    b"grey1",
    b"gray50",
    b"grey99",
    b"gray100",
    b"grey100",
    b"gray+10",
    b"GREY05",
)

X11_COLOURS = (
    b"AliceBlue",
    b"alice blue",
    b"AntiqueWhite1",
    b"CornflowerBlue",
    b"DarkSlateGray",
    b"dark slate grey",
    b"DeepPink4",
    b"gold",
    b"LightGoldenrodYellow",
    b"RebeccaPurple",
    b"rebecca purple",
    b"sky blue",
    b"SkyBlue",
    b"tomato4",
    b"WebGray",
    b"WebGreen",
    b"white smoke",
    b"X11Gray",
    b"X11Green",
    b"yellow green",
)

HEX_COLOURS = (
    b"#000000",
    b"#ffffff",
    b"#FF00aa",
    b"#123456",
    b"#AbCdEf",
    b"#AA00BB",
)

INDEXED_COLOURS = (
    b"colour0",
    b"color0",
    b"colour1",
    b"color+08",
    b"colour007",
    b"colour 12",
    b"COLOUR42",
    b"color196",
    b"colour255",
    b"color255",
)

INVALID_COLOURS = (
    b"none",
    b"8",
    b"9",
    b"89",
    b"98",
    b"-1",
    b"colour-1",
    b"colour256",
    b"color",
    b"colourabc",
    b"#123",
    b"#12345g",
    b"#1234567",
    b"grey101",
    b"gray-1",
    b"greyabc",
    b"notacolour",
    b" red",
    b"red ",
    b"rgb:ff/00/00",
    b"themepurple",
)

STYLE_VALID_TOKENS = (
    b"default",
    b"ignore",
    b"noignore",
    b"push-default",
    b"pop-default",
    b"set-default",
    b"nolist",
    b"list=on",
    b"list=focus",
    b"list=left-marker",
    b"list=right-marker",
    b"norange",
    b"range=left",
    b"range=right",
    b"range=control|0",
    b"range=control|9",
    b"range=pane|%0",
    b"range=window|0",
    b"range=session|$0",
    b"range=user|tag",
    b"range=unknown|stuff",
    b"noalign",
    b"align=left",
    b"align=centre",
    b"align=right",
    b"align=absolute-centre",
    b"fill=red",
    b"fill=default",
    b"fill=#112233",
    b"dim=0",
    b"dim=50%",
    b"dim=100",
    b"dim=100%",
    b"fg=red",
    b"bg=#ff00aa",
    b"us=colour42",
    b"fg=default",
    b"bg=terminal",
    b"FG=themeblue",
    b"none",
    b"noattr",
    b"nolink",
    b"NOattr",
    b"NOlink",
    b"nobold",
    b"nounderscore",
    b"width=0",
    b"width=10",
    b"width=50%",
    b"width=100%",
    b"pad=0",
    b"pad=4",
    b"link=",
    b"link=https://example.com",
    b"acs",
    b"bright",
    b"bold",
    b"dim",
    b"underscore",
    b"blink",
    b"reverse",
    b"hidden",
    b"italics",
    b"strikethrough",
    b"double-underscore",
    b"curly-underscore",
    b"dotted-underscore",
    b"dashed-underscore",
    b"overline",
    b"bold|underscore|italics",
)

STYLE_INVALID_VALUES = (
    b"notastyle",
    b"no-such-attribute",
    b"list=bad",
    b"list=",
    b"range=",
    b"range=left|extra",
    b"range=control|10",
    b"range=control|-1",
    b"range=pane|0",
    b"range=session|0",
    b"range=user|",
    b"range=unknown|",
    b"align=center",
    b"fill=",
    b"fill=bogus",
    b"dim=101",
    b"dim=101%",
    b"dim=-1",
    b"fg=",
    b"fg=bogus",
    b"xg=red",
    b"NOATTR",
    b"NOLINK",
    b"width=101%",
    b"width=%",
    b"pad=-1",
    b"fg=red\tbold",
    b"bold|",
    b"|bold",
    b"a" * 260,
)

VALID_KEYS = (
    b"None",
    b"none",
    b"Any",
    b"ANY",
    b"C-a",
    b"C-b",
    b"c-z",
    b"M-x",
    b"S-A",
    b"C-M-a",
    b"s-M-c-a",
    b"C-?",
    b"^a",
    b"^A",
    b"^@",
    b"^M-a",
    b"a",
    b"Z",
    b"0",
    b" ",
    b"!",
    b"#",
    b'"',
    b"'",
    b"\\",
    b"~",
    b"[",
    b"]",
    b"F1",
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
    b"BTab",
    b"Space",
    b"BSpace",
    b"Tab",
    b"Enter",
    b"Escape",
    b"[NUL]",
    b"[BEL]",
    b"[LF]",
    b"[US]",
    b"Up",
    b"Down",
    b"Left",
    b"Right",
    b"KP/",
    b"KP*",
    b"KP-",
    b"KP+",
    b"KP0",
    b"KP9",
    b"KPEnter",
    b"KP.",
    b"s-M-c-PageDown",
    b"M-F1",
    b"C-Up",
    b"MouseDown1Pane",
    b"WheelUpStatus",
    b"DoubleClick1Border",
    b"TripleClick3Control0",
    b"User0",
    b"User5",
    b"User1000",
    b"User1000tail",
    b"C-User2",
    b"0x00",
    b"0x1b",
    b"0x1f",
)

OUTSIDE_KEYS = (
    b"0x41",
    b"0x7f",
    b"0x00e9",
    b"0x41xyz",
    "é".encode("utf-8"),
    "C-é".encode("utf-8"),
    "M-λ".encode("utf-8"),
    "中".encode("utf-8"),
    b"\xc3",
    b"^\x80",
    b"^\xff",
)

INVALID_KEYS = (
    b"",
    b"NotAKey",
    b"M-Any",
    b"C-None",
    b"X-a",
    b"C-",
    b"M-",
    b"S-",
    b"^",
    b"User1001",
    b"User",
    b"user0",
    b"0x",
    b"0xzz",
    b"\x01",
    b"\x1f",
    b"\xff",
    b"ab",
)

HARMLESS_HOOK_CMDS = (
    b"",
    b"display-message ok",
    b'display-message "hi there"',
    b'display-message "a" ; display-message "b"',
    b'display-message "a"\ndisplay-message "b"',
    b"display-message hi,there",
    b"list-buffers",
    b"has-session -t $0",
    b"if-shell -F 1 { display-message yes } { display-message no }",
    b"display-message $TMUXSPEC_VAR",
    b"display-message $TMUXSPEC_TMP",
    b"display-message ~/sub",
    b"zzfoo",
    b"zzempty",
    b"zznoeq",
)

CLIENT_ONLY_CMDS = (
    b'display -p "hi there"',
    b"splitp",
    b"choose-window",
    b"new-session",
    b"display-message $TMUXSPEC_TMP",
    b"zznoeq",
)

ENV_ASSIGN_CMDS = (
    b"TMUXSPEC_TMP=1 ; display-message $TMUXSPEC_TMP",
    b"TMUXSPEC_TMP=1\ndisplay-message $TMUXSPEC_TMP",
)

INVALID_CMDS = (
    b"no-such-cmd",
    b"set-option -Z",
    b"display-message -t",
    b"set-option",
    b"list-sessions extra",
    b"%endif",
    b"display-message { unclosed",
    b"st",
)

SPECIAL_STRINGS = (
    b"",
    b" ",
    b"hello",
    b"hello world",
    b"it's",
    b'say "hi"',
    b"a'b\"c",
    b"#foo",
    b"#",
    b"'",
    b'"',
    b"~",
    b"\\",
    b"~foo",
    b"~ foo",
    b"$HOME",
    b"${HOME}",
    b"$1",
    b"a\\b",
    b'a"b\\c',
    b'a"b\nc',
    b'a"b\tc',
    b"a\nb",
    b"a\tb",
    b"a\rb",
    b"a\x01b",
    b"a\x7fb",
    b"a;b",
    b"a\\;b",
    b"a\\;",
    b"\\;",
    b"a;",
    b";",
    b"{block}",
    b"%foo",
    "café".encode("utf-8"),
    "café 日本語".encode("utf-8"),
    "🚀".encode("utf-8"),
    b"a\xffb",
    b"a\x80b",
    b'a"b\xff',
)

DEFAULT_SIZE_VALID = (
    b"80x24",
    b"1x1",
    b"0x0",
    b"1junkx2tail",
    b"9foo x0bar",
    b"120x40",
)

DEFAULT_SIZE_INVALID = (
    b"bogus",
    b"80",
    b"x24",
    b"80x",
    b"axb",
    b"",
    b"80X24",
)

SAFE_ALIAS_ITEMS = (
    b"zzfoo=list-buffers",
    b"zzbar=display-message",
    b"zzempty=",
    b"zznoeq",
    b"zzsp=display-message hi there",
    b"optalias=list-buffers",
)

SAFE_ALIAS_WHOLES = (
    b"zzfoo=list-buffers,zzbar=display-message",
    b"zzsp=display-message hi there,,zz2=list-buffers",
    b",zz1=list-buffers,",
    b",,,",
    b"",
    b"zzempty=",
    b"zznoeq",
)

ARRAY_KEYS_NUMERIC = (b"0", b"1", b"2", b"000", b"007", b"01", b"99", b"4294967295")
ARRAY_KEYS_TEXT = (
    b"alpha",
    b"beta",
    b"-1",
    b"+1",
    b"0a",
    b"a b",
    b"foo[bar",
    b"999999999999999999999a",
)

STEP_CATEGORIES = (
    ("set_scalar", 22),
    ("set_array", 18),
    ("set_user", 12),
    ("set_hook", 12),
    ("unset", 10),
    ("show", 16),
    ("errors_edge", 10),
)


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


def serialize_tmux_answer(ans, always_hex=False):
    out = {"exit": ans["exit"]}
    if ans.get("timeout"):
        out["timeout"] = True
    out["stdout"] = format_bytes_field(ans["stdout"], always_hex=always_hex)
    out["stderr"] = format_bytes_field(ans["stderr"], always_hex=always_hex)
    return out


def serialize_model_answer(ans, always_hex=False):
    if ans is None:
        return None
    if ans.get("protocol_error"):
        return {"protocol_error": ans["protocol_error"]}
    out = {
        "ok": ans["ok"],
        "lines": [format_bytes_field(line, always_hex=always_hex) for line in ans["lines"]],
    }
    if not ans["ok"]:
        out["error"] = format_bytes_field(ans["error"], always_hex=always_hex)
    return out


def pick_weighted(rng, table):
    total = sum(weight for _, weight in table)
    target = rng.randrange(total)
    acc = 0
    for name, weight in table:
        acc += weight
        if target < acc:
            return name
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
        return None, False, None, []
    entry = CMD_LOOKUP.get(tokens[0])
    if entry is None:
        return None, False, None, tokens[1:]
    booleans, valued = CMD_FLAGS[entry[0]]
    has_t = False
    t_val = None
    idx = 1
    while idx < len(tokens):
        tok = tokens[idx]
        if tok == b"--":
            idx += 1
            break
        if len(tok) < 2 or tok[0] != 45:
            break
        pos = 1
        bad = False
        while pos < len(tok):
            ch = chr(tok[pos])
            if ch in valued:
                if pos + 1 < len(tok):
                    val = tok[pos + 1 :]
                elif idx + 1 < len(tokens):
                    idx += 1
                    val = tokens[idx]
                else:
                    bad = True
                    break
                if ch == "t":
                    has_t = True
                    t_val = val
                break
            if ch in booleans:
                pos += 1
                continue
            bad = True
            break
        if bad:
            break
        idx += 1
    return entry, has_t, t_val, tokens[idx:]


def is_malformed_option_name(name):
    if not name:
        return True
    lbr = name.find(b"[")
    if lbr == -1:
        return False
    rbr = name.find(b"]", lbr + 1)
    if rbr == -1 or rbr != len(name) - 1:
        return True
    key = name[lbr + 1 : rbr]
    if not key:
        return True
    if all(48 <= b <= 57 for b in key):
        if int(key.decode("ascii")) > UINT_MAX:
            return True
    return False


def answers_match(tmux_ans, model_ans):
    if model_ans is None or model_ans.get("protocol_error"):
        return False, False
    model_stdout = b"".join(line + b"\n" for line in model_ans["lines"])
    if tmux_ans["stdout"] != model_stdout:
        return False, False
    tmux_ok = tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b""
    if tmux_ok:
        return model_ans["ok"], False
    if model_ans["ok"] or tmux_ans["exit"] == 0:
        return False, False
    tmux_err = strip_trailing_nl(tmux_ans["stderr"])
    model_err = model_ans["error"]
    if tmux_err == model_err:
        return True, False
    prefix = b"invalid option: "
    if model_err.startswith(prefix):
        opt_name = model_err[len(prefix) :]
        if is_malformed_option_name(opt_name) and tmux_err == b"ambiguous option: " + opt_name:
            return True, True
    return False, False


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

    def send_ok(self, line):
        self.proc.stdin.write(line + "\n")
        self.proc.stdin.flush()
        out = self.proc.stdout.readline()
        if not out:
            raise RuntimeError(f"model exited on: {line[:80]}")
        resp = out.rstrip("\r\n")
        if resp != "ok":
            raise RuntimeError(f"unexpected model response {resp!r} for: {line[:80]}")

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
                    raise RuntimeError(f"unexpected setup response {resp!r} for: {req[:80]}")

    def setup_world(self, shell_bytes, editor_bytes, env_items, shells, sessions, windows, panes):
        editor_tok = "none" if editor_bytes is None else encode_hex(editor_bytes)
        lines = [f"reset {encode_hex(shell_bytes)} {editor_tok}"]
        for name, value in env_items:
            lines.append(f"env {encode_hex(name)} {encode_hex(value)}")
        for path in shells:
            lines.append(f"shell {encode_hex(path)}")
        for sid in sessions:
            lines.append(f"session {sid}")
        for wid in windows:
            lines.append(f"window {wid}")
        for pid, wid in panes:
            lines.append(f"pane {pid} {wid}")
        self.send_batch_ok(lines)

    def add_shell(self, path_bytes):
        self.send_ok(f"shell {encode_hex(path_bytes)}")

    def run_step(self, target, argv):
        sid, wid, pid = target
        parts = ["run", sid, wid, pid]
        parts.extend(encode_hex(arg) for arg in argv)
        req = " ".join(parts)
        self.proc.stdin.write(req + "\n")
        self.proc.stdin.flush()
        header = self.proc.stdout.readline()
        if not header:
            raise RuntimeError("model exited on run")
        stripped = header.rstrip("\r\n")
        if stripped == "outside":
            return {"outside": True}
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
            raise RuntimeError(f"bad model response: {header.rstrip()!r}")
        if count < 0:
            raise RuntimeError(f"negative line count: {count}")
        lines = []
        for _ in range(count):
            raw = self.proc.stdout.readline()
            if not raw:
                raise RuntimeError("model exited mid-output")
            lines.append(decode_hex(raw.rstrip("\r\n")))
        if ok:
            return {"ok": True, "lines": lines}
        return {"ok": False, "lines": lines, "error": err}


class TmuxServer:
    def __init__(self, binary, sock_name, scratch_dir, shell_path, visual, editor, extra_env=None):
        self.binary = binary
        self.binary_bytes = binary.encode("utf-8")
        self.prog_name = os.path.basename(binary).encode("utf-8")
        self.sock_name = sock_name
        self.sock_bytes = sock_name.encode("utf-8")
        self.home = Path(scratch_dir) / "home"
        self.tmpdir = Path(scratch_dir) / "tmp"
        self.home.mkdir(parents=True, exist_ok=True)
        self.tmpdir.mkdir(parents=True, exist_ok=True)
        base_path = os.environ.get("PATH", "/usr/local/bin:/usr/bin:/bin")
        self.env = {
            "HOME": str(self.home),
            "TMUX_TMPDIR": str(self.tmpdir),
            "PATH": base_path,
            "LC_ALL": "C.UTF-8",
            "SHELL": shell_path,
        }
        if visual is not None:
            self.env["VISUAL"] = visual
        if editor is not None:
            self.env["EDITOR"] = editor
        if extra_env:
            self.env.update(extra_env)
        self.shell_bytes = compute_startup_shell(shell_path.encode("utf-8"), self.prog_name)
        if visual is not None:
            self.editor_bytes = visual.encode("utf-8")
        elif editor is not None:
            self.editor_bytes = editor.encode("utf-8")
        else:
            self.editor_bytes = None
        self.sessions = []
        self.session_names = {}
        self.windows = []
        self.window_session = {}
        self.panes = []
        self.pane_window = {}
        self.env_items = []
        self.dump_plan = []

    def _run_raw(self, argv_bytes, start=False, timeout=15):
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
                capture_output=True,
                stdin=subprocess.DEVNULL,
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

    def run(self, argv_bytes, timeout=15):
        return self._run_raw(argv_bytes, start=False, timeout=timeout)

    def must(self, argv_bytes, start=False):
        res = self._run_raw(argv_bytes, start=start, timeout=30)
        if res["exit"] != 0:
            err = res["stderr"].decode("utf-8", "replace").strip()
            raise RuntimeError(f"setup command failed ({res['exit']}): {err}")
        return res["stdout"]

    def alive(self):
        res = self._run_raw([b"show-options", b"-sv", b"exit-empty"], start=False, timeout=10)
        return res["exit"] == 0

    def stop(self):
        try:
            self._run_raw([b"kill-server"], start=False, timeout=10)
        except OSError:
            pass

    def build_topology(self, topo_spec):
        first = True
        for s_name, win_panes in topo_spec:
            out = self.must(
                [
                    b"new-session",
                    b"-d",
                    b"-P",
                    b"-F",
                    b"#{session_id} #{window_id} #{pane_id}",
                    b"-s",
                    s_name.encode("utf-8"),
                    b"sleep",
                    b"3600",
                ],
                start=first,
            )
            first = False
            s_tok, w_tok, p_tok = out.decode("ascii").strip().split()
            sid = s_tok[1:]
            wid0 = w_tok[1:]
            pid0 = p_tok[1:]
            self.sessions.append(sid)
            self.session_names[sid] = s_name
            self.windows.append(wid0)
            self.window_session[wid0] = sid
            self.panes.append((pid0, wid0))
            self.pane_window[pid0] = wid0
            sess_windows = [wid0]
            for _ in range(1, len(win_panes)):
                wout = self.must(
                    [
                        b"new-window",
                        b"-d",
                        b"-P",
                        b"-F",
                        b"#{window_id} #{pane_id}",
                        b"-t",
                        f"${sid}".encode("ascii"),
                        b"sleep",
                        b"3600",
                    ]
                )
                wt, pt = wout.decode("ascii").strip().split()
                wid = wt[1:]
                pid = pt[1:]
                self.windows.append(wid)
                self.window_session[wid] = sid
                self.panes.append((pid, wid))
                self.pane_window[pid] = wid
                sess_windows.append(wid)
            for wid, n_panes in zip(sess_windows, win_panes):
                for _ in range(1, n_panes):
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
                            b"sleep",
                            b"3600",
                        ]
                    )
                    pid = pout.decode("ascii").strip()[1:]
                    self.panes.append((pid, wid))
                    self.pane_window[pid] = wid
        self.env_items = self.read_env_items()
        self.dump_plan = self.build_dump_plan()

    def read_env_items(self):
        items = []
        for flag in (b"-g", b"-gh"):
            res = self.run([b"show-environment", flag])
            if res["exit"] != 0:
                continue
            for line in res["stdout"].split(b"\n"):
                if not line or b"=" not in line:
                    continue
                name, value = line.split(b"=", 1)
                items.append((name, value))
        return items

    def resolve_target(self, has_t, t_val, find_kind):
        if find_kind == "window":
            if has_t:
                probe = [
                    b"show-window-options",
                    b"-t",
                    escape_semi_bytes(t_val),
                    b"-F",
                    TARGET_FMT,
                    b"escape-time",
                ]
            else:
                probe = [b"show-window-options", b"-F", TARGET_FMT, b"escape-time"]
        else:
            if has_t:
                probe = [b"display-message", b"-p", b"-t", escape_semi_bytes(t_val), TARGET_FMT]
            else:
                probe = [b"display-message", b"-p", TARGET_FMT]
        res = self.run(probe)
        first_line = res["stdout"].split(b"\n", 1)[0]
        parts = first_line.split(b"|")
        if len(parts) != 6:
            return None if not self.alive() else ("-", "-", "-")
        s_raw, w_raw, p_raw, s_f, w_f, p_f = parts
        sid = s_raw[1:].decode("ascii") if s_raw.startswith(b"$") else "-"
        wid = w_raw[1:].decode("ascii") if w_raw.startswith(b"@") else "-"
        pid = p_raw[1:].decode("ascii") if p_raw.startswith(b"%") else "-"
        if p_f == b"1":
            return (sid, wid, pid)
        if w_f == b"1":
            return (sid, wid, "-")
        if s_f == b"1":
            return (sid, "-", "-")
        return ("-", "-", "-")

    def build_dump_plan(self):
        default_target = self.resolve_target(False, None, "pane") or ("-", "-", "-")
        plan = [
            ("server", [b"show-options", b"-sH"], default_target),
            ("global-session", [b"show-options", b"-gH"], default_target),
            ("global-window", [b"show-options", b"-gwH"], default_target),
        ]
        for sid in self.sessions:
            t_arg = f"${sid}".encode("ascii")
            target = self.resolve_target(True, t_arg, "pane") or ("-", "-", "-")
            plan.append((f"session:${sid}", [b"show-options", b"-H", b"-t", t_arg], target))
        for wid in self.windows:
            t_arg = f"@{wid}".encode("ascii")
            target = self.resolve_target(True, t_arg, "pane") or ("-", "-", "-")
            plan.append((f"window:@{wid}", [b"show-options", b"-wH", b"-t", t_arg], target))
        for pid, _ in self.panes:
            t_arg = f"%{pid}".encode("ascii")
            target = self.resolve_target(True, t_arg, "pane") or ("-", "-", "-")
            plan.append((f"pane:%{pid}", [b"show-options", b"-pH", b"-t", t_arg], target))
        return plan


def pick_cmd_token(rng, cmd_name):
    entry = CMD_BY_NAME[cmd_name]
    roll = rng.random()
    if entry[1] is not None and roll < 0.30:
        return entry[1].encode("ascii")
    if entry[7] and roll < 0.50:
        return rng.choice(entry[7]).encode("ascii")
    return entry[0].encode("ascii")


def pick_opt_spelling(rng, opt_row):
    name = opt_row[0]
    roll = rng.random()
    if name in OTHER_NAMES_BY_CANON and roll < 0.30:
        return OTHER_NAMES_BY_CANON[name].encode("ascii")
    prefs = UNIQUE_OPT_PREFIXES.get(name)
    if prefs and roll < 0.45:
        return rng.choice(prefs).encode("ascii")
    return name.encode("ascii")


def pick_target_arg(rng, topo, allow_bad=True):
    roll = rng.random()
    if allow_bad and roll < 0.14:
        bad = [b"$99", b"@999", b"%999", b"nosuch", b"nosuch:0", b"nosuch:0.0", b""]
        s0 = topo["session_names"][0]
        bad.extend([f"{s0}:99".encode("ascii"), f"{s0}:0.99".encode("ascii")])
        return rng.choice(bad)
    kind = rng.randrange(6)
    if kind == 0:
        return f"${rng.choice(topo['sessions'])}".encode("ascii")
    if kind == 1:
        return f"@{rng.choice(topo['windows'])}".encode("ascii")
    if kind == 2:
        return f"%{rng.choice(topo['panes'])}".encode("ascii")
    if kind == 3:
        return rng.choice(topo["session_names"]).encode("ascii")
    if kind == 4:
        s_name = rng.choice(topo["session_names"])
        w_idx = rng.randrange(topo["session_win_counts"][s_name])
        if rng.random() < 0.5:
            return f"{s_name}:{w_idx}".encode("ascii")
        p_idx = rng.randrange(topo["win_pane_counts"][(s_name, w_idx)])
        return f"{s_name}:{w_idx}.{p_idx}".encode("ascii")
    if not allow_bad:
        min_wins = min(topo["session_win_counts"].values())
        return str(rng.randrange(min_wins)).encode("ascii")
    return rng.choice((b"0", b"1"))


def format_flag_tokens(rng, bools, valued_pairs, add_dd=False):
    tokens = []
    if bools:
        if rng.random() < 0.65:
            tokens.append(b"-" + "".join(bools).encode("ascii"))
        else:
            for ch in bools:
                tokens.append(b"-" + ch.encode("ascii"))
    for ch, val in valued_pairs:
        if val and rng.random() < 0.25 and not val.startswith(b"-"):
            tokens.append(b"-" + ch.encode("ascii") + val)
        else:
            tokens.append(b"-" + ch.encode("ascii"))
            tokens.append(val)
    if add_dd:
        tokens.append(b"--")
    return tokens


def gen_number_val(rng, opt_row):
    lo = opt_row[4]
    hi = opt_row[5]
    roll = rng.random()
    if roll < 0.55:
        choices = [
            str(lo).encode("ascii"),
            str(lo + 1).encode("ascii"),
            str(min(hi, lo + 42)).encode("ascii"),
            str(hi - 1).encode("ascii"),
            str(hi).encode("ascii"),
            f" +{lo:02d}".encode("ascii"),
            f"\t{lo}".encode("ascii"),
        ]
        if lo == 0:
            choices.extend([b"-0", b"+0", b"010", b"  007"])
        return rng.choice(choices)
    bad = [
        str(lo - 1).encode("ascii"),
        str(hi + 1).encode("ascii"),
        b"999999999999999999999",
        b"-9223372036854775809",
        b"1 ",
        b"0x10",
        b"",
        b"+",
        b"-",
        b"abc",
        b"12abc",
        b"1.5",
    ]
    return rng.choice(bad)


def gen_colour_val(rng, allow_empty=False, allow_hash=True):
    roll = rng.random()
    if allow_empty and roll < 0.08:
        return b""
    if roll < 0.72:
        buckets = [BASIC_COLOURS, INDEXED_COLOURS, THEME_COLOURS, GREY_COLOURS, X11_COLOURS]
        if allow_hash:
            buckets.append(HEX_COLOURS)
        pool = rng.choice(buckets)
        if pool is INDEXED_COLOURS and rng.random() < 0.4:
            pref = rng.choice((b"colour", b"color", b"COLOUR"))
            return pref + str(rng.randint(0, 255)).encode("ascii")
        if pool is HEX_COLOURS and rng.random() < 0.4:
            return f"#{rng.randrange(0x1000000):06x}".encode("ascii")
        if pool is GREY_COLOURS and rng.random() < 0.4:
            pref = rng.choice((b"grey", b"gray"))
            return pref + str(rng.randint(0, 100)).encode("ascii")
        return rng.choice(pool)
    cands = [c for c in INVALID_COLOURS if allow_hash or b"#" not in c]
    if not allow_empty and rng.random() < 0.15:
        return b""
    return rng.choice(cands)


def gen_style_val(rng, allow_hash=True):
    roll = rng.random()
    if roll < 0.06:
        return b""
    if allow_hash and roll < 0.12:
        return rng.choice((b"garbage#{", b"fg=red,#{bad"))
    if roll < 0.68:
        toks = [t for t in STYLE_VALID_TOKENS if allow_hash or b"#" not in t]
        count = rng.randint(1, 3)
        chosen = [rng.choice(toks) for _ in range(count)]
        sep = rng.choice((b",", b" ", b"\n", b", "))
        val = sep.join(chosen)
        if rng.random() < 0.15:
            val = b" ," + val + b", "
        return val
    return rng.choice(STYLE_INVALID_VALUES)


def gen_key_val(rng, allow_hash=True):
    roll = rng.random()
    if roll < 0.008:
        return rng.choice(OUTSIDE_KEYS)
    if roll < 0.72:
        pool = [k for k in VALID_KEYS if allow_hash or b"#" not in k]
        return rng.choice(pool)
    return rng.choice(INVALID_KEYS)


def gen_command_val(rng, for_hook=True, allow_hash=True, hot_aliases=()):
    if rng.random() < 0.0018:
        return rng.choice(ENV_ASSIGN_CMDS)
    if hot_aliases and rng.random() < 0.22:
        return rng.choice(hot_aliases)
    if rng.random() < 0.68:
        pool = HARMLESS_HOOK_CMDS if for_hook else (HARMLESS_HOOK_CMDS + CLIENT_ONLY_CMDS)
        pool = [c for c in pool if allow_hash or b"#" not in c]
        return rng.choice(pool)
    return rng.choice(INVALID_CMDS)


def gen_plain_string_val(rng, opt_name=None, allow_hash=True):
    if opt_name == "default-size":
        return rng.choice(DEFAULT_SIZE_VALID if rng.random() < 0.60 else DEFAULT_SIZE_INVALID)
    if opt_name == "default-shell":
        return rng.choice(SHELL_CANDIDATES if rng.random() < 0.55 else INVALID_SHELL_CANDIDATES)
    if opt_name == "automatic-rename-format":
        return rng.choice((b"observed", b"window-#{window_id}") if allow_hash else (b"observed",))
    if opt_name == "key-table":
        return rng.choice((b"custom", b"root", b""))
    pool = [
        s
        for s in SPECIAL_STRINGS
        if (allow_hash or b"#" not in s) and b"#(" not in s
    ]
    return rng.choice(pool)


def gen_scalar_val(rng, opt_row, allow_hash=True, hot_aliases=()):
    name, otype, _, flags, _, _, choice_key, _, _ = opt_row
    if otype == "NUMBER":
        if name == "history-limit" and rng.random() < 0.50:
            return rng.choice((b"0", b"11", b"17", b"2000"))
        return gen_number_val(rng, opt_row)
    if otype == "FLAG":
        return rng.choice(VALID_FLAGS if rng.random() < 0.68 else INVALID_FLAGS)
    if otype == "CHOICE":
        choices = CHOICE_LISTS[choice_key]
        if rng.random() < 0.68:
            return rng.choice(choices).encode("ascii")
        bad = [
            b"",
            rng.choice(choices).upper().encode("ascii"),
            rng.choice(choices).capitalize().encode("ascii"),
            b"bogus",
            b"on ",
            b"0",
        ]
        bad = [b for b in bad if b.decode("ascii", "ignore") not in choices]
        return rng.choice(bad or [b"bogus"])
    if otype == "COLOUR":
        return gen_colour_val(rng, allow_empty=False, allow_hash=allow_hash)
    if otype == "KEY":
        return gen_key_val(rng, allow_hash=allow_hash)
    if otype == "COMMAND":
        return gen_command_val(rng, for_hook=False, allow_hash=allow_hash, hot_aliases=hot_aliases)
    if flags == "IS_STYLE":
        if name == "pane-scrollbars-style":
            return rng.choice((b"width=3,pad=2", b"width=20%", b"default"))
        return gen_style_val(rng, allow_hash=allow_hash)
    if flags == "IS_COLOUR":
        return gen_colour_val(rng, allow_empty=True, allow_hash=allow_hash)
    return gen_plain_string_val(rng, opt_name=name, allow_hash=allow_hash)


def gen_array_key(rng, hot_keys):
    if hot_keys and rng.random() < 0.45:
        return rng.choice(hot_keys)
    if rng.random() < 0.55:
        return rng.choice(ARRAY_KEYS_NUMERIC)
    return rng.choice(ARRAY_KEYS_TEXT)


def gen_array_item_val(rng, opt_row, allow_hash=True, hot_aliases=()):
    name, otype, _, flags, _, _, _, _, _ = opt_row
    if name == "command-alias":
        return rng.choice(SAFE_ALIAS_ITEMS)
    if otype == "COLOUR":
        return gen_colour_val(rng, allow_empty=False, allow_hash=allow_hash)
    if otype == "COMMAND":
        return gen_command_val(
            rng, for_hook=("IS_HOOK" in flags), allow_hash=allow_hash, hot_aliases=hot_aliases
        )
    return gen_plain_string_val(rng, opt_name=name, allow_hash=allow_hash)


def gen_array_whole_val(rng, opt_row, allow_hash=True, hot_aliases=()):
    name, otype, _, flags, _, _, _, sep, _ = opt_row
    if name == "command-alias":
        return rng.choice(SAFE_ALIAS_WHOLES)
    if otype == "COLOUR":
        cands = [
            b"red,BLUE green",
            b"colour42 themeblue,white",
            b" , , ",
            b"",
            b"red,bogus,cyan",
            b"blue 999 green",
            b"bogus,red",
        ]
        if allow_hash:
            cands.append(b"#ff00aa,colour42 themeblue")
        return rng.choice(cands)
    if otype == "COMMAND":
        return gen_command_val(
            rng, for_hook=("IS_HOOK" in flags), allow_hash=allow_hash, hot_aliases=hot_aliases
        )
    if sep == ",":
        return rng.choice(
            (
                b"a b,,c",
                b",a,",
                b",,,",
                b"",
                b"one two,three four",
                b"U+2500=2,U+2501=1",
                "café,日本語".encode("utf-8"),
            )
        )
    return rng.choice(
        (
            b"a,b c",
            b"FOO BAR,BAZ",
            b" , , ",
            b"",
            b"a;b,c d",
            "café,日本語".encode("utf-8"),
        )
    )


def pick_scope_flags_for_set(rng, cmd_name, opt_scope, topo, allow_mismatch=True, allow_bad=True):
    bools = []
    valued = []
    use_match = (not allow_mismatch) or (rng.random() < 0.65)
    if cmd_name == "set-window-option":
        if rng.random() < 0.45:
            bools.append("g")
        if rng.random() < 0.55:
            valued.append(("t", pick_target_arg(rng, topo, allow_bad=allow_bad)))
        return bools, valued
    if cmd_name == "set-hook":
        choices = ["g", "w", "p", "gw", "gp", ""]
        pick = rng.choice(choices)
        for ch in pick:
            bools.append(ch)
        if rng.random() < 0.55:
            valued.append(("t", pick_target_arg(rng, topo, allow_bad=allow_bad)))
        return bools, valued
    if use_match:
        if opt_scope == "SERVER":
            if rng.random() < 0.8:
                bools.append("s")
        elif opt_scope == "SESSION":
            if rng.random() < 0.45:
                bools.append("g")
            elif rng.random() < 0.70:
                valued.append(("t", pick_target_arg(rng, topo, allow_bad=allow_bad)))
        elif opt_scope == "WINDOW":
            if rng.random() < 0.45:
                bools.extend(["g", "w"] if rng.random() < 0.7 else ["g"])
            else:
                if rng.random() < 0.6:
                    bools.append("w")
                if rng.random() < 0.70:
                    valued.append(("t", pick_target_arg(rng, topo, allow_bad=allow_bad)))
        elif opt_scope == "WINDOW|PANE":
            sub = rng.randrange(3)
            if sub == 0:
                bools.append("p")
                if rng.random() < 0.25:
                    bools.append("g")
                if rng.random() < 0.75:
                    valued.append(("t", pick_target_arg(rng, topo, allow_bad=allow_bad)))
            elif sub == 1:
                bools.extend(["g", "w"] if rng.random() < 0.5 else ["g"])
            else:
                if rng.random() < 0.5:
                    bools.append("w")
                if rng.random() < 0.70:
                    valued.append(("t", pick_target_arg(rng, topo, allow_bad=allow_bad)))
        else:
            mode = rng.choice(["s", "g", "gw", "w", "p", ""])
            for ch in mode:
                bools.append(ch)
            if "s" not in mode and "g" not in mode and rng.random() < 0.7:
                valued.append(("t", pick_target_arg(rng, topo, allow_bad=allow_bad)))
    else:
        for ch in ("s", "g", "w", "p"):
            if rng.random() < 0.35:
                bools.append(ch)
        if rng.random() < 0.65:
            valued.append(("t", pick_target_arg(rng, topo, allow_bad=allow_bad)))
    return bools, valued


def gen_step_set_scalar(rng, topo, state):
    if state["hot_scalars"] and rng.random() < 0.40:
        opt_row = rng.choice(state["hot_scalars"])
    else:
        kind = rng.choice(tuple(SAFE_BY_KIND.keys()))
        if kind == "STRING_PLAIN" and rng.random() < 0.25:
            opt_row = OPTION_BY_NAME[rng.choice(("default-shell", "default-size", "automatic-rename-format"))]
        elif kind == "CHOICE" and rng.random() < 0.12:
            opt_row = OPTION_BY_NAME["pane-border-status"]
        else:
            opt_row = rng.choice(SAFE_BY_KIND[kind])
    if opt_row not in state["hot_scalars"]:
        state["hot_scalars"].append(opt_row)
    cmd_name = "set-window-option" if rng.random() < 0.25 else "set-option"
    cmd_tok = pick_cmd_token(rng, cmd_name)
    bools, valued = pick_scope_flags_for_set(rng, cmd_name, opt_row[2], topo)
    use_F = rng.random() < 0.14
    if use_F:
        bools.append("F")
    if rng.random() < 0.18:
        bools.append("a")
    if rng.random() < 0.22:
        bools.append("o")
    if rng.random() < 0.16:
        bools.append("q")
    flags = format_flag_tokens(rng, bools, valued, add_dd=(rng.random() < 0.08))
    opt_arg = pick_opt_spelling(rng, opt_row)
    if rng.random() < 0.14:
        return [cmd_tok, *flags, opt_arg]
    val = gen_scalar_val(rng, opt_row, allow_hash=(not use_F), hot_aliases=state["hot_aliases"])
    return [cmd_tok, *flags, opt_arg, val]


def gen_step_set_array(rng, topo, state):
    if rng.random() < 0.14:
        opt_row = rng.choice(SAFE_SCALARS)
        cmd_tok = pick_cmd_token(rng, "set-option")
        bools, valued = pick_scope_flags_for_set(rng, "set-option", opt_row[2], topo)
        if rng.random() < 0.35:
            bools.append("q")
        if rng.random() < 0.25:
            bools.append("u")
        if rng.random() < 0.25:
            bools.append("o")
        key = gen_array_key(rng, state["hot_keys"])
        flags = format_flag_tokens(rng, bools, valued)
        arg = pick_opt_spelling(rng, opt_row) + b"[" + key + b"]"
        if "u" in bools and rng.random() < 0.6:
            return [cmd_tok, *flags, arg]
        return [cmd_tok, *flags, arg, b"x"]
    is_armed = False
    if rng.random() < 0.0012:
        opt_row = rng.choice(ARMED_HOOKS)
        is_armed = True
    elif state["hot_arrays"] and rng.random() < 0.45:
        opt_row = rng.choice(state["hot_arrays"])
    elif rng.random() < 0.72:
        opt_row = rng.choice(SAFE_NON_HOOK_ARRAYS)
    else:
        opt_row = rng.choice(SAFE_HOOKS)
    if not is_armed and opt_row not in state["hot_arrays"]:
        state["hot_arrays"].append(opt_row)
    cmd_name = (
        "set-hook"
        if "IS_HOOK" in opt_row[3] and rng.random() < 0.5
        else ("set-window-option" if rng.random() < 0.20 else "set-option")
    )
    cmd_tok = pick_cmd_token(rng, cmd_name)
    bools, valued = pick_scope_flags_for_set(rng, cmd_name, opt_row[2], topo)
    use_F = cmd_name != "set-hook" and rng.random() < 0.10
    if use_F:
        bools.append("F")
    if rng.random() < 0.30:
        bools.append("a")
    if cmd_name != "set-hook" and rng.random() < 0.22:
        bools.append("o")
    if cmd_name != "set-hook" and rng.random() < 0.15:
        bools.append("q")
    keyed = rng.random() < 0.55
    opt_arg = pick_opt_spelling(rng, opt_row)
    if keyed:
        key = gen_array_key(rng, state["hot_keys"])
        if key not in state["hot_keys"]:
            state["hot_keys"].append(key)
        opt_arg = opt_arg + b"[" + key + b"]"
    flags = format_flag_tokens(rng, bools, valued)
    if rng.random() < 0.10:
        return [cmd_tok, *flags, opt_arg]
    val = (
        gen_array_item_val(rng, opt_row, allow_hash=(not use_F), hot_aliases=state["hot_aliases"])
        if keyed
        else gen_array_whole_val(
            rng, opt_row, allow_hash=(not use_F), hot_aliases=state["hot_aliases"]
        )
    )
    if opt_row[0] == "command-alias":
        parts = [val] if keyed else val.split(b",")
        for part in parts:
            aname = part.split(b"=", 1)[0]
            if aname and aname not in state["hot_aliases"]:
                state["hot_aliases"].append(aname)
    return [cmd_tok, *flags, opt_arg, val]


def gen_step_set_user(rng, topo, state):
    if rng.random() < 0.0015:
        uname = b"@##x"
    elif state["hot_users"] and rng.random() < 0.50:
        uname = rng.choice(state["hot_users"])
    else:
        uname = rng.choice(USER_OPT_POOL).encode("utf-8")
        if uname not in state["hot_users"]:
            state["hot_users"].append(uname)
    cmd_name = "set-window-option" if rng.random() < 0.22 else "set-option"
    cmd_tok = pick_cmd_token(rng, cmd_name)
    bools, valued = pick_scope_flags_for_set(rng, cmd_name, "USER", topo, allow_mismatch=False)
    use_F = rng.random() < 0.15
    if use_F:
        bools.append("F")
    if rng.random() < 0.28:
        bools.append("a")
    if rng.random() < 0.25:
        bools.append("o")
    if rng.random() < 0.15:
        bools.append("q")
    flags = format_flag_tokens(rng, bools, valued, add_dd=(rng.random() < 0.08))
    if rng.random() < 0.10:
        key = gen_array_key(rng, state["hot_keys"])
        return [cmd_tok, *flags, uname + b"[" + key + b"]", b"val"]
    if rng.random() < 0.10:
        return [cmd_tok, *flags, uname]
    if use_F and rng.random() < 0.012:
        val = b"##"
    else:
        val = gen_plain_string_val(rng, allow_hash=(not use_F))
    return [cmd_tok, *flags, uname, val]


def gen_step_set_hook(rng, topo, state):
    cmd_tok = pick_cmd_token(rng, "set-hook")
    sub = rng.random()
    if sub < 0.07:
        return [cmd_tok]
    if sub < 0.14:
        if rng.random() < 0.020:
            if rng.random() < 0.5:
                target = rng.choice(state["hot_user_hooks"]) if state["hot_user_hooks"] else b"@ev"
                return [cmd_tok, b"-E", b"-t", pick_target_arg(rng, topo), target]
            return [cmd_tok, b"-E", b"@unregistered-event"]
        roll = rng.randrange(7)
        if roll < 2:
            return [cmd_tok, b"-E"]
        if roll < 4:
            return [cmd_tok, b"-E", b"@a", b"@b"]
        return [cmd_tok, b"-E", b"not-user"]
    if sub < 0.1415:
        bools = []
        valued = []
        if rng.random() < 0.4:
            bools.append("g")
        if rng.random() < 0.3:
            bools.append("w")
        if rng.random() < 0.3:
            bools.append("p")
        if rng.random() < 0.4:
            valued.append(("t", pick_target_arg(rng, topo)))
        if rng.random() < 0.35:
            mname = rng.choice(state["hot_monitors"]) if state["hot_monitors"] else b"@mon"
            bools.append("u")
            spec = mname if rng.random() < 0.6 else (mname + b":%0:plain")
            valued.append(("B", spec))
            return [cmd_tok, *format_flag_tokens(rng, bools, valued)]
        if rng.random() < 0.3:
            bools.append("T")
        if rng.random() < 0.25:
            bools.append("a")
        mname = rng.choice((b"@mon", b"@mon2", b"@watch"))
        if rng.random() < 0.72:
            pid0 = topo["panes"][0]
            wid0 = topo["windows"][0]
            spec = rng.choice(
                (
                    mname + b"::plain",
                    mname + f":%{pid0}:ok".encode("ascii"),
                    mname + b":%*:allp",
                    mname + f":@{wid0}:w".encode("ascii"),
                    mname + b":@*:allw",
                    mname + b":%1junk:tail:extra",
                )
            )
            if mname not in state["hot_monitors"]:
                state["hot_monitors"].append(mname)
        else:
            spec = rng.choice((b"mon::plain", mname + b":%x:bad", mname + b":bad", mname))
        valued.append(("B", spec))
        flags = format_flag_tokens(rng, bools, valued)
        mode = rng.randrange(3)
        if mode == 0:
            return [cmd_tok, *flags]
        if mode == 1:
            return [cmd_tok, *flags, rng.choice(HARMLESS_HOOK_CMDS)]
        return [cmd_tok, *flags, b"display-message ok", b"extra"]
    if sub < 0.1430:
        bools = ["R"]
        valued = []
        if rng.random() < 0.5:
            valued.append(("t", pick_target_arg(rng, topo)))
        pool = [b"no-such-hook", b"escape-time", b"@unreg"]
        if state["hot_hooks"]:
            pool.extend(h[0].encode("ascii") for h in state["hot_hooks"])
        if state["hot_user_hooks"]:
            pool.extend(state["hot_user_hooks"])
        hname = rng.choice(pool)
        flags = format_flag_tokens(rng, bools, valued)
        if rng.random() < 0.2:
            return [cmd_tok, *flags, hname, b"ignored-extra"]
        return [cmd_tok, *flags, hname]
    if sub < 0.62:
        uname = rng.choice(state["hot_user_hooks"]) if (state["hot_user_hooks"] and rng.random() < 0.5) else rng.choice((b"@uh1", b"@uh2", b"@ev", b"@ping"))
        if uname not in state["hot_user_hooks"]:
            state["hot_user_hooks"].append(uname)
        if uname not in state["hot_users"]:
            state["hot_users"].append(uname)
        bools, valued = pick_scope_flags_for_set(rng, "set-hook", "USER", topo)
        if rng.random() < 0.25:
            bools.append("a")
        if rng.random() < 0.25:
            bools.append("u")
        flags = format_flag_tokens(rng, bools, valued)
        if "u" in bools:
            return [cmd_tok, *flags, uname]
        val = rng.choice(HARMLESS_HOOK_CMDS) if rng.random() < 0.75 else rng.choice(INVALID_CMDS)
        return [cmd_tok, *flags, uname, val]
    is_armed = False
    if rng.random() < 0.003:
        opt_row = rng.choice(ARMED_HOOKS)
        is_armed = True
    elif state["hot_hooks"] and rng.random() < 0.45:
        opt_row = rng.choice(state["hot_hooks"])
    else:
        opt_row = rng.choice(SAFE_HOOKS)
    if not is_armed and opt_row not in state["hot_hooks"]:
        state["hot_hooks"].append(opt_row)
    bools, valued = pick_scope_flags_for_set(rng, "set-hook", opt_row[2], topo)
    if rng.random() < 0.30:
        bools.append("a")
    if rng.random() < 0.22:
        bools.append("u")
    opt_arg = pick_opt_spelling(rng, opt_row)
    if rng.random() < 0.55:
        key = gen_array_key(rng, state["hot_keys"])
        if key not in state["hot_keys"]:
            state["hot_keys"].append(key)
        opt_arg = opt_arg + b"[" + key + b"]"
    flags = format_flag_tokens(rng, bools, valued)
    if "u" in bools and rng.random() < 0.8:
        return [cmd_tok, *flags, opt_arg]
    val = gen_command_val(rng, for_hook=True, hot_aliases=state["hot_aliases"])
    return [cmd_tok, *flags, opt_arg, val]


def gen_step_unset(rng, topo, state):
    roll = rng.random()
    if roll < 0.30:
        opt_row = rng.choice(SAFE_WIN_PANE_OPTIONS)
        cmd_tok = pick_cmd_token(rng, "set-option")
        bools = ["U"]
        if rng.random() < 0.40:
            bools.append("g")
        if rng.random() < 0.35:
            bools.append("w")
        if rng.random() < 0.20:
            bools.append("o")
        if rng.random() < 0.15:
            bools.append("u")
        if rng.random() < 0.15:
            bools.append("q")
        valued = []
        if rng.random() < 0.75:
            if "g" in bools:
                if rng.random() < 0.025:
                    s0 = topo["session_names"][0]
                    bad_t = rng.choice(
                        (
                            b"%999",
                            b"@999",
                            b"$99",
                            b"nosuch",
                            b"nosuch:0",
                            b"nosuch:0.0",
                            f"{s0}:99".encode("ascii"),
                        )
                    )
                    valued.append(("t", bad_t))
                elif rng.random() < 0.50:
                    valued.append(("t", pick_target_arg(rng, topo, allow_bad=False)))
                else:
                    valued.append(("t", f"@{rng.choice(topo['windows'])}".encode("ascii")))
            elif rng.random() < 0.50:
                valued.append(("t", pick_target_arg(rng, topo)))
            else:
                valued.append(("t", f"@{rng.choice(topo['windows'])}".encode("ascii")))
        opt_arg = pick_opt_spelling(rng, opt_row)
        if "IS_ARRAY" in opt_row[3] and rng.random() < 0.5:
            key = gen_array_key(rng, state["hot_keys"])
            opt_arg = opt_arg + b"[" + key + b"]"
        flags = format_flag_tokens(rng, bools, valued)
        return [cmd_tok, *flags, opt_arg]
    if roll < 0.55 and state["hot_users"]:
        uname = rng.choice(state["hot_users"])
        cmd_name = "set-window-option" if rng.random() < 0.2 else "set-option"
        cmd_tok = pick_cmd_token(rng, cmd_name)
        use_U = cmd_name == "set-option" and rng.random() < 0.25
        bools, valued = pick_scope_flags_for_set(
            rng, cmd_name, "USER", topo, allow_bad=(not use_U)
        )
        bools.append("U" if use_U else "u")
        if rng.random() < 0.20:
            bools.append("o")
        return [cmd_tok, *format_flag_tokens(rng, bools, valued), uname]
    pool = state["hot_arrays"] + state["hot_scalars"] + state["hot_hooks"]
    opt_row = rng.choice(pool) if (pool and rng.random() < 0.75) else rng.choice(SAFE_OPTIONS)
    cmd_name = "set-window-option" if rng.random() < 0.2 else "set-option"
    cmd_tok = pick_cmd_token(rng, cmd_name)
    bools, valued = pick_scope_flags_for_set(rng, cmd_name, opt_row[2], topo)
    bools.append("u")
    if rng.random() < 0.20:
        bools.append("o")
    if rng.random() < 0.15:
        bools.append("q")
    opt_arg = pick_opt_spelling(rng, opt_row)
    if "IS_ARRAY" in opt_row[3] and rng.random() < 0.55:
        key = gen_array_key(rng, state["hot_keys"])
        opt_arg = opt_arg + b"[" + key + b"]"
    flags = format_flag_tokens(rng, bools, valued)
    if rng.random() < 0.15:
        return [cmd_tok, *flags, opt_arg, b"ignored-val"]
    return [cmd_tok, *flags, opt_arg]


def gen_step_show(rng, topo, state):
    cmd_name = rng.choices(
        ("show-options", "show-window-options", "show-hooks"),
        weights=(60, 20, 20),
    )[0]
    cmd_tok = pick_cmd_token(rng, cmd_name)
    bools = []
    valued = []
    if cmd_name == "show-options":
        for ch, prob in (("s", 0.22), ("g", 0.35), ("w", 0.30), ("p", 0.25), ("A", 0.40), ("H", 0.35), ("v", 0.35), ("q", 0.20)):
            if rng.random() < prob:
                bools.append(ch)
        if rng.random() < 0.0015:
            valued.append(("F", rng.choice((b"PLAIN", b"", b"item-line"))))
    elif cmd_name == "show-window-options":
        if rng.random() < 0.45:
            bools.append("g")
        if rng.random() < 0.40:
            bools.append("v")
        if rng.random() < 0.0015:
            valued.append(("F", rng.choice((b"PLAIN", b""))))
    else:
        for ch, prob in (("g", 0.40), ("w", 0.30), ("p", 0.25), ("B", 0.004)):
            if rng.random() < prob:
                bools.append(ch)
        if rng.random() < 0.0015:
            valued.append(("F", rng.choice((b"HOOK", b""))))
    if rng.random() < 0.60:
        valued.append(("t", pick_target_arg(rng, topo)))
    flags = format_flag_tokens(rng, bools, valued)
    if rng.random() < 0.40:
        return [cmd_tok, *flags]
    roll = rng.random()
    if roll < 0.30:
        if state["hot_users"] and rng.random() < 0.7:
            opt_arg = rng.choice(state["hot_users"])
        else:
            opt_arg = rng.choice(USER_OPT_POOL).encode("utf-8")
        if rng.random() < 0.15:
            opt_arg = opt_arg + b"[" + gen_array_key(rng, state["hot_keys"]) + b"]"
        return [cmd_tok, *flags, opt_arg]
    if cmd_name == "show-hooks" and roll < 0.70:
        opt_row = (
            rng.choice(state["hot_hooks"])
            if (state["hot_hooks"] and rng.random() < 0.55)
            else rng.choice(SAFE_HOOKS)
        )
    else:
        pool = state["hot_scalars"] + state["hot_arrays"] + state["hot_hooks"]
        opt_row = rng.choice(pool) if (pool and rng.random() < 0.55) else rng.choice(OPTIONS_TABLE)
    opt_arg = pick_opt_spelling(rng, opt_row)
    if ("IS_ARRAY" in opt_row[3] and rng.random() < 0.50) or (rng.random() < 0.12):
        opt_arg = opt_arg + b"[" + gen_array_key(rng, state["hot_keys"]) + b"]"
    return [cmd_tok, *flags, opt_arg]


def gen_step_errors_edge(rng, topo, state):
    kind = rng.randrange(8)
    if kind == 0:
        cmd_name = rng.choice(("set-option", "set-window-option", "show-options", "show-window-options", "show-hooks"))
        cmd_tok = pick_cmd_token(rng, cmd_name)
        pref = rng.choice(AMBIGUOUS_OPT_PREFIXES).encode("ascii")
        if rng.random() < 0.25:
            pref = pref + b"[0]"
        q = [b"-q"] if (cmd_name in ("set-option", "set-window-option", "show-options") and rng.random() < 0.35) else []
        if cmd_name.startswith("set"):
            return [cmd_tok, *q, b"-g", pref, b"1"]
        return [cmd_tok, *q, b"-g", pref]
    if kind == 1:
        cmd_name = rng.choice(("set-option", "set-window-option", "set-hook", "show-options", "show-window-options", "show-hooks"))
        cmd_tok = pick_cmd_token(rng, cmd_name)
        name = rng.choice(UNKNOWN_OPT_NAMES).encode("ascii")
        q = [b"-q"] if (cmd_name in ("set-option", "set-window-option", "show-options") and rng.random() < 0.35) else []
        if cmd_name.startswith("set"):
            return [cmd_tok, *q, name, b"val"]
        return [cmd_tok, *q, name]
    if kind == 2:
        cmd_name = rng.choice(("set-option", "set-window-option", "show-options", "show-window-options"))
        cmd_tok = pick_cmd_token(rng, cmd_name)
        bad_opt = rng.choice(MALFORMED_OPT_NAMES).encode("ascii")
        q = [b"-q"] if (cmd_name != "show-window-options" and rng.random() < 0.45) else []
        scope_flag = b"-g" if "window" in cmd_name else b"-s"
        if cmd_name.startswith("set"):
            return [cmd_tok, *q, scope_flag, bad_opt, b"val"]
        return [cmd_tok, *q, scope_flag, bad_opt]
    if kind == 3:
        cmd_name = rng.choice(("set-option", "set-window-option", "set-hook", "show-options", "show-window-options", "show-hooks"))
        cmd_tok = pick_cmd_token(rng, cmd_name)
        bad_flag = rng.choice((b"-Z", b"-?", b"-U", b"-s", b"-p", b"-A", b"-v"))
        if bad_flag == b"-U" and cmd_name == "set-option":
            bad_flag = b"-Z"
        if bad_flag in (b"-s", b"-p") and cmd_name in ("set-option", "show-options"):
            bad_flag = b"-Z"
        if bad_flag == b"-p" and cmd_name in ("set-hook", "show-hooks"):
            bad_flag = b"-Z"
        if bad_flag in (b"-A", b"-v") and cmd_name == "show-options":
            bad_flag = b"-Z"
        if bad_flag == b"-v" and cmd_name == "show-window-options":
            bad_flag = b"-Z"
        return [cmd_tok, bad_flag, b"status"]
    if kind == 4:
        return rng.choice(
            (
                [b"set-option"],
                [b"set-window-option"],
                [b"set-option", b"-g", b"status", b"on", b"extra"],
                [b"show-options", b"-g", b"status", b"extra"],
                [b"show-options", b"-t"],
                [b"show-options", b"-F"],
                [b"set-hook", b"-B"],
                [b"set-option", b"-t"],
            )
        )
    if kind == 5:
        s0 = topo["session_names"][0]
        target = rng.choice(
            (
                f"{s0}:99".encode("ascii"),
                f"{s0}:0.99".encode("ascii"),
                b"%999",
                b"@999",
                b"$99",
                b"nosuch",
                b"",
            )
        )
        cmd_name = rng.choice(("set-option", "set-window-option", "show-options", "show-window-options"))
        cmd_tok = pick_cmd_token(rng, cmd_name)
        opt_row = rng.choice(SAFE_SCALARS)
        q = [b"-q"] if (cmd_name != "show-window-options" and rng.random() < 0.30) else []
        extra = [b"-p"] if (cmd_name in ("set-option", "show-options") and rng.random() < 0.4) else []
        if cmd_name.startswith("set"):
            return [cmd_tok, *q, *extra, b"-t", target, opt_row[0].encode("ascii"), gen_scalar_val(rng, opt_row)]
        if rng.random() < 0.4:
            return [cmd_tok, *q, *extra, b"-t", target]
        return [cmd_tok, *q, *extra, b"-t", target, opt_row[0].encode("ascii")]
    if kind == 6:
        cmd_tok = pick_cmd_token(rng, "set-option")
        t1 = pick_target_arg(rng, topo)
        t2 = pick_target_arg(rng, topo)
        opt_row = rng.choice(SAFE_SCALARS)
        return [cmd_tok, b"-t", t1, b"-t", t2, opt_row[0].encode("ascii"), gen_scalar_val(rng, opt_row)]
    opt_row = rng.choice(SAFE_BY_KIND["IS_STYLE"] + SAFE_BY_KIND["IS_COLOUR"])
    cmd_tok = pick_cmd_token(rng, "set-option")
    t_arg = f"${rng.choice(topo['sessions'])}".encode("ascii") if opt_row[2] == "SESSION" else f"@{rng.choice(topo['windows'])}".encode("ascii")
    bad_val = rng.choice(STYLE_INVALID_VALUES) if opt_row[3] == "IS_STYLE" else rng.choice(INVALID_COLOURS)
    return [cmd_tok, b"-q", b"-t", t_arg, opt_row[0].encode("ascii"), bad_val]


STEP_GEN_MAP = {
    "set_scalar": gen_step_set_scalar,
    "set_array": gen_step_set_array,
    "set_user": gen_step_set_user,
    "set_hook": gen_step_set_hook,
    "unset": gen_step_unset,
    "show": gen_step_show,
    "errors_edge": gen_step_errors_edge,
}


def available_valid_shells(prog_name=b"tmux"):
    valid = [p for p in SHELL_CANDIDATES if checkshell(p, prog_name)]
    return valid or [b"/bin/sh"]


def load_known_rules(path):
    if not path:
        return []
    data = json.loads(Path(path).read_text(encoding="utf-8"))
    if not isinstance(data, list):
        raise ValueError("skip-known file must contain a JSON list")
    return data


def step_features(argv):
    tokens = parse_first_command_argv(argv)
    entry, has_t, t_val, pos = classify_argv(argv)
    cmd_name = entry[0] if entry is not None else None
    flags = set()
    if entry is not None:
        booleans, valued = CMD_FLAGS[cmd_name]
        idx = 1
        while idx < len(tokens):
            tok = tokens[idx]
            if tok == b"--":
                flags.add("--")
                break
            if len(tok) < 2 or tok[0] != 45:
                break
            p = 1
            bad = False
            while p < len(tok):
                ch = chr(tok[p])
                if ch in valued:
                    flags.add(ch)
                    if p + 1 == len(tok) and idx + 1 < len(tokens):
                        idx += 1
                    break
                if ch in booleans:
                    flags.add(ch)
                    p += 1
                else:
                    flags.add(ch)
                    bad = True
                    break
            if bad:
                break
            idx += 1
    opt_raw = pos[0] if pos else None
    val_raw = pos[1] if len(pos) >= 2 else None
    opt_text = opt_raw.decode("utf-8", "surrogateescape") if opt_raw is not None else ""
    val_text = val_raw.decode("utf-8", "surrogateescape") if val_raw is not None else ""
    has_key = opt_raw is not None and b"[" in opt_raw and b"]" in opt_raw
    malformed = opt_raw is not None and is_malformed_option_name(opt_raw)
    matched = None
    opt_type = None
    if opt_raw is not None and not malformed:
        base = opt_text.split("[", 1)[0]
        if base.startswith("@"):
            opt_type = "USER"
        else:
            m, _ = match_option_base(base)
            if m is not None:
                matched = m
                row = OPTION_BY_NAME[m]
                opt_type = row[1] + ("|" + row[3] if row[3] else "")
    return {
        "cmd": cmd_name,
        "flags": flags,
        "has_t": has_t,
        "target": t_val.decode("utf-8", "surrogateescape") if t_val is not None else "",
        "pos_count": len(pos),
        "opt_raw": opt_raw,
        "opt_text": opt_text,
        "val_raw": val_raw,
        "val_text": val_text,
        "has_key": has_key,
        "malformed": malformed,
        "option": matched,
        "option_type": opt_type,
        "argv_text": " ".join(tok.decode("utf-8", "surrogateescape") for tok in argv),
        "argv_hex": [tok.hex() for tok in argv],
    }


def step_matches_rule(feat, rule):
    if rule.get("kind", "skip_step") != "skip_step":
        return False
    if "cmds" in rule and feat["cmd"] not in rule["cmds"]:
        return False
    if "flags_any" in rule and not any(f in feat["flags"] for f in rule["flags_any"]):
        return False
    if "flags_all" in rule and not all(f in feat["flags"] for f in rule["flags_all"]):
        return False
    if "flags_none" in rule and any(f in feat["flags"] for f in rule["flags_none"]):
        return False
    if "options" in rule and feat["option"] not in rule["options"]:
        return False
    if "option_types" in rule and feat["option_type"] not in rule["option_types"]:
        return False
    if "has_key" in rule and feat["has_key"] != rule["has_key"]:
        return False
    if "malformed_name" in rule and feat["malformed"] != rule["malformed_name"]:
        return False
    if "missing_value" in rule and (feat["val_raw"] is None) != rule["missing_value"]:
        return False
    if "min_pos" in rule and feat["pos_count"] < rule["min_pos"]:
        return False
    if "max_pos" in rule and feat["pos_count"] > rule["max_pos"]:
        return False
    if "has_t" in rule and feat["has_t"] != rule["has_t"]:
        return False
    if "target_regex" in rule and not re.search(rule["target_regex"], feat["target"], re.S):
        return False
    if "name_regex" in rule and not re.search(rule["name_regex"], feat["opt_text"], re.S):
        return False
    if "value_regex" in rule and (
        feat["val_raw"] is None or not re.search(rule["value_regex"], feat["val_text"], re.S)
    ):
        return False
    if "value_hex_regex" in rule and (
        feat["val_raw"] is None or not re.search(rule["value_hex_regex"], feat["val_raw"].hex(), re.S)
    ):
        return False
    if "argv_regex" in rule and not re.search(rule["argv_regex"], feat["argv_text"], re.S):
        return False
    if "any_arg_regex" in rule:
        pat = rule["any_arg_regex"]
        if not any(
            re.search(pat, bytes.fromhex(h).decode("utf-8", "surrogateescape"), re.S)
            for h in feat["argv_hex"]
        ):
            return False
    if "any_arg_non_utf8" in rule:
        has_bad = False
        for h in feat["argv_hex"]:
            try:
                bytes.fromhex(h).decode("utf-8")
            except UnicodeDecodeError:
                has_bad = True
                break
        if has_bad != rule["any_arg_non_utf8"]:
            return False
    return True


def step_is_skipped(argv, known_rules):
    if not known_rules:
        return None
    feat = step_features(argv)
    for rule in known_rules:
        if step_matches_rule(feat, rule):
            return rule.get("id", "known")
    return None


def mismatch_is_known(mismatch, known_rules):
    if not known_rules or mismatch is None:
        return None
    tm = mismatch.get("tmux") or {}
    md = mismatch.get("model") or {}
    tm_out = (tm.get("stdout") or {}).get("text", "")
    tm_err = (tm.get("stderr") or {}).get("text", "")
    md_err = (md.get("error") or {}).get("text", "")
    md_out = "".join(ln.get("text", "") + "\n" for ln in md.get("lines", []))
    argv_list = mismatch.get("argv", [])
    argv_text = " ".join(argv_list)
    for rule in known_rules:
        if rule.get("kind") != "skip_mismatch":
            continue
        if "phase" in rule and mismatch.get("phase") != rule["phase"]:
            continue
        if "tmux_stderr_regex" in rule and not re.search(rule["tmux_stderr_regex"], tm_err, re.S):
            continue
        if "model_error_regex" in rule and not re.search(rule["model_error_regex"], md_err, re.S):
            continue
        if "tmux_stdout_regex" in rule and not re.search(rule["tmux_stdout_regex"], tm_out, re.S):
            continue
        if "model_stdout_regex" in rule and not re.search(rule["model_stdout_regex"], md_out, re.S):
            continue
        if "argv_regex" in rule and not re.search(rule["argv_regex"], argv_text, re.S):
            continue
        return rule.get("id", "known")
    return None


def generate_random_sequence(seq_index, seed, max_steps, valid_shells, known_rules=()):
    rng = random.Random(seed)
    n_sessions = rng.randint(1, 3)
    topo_spec = []
    sessions = []
    session_names = []
    windows = []
    panes = []
    session_win_counts = {}
    win_pane_counts = {}
    win_id = 0
    pane_id = 0
    for si in range(n_sessions):
        s_name = f"s{si}"
        sessions.append(str(si))
        session_names.append(s_name)
        n_wins = rng.randint(1, 3)
        session_win_counts[s_name] = n_wins
        wp_counts = []
        for wi in range(n_wins):
            n_panes = rng.randint(1, 3)
            wp_counts.append(n_panes)
            win_pane_counts[(s_name, wi)] = n_panes
            windows.append(str(win_id))
            for _ in range(n_panes):
                panes.append(str(pane_id))
                pane_id += 1
            win_id += 1
        topo_spec.append((s_name, wp_counts))
    topo = {
        "sessions": sessions,
        "session_names": session_names,
        "windows": windows,
        "panes": panes,
        "session_win_counts": session_win_counts,
        "win_pane_counts": win_pane_counts,
    }
    if rng.random() < 0.10:
        shell_path = "/nonexistent/tmuxspec-startup-shell"
    else:
        shell_path = rng.choice(valid_shells).decode("utf-8")
    visual, editor = rng.choice(EDITOR_PROFILES)
    skip_setups = [r for r in known_rules if r.get("kind") == "skip_setup"]
    for rule in skip_setups:
        if rule.get("editor_empty") and (visual == "" or (visual is None and editor == "")):
            visual, editor = None, None
        if rule.get("visual_set") and visual is not None:
            visual = None
        if rule.get("editor_set") and (visual is not None or editor is not None):
            visual, editor = None, None
    state = {
        "hot_scalars": [],
        "hot_arrays": [],
        "hot_hooks": [],
        "hot_users": [],
        "hot_user_hooks": [],
        "hot_monitors": [],
        "hot_keys": [],
        "hot_aliases": [],
    }
    steps = []
    for _ in range(max_steps):
        for _attempt in range(80):
            category = pick_weighted(rng, STEP_CATEGORIES)
            argv = STEP_GEN_MAP[category](rng, topo, state)
            argv = [bytes(b for b in tok if b != 0) for tok in argv]
            if step_is_skipped(argv, known_rules) is None:
                steps.append({"category": category, "argv": argv})
                break
    return {
        "index": seq_index,
        "seed": seed,
        "shell": shell_path,
        "visual": visual,
        "editor": editor,
        "extra_env": {"TMUXSPEC_VAR": "hello"},
        "topology": topo_spec,
        "steps": steps,
    }


def resolve_corpus_dir(corpus_arg):
    if corpus_arg:
        return Path(corpus_arg)
    if os.environ.get("TMUXSPEC_CORPUS"):
        return Path(os.environ["TMUXSPEC_CORPUS"])
    raise SystemExit("a bare --corpus needs TMUXSPEC_CORPUS, the directory that holds the scenario files")


def load_corpus_sequences(corpus_arg, known_rules=()):
    scenarios_dir = resolve_corpus_dir(corpus_arg)
    if scenarios_dir.is_file():
        files = [scenarios_dir]
        base = scenarios_dir.parent
    elif scenarios_dir.is_dir():
        files = sorted(scenarios_dir.rglob("*.txt"))
        base = scenarios_dir
    else:
        sys.exit(f"corpus path not found: {scenarios_dir}")
    sequences = []
    seq_index = 0
    for path in files:
        rel = str(path.relative_to(base))
        steps = []
        for lineno, raw in enumerate(path.read_text(errors="replace").splitlines(), 1):
            line = raw.strip()
            if not line or line.startswith("#") or line.startswith(DIRECTIVES) or OTHER_ONLY.match(line):
                continue
            for prefix in ("out:", "err:", "tmux-only:"):
                if line.startswith(prefix):
                    line = line[len(prefix) :].strip()
                    break
            if not line or line.startswith(("fmt:", "out:", "err:")):
                continue
            try:
                toks = shlex.split(line)
            except ValueError:
                toks = line.split()
            if not toks:
                continue
            argv = [tok.encode("utf-8") for tok in toks]
            if any(b"\x00" in tok for tok in argv):
                continue
            if argv[0] not in CMD_LOOKUP:
                continue
            if step_is_skipped(argv, known_rules) is not None:
                continue
            steps.append({"source": f"{rel}:{lineno}", "category": "corpus", "argv": argv})
        if steps:
            sequences.append(
                {
                    "index": seq_index,
                    "source": rel,
                    "shell": "/bin/sh",
                    "visual": None,
                    "editor": None,
                    "extra_env": {},
                    "topology": [("w", [2, 1])],
                    "steps": steps,
                }
            )
            seq_index += 1
    return sequences, scenarios_dir


def run_sequence(tmux_bin, model, tmux_only, seq, base_shells, worker_tag, known_rules=()):
    prog_name = os.path.basename(tmux_bin).encode("utf-8")
    sock_name = f"opt-{os.getpid()}-{worker_tag}-{seq['index']}"
    with tempfile.TemporaryDirectory(prefix="tmuxspec-opt-") as scratch_dir:
        server = TmuxServer(
            tmux_bin,
            sock_name,
            scratch_dir,
            seq["shell"],
            seq["visual"],
            seq["editor"],
            extra_env=seq.get("extra_env"),
        )
        try:
            server.build_topology(seq["topology"])
            announced_shells = set(base_shells)
            if checkshell(server.shell_bytes, prog_name):
                announced_shells.add(server.shell_bytes)
            if model is not None:
                try:
                    model.setup_world(
                        server.shell_bytes,
                        server.editor_bytes,
                        server.env_items,
                        sorted(announced_shells),
                        server.sessions,
                        server.windows,
                        server.panes,
                    )
                except (OSError, RuntimeError, ValueError) as exc:
                    model.restart()
                    return {
                        "seq": seq,
                        "setup": {
                            "shell": server.shell_bytes.decode("utf-8", "replace"),
                            "visual": seq["visual"],
                            "editor": seq["editor"],
                            "sessions": server.sessions,
                            "windows": server.windows,
                            "panes": server.panes,
                        },
                        "steps_compared": 0,
                        "dumps_compared": 0,
                        "tmux_ok": 0,
                        "tmux_error": 0,
                        "ub_tolerated": 0,
                        "server_gone": False,
                        "mismatch": {
                            "phase": "setup",
                            "step_index": -1,
                            "prefix": [],
                            "argv": [],
                            "target": ["-", "-", "-"],
                            "tmux": None,
                            "model": {"protocol_error": str(exc)},
                        },
                        "step_records": [],
                    }
            setup_info = {
                "shell": server.shell_bytes.decode("utf-8", "replace"),
                "visual": seq["visual"],
                "editor": seq["editor"],
                "sessions": list(server.sessions),
                "windows": list(server.windows),
                "panes": list(server.panes),
            }
            prefix = []
            step_records = []
            steps_compared = 0
            dumps_compared = 0
            tmux_ok = 0
            tmux_error = 0
            ub_tolerated = 0
            for step_idx, step in enumerate(seq["steps"]):
                argv = step["argv"]
                cmd_entry, has_t, t_val, pos_args = classify_argv(argv)
                find_kind = cmd_entry[6] if cmd_entry is not None else "pane"
                mutates = cmd_entry[5] if cmd_entry is not None else True
                if model is not None and len(pos_args) >= 2:
                    opt_base = pos_args[0].decode("utf-8", "replace").split("[", 1)[0]
                    matched_name, _ = match_option_base(opt_base)
                    if matched_name == "default-shell":
                        cand = pos_args[1]
                        if cand not in announced_shells and checkshell(cand, prog_name):
                            try:
                                model.add_shell(cand)
                                announced_shells.add(cand)
                            except (OSError, RuntimeError, ValueError):
                                pass
                target = server.resolve_target(has_t, t_val, find_kind)
                if target is None:
                    return {
                        "seq": seq,
                        "setup": setup_info,
                        "steps_compared": steps_compared,
                        "dumps_compared": dumps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_error": tmux_error,
                        "ub_tolerated": ub_tolerated,
                        "server_gone": True,
                        "server_gone_step": step_idx,
                        "prefix": prefix,
                        "mismatch": None,
                        "step_records": step_records,
                    }
                tmux_ans = server.run(argv)
                prefix_item = {
                    "step_index": step_idx,
                    "category": step["category"],
                    "target": list(target),
                    **serialize_argv(argv),
                }
                if "source" in step:
                    prefix_item["source"] = step["source"]
                prefix.append(prefix_item)
                if not server.alive():
                    return {
                        "seq": seq,
                        "setup": setup_info,
                        "steps_compared": steps_compared,
                        "dumps_compared": dumps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_error": tmux_error,
                        "ub_tolerated": ub_tolerated,
                        "server_gone": True,
                        "server_gone_step": step_idx,
                        "prefix": prefix,
                        "mismatch": None,
                        "step_records": step_records,
                    }
                if tmux_ans["exit"] == 0 and tmux_ans["stderr"] == b"":
                    tmux_ok += 1
                else:
                    tmux_error += 1
                if tmux_only:
                    step_records.append(
                        {
                            "step_index": step_idx,
                            "category": step["category"],
                            **({"source": step["source"]} if "source" in step else {}),
                            "target": list(target),
                            **serialize_argv(argv),
                            "tmux": serialize_tmux_answer(tmux_ans),
                        }
                    )
                    if mutates:
                        for _, dump_argv, _ in server.dump_plan:
                            dump_res = server.run(dump_argv)
                            if dump_res["exit"] != 0 and not server.alive():
                                return {
                                    "seq": seq,
                                    "setup": setup_info,
                                    "steps_compared": steps_compared,
                                    "dumps_compared": dumps_compared,
                                    "tmux_ok": tmux_ok,
                                    "tmux_error": tmux_error,
                                    "ub_tolerated": ub_tolerated,
                                    "server_gone": True,
                                    "server_gone_step": step_idx,
                                    "prefix": prefix,
                                    "mismatch": None,
                                    "step_records": step_records,
                                }
                            dumps_compared += 1
                    continue
                try:
                    model_ans = model.run_step(target, argv)
                except (OSError, RuntimeError, ValueError) as exc:
                    model_ans = {"protocol_error": str(exc)}
                    model.restart()
                if model_ans.get("outside"):
                    return {
                        "seq": seq,
                        "setup": setup_info,
                        "steps_compared": steps_compared,
                        "dumps_compared": dumps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_error": tmux_error,
                        "ub_tolerated": ub_tolerated,
                        "outside": {
                            "step_index": step_idx,
                            "category": step["category"],
                            "target": list(target),
                            **serialize_argv(argv),
                        },
                        "server_gone": False,
                        "mismatch": None,
                        "known_skipped": None,
                        "step_records": step_records,
                    }
                steps_compared += 1
                matched, used_ub = answers_match(tmux_ans, model_ans)
                if used_ub:
                    ub_tolerated += 1
                if not matched:
                    mismatch_obj = {
                        "phase": "step",
                        "dump_spec": None,
                        "step_index": step_idx,
                        "prefix": prefix,
                        "target": list(target),
                        **serialize_argv(argv, always_hex=True),
                        "tmux": serialize_tmux_answer(tmux_ans, always_hex=True),
                        "model": serialize_model_answer(model_ans, always_hex=True),
                    }
                    known_id = mismatch_is_known(mismatch_obj, known_rules)
                    return {
                        "seq": seq,
                        "setup": setup_info,
                        "steps_compared": steps_compared,
                        "dumps_compared": dumps_compared,
                        "tmux_ok": tmux_ok,
                        "tmux_error": tmux_error,
                        "ub_tolerated": ub_tolerated,
                        "outside": None,
                        "server_gone": False,
                        "mismatch": None if known_id is not None else mismatch_obj,
                        "known_skipped": (
                            {"rule": known_id, **mismatch_obj} if known_id is not None else None
                        ),
                        "step_records": step_records,
                    }
                if mutates:
                    for spec_name, dump_argv, dump_target in server.dump_plan:
                        dump_tmux = server.run(dump_argv)
                        if dump_tmux["exit"] != 0 and not server.alive():
                            return {
                                "seq": seq,
                                "setup": setup_info,
                                "steps_compared": steps_compared,
                                "dumps_compared": dumps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_error": tmux_error,
                                "ub_tolerated": ub_tolerated,
                                "outside": None,
                                "server_gone": True,
                                "server_gone_step": step_idx,
                                "prefix": prefix,
                                "mismatch": None,
                                "known_skipped": None,
                                "step_records": step_records,
                            }
                        try:
                            dump_model = model.run_step(dump_target, dump_argv)
                        except (OSError, RuntimeError, ValueError) as exc:
                            dump_model = {"protocol_error": str(exc)}
                            model.restart()
                        if dump_model.get("outside"):
                            return {
                                "seq": seq,
                                "setup": setup_info,
                                "steps_compared": steps_compared,
                                "dumps_compared": dumps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_error": tmux_error,
                                "ub_tolerated": ub_tolerated,
                                "outside": {
                                    "step_index": step_idx,
                                    "phase": "dump",
                                    "dump_spec": spec_name,
                                    "target": list(dump_target),
                                    **serialize_argv(dump_argv),
                                },
                                "server_gone": False,
                                "mismatch": None,
                                "known_skipped": None,
                                "step_records": step_records,
                            }
                        dumps_compared += 1
                        dump_matched, _ = answers_match(dump_tmux, dump_model)
                        if not dump_matched:
                            mismatch_obj = {
                                "phase": "dump",
                                "dump_spec": spec_name,
                                "step_index": step_idx,
                                "prefix": prefix,
                                "target": list(dump_target),
                                **serialize_argv(dump_argv, always_hex=True),
                                "tmux": serialize_tmux_answer(dump_tmux, always_hex=True),
                                "model": serialize_model_answer(dump_model, always_hex=True),
                            }
                            known_id = mismatch_is_known(mismatch_obj, known_rules)
                            return {
                                "seq": seq,
                                "setup": setup_info,
                                "steps_compared": steps_compared,
                                "dumps_compared": dumps_compared,
                                "tmux_ok": tmux_ok,
                                "tmux_error": tmux_error,
                                "ub_tolerated": ub_tolerated,
                                "outside": None,
                                "server_gone": False,
                                "mismatch": None if known_id is not None else mismatch_obj,
                                "known_skipped": (
                                    {"rule": known_id, **mismatch_obj}
                                    if known_id is not None
                                    else None
                                ),
                                "step_records": step_records,
                            }
            return {
                "seq": seq,
                "setup": setup_info,
                "steps_compared": steps_compared,
                "dumps_compared": dumps_compared,
                "tmux_ok": tmux_ok,
                "tmux_error": tmux_error,
                "ub_tolerated": ub_tolerated,
                "outside": None,
                "server_gone": False,
                "mismatch": None,
                "known_skipped": None,
                "step_records": step_records,
            }
        finally:
            server.stop()


def run_worker(job):
    tmux_bin, model_exe, tmux_only, chunk, worker_tag, known_rules = job
    prog_name = os.path.basename(tmux_bin).encode("utf-8")
    base_shells = available_valid_shells(prog_name)
    model = None if tmux_only else Model(model_exe)
    records = []
    try:
        for seq in chunk:
            rec = run_sequence(
                tmux_bin, model, tmux_only, seq, base_shells, worker_tag, known_rules
            )
            records.append(rec)
    finally:
        if model is not None:
            model.close()
    return records


def execute_sequences(sequences, tmux_bin, model_exe, tmux_only, jobs, known_rules=()):
    if not sequences:
        return []
    workers = max(1, min(jobs, len(sequences)))
    chunks = [sequences[i::workers] for i in range(workers)]
    all_records = []
    if workers == 1:
        all_records = run_worker((tmux_bin, model_exe, tmux_only, chunks[0], 0, known_rules))
    else:
        with concurrent.futures.ProcessPoolExecutor(workers) as pool:
            work = [
                (tmux_bin, model_exe, tmux_only, chunk, idx, known_rules)
                for idx, chunk in enumerate(chunks)
            ]
            for part in pool.map(run_worker, work):
                all_records.extend(part)
    all_records.sort(key=lambda rec: rec["seq"]["index"])
    return all_records


def summarize_and_write(mode, records, out_path, meta, tmux_only):
    n_seq = len(records)
    steps_compared = 0
    dumps_compared = 0
    tmux_ok = 0
    tmux_error = 0
    ub_tolerated = 0
    categories = {}
    error_counts = {}
    mismatches = []
    known_skipped = []
    outside_list = []
    server_gone = []
    results = []
    for rec in records:
        seq = rec["seq"]
        steps_compared += rec["steps_compared"]
        dumps_compared += rec["dumps_compared"]
        tmux_ok += rec["tmux_ok"]
        tmux_error += rec["tmux_error"]
        ub_tolerated += rec["ub_tolerated"]
        seq_meta = {"index": seq["index"], "setup": rec["setup"]}
        if "seed" in seq:
            seq_meta["seed"] = seq["seed"]
        if "source" in seq:
            seq_meta["source"] = seq["source"]
        if rec["server_gone"]:
            server_gone.append(
                {
                    **seq_meta,
                    "step_index": rec["server_gone_step"],
                    "prefix": rec["prefix"],
                }
            )
        if rec.get("outside") is not None:
            outside_list.append({**seq_meta, **rec["outside"]})
        if rec.get("known_skipped") is not None:
            known_skipped.append({**seq_meta, **rec["known_skipped"]})
        if rec["mismatch"] is not None:
            mismatches.append({**seq_meta, **rec["mismatch"]})
        if tmux_only:
            for st in rec["step_records"]:
                cat = st["category"]
                categories[cat] = categories.get(cat, 0) + 1
                tm = st["tmux"]
                if tm["exit"] != 0 or tm["stderr"]["text"]:
                    err_text = tm["stderr"]["text"].rstrip("\n")
                    error_counts[err_text] = error_counts.get(err_text, 0) + 1
            results.append(
                {
                    **seq_meta,
                    "server_gone": rec["server_gone"],
                    "steps": rec["step_records"],
                }
            )
        else:
            for st in seq["steps"]:
                cat = st["category"]
                categories[cat] = categories.get(cat, 0) + 1
    payload = {
        "mode": mode,
        "tmux_only": tmux_only,
        **meta,
        "sequences": n_seq,
        "steps_compared": steps_compared,
        "dumps_compared": dumps_compared,
        "tmux_ok": tmux_ok,
        "tmux_error": tmux_error,
        "ub_tolerated": ub_tolerated,
        "mismatched": len(mismatches),
        "known_skipped_count": len(known_skipped),
        "outside_count": len(outside_list),
        "server_gone_count": len(server_gone),
        "categories": categories,
        "mismatches": mismatches,
        "known_skipped": known_skipped,
        "outside": outside_list,
        "server_gone": server_gone,
    }
    if error_counts:
        payload["error_counts"] = dict(
            sorted(error_counts.items(), key=lambda kv: (-kv[1], kv[0]))
        )
    if tmux_only:
        payload["results"] = results
    out_path.write_text(json.dumps(payload, indent=1, ensure_ascii=False) + "\n", encoding="utf-8")
    if tmux_only:
        print(
            f"{mode}: {n_seq} sequences, {tmux_ok} accepted, {tmux_error} refused, "
            f"{len(server_gone)} ended the tmux server (tmux-only)"
        )
    else:
        extra = f", {len(known_skipped)} known-skipped" if known_skipped else ""
        print(
            f"{mode}: {n_seq} sequences, {steps_compared} steps compared, "
            f"{len(mismatches)} mismatched{extra}, {len(outside_list)} outside, "
            f"{len(server_gone)} ended the tmux server"
        )
    return bool(mismatches)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--tmux", default=shutil.which("tmux") or "tmux")
    parser.add_argument("--model", default=str(REPO / ".lake/build/bin/tmuxspec-options"))
    parser.add_argument("--tmux-only", action="store_true")
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--steps", type=int, default=60)
    parser.add_argument("--corpus", nargs="?", const="", default=None)
    parser.add_argument("--all-forms", action="store_true")
    parser.add_argument("--skip-known", default=None)
    parser.add_argument("--jobs", type=int, default=os.cpu_count() or 4)
    parser.add_argument("--out", default=str(REPO / "compat/results"))
    args = parser.parse_args()

    if not args.random and args.corpus is None:
        parser.error("specify --random N and/or --corpus")
    args.tmux, reference = check_reference(args.tmux)
    if not args.tmux_only and not Path(args.model).is_file():
        sys.exit(f"model executable not found: {args.model}")
    extra_rules = load_known_rules(args.skip_known)
    outside_path = None if args.all_forms else DEFAULT_OUTSIDE_FILE
    random_rules = load_known_rules(outside_path) + extra_rules
    corpus_rules = extra_rules

    out_dir = Path(args.out)
    out_dir.mkdir(parents=True, exist_ok=True)
    failed = False

    if args.random:
        prog_name = os.path.basename(args.tmux).encode("utf-8")
        valid_shells = available_valid_shells(prog_name)
        sequences = [
            generate_random_sequence(
                idx, args.seed + idx, args.steps, valid_shells, random_rules
            )
            for idx in range(args.random)
        ]
        records = execute_sequences(
            sequences, args.tmux, args.model, args.tmux_only, args.jobs, random_rules
        )
        bad = summarize_and_write(
            "random",
            records,
            out_dir / "options-random.json",
            {
                **reference,
                "seeds": [args.seed],
                "seed": args.seed,
                "steps_limit": args.steps,
                "all_forms": args.all_forms,
                "outside_file": str(outside_path) if outside_path else None,
                "skip_known": args.skip_known,
            },
            args.tmux_only,
        )
        failed = failed or bad

    if args.corpus is not None:
        sequences, scenarios_dir = load_corpus_sequences(args.corpus, corpus_rules)
        records = execute_sequences(
            sequences, args.tmux, args.model, args.tmux_only, args.jobs, corpus_rules
        )
        bad = summarize_and_write(
            "corpus",
            records,
            out_dir / "options-corpus.json",
            {**reference, "seeds": [], "scenarios_dir": str(scenarios_dir), "skip_known": args.skip_known},
            args.tmux_only,
        )
        failed = failed or bad

    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
