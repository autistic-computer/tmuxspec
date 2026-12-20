# Observing and Driving a tmux 3.8 Server State Machine

Target source: pinned tmux 3.8 (`NOTICE.md`). All source citations are relative to the pinned tmux 3.8 tree (`file:line`). Companion observer script: `compat/server_observe.py`.

---

## 1. Complete Deterministic State Dump

### 1.1 Wire Framing & Binary Safety

Every read-back command is invoked with `-u -N -L <private-sock> -f /dev/null`:

- `-u` sets `CLIENT_UTF8`, disabling `utf8_sanitize()` in `server-client.c:3244` so non-UTF-8 bytes in environment variables, option values, names, and titles survive unmodified instead of being mangled to `_`.
- `-N` sets `CLIENT_NOSTART`, ensuring a probe never spawns a replacement server if the server has exited.
- Length-prefixed framing `#{n:X}:#{X}` uses `strlen(value)` in raw bytes (`format.c:6665-6668`). Combined with fixed record tags (`M:`, `EG:`, `OS:`, `S:`, `W:`, `P:`, `B:`, `K:`, `C:`, ...) and `;`-chaining into minimal CLI batches, arbitrary strings containing embedded `\n`, `\t`, `:`, `=`, `#{...}`, or non-UTF-8 bytes are parsed losslessly without delimiter ambiguity.
- Non-UTF-8 bytes are carried in JSON as `\xNN` escapes (via Python `surrogateescape` on bytes `0x80..0xff`, identical to `compat/options_observe.py`).

### 1.2 Exact Dump Commands and Format Strings

A complete snapshot requires 3 batched CLI calls, 1 control-mode call for classic v1 layouts, and 1 non-control `show-buffer` call per paste buffer (plus a 1-command `show-options -sv exit-empty` liveness check):

#### Batch 1 — Server metadata, global environment, global/server options & monitors, buffers, key tables, sessions (works even with 0 sessions)

```text
display-message -p "M:#{next_session_id}:#{n:buffer_name}:#{buffer_name}" ;
display-message -p "EG:#{V|g:#{n:environ_name}:#{environ_name}:#{environ_hidden}:#{environ_removed}:#{n:environ_value}:#{environ_value}|}" ;
show-options -sH  -F "OS::<OPT>" ;
show-options -gH  -F "OGS::<OPT>" ;
show-options -gwH -F "OGW::<OPT>" ;
show-hooks   -gB  -F "MGS::<MON>" ;
show-hooks   -gwB -F "MGW::<MON>" ;
list-buffers -O creation -F "B:#{n:buffer_name}:#{buffer_name}:#{buffer_size}" ;
list-keys -F "K:#{n:key_table}:#{key_table}:#{n:key_string}:#{key_string}:#{key_repeat}:#{n:key_note}:#{key_note}:#{n:key_command}:#{key_command}" ;
list-sessions -O index -F "<SESS>" ;
list-sessions -O activity -F "SA:#{session_id}" ;
list-sessions -O creation -F "SC:#{session_id}"
```

Where:

- `<OPT>` = `#{n:option_name}:#{option_name}:#{option_has_array_key}:#{n:option_array_key}:#{option_array_key}:#{option_has_value}:#{option_is_array}:#{option_is_string}:#{option_is_hook}:#{option_is_user}:#{n:option_value}:#{option_value}`
- `<MON>` = `#{n:option_name}:#{option_name}:#{n:hook_monitor_target}:#{hook_monitor_target}:#{n:hook_monitor_format}:#{hook_monitor_format}`
- `<SESS>` = `S:#{session_id}:#{n:session_name}:#{session_name}:#{session_grouped}:#{n:session_group}:#{session_group}:#{session_group_size}:#{n:session_path}:#{session_path}:#{active_window_index}:#{n:session_stack}:#{session_stack}:#{session_attached}:#{session_windows}:#{session_activity_flag}:#{session_bell_flag}:#{session_silence_flag}:#{session_marked}:#{n:session_alerts}:#{session_alerts}:#{n:session_group_list}:#{session_group_list}:#{V|s:#{n:environ_name}:#{environ_name}:#{environ_hidden}:#{environ_removed}:#{n:environ_value}:#{environ_value}|}`

Why each choice is required:

1. **Environments (`#{V|g:...}` and `#{V|s:...}`, `format.c:5686-5758`)**: `show-environment` hides `ENVIRON_HIDDEN` entries while `show-environment -h` prints *only* hidden entries (`cmd-show-environment.c:75-78`). Worse, `set-environment -r` on an existing hidden variable preserves `ENVIRON_HIDDEN` (`environ.c:139-141`), making a hidden+removed entry invisible to plain `show-environment`, and `show-environment` prints raw `NAME=VALUE\n` with no escaping for embedded newlines. `#{V|g:...}` and `#{V|s:...}` iterate `RB_FOREACH` in exact `strcmp` order (`environ.c:44`) and expose every entry with exact `environ_hidden`, `environ_removed`, and length-prefixed `environ_value`.
2. **Options & hooks (`show-options -H` + `show-hooks -B`, `cmd-show-options.c:112-121,349-393`)**: Without `-A`, `cmd_show_options_all` calls `options_get_only()` (`cmd-show-options.c:381`), returning strictly the entries stored directly at that scope (zero parent duplication). `-H` includes both built-in hooks (`OPTIONS_TABLE_IS_HOOK`) and custom `@` hooks (`hooks_is_event` / monitor data). User options come first in `RB_FOREACH` (`strcmp`) order, followed by built-in options in `options_table[]` order. `show-hooks -B` additionally dumps `hook_monitor_target` and `hook_monitor_format` across all 5 hook-capable scopes (server options cannot hold monitors, `cmd-show-options.c:80`).
3. **Paste buffers (`list-buffers -O creation` + `show-buffer -b`)**: `#{buffer_full}` truncates at the first NUL byte (`format.c:1521,6679`), and `show-buffer` from a control client passes through `control_write`. Only a non-control CLI `show-buffer -b <name>` writes exact raw bytes including `\x00` (`cmd-save-buffer.c:98-116`). If `<name>` ends with `;`, append a backslash before the trailing `;` (`foo;` -> `foo\;`) because `cmd_parse_from_arguments()` strips unescaped trailing `;` (`cmd-parse.y:1100-1106`). `list-buffers -O creation` orders by deterministic descending `pb->order` (`sort.c:77-84`, never ties); `display-message -p '#{buffer_name}'` identifies `paste_get_top(NULL)` (`format.c:1495`, top *automatic* buffer).
4. **Key tables (`list-keys -F`, NO `-O`)**: Without `-O`, `list-keys` walks `key_tables` RB-tree in exact `strcmp(table->name)` order (`key-bindings.c:117-127`) and bindings in ascending numeric `key_code` order (`sort.c:636-662`). Passing `-O name` is *worse* because `sort_key_binding_name_cmp` uses case-insensitive `strcasecmp` (`sort.c:327`).
5. **Empty-server safety**: With `exit-empty off` and 0 sessions, `display-message -p` succeeds (`CMD_FIND_CANFAIL`, `cmd-display-message.c:46`), `list-sessions` succeeds (empty output), and `show-options -sH/-gH/-gwH`, `list-buffers`, `list-keys` all succeed. By contrast, `list-windows -a` (`cmd-list-windows.c:52`), `list-panes -a` (`cmd-list-panes.c:45`), and `list-clients` (`cmd-list-clients.c:47`) lack `CMD_FIND_CANFAIL` and fail with exit 1 (`no current target`) when 0 sessions exist — so Batches 2 and 3 are skipped whenever Batch 1 returns 0 sessions.

#### Batch 2 — Winlinks, windows, JSON v2 layouts, panes, marked pane, clients (run only when ≥ 1 session exists)

```text
list-windows -a -F "<WIN>" ;
list-panes   -a -F "<PANE>" ;
list-clients -O name -F "<CLIENT>" ;
list-clients -O activity -F "CA:#{n:client_name}:#{client_name}"
```

Where:

- `<WIN>` = `W:#{session_id}:#{window_index}:#{window_id}:#{n:window_name}:#{window_name}:#{window_width}:#{window_height}:#{window_manual_width}:#{window_manual_height}:#{window_active}:#{window_last_flag}:#{window_stack_index}:#{window_marked_flag}:#{window_activity_flag}:#{window_bell_flag}:#{window_silence_flag}:#{window_zoomed_flag}:#{window_linked}:#{window_linked_sessions}:#{window_modal_pane}:#{n:window_raw_flags}:#{window_raw_flags}:#{n:window_layout}:#{window_layout}:#{n:window_visible_layout}:#{window_visible_layout}`
- `<PANE>` = `P:#{session_id}:#{window_index}:#{window_id}:#{pane_id}:#{pane_index}:#{pane_left}:#{pane_top}:#{pane_right}:#{pane_bottom}:#{pane_width}:#{pane_height}:#{pane_unzoomed_width}:#{pane_unzoomed_height}:#{pane_z}:#{pane_active}:#{pane_last}:#{pane_marked}:#{pane_floating_flag}:#{pane_modal_flag}:#{pane_zoomed_flag}:#{pane_input_off}:#{pane_synchronized}:#{pane_in_mode}:#{n:pane_mode}:#{pane_mode}:#{pane_pipe}:#{pane_dead}:#{pane_dead_status}:#{n:pane_dead_signal}:#{pane_dead_signal}:#{pane_pid}:#{n:pane_flags}:#{pane_flags}:#{n:pane_title}:#{pane_title}:#{n:pane_start_command}:#{pane_start_command}:#{n:pane_start_command_list}:#{pane_start_command_list}:#{n:pane_start_path}:#{pane_start_path}`
- `<CLIENT>` = `C:#{n:client_name}:#{client_name}:#{n:client_tty}:#{client_tty}:#{session_id}:#{n:client_session}:#{client_session}:#{n:client_last_session}:#{client_last_session}:#{n:client_key_table}:#{client_key_table}:#{client_readonly}:#{client_control_mode}:#{client_utf8}:#{client_prefix}:#{client_width}:#{client_height}:#{n:client_flags}:#{client_flags}`

Key details:

- **Last-pane stack (`w->last_panes`)**: There is no `window_pane_stack` format variable, but JSON v2 `#{window_layout}` emits `"a":true` on the active pane and `"l":i` (0-based index in `w->last_panes`) on every pane in the stack (`layout-custom.c:383-386`), even while zoomed (because `window_layout` dumps `saved_layout_root`, `format.c:869-872`). Parsing `layout_v2` recovers the exact `pane_stack = [active] + sorted_by_l`.
- **Marked pane**: Reconstructed exactly as `{session, window, index, pane}` from the unique triple where `session_marked && window_marked_flag && pane_marked` (necessary because a linked window appears in multiple sessions, only one of which is `marked_pane.s`).
- **Empty panes (tmux 3.8 `-E`)**: Detected deterministically via `(not pane_dead) and (pane_pid == "")`, distinguishing empty panes (`PANE_EMPTY`, `fd == -1`, `spawn.c:459-464`) from living and dead panes.
- **Classic v1 layouts**: `format_cb_window_layout` (`format.c:874-878`) and `format_cb_window_visible_layout` (`format.c:892-896`) only pass `LAYOUT_CUSTOM_OLD_FORMAT` when `c != NULL && (c->flags & CLIENT_CONTROL) && (~c->flags & CLIENT_CONTROL_NEWLAYOUTS)`. Normal CLI clients always get JSON v2 (`{"V":2,"L":...}`). Running one detached control-mode invocation with `stdin=DEVNULL`:

```text
tmux -u -N -L <sock> -f /dev/null -C list-windows -a -F "#{window_id} #{window_layout} #{window_visible_layout}"
```

executes without attaching to any session (leaving `clients` and `session_attached` untouched), prints both v1 strings inside `%begin ... %end`, and exits. Note that v1 strips floating panes (`layout-custom.c:451-453`) and emits `"0000,"` if a window has only floating panes (`layout-custom.c:307`).

#### Batch 3 — Per-session, per-window, and per-pane option trees, monitor hooks, and pane activity order

Chained into a single CLI invocation over sessions sorted by numeric `$id`, windows sorted by numeric `@id`, and panes sorted by numeric `%id`:

```text
show-options -H  -t $id -F "OSE:$id:<OPT>" ; show-hooks -B  -t $id -F "MSE:$id:<MON>" ; ...
show-options -wH -t @id -F "OWI:@id:<OPT>" ; show-hooks -wB -t @id -F "MWI:@id:<MON>" ; list-panes -t @id -O activity -F "PA:@id:#{pane_id}" ; ...
show-options -pH -t %id -F "OPA:%id:<OPT>" ; show-hooks -pB -t %id -F "MPA:%id:<MON>" ; ...
```

#### Canonical Ordering Guarantee

| Collection | Fixed Order in Dump |
|---|---|
| `sessions` | Ascending numeric `s->id` (`list-sessions -O index`, `sort.c:419`) |
| `session.winlinks` | Ascending `wl->idx` (`RB_FOREACH`, `winlink_cmp`) |
| `windows` | Ascending numeric `w->id` (deduplicated across linked sessions) |
| `window.panes` | `TAILQ_FOREACH` pane list order (`w->panes`, matches `pane_index`) |
| `options.*` | User `@` options in `strcmp` order, then built-in entries in `options_table[]` order |
| `environ.*` | Ascending `strcmp(name)` (`RB_FOREACH`, `environ.c:44`) |
| `buffers` | Descending creation order `pb->order` (`list-buffers -O creation`, `sort.c:77-84`) |
| `key_tables` | Ascending `strcmp(table->name)`, bindings in ascending numeric `key_code` (`sort.c:636-662`) |
| `clients` | Ascending `client_name` (`list-clients -O name`) |

> **Observer interference caveat**: `options-table.c:1927-1964` defines `after-display-message`, `after-list-*`, `after-show-options`, `client-created`, and `client-closed` hooks. If a test sequence installs one of those hooks, the observer's own dump commands will trigger it.

### 1.3 Unobservable, Order-Only, and Approximate Server State

#### Cannot be read back at all

| Internal Field / State | Source Citation | Notes |
|---|---|---|
| `next_window_id`, `next_pane_id` | `window.c:55-56` | Only `next_session_id` has a format callback (`format.c:2125`). |
| `paste_next_index`, `paste_next_order` | `paste.c:35-36` | Only observable indirectly when the next auto buffer is created. |
| `pb->automatic` for non-top buffers | `paste.c:29`, `format.c:1495` | `#{buffer_name}` reveals only `paste_get_top(NULL)`; whether lower buffers are automatic or named cannot be read until higher automatic buffers are deleted. |
| `SESSION_ALERTED` flag | `tmux.h:1464` | Internal alert-suppression bit; not exposed by any format. |
| Raw `WINDOW_BELL`/`ACTIVITY`/`SILENCE`/`WASZOOMED` | `tmux.h:1221-1231`, `window.c:1128` | Window-level alert bits and `w->was_zoomed` are not directly printed (winlink flags `WINLINK_BELL`/`ACTIVITY`/`SILENCE` are). |
| `w->lastlayout`, `w->old_layout`, `w->latest` | `tmux.h:1203-1204,1212` | Preset cycle cursor, `select-layout -o` undo buffer, and last-active client pointer have no format vars. |
| `w->manual_sx`, `w->manual_sy` when `window-size != manual` | `format.c:3215-3224,3417-3426` | Callbacks return `""` unless `window-size` is `manual`. |
| `layout_cell->fg` / cell internal flags beyond `LAYOUT_CELL_FLOATING` | `tmux.h:1132-1155` | Only tree structure, geometry, active/last/index/z/id appear in JSON v2. |
| `PANE_FOCUSED`, `PANE_CLOSEONCLICK`, `PANE_CAPTUREALLKEYS`, `PANE_CLOSEONCANCEL`, `PANE_FLOATOVERZOOM` (partially in `A` flag) | `tmux.h:1049-1071`, `window.c:1401-1406` | `PANE_FLOATOVERZOOM` prints as `A` in `pane_flags`; the other 4 flags are unexposed. |
| Non-top entries of `wp->modes` stack | `format.c:1219,2553` | `pane_in_mode` gives stack depth; `pane_mode` gives only `TAILQ_FIRST(&wp->modes)`. |
| Empty key tables & `default_key_bindings` | `cmd-list-keys.c:124-135`, `key-bindings.c` | `list-keys` emits 0 lines for a table with 0 bindings (`unbind-key -T tbl -a` hides the table even if referenced). |
| `wait_channels` (locks & waiters) | `cmd-wait-for.c:43-50` | No query command inspects wait channels. |
| `hooks_is_event` custom event registry | `hooks.c` | Whether an unset `@name` is registered as an event name is hidden. |
| Transient unattached clients | `cmd-list-clients.c:55-58` | `list-clients` skips clients with `c->session == NULL`. |
| Control-mode subscriptions & per-window control sizes | `control.c`, `control-notify.c` | `refresh-client -B` subscriptions and `-C @w:WxH` sizes have no listing command. |
| Outside-base-dump auxiliary logs | `cmd-server-access.c`, `cmd-show-messages.c`, `cmd-show-prompt-history.c`, `cmd-capture-pane.c` | Server ACLs (`server-access -l`), message log (`show-messages`), prompt history (`show-prompt-history`), and pane grid cells/scrollback (`capture-pane -p`) are readable via dedicated commands if modelled, omitted from the structural server dump. |

#### Readable only as an order (not exact values)

- **Sub-second timestamps**: `s->activity_time`, `s->creation_time`, `c->activity_time` have microsecond precision internally (`struct timeval`), so `-O activity` / `-O creation` give their exact total order (recorded as `sessions_by_activity`, `sessions_by_creation`, `clients_by_activity`), whereas format variables print only `tv_sec`.
- **`wp->active_point`**: monotonically incremented counter on pane focus (`window.c`), readable only as the total order from `list-panes -t @id -O activity` (`panes_by_activity`).
- **`pb->order`**: monotonic creation counter, readable only as the descending order from `list-buffers -O creation`.
- **`w->z_index` floating z-order**: readable as `pane_z` (and JSON v2 `"z"` when unzoomed or in `saved_layout_root`).

#### Readable only approximately or conditionally degraded

- **All `FORMAT_TABLE_TIME` variables**: truncated to whole seconds (`tv_sec`).
- **`pane_floating_flag`, `pane_flags` (`F`), and `pane_z` while zoomed**: `window_pane_is_floating()` (`window.c:2955-2962`) checks only `wp->layout_cell`, which becomes `NULL` for hidden panes during zoom (`window.c:990-993`). Thus floating panes falsely report `pane_floating_flag=0` and `pane_z=1` while zoomed — even though JSON v2 `window_layout` still preserves `"z"` from `saved_layout_root` (`layout-custom.c:317,390-393`).
- **`pane_current_command` / `pane_current_path`**: polled asynchronously from OS process tables (`/proc` or `sysctl`), race-prone across `fork`/`exec`.
- **`buffer_sample`**: truncated to ~50 chars and escaped (`paste.c`).
- **`history_bytes` / `history_all_bytes`**: depend on host C struct sizes (`sizeof(struct grid_line)`).

---

## 2. Non-Determinism and External Factors

| Source | Affected State / Variables | Why It Varies | Harness Mitigation |
|---|---|---|---|
| **Monotonic IDs** | `$n`, `@n`, `%n`, `bufferN`, `next_session_id` | Strictly deterministic *given* the exact command history from server start; varies only if hidden setup commands run. | Keep setup identical and minimal (or normalize IDs by creation order in differential checks). |
| **Wall-clock & timers** | `start_time`, `*_created`, `*_activity`, `*_time`, `t/r`, `t/d`, `t/p`, `A` cycle, `display-panes` timeout | Real `gettimeofday()` / `CLOCK_MONOTONIC`. | Exclude raw timestamps from equality; compare only total orders (`*_by_activity`, `*_by_creation`). Use `-N` on `display-panes`. |
| **OS PIDs & PTYs** | `pid`, `pane_pid`, `client_pid`, `pane_pipe_pid`, `pane_tty`, `client_tty`, `client_name`, `*_attached_list` | Kernel PID & `/dev/pts/N` allocation. | Exclude PIDs/TTYs from state dump (keep only `empty` boolean from `pane_pid == ""`); normalize `client-<pid>` names when a control client is attached. |
| **Host, user, socket, paths** | `host`, `host_short`, `uid`, `user`, `client_uid`, `client_user`, `socket_path`, `session_path`, `pane_start_path`, `pane_title` | Machine identity & temp dir; **trap**: new panes default `pane_title` to `host` (`window.c`)! | Pass explicit `-c /tmp` (or fixed dir) to `new-session`/`new-window`/`split-window`, set explicit titles with `select-pane -T` or normalize default `host` titles, pass `-f /dev/null`, exclude `socket_path`. |
| **Child process spawning & output** | `pane_current_command`, `pane_dead`, `pane_dead_status`, `pane_output_generation`, cursor/screen state | 1-arg command (`"cat"`) invokes `$SHELL -c cat` (`spawn.c:561-568`), racing between `sh` and `cat`; short-lived commands race on `SIGCHLD`; shell startup scripts emit prompts/OSC title escapes. | Always pass **2+ argv words** (`"cat"`, `"-"`) so `spawn.c:550-553` calls `execvp` directly (silent, never exits, zero output), OR use tmux 3.8 **empty panes (`-E`)** which fork no process at all (`spawn.c:459-464`). |
| **Automatic window renaming** | `window_name` | `automatic-rename on` polls child process name on a timer/event. | Run `set-option -g automatic-rename off` (and `allow-rename off` if running non-silent programs) in setup, or explicitly `-n <name>` every window. |
| **Client-dependent window sizes** | `window_width`, `window_height`, layouts, `client_width`/`height`, `I/*` | Attaching a real TTY resizes windows; `new-session -d` without `-x/-y` uses `default-size` (`80x24`). | Pass explicit `-x W -y H` on `new-session`; when an attached client is needed (to fix current target or test client commands), attach a **control-mode client** with `-C attach-session -t <sess> -f no-output,ignore-size,new-layouts` so it never resizes windows or floods stdout. |
| **Inherited env & locale** | `environ.global`, `environ.sessions`, `default-shell`, `editor`, `mode-keys`, `status-keys`, UTF-8 width | Server copies parent `environ`; `EDITOR`/`VISUAL` flips `mode-keys`/`status-keys` to `vi` (`options.c`); `update-environment` injects `REMOVED` entries into new sessions; `$HOME/.tmux.conf` would load if `-f /dev/null` omitted. | Start every server with a private empty `HOME`, private `TMUX_TMPDIR`, `-f /dev/null`, and a minimal pinned environment: `PATH`, `LANG=C.UTF-8`, `LC_ALL=C.UTF-8`, `TERM=xterm-256color`, `SHELL=/bin/sh` (stripping `TMUX`, `TMUX_PANE`, `EDITOR`, `VISUAL`, `ZZ_*`). |

---

## 3. Driving: Classification of All 92 Commands (`cmd.c`)

Summary across `cmd_table[]` (`cmd.c`, 92 entries):

- **A. State-changing and observable**: **43** commands (40 directly drivable from detached CLI; `switch-client` and `refresh-client` require an attached control client; `detach-client` works detached only with `-s`/`-a`).
- **B. Read-only printers**: **18** commands (all drivable detached; `list-windows`, `list-panes`, `list-clients` require ≥ 1 session).
- **C. Interactive**: **13** commands (8 enter pane window-modes and succeed non-blocking even on a detached server in 3.8 — including `display-panes`!; 5 are client-bound prompts/menus/popups where `command-prompt`/`confirm-before` block without `-b` and `display-menu`/`display-popup` silently no-op on a control client).
- **D. Process, I/O, IPC, or terminal bound**: **18** commands (10 process/pty commands drivable detached, with `-E` avoiding forks on `new-pane`/`new-window`/`split-window`/`respawn-*` and `-F`/`-C` avoiding forks on `if-shell`/`run-shell`; 4 terminal/lock commands that need a real TTY or no-op in control mode; `attach-session` blocks unless `-C` managed asynchronously; `wait-for` blocks on bare wait or held `-L`).


### A. State-changing and observable (43)

| Command (alias) | Source | Detached CLI | Control client | Needs TTY | Blocks / prompts | Starts process | Effect visible in dump |
|---|---|---|---|---|---|---|---|
| `bind-key` (`bind`) | `cmd-bind-key.c:35` | yes | yes | no | no | no | Yes: `key_tables` |
| `break-pane` (`breakp`) | `cmd-break-pane.c:33` | yes | yes | no | no | no | Yes: `windows`, `sessions.winlinks`, `panes`, `layout` |
| `clear-history` (`clearhist`) | `cmd-capture-pane.c:55` | yes | yes | no | no | no | Partial: clears pane scrollback (`history_size`, not in base dump) |
| `clear-prompt-history` (`clearphist`) | `cmd-show-prompt-history.c:41` | yes | yes | no | no | no | Partial: clears prompt history (`show-prompt-history`, not in base dump) |
| `delete-buffer` (`deleteb`) | `cmd-set-buffer.c:44` | yes | yes | no | no | no | Yes: `buffers` |
| `detach-client` (`detach`) | `cmd-detach-client.c:32` | yes (`-s`/`-a`) | yes | no | no | no | Yes: `clients`, `session.attached` (no args fails detached: no current client) |
| `join-pane` (`joinp`) | `cmd-join-pane.c:37` | yes | yes | no | no | no | Yes: `windows`, `panes`, `layout`, `marked` |
| `kill-pane` (`killp`) | `cmd-kill-pane.c:35` | yes | yes | no | no | no | Yes: `panes`, `layout`, `windows`, `sessions` (may exit server) |
| `kill-server` | `cmd-kill-server.c:32` | yes | yes | no | no | no | Yes: server exits (`server_gone: true`) |
| `kill-session` | `cmd-kill-session.c:37` | yes | yes | no | no | no | Yes: `sessions`, `windows`, `options`, `environ` (may exit server) |
| `kill-window` (`killw`) | `cmd-kill-window.c:34` | yes | yes | no | no | no | Yes: `windows`, `sessions.winlinks` (may exit server) |
| `last-pane` (`lastp`) | `cmd-select-pane.c:45` | yes | yes | no | no | no | Yes: `window.active_pane`, `last_pane`, `pane_stack` |
| `last-window` (`last`) | `cmd-select-window.c:71` | yes | yes | no | no | no | Yes: `session.current_window`, `last_window`, `window_stack` |
| `link-window` (`linkw`) | `cmd-move-window.c:45` | yes | yes | no | no | no | Yes: `sessions.winlinks`, `window.linked`, clears `marked` |
| `load-buffer` (`loadb`) | `cmd-load-buffer.c:36` | yes | yes | no | no (reads file/stdin) | no | Yes: `buffers` (reads file or `-` stdin via client) |
| `move-pane` (`movep`) | `cmd-join-pane.c:51` | yes | yes | no | no | no | Yes: `windows`, `panes`, `layout` |
| `move-window` (`movew`) | `cmd-move-window.c:31` | yes | yes | no | no | no | Yes: `sessions.winlinks`, `window_stack`, `marked` |
| `next-layout` (`nextl`) | `cmd-select-layout.c:45` | yes | yes | no | no | no | Yes: `window.layout_v1`/`layout_v2`, pane geometries |
| `next-window` (`next`) | `cmd-select-window.c:45` | yes | yes | no | no | no | Yes: `session.current_window`, `window_stack` |
| `previous-layout` (`prevl`) | `cmd-select-layout.c:58` | yes | yes | no | no | no | Yes: `window.layout_v1`/`layout_v2`, pane geometries |
| `previous-window` (`prev`) | `cmd-select-window.c:58` | yes | yes | no | no | no | Yes: `session.current_window`, `window_stack` |
| `refresh-client` (`refresh`) | `cmd-refresh-client.c:33` | no (needs client) | yes (`-C`/`-F`/`-f`/`-B`) | no (`-C` resize needs ctrl) | no | no | Partial: `clients.flags`/size/control state; `-S`/`-l` redraws only |
| `rename-session` (`rename`) | `cmd-rename-session.c:33` | yes | yes | no | no | no | Yes: `session.name`, `clients.session_name` |
| `rename-window` (`renamew`) | `cmd-rename-window.c:32` | yes | yes | no | no | no | Yes: `window.name` and sets `automatic-rename off` on window (`cmd-rename-window.c:61`) |
| `resize-pane` (`resizep`) | `cmd-resize-pane.c:40` | yes | yes | no | no | no | Yes: `layout_v1`/`layout_v2`, `window.zoomed`, pane geometries |
| `resize-window` (`resizew`) | `cmd-resize-window.c:32` | yes | yes | no | no | no | Yes: `window.width`/`height`/`manual_*`, sets `window-size manual` |
| `rotate-window` (`rotatew`) | `cmd-rotate-window.c:30` | yes | yes | no | no | no | Yes: `window.panes` order, `layout_v1`/`layout_v2`, `pane_stack` |
| `select-layout` (`selectl`) | `cmd-select-layout.c:32` | yes | yes | no | no | no | Yes: `window.layout_v1`/`layout_v2`, pane geometries |
| `select-pane` (`selectp`) | `cmd-select-pane.c:32` | yes | yes | no | no | no | Yes: `active_pane`, `pane_stack`, `marked`, `title`, `input_off`, `options.panes` (`-P`) |
| `select-window` (`selectw`) | `cmd-select-window.c:32` | yes | yes | no | no | no | Yes: `session.current_window`, `last_window`, `window_stack` |
| `server-access` | `cmd-server-access.c:37` | yes | yes | no | no | no | Partial: modifies `server_acl_entries` (read via `server-access -l`, not in base dump) |
| `set-buffer` (`setb`) | `cmd-set-buffer.c:32` | yes | yes | no | no | no | Yes: `buffers` (note: `-w` sends OSC 52 to tty client) |
| `set-environment` (`setenv`) | `cmd-set-environment.c:33` | yes | yes | no | no | no | Yes: `environ.global` / `environ.sessions` (normal, hidden, removed) |
| `set-hook` | `cmd-set-option.c:65` | yes | yes | no | no (`-R`/`-E` runs cmds) | no | Yes: `options.*` and `options.monitors` (`-B`) |
| `set-option` (`set`) | `cmd-set-option.c:39` | yes | yes | no | no | no | Yes: `options.*` (and derived fields e.g. `pane_index`, `synchronized`, `size`) |
| `set-window-option` (`setw`) | `cmd-set-option.c:52` | yes | yes | no | no | no | Yes: `options.global_window` / `options.windows` |
| `source-file` (`source`) | `cmd-source-file.c:38` | yes | yes | no | no | no | Yes: executes parsed commands from file (`-n` parse-only) |
| `start-server` (`start`) | `cmd-kill-server.c:43` | yes | yes | no | no | no | Yes: spawns server (`exit-empty on` exits immediately if no other cmd) |
| `swap-pane` (`swapp`) | `cmd-swap-pane.c:31` | yes | yes | no | no | no | Yes: `window.panes` order, `layout_v1`/`layout_v2`, `marked` |
| `swap-window` (`swapw`) | `cmd-swap-window.c:31` | yes | yes | no | no | no | Yes: `sessions.winlinks`, `window_stack`, `marked` |
| `switch-client` (`switchc`) | `cmd-switch-client.c:34` | no (needs client) | yes | no | no | no | Yes: `clients.session`/`last_session`/`key_table`/`readonly`, `session.attached` |
| `unbind-key` (`unbind`) | `cmd-unbind-key.c:31` | yes | yes | no | no | no | Yes: `key_tables` (note: emptying a table removes it from `list-keys`) |
| `unlink-window` (`unlinkw`) | `cmd-kill-window.c:47` | yes | yes | no | no | no | Yes: `sessions.winlinks`, `window.linked` (`-k` may destroy window/session) |

### B. Read-only printers (18)

| Command (alias) | Source | Detached CLI | Control client | Needs TTY | Blocks / prompts | Starts process | Effect visible in dump |
|---|---|---|---|---|---|---|---|
| `capture-pane` (`capturep`) | `cmd-capture-pane.c:41` | yes (`-p` or `-b`) | yes | no | no | no | Read-only with `-p` (prints screen); mutates `buffers` without `-p` |
| `display-message` (`display`) | `cmd-display-message.c:38` | yes (`-p`) | yes | no | no | no | Read-only with `-p` (prints format); without `-p` needs client or errors/writes message log |
| `has-session` (`has`) | `cmd-new-session.c:54` | yes | yes | no | no | no | Read-only: exit 0 if session exists, 1 otherwise |
| `list-buffers` (`lsb`) | `cmd-list-buffers.c:35` | yes | yes | no | no | no | Read-only: prints buffers |
| `list-clients` (`lsc`) | `cmd-list-clients.c:40` | yes (fails if 0 sess) | yes | no | no | no | Read-only: prints attached clients |
| `list-commands` (`lscm`) | `cmd-list-commands.c:37` | yes | yes | no | no | no | Read-only: prints command table |
| `list-keys` (`lsk`) | `cmd-list-keys.c:43` | yes | yes | no | no | no | Read-only: prints non-empty key tables |
| `list-panes` (`lsp`) | `cmd-list-panes.c:37` | yes (fails if 0 sess) | yes | no | no | no | Read-only: prints panes |
| `list-sessions` (`ls`) | `cmd-list-sessions.c:41` | yes | yes | no | no | no | Read-only: prints sessions |
| `list-windows` (`lsw`) | `cmd-list-windows.c:44` | yes (fails if 0 sess) | yes | no | no | no | Read-only: prints winlinks |
| `save-buffer` (`saveb`) | `cmd-save-buffer.c:36` | yes | yes | no | no | no | Read-only on server: writes buffer bytes to file or `-` stdout |
| `show-buffer` (`showb`) | `cmd-save-buffer.c:47` | yes | yes | no | no | no | Read-only: writes raw buffer bytes to stdout |
| `show-environment` (`showenv`) | `cmd-show-environment.c:37` | yes | yes | no | no | no | Read-only: prints global/session env (hides `ENVIRON_HIDDEN` unless `-h`) |
| `show-hooks` | `cmd-show-options.c:76` | yes | yes | no | no | no | Read-only: prints hooks (`-B` prints monitor hooks) |
| `show-messages` (`showmsgs`) | `cmd-show-messages.c:37` | yes | yes | no | no | no | Read-only: prints message log / `-J` jobs / `-T` terminals |
| `show-options` (`show`) | `cmd-show-options.c:50` | yes | yes | no | no | no | Read-only: prints option tree |
| `show-prompt-history` (`showphist`) | `cmd-show-prompt-history.c:30` | yes | yes | no | no | no | Read-only: prints prompt history |
| `show-window-options` (`showw`) | `cmd-show-options.c:63` | yes | yes | no | no | no | Read-only: prints window option tree |

### C. Interactive (window modes, prompts, menus, overlays) (13)

| Command (alias) | Source | Detached CLI | Control client | Needs TTY | Blocks / prompts | Starts process | Effect visible in dump |
|---|---|---|---|---|---|---|---|
| `choose-buffer` | `cmd-choose-tree.c:60` | yes (enters mode) | yes | no | no (pane mode) | no | Yes: `pane.in_mode=1`, `pane.mode="buffer-mode"` (driving UI needs keys) |
| `choose-client` | `cmd-choose-tree.c:46` | yes (enters mode) | yes | no | no (pane mode) | no | Yes: `pane.in_mode=1`, `pane.mode="client-mode"` |
| `choose-tree` | `cmd-choose-tree.c:32` | yes (enters mode) | yes | no | no (pane mode) | no | Yes: `pane.in_mode=1`, `pane.mode="tree-mode"` |
| `clock-mode` | `cmd-copy-mode.c:43` | yes (enters mode) | yes | no | no (pane mode) | no | Yes: `pane.in_mode=1`, `pane.mode="clock-mode"` |
| `command-prompt` | `cmd-command-prompt.c:41` | no (needs client) | yes (`-b` only) | for input | YES (blocks without `-b`) | no | No while open; executes template only after user input |
| `confirm-before` (`confirm`) | `cmd-confirm-before.c:40` | no (needs client) | yes (`-b` only) | for input | YES (blocks without `-b`) | no | No while open; executes command only after `y` |
| `copy-mode` | `cmd-copy-mode.c:29` | yes (enters mode) | yes | no | no (pane mode) | no | Yes: `pane.in_mode=1`, `pane.mode="copy-mode"` (`-q` exits) |
| `customize-mode` | `cmd-choose-tree.c:74` | yes (enters mode) | yes | no | no (pane mode) | no | Yes: `pane.in_mode=1`, `pane.mode="customize-mode"` |
| `display-menu` (`menu`) | `cmd-display-menu.c:37` | no (needs client) | rc=0 no-op (`cmd-display-menu.c:361`) | yes (overlay) | no (async overlay) | no | No: menu overlay lives on client `c->overlay_draw` |
| `display-panes` (`displayp`) | `cmd-choose-tree.c:100` | yes (3.8 pane mode!) | yes | no | no (pane mode) | no | Yes in 3.8: `pane.in_mode=1`, `pane.mode="panes-mode"` (auto-exits on timer unless `-N`) |
| `display-popup` (`popup`) | `cmd-display-menu.c:53` | no (needs client) | rc=0 no-op (`cmd-display-menu.c:594`) | yes (overlay) | yes unless `-E`/closed | yes (popup cmd) | No: popup overlay is client-local (`popup_display`), silent no-op in control mode |
| `find-window` (`findw`) | `cmd-find-window.c:31` | yes (enters mode) | yes | no | no (pane mode) | no | Yes: `pane.in_mode=1`, `pane.mode="tree-mode"` (fails rc=1 if no match) |
| `switch-mode` | `cmd-choose-tree.c:87` | yes (enters mode) | yes | no | no (pane mode) | no | Yes: `pane.in_mode=1`, `pane.mode` (`view-mode`, `copy-mode`, `tree-mode`, etc.) |

### D. Process, I/O, IPC, or terminal bound (18)

| Command (alias) | Source | Detached CLI | Control client | Needs TTY | Blocks / prompts | Starts process | Effect visible in dump |
|---|---|---|---|---|---|---|---|
| `attach-session` (`attach`) | `cmd-attach-session.c:36` | no (needs TTY unless `-C`) | yes (is how ctrl attaches) | yes (unless `-C`) | YES (until detach) | no | Yes when attached via `-C`: `clients`, `session.attached` |
| `if-shell` (`if`) | `cmd-if-shell.c:41` | yes | yes | no | waits unless `-b`; `-F` sync | yes (unless `-F`) | Yes: runs branch cmd (`-F` evaluates format synchronously without forking!) |
| `lock-client` (`lockc`) | `cmd-lock-server.c:53` | no (needs client) | rc=0 no-op (`server-fn.c:201`) | yes | yes on TTY | yes (`lock-command`) | No: locks client TTY; skipped for `CLIENT_CONTROL` |
| `lock-server` (`lock`) | `cmd-lock-server.c:29` | rc=0 no-op (no TTY clients) | rc=0 no-op | yes | yes on TTY | yes (`lock-command`) | No: iterates clients, skips detached/control |
| `lock-session` (`locks`) | `cmd-lock-server.c:40` | rc=0 no-op (no TTY clients) | rc=0 no-op | yes | yes on TTY | yes (`lock-command`) | No: iterates session clients, skips control |
| `new-pane` (`newp`) | `cmd-split-window.c:39` | yes | yes | no | no | yes (unless `-E`) | Yes: `panes`, `layout_v1`/`layout_v2`, `floating`, `modal`, `empty` |
| `new-session` (`new`) | `cmd-new-session.c:38` | yes (`-d`) | yes (`-d`) | yes without `-d` | yes without `-d` | yes (unless `-t` grouped session) | Yes: `sessions`, `windows`, `panes`, `options`, `environ` |
| `new-window` (`neww`) | `cmd-new-window.c:37` | yes | yes | no | no | yes (unless `-E`) | Yes: `windows`, `sessions.winlinks`, `panes`, `empty` |
| `paste-buffer` (`pasteb`) | `cmd-paste-buffer.c:32` | yes | yes | no | no | no (writes to pane pty) | Partial: `-d` deletes buffer (visible in `buffers`); pasted bytes go to child pty |
| `pipe-pane` (`pipep`) | `cmd-pipe-pane.c:42` | yes | yes | no | no | yes (shell pipeline) | Yes: `pane.pipe` (true while open; `-o` toggles; empty cmd closes) |
| `respawn-pane` (`respawnp`) | `cmd-respawn-pane.c:33` | yes | yes | no | no | yes (unless `-E`) | Yes: `pane.start_command`, `pane.dead`, `pane.empty` |
| `respawn-window` (`respawnw`) | `cmd-respawn-window.c:33` | yes | yes | no | no | yes (unless `-E`) | Yes: replaces window panes (`windows`, `panes`, `layout`) |
| `run-shell` (`run`) | `cmd-run-shell.c:43` | yes | yes | no | waits unless `-b`; `-C` sync | yes (unless `-C`) | Only via stdout/effects (`-C` runs tmux cmd synchronously without forking) |
| `send-keys` (`send`) | `cmd-send-keys.c:32` | yes | yes | no | no | no (writes to pane pty/mode) | Partial: `-X` controls copy/window mode (`pane.mode`), `-K` needs client; data goes to child pty |
| `send-prefix` | `cmd-send-keys.c:47` | yes | yes | no | no | no (writes to pane pty) | No: writes `prefix`/`prefix2` byte sequence to child pty |
| `split-window` (`splitw`) | `cmd-split-window.c:58` | yes | yes | no | no | yes (unless `-E`) | Yes: `panes`, `layout_v1`/`layout_v2`, `pane_stack`, `empty` |
| `suspend-client` (`suspendc`) | `cmd-detach-client.c:46` | no (needs client) | rc=0 no-op | yes (SIGTSTP) | yes on TTY | no | No: sends `MSG_SUSPEND` to client |
| `wait-for` (`wait`) | `cmd-wait-for.c:33` | yes (`-S`/`-L`/`-U`) | yes | no | YES (bare `wait-for X` or `-L` on held lock) | no | No: `wait_channels` tree is not exposed by any query |

---

## 4. Formats (`format.c`)

### 4.1 Classification of the 214 `format_table[]` Variables

Out of the **214** built-in variables in `format_table[]`:

- **Stable (server state)**: **92** — pure functions of sessions, winlinks, windows, layouts, panes, buffers, and flags; directly comparable.
- **Stable (screen/pane state)**: **43** — deterministic on panes running silent `cat -` or empty panes (`-E`), though out of scope for a pure server-topology model unless screen state is modelled.
- **Conditional**: **28** — deterministic once the harness pins `-f /dev/null`, `-c <dir>`, `-u`, `TERM`, titles, commands, and control-client attachment.
- **Never directly comparable**: **51** — wall-clock timestamps (`tv_sec`), OS PIDs/TTYs, host/user/uid, private socket path, live client I/O counters, real-TTY terminfo/OSC queries, mouse-event-only variables, or C struct-size-dependent byte counts.



Additional format variables **outside** `format_table[]` (added dynamically via `format_add()` per command/loop):

- `show-options` / `show-hooks` (`cmd-show-options.c:229-254,306-328`): `option_name`, `option_value`, `option_value_only`, `option_is_parent`, `option_is_array`, `option_is_string`, `option_is_hook`, `option_is_user`, `option_has_value`, `option_array_key`, `option_has_array_key`, `hook_fire_count`, `hook_fire_time`, `hook_monitor_target`, `hook_monitor_format`.
- `list-keys` (`cmd-list-keys.c`): `key_table`, `key_string`, `key_repeat`, `key_has_repeat`, `key_note`, `key_command`.
- `list-commands` (`cmd-list-commands.c`): `command_list_name`, `command_list_alias`, `command_list_usage`.
- Loops (`format.c`): `loop_index`, `loop_last_flag`, `environ_name`, `environ_value`, `environ_hidden`, `environ_removed` (`V`), `option_name`, `option_value` (`O`).
- Hooks (`hooks.c`): `hook`, `hook_pane`, `hook_window`, `hook_window_name`, `hook_session`, `hook_session_name`, `hook_client`, `hook_event`, `command`, etc.
- Context-injected: `line` (bug in tmux 3.8: `cmd-list-windows.c:97` and `cmd-list-panes.c:150` set `#{line}` to total count `n` instead of loop index `i`).

### 4.2 Format Engine Surprises Found in `format.c`

1. **`client_width` vs `client_height` asymmetry**: On a control-mode client, `client_width` returns `"80"` while `client_height` returns `""`, because `format_cb_client_height` checks `c->tty.flags & TTY_STARTED` (`format.c:1618`) while `format_cb_client_width` omits that check (`format.c:1785`).
2. **`b`, `d`, `q`, `t` silently ignored on compound expressions**: Those four modifiers execute inside `format_find()` (`format.c:4680-4746`), which is bypassed whenever the operand contains `#{` (`format.c:6586`). Thus `#{b:pane_start_path}` works, while `#{b:#{pane_start_path}}` returns the unmodified full path.
3. **`display-message -p` double-`strftime` trap**: `cmd-display-message.c:144` calls `format_expand_time()`, which runs `strftime` both on the outer template and inside `format_build_modifiers` (`format.c:5034`) while `FORMAT_EXPAND_TIME` is still active. Consequently `#{t/f/%Y-%m-%d:@ts}` (and even `%%Y`) expands `%Y` against *current wall-clock time* before `t/f` ever sees it; `list-sessions -F "#{t/f/%Y-%m-%d:@ts}"` (uses `format_expand`) or quadruple `%%%%Y` in `display-message -p` is required.
4. **`I/c`, `I/f`, `I/e` and `A` return `""` on control clients / `display-message`**: All `I/*` sub-modifiers bail out when `ft->c->tty.term == NULL` (`format.c:6301`), so even `#{I/e:TERM}` (client environ) returns `""` on a control client. `A` (animation cycle) returns `""` unless `FORMAT_STATUS` is set (`format.c:5987`).
5. **`alternate_saved_x` / `alternate_saved_y` default to `UINT_MAX`**: Both report `"4294967295"` on a fresh pane (`format.c:1465-1480`).

### 4.3 Ground-Truth Probe of All 214 `format_table[]` Variables

Environment: two-session server (`s0` with `@0` `w0` [3 panes `%0`, `%1` active `title=pane-one`, `%2` marked] and `@1` `w1`; `s1` linking `@0` at `s1:1` and owning `@2` `w2`), `automatic-rename off`, `cat -` panes, buffer `buffer0` = `"hello buffer"`, user option `@myopt = "optval"`, session env `MY_SESS = "sval"`. Queried via `display-message -t s0:0.1 -p '#{var}'` once without any attached client (`No client`) and once with a control client attached to `s0` with `-f no-output,ignore-size,new-layouts` (`With ctrl`). Exactly **25** variables differ between the two columns (marked `*`).

| # | Variable | `format.c` | Type | Comparability | No client | With ctrl (`-f no-output,ignore-size,new-layouts`) |
|---|---|---|---|---|---|---|

| 1 | `active_window_index` | `format.c:3086` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 2 | `alternate_on` | `format.c:1453` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 3 | `alternate_saved_x` | `format.c:1465` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `4294967295` | `4294967295` |
| 4 | `alternate_saved_y` | `format.c:1474` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `4294967295` | `4294967295` |
| 5 | `bracket_paste_flag` | `format.c:1483` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 6 | `buffer_created` | `format.c:3454` | TIME | Never (wall-clock epoch (`tv_sec`)) | `1795908552` | `1795908552` |
| 7 | `buffer_full` | `format.c:1513` | STRING | Conditional (comparable when buffer has no NUL bytes (truncates at NUL)) | `hello buffer` | `hello buffer` |
| 8 | `buffer_mode_format` | `format.c:3529` | STRING | Stable (server) (pure server/layout/target state) | `#{t/p:buffer_created}: #{buffer_sample}` | `#{t/p:buffer_created}: #{buffer_sample}` |
| 9 | `buffer_name` | `format.c:1495` | STRING | Stable (server) (pure server/layout/target state) | `buffer0` | `buffer0` |
| 10 | `buffer_sample` | `format.c:1504` | STRING | Conditional (comparable (first 50 printable chars of top buffer, sanitized)) | `hello buffer` | `hello buffer` |
| 11 | `buffer_size` | `format.c:1528` | STRING | Stable (server) (pure server/layout/target state) | `12` | `12` |
| 12 | `client_activity` * | `format.c:3468` | TIME | Never (wall-clock epoch (`tv_sec`)) | `` | `1795908553` |
| 13 | `client_cell_height` | `format.c:1541` | STRING | Never (real TTY pixel geometry (empty in ctrl)) | `` | `` |
| 14 | `client_cell_width` | `format.c:1550` | STRING | Never (real TTY pixel geometry (empty in ctrl)) | `` | `` |
| 15 | `client_colours` | `format.c:1559` | STRING | Never (real TTY terminfo colours (empty in ctrl)) | `` | `` |
| 16 | `client_control_mode` * | `format.c:1586` | STRING | Conditional (comparable when client attachment mode is fixed) | `` | `1` |
| 17 | `client_created` * | `format.c:3477` | TIME | Never (wall-clock epoch (`tv_sec`)) | `` | `1795908553` |
| 18 | `client_discarded` * | `format.c:1598` | STRING | Never (live socket write-queue counter) | `` | `0` |
| 19 | `client_flags` * | `format.c:1607` | STRING | Conditional (comparable when client flags (`-f ...`) and `-u` are fixed) | `` | `attached,focused,control-mode,ignore-size,no-output,new-layouts,UTF-8` |
| 20 | `client_height` | `format.c:1616` | STRING | Conditional (empty on control client (`TTY_STARTED` unset); comparable on fixed PTY) | `` | `` |
| 21 | `client_key_table` * | `format.c:1625` | STRING | Conditional (comparable when control client is attached) | `` | `root` |
| 22 | `client_last_session` | `format.c:1634` | STRING | Conditional (comparable when control client is attached) | `` | `` |
| 23 | `client_mode_format` | `format.c:3536` | STRING | Stable (server) (pure server/layout/target state) | `#[fg=themelightgrey]#{t/p:client_activity}: session #[default]#{session_…` | `#[fg=themelightgrey]#{t/p:client_activity}: session #[default]#{session_…` |
| 24 | `client_name` * | `format.c:1645` | STRING | Never (embeds `client_pid` (`client-<pid>` in ctrl, TTY path otherwise)) | `` | `client-94589` |
| 25 | `client_pid` * | `format.c:1654` | STRING | Never (OS process ID) | `` | `94589` |
| 26 | `client_prefix` * | `format.c:1663` | STRING | Conditional (comparable when control client is attached) | `` | `0` |
| 27 | `client_readonly` * | `format.c:1678` | STRING | Conditional (comparable when control client is attached) | `` | `0` |
| 28 | `client_session` * | `format.c:1690` | STRING | Conditional (comparable when control client is attached) | `` | `s0` |
| 29 | `client_termfeatures` | `format.c:1699` | STRING | Never (real TTY terminfo features (empty in ctrl)) | `` | `` |
| 30 | `client_termname` * | `format.c:1708` | STRING | Conditional (comparable when `TERM` is pinned in env + client attached) | `` | `xterm-256color` |
| 31 | `client_termtype` | `format.c:1717` | STRING | Never (real TTY DA/XTVERSION response (empty in ctrl)) | `` | `` |
| 32 | `client_theme` | `format.c:1801` | STRING | Never (real TTY OSC 11 background probe (empty in ctrl)) | `` | `` |
| 33 | `client_tty` | `format.c:1729` | STRING | Never (OS PTY device path (empty in ctrl)) | `` | `` |
| 34 | `client_uid` * | `format.c:1738` | STRING | Never (host OS user ID) | `` | `1000` |
| 35 | `client_user` * | `format.c:1752` | STRING | Never (host OS username) | `` | `user` |
| 36 | `client_utf8` * | `format.c:1771` | STRING | Conditional (comparable when `-u` is pinned + client attached) | `` | `1` |
| 37 | `client_width` * | `format.c:1783` | STRING | Conditional (`80` on control client (no `TTY_STARTED` check! `format.c:1785`)) | `` | `80` |
| 38 | `client_written` * | `format.c:1792` | STRING | Never (live byte counter written to client) | `` | `0` |
| 39 | `config_files` | `format.c:1818` | STRING | Conditional (comparable when `-f /dev/null` is passed) | `/dev/null` | `/dev/null` |
| 40 | `cursor_blinking` | `format.c:1899` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 41 | `cursor_character` | `format.c:1279` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | ` ` | ` ` |
| 42 | `cursor_colour` | `format.c:1296` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `none` | `none` |
| 43 | `cursor_flag` | `format.c:1838` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `1` | `1` |
| 44 | `cursor_shape` | `format.c:1850` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `default` | `default` |
| 45 | `cursor_very_visible` | `format.c:1869` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 46 | `cursor_x` | `format.c:1881` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 47 | `cursor_y` | `format.c:1890` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 48 | `history_added` | `format.c:1911` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 49 | `history_all_bytes` | `format.c:1024` | STRING | Never (depends on C `sizeof(struct grid_line)` / arch) | `12,480,0,0,0,0` | `12,480,0,0,0,0` |
| 50 | `history_bytes` | `format.c:998` | STRING | Never (depends on C `sizeof(struct grid_line)` / arch) | `480` | `480` |
| 51 | `history_collected` | `format.c:1920` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 52 | `history_generation` | `format.c:1931` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `1` | `1` |
| 53 | `history_limit` | `format.c:1942` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `2000` | `2000` |
| 54 | `history_size` | `format.c:1951` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 55 | `host` | `format.c:537` | STRING | Never (machine hostname (`gethostname`)) | `box-node-10a6eeed4c384bd8` | `box-node-10a6eeed4c384bd8` |
| 56 | `host_short` | `format.c:548` | STRING | Never (machine hostname before first `.`) | `box-node-10a6eeed4c384bd8` | `box-node-10a6eeed4c384bd8` |
| 57 | `insert_flag` | `format.c:1960` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 58 | `keypad_cursor_flag` | `format.c:1972` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 59 | `keypad_flag` | `format.c:1984` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 60 | `last_window_index` | `format.c:3095` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 61 | `mouse_all_flag` | `format.c:1996` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 62 | `mouse_any_flag` | `format.c:2008` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 63 | `mouse_button_flag` | `format.c:2020` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 64 | `mouse_hyperlink` | `format.c:1335` | STRING | Never (live mouse event context only) | `` | `` |
| 65 | `mouse_line` | `format.c:1360` | STRING | Never (live mouse event context only) | `` | `` |
| 66 | `mouse_pane` | `format.c:2032` | STRING | Never (live mouse event context only) | `` | `` |
| 67 | `mouse_sgr_flag` | `format.c:2047` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 68 | `mouse_standard_flag` | `format.c:2059` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 69 | `mouse_status_line` | `format.c:1385` | STRING | Never (live mouse event context only) | `` | `` |
| 70 | `mouse_status_range` | `format.c:1408` | STRING | Never (live mouse event context only) | `` | `` |
| 71 | `mouse_utf8_flag` | `format.c:2071` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 72 | `mouse_word` | `format.c:1310` | STRING | Never (live mouse event context only) | `` | `` |
| 73 | `mouse_x` | `format.c:2083` | STRING | Never (live mouse event context only) | `` | `` |
| 74 | `mouse_y` | `format.c:2104` | STRING | Never (live mouse event context only) | `` | `` |
| 75 | `next_session_id` | `format.c:2125` | STRING | Stable (server) (pure server/layout/target state) | `$2` | `$2` |
| 76 | `origin_flag` | `format.c:2132` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 77 | `pane_active` | `format.c:2210` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 78 | `pane_at_bottom` | `format.c:1257` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 79 | `pane_at_left` | `format.c:2222` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 80 | `pane_at_right` | `format.c:2234` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 81 | `pane_at_top` | `format.c:1237` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 82 | `pane_bg` | `format.c:1132` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `default` | `default` |
| 83 | `pane_bottom` | `format.c:2246` | STRING | Stable (server) (pure server/layout/target state) | `11` | `11` |
| 84 | `pane_command_duration` | `format.c:2400` | STRING | Never (wall-clock OSC 133 duration) | `` | `` |
| 85 | `pane_command_end_time` | `format.c:2374` | TIME | Never (wall-clock OSC 133 timestamp) | `` | `` |
| 86 | `pane_command_running` | `format.c:2389` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 87 | `pane_command_start_time` | `format.c:2359` | TIME | Never (wall-clock OSC 133 timestamp) | `` | `` |
| 88 | `pane_command_status` | `format.c:2418` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `` | `` |
| 89 | `pane_current_command` | `format.c:958` | STRING | Never (OS proc-table poll (racy unless direct `execvp` steady process)) | `cat` | `cat` |
| 90 | `pane_current_path` | `format.c:982` | STRING | Never (OS `/proc` cwd poll + depends on host path) | `/tmp/tmp05wd1ppb` | `/tmp/tmp05wd1ppb` |
| 91 | `pane_dead` | `format.c:2257` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 92 | `pane_dead_signal` | `format.c:2271` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 93 | `pane_dead_status` | `format.c:2288` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 94 | `pane_dead_time` | `format.c:2302` | TIME | Never (wall-clock epoch when child exited) | `` | `` |
| 95 | `pane_fg` | `format.c:1081` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `default` | `default` |
| 96 | `pane_flags` | `format.c:1095` | STRING | Stable (server) (pure server/layout/target state) | `*` | `*` |
| 97 | `pane_floating_flag` | `format.c:1104` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 98 | `pane_format` | `format.c:2429` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 99 | `pane_height` | `format.c:2438` | STRING | Stable (server) (pure server/layout/target state) | `12` | `12` |
| 100 | `pane_id` | `format.c:2447` | STRING | Stable (server) (pure server/layout/target state) | `%1` | `%1` |
| 101 | `pane_in_mode` | `format.c:1219` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 102 | `pane_index` | `format.c:2456` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 103 | `pane_input_off` | `format.c:2467` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 104 | `pane_key_mode` | `format.c:2491` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `VT10x` | `VT10x` |
| 105 | `pane_last` | `format.c:2508` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 106 | `pane_last_output_time` | `format.c:2316` | TIME | Never (wall-clock epoch of last child output) | `` | `` |
| 107 | `pane_last_prompt_time` | `format.c:2344` | TIME | Never (wall-clock epoch of last OSC 133 prompt) | `` | `` |
| 108 | `pane_left` | `format.c:2520` | STRING | Stable (server) (pure server/layout/target state) | `41` | `41` |
| 109 | `pane_marked` | `format.c:2529` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 110 | `pane_marked_set` | `format.c:2541` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 111 | `pane_modal_flag` | `format.c:1118` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 112 | `pane_mode` | `format.c:2553` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 113 | `pane_output_generation` | `format.c:2331` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 114 | `pane_path` | `format.c:2568` | STRING | Conditional (comparable (empty unless OSC 7 sent by child)) | `` | `` |
| 115 | `pane_pb_progress` | `format.c:2612` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 116 | `pane_pb_state` | `format.c:2623` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `hidden` | `hidden` |
| 117 | `pane_pid` | `format.c:2580` | STRING | Never (OS child process ID (empty only on `-E` empty pane)) | `94310` | `94310` |
| 118 | `pane_pipe` | `format.c:2589` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 119 | `pane_pipe_pid` | `format.c:2601` | STRING | Never (OS pipe-pane child process ID) | `` | `` |
| 120 | `pane_private_modes` | `format.c:2156` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `7,25` | `7,25` |
| 121 | `pane_right` | `format.c:2644` | STRING | Stable (server) (pure server/layout/target state) | `79` | `79` |
| 122 | `pane_search_string` | `format.c:2655` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `` | `` |
| 123 | `pane_start_command` | `format.c:901` | STRING | Conditional (comparable when explicit argv passed (`cat -` or `-E`)) | `cat -` | `cat -` |
| 124 | `pane_start_command_list` | `format.c:913` | STRING | Conditional (comparable when explicit argv passed) | `'cat' '-'` | `'cat' '-'` |
| 125 | `pane_start_path` | `format.c:944` | STRING | Conditional (comparable when `-c <fixed-dir>` is passed (else harness cwd)) | `/tmp/tmp05wd1ppb` | `/tmp/tmp05wd1ppb` |
| 126 | `pane_synchronized` | `format.c:2667` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 127 | `pane_tabs` | `format.c:1051` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `8,16,24,32` | `8,16,24,32` |
| 128 | `pane_title` | `format.c:2679` | STRING | Conditional (comparable ONLY after `select-pane -T` (defaults to `host`!)) | `pane-one` | `pane-one` |
| 129 | `pane_top` | `format.c:2688` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 130 | `pane_tty` | `format.c:2697` | STRING | Never (OS PTY device path (`/dev/pts/N`)) | `/dev/pts/6` | `/dev/pts/6` |
| 131 | `pane_unseen_changes` | `format.c:2479` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 132 | `pane_unzoomed_height` | `format.c:2706` | STRING | Stable (server) (pure server/layout/target state) | `12` | `12` |
| 133 | `pane_unzoomed_width` | `format.c:2744` | STRING | Stable (server) (pure server/layout/target state) | `39` | `39` |
| 134 | `pane_width` | `format.c:2782` | STRING | Stable (server) (pure server/layout/target state) | `39` | `39` |
| 135 | `pane_x` | `format.c:2791` | STRING | Stable (server) (pure server/layout/target state) | `41` | `41` |
| 136 | `pane_y` | `format.c:2800` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 137 | `pane_z` | `format.c:2809` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 138 | `pane_zoomed_flag` | `format.c:2820` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 139 | `pid` | `format.c:561` | STRING | Never (tmux server OS PID) | `94306` | `94306` |
| 140 | `scroll_region_lower` | `format.c:2834` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `11` | `11` |
| 141 | `scroll_region_upper` | `format.c:2843` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 142 | `server_sessions` | `format.c:2852` | STRING | Stable (server) (pure server/layout/target state) | `2` | `2` |
| 143 | `session_active` * | `format.c:2864` | STRING | Conditional (comparable when control client attachment is fixed) | `` | `1` |
| 144 | `session_activity` * | `format.c:3486` | TIME | Never (wall-clock epoch (`tv_sec`)) | `1795908552` | `1795908553` |
| 145 | `session_activity_flag` | `format.c:2876` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 146 | `session_alert` | `format.c:602` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 147 | `session_alerts` | `format.c:634` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 148 | `session_attached` * | `format.c:2924` | STRING | Stable (server) (pure server/layout/target state) | `0` | `1` |
| 149 | `session_attached_list` * | `format.c:571` | STRING | Never (lists `client_name` (`client-<pid>`)) | `` | `client-94589` |
| 150 | `session_bell_flag` | `format.c:2892` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 151 | `session_created` | `format.c:3495` | TIME | Never (wall-clock epoch (`tv_sec`)) | `1795908552` | `1795908552` |
| 152 | `session_format` | `format.c:2933` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 153 | `session_group` | `format.c:2942` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 154 | `session_group_attached` | `format.c:2953` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 155 | `session_group_attached_list` | `format.c:1179` | STRING | Never (lists `client_name` (`client-<pid>`)) | `` | `` |
| 156 | `session_group_list` | `format.c:1146` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 157 | `session_group_many_attached` | `format.c:2964` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 158 | `session_group_size` | `format.c:2978` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 159 | `session_grouped` | `format.c:2989` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 160 | `session_id` | `format.c:3001` | STRING | Stable (server) (pure server/layout/target state) | `$0` | `$0` |
| 161 | `session_last_attached` * | `format.c:3504` | TIME | Never (wall-clock epoch (`tv_sec`)) | `` | `1795908553` |
| 162 | `session_many_attached` | `format.c:3010` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 163 | `session_marked` | `format.c:3022` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 164 | `session_name` | `format.c:3034` | STRING | Stable (server) (pure server/layout/target state) | `s0` | `s0` |
| 165 | `session_path` | `format.c:3043` | STRING | Conditional (comparable when `-c <fixed-dir>` is passed (else harness cwd)) | `/tmp/tmp05wd1ppb` | `/tmp/tmp05wd1ppb` |
| 166 | `session_silence_flag` | `format.c:2908` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 167 | `session_stack` | `format.c:664` | STRING | Stable (server) (pure server/layout/target state) | `0,1` | `0,1` |
| 168 | `session_windows` | `format.c:3052` | STRING | Stable (server) (pure server/layout/target state) | `2` | `2` |
| 169 | `sixel_support` | `format.c:3075` | STRING | Conditional (compile-time constant (`0` or `1` per build flags)) | `0` | `0` |
| 170 | `socket_path` | `format.c:3061` | STRING | Never (private socket path includes host `TMUX_TMPDIR`/UID/random name) | `/tmp/tmux-1000/probe-mod2-94303` | `/tmp/tmux-1000/probe-mod2-94303` |
| 171 | `start_time` | `format.c:3513` | TIME | Never (server start wall-clock epoch (`tv_sec`)) | `1795908552` | `1795908552` |
| 172 | `synchronized_output_flag` | `format.c:2144` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `0` | `0` |
| 173 | `tree_mode_format` | `format.c:3543` | STRING | Stable (server) (pure server/layout/target state) | `#{?pane_format,#{?pane_marked,#[fg=thememagenta],}#{?pane_floating_flag,…` | `#{?pane_format,#{?pane_marked,#[fg=thememagenta],}#{?pane_floating_flag,…` |
| 174 | `uid` | `format.c:3550` | STRING | Never (host OS user ID) | `1000` | `1000` |
| 175 | `user` | `format.c:3557` | STRING | Never (host OS username) | `user` | `user` |
| 176 | `version` | `format.c:3068` | STRING | Conditional (pinned tmux build version (`3.8`)) | `3.8` | `3.8` |
| 177 | `window_active` | `format.c:3108` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 178 | `window_active_clients` * | `format.c:795` | STRING | Stable (server) (pure server/layout/target state) | `0` | `1` |
| 179 | `window_active_clients_list` * | `format.c:822` | STRING | Never (lists `client_name` (`client-<pid>`)) | `` | `client-94589` |
| 180 | `window_active_sessions` | `format.c:741` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 181 | `window_active_sessions_list` | `format.c:763` | STRING | Stable (server) (pure server/layout/target state) | `s0` | `s0` |
| 182 | `window_activity` | `format.c:3520` | TIME | Never (wall-clock epoch (`tv_sec`)) | `1795908552` | `1795908552` |
| 183 | `window_activity_flag` | `format.c:3120` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 184 | `window_bell_flag` | `format.c:3132` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 185 | `window_bigger` * | `format.c:3144` | STRING | Conditional (comparable when client attachment/size is fixed (`''` detached, `0` ctrl)) | `` | `0` |
| 186 | `window_cell_height` | `format.c:3158` | STRING | Conditional (constant `32` (`DEFAULT_YPIXEL`) when no pixel-reporting TTY attached) | `32` | `32` |
| 187 | `window_cell_width` | `format.c:3167` | STRING | Conditional (constant `16` (`DEFAULT_XPIXEL`) when no pixel-reporting TTY attached) | `16` | `16` |
| 188 | `window_end_flag` | `format.c:3176` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 189 | `window_flags` | `format.c:3188` | STRING | Stable (server) (pure server/layout/target state) | `*M` | `*M` |
| 190 | `window_format` | `format.c:3197` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 191 | `window_height` | `format.c:3206` | STRING | Stable (server) (pure server/layout/target state) | `24` | `24` |
| 192 | `window_id` | `format.c:3228` | STRING | Stable (server) (pure server/layout/target state) | `@0` | `@0` |
| 193 | `window_index` | `format.c:3237` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 194 | `window_last_flag` | `format.c:3246` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 195 | `window_layout` | `format.c:859` | STRING | Stable (server) (pure server/layout/target state) | `{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":2…` | `{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":2…` |
| 196 | `window_linked` | `format.c:3258` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 197 | `window_linked_sessions` | `format.c:3281` | STRING | Stable (server) (pure server/layout/target state) | `2` | `2` |
| 198 | `window_linked_sessions_list` | `format.c:711` | STRING | Stable (server) (pure server/layout/target state) | `s0,s1` | `s0,s1` |
| 199 | `window_manual_height` | `format.c:3215` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 200 | `window_manual_width` | `format.c:3417` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 201 | `window_marked_flag` | `format.c:3308` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 202 | `window_modal_pane` | `format.c:3320` | STRING | Stable (server) (pure server/layout/target state) | `` | `` |
| 203 | `window_name` | `format.c:3329` | STRING | Stable (server) (pure server/layout/target state) | `w0` | `w0` |
| 204 | `window_offset_x` | `format.c:3338` | STRING | Conditional (comparable when client size/zoom/window-size is fixed) | `` | `` |
| 205 | `window_offset_y` | `format.c:3352` | STRING | Conditional (comparable when client size/zoom/window-size is fixed) | `` | `` |
| 206 | `window_panes` | `format.c:3366` | STRING | Stable (server) (pure server/layout/target state) | `3` | `3` |
| 207 | `window_raw_flags` | `format.c:3375` | STRING | Stable (server) (pure server/layout/target state) | `*M` | `*M` |
| 208 | `window_silence_flag` | `format.c:3384` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 209 | `window_stack_index` | `format.c:686` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 210 | `window_start_flag` | `format.c:3396` | STRING | Stable (server) (pure server/layout/target state) | `1` | `1` |
| 211 | `window_visible_layout` | `format.c:883` | STRING | Stable (server) (pure server/layout/target state) | `{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":2…` | `{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":2…` |
| 212 | `window_width` | `format.c:3408` | STRING | Stable (server) (pure server/layout/target state) | `80` | `80` |
| 213 | `window_zoomed_flag` | `format.c:3430` | STRING | Stable (server) (pure server/layout/target state) | `0` | `0` |
| 214 | `wrap_flag` | `format.c:3442` | STRING | Stable (screen) (deterministic when pane runs silent `cat -` or `-E`) | `1` | `1` |

### 4.4 Format Modifiers, Conditionals, Aliases, and `#()` — Working Examples and Real tmux 3.8 Outputs

Every modifier parsed in `format_build_modifiers()` (`format.c:4938-5048`) and evaluated in `format_find()` (`format.c:4680-4746`) / `format_replace()` (`format.c:6019-6700`), tested on the pinned tmux 3.8:

| Modifier | `format.c` | Meaning | Working example | tmux 3.8 output |
|---|---|---|---|---|

| `l` | `format.c:6336` | Literal string (unescapes `#,`, `#:`, `#{`, `#}` without expanding) | `#{l:#{session_name}#,a#:b}` | `#{session_name},a:b` |
| `a` | `format.c:6633` | ASCII codepoint to character | `#{a:65}#{a:66}#{a:67}` | `ABC` |
| `b` | `format.c:4715` | Basename (runs inside `format_find`, plain var name only) | `#{b:pane_start_path}` | `tmph4v1uc9c` |
| `d` | `format.c:4720` | Dirname (runs inside `format_find`, plain var name only) | `#{d:pane_start_path}` | `/tmp` |
| `n` | `format.c:6665` | Byte length (`strlen`) | `#{n:session_name}` | `2` |
| `w` | `format.c:6670` | Display column width (`utf8_strwidth`) | `#{w:session_name}` | `2` |
| `E` | `format.c:6620` | Expand result twice as format string | `#{E:#{l:#{session_name}}}` | `s0` |
| `T` | `format.c:6626` | Expand result as format string + `strftime` | `#{T:#{l:%Y}}` | `2026` |
| `!` | `format.c:6686` | Logical NOT (`format_true`) | `#{!:0} #{!:1} #{!:}` | `1 0 1` |
| `!!` | `format.c:6691` | Double negation (normalize to `0`/`1`) | `#{!!:0} #{!!:abc} #{!!:}` | `0 1 0` |
| `\|\|` | `format.c:6403` | N-ary logical OR | `#{\|\|:0,0,1} #{\|\|:0,0}` | `1 0` |
| `&&` | `format.c:6403` | N-ary logical AND | `#{&&:1,yes} #{&&:1,0}` | `1 0` |
| `==` | `format.c:6430` | String equality | `#{==:#{session_name},s0} #{==:#{session_name},s1}` | `1 0` |
| `!=` | `format.c:6430` | String inequality | `#{!=:#{session_name},s1} #{!=:#{session_name},s0}` | `1 0` |
| `<` | `format.c:6430` | Lexicographic less-than (`strcmp`) | `#{<:a,b} #{<:b,a}` | `1 0` |
| `>` | `format.c:6430` | Lexicographic greater-than | `#{>:b,a} #{>:a,b}` | `1 0` |
| `<=` | `format.c:6430` | Lexicographic less-or-equal | `#{<=:a,a} #{<=:b,a}` | `1 0` |
| `>=` | `format.c:6430` | Lexicographic greater-or-equal | `#{>=:b,b} #{>=:a,b}` | `1 0` |
| `m` | `format.c:5093` | `fnmatch` glob match (`m/i` case-insensitive) | `#{m:w*,#{window_name}} #{m/i:W*,#{window_name}}` | `1 1` |
| `m/r`, `m/ri` | `format.c:5110` | Extended regex match (`i` case-insensitive) | `#{m/r:^w[0-9]$,#{window_name}} #{m/ri:^W[0-9]$,#{window_name}}` | `1 1` |
| `m/z`, `m/p` | `format.c:5052` | Fuzzy match boolean (`z`) or matched char positions (`p`) | `#{m/z:po,#{pane_title}} #{m/p:po,#{pane_title}}` | `1 0,5` |
| `C`, `C/i`, `C/r` | `format.c:5143` | Search pane visible+history content (`i` icase, `r` regex) | `#{C:hello-world} #{C/i:HELLO} #{C/r:h.*d} #{C:nomatch}` | `1 1 1 0` |
| `s`, `s/i` | `format.c:5127` | Regex substitution `s/pat/repl/[i]` | `#{s/one/ONE/:pane_title} #{s/ONE/two/i:pane_title}` | `pane-ONE pane-two` |
| `=` | `format.c:6643` | Truncate width (`=N`, `=-N`, `=/N/suffix`, `=/-N/suffix`) | `#{=4:pane_title} #{=-3:pane_title} #{=/6/..:pane_title} #{=/-6/..:pane_title}` | `pane one pane-o.. ..ne-one` |
| `p` | `format.c:6655` | Pad to width (`pN` right-pad, `p-N` left-pad) | `[#{p6:session_name}][#{p-6:session_name}]` | `[s0    ][    s0]` |
| `R` | `format.c:5948` | Repeat string `N` times | `#{R:ab,3}` | `ababab` |
| `e` | `format.c:5169` | Integer/float math & numeric comparison (`+ - * / % m == != < > <= >=`, `f` float, precision) | `#{e\|+:7,5} #{e\|-:7,5} #{e\|*:7,5} #{e\|/:7,2} #{e\|m:7,4} #{e\|/\|f\|3:7,2} #{e\|>=:2,2}` | `12 2 35 3 3 3.500 1` |
| `q` | `format.c:4725` | Backslash shell-quote (inside `format_find`) | `` #{q:@raw} (for `#[fg=red]#{x} a b`) `` | `\#\[fg\=red]\#\{x\}\ a\ b` |
| `q/s` | `format.c:4730` | Single-quote shell escape | `#{q/s:@raw}` | `'#[fg=red]#{x} a b'` |
| `q/e`, `q/h` | `format.c:4735` | Format/style escape (doubles `#`) | `#{q/e:@raw} / #{q/h:@raw}` | `##[fg=red]##{x} a b` |
| `q/a` | `format.c:4740` | tmux command-argument quoting (`args_escape`) | `#{q/a:@raw}` | `"#[fg=red]#{x} a b"` |
| `t` | `format.c:4681` | Format epoch via `ctime_r` (inside `format_find`, plain var name only) | `#{t:session_created}` | `Sat Nov 28 23:27:15 2026` |
| `t/f` | `format.c:4697` | Custom `strftime` (use `list-sessions -F` or `%%%%` in `display-message -p`) | `` #{t/f/%Y-%m-%d:@ts} (with `@ts=1700000000`) `` | `2023-11-14` |
| `t/p`, `t/r`, `t/d` | `format.c:4690` | Pretty (`t/p`), relative (`t/r`), or age in seconds (`t/d`) | `#{t/p:@ts} \| #{t/r:session_created} \| #{t/d:session_created}` | `Nov23 \| 1s \| 1` |
| `c`, `c/f`, `c/b` | `format.c:5880` | Colour to hex RGB (`c`) or ANSI SGR fg (`c/f`) / bg (`c/b`) | `#{c:red} #{c:#123456} \| #{c/f:red} \| #{c/b:blue}` | `800000 123456 \| \x1b[31m \| \x1b[44m` |
| `N`, `N/w`, `N/s` | `format.c:6531` | Check if window (`N`/`N/w`) or session (`N/s`) name exists | `#{N:w0} #{N/w:w1} #{N/s:s1} #{N/s:s9}` | `1 1 1 0` |
| `S`, `S/i,n,t,r` | `format.c:5405` | Loop over sessions (`[all-fmt,current-fmt]`; sort `i`ndex/`n`ame/`t`ime, `r`ev) | `#{S:#{session_name}(#{loop_index}/#{loop_last_flag});,ACTIVE:#{session_name};}` | `ACTIVE:s0;s1(1/1);` |
| `W`, `W/i,n,t,r` | `format.c:5475` | Loop over windows in session (`[all-fmt,current-fmt]`) | `#{W:#{window_index}:#{window_name};,*#{window_index}:#{window_name};}` | `*0:w0;1:w1;` |
| `P`, `P/i,z,r` | `format.c:5552` | Loop over panes in window (`[all-fmt,current-fmt]`; sort creation/`i`ndex/`z`) | `#{P:#{pane_id};,*#{pane_id};}` | `%0;*%1;%2;` |
| `L`, `L/i,n,t,r` | `format.c:5762` | Loop over attached clients (`[all-fmt,current-fmt]`) | `#{L:#{client_session}(#{loop_index});}` | `s0(0);` |
| `O`, `O/s,g,w,p` | `format.c:5621` | Loop over options in scope (`s`ess, `g`lobal, `w`in, `p`ane; default server) | `#{O/s:#{option_name}=#{option_value};}` | `@myopt=optval;default-size=80x24;` |
| `V`, `V/g,s` | `format.c:5686` | Loop over environment entries (`g`lobal, `s`ession) | `#{V/s:#{environ_name}=#{environ_value}(h=#{environ_hidden},r=#{environ_removed});}` | `DISPLAY=(h=0,r=1);...MY_SESS=sval(h=0,r=0);...` |
| `I/c`, `I/f`, `I/e` | `format.c:6297` | Client terminfo cap (`c`), feature (`f`), or client env (`e`); requires real PTY (`tty.term != NULL`) | `` #{I/c:colors} #{I/f:title} #{I/f:bogus} #{I/e:TERM} (on PTY client; all `''` on ctrl) `` | `1 1 0 xterm-256color` |
| `A`, `A/N` | `format.c:5976` | Status-line animation frame cycle (returns `''` outside `FORMAT_STATUS`) | `` #{A:a,b,c} (via `display-message -p`) `` | `'' (status-line only)` |
| `?` | `format.c:6360` | Conditional `#{?cond,true,false}` and chained `#{?c1,v1,c2,v2,else}` | `#{?window_linked,YES,NO} #{?#{==:#{window_panes},1},one,#{==:#{window_panes},3},three,other}` | `YES three` |
| `#(...)` | `format.c:6818` | Async shell job (cached per client/cmd; non-deterministic/process-bound) | `#(echo hi)` | `(async; empty on first uncached expand)` |
| `#[...]` | `format.c:6806` | Style directive (passed through verbatim by `format_expand`) | `#[fg=red]x#[default]` | `#[fg=red]x#[default]` |
| `#X` aliases | `format.c:6880` | `#D`=`pane_id`, `#F`=`window_flags`, `#H`=`host`, `#h`=`host_short`, `#I`=`window_index`, `#P`=`pane_index`, `#S`=`session_name`, `#T`=`pane_title`, `#W`=`window_name`; escapes `##`, `#,`, `#{`, `#}`, `#:` | `#D\|#F\|#I\|#P\|#S\|#T\|#W` | `%1\|*\|0\|1\|s0\|pane-one\|w0` |

---

## 5. Scenario Corpus Census

Scanned all **283** `.txt` scenario files in the scenario corpus:

- **Directives**: `out`: 1726, `stage`: 301, `corpus`: 148, `fmt`: 146, `err`: 61, `keys`: 52, `shim`: 23, `conf`: 13, `tmux-only`: 9, lines for another implementation only: 6, `startup-config`: 3, `launcher`: 3, `expect-warn`: 2.
- **Total tmux commands parsed**: **3754** invocations across **68** distinct built-in commands (plus **11** invocations of **11** `command-alias` names).
- **24 of the 92 built-in commands never appear** in the corpus (`attach-session`, `choose-client`, `clear-prompt-history`, `clock-mode`, `command-prompt`, `confirm-before`, `customize-mode`, `detach-client`, `display-menu`, `display-panes`, `display-popup`, `find-window`, `list-clients`, `lock-client`, `lock-server`, `lock-session`, `previous-layout`, `refresh-client`, `server-access`, `show-messages`, `show-prompt-history`, `start-server`, `suspend-client`, `wait-for`).

### 5.1 Commands Ordered by Count (with Flag Breakdown)

| Rank | Command | Count | Flags (flag: count) |
|---|---|---|---|

| 1 | `show-options` | 430 | `-g`:325, `-v`:298, `-w`:67, `-s`:53, `-t`:37, `-p`:29, `-A`:22, `-q`:16, `-F`:12, `-H`:11 |
| 2 | `display-message` | 409 | `-p`:392, `-t`:359, `-v`:24, `-d`:18, `-l`:8, `-j`:7, `-C`:3, `-F`:3, `-c`:3, `-N`:2, `-I`:1, `-a`:1 |
| 3 | `set-option` | 347 | `-g`:214, `-s`:77, `-w`:68, `-t`:45, `-u`:45, `-a`:15, `-p`:8, `-F`:2, `-U`:2 |
| 4 | `show-environment` | 293 | `-g`:283, `-t`:9, `-s`:2, `-h`:1 |
| 5 | `run-shell` | 216 | `-C`:16, `-t`:5 |
| 6 | `set-hook` | 167 | `-g`:141, `-u`:73, `-E`:10, `-t`:10, `-B`:3, `-p`:3, `-R`:1, `-T`:1, `-w`:1 |
| 7 | `set-environment` | 157 | `-g`:148, `-u`:101, `-t`:8, `-r`:2, `-F`:1, `-h`:1 |
| 8 | `list-keys` | 134 | `-T`:129, `-F`:43, `-1`:31, `-N`:31, `-O`:9, `-a`:4, `-r`:4, `-P`:1 |
| 9 | `send-keys` | 131 | `-t`:128, `-X`:94, `-N`:31, `-l`:6, `-F`:2, `-R`:2, `-H`:1 |
| 10 | `split-window` | 129 | `-t`:123, `-h`:67, `-d`:61, `-v`:23, `-E`:8, `-p`:7, `-Z`:5, `-F`:4, `-P`:4, `-m`:4, `-B`:3, `-T`:3, `-e`:3, `-k`:3, `-l`:3, `-R`:2, `-S`:2, `-s`:2, `-b`:1, `-c`:1, `-f`:1 |
| 11 | `list-panes` | 129 | `-F`:126, `-t`:125, `-O`:6, `-f`:4, `-a`:1, `-r`:1, `-s`:1 |
| 12 | `new-session` | 96 | `-s`:96, `-d`:95, `-n`:27, `-e`:10, `-c`:9, `-x`:9, `-y`:9, `-A`:3, `-E`:2, `-F`:1, `-P`:1 |
| 13 | `select-pane` | 96 | `-t`:94, `-m`:18, `-T`:17, `-M`:8, `-g`:7, `-d`:6, `-e`:5, `-P`:4, `-R`:3, `-l`:3, `-D`:1, `-L`:1 |
| 14 | `new-window` | 86 | `-n`:82, `-d`:78, `-t`:68, `-S`:5, `-e`:5, `-E`:4, `-F`:3, `-P`:3, `-b`:3, `-c`:2, `-a`:1 |
| 15 | `set-window-option` | 70 | `-t`:36, `-g`:33, `-u`:4, `-F`:3 |
| 16 | `resize-pane` | 68 | `-t`:67, `-Z`:28, `-x`:12, `-y`:10, `-D`:8, `-L`:6, `-U`:5, `-R`:3, `-M`:1 |
| 17 | `capture-pane` | 54 | `-t`:54, `-p`:49, `-E`:42, `-S`:42, `-L`:10, `-e`:10, `-F`:7, `-H`:7, `-b`:7, `-C`:5, `-J`:5, `-N`:4, `-T`:1 |
| 18 | `show-window-options` | 53 | `-v`:51, `-g`:41, `-t`:12, `-F`:1 |
| 19 | `bind-key` | 50 | `-T`:50, `-N`:5, `-r`:2 |
| 20 | `select-layout` | 48 | `-t`:48, `-E`:2, `-o`:1 |
| 21 | `new-pane` | 41 | `-t`:33, `-O`:6, `-X`:6, `-Y`:6, `-x`:6, `-y`:6, `-A`:5, `-L`:2, `-M`:1 |
| 22 | `kill-pane` | 39 | `-t`:39, `-f`:2, `-a`:1 |
| 23 | `select-window` | 37 | `-t`:37 |
| 24 | `source-file` | 35 | `-v`:7, `-F`:6, `-n`:3, `-t`:3, `-q`:2 |
| 25 | `move-pane` | 35 | `-t`:30, `-P`:18, `-X`:5, `-Y`:4, `-s`:4, `-h`:3, `-z`:3, `-M`:2, `-D`:1, `-L`:1 |
| 26 | `list-commands` | 30 | `-F`:29 |
| 27 | `list-windows` | 28 | `-F`:25, `-t`:22, `-O`:6, `-f`:2, `-a`:1, `-r`:1 |
| 28 | `set-buffer` | 26 | `-b`:16, `-n`:5, `-a`:1, `-t`:1 |
| 29 | `list-buffers` | 25 | `-F`:24, `-f`:12, `-O`:1, `-r`:1 |
| 30 | `show-hooks` | 25 | `-g`:20, `-F`:18, `-B`:3, `-t`:1 |
| 31 | `unbind-key` | 23 | `-T`:12, `-a`:8, `-q`:7, `-n`:3 |
| 32 | `break-pane` | 21 | `-s`:21, `-d`:12, `-n`:9, `-t`:8, `-W`:7, `-a`:3, `-x`:2, `-F`:1, `-P`:1, `-X`:1, `-Y`:1, `-b`:1, `-y`:1 |
| 33 | `resize-window` | 21 | `-t`:20, `-x`:13, `-y`:10, `-R`:2, `-A`:1, `-D`:1, `-L`:1, `-U`:1, `-a`:1 |
| 34 | `join-pane` | 17 | `-s`:17, `-t`:17, `-d`:4, `-h`:4, `-l`:4, `-f`:1, `-p`:1, `-v`:1 |
| 35 | `list-sessions` | 16 | `-F`:13, `-O`:11, `-f`:6, `-r`:1 |
| 36 | `kill-window` | 14 | `-t`:14, `-f`:3, `-a`:1 |
| 37 | `rename-window` | 12 | `-t`:11 |
| 38 | `if-shell` | 12 | `-F`:8, `-t`:3 |
| 39 | `swap-pane` | 12 | `-t`:12, `-s`:9, `-D`:2, `-Z`:2, `-d`:2, `-U`:1 |
| 40 | `rename-session` | 9 | `-t`:9 |
| 41 | `load-buffer` | 8 | `-b`:7, `-t`:1 |
| 42 | `kill-session` | 8 | `-t`:8, `-f`:3, `-a`:2, `-C`:1 |
| 43 | `has-session` | 8 | `-t`:8 |
| 44 | `last-pane` | 8 | `-t`:8, `-d`:6, `-e`:3, `-Z`:1 |
| 45 | `respawn-pane` | 7 | `-t`:7, `-k`:5, `-E`:1 |
| 46 | `show-buffer` | 7 | `-b`:7 |
| 47 | `save-buffer` | 7 | `-b`:7 |
| 48 | `wait-for` | 7 | `-S`:2, `-l`:2, `-U`:1, `-w`:1 |
| 49 | `pipe-pane` | 6 | `-t`:6, `-o`:2 |
| 50 | `move-window` | 6 | `-t`:6, `-s`:5, `-d`:2, `-a`:1, `-k`:1, `-r`:1 |
| 51 | `show-prompt-history` | 5 | `-T`:3 |
| 52 | `switch-client` | 5 | `-T`:1, `-c`:1, `-l`:1, `-n`:1, `-t`:1 |
| 53 | `display-panes` | 4 | `-d`:4, `-t`:4 |
| 54 | `clock-mode` | 4 | `-t`:4 |
| 55 | `list-clients` | 3 | *(none)* |
| 56 | `clear-prompt-history` | 3 | `-T`:3 |
| 57 | `show-messages` | 2 | *(none)* |
| 58 | `swap-window` | 2 | `-s`:2, `-t`:2, `-d`:1 |
| 59 | `find-window` | 2 | `-t`:2 |
| 60 | `send-prefix` | 2 | `-2`:2, `-t`:2 |
| 61 | `delete-buffer` | 2 | `-b`:2 |
| 62 | `lock-server` | 1 | *(none)* |
| 63 | `paste-buffer` | 1 | `-b`:1, `-t`:1 |
| 64 | `respawn-window` | 1 | `-k`:1, `-t`:1 |
| 65 | `start-server` | 1 | *(none)* |
| 66 | `next-window` | 1 | `-t`:1 |
| 67 | `previous-window` | 1 | `-t`:1 |
| 68 | `last-window` | 1 | `-t`:1 |

### 5.2 Built-in `format_table[]` Variables in Corpus Ordered by Count (149 of 214)

| Rank | Variable | Count | Rank | Variable | Count | Rank | Variable | Count |
|---|---|---|---|---|---|---|---|---|

| 1 | `pane_index` | 153 | 51 | `pane_command_status` | 5 | 101 | `session_stack` | 1 |
| 2 | `window_index` | 108 | 52 | `pane_current_path` | 5 | 102 | `session_windows` | 1 |
| 3 | `pane_active` | 86 | 53 | `pane_right` | 5 | 103 | `window_active_clients` | 1 |
| 4 | `pane_id` | 84 | 54 | `pane_bottom` | 5 | 104 | `window_active_sessions` | 1 |
| 5 | `pane_height` | 84 | 55 | `session_activity_flag` | 4 | 105 | `window_active_sessions_list` | 1 |
| 6 | `pane_width` | 83 | 56 | `session_alerts` | 4 | 106 | `window_end_flag` | 1 |
| 7 | `session_name` | 79 | 57 | `pane_last` | 4 | 107 | `window_linked` | 1 |
| 8 | `window_name` | 68 | 58 | `pane_synchronized` | 4 | 108 | `window_linked_sessions` | 1 |
| 9 | `pane_z` | 65 | 59 | `pane_mode` | 4 | 109 | `window_linked_sessions_list` | 1 |
| 10 | `pane_floating_flag` | 64 | 60 | `window_cell_height` | 4 | 110 | `window_raw_flags` | 1 |
| 11 | `pane_x` | 62 | 61 | `window_offset_x` | 4 | 111 | `window_stack_index` | 1 |
| 12 | `pane_y` | 62 | 62 | `pane_command_running` | 4 | 112 | `window_start_flag` | 1 |
| 13 | `pane_flags` | 57 | 63 | `pane_pid` | 4 | 113 | `pane_last_output_time` | 1 |
| 14 | `window_layout` | 57 | 64 | `pane_at_left` | 4 | 114 | `pane_output_generation` | 1 |
| 15 | `pane_modal_flag` | 56 | 65 | `pane_at_right` | 4 | 115 | `window_format` | 1 |
| 16 | `window_zoomed_flag` | 33 | 66 | `window_bell_flag` | 3 | 116 | `config_files` | 1 |
| 17 | `buffer_name` | 32 | 67 | `pane_current_command` | 3 | 117 | `buffer_created` | 1 |
| 18 | `pane_title` | 29 | 68 | `pane_unzoomed_width` | 3 | 118 | `client_key_table` | 1 |
| 19 | `window_flags` | 28 | 69 | `pane_unzoomed_height` | 3 | 119 | `client_height` | 1 |
| 20 | `pane_marked_set` | 22 | 70 | `client_pid` | 3 | 120 | `client_session` | 1 |
| 21 | `pane_left` | 21 | 71 | `window_panes` | 3 | 121 | `client_readonly` | 1 |
| 22 | `pane_top` | 21 | 72 | `window_silence_flag` | 2 | 122 | `client_control_mode` | 1 |
| 23 | `pid` | 20 | 73 | `session_silence_flag` | 2 | 123 | `client_termname` | 1 |
| 24 | `window_width` | 20 | 74 | `session_alert` | 2 | 124 | `client_utf8` | 1 |
| 25 | `window_height` | 19 | 75 | `host` | 2 | 125 | `client_user` | 1 |
| 26 | `buffer_sample` | 18 | 76 | `host_short` | 2 | 126 | `user` | 1 |
| 27 | `session_active` | 17 | 77 | `session_format` | 2 | 127 | `alternate_saved_x` | 1 |
| 28 | `window_manual_width` | 16 | 78 | `pane_format` | 2 | 128 | `alternate_saved_y` | 1 |
| 29 | `window_manual_height` | 16 | 79 | `window_offset_y` | 2 | 129 | `bracket_paste_flag` | 1 |
| 30 | `pane_marked` | 14 | 80 | `pane_command_start_time` | 2 | 130 | `cursor_blinking` | 1 |
| 31 | `pane_dead` | 13 | 81 | `pane_last_prompt_time` | 2 | 131 | `cursor_shape` | 1 |
| 32 | `pane_input_off` | 10 | 82 | `pane_command_end_time` | 2 | 132 | `cursor_very_visible` | 1 |
| 33 | `window_activity_flag` | 9 | 83 | `pane_command_duration` | 2 | 133 | `history_all_bytes` | 1 |
| 34 | `pane_dead_status` | 9 | 84 | `wrap_flag` | 2 | 134 | `history_bytes` | 1 |
| 35 | `session_marked` | 9 | 85 | `cursor_flag` | 2 | 135 | `insert_flag` | 1 |
| 36 | `pane_at_top` | 9 | 86 | `client_flags` | 2 | 136 | `keypad_cursor_flag` | 1 |
| 37 | `pane_at_bottom` | 9 | 87 | `client_width` | 2 | 137 | `keypad_flag` | 1 |
| 38 | `pane_private_modes` | 8 | 88 | `client_prefix` | 2 | 138 | `mouse_all_flag` | 1 |
| 39 | `window_marked_flag` | 8 | 89 | `pane_dead_time` | 2 | 139 | `mouse_any_flag` | 1 |
| 40 | `pane_start_command` | 7 | 90 | `session_activity` | 2 | 140 | `mouse_button_flag` | 1 |
| 41 | `client_name` | 7 | 91 | `active_window_index` | 1 | 141 | `mouse_sgr_flag` | 1 |
| 42 | `window_cell_width` | 7 | 92 | `last_window_index` | 1 | 142 | `mouse_standard_flag` | 1 |
| 43 | `pane_in_mode` | 6 | 93 | `pane_search_string` | 1 | 143 | `mouse_utf8_flag` | 1 |
| 44 | `window_visible_layout` | 6 | 94 | `pane_start_command_list` | 1 | 144 | `origin_flag` | 1 |
| 45 | `session_path` | 6 | 95 | `pane_start_path` | 1 | 145 | `scroll_region_lower` | 1 |
| 46 | `window_activity` | 6 | 96 | `pane_zoomed_flag` | 1 | 146 | `scroll_region_upper` | 1 |
| 47 | `buffer_size` | 5 | 97 | `next_session_id` | 1 | 147 | `sixel_support` | 1 |
| 48 | `pane_pipe` | 5 | 98 | `server_sessions` | 1 | 148 | `synchronized_output_flag` | 1 |
| 49 | `window_modal_pane` | 5 | 99 | `session_bell_flag` | 1 | 149 | `session_created` | 1 |
| 50 | `window_bigger` | 5 | 100 | `session_many_attached` | 1 |  |  |  |

### 5.3 Non-`format_table[]` Variables in Corpus (Command-Local, Loop, Hook, Option, and `@user` Lookups — 128 distinct)

Top 50 shown in table; remaining 78 appear 1–2 times each:

| Rank | Variable | Count | Rank | Variable | Count |
|---|---|---|---|---|---|

| 1 | `command` | 66 | 26 | `prev_@local` | 6 |
| 2 | `key_string` | 42 | 27 | `key_string_width` | 6 |
| 3 | `option_name` | 41 | 28 | `hook_current_mode` | 5 |
| 4 | `command_list_name` | 31 | 29 | `hook_previous_mode` | 5 |
| 5 | `hook` | 25 | 30 | `hook_mode_entered` | 5 |
| 6 | `hook_pane` | 17 | 31 | `OVER` | 5 |
| 7 | `option_value` | 16 | 32 | `status-left` | 5 |
| 8 | `key_repeat` | 15 | 33 | `option_array_index` | 5 |
| 9 | `key_command` | 14 | 34 | `option_array_last` | 5 |
| 10 | `key_table` | 14 | 35 | `exit-empty` | 5 |
| 11 | `hook_window` | 14 | 36 | `display-panes-format` | 4 |
| 12 | `hook_fire_count` | 14 | 37 | `hook_width` | 4 |
| 13 | `next_@local` | 13 | 38 | `hook_height` | 4 |
| 14 | `hook_fire_time` | 12 | 39 | `hook_old_width` | 4 |
| 15 | `automatic-rename` | 12 | 40 | `hook_old_height` | 4 |
| 16 | `key_has_repeat` | 10 | 41 | `PLAIN` | 4 |
| 17 | `option_is_array` | 10 | 42 | `option_is_parent` | 4 |
| 18 | `loop_last_flag` | 10 | 43 | `line` | 4 |
| 19 | `hook_event` | 9 | 44 | `allow-set-title` | 4 |
| 20 | `loop_index` | 8 | 45 | `exit-empt` | 4 |
| 21 | `option_array_key` | 8 | 46 | `hook_old_window` | 3 |
| 22 | `option_array_first` | 6 | 47 | `hook_new_window` | 3 |
| 23 | `option_array_count` | 6 | 48 | `next_@onlyone` | 3 |
| 24 | `option_is_hook` | 6 | 49 | `option_is_string` | 3 |
| 25 | `option_is_user` | 6 | 50 | `option_has_value` | 3 |

Remaining non-table variables (ranks 51–128): `option_unset_name` (3), `@activity-captured` (3), `hook_window_index` (3), `@three` (3), `current_file` (3), `missing_name` (2), `@qv` (2), `SESSPLAIN` (2), `NOSUCHVAR` (2), `option_has_array_key` (2), `option_value_only` (2), `hook_argument_0` (2), `hook_flag_t` (2), `hook_pane_command` (2), `hook_session_name` (2), `hook_created_empty` (2), `hook_created_respawn` (2), `hook_old_window_index` (2), `hook_new_window_index` (2), `key_table_width` (2), `status-format[7]` (2), `status-format[missing]` (2), `update-environment[7]` (2), `update-environment[missing]` (2), `mode-style` (2), `HOME` (2), `nosuchname` (2), `key_note` (1), `command_list_alias` (1), `MASKED` (1), `GONE` (1), `HID` (1), `prev_@onlyone` (1), `next_@glob` (1), `prev_@glob` (1), `next_@sess` (1), `prev_@sess` (1), `next_@pane` (1), `prev_@pane` (1), `next_window_index` (1), `prev_window_index` (1), `next_window_active` (1), `prev_window_active` (1), `@glob` (1), `@local` (1), `hook_monitor_target` (1), `hook_monitor_format` (1), `not_a_tmux_variable` (1), `hook_pane_current_path` (1), `hook_window_name` (1), `hook_session` (1), `hook_arguments` (1), `hook_new_pane` (1), `hook_old_pane` (1), `hook_marked` (1), `hook_client` (1), `@flag` (1), `hook_value` (1), `status-right` (1), `command-alias` (1), `command-alias[4]` (1), `command-alias[9]` (1), `command-alias[named]` (1), `command-alias[missing]` (1), `status-format` (1), `status-format[4]` (1), `status-format[9]` (1), `status-format[named]` (1), `update-environment` (1), `update-environment[4]` (1), `update-environment[9]` (1), `update-environment[named]` (1), `pane-border-style` (1), `pane-active-border-style` (1), `window-style` (1), `@cf-root-full` (1), `@cf-child-full` (1).


Single-char aliases in corpus (**8** occurrences): `#I`: 2, `#W`: 2, `#H`: 1, `#h`: 1, `#P`: 1, `#S`: 1.

### 5.4 Format Modifiers Ordered by Count (34 base modifiers)

| Rank | Base Modifier | Count | Detailed Forms Seen |
|---|---|---|---|

| 1 | `?` | 54 | `?`:54 |
| 2 | `==` | 32 |  |
| 3 | `l` | 31 | `l`:31 |
| 4 | `O` | 23 | `O`:9, `O/g`:1, `O/gp`:1, `O/gs`:1, `O/gsw`:1, `O/gw`:1, `O/p`:1, `O/s`:1, `O/sp`:1, `O/sw`:1, … (+5 more) |
| 5 | `w` | 23 | `w`:23 |
| 6 | `a` | 21 | `a`:21 |
| 7 | `W` | 19 | `W`:16, `W/n`:1, `W/nr`:1, `W/r`:1 |
| 8 | `n` | 18 | `n`:18 |
| 9 | `R` | 16 | `R`:16 |
| 10 | `=` | 11 | `==`:32, `=`:11 |
| 11 | `E` | 11 | `E`:11 |
| 12 | `e` | 10 |  |
| 13 | `p` | 9 | `p`:9 |
| 14 | `S` | 6 | `S`:5, `S/t`:1 |
| 15 | `s` | 5 | `s`:5 |
| 16 | `m` | 5 | `m`:4, `m/ri`:1 |
| 17 | `T` | 5 | `T`:5 |
| 18 | `!=` | 4 | `!=`:4 |
| 19 | `q` | 3 | `q`:2, `q/s`:1 |
| 20 | `!!` | 3 | `!!`:3 |
| 21 | `t` | 2 | `t`:2 |
| 22 | `b` | 2 | `b`:2 |
| 23 | `P` | 2 | `P`:2 |
| 24 | `N` | 2 | `N/s`:1, `N/w`:1 |
| 25 | `>=` | 2 | `>=`:2 |
| 26 | `c` | 1 | `c`:1 |
| 27 | `C` | 1 | `C`:1 |
| 28 | `<` | 1 | `<`:1 |
| 29 | `>` | 1 | `>`:1 |
| 30 | `<=` | 1 | `<=`:1 |
| 31 | `&&` | 1 | `&&`:1 |
| 32 | `!` | 1 | `!`:1 |
| 33 | `\|\|` | 1 |  |
| 34 | `d` | 1 | `d`:1 |

### 5.5 Modeling Priority Takeaway

The top 25 commands account for **~85%** of all corpus traffic: options/hooks (`show-options`, `set-option`, `set-hook`, `set-window-option`, `show-window-options`), format output (`display-message`), environments (`show-environment`, `set-environment`), key bindings (`list-keys`, `bind-key`), and core topology/layout (`split-window`, `list-panes`, `new-session`, `select-pane`, `new-window`, `resize-pane`, `select-layout`, `new-pane`, `kill-pane`, `select-window`, `move-pane`, `capture-pane`). Among format features, geometry/topology variables (`pane_index`, `window_index`, `pane_active`, `pane_id`, `pane_width/height`, `pane_floating_flag`, `pane_z`, `pane_modal_flag`, `window_layout`, `session_name`, `window_name`), command-local fields (`command`, `key_*`, `option_*`, `hook_*`, `loop_*`), and the top 15 modifiers (`?`, `==`, `l`, `O`, `w`, `a`, `W`, `n`, `R`, `=`, `E`, `e`, `p`, `S`, `s`, `m`) cover >94% of all format expressions in the corpus.

---

## 6. Observer Script (`compat/server_observe.py`)

`compat/server_observe.py` implements the Section 1 dump with stdlib-only Python (no comments, no docstrings).

### CLI & Input Format

```bash
python3 compat/server_observe.py [--tmux PATH] [--attach TARGET] <spec.json | ->
```

- `--tmux PATH`: path to `tmux` binary (default: `tmux` on `PATH`).
- `--attach TARGET`: optional; attaches a background control-mode client (`-C attach-session -t TARGET -f no-output,ignore-size,new-layouts`) after `setup` so client-requiring commands (`switch-client`, `refresh-client`, etc.) and target defaults can be observed without resizing windows. Can also be set via `"attach": "s0"` in the JSON file.
- Input JSON: `{"setup": [[argv...], ...], "steps": [[argv...], ...]}`. Any step may alternatively be `{"argv": [...], "stdin": "..."}` or `{"argv": [...], "stdin_hex": "..."}` (for binary `load-buffer -`), and any argv item may be `{"hex": "..."}` for non-UTF-8 arguments.
- Isolation: private socket `-L so-<pid>-<rand8> -f /dev/null`, private empty `HOME` and `TMUX_TMPDIR` inside a `TemporaryDirectory`, minimal sanitized env (`PATH`, `LANG=C.UTF-8`, `LC_ALL=C.UTF-8`, `TERM=xterm-256color`, `SHELL=/bin/sh`). Starts with `start-server ; set-option -s exit-empty off`, runs `setup`, and restores default `exit-empty` (`set-option -su exit-empty`) if `setup` created ≥ 1 session and did not explicitly configure `exit-empty`.

### Output JSONL Schema

One JSON object per executed step:

- Normal step: `{"exit": n, "stdout": "...", "stderr": "...", "state": {...}}` where non-UTF-8 bytes in `stdout`, `stderr`, or any `state` string are encoded as `\xNN`, and tmux IDs are preserved verbatim (`$0`, `@0`, `%0`).
- If the server is gone after a step: prints `{"server_gone": true}` and stops immediately.
- Top-level `state` keys: `next_session_id`, `marked`, `sessions_by_activity`, `sessions_by_creation`, `sessions` (with embedded `winlinks`), `windows` (with `layout_v1`, `visible_layout_v1`, `layout_v2`, `visible_layout_v2`, `pane_stack`, `panes_by_activity`, `panes`), `options` (`server`, `global_session`, `global_window`, `sessions`, `windows`, `panes`, `monitors`), `environ` (`global`, `sessions`), `buffers` (with raw `data` and `top_automatic`), `key_tables`, `clients`, `clients_by_activity`.

---

## 7. 161-Step Observed Trace on tmux 3.8

Executed `python3 compat/server_observe.py` on the cloud box against the pinned tmux 3.8.

**Setup**:
1. `["set-option", "-g", "automatic-rename", "off"]`
2. `["new-session", "-d", "-s", "alpha", "-x", "80", "-y", "24", "-n", "main", "cat", "-"]`

Baseline after setup: `$0` (`alpha`, `80x24`), `@0` (`main`, `%0` `cat -`, `automatic-rename off`), `next_session_id=$1`, no buffers, default key tables.

Notable tmux 3.8 behaviors directly visible in the trace:
- **Step 2 & 16**: `new-session -t alpha` creates session group `alpha`; even after killing the second member (`alpha-g`), `$0` stays grouped with `group_size=1`, while `window_linked` drops back to `False` (`window_linked_sessions` counts distinct session groups, staying `1` throughout!).
- **Step 91**: `respawn-pane -k -E` on a living pane with `remain-on-exit on` leaves `PANE_STATUSREADY` set when `SIGHUP` reaps the old child, causing `pane_dead` (`format.c:2262`, which checks `fd == -1 && PANE_STATUSREADY` without checking `PANE_EMPTY`) to report `dead=True`.
- **Step 105 & 115**: Changing `pane-base-index` mutates JSON v2 `layout_v2` on every window because v2 embeds `"i": pane_index` (`layout-custom.c:389`).
- **Step 133 -> 139 -> 142**: `set-buffer -a -b buffer0 +appended` clears `buffer0`'s `automatic` flag because `-b` named it explicitly; once `buffer1` is deleted at step 139, `delete-buffer` (no `-b`) at step 142 fails (`no buffer`) despite 3 named buffers remaining.

| Step | Command (`argv`) | Exit | Observed State Changes |
|---|---|---|---|

| 1 | `new-session -d -s beta -x 100 -y 30 -n work cat -` | 0 | next_sid->$2; +sess $1(beta 100x30 wl=[0:@1]); +win @1(work 100x30 panes=[%1]); opt($1) +default-size='100x30'; opt(@1) +automatic-rename='off' |
| 2 | `new-session -d -s gamma -t alpha` | 0 | next_sid->$3; $0.group:None(0,None)->alpha(2,alpha,gamma); +sess $2(gamma grp=alpha(2) wl=[0:@0]); @0.linked:False/1->True/1 |
| 3 | `new-session -d -s delta -x 80 -y 24 -n d0 -c /tmp cat -` | 0 | next_sid->$4; +sess $3(delta path=/tmp wl=[0:@3]); +win @3(d0 80x24 panes=[%3]) |
| 4 | `new-session -d -s dup -x 80 -y 24 cat -` | 0 | next_sid->$5; +sess $4(dup wl=[0:@4]); +win @4(cat 80x24 panes=[%4]) |
| 5 | `new-session -d -s dup -x 80 -y 24 cat -` | 1 (duplicate session: dup) | (no state change) |
| 6 | `rename-session -t dup epsilon` | 0 | $4.name:dup->epsilon |
| 7 | `has-session -t epsilon` | 0 | (no state change) |
| 8 | `has-session -t nonexistent` | 1 (can't find session: nonexistent) | (no state change) |
| 9 | `new-session -d -t alpha -s alpha2` | 0 | next_sid->$6; $0.group:alpha(2,alpha,gamma)->alpha(3,alpha,gamma,alpha2); $2.group:alpha(2,alpha,gamma)->alpha(3,alpha,gamma,alpha2); +sess $5(alpha2 grp=alpha(3) wl=[0:@0]) |
| 10 | `kill-session -t alpha2` | 0 | $0.group:alpha(3,alpha,gamma,alpha2)->alpha(2,alpha,gamma); $2.group:alpha(3,alpha,gamma,alpha2)->alpha(2,alpha,gamma); -sess $5(alpha2) |
| 11 | `kill-session -t epsilon` | 0 | -sess $4(epsilon); -win @4(cat) |
| 12 | `kill-session -t delta` | 0 | -sess $3(delta); -win @3(d0) |
| 13 | `set-option -t beta default-size 90x28` | 0 | opt($1) default-size:'100x30'->'90x28' |
| 14 | `rename-session -t gamma alpha-g` | 0 | $0.group:alpha(2,alpha,gamma)->alpha(2,alpha,alpha-g); $2.name:gamma->alpha-g; $2.group:alpha(2,alpha,gamma)->alpha(2,alpha,alpha-g) |
| 15 | `list-sessions -F #{session_id}:#{session_name}:#{session_group}` | 0 | (no state change) |
| 16 | `kill-session -t alpha-g` | 0 | $0.group:alpha(2,alpha,alpha-g)->alpha(1,alpha); -sess $2(alpha-g); @0.linked:True/1->False/1 |
| 17 | `new-window -t alpha -n ed cat -` | 0 | $0.cur=1 stack=[1, 0]; $0.wl:[0:@0]->[0:@0,1:@6]; +win @6(ed 80x24 panes=[%6]) |
| 18 | `new-window -d -t alpha:5 -n logs cat -` | 0 | $0.wl:[0:@0,1:@6]->[0:@0,1:@6,5:@7]; +win @7(logs 80x24 panes=[%7]) |
| 19 | `new-window -t alpha -n build -E` | 0 | $0.cur=2 stack=[2, 1, 0]; $0.wl:[0:@0,1:@6,5:@7]->[0:@0,1:@6,2:@8,5:@7]; +win @8(build 80x24 panes=[%8(E)]) |
| 20 | `select-window -t alpha:0` | 0 | $0.cur=0 stack=[0, 2, 1] |
| 21 | `last-window -t alpha` | 0 | $0.cur=2 stack=[2, 0, 1] |
| 22 | `previous-window -t alpha` | 0 | $0.cur=1 stack=[1, 2, 0] |
| 23 | `next-window -t alpha` | 0 | $0.cur=2 stack=[2, 1, 0] |
| 24 | `select-window -t alpha:1` | 0 | $0.cur=1 stack=[1, 2, 0] |
| 25 | `rename-window -t alpha:1 editor` | 0 | @6.name:ed->editor |
| 26 | `resize-window -t alpha:1 -x 120 -y 40` | 0 | @6.size:80x24->120x40 manual=120x40; @6.v1=ab03,120x40,0,0,6; opt(@6) +window-size='manual' |
| 27 | `resize-window -t alpha:1 -L 10` | 0 | @6.size:120x40->110x40 manual=110x40; @6.v1=aac3,110x40,0,0,6 |
| 28 | `resize-window -t alpha:1 -D 5` | 0 | @6.size:110x40->110x45 manual=110x45; @6.v1=bec3,110x45,0,0,6 |
| 29 | `resize-window -t alpha:1 -U 5` | 0 | @6.size:110x45->110x40 manual=110x40; @6.v1=aac3,110x40,0,0,6 |
| 30 | `resize-window -t alpha:1 -R 10` | 0 | @6.size:110x40->120x40 manual=120x40; @6.v1=ab03,120x40,0,0,6 |
| 31 | `link-window -d -s alpha:1 -t beta:3` | 0 | $1.wl:[0:@1]->[0:@1,3:@6]; @6.linked:False/1->True/2 |
| 32 | `link-window -s alpha:5 -t beta:4` | 0 | $1.cur=4 stack=[4, 0]; $1.wl:[0:@1,3:@6]->[0:@1,3:@6,4:@7]; @7.linked:False/1->True/2 |
| 33 | `swap-window -s alpha:1 -t alpha:2` | 0 | $0.wl:[0:@0,1:@6,2:@8,5:@7]->[0:@0,1:@8,2:@6,5:@7] |
| 34 | `swap-window -d -s alpha:0 -t beta:0` | 0 | $0.cur=0 stack=[0, 1, 2]; $0.wl:[0:@0,1:@8,2:@6,5:@7]->[0:@1,1:@8,2:@6,5:@7]; $1.cur=0 stack=[0, 4]; $1.wl:[0:@1,3:@6,4:@7]->[0:@0,3:@6,4:@7] |
| 35 | `swap-window -d -s alpha:0 -t beta:0` | 0 | $0.wl:[0:@1,1:@8,2:@6,5:@7]->[0:@0,1:@8,2:@6,5:@7]; $1.wl:[0:@0,3:@6,4:@7]->[0:@1,3:@6,4:@7] |
| 36 | `move-window -d -s alpha:2 -t alpha:3` | 0 | $0.cur=0 stack=[0, 1]; $0.wl:[0:@0,1:@8,2:@6,5:@7]->[0:@0,1:@8,3:@6,5:@7] |
| 37 | `move-window -d -s alpha:3 -t beta:7` | 0 | $0.wl:[0:@0,1:@8,3:@6,5:@7]->[0:@0,1:@8,5:@7]; $1.wl:[0:@1,3:@6,4:@7]->[0:@1,3:@6,4:@7,7:@6]; @6.linked:True/2->True/1 |
| 38 | `move-window -d -s beta:7 -t alpha:2` | 0 | $0.wl:[0:@0,1:@8,5:@7]->[0:@0,1:@8,2:@6,5:@7]; $1.wl:[0:@1,3:@6,4:@7,7:@6]->[0:@1,3:@6,4:@7]; @6.linked:True/1->True/2 |
| 39 | `move-window -r -t alpha` | 0 | $0.wl:[0:@0,1:@8,2:@6,5:@7]->[0:@0,1:@8,2:@6,3:@7] |
| 40 | `unlink-window -t beta:3` | 0 | $1.wl:[0:@1,3:@6,4:@7]->[0:@1,4:@7]; @6.linked:True/2->False/1 |
| 41 | `unlink-window -k -t beta:4` | 0 | $1.cur=0 stack=[0]; $1.wl:[0:@1,4:@7]->[0:@1]; @7.linked:True/2->False/1 |
| 42 | `unlink-window -t alpha:3` | 1 (window only linked to one session) | (no state change) |
| 43 | `unlink-window -k -t alpha:3` | 0 | $0.wl:[0:@0,1:@8,2:@6,3:@7]->[0:@0,1:@8,2:@6]; -win @7(logs) |
| 44 | `new-window -d -t beta -n scratch cat -` | 0 | $1.wl:[0:@1]->[0:@1,1:@9]; +win @9(scratch 90x28 panes=[%9]) |
| 45 | `kill-window -t beta:scratch` | 0 | $1.wl:[0:@1,1:@9]->[0:@1]; -win @9(scratch) |
| 46 | `kill-window -t alpha:1` | 0 | $0.cur=0 stack=[0]; $0.wl:[0:@0,1:@8,2:@6]->[0:@0,2:@6]; -win @8(build) |
| 47 | `split-window -t alpha:0 -h cat -` | 0 | @0.pstack=['%10', '%0']; @0.v1=4159,80x24,0,0{40x24,0,0,0,39x24,41,0,10}; +pane %10@@0(39x24@41,0) |
| 48 | `split-window -t alpha:0 -v cat -` | 0 | @0.pstack=['%11', '%10', '%0']; @0.v1=827d,80x24,0,0{40x24,0,0,0,39x24,41,0[39x12,41,0,10,39x11,41,13,11]}; +pane %11@@0(39x11@41,13) |
| 49 | `split-window -t alpha:0 -fb -v -l 6 cat -` | 0 | @0.pstack=['%12', '%11', '%10', '%0']; @0.v1=e8ba,80x24,0,0[80x6,0,0,12,80x17,0,7{40x17,0,7,0,39x17,41,7[39x8,41,7,10,39x8,41,16,11]}]; +pane %12@@0(80x6@0,0) |
| 50 | `select-pane -t alpha:0.0` | 0 | (no state change) |
| 51 | `select-pane -t alpha:0.2` | 0 | @0.pstack=['%10', '%12', '%11', '%0']; @0.v2 changed |
| 52 | `last-pane -t alpha:0` | 0 | @0.pstack=['%12', '%10', '%11', '%0']; @0.v2 changed |
| 53 | `select-pane -t alpha:0 -D` | 0 | @0.pstack=['%10', '%12', '%11', '%0']; @0.v2 changed |
| 54 | `select-pane -t alpha:0 -R` | 0 | @0.pstack=['%0', '%10', '%12', '%11']; @0.v2 changed |
| 55 | `select-pane -t alpha:0 -L` | 0 | @0.pstack=['%10', '%0', '%12', '%11']; @0.v2 changed |
| 56 | `select-pane -t alpha:0 -U` | 0 | @0.pstack=['%12', '%10', '%0', '%11']; @0.v2 changed |
| 57 | `select-pane -t alpha:0.1 -T custom-title` | 0 | %0.title->'custom-title' |
| 58 | `select-pane -t alpha:0.1 -d` | 0 | %0.input_off->True |
| 59 | `select-pane -t alpha:0.1 -e` | 0 | %0.input_off->False |
| 60 | `select-pane -t alpha:0.2 -m` | 0 | marked:none->$0:0.%10 |
| 61 | `select-pane -t alpha:0.0 -m` | 0 | marked:$0:0.%10->$0:0.%12 |
| 62 | `select-pane -M` | 0 | marked:$0:0.%12->none |
| 63 | `select-pane -t alpha:0.2 -m` | 0 | marked:none->$0:0.%10 |
| 64 | `resize-pane -t alpha:0.2 -x 30` | 0 | @0.v1=8138,80x24,0,0[80x6,0,0,12,80x17,0,7{49x17,0,7,0,30x17,50,7[30x8,50,7,10,30x8,50,16,11]}] |
| 65 | `resize-pane -t alpha:0.2 -y 10` | 0 | @0.v1=c6dc,80x24,0,0[80x6,0,0,12,80x17,0,7{49x17,0,7,0,30x17,50,7[30x10,50,7,10,30x6,50,18,11]}] |
| 66 | `resize-pane -t alpha:0.2 -L 4` | 0 | @0.v1=27ef,80x24,0,0[80x6,0,0,12,80x17,0,7{45x17,0,7,0,34x17,46,7[34x10,46,7,10,34x6,46,18,11]}] |
| 67 | `resize-pane -t alpha:0.2 -D 2` | 0 | @0.v1=0acf,80x24,0,0[80x6,0,0,12,80x17,0,7{45x17,0,7,0,34x17,46,7[34x12,46,7,10,34x4,46,20,11]}] |
| 68 | `resize-pane -t alpha:0.2 -Z` | 0 | @0.zoomed:False->True; @0.pstack=['%10', '%12', '%0', '%11']; @0.v1=0acf,80x24,0,0[80x6,0,0,12,80x17,0,7{45x17,0,7,0,34x17,46,7[34x12,46,7,10,34x4,46,20,11]}] vis_v1=595f,80x24,0,0,10 |
| 69 | `resize-pane -t alpha:0.2 -Z` | 0 | @0.zoomed:True->False; @0.v1=0acf,80x24,0,0[80x6,0,0,12,80x17,0,7{45x17,0,7,0,34x17,46,7[34x12,46,7,10,34x4,46,20,11]}] |
| 70 | `swap-pane -t alpha:0.1` | 0 | @0.pstack=['%0', '%10', '%12', '%11']; @0.v1=e361,80x24,0,0[80x6,0,0,12,80x17,0,7{45x17,0,7,10,34x17,46,7[34x12,46,7,0,34x4,46,20,11]}]; @0.panes:['%12', '%0', '%10', '%11']->['%12', '%10', '%0', '%11'] |
| 71 | `swap-pane -d -s alpha:0.0 -t alpha:0.3` | 0 | @0.v1=0361,80x24,0,0[80x6,0,0,11,80x17,0,7{45x17,0,7,10,34x17,46,7[34x12,46,7,0,34x4,46,20,12]}]; @0.panes:['%12', '%10', '%0', '%11']->['%11', '%10', '%0', '%12'] |
| 72 | `rotate-window -t alpha:0` | 0 | @0.pstack=['%12', '%0', '%10', '%11']; @0.v1=0ace,80x24,0,0[80x6,0,0,10,80x17,0,7{45x17,0,7,0,34x17,46,7[34x12,46,7,12,34x4,46,20,11]}]; @0.panes:['%11', '%10', '%0', '%12']->['%10', '%0', '%12', '%11'] |
| 73 | `rotate-window -D -t alpha:0` | 0 | @0.pstack=['%0', '%12', '%10', '%11']; @0.v1=0361,80x24,0,0[80x6,0,0,11,80x17,0,7{45x17,0,7,10,34x17,46,7[34x12,46,7,0,34x4,46,20,12]}]; @0.panes:['%10', '%0', '%12', '%11']->['%11', '%10', '%0', '%12'] |
| 74 | `select-layout -t alpha:0 even-horizontal` | 0 | @0.v1=1390,80x24,0,0{20x24,0,0,11,19x24,21,0,10,19x24,41,0,0,19x24,61,0,12} |
| 75 | `select-layout -t alpha:0 even-vertical` | 0 | @0.v1=fbaf,80x24,0,0[80x6,0,0,11,80x5,0,7,10,80x5,0,13,0,80x5,0,19,12] |
| 76 | `select-layout -t alpha:0 main-horizontal` | 0 | @0.v1=27d9,80x24,0,0[80x22,0,0,11,80x1,0,23{26x1,0,23,10,26x1,27,23,0,26x1,54,23,12}] |
| 77 | `select-layout -t alpha:0 main-vertical` | 0 | @0.v1=d473,80x24,0,0{78x24,0,0,11,1x24,79,0[1x8,79,0,10,1x7,79,9,0,1x7,79,17,12]} |
| 78 | `select-layout -t alpha:0 tiled` | 0 | @0.v1=b1d5,80x24,0,0[80x11,0,0{39x11,0,0,11,40x11,40,0,10},80x12,0,12{39x12,0,12,0,40x12,40,12,12}] |
| 79 | `next-layout -t alpha:0` | 0 | @0.v1=1390,80x24,0,0{20x24,0,0,11,19x24,21,0,10,19x24,41,0,0,19x24,61,0,12} |
| 80 | `previous-layout -t alpha:0` | 0 | @0.v1=b1d5,80x24,0,0[80x11,0,0{39x11,0,0,11,40x11,40,0,10},80x12,0,12{39x12,0,12,0,40x12,40,12,12}] |
| 81 | `select-layout -t alpha:0 -o` | 0 | @0.v1=1390,80x24,0,0{20x24,0,0,11,19x24,21,0,10,19x24,41,0,0,19x24,61,0,12} |
| 82 | `new-pane -t alpha:0 -f -x 24 -y 8 cat -` | 0 | @0.pstack=['%13', '%0', '%12', '%10', '%11']; @0.v2 changed; +pane %13@@0(22x6@4,2 float,z=0) |
| 83 | `new-pane -t alpha:0 -f -E -x 18 -y 6` | 0 | @0.pstack=['%14', '%13', '%0', '%12', '%10', '%11']; @0.v2 changed; +pane %14@@0(16x4@8,4 float,z=0,empty) |
| 84 | `new-pane -t alpha:0 -f -O -E -x 16 -y 5` | 0 | @0.modal:None->%15; @0.pstack=['%15', '%14', '%13', '%0', '%12', '%10', '%11']; @0.v2 changed; +pane %15@@0(14x3@12,6 float,z=0,modal,empty) |
| 85 | `kill-pane -t alpha:0` | 0 | @0.modal:%15->None; @0.pstack=['%14', '%13', '%0', '%12', '%10', '%11']; @0.v2 changed; -pane %15@@0 |
| 86 | `kill-pane -t alpha:0` | 0 | @0.pstack=['%13', '%0', '%12', '%10', '%11']; @0.v2 changed; -pane %14@@0 |
| 87 | `break-pane -d -s alpha:0.4 -t alpha: -n floated-out` | 0 | $0.wl:[0:@0,2:@6]->[0:@0,1:@10,2:@6]; @0.pstack=['%0', '%12', '%10', '%11']; @0.v2 changed; -pane %13@@0; +win @10(floated-out 80x24 panes=[%13]) |
| 88 | `join-pane -d -s alpha:floated-out.0 -t alpha:0 -h` | 0 | $0.wl:[0:@0,1:@10,2:@6]->[0:@0,2:@6]; @0.v1=3643,80x24,0,0{20x24,0,0,11,19x24,21,0,10,9x24,41,0,0,9x24,51,0,13,19x24,61,0,12}; +pane %13@@0(9x24@51,0); -win @10(floated-out) |
| 89 | `move-pane -d -s alpha:0.4 -t beta:0 -v` | 0 | @0.pstack=['%0', '%10', '%11']; @0.v1=4b77,80x24,0,0{20x24,0,0,11,19x24,21,0,10,9x24,41,0,0,29x24,51,0,13}; -pane %12@@0; @1.v1=e38d,100x30,0,0[100x15,0,0,1,100x14,0,16,12]; +pane %12@@1(100x14@0,16) |
| 90 | `set-option -w -t beta:0 remain-on-exit on` | 0 | opt(@1) +remain-on-exit='on' |
| 91 | `respawn-pane -k -E -t beta:0.1` | 0 | %12.proc(empty=False,dead=True,cmd='cat -') |
| 92 | `kill-pane -t beta:0.1` | 0 | @1.v1=a87e,100x30,0,0,1; -pane %12@@1 |
| 93 | `copy-mode -t alpha:0.0` | 0 | %11.mode:None->copy-mode |
| 94 | `send-keys -t alpha:0.0 -X cancel` | 0 | %11.mode:copy-mode->None |
| 95 | `clock-mode -t alpha:0.0` | 0 | %11.mode:None->clock-mode |
| 96 | `send-keys -t alpha:0.0 q` | 0 | (no state change) |
| 97 | `set-option -w -t alpha:0 synchronize-panes on` | 0 | %0.sync->True; %10.sync->True; %11.sync->True; %13.sync->True; opt(@0) +synchronize-panes='on' |
| 98 | `set-option -w -t alpha:0 synchronize-panes off` | 0 | %0.sync->False; %10.sync->False; %11.sync->False; %13.sync->False; opt(@0) synchronize-panes:'on'->'off' |
| 99 | `set-option -s escape-time 25` | 0 | opt(server) escape-time:'10'->'25' |
| 100 | `set-option -s command-alias[10] myls=list-sessions` | 0 | opt(server) +command-alias[10]='myls=list-sessions' |
| 101 | `set-option -su command-alias[10]` | 0 | opt(server) -command-alias[10] |
| 102 | `set-option -g base-index 1` | 0 | opt(g-sess) base-index:'0'->'1' |
| 103 | `set-option -g @global-str hello\nworld` | 0 | opt(g-sess) +@global-str='hello\\nworld' |
| 104 | `set-option -ga @global-str !` | 0 | opt(g-sess) @global-str:'hello\\nworld'->'hello\\nworld!' |
| 105 | `set-option -gw pane-base-index 1` | 0 | @0.v2 changed; @0.pane_indices:[0, 1, 2, 3]->[1, 2, 3, 4]; @1.v2 changed; @1.pane_indices:[0]->[1]; @6.v2 changed; @6.pane_indices:[0]->[1]; opt(g-win) pane-base-index:'0'->'1' |
| 106 | `set-option -t alpha status off` | 0 | opt($0) +status='off' |
| 107 | `set-option -t alpha @sess-tag s-alpha` | 0 | opt($0) +@sess-tag='s-alpha' |
| 108 | `set-option -w -t alpha:0 monitor-activity on` | 0 | opt(@0) +monitor-activity='on' |
| 109 | `set-option -w -t alpha:0 @win-tag w-zero` | 0 | opt(@0) +@win-tag='w-zero' |
| 110 | `set-option -p -t alpha:0.1 @pane-tag p-one` | 0 | opt(%11) +@pane-tag='p-one' |
| 111 | `set-option -p -t alpha:0.1 allow-passthrough on` | 0 | opt(%11) +allow-passthrough='on' |
| 112 | `set-option -pu -t alpha:0.1 @pane-tag` | 0 | opt(%11) -@pane-tag |
| 113 | `set-option -wu -t alpha:0 monitor-activity` | 0 | opt(@0) -monitor-activity |
| 114 | `set-option -gu base-index` | 0 | opt(g-sess) base-index:'1'->'0' |
| 115 | `set-option -gwu pane-base-index` | 0 | @0.v2 changed; @0.pane_indices:[1, 2, 3, 4]->[0, 1, 2, 3]; @1.v2 changed; @1.pane_indices:[1]->[0]; @6.v2 changed; @6.pane_indices:[1]->[0]; opt(g-win) pane-base-index:'1'->'0' |
| 116 | `set-hook -g session-renamed display-message renamed` | 0 | opt(g-sess) -session-renamed; opt(g-sess) +session-renamed[0]='display-message renamed' |
| 117 | `set-hook -g -B @deadmon:%*:#{pane_dead} display-message died` | 0 | opt(g-sess) +@deadmon='display-message died'; monitors.g-sess=[{'name': '@deadmon', 'target': '%*', 'format': '#{pane_dead}'}] |
| 118 | `set-hook -gu session-renamed` | 0 | opt(g-sess) +session-renamed='<empty-array>'; opt(g-sess) -session-renamed[0] |
| 119 | `set-environment -g FOO bar` | 0 | env(global) +FOO='bar' |
| 120 | `set-environment -g MULTILINE line1\nline2=val` | 0 | env(global) +MULTILINE='line1\\nline2=val' |
| 121 | `set-environment -gh HIDDEN_G secret` | 0 | env(global) +HIDDEN_G='secret'[hidden] |
| 122 | `set-environment -gr REMOVED_G` | 0 | env(global) +REMOVED_G=None[removed] |
| 123 | `set-environment -gh HID_REM will-hide-remove` | 0 | env(global) +HID_REM='will-hide-remove'[hidden] |
| 124 | `set-environment -gr HID_REM` | 0 | env(global) HID_REM->None[hidden,removed] |
| 125 | `set-environment -gu FOO` | 0 | env(global) -FOO |
| 126 | `set-environment -t alpha S_KEY s_val` | 0 | env($0) +S_KEY='s_val' |
| 127 | `set-environment -t alpha -h S_HID s_secret` | 0 | env($0) +S_HID='s_secret'[hidden] |
| 128 | `set-environment -t alpha -r S_REM` | 0 | env($0) +S_REM=None[removed] |
| 129 | `set-environment -t alpha -u S_KEY` | 0 | env($0) -S_KEY |
| 130 | `set-environment -t beta B_ONLY beta_v` | 0 | env($1) +B_ONLY='beta_v' |
| 131 | `set-buffer first-auto` | 0 | +buf 'buffer0'(len=10,top_auto=True,data='first-auto') |
| 132 | `set-buffer second-auto` | 0 | buf 'buffer0'(len=10,top_auto=False,data='first-auto'); +buf 'buffer1'(len=11,top_auto=True,data='second-auto') |
| 133 | `set-buffer -a -b buffer0 +appended` | 0 | buf 'buffer0'(len=19,top_auto=False,data='first-auto+appended'); buf_order=['buffer0', 'buffer1'] |
| 134 | `set-buffer -b named-buf hello world` | 0 | +buf 'named-buf'(len=11,top_auto=False,data='hello world') |
| 135 | `set-buffer -b named-buf -n renamed-buf` | 0 | -buf 'named-buf'; +buf 'renamed-buf'(len=11,top_auto=False,data='hello world') |
| 136 | `set-buffer -b semi\; ends-semi` | 0 | +buf 'semi;'(len=9,top_auto=False,data='ends-semi') |
| 137 | `load-buffer -b raw-bin - (stdin_hex=000180ff68690a00)` | 0 | +buf 'raw-bin'(len=8,top_auto=False,data='\\x00\\x01\\\\x80\\\\xffhi\\n\\x00') |
| 138 | `capture-pane -t alpha:0.0 -b cap0` | 0 | +buf 'cap0'(len=24,top_auto=False,data='\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n\\n') |
| 139 | `delete-buffer -b buffer1` | 0 | -buf 'buffer1' |
| 140 | `delete-buffer -b semi\;` | 0 | -buf 'semi;' |
| 141 | `delete-buffer -b cap0` | 0 | -buf 'cap0' |
| 142 | `delete-buffer` | 1 (no buffer) | (no state change) |
| 143 | `delete-buffer -b nonexistent` | 1 (unknown buffer: nonexistent) | (no state change) |
| 144 | `bind-key -T prefix M-z list-sessions` | 0 | +key prefix:M-z->'list-sessions'(r=False,note=None) |
| 145 | `bind-key -r -N custom repeat -T prefix M-y next-window` | 0 | +key prefix:M-y->'next-window'(r=True,note='custom repeat') |
| 146 | `bind-key -T root F12 select-window -n` | 0 | +key root:F12->'select-window -n'(r=False,note=None) |
| 147 | `bind-key -T custom-tbl a display-message alpha` | 0 | +keytable custom-tbl(+a->'display-message alpha') |
| 148 | `bind-key -T custom-tbl -r -N go beta b display-message beta` | 0 | +key custom-tbl:b->'display-message beta'(r=True,note='go beta') |
| 149 | `bind-key -T custom-tbl a display-message replaced` | 0 | key custom-tbl:a->'display-message replaced'(r=False,note=None) |
| 150 | `unbind-key -T custom-tbl b` | 0 | -key custom-tbl:b |
| 151 | `unbind-key -T custom-tbl -a` | 0 | -keytable custom-tbl |
| 152 | `unbind-key -T root F12` | 0 | -key root:F12 |
| 153 | `unbind-key -T prefix M-z` | 0 | -key prefix:M-z |
| 154 | `unbind-key -T prefix M-y` | 0 | -key prefix:M-y |
| 155 | `unbind-key -T copy-mode q` | 0 | -key copy-mode:q |
| 156 | `kill-pane -a -t alpha:0.0` | 0 | marked:$0:0.%10->none; @0.pstack=['%11']; @0.v1=5960,80x24,0,0,11; -pane %0@@0; -pane %10@@0; -pane %13@@0 |
| 157 | `kill-window -a -t alpha:0` | 0 | $0.wl:[0:@0,2:@6]->[0:@0]; -win @6(editor) |
| 158 | `kill-session -t beta` | 0 | -sess $1(beta); -win @1(work) |
| 159 | `set-option -s exit-empty off` | 0 | opt(server) exit-empty:'on'->'off' |
| 160 | `kill-session -t alpha` | 0 | -sess $0(alpha); -win @0(main) |
| 161 | `kill-server` | — | server exited (`{"server_gone": true}`) |
