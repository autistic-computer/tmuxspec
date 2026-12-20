# Observing tmux 3.8 Target Resolution (`cmd-find.c`)

Source reference: tmux 3.8 at the pinned commit (cited as `file:line`).
Observer script: `compat/find_observe.py`.

---

## 1. Building a State and Reading It Back

### 1.1 Building a deterministic state with no client attached

Start a private server that does not exit when empty, keeps panes alive quietly with `cat`, and never auto-renames windows:

```sh
TM="tmux -u -L <unique> -f /dev/null"
$TM start-server \; \
    set-option -s exit-empty off \; \
    set-option -g default-command cat \; \
    set-option -g automatic-rename off
```

Every subsequent command uses `-N` (never start a new server if it died) and drops `TMUX`/`TMUX_PANE` from the environment:

- **Create sessions** (`cmd-new-session.c:38-52`):
  `new-session -d -s <name> -n <win0> -x 80 -y 24`
  Creates session at `base-index` (0) with window `<win0>` (`spawn.c:223` also turns `automatic-rename` off for named windows). To move the initial window to a non-zero index `k`: `move-window -s <sess>:0 -t <sess>:<k>`.
- **Create windows at chosen indexes with chosen names** (`cmd-new-window.c:37-50`):
  `new-window -d -t <sess>:<idx> -n <name>`
  Passing `-d` (`SPAWN_DETACHED`, `spawn.c:229`) leaves `s->curw` and `s->lastw` untouched.
- **Link a window into a second session at a chosen index** (`cmd-move-window.c:45-57`):
  `link-window -d -s <src_sess>:<src_idx> -t <dst_sess>:<dst_idx>`
  Passing `-d` leaves `<dst_sess>`'s `curw` and `lastw` untouched.
- **Create several panes in a window** (`cmd-split-window.c:40-55`):
  `split-window -d -h -t <sess>:<w>.<p>` (left/right) and `split-window -d -v -t <sess>:<w>.<p>` (top/bottom).
  Example deterministic 2x2 grid in an 80x24 window (`%0` initial):
  1. `split-window -d -h -t work:0.%0` -> `%1` (right, 39x24 at x=41)
  2. `split-window -d -v -t work:0.%0` -> `%2` (bottom-left, 40x11 at 0,13; inserted after `%0`, so pane indexes become 0=`%0`, 1=`%2`, 2=`%1`)
  3. `split-window -d -v -t work:0.%1` -> `%3` (bottom-right, 39x11 at 41,13; pane index 3)
  Passing `-d` keeps `w->active` and `w->last_panes` unchanged.
- **Set chosen current window and full `lastw` stack** (`session.c:504-525`):
  `session_set_current` removes the newly selected winlink from `s->lastw` and pushes the previous `s->curw` onto the head of `s->lastw` (`session.c:513-514`). To get `curw = w0` and `lastw = [w1, w2, ..., wk]`, run `select-window -t <sess>:<idx>` in reverse order `wk`, ..., `w2`, `w1`, `w0`. To leave `lastw` empty, never select away from the initial window.
- **Set chosen active pane and full `last_panes` stack** (`window.c:755-787`):
  `window_set_active_pane` removes the new active pane from `w->last_panes`, pushes the old active pane onto the head of `w->last_panes`, and sets `w->active->active_point = next_active_point++` (`window.c:769-773`). Run `select-pane -t <sess>:<w>.<p>` in reverse order `pk`, ..., `p1`, `p0`.
- **Set a marked pane** (`cmd-select-pane.c:84-144`, `server.c:68-76`):
  `select-pane -m -t <sess>:<w>.<p>`
  Note `server_set_marked` records all four `(s, wl, wl->window, wp)` (with `idx = -1`). For a window linked into two sessions, marking `work2:7.%6` records `marked_pane.s = work2` and `marked_pane.wl = work2:7`, distinct from `work:5`. Clear with `select-pane -M`.

### 1.2 Format strings that read the state back

Use `\t` (ASCII 0x09) as field delimiter: `check_name` (`tmux.c:320`, `utf8.c:842`) rejects all bytes `< 0x20`, so `\t` can never appear in session names, window names, ids, or JSON layouts.

| What | Command and format | Notes / source |
|---|---|---|
| Sessions (ids, names, attach count, times, full `lastw` stack, marked) | `list-sessions -F '#{session_id}\t#{session_name}\t#{session_attached}\t#{session_activity}\t#{session_created}\t#{session_last_attached}\t#{session_stack}\t#{session_marked}'` | Iterates `RB_FOREACH(sessions)` (lexicographic by `name`, `sort.c:487`). `#{session_stack}` prints `curw->idx` followed by every index in `s->lastw` comma-separated (`format.c:664-682`). `#{session_last_attached}` is empty if never attached. |
| Session microsecond activity order | `list-sessions -O activity -F '#{session_id}'` | Sorts descending by `timercmp(&sa->activity_time, &sb->activity_time, >)` with `strcmp(name)` tie-break (`sort.c:176-198`), matching `cmd_find_best_session` (`cmd-find.c:147, 180-185`). |
| Winlinks & windows (ids, names, indexes, current, last, stack index, linked, marked, full `last_panes` stack) | `list-windows -a -F '#{session_id}\t#{window_index}\t#{window_id}\t#{window_name}\t#{window_width}\t#{window_height}\t#{window_active}\t#{window_last_flag}\t#{window_stack_index}\t#{window_linked}\t#{window_marked_flag}\t#{window_layout}'` | `#{window_active}` is `1` iff `wl == s->curw`; `#{window_last_flag}` is `1` iff `wl == TAILQ_FIRST(&s->lastw)` (`format.c:3249`); `#{window_stack_index}` gives 1-based position in `s->lastw` (`0` if absent, `format.c:686-707`); `#{window_marked_flag}` is `1` iff `wl == marked_pane.wl` (`format.c:3311`). Note `#{last_window_index}` is `RB_MAX` (highest index, `format.c:3095-3104`), **not** `lastw`! For non-control clients and control clients with `new-layouts`, `#{window_layout}` emits JSON v2 (`{"V":2,"L":...}`, `format.c:874-878`, `layout-custom.c:295`) whose pane leaves include `"a":true` (active) and `"l":<i>` (0-based index in `w->last_panes`, `layout-custom.c:383-386`) — exposing the **entire** `last_panes` stack. |
| Panes (indexes, ids, geometry, floating, active, last, marked) | `list-panes -a -F '#{session_id}\t#{window_index}\t#{window_id}\t#{pane_index}\t#{pane_id}\t#{pane_left}\t#{pane_top}\t#{pane_right}\t#{pane_bottom}\t#{pane_width}\t#{pane_height}\t#{pane_floating_flag}\t#{pane_active}\t#{pane_last}\t#{pane_marked}'` | `#{pane_last}` is `1` iff `wp == TAILQ_FIRST(&w->last_panes)` (`format.c:2511`). `#{pane_marked}` checks `marked_pane.wp == ft->wp` (`format.c:2532`), so for a linked window it is `1` in every session linking that window; combine with `#{session_marked}` and `#{window_marked_flag}` (or `#{pane_marked_set}`) to get the exact `(s, wl, wp)` of `marked_pane`. |
| Pane `active_point` order (for `{up-of}`/`{down-of}`/`{left-of}`/`{right-of}` tie-breaking) | `list-panes -t @<id> -O activity -F '#{pane_id}'` | Sorts ascending by `wp->active_point` (`sort.c:215-217`), which `window_pane_choose_best` (`window.c:2172-2187`) compares when multiple adjacent panes exist. |
| Attached clients | `list-clients -O activity -F '#{client_name}\t#{client_tty}\t#{session_id}\t#{client_session}\t#{client_last_session}\t#{client_activity}\t#{client_created}\t#{client_flags}'` | Lists attached clients sorted descending by `timercmp(&c->activity_time, ...)` (`sort.c:130-135, 460-464`, `cmd-list-clients.c:83-90`). |

### 1.3 What cannot be read back

1. **Sub-second (`tv_usec`) timestamps**: `FORMAT_TABLE_TIME` formats only `tv->tv_sec` (`format.c:4358-4361, 4644-4645`). `#{session_activity}`, `#{session_created}`, `#{session_last_attached}`, `#{client_activity}`, `#{client_created}`, and `#{window_activity}` lose microseconds, even though `cmd_find_session_better` (`cmd-find.c:147`) and `cmd_find_client_better` (`cmd-find.c:108`) use `timercmp` (full microseconds). Only relative ordering is observable via `-O activity` / `-O creation` (`sort.c:130-185`), and exact microsecond ties cannot be distinguished from strict inequalities because both tie-break on `strcmp(name)`.
2. **Exact `wp->active_point` integers (and `0`-vs-`0` ties)**: Only relative order is observable via `list-panes -O activity` (`sort.c:216`). Worse, `sort_pane_cmp` tie-breaks equal `active_point` (e.g., never-activated panes with `active_point == 0`) by `strcmp(screen->title)` (`sort.c:244`), whereas `window_pane_choose_best` (`window.c:2180-2185`) uses strict `>` in `w->panes` list order.
3. **Unattached clients**: `sort_get_clients` (`sort.c:460-464`) and `cmd_list_clients_exec` (`cmd-list-clients.c:85`) skip any client without `CLIENT_ATTACHED` or with `c->session == NULL`.
4. **Client environment (`c->environ`, e.g., `TMUX_PANE`)** and transient queue state (`item->state->current`): no format variable exposes them.
5. **Truncated `session_stack`**: `format_cb_session_stack` uses a fixed 1024-byte buffer (`format.c:668`); very long stacks are truncated (though `#{window_stack_index}` on each window gives unbounded 1-based positions).
6. **Full `last_panes` stack if a control client omits `new-layouts`**: without `CLIENT_CONTROL_NEWLAYOUTS`, `format_cb_window_layout` forces old v1 format (`format.c:874-877`), which omits `"l"` (only the top `#{pane_last}` remains visible).

---

## 2. The Current State

In `cmd_find_target` (`cmd-find.c:991-1013`), current state is resolved in this priority order:
1. If `server_check_marked()` and `CMD_FIND_DEFAULT_MARKED` is set: `fs->current = &marked_pane` (`cmd-find.c:992-994`).
2. Else if `cmd_find_valid_state(cmdq_get_current(item))` (set by an earlier mutating command in the same `;`-chained command list): `fs->current = cmdq_get_current(item)` (`cmd-find.c:995-997`).
3. Else `cmd_find_from_client(&current, cmdq_get_client(item), flags)` (`cmd-find.c:998-1001`).
4. If all fail: `"no current target"` (unless `CMD_FIND_QUIET`, `cmd-find.c:1003-1005`).

When `target == NULL || *target == '\0'` (`cmd-find.c:1011-1012, 1237-1242`), `cmd_find_target` copies `fs->current` into `fs` (and sets `fs->idx = -1` if `CMD_FIND_WINDOW_INDEX`).

### (a) Shell, no client attached, neither `TMUX` nor `TMUX_PANE` set

- **Code path**: `client.c:305-306, 461, 480-486` sends `ttyname` (`""` when stdin is not a tmux pane PTY) and env without `TMUX_PANE` -> `server_client_dispatch_command` (`server-client.c:2889`) calls `cmdq_get_command(pr->cmdlist, NULL)` (empty `state->current`) -> `cmd_find_from_client` (`cmd-find.c:888, 909-911, 935`) sees `c->session == NULL`, `cmd_find_inside_pane(c)` returns `NULL` (`cmd-find.c:88-96`), falls through to `cmd_find_from_nothing` (`cmd-find.c:839-855`) -> `cmd_find_best_session(NULL, 0, flags)` (`cmd-find.c:164-188`).
- **Empty/missing `-t` resolves to**: `(best_s, best_s->curw, best_s->curw->window, best_s->curw->window->active)` with `idx = best_s->curw->idx` (or `-1` if `CMD_FIND_WINDOW_INDEX`), where `best_s` maximizes `s->activity_time` (microseconds, strict `>` in `RB_FOREACH` name order, preferring `s->attached == 0` if `CMD_FIND_PREFER_UNATTACHED`, `cmd-find.c:134-148`). Note `TMUX` is never consulted by `cmd-find.c` (only used client-side for default socket selection and nesting checks).
- **Verified on box**: with `s1` created before `s2` (both in second `1795895432`), empty `-t` resolved to `$1 s2 @2 0 %3`.

### (b) Shell with `TMUX_PANE` set to a pane id

- **Code path**: `client_send_identify` (`client.c:480-485`) -> `server_client_dispatch_identify` (`server-client.c:2990-2995`) stores `TMUX_PANE` in `c->environ`. With `c->session == NULL` and `c->ttyname` not matching any pane's PTY (`cmd-find.c:88-91`), `cmd_find_inside_pane` looks up `TMUX_PANE` via `window_pane_find_by_id_str` (`cmd-find.c:93-95`). Then `cmd_find_from_client` (`cmd-find.c:917-931`) sets `fs->w = wp->window`, calls `cmd_find_best_session_with_window(fs)` (`cmd-find.c:192-218`, picking the best session containing `wp->window` by `activity_time` / `CMD_FIND_PREFER_UNATTACHED`), **and then overwrites**:
  ```c
  fs->wl = fs->s->curw;
  fs->w = fs->wl->window;
  fs->wp = fs->w->active; /* use active pane */
  ```
- **Empty/missing `-t` resolves to**: `(best_s_containing_wp_window, curw, curw->window, curw->window->active)` — **NOT** the `TMUX_PANE` pane and **NOT** its window! (And if `wp->window` is linked into multiple sessions, `TMUX_PANE` still relies on `activity_time` to pick between them; if `TMUX_PANE` is invalid/missing, falls back to `cmd_find_from_nothing`. Also `fs->idx` is left stale at `wp->window`'s winlink index set at `cmd-find.c:245` even though `fs->wl` was overwritten at `cmd-find.c:926`.)
- **Verified on box**: with `s1` having `curw = 0` (`@0`, active `%0`, inactive `%2`) and window `2` (`@1`, pane `%1`), both `TMUX_PANE=%1` and `TMUX_PANE=%2` resolved empty `-t` to `$0 s1 @0 0 %0`.

### (c) Control-mode client (`tmux -C attach -t name`) that has a session

- **Code path**: `cmd_attach_session` (`cmd-attach-session.c:161, 167`) calls `server_client_set_session(c, s)` (setting `c->session = s`, bumping `s->activity_time` and `s->last_attached_time` at `server-client.c:468, 470`, setting `s->attached` via `server_check_unattached`) and `c->flags |= CLIENT_ATTACHED`. Each line read by `control_read_callback` (`control.c:698-726`) creates a fresh `cmdq_new_state(NULL, NULL, CMDQ_STATE_CONTROL)` (`control.c:718`) with empty `current` and appends to `c->queue`. `cmd_find_from_client` (`cmd-find.c:888-902`) takes the attached-client fast path (`c->session != NULL`), setting `fs = (c->session, c->session->curw, c->session->curw->window, c->session->curw->window->active)` with `fs->idx = -1`.
- **Empty/missing `-t` resolves to**: `(c->session, c->session->curw, c->session->curw->window, c->session->curw->window->active)` unconditionally, regardless of `activity_time`, `TMUX_PANE`, or window linking.
- **Verified on box**: attaching `-C attach-session -t s1 -f no-output,ignore-size,new-layouts` when `s2` was newer resolved empty `-t` to `$0 s1 @0 0 %0` without resizing windows or changing `curw`/`lastw`/`active`/`last_panes`.

### (d) From `run-shell` or `if-shell` inside the server

Two distinct execution paths exist:

1. **Shell subprocess** (`run-shell '<sh>'`, `cmd-run-shell.c:209`; `if-shell '<sh>' ...`, `cmd-if-shell.c:122`):
   `job_run` (`job.c:92`) calls `environ_for_session(s, !cfg_finished)` (`environ.c:253-286`), which sets `TMUX=<socket_path>,<pid>,<s->id>`, does **not** set `TMUX_PANE`, and connects stdio to a `socketpair` (no PTY, `c->ttyname == ""`). A `tmux` command invoked inside that shell arrives as an unattached client with no `TMUX_PANE` — identical to **(a)** (`cmd_find_from_nothing`), ignoring `<s->id>` in `TMUX` and ignoring `-t` of `run-shell`/`if-shell`.
2. **Queued tmux command** (`run-shell -C <cmd>`, `cmd-run-shell.c:148-163, 233-241`; `if-shell [-F] <cond> <cmd>`, `cmd-if-shell.c:87-102, 114-120, 165-173`):
   - **Synchronous (no `-b`)**: `cmdq_get_command(cmdlist, cmdq_get_state(item))` + `cmdq_insert_after(item, new_item)` (`cmd-run-shell.c:238-239`, `cmd-if-shell.c:99-100, 170-171`). The inner command inherits the outer command's `item->client` and `state->current` — **NOT** the `-t` passed to `run-shell`/`if-shell`. (Beware: `run-shell -C` passes `expand=1` to `args_make_commands_prepare` at `cmd-run-shell.c:148-149`, expanding `#{...}` in string args against `run-shell`'s `-t` before parsing, whereas `if-shell` passes `expand=0` at `cmd-if-shell.c:89, 91, 108, 111`.)
   - **Background (`-b`)**: `cdata->item = NULL` and `cdata->client = tc` (`cmdq_get_target_client(item)`, i.e. best attached client or `NULL`, `cmd-run-shell.c:160-161`, `cmd-if-shell.c:117-118`). On completion it queues `cmdq_get_command(cmdlist, NULL)` onto `tc` or the global queue (`cmd-run-shell.c:234-235`, `cmd-if-shell.c:166-167`), dropping any unattached outer client's `TMUX_PANE`. When fired (`cmd-queue.c:597-598`), `item->client` is best attached client or `NULL` -> `cmd_find_from_nothing`.
- **Verified on box** (with `s2` newer than `s1`): `run-shell -t s1:1` shell printed `ENV_TMUX=...,0 ENV_TMUX_PANE=` and resolved inner `tmux display-message -p` to `$1 s2 @2 %2`; `run-shell -C -t s1:1 'display-message -p "##{session_id} ..."'` resolved to `$1 s2 @2 %2` (or `$0 s1 @0 %0` with outer `TMUX_PANE=%0`, or `$0 s1 @0 %0` inside a control client on `s1`); `if-shell -b -t s1:1` and `run-shell -b -C -t s1:1` with outer `TMUX_PANE=%0` both dropped `TMUX_PANE` and resolved to `$1 s2 @2 %2`.

### Recommendation for the harness

**Send all probes over a single persistent control-mode client attached to the chosen session**:

```sh
tmux -u -N -S <sock> -f /dev/null -C attach-session -t <$id> -f no-output,ignore-size,new-layouts
```

- Resolve the desired session name to its exact `$id` before attaching (so even session names containing `:` or `.` avoid `cmd-attach-session.c:80`'s pane-mode switch).
- Attaching to `$id` fixes `c->session` deterministically with zero clock/microsecond or linked-window ambiguity (`cmd-find.c:888-902`), does not alter `curw`, `lastw`, `active`, `last_panes`, `marked_pane`, or window sizes (`ignore-size`, `session.c:510`, `window.c:761`), keeps JSON v2 `#{window_layout}` (`new-layouts`), suppresses `%output` (`no-output`), requires no PTY, frames every command with unambiguous `%begin`/`%end`/`%error` guards, and runs hundreds of probes per second.
- **Reading current state back**: send `display-message -p '#{session_id}\t#{window_id}\t#{window_index}\t#{pane_id}\t#{client_name}'` on that same control-mode client (along with `list-clients -O activity` in the state snapshot). Because the snapshot is taken *after* attaching the control client, the model sees the exact `clients`, `session_attached`, and `sessions_by_activity` state against which probes run.

---

## 3. Probes

### 3.1 Target types (flags = `0`)

| Target type | Source entry | Exact invocation | Success output (exit 0 / `%end`) | Failure error text & channel |
|---|---|---|---|---|
| `CMD_FIND_SESSION`, `0` | `cmd-list-windows.c:52` | `list-windows -t T -f '#{window_active}' -F '#{session_id}'` | Single line: `$<sid>` (exit 0). Read-only. | Exact `cmd_find_target` error (`can't find session: ...`, `can't find window: ...`, `can't find pane: ...`, `no marked target`, `no mouse target`, `no current client`, `no current target`). CLI: stderr, exit 1. Control mode: body of `%error` block. **Server exit**: when attached, `T` in `{"@", "{active}", "{current}"}` leaves `target->s == NULL` (`cmd-find.c:1014-1026`), causing tmux to exit (`%exit server exited unexpectedly`). |
| `CMD_FIND_WINDOW`, `0` | `cmd-list-panes.c:45` | `list-panes -t T -f '#{pane_active}' -F '#{session_id}\t#{window_id}\t#{window_index}'` | Single line: `$<sid>\t@<wid>\t<widx>` (exit 0). Read-only. | Exact `cmd_find_target` error on CLI stderr (exit 1) or control-mode `%error`. Note: when attached, `T` in `{"@", "{active}", "{current}"}` does not exit; `format_defaults` backfills `s = c->session` (`format.c:7015-7016`), printing `$<sid>\t@<wid>\t<widx>`. |
| `CMD_FIND_PANE`, `0` | `cmd-resize-pane.c:48` + `cmd-display-message.c:46` | `resize-pane -M -t T ; display-message -p -t T '#{session_id}\t#{window_id}\t#{window_index}\t#{pane_id}'` | `resize-pane -M` is a silent no-op when `!event->m.valid` (`cmd-resize-pane.c:83-84, 204-205`); `display-message` prints `$<sid>\t@<wid>\t<widx>\t%<pid>` (exit 0). Read-only. (For `@`/`{active}`/`{current}` when attached, `#{session_id}` is empty because `cmd-find.c:1022-1025` leaves `fs->s == NULL`.) | If `T` fails `CMD_FIND_PANE, 0`, `resize-pane -M` prints exact `cmd_find_target` error on CLI stderr (exit 1) or control-mode `%error` (1st block), and `cmdq_remove_group` (`cmd-queue.c:756-757`) cancels `display-message` (so stdout is empty / no 2nd block). |

Why other candidates fall short for flags = `0`:
- `display-message -p -t T '...'` alone has `CMD_FIND_CANFAIL` (`cmd-display-message.c:46`), so on failure it prints empty fields with **exit 0** and **no error message**.
- `has-session -t T` (`cmd-new-session.c:61`) checks `CMD_FIND_SESSION, 0` and prints exact errors on failure (and survives `has-session -t @`), but prints nothing on success so it cannot identify which session matched.
- `show-options -t T` (`cmd-show-options.c:57`) has `CMD_FIND_CANFAIL`, replaces `cmd_find_target`'s errors with generic `"no such session/window/pane: <T>"` (`options.c:1098-1135`), and prints nothing unless an option is set or `-A` is given.
- `select-pane -g -t T` (`cmd-select-pane.c:39, 219-222`) is another read-only `CMD_FIND_PANE, 0` validator, but prints `window-style` (`default`) whereas `resize-pane -M -t T` prints nothing.

### 3.2 Flags in `tmux.h:1988-1994`

| Flag | Commands using it (`file:line`) | Best probe & undo | Success output | Failure error text, channel & exit status |
|---|---|---|---|---|
| `CMD_FIND_PREFER_UNATTACHED` (`0x1`) | `attach-session` (`cmd-attach-session.c:80-87`, when `-t` absent or has neither `:` nor `.`); `switch-client` (`cmd-switch-client.c:68-76`, when `-t` absent or has none of `:`, `.`, `%` and `!= "="`) | **No zero-side-effect probe.** Best partial probe (from a detached client while another client is attached): `tmux -C attach-session -f no-output,ignore-size [-t T]` with `\n` on stdin (reads `%session-changed $<id> <name>` then detaches), or `switch-client -c <client> [-t T]` followed by switching `<client>` back. Both irreversibly update `s->activity_time` and `s->last_attached_time` (`server-client.c:468, 470`; `switch-client` also overwrites `c->last_session`). | `attach-session`: `%session-changed $<id> <name>` then `%exit` (exit 0). | Exact `cmd_find_target` error on CLI stderr (exit 1) or `%error` block (e.g., `can't find session: nope`). |
| `CMD_FIND_QUIET` (`0x2`) | `move-window -r` (`cmd-move-window.c:72-75`, `CMD_FIND_SESSION \| CMD_FIND_QUIET`). Also implied by `CMD_FIND_CANFAIL` (`cmd-find.c:954-955`). | `move-window -r -t T` (read-only **only** if all windows in `T` are already densely numbered from `base-index`; otherwise mutates window indexes and does not identify which session was chosen). **No general read-only identifying probe.** | Empty output, exit 0 / `%end`. | Suppresses `cmdq_error` (`cmd-find.c:1261`). **CLI mode**: empty stderr, **exit status 0** (because `c->retval = 1` is only set inside `cmdq_error` at `cmd-queue.c:879`!). **Control mode**: empty `%error` block (because `cmd_move_window_exec` returns `CMD_RETURN_ERROR` at `cmd-move-window.c:75` -> `cmd-queue.c:653`). |
| `CMD_FIND_WINDOW_INDEX` (`0x4`) | `new-window` (`cmd-new-window.c:46`), `break-pane` (`cmd-break-pane.c:43`), `move-window` / `link-window` (`cmd-move-window.c:83-84`), all with `CMD_FIND_WINDOW`. | **Free index (or `idx == -1`)**: `link-window -d -s <sentinel_w> -t T`, inspect new winlink of `<sentinel_w>` to get `(dst_s, idx)`, then `unlink-window -t <dst_s>:<idx>` — **100% exact undo** (does not even bump `next_window_id`/`next_pane_id`). Alternatively `new-window -d -E -P -F '#{session_id} #{window_id} #{window_index}' -t T` + `kill-window -t <wid>` (bumps id counters only). **Occupied index**: `link-window -d` / `new-window -d -E` fail without mutating, reporting `index in use: N` / `create window failed: index N in use` (exposes `idx`, not `s`). | `link-window -d`: empty stdout, exit 0 (`new-window -d -E -P`: `$<sid> @<new_wid> <idx>`, exit 0). | Exact `cmd_find_target` errors including `can't specify pane here` (`cmd-find.c:1159`), `can't find window: ...`, `can't find session: ...` on CLI stderr (exit 1) or `%error`. |
| `CMD_FIND_DEFAULT_MARKED` (`0x8`) | `.source` (`-s`) of `swap-pane` (`cmd-swap-pane.c:38`), `join-pane` (`cmd-join-pane.c:44`), `move-pane` (`cmd-join-pane.c:60`) with `CMD_FIND_PANE`; `.source` (`-s`) of `swap-window` (`cmd-swap-window.c:38`) with `CMD_FIND_WINDOW`. | **Pane error check (pure read-only)**: `move-pane -M -s S -t <valid_pane>` (`cmd-join-pane.c:442-443, 286-287`). **Pane identification (pure read-only when tiled & unzoomed)**: `join-pane -l bogus -s S -t %k` across candidate panes `%k` (`cmd-join-pane.c:476-495`): returns `"source and target panes must be different"` iff `src_wp == %k`, else `"size or position invalid tiled geometry invalid"`, with zero mutation. **Window identification with exact undo**: `swap-window -s S -t <wl_dst>` (without `-d`, `cmd-swap-window.c:67-95`), read new winlinks, then swap back with `swap-window -s <wl_dst> -t <wl_src>`. | `move-pane -M`: empty, exit 0. `join-pane -l bogus`: always exit 1 / `%error`; `"source and target panes must be different"` identifies `%k`. `swap-window`: empty, exit 0. | Exact `cmd_find_target` error for `-s S` (`can't find pane: ...` / `can't find window: ...` / `can't find session: ...`) on CLI stderr (exit 1) or `%error`, before `exec` runs. |
| `CMD_FIND_EXACT_SESSION` (`0x10`) | **No `cmd_entry` sets it.** Only set inside `cmd_find_target` when the `session` part begins with `=` (`cmd-find.c:1120-1123`). | Any `CMD_FIND_SESSION` / `CMD_FIND_WINDOW` / `CMD_FIND_PANE` probe with `=<session>` (for `CMD_FIND_SESSION`) or `=<session>:` (for all three). Note: bare `=<name>` under `CMD_FIND_PANE` does **not** set this flag (`cmd-find.c:1113, 1120`). | Same as underlying probe. | `can't find session: <name_after_eq>` on CLI stderr (exit 1) or `%error`. |
| `CMD_FIND_EXACT_WINDOW` (`0x20`) | **No `cmd_entry` sets it.** Only set inside `cmd_find_target` when the `window` part begins with `=` (`cmd-find.c:1124-1127`). | Any `CMD_FIND_WINDOW` / `CMD_FIND_PANE` probe with `<sess>:=<win>`, `:=<win>`, or (for `CMD_FIND_WINDOW`) bare `=<win>`. Note: disables prefix, fnmatch, offsets (`+`/`-`), and `!`/`^`/`$`, but **not** `@id` or numeric index lookup (`cmd-find.c:382, 448`). | Same as underlying probe. | `can't find window: <name_after_eq>` on CLI stderr (exit 1) or `%error`. |
| `CMD_FIND_CANFAIL` (`0x40`) | `display-message` (`cmd-display-message.c:46`, pane), `show-options` / `show-hooks` (`cmd-show-options.c:57, 83`, pane), `show-window-options` (`cmd-show-options.c:70`, window), `show-environment` (`cmd-show-environment.c:44`, session), `run-shell`, `if-shell`, `source-file`, `new-session`, `detach-client`, `set-option`, `set-environment`. | **Pane**: `display-message -p -t T '#{session_id}\t#{window_id}\t#{window_index}\t#{pane_id}'` (or `show-options -pA -t T -F '#{session_id}\t#{window_id}\t#{window_index}\t#{pane_id}' allow-rename`). **Window**: `show-window-options -t T -F '#{session_id}\t#{window_id}\t#{window_index}' automatic-rename` (prints when `automatic-rename` is set on the window). **Session**: `show-environment -t T`. | `display-message`: `$s\t@w\tidx\t%p` (exit 0). `show-options -pA`: `$s\t@w\tidx\t%p` (exit 0). `show-window-options`: `$s\t@w\tidx` (exit 0). | `cmd_find_target` sets `CMD_FIND_QUIET`, clears `fs`, and returns `0` (`cmd-find.c:954-955, 1249-1250`). `display-message` prints empty fields (`\t\t\t`), empty stderr, **exit 0** (`%end`). `show-options -pA` / `show-window-options` / `show-environment` emit their own generic `"no such pane/window/session: <T>"` on CLI stderr (exit 1) / `%error`. |

---

## 4. The Observer Script (`compat/find_observe.py`)

- Standard library only; no comments (except shebang) and no docstrings.
- CLI: `compat/find_observe.py [--tmux PATH] <input_file>` (`-` reads stdin; `--tmux` defaults to `tmux` on `PATH`).
- Input JSON:
  ```json
  {
    "setup": [["new-session", "-d", "-s", "work", ...], ...],
    "current": "work",
    "probes": [{"type": "pane"|"window"|"session", "target": "..."}, ...]
  }
  ```
  - `"current"` is a session name or `$id` (attached via `-C attach-session -t <$id> -f no-output,ignore-size,new-layouts`), or `null`/`""` for detached CLI probing.
  - `"target"` may be a string or `null` (omits `-t`).
- Output JSONL:
  - Line 1: full server state read back (`current`, `marked`, `sessions_by_activity`, `sessions` with `window_stack`, `windows` with `pane_stack` from JSON v2 `#{window_layout}` and `panes_by_activity`, `panes` with geometry and flags, and `clients`).
  - Lines 2..N+1: one line per probe:
    - `session`: `{"ok": true, "session": "$0"}`
    - `window`: `{"ok": true, "session": "$0", "window": "@0", "index": 0}`
    - `pane`: `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` (`"session": null` when `#{session_id}` is empty, as on `@`/`{active}`/`{current}`)
    - Failure: `{"ok": false, "error": "<tmux's message>"}`
    - Server exited: `{"ok": false, "server_gone": true}`, followed by full state rebuild (`start-server` + `setup` + re-attach) before continuing.
- Control-mode quoting (`compat/find_observe.py:29-40`): wraps targets in `'...'`, replacing `'` with `'\''`, `\n` with `'"\n"'`, and `\r` with `'"\r"'`; rejects embedded `\x00` cleanly. Unbuffered `os.read` + `select` avoids Python `BufferedReader` deadlocks. State invariance before vs. after probing verified (`STATE INVARIANT: True`).

---

## 5. Run over 203 Targets

### State fixture

Built on the box via `compat/find_observe.py` (`current: "work"`):

- **`$0` `work`** (`attached=1`, `curw=0`, `lastw=[1, 3, 5]`, `window_stack=[0, 1, 3, 5]`):
  - `0` `@0` `edit` (80x24, 4 panes in 2x2 grid: idx `0` `%0` 0..39x0..11 active, idx `1` `%2` 0..39x13..23, idx `2` `%1` 41..79x0..11 last, idx `3` `%3` 41..79x13..23; `pane_stack=["%0","%1","%3"]`, `panes_by_activity=["%2","%3","%1","%0"]`)
  - `1` `@1` `editor` (`%4`, `window_last_flag=1`)
  - `3` `@2` `ed*r` (`%5`, literal glob `*`, sparse index gap at `2`)
  - `5` `@3` `shared` (`%6`, linked into `work2` at index `7`)
  - `8` `@4` `logs` (`%7`)
- **`$1` `work2`** (`attached=0`, `curw=0`, `lastw=[2]`, `marked=true`):
  - `0` `@5` `alpha` (horizontal 2-pane: idx `0` `%8` active, idx `1` `%9`)
  - `2` `@6` `beta` (`%10`, `window_last_flag=1`)
  - `7` `@3` `shared` (`%6`, linked from `work:5`, **`marked_pane = ($1, @3, idx 7, %6)`**)
- **`$2` `w?rk`** (`attached=0`, `curw=0`, `lastw=[]`):
  - `0` `@7` `main` (`%11`)
  - `4` `@8` `2` (`%12`, window named `"2"` at index `4`)
- **`sessions_by_activity`**: `["$0", "$2", "$1"]` (`$0` was bumped by attaching the control client).
- **`current`**: `{"session": "$0", "window": "@0", "index": 0, "pane": "%0", "client": "client-24100"}`.

Inputs that made the tmux 3.8 server exit (probes #16–#18, all recovered automatically by `compat/find_observe.py`):
- `list-windows -t '@'` (and `-t '{active}'`, `-t '{current}'`) from an attached control-mode client.

### Results table (all 203 probes)

| # | Type | Target | tmux 3.8 answer |
|---:|---|---|---|
| 1 | pane | `""` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 2 | pane | `null` (no `-t`) | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 3 | window | `""` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 4 | session | `""` | `{"ok": true, "session": "$0"}` |
| 5 | pane | `"~"` | `{"ok": true, "session": "$1", "window": "@3", "index": 7, "pane": "%6"}` |
| 6 | pane | `"{marked}"` | `{"ok": true, "session": "$1", "window": "@3", "index": 7, "pane": "%6"}` |
| 7 | window | `"{marked}"` | `{"ok": true, "session": "$1", "window": "@3", "index": 7}` |
| 8 | session | `"{marked}"` | `{"ok": true, "session": "$1"}` |
| 9 | pane | `"="` | `{"ok": false, "error": "no mouse target"}` |
| 10 | pane | `"{mouse}"` | `{"ok": false, "error": "no mouse target"}` |
| 11 | pane | `"@"` | `{"ok": true, "session": null, "window": "@0", "index": 0, "pane": "%0"}` |
| 12 | pane | `"{active}"` | `{"ok": true, "session": null, "window": "@0", "index": 0, "pane": "%0"}` |
| 13 | pane | `"{current}"` | `{"ok": true, "session": null, "window": "@0", "index": 0, "pane": "%0"}` |
| 14 | window | `"@"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 15 | window | `"{active}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 16 | session | `"@"` | `{"ok": false, "server_gone": true}` |
| 17 | session | `"{active}"` | `{"ok": false, "server_gone": true}` |
| 18 | session | `"{current}"` | `{"ok": false, "server_gone": true}` |
| 19 | session | `"$0"` | `{"ok": true, "session": "$0"}` |
| 20 | session | `"$1"` | `{"ok": true, "session": "$1"}` |
| 21 | session | `"$2"` | `{"ok": true, "session": "$2"}` |
| 22 | window | `"$1"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0}` |
| 23 | pane | `"$1"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0, "pane": "%8"}` |
| 24 | session | `"$99"` | `{"ok": false, "error": "can't find session: $99"}` |
| 25 | session | `"$"` | `{"ok": false, "error": "can't find session: $"}` |
| 26 | session | `"$abc"` | `{"ok": false, "error": "can't find session: $abc"}` |
| 27 | session | `"$-1"` | `{"ok": false, "error": "can't find session: $-1"}` |
| 28 | session | `"$00"` | `{"ok": true, "session": "$0"}` |
| 29 | window | `"@0"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 30 | window | `"@3"` | `{"ok": true, "session": "$0", "window": "@3", "index": 5}` |
| 31 | pane | `"@3"` | `{"ok": true, "session": "$0", "window": "@3", "index": 5, "pane": "%6"}` |
| 32 | session | `"@3"` | `{"ok": true, "session": "$0"}` |
| 33 | window | `"@5"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0}` |
| 34 | window | `"@99"` | `{"ok": false, "error": "can't find window: @99"}` |
| 35 | window | `"@abc"` | `{"ok": false, "error": "can't find window: @abc"}` |
| 36 | window | `"@-1"` | `{"ok": false, "error": "can't find window: @-1"}` |
| 37 | window | `"@00"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 38 | pane | `"%0"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 39 | pane | `"%3"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 40 | pane | `"%6"` | `{"ok": true, "session": "$0", "window": "@3", "index": 5, "pane": "%6"}` |
| 41 | window | `"%6"` | `{"ok": true, "session": "$0", "window": "@3", "index": 5}` |
| 42 | session | `"%6"` | `{"ok": true, "session": "$0"}` |
| 43 | pane | `"%99"` | `{"ok": false, "error": "can't find pane: %99"}` |
| 44 | pane | `"%"` | `{"ok": false, "error": "can't find pane: %"}` |
| 45 | pane | `"%abc"` | `{"ok": false, "error": "can't find pane: %abc"}` |
| 46 | pane | `"%-1"` | `{"ok": false, "error": "can't find pane: %-1"}` |
| 47 | pane | `"%00"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 48 | window | `"work:@3"` | `{"ok": true, "session": "$0", "window": "@3", "index": 5}` |
| 49 | window | `"work2:@3"` | `{"ok": true, "session": "$1", "window": "@3", "index": 7}` |
| 50 | window | `"work:@5"` | `{"ok": false, "error": "can't find window: @5"}` |
| 51 | pane | `"work:0.%3"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 52 | pane | `"work:1.%0"` | `{"ok": false, "error": "can't find pane: %0"}` |
| 53 | pane | `"work:.%6"` | `{"ok": true, "session": "$0", "window": "@3", "index": 5, "pane": "%6"}` |
| 54 | pane | `"work2:.%0"` | `{"ok": false, "error": "can't find pane: %0"}` |
| 55 | session | `"work"` | `{"ok": true, "session": "$0"}` |
| 56 | session | `"work2"` | `{"ok": true, "session": "$1"}` |
| 57 | session | `"w?rk"` | `{"ok": true, "session": "$2"}` |
| 58 | session | `"w"` | `{"ok": false, "error": "can't find session: w"}` |
| 59 | session | `"wor"` | `{"ok": false, "error": "can't find session: wor"}` |
| 60 | session | `"w?"` | `{"ok": true, "session": "$2"}` |
| 61 | session | `"w?rk2"` | `{"ok": true, "session": "$1"}` |
| 62 | session | `"*2"` | `{"ok": true, "session": "$1"}` |
| 63 | session | `"w*k"` | `{"ok": false, "error": "can't find session: w*k"}` |
| 64 | session | `"w[?]rk"` | `{"ok": true, "session": "$2"}` |
| 65 | session | `"w[o]rk"` | `{"ok": true, "session": "$0"}` |
| 66 | session | `"nope"` | `{"ok": false, "error": "can't find session: nope"}` |
| 67 | window | `"edit"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 68 | window | `"editor"` | `{"ok": true, "session": "$0", "window": "@1", "index": 1}` |
| 69 | window | `"ed*r"` | `{"ok": true, "session": "$0", "window": "@2", "index": 3}` |
| 70 | window | `"ed"` | `{"ok": false, "error": "can't find window: ed"}` |
| 71 | window | `"edi"` | `{"ok": false, "error": "can't find window: edi"}` |
| 72 | window | `"ed*"` | `{"ok": true, "session": "$0", "window": "@2", "index": 3}` |
| 73 | window | `"ed?r"` | `{"ok": true, "session": "$0", "window": "@2", "index": 3}` |
| 74 | window | `"*tor"` | `{"ok": true, "session": "$0", "window": "@1", "index": 1}` |
| 75 | window | `"e*"` | `{"ok": false, "error": "can't find window: e*"}` |
| 76 | window | `"logs"` | `{"ok": true, "session": "$0", "window": "@4", "index": 8}` |
| 77 | window | `"work2"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0}` |
| 78 | window | `"*2"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0}` |
| 79 | pane | `"editor"` | `{"ok": true, "session": "$0", "window": "@1", "index": 1, "pane": "%4"}` |
| 80 | pane | `"work2"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0, "pane": "%8"}` |
| 81 | pane | `"3"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 82 | pane | `"5"` | `{"ok": true, "session": "$0", "window": "@3", "index": 5, "pane": "%6"}` |
| 83 | session | `"=work"` | `{"ok": true, "session": "$0"}` |
| 84 | session | `"=wor"` | `{"ok": false, "error": "can't find session: wor"}` |
| 85 | session | `"=w?"` | `{"ok": false, "error": "can't find session: w?"}` |
| 86 | session | `"=w?rk"` | `{"ok": true, "session": "$2"}` |
| 87 | window | `"=work"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 88 | window | `"=w?"` | `{"ok": true, "session": "$2", "window": "@7", "index": 0}` |
| 89 | pane | `"=work"` | `{"ok": false, "error": "can't find pane: =work"}` |
| 90 | pane | `"=work:"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 91 | pane | `"=wor:"` | `{"ok": false, "error": "can't find session: wor"}` |
| 92 | window | `"=edit"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 93 | window | `"=edito"` | `{"ok": false, "error": "can't find window: edito"}` |
| 94 | window | `"=ed*r"` | `{"ok": true, "session": "$0", "window": "@2", "index": 3}` |
| 95 | window | `"=ed?r"` | `{"ok": false, "error": "can't find window: ed?r"}` |
| 96 | window | `"work:=edit"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 97 | window | `"work:=edito"` | `{"ok": false, "error": "can't find window: edito"}` |
| 98 | window | `"work:=0"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 99 | window | `"work:=@1"` | `{"ok": true, "session": "$0", "window": "@1", "index": 1}` |
| 100 | window | `"work:=!"` | `{"ok": false, "error": "can't find window: !"}` |
| 101 | window | `"work:=+"` | `{"ok": false, "error": "can't find window: +"}` |
| 102 | pane | `"=work:=edit.1"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 103 | pane | `"=:"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 104 | pane | `":="` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 105 | pane | `"=:="` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 106 | pane | `"=.1"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 107 | window | `"0"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 108 | window | `"3"` | `{"ok": true, "session": "$0", "window": "@2", "index": 3}` |
| 109 | window | `"2"` | `{"ok": false, "error": "can't find window: 2"}` |
| 110 | window | `"work:00"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 111 | window | `"work2:7"` | `{"ok": true, "session": "$1", "window": "@3", "index": 7}` |
| 112 | window | `"w?rk:2"` | `{"ok": true, "session": "$2", "window": "@8", "index": 4}` |
| 113 | window | `"w?rk:4"` | `{"ok": true, "session": "$2", "window": "@8", "index": 4}` |
| 114 | pane | `"work:0.0"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 115 | pane | `"work:0.1"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 116 | pane | `"work:0.2"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 117 | pane | `"work:0.3"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 118 | pane | `"work:0.4"` | `{"ok": false, "error": "can't find pane: 4"}` |
| 119 | window | `"+"` | `{"ok": true, "session": "$0", "window": "@1", "index": 1}` |
| 120 | window | `"-"` | `{"ok": true, "session": "$0", "window": "@4", "index": 8}` |
| 121 | window | `"+2"` | `{"ok": true, "session": "$0", "window": "@2", "index": 3}` |
| 122 | window | `"-2"` | `{"ok": true, "session": "$0", "window": "@3", "index": 5}` |
| 123 | window | `"work:+5"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 124 | window | `"work:-5"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 125 | window | `"work:+0"` | `{"ok": false, "error": "can't find window: +0"}` |
| 126 | window | `"work:-0"` | `{"ok": false, "error": "can't find window: -0"}` |
| 127 | window | `"work:+foo"` | `{"ok": false, "error": "can't find window: +foo"}` |
| 128 | pane | `"+"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 129 | pane | `"-"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 130 | pane | `"+2"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 131 | pane | `"work:0.+"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 132 | pane | `"work:0.-"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 133 | pane | `"work:0.+2"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 134 | pane | `"work:0.-2"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 135 | pane | `"work:0.+5"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 136 | pane | `"work:0.+0"` | `{"ok": false, "error": "can't find pane: +0"}` |
| 137 | pane | `"work:0.-foo"` | `{"ok": false, "error": "can't find pane: -foo"}` |
| 138 | window | `"!"` | `{"ok": true, "session": "$0", "window": "@1", "index": 1}` |
| 139 | window | `"^"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 140 | window | `"$"` | `{"ok": false, "error": "can't find session: $"}` |
| 141 | window | `":$"` | `{"ok": true, "session": "$0", "window": "@4", "index": 8}` |
| 142 | window | `"work:$"` | `{"ok": true, "session": "$0", "window": "@4", "index": 8}` |
| 143 | window | `"{last}"` | `{"ok": true, "session": "$0", "window": "@1", "index": 1}` |
| 144 | window | `"{next}"` | `{"ok": true, "session": "$0", "window": "@1", "index": 1}` |
| 145 | window | `"{previous}"` | `{"ok": true, "session": "$0", "window": "@4", "index": 8}` |
| 146 | window | `"{start}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0}` |
| 147 | window | `"{end}"` | `{"ok": true, "session": "$0", "window": "@4", "index": 8}` |
| 148 | window | `"w?rk:!"` | `{"ok": false, "error": "can't find window: !"}` |
| 149 | pane | `"!"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 150 | pane | `"{last}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 151 | pane | `"{next}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 152 | pane | `"{previous}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 153 | pane | `"^"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 154 | pane | `"$"` | `{"ok": false, "error": "can't find session: $"}` |
| 155 | pane | `":$"` | `{"ok": true, "session": "$0", "window": "@4", "index": 8, "pane": "%7"}` |
| 156 | pane | `"{start}"` | `{"ok": false, "error": "can't find pane: {start}"}` |
| 157 | pane | `"{end}"` | `{"ok": false, "error": "can't find pane: {end}"}` |
| 158 | pane | `"work:1.!"` | `{"ok": false, "error": "can't find pane: !"}` |
| 159 | pane | `"top"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 160 | pane | `"bottom"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 161 | pane | `"left"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 162 | pane | `"right"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 163 | pane | `"top-left"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 164 | pane | `"top-right"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 165 | pane | `"bottom-left"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 166 | pane | `"bottom-right"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 167 | pane | `"TOP"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 168 | pane | `"{top}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 169 | pane | `"{bottom-right}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 170 | pane | `"{TOP}"` | `{"ok": false, "error": "can't find pane: {TOP}"}` |
| 171 | pane | `"{up-of}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 172 | pane | `"{down-of}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 173 | pane | `"{left-of}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 174 | pane | `"{right-of}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 175 | pane | `"up-of"` | `{"ok": false, "error": "can't find pane: up-of"}` |
| 176 | pane | `"work:1.{up-of}"` | `{"ok": false, "error": "can't find pane: {up-of}"}` |
| 177 | pane | `"work2:0.{up-of}"` | `{"ok": false, "error": "can't find pane: {up-of}"}` |
| 178 | pane | `"work2:0.{right-of}"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0, "pane": "%9"}` |
| 179 | pane | `"work:"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 180 | pane | `"work2:"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0, "pane": "%8"}` |
| 181 | pane | `":"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 182 | pane | `":editor"` | `{"ok": true, "session": "$0", "window": "@1", "index": 1, "pane": "%4"}` |
| 183 | pane | `":3"` | `{"ok": true, "session": "$0", "window": "@2", "index": 3, "pane": "%5"}` |
| 184 | pane | `"."` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 185 | pane | `":."` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%0"}` |
| 186 | pane | `".1"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%2"}` |
| 187 | pane | `".!"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 188 | pane | `".{bottom-right}"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 189 | pane | `"work:.2"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 190 | pane | `"work2:.1"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0, "pane": "%9"}` |
| 191 | pane | `"work:edit.3"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%3"}` |
| 192 | pane | `"work2:shared.0"` | `{"ok": true, "session": "$1", "window": "@3", "index": 7, "pane": "%6"}` |
| 193 | pane | `"w?rk:2.0"` | `{"ok": true, "session": "$2", "window": "@8", "index": 4, "pane": "%12"}` |
| 194 | pane | `"edit.2"` | `{"ok": true, "session": "$0", "window": "@0", "index": 0, "pane": "%1"}` |
| 195 | pane | `"work2.1"` | `{"ok": true, "session": "$1", "window": "@5", "index": 0, "pane": "%9"}` |
| 196 | pane | `"work:edit:0"` | `{"ok": false, "error": "can't find window: edit:0"}` |
| 197 | pane | `"work:edit.0.1"` | `{"ok": false, "error": "can't find pane: 0.1"}` |
| 198 | pane | `"work.0.1"` | `{"ok": false, "error": "can't find pane: 0.1"}` |
| 199 | pane | `"work.0:edit"` | `{"ok": false, "error": "can't find session: work.0"}` |
| 200 | pane | `"::"` | `{"ok": false, "error": "can't find window: :"}` |
| 201 | pane | `".."` | `{"ok": false, "error": "can't find pane: ."}` |
| 202 | pane | `":.:"` | `{"ok": false, "error": "can't find pane: :"}` |
| 203 | pane | `"a:b:c.d.e"` | `{"ok": false, "error": "can't find session: a"}` |

---

## 6. Characters Allowed in Session Names and Window Names

In tmux 3.8, `session_check_name` no longer exists. **Session names and window names share the exact same validation and cleaning path**:

1. `new-session -s` / `-n` (`cmd-new-session.c:103-120`), `rename-session` (`cmd-rename-session.c:56-62`), `new-window -n` (`cmd-new-window.c:85-91`), and `rename-window` (`cmd-rename-window.c:53-60`) first expand tmux format strings (`format_single` / `format_single_from_target`). (Exception: `break-pane -n` at `cmd-break-pane.c:114` skips format expansion.)
2. `check_name` (`tmux.c:320-325`) calls `utf8_isvalid` (`utf8.c:827-847`): accepts any sequence of printable ASCII (`0x20`–`0x7e`) and valid UTF-8 codepoints whose `utf8_width` succeeds; rejects any byte `< 0x20` (tab, newline, C0 controls), `0x7f` (DEL), and any invalid UTF-8 byte sequence. Empty string `""` is accepted.
3. `clean_name(name, 0)` (`tmux.c:303-317`) passes the string through `utf8_stravis(..., VIS_OCTAL|VIS_CSTYLE|VIS_TAB|VIS_NL)` (`utf8.c:761-809`), which passes printable ASCII and valid UTF-8 through verbatim **except backslash `\`, which `vis(3)` doubles to `\\`**.

Verified empirically on the box for all four commands (`new-session -s`, `rename-session`, `new-window -n`, `rename-window` behaved identically on every case):

| Character / case | Input bytes | Session name result | Window name result |
|---|---|---|---|
| Colon `:` | `b"a:b"` | Accepted, stored `b"a:b"` | Accepted, stored `b"a:b"` |
| Dot `.` | `b"a.b"` | Accepted, stored `b"a.b"` | Accepted, stored `b"a.b"` |
| Space | `b"a b"` | Accepted, stored `b"a b"` | Accepted, stored `b"a b"` |
| Asterisk `*` | `b"a*b"` | Accepted, stored `b"a*b"` | Accepted, stored `b"a*b"` |
| Question mark `?` | `b"a?b"` | Accepted, stored `b"a?b"` | Accepted, stored `b"a?b"` |
| Left bracket `[` | `b"a[b"` | Accepted, stored `b"a[b"` | Accepted, stored `b"a[b"` |
| Tab `\t` | `b"a\tb"` | Rejected: `invalid session name: a\tb` (exit 1) | Rejected: `invalid window name: a\tb` (exit 1) |
| Newline `\n` | `b"a\nb"` | Rejected: `invalid session name: a\nb` (exit 1) | Rejected: `invalid window name: a\nb` (exit 1) |
| DEL `0x7f` | `b"a\x7fb"` | Rejected: `invalid session name: a\x7fb` (exit 1) | Rejected: `invalid window name: a\x7fb` (exit 1) |
| C0 `0x01` | `b"a\x01b"` | Rejected: `invalid session name: a\x01b` (exit 1) | Rejected: `invalid window name: a\x01b` (exit 1) |
| Non-ASCII letter `é` | `b"a\xc3\xa9b"` | Accepted, stored `b"a\xc3\xa9b"` | Accepted, stored `b"a\xc3\xa9b"` |
| Invalid UTF-8 `0xff` | `b"a\xffb"` | Rejected: `invalid session name: a\xffb` (exit 1) | Rejected: `invalid window name: a\xffb` (exit 1) |
| Empty string | `b""` | Accepted, stored `b""` | Accepted, stored `b""` |
| Backslash `\` | `b"a\\b"` | Accepted, stored `b"a\\\\b"` (doubled!) | Accepted, stored `b"a\\\\b"` (doubled!) |
| Format `#(x)` | `b"a#(x)b"` | Accepted, format-expanded to `b"ab"` | Accepted, format-expanded to `b"ab"` |
| Sigils `$99`, `@99`, `%99`, `=foo`, `~` | verbatim | Accepted, stored verbatim | Accepted, stored verbatim |
