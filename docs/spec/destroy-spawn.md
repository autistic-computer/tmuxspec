# Client disposition, start state and window resizing in tmux 3.8

This specification reads the pinned upstream source at commit `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53` (`NOTICE.md:7`). C citations (`file:line`) are relative to the root of that tmux source tree; Lean citations are relative to this repository. Every case in §6 is derived directly from that source without running tmux or building.

---

## 1. Where clients and windows go

### 1.1 Ways a session can be removed or a client can lose its session

| Path | Mechanism and client effect | Source |
| --- | --- | --- |
| `kill-session` (default) | Calls `server_destroy_session(s)` then `session_destroy(s, 1, __func__)`. (`-C` only clears alerts and redraws.) | `cmd-kill-session.c:65–83` |
| `kill-session -g` | If `s` belongs to a group `sg`, walks `sg->sessions` in join order (`TAILQ_FOREACH_SAFE`), calling `server_destroy_session` then `session_destroy(..., 1, ...)` per member; if ungrouped, destroys only `s`. | `cmd-kill-session.c:73–82` |
| `kill-session -a [-f filter]` | Ignores `-g`. Walks `&sessions` in ascending `strcmp` name order (`RB_FOREACH_SAFE`), skips target `s` and any session where `-f` (expanded with `c=NULL, s=sloop`) is false, and calls `server_destroy_session` then `session_destroy(..., 1, ...)` per victim. | `cmd-kill-session.c:71–72,87–123` |
| Last-link removal (`server_destroy_session_group`) | When `session_detach(s, wl)` returns `1` (sole winlink in `s`), destroys `s` if ungrouped, or every member of `sg->sessions` in join order (`TAILQ_FOREACH_SAFE`), calling `server_destroy_session` then `session_destroy(..., 1, ...)` per member. Reached from `kill-window` (plain and `-a`), `unlink-window` (`-k` or linked), `move-window` (cross-session sole window), `break-pane` (lone pane to another session), `kill-pane` (last pane), `join-pane`/`move-pane` (last pane of source window), pane exit (last pane without `remain-on-exit` retention), and interactive `choose-tree` kill. | `session.c:344–348`, `server-fn.c:225–226,250–255,345–351,431–432,440–454`, `cmd-kill-window.c:80,88,111,131`, `cmd-move-window.c:108–109`, `cmd-break-pane.c:130–141`, `cmd-kill-pane.c:68`, `cmd-join-pane.c:532–533`, `server.c:508–509`, `window-tree.c:1318–1331` |
| `server_check_unattached` | Destroys unattached (`s->attached == 0`) sessions matching `destroy-unattached`, calling `server_destroy_session(s)` then `session_destroy(s, 1, __func__)` (§2). | `server-fn.c:530–561` |
| `kill-server`, `SIGTERM`, `SIGINT` | `server_send_exit()` bypasses `server_destroy_session`. Suspended clients go straight to `server_client_lost(c)`; every other client gets `CLIENT_EXIT`, `exit_type = CLIENT_EXIT_SHUTDOWN`, and `c->session = NULL` (leaving `c->last_session` untouched). Then `RB_FOREACH_SAFE` calls `session_destroy(s, 1, __func__)` on every session. | `cmd-kill-server.c:57–58`, `server.c:314–333,442–446` |
| `new-session` spawn rollback | Calls `session_destroy(s, 0, __func__)` directly (`notify = 0`, no clients attached yet). | `cmd-new-session.c:305–309` |
| `detach-client`, `attach-session -d/-x`, `new-session -A -D/-X` | Calls `server_client_detach(c, MSG_DETACH or MSG_DETACHKILL)` (no-op if `c->session == NULL` or `CLIENT_DEAD|CLIENT_EXIT`), setting `CLIENT_EXIT`, `exit_type = CLIENT_EXIT_DETACH`, `exit_msgtype`, and `exit_session = xstrdup(s->name)`. `c->session` stays set until the client replies `MSG_EXITING`, which runs `server_client_set_session(c, NULL)` and `recalculate_sizes()`. `detach-client -E` sends `MSG_EXEC`; the client replies `MSG_EXITING` and `execl`s the shell command. | `cmd-detach-client.c:80–116`, `cmd-attach-session.c:123–133,147–157`, `cmd-new-session.c:128–131`, `server-client.c:614–655,2444–2446,2733–2740`, `tmux.h:2322–2324` |
| Control client EOF, empty line, overflow, age limit, ACL rejection | Sets `CLIENT_EXIT` with `exit_type = CLIENT_EXIT_RETURN` (and `exit_message = "too far behind"` or `"access not allowed"` for overflow/age/ACL, `NULL` for empty line/EOF). Does not clear `c->session` prior to `server_client_lost(c)`. | `control.c:444–448,610–612,688–694,712–715`, `server.c:401–405`, `server-acl.c:101–102`, `server-client.c:485–567` |

### 1.2 Exact client-disposition procedure (`server_destroy_session`)

`detach-on-destroy` is a session choice option (`options-table.c:99–101,822–829`) with default `1` (`on`) and values `0` (`off`), `1` (`on`), `2` (`no-detached`), `3` (`previous`), `4` (`next`).

Given victim session `s` (still live in `&sessions` with `s->curw != NULL`), `server_destroy_session(s)` (`server-fn.c:456–527`) executes:

1. **Compute primary target `s_new` once before visiting any client** (`server-fn.c:489–503`):
   - `detach_on_destroy = options_get_number(s->options, "detach-on-destroy")`.
   - `0` (`off`): `s_new = server_find_session(s, server_newer_session)` — walk `&sessions` RB-tree in ascending `strcmp` name order (`session.c:40–45`), skip `s_loop == s`, keep the first session with strictly greatest `activity_time` (`timercmp(&s_loop->activity_time, &s_out->activity_time, >)`, `server-fn.c:462–475`). Ties keep the earlier name in `strcmp` order. Includes both attached and unattached sessions and sibling group members still in `&sessions`.
   - `1` (`on`): `s_new = NULL`.
   - `2` (`no-detached`): `s_new = server_find_session(s, server_newer_detached_session)` — same ascending `strcmp` walk, skipping `s_loop == s` and any `s_loop` with `s_loop->attached != 0`, picking strictly greatest `activity_time` (ties keep earlier `strcmp` name) (`server-fn.c:478–483`).
   - `3` (`previous`): `s_new = session_previous_session(s, &sort_crit)` with `sort_crit = { .order = SORT_NAME, .reversed = 0 }` — collect `&sessions` sorted ascending by `strcmp(name)` (`sort.c:186–188,479–499`), find `s` at index `i`, wrap `0 -> n - 1`, return `l[i - 1]` (`session.c:300–319`).
   - `4` (`next`): `s_new = session_next_session(s, &sort_crit)` with `SORT_NAME` ascending — find `s` at `i`, wrap `n - 1 -> 0`, return `l[(i + 1) % n]` (`session.c:277–296`).
   - Discard self: `if (s_new == s) s_new = NULL;` (happens under `3`/`4` when `s` is the only live session, `server-fn.c:502–503`).
2. **Compute per-client fallback `cs_new` once** (`server-fn.c:509–511`):
   - If `s_new == NULL && (detach_on_destroy == 1 || detach_on_destroy == 2)`: `cs_new = server_find_session(s, server_newer_session)` (newest other live session, attached or unattached, ties by earliest `strcmp` name).
   - Otherwise `cs_new = NULL`. (When `detach_on_destroy` is `0`, `3`, or `4` and `s_new == NULL`, no other session exists.)
3. **Walk `&clients` in insertion/tailq order** (`TAILQ_FOREACH(c, &clients, entry)`, `server-fn.c:513–525`):
   - Skip if `c->session != s`. (Note: does not skip `CLIENT_SUSPENDED` or `CLIENT_EXIT` clients still pointing at `s`.)
   - Choose `use_s = s_new`; if `use_s == NULL && (c->flags & CLIENT_NO_DETACH_ON_DESTROY)`, set `use_s = cs_new`. (Set/cleared by `-f [!]no-detach-on-destroy` on `attach-session`, `new-session`, or `refresh-client`, `server-client.c:3142–3153`.)
   - **Clear both session pointers before reassignment**: `c->session = NULL; c->last_session = NULL;` (`server-fn.c:520–521`).
   - Call `server_client_set_session(c, use_s)` (`server-fn.c:522`, `server-client.c:451–481`):
     - `old = c->session` is `NULL`, so `c->last_session` stays `NULL` even when `use_s != NULL` (`server-client.c:453–458`), old-window focus is not updated (`server-client.c:462`), and `client-session-changed` omits `old_session` (`server-client.c:408–409`).
     - Sets `c->session = use_s` and `c->flags |= CLIENT_FOCUSED`.
     - If `use_s != NULL`: sets `use_s->curw->window->latest = c`; calls `recalculate_sizes()` (updating `attached` for all live sessions — if `c` was the last client on `s`, `s->attached` drops to `0` here — and immediately resizing any `WINDOW_SIZE_MANUAL` window whose per-window cap changed); updates focus on `use_s->curw->window`; updates `use_s->activity_time` and `last_attached_time`; calls `session_theme_changed(use_s)`; clears `WINLINK_ALERTFLAGS` on `use_s->curw`; runs `alerts_check_session(use_s)`; updates tty offset and status timer; fires `client-session-changed`; marks `c` for redraw (`server-client.c:464–477`). Does **not** call `environ_update` or `server_client_set_key_table`.
     - If `use_s == NULL`: skips the `if (s != NULL)` block — **`recalculate_sizes()` is not called here**, so `s->attached` still holds its pre-loop count during the next line.
     - Calls `server_check_unattached()` and `server_update_socket()` unconditionally (`server-client.c:479–480`). **Re-entrancy**: when `use_s != NULL` drops `s->attached` to `0` and `s` itself satisfies `destroy-unattached`, `server_check_unattached()` destroys `s` right here (after `client-session-changed` already fired), and the outer `session_destroy(s, 1, ...)` later returns immediately on `if (s->curw == NULL) return;` (`session.c:203–204`).
   - If `use_s == NULL`, set `c->flags |= CLIENT_EXIT;` (`server-fn.c:523–524`).
4. **Finish**: call `recalculate_sizes()` (`server-fn.c:526`). Because `s_new` was computed before the loop, multiple clients attached to `s` under `no-detached` all move to the same `s_new` even though moving the first client makes `s_new->attached` nonzero.

**Multi-session / group teardown chaining**: In `server_destroy_session_group` (`server-fn.c:449–452`), `kill-session -g` (`cmd-kill-session.c:75–78`), and `kill-session -a` (`cmd-kill-session.c:92–99`), later victims are still live in `&sessions` when earlier victims run `server_destroy_session`. Clients moved from an earlier victim `s1` into a later victim `s2` are then visited again when `server_destroy_session(s2)` runs, governed by `s2`'s `detach-on-destroy` option (not `s1`'s) and emitting intermediate notifications for `s1`'s teardown before `s2` is destroyed.

**`c->last_session` for clients NOT on `s`**: Neither `server_destroy_session` nor `session_destroy` clears `other->last_session` when `other->session != s` and `other->last_session == s`. Readers check `session_alive(c->last_session)` (`format.c:1636–1639`, `cmd-switch-client.c:129–132`), so once `session_destroy` removes `s` from `&sessions` (`session.c:207`), `#{client_last_session}` evaluates to empty and `switch-client -l` errors `can't find last session`.

### 1.3 What a control-mode client receives on reassignment and on exit

Control notification eligibility (`CONTROL_SHOULD_NOTIFY_CLIENT`, `control-notify.c:27–31`) requires `c != NULL`, `CLIENT_CONTROL` set, `CLIENT_EXIT` **clear**, and `c->control_state != NULL`. Lines generated while a command's `%begin` guard is open on the issuing control client are deferred FIFO and flushed immediately after its closing `%end` or `%error` (`control.c:530–580`); non-issuing control clients receive them immediately.

- **Reassignment (`use_s != NULL`)**: `control_client_session_changed_cb` (`control-notify.c:206–230`) walks `&clients` skipping ineligible or unattached clients (`c->session == NULL`):
  - The moved client `cc` receives `%session-changed $<use_s.id> <use_s.name>`.
  - Every other eligible attached control client receives `%client-session-changed <cc.name> $<use_s.id> <use_s.name>`.
  - Because clients on `s` are processed in `&clients` order, a client `c2` later in `&clients` that has not yet been visited still has `c2->session == s` and `CLIENT_EXIT` clear, so `c2` receives `%client-session-changed` for an earlier moved client `c1` even if `c2` itself exits on a later iteration (and on the issuing client `c2`, that deferred line flushes after `%end` and before `%exit`). Conversely, an earlier client `c1` that got `CLIENT_EXIT` receives nothing for a later moved client `c2`.
- **Exit with no replacement (`use_s == NULL`)**:
  - `server_destroy_session` sets `CLIENT_EXIT` leaving `c->exit_type == CLIENT_EXIT_RETURN` (`0` from `xcalloc`, `server-client.c:283`, `tmux.h:2331–2335`) and `c->exit_message == NULL`.
  - Setting `CLIENT_EXIT` immediately excludes `c` from all subsequent `control-notify.c` callbacks, so `c` receives neither `%sessions-changed` nor `%window-close`/`%unlinked-window-close` from `session_destroy(s, 1, ...)`.
  - In `server_client_loop` (`server-client.c:1921`), `server_client_check_exit(c, 0)` (`server-client.c:2391–2448`) calls `control_discard(c)` (dropping queued pane `%output` blocks and disabling input reads, `control.c:1040–1048`), waits until `control_all_done(c)` (all queued reply/guard/notification lines flushed, `control.c:730–737`) or 10-second `exit_timer` expiry (`server-client.c:2365,2383–2386`), sets `CLIENT_EXITED`, and sends `MSG_EXIT` containing `sizeof(c->retval)` bytes and zero message bytes (`server-client.c:2428–2440`).
  - Because `cmd-attach-session.c:164–165` and `cmd-new-session.c:338–339` never send `MSG_READY` to a `CLIENT_CONTROL` client, `client_attached` in `client.c:57` stays `0`, so the client stays in `client_dispatch_wait` (`client.c:588–591`).
  - On `MSG_EXIT` (or `MSG_SHUTDOWN`), `client_dispatch_wait` (`client.c:646–651`) calls `client_dispatch_exit_message` (`client.c:596–618`): when `datalen <= sizeof(int)`, `client_exitreason` stays `CLIENT_EXIT_NONE`. On `MSG_DETACH`/`MSG_DETACHKILL`, `client_dispatch_wait` (`client.c:683–689`) ignores the session name, sends `MSG_EXITING`, exits on `MSG_EXITED`, and likewise leaves `client_exitreason == CLIENT_EXIT_NONE`.
  - In `client_main` (`client.c:417–429`), when `!client_attached && (client_flags & CLIENT_CONTROL)`:
    - `client_exitreason == CLIENT_EXIT_NONE` -> prints bare **`%exit\n`** (`client.c:421`).
    - `client_exitreason != CLIENT_EXIT_NONE` -> prints **`%exit <client_exit_message()>\n`** (`client.c:419`): e.g. `%exit too far behind\n` (`control.c:445,610`, `client.c:616`), `%exit access not allowed\n` (`server.c:402`, `server-acl.c:101`), or `%exit server exited unexpectedly\n` if the server closes the socket before `MSG_EXIT` (`client.c:211,580–582`).
    - If `CLIENT_CONTROL_WAITEXIT` is set, waits for an empty line or EOF on stdin (`client.c:423–424`, `control.c:745–784`). If `-CC` (`CLIENT_CONTROLCONTROL`), writes `\033\\` and restores termios (`client.c:425–429`).
  - Contrast with non-control attached terminal clients (`client_attached == 1`, `client.c:410–416,741–783`): `MSG_EXIT` without message sets `CLIENT_EXIT_EXITED` -> `[exited]\n`; `MSG_DETACH` -> `[detached (from session <name>)]\n`; `MSG_DETACHKILL` -> `[detached and SIGHUP (from session <name>)]\n` plus `kill(getppid(), SIGHUP)`; `MSG_SHUTDOWN` -> `[server exited]\n`.
- **Asynchronous disconnect (`server_client_lost`)**: When an exiting client closes its socket (or the 10-second `exit_timer` fires after `CLIENT_EXITED`), `server_client_lost(c)` (`server-client.c:485–567`) removes `c` from `&clients`. Because `CLIENT_ATTACHED` is **not** cleared by `server_destroy_session` or `server_client_set_session(c, NULL)`, `c->flags & CLIENT_ATTACHED` is still true (`server-client.c:508–511`), so `server_client_attached_lost(c)` repairs `w->latest` pointers and `events_fire_client("client-detached", c)` sends **`%client-detached <c.name>`** to every remaining eligible control client (`control-notify.c:234–247`), followed by `client-closed` (`server-client.c:512–513`), `recalculate_sizes()`, and `server_check_unattached()` (`server-client.c:564–565`).

### 1.4 Exact event and notification order on session destruction

For a single destroyed session `s` (assuming no nested `destroy-unattached` cascade and no manual-window cap resize during `recalculate_sizes()`):

1. Per client `c` with `c->session == s` in `&clients` order (`server-fn.c:513–525`):
   - If `use_s != NULL`: `recalculate_sizes()` (immediate `window-layout-changed` + `window-resized` only if a `WINDOW_SIZE_MANUAL` window's cap changes) -> focus updates -> `alerts_check_session(use_s)` -> **`client-session-changed`** (`%session-changed` to `c`, `%client-session-changed` to other eligible attached control clients) -> `server_check_unattached()`.
   - If `use_s == NULL`: `server_client_set_session(c, NULL)` (runs `server_check_unattached()` without `recalculate_sizes()`) -> `c->flags |= CLIENT_EXIT`.
2. `recalculate_sizes()` (`server-fn.c:526`).
3. `session_destroy(s, 1, __func__)` (`session.c:197–229`; no-op if `s->curw == NULL` because step 1's `server_check_unattached()` already destroyed `s`):
   - `s->curw = NULL; RB_REMOVE(sessions, &sessions, s);`
   - **`session-closed`** -> `%sessions-changed` to every eligible control client (`control-notify.c:283–293`).
   - If grouped: **`session-removed-from-group`** (no control line, `session.c:216,602–615`).
   - While `!RB_EMPTY(&s->windows)`: take `wl = RB_ROOT(&s->windows)`, fire **`window-unlinked`** (`%window-close @w` to each eligible attached control client whose **current** session still has a link to `@w`, else `%unlinked-window-close @w`, `control-notify.c:130–151`), then `winlink_remove(&s->windows, wl)` (fires **`window-closed`** if `w->references` drops `1 -> 0`, `window.c:526–536`).
4. Command completes; `%end` flushes deferred notifications on the issuing control client (`cmd-queue.c:655`, `control.c:545–547`).
5. Next `server_client_loop` (`server-client.c:1904–1927`): any deferred `WINDOW_RESIZE` fires `window-layout-changed` + `window-resized`; `server_client_check_exit` sends `MSG_EXIT` to `CLIENT_EXIT` clients -> bare `%exit`.
6. Async disconnect of exiting client(s): `server_client_lost` fires **`client-detached`** (`%client-detached <name>` to surviving eligible control clients) then **`client-closed`**, then `recalculate_sizes()` and `server_check_unattached()`.

### 1.5 When a session's current window goes away

#### Core fallback (`session_detach`, `session.c:344–363`)

1. If `RB_MIN(&s->windows) == wl && RB_MAX(&s->windows) == wl` (sole link in `s`), return `1` with no mutation or events; caller runs `server_destroy_session_group(s)` (§1.2).
2. Otherwise (`s->windows` has at least two winlinks), if `s->curw == wl`, evaluate on the **old tree** (while `wl` is still linked):
   - **History first**: `session_last(s)` (`session.c:466–477`) inspects `h = TAILQ_FIRST(&s->lastw)`. Returns `-1` if `h == NULL`, `1` if `h == s->curw` (possible after `session_renumber_windows` on duplicate window links, `session.c:788–792`), else calls `session_set_current(s, h)` (returns `0`).
   - **Previous neighbour (wrapping min → max)**: if `session_last(s) != 0`, calls `session_previous(s, 0)` (`session.c:436–452`), taking `RB_PREV(s->curw)` in ascending index order, or wrapping to `RB_MAX(&s->windows)` when `s->curw` is `RB_MIN`. Calls `session_set_current(s, prev)`. For every well-formed session with ≥ 2 winlinks, `prev` is non-NULL and distinct from `wl`, so this returns `0`.
   - **Next neighbour (wrapping max → min)**: if both return nonzero, calls `session_next(s, 0)` (`session.c:405–421`, unreachable in well-formed ≥ 2-link trees; result ignored).
   - `session_set_current(s, new_wl)` removes `new_wl` from `lastw`, pushes old `wl` onto `lastw`, assigns `s->curw = new_wl`, updates focus (if `focus-events`), clears `new_wl->window`'s alerts across all reverse links, updates `new_wl->window`'s activity, updates tty offsets, and fires **`session-window-changed`** (`%session-window-changed $s @new`, `session.c:504–526`, `control-notify.c:297–317`).
3. Clear `wl`'s alert flags, fire **`window-unlinked`** (after `session-window-changed`!), remove `wl` from `s->lastw`, remove/free `wl` from `s->windows`, and call `session_group_synchronize_from(s)` (`session.c:355–360`).
4. **Grouped sibling sessions** (`session_group_synchronize1`, `session.c:695–720`): for each sibling `m` in group join order, if `m->curw != NULL` and `m->curw->idx` is absent from `s->windows`, run the same `session_last(m) -> session_previous(m, 0) -> session_next(m, 0)` on `m`'s old tree (firing `session-window-changed` for `m`). After rebuilding `m->windows`, look up `m->curw->idx` in the new tree; if still absent, silently assign `m->curw = RB_MIN(&m->windows)` with no event.

#### Per-command summary

| Command | Current-window rule when target/current link goes | Source |
| --- | --- | --- |
| `kill-window` (plain) | Pins `w`. Walks live sessions in `strcmp` order (`RB_FOREACH_SAFE`), unzooms `w`, repeatedly detaches the lowest-index link to `w` via `session_detach` (`last -> previous (wrap) -> next`; if duplicate links exist, `last` can temporarily select another link to `w` before the next iteration detaches it too), destroys session/group on sole link, optionally renumbers, calls `recalculate_sizes()`, unpins `w`. | `cmd-kill-window.c:88`, `server-fn.c:239–263` |
| `kill-window -a [-f]` | Sole link returns immediately. Otherwise repeatedly kills the lowest-index link in `s` whose window `!= wl->window` and matches `-f` via `server_kill_window(w, 0)` (global kill across all sessions, `session_detach` per host). If `wl->window` has ≥ 2 links left in `s` and any matches `-f`, kills `wl->window` too (destroying `s`/group). Finishes with `server_renumber_all()`. | `cmd-kill-window.c:93–135` |
| `unlink-window [-k]` | Without `-k`, requires `session_is_linked(s, w)` (`w->references != 1` ungrouped, `!= session_group_count(sg)` grouped). Detaches only target `wl` via `server_unlink_window` -> `session_detach` (sole link destroys `s`/group), then `recalculate_sizes()`. | `cmd-kill-window.c:75–83`, `session.c:383–390`, `server-fn.c:345–351` |
| `move-window` (same session `src == dst`) | Step 1 `server_link_window` attaches new link `dstwl` (with `-k` overwriting victim directly: if victim was `curw`, forces selection and clears `curw = NULL` without `session_detach`). Without `-d`, selects `dstwl` (`curw` moves to `dstwl`, old `wl` pushed to `lastw`), so Step 2 `server_unlink_window(src, wl)` sees `curw != wl` and simply removes `wl` from `lastw` and `windows`. With `-d` (and no `-k` overwrite of `curw`), `curw` is still `wl`, so Step 2 `session_detach(src, wl)` falls back via `last -> previous (wrap) -> next` (on a lone-window session, `dstwl` is now a second link so `previous` wraps to `dstwl` and the session survives). | `cmd-move-window.c:103–119`, `server-fn.c:289–351` |
| `move-window` (cross-session `src != dst`) | Step 1 links into `dst` (selecting `dstwl` unless `-d`, or forcibly if `-k` overwrote `dst->curw`). Step 2 calls `server_unlink_window(src, wl)`: falls back in `src` via `session_detach`, or destroys `src` (and its group) if `wl` was `src`'s sole link (`w` survives via `dst`'s ref). | `cmd-move-window.c:103–119`, `server-fn.c:289–351` |
| `link-window -k` / `new-window -k` overwriting `curw` | Both bypass `session_detach` (even on sole link): remove victim, clear `curw = NULL`, and force the new link to become current even with `-d`. `link-window -k` calls `session_select` (firing `session-window-changed` with no `old_window`); `new-window -k` assigns `s->curw = sc->wl` directly before `session_select` (so no `session-window-changed` fires). | `server-fn.c:311–338`, `spawn.c:167–230` |
| `break-pane` | Single-pane source window: `server_link_window(..., kill=0, select=!dflag)` then `server_unlink_window(src_s, wl)` — identical to `move-window` without `-k`/renumber. Multi-pane source window: source window stays alive, current link unchanged. | `cmd-break-pane.c:130–147` |
| `kill-pane`, `join-pane`/`move-pane`, pane exit | When the removed pane was the last pane of its window, delegates to `server_kill_window(w, 1)` (same fallback and last-link destruction as `kill-window`). | `server-fn.c:225–226,431–432`, `cmd-join-pane.c:532–533` |

---

## 2. `destroy-unattached` and side-effect session removal

### 2.1 `destroy-unattached` option and `server_check_unattached`

`destroy-unattached` is a session choice option (`options-table.c:96–98,813–820`) with default `0` (`off`):

| Value | Name | Destroy unattached (`s->attached == 0`) session `s`? | Source |
| ---: | --- | --- | --- |
| `0` | `off` | Never. | `server-fn.c:543–544` |
| `1` | `on` | Always. | `server-fn.c:545–546` |
| `2` | `keep-last` | Destroy iff `s` is in a group `sg` with `session_group_count(sg) > 1`. **Never destroys ungrouped sessions** (`sg == NULL`), and keeps the last surviving member of a group. | `server-fn.c:547–551` |
| `3` | `keep-group` | Destroy iff `s` is ungrouped (`sg == NULL`) **or** in a group `sg` with `session_group_count(sg) != 1` (i.e. `> 1`). Destroys ungrouped sessions and trims multi-member groups down to a singleton group, keeping that last member. | `server-fn.c:552–556` |

Procedure (`server_check_unattached`, `server-fn.c:530–561`):
1. Walks `&sessions` from `RB_MIN` using **non-safe** `RB_FOREACH(s, sessions, &sessions)` (`compat/tree.h:728–731`).
2. Skips `s` if `s->attached != 0`. (Note: `s->attached` is recomputed in `recalculate_sizes_now` at `resize.c:442–454`, counting clients with `c->session == s && !(c->flags & CLIENT_UNATTACHEDFLAGS)` where `CLIENT_UNATTACHEDFLAGS = CLIENT_DEAD|CLIENT_SUSPENDED|CLIENT_EXIT`, `tmux.h:2318–2321`. Thus a session whose only client is `CLIENT_SUSPENDED` has `s->attached == 0` after the next `recalculate_sizes()` and is eligible for destruction!)
3. Evaluates `destroy-unattached` against `s->options` and current `session_group_count(sg)` (which decreases dynamically as earlier group members are removed in the same pass).
4. For each selected `s`: calls `server_destroy_session(s); session_destroy(s, 1, __func__);` (`server-fn.c:558–559`).

**Non-safe `RB_FOREACH` traversal quirk**: `session_destroy` removes `s` via `RB_REMOVE(sessions, &sessions, s)` (`session.c:207`) and defers `free(s)` via `event_once` (`session.c:174–175`), leaving `s`'s stale `rbe_left`/`rbe_right`/`rbe_parent` fields intact (`compat/tree.h:521–585`). On the next step, `RB_NEXT(s)` (`compat/tree.h:659–677`) follows those stale pointers: for instance, removing a right-leaf child `g2` of root `g1` leaves `g1->right == NULL`, so `RB_NEXT(g2)` sees `g2 != g1->right` and returns `g1` a second time; removing a 2-child node `b` replaced by `c` with `c->left = a` causes `RB_NEXT(b)` to descend into `c->left` and revisit `a` (and rotations can reorder or terminate traversal). See §7 Unsettled.

### 2.2 Exact triggers and non-triggers of `server_check_unattached`

`server_check_unattached()` has **exactly two** call sites in tmux 3.8:

1. End of `server_client_set_session(c, s)` (`server-client.c:479`): triggered by `attach-session` (and `new-session -A` on existing session, `cmd-attach-session.c:137,161`), `switch-client` (`cmd-switch-client.c:162`), attached `new-session` (`cmd-new-session.c:342`), `server_destroy_session` (once per client that was attached to the destroyed session, `server-fn.c:522`), and `MSG_EXITING` (`server-client.c:2736`).
   - Note that when `s == NULL`, `server_client_set_session` skips `recalculate_sizes()`, so `server_check_unattached()` sees the previous `s->attached` counts (not yet decremented for `c`). For `MSG_EXITING` (`server-client.c:2736–2737`), `recalculate_sizes()` runs one line *after* `server_client_set_session(c, NULL)`, so if `s->attached` was still nonzero at `MSG_EXITING`, destruction completes immediately afterward in `server_client_lost(c)`.
2. End of `server_client_lost(c)` (`server-client.c:564–565`), immediately **after** `recalculate_sizes()`: triggered when any client closes its socket, hits TTY EOF, or times out on `exit_timer` (`server-client.c:2382,2687`, `tty.c:188`).

Commands that do **not** call `server_check_unattached()`:
- `new-session -d` (detached creation leaves an unattached session alive even when global `destroy-unattached` is `on`, `cmd-new-session.c:334–345`).
- `set-option` / `set-option -g` changing `destroy-unattached` (`cmd-set-option.c:382`, `options.c:1359–1476`).
- `detach-client` synchronously (sets `CLIENT_EXIT`; destruction happens asynchronously when `MSG_EXITING` / `server_client_lost` runs, `cmd-detach-client.c:94,106,115`, `server-client.c:614–626,2736,565`).
- `suspend-client` and `lock-client` / `lock-session` (`server-client.c:600–610`, `server-fn.c:197–218`, `session.c:243–244`).
- `kill-session` on an unattached session (loop over `&clients` matches zero clients, never calls `server_client_set_session`).

### 2.3 Other side-effect session removals

1. **Removing the sole winlink of a session** (`session_detach` returns `1` -> `server_destroy_session_group`, `session.c:346–348`, `server-fn.c:440–454`): removes the session and its entire session group via `kill-window`, `unlink-window`, `move-window`, `break-pane`, `kill-pane`, `join-pane`/`move-pane`, or last-pane child exit (§1.1).
2. **Failed initial window spawn in `new-session`** (`cmd-new-session.c:305–309`): rolls back the newly created session via `session_destroy(s, 0, __func__)` (no `session-closed` event).
3. **`exit-unattached` and `exit-empty` server exit** (`options-table.c:401–414`, `server.c:258–263,285–309`): when `exit-empty` is `on` (default) and `exit-unattached` is `on` (default `off`), if no client has `c->session != NULL` and all clients/jobs have finished, `server_loop` returns `1` and the server exits directly (`exit(0)`) without calling `server_send_exit` or `session_destroy`.

---

## 3. Start directory

### 3.1 Host inputs vs. server state

- **Host inputs**:
  - `find_cwd()` (`tmux.c:340–363`): calls `getcwd`; if `getenv("PWD")` is nonempty and `realpath(PWD) == realpath(getcwd)`, returns `PWD`, else `getcwd` (or `NULL` if `getcwd` fails). Used by `client_main` (`client.c:303–304`, falling back to `find_home()`, then `"/"`) to send `MSG_IDENTIFY_CWD` (`client.c:463`), and by `main()` (`tmux.c:421–422`) to set `PWD` in `global_environ`.
  - `find_home()` (`tmux.c:365–384`): cached once on the server from `getenv("HOME")` if nonempty, else `getpwuid(getuid())->pw_dir`, else `NULL`.
  - `MSG_IDENTIFY_CWD` validation (`server-client.c:2967–2977`): checks `access(data, X_OK) == 0` on the server host; if it succeeds, stores `c->cwd = xstrdup(data)`, else `find_home()`, else `"/"`.
- **Server state**: `c->cwd` (immutable per client after identify), `s->cwd` (read by `#{session_path}`, `format.c:3043–3048`), `wp->cwd` (read by `#{pane_start_path}`, `format.c:944–954`, returning `""` if `NULL`), and `wp->argc`/`wp->argv` (read by `#{pane_start_command}`, `format.c:901–909`, returning `cmd_stringify_argv(wp->argc, wp->argv)` which is `""` when `argc == 0` and escapes each element via `args_escape`, `cmd.c:364–389`, `arguments.c:606–649`).
- **Host/process state (not server state)**: `#{pane_current_path}` (`format.c:982–994`) calls `osdep_get_cwd(wp->fd)` (on Linux: `readlink("/proc/<tcgetpgrp(fd)>/cwd")`, fallback `TIOCGSID`, `osdep-linux.c:64–89`). Returns `NULL` (expands to empty) on empty or dead panes where `wp->fd == -1`.

### 3.2 `server_client_get_cwd(c, s)` fallback procedure (`server-client.c:3082–3097`)

1. If `!cfg_finished && cfg_client != NULL`: return `cfg_client->cwd` (`cfg.c:29–30,81`).
2. If `c != NULL && c->session == NULL && c->cwd != NULL`: return `c->cwd` (**unattached command client's directory takes precedence over target session `s->cwd`**).
3. If `s != NULL && s->cwd != NULL`: return `s->cwd`.
4. If `c != NULL && c->session != NULL && c->session->cwd != NULL`: return `c->session->cwd` (attached command client's own session directory).
5. If `find_home() != NULL`: return `find_home()`.
6. Return `"/"`.

### 3.3 Exact per-command working directory rules

1. **`new-session`** (`cmd-new-session.c:176–181,289–305`, `spawn.c:265–271,290–305,392–395`):
   - **Session `s->cwd` (`#{session_path}`)**:
     - If `-c` given: `s->cwd = format_single(item, args_get(args, 'c'), c, NULL, NULL, NULL)` (`cmd-new-session.c:177–178`; `format_defaults` fills `s = c->session` if `c` is attached, `format.c:7015–7020`). **Stored verbatim — relative paths and empty strings are NOT expanded against any base directory, and existence is NOT checked.**
     - If `-c` omitted: `s->cwd = xstrdup(server_client_get_cwd(c, NULL))` (`cmd-new-session.c:180`).
   - **Initial pane `wp->cwd` (`#{pane_start_path}`)**: computed independently in `spawn_pane` with `c = cmdq_get_client(item)`, `ts = cmdq_get_target(item)->s` (from `new-session`'s `CMD_FIND_CANFAIL` session target — **never** the newly created session `s`!), and `sc.cwd = args_get(args, 'c')` (raw template):
     - If `-c` given: `cwd = format_single(item, sc.cwd, c, ts, NULL, NULL)` (`spawn.c:290–292`). Then **if `*cwd != '/'`**, replace with `server_client_get_cwd(c, ts)` + (`"/"` if `*cwd != '\0'` else `""`) + `cwd` (`spawn.c:295–301`).
     - If `-c` omitted: `cwd = xstrdup(server_client_get_cwd(c, ts))` (`spawn.c:302–303`).
     - Store `new_wp->cwd = cwd` (`spawn.c:392–395`).
     - Consequence: for relative `-c sub` (or empty `-c ''`), `#{session_path}` is `sub` (or `""`) while `#{pane_start_path}` is `<base>/sub` (or `<base>`). Similarly, when `c == NULL` (post-config) and another session `a` already exists, `s->cwd` is `HOME` while `wp->cwd` uses `ts = a` (`a->cwd`).
   - **`new-session -A` on existing session / `attach-session -c`** (`cmd-new-session.c:122–135`, `cmd-attach-session.c:71–72,103–107`): if `c != NULL` and `-c` is given, overwrites `s->cwd = format_single(item, cflag, c, s, wl, wp)` verbatim (no relative-path join, no existence check). If `c == NULL`, returns early without modifying `s->cwd`.
2. **`new-window`** (`cmd-new-window.c:151`, `spawn.c:265–305,392–395`):
   - Does not modify `s->cwd`. With `-S` selecting an existing window, `-c` is ignored (`cmd-new-window.c:94–127`).
   - Otherwise `spawn_pane` runs with `c = cmdq_get_client(item)`, `ts = target->s` (destination session), `sc.cwd = args_get(args, 'c')`: expands `-c` via `format_single(item, sc.cwd, c, ts, NULL, NULL)` and prepends `server_client_get_cwd(c, ts)` + optional `"/"` if `*cwd != '/'`; or uses `server_client_get_cwd(c, ts)` directly if `-c` omitted. (An unattached client therefore gets `c->cwd`, not `ts->cwd`.)
3. **`split-window` / `new-pane`** (`cmd-split-window.c:205`, `spawn.c:265–305,392–395`):
   - Identical to `new-window` in `spawn_pane`. Note that `spawn.c:292` calls `format_single(item, sc.cwd, c, ts, NULL, NULL)` — passing **`wl = NULL, wp = NULL`**, not `sc->wl`/`sc->wp0` — so format variables like `#{window_index}` or `#{pane_id}` in `-c` expand against `ts->curw` and `ts->curw->window->active`, not a non-current target window/pane (`format.c:7017–7020`).
4. **`respawn-pane` and `respawn-window`** (`cmd-respawn-pane.c:75–77`, `cmd-respawn-window.c:74–76`, `spawn.c:129–155,290–305,392–395`):
   - Both set `SPAWN_RESPAWN`. `respawn-window` keeps `sc->wp0 = TAILQ_FIRST(&w->panes)` (first pane in pane-list order) and destroys all other panes.
   - If `-c` is given: computes `cwd` by the same `format_single` + relative-path join rule and replaces `new_wp->cwd`.
   - If `-c` is omitted: `cwd = NULL` (`spawn.c:304–305`), so `if (cwd != NULL)` at `spawn.c:392` is skipped and **the pane's existing `new_wp->cwd` is preserved unchanged** (even if `s->cwd` changed via `attach-session -c`).

### 3.4 Nonexistent or inaccessible directories (`spawn.c:459–519`)

- Neither `cmd-new-session.c`, `cmd-attach-session.c`, nor `spawn_pane` checks whether the path exists or is a directory. **No error is returned and nothing is printed.** `s->cwd` and `wp->cwd` retain the requested string verbatim.
- For `SPAWN_EMPTY` panes (`-E`, sole empty arg `""`, or `split-window -I`), `spawn_pane` skips `chdir` and `fork` altogether (`spawn.c:459–464`).
- For non-empty panes, just before `fdforkpty`, the server saves its own cwd via `getcwd(path, sizeof path)` (`spawn.c:468`). If `getcwd` succeeds, it attempts in order (`spawn.c:469–475`):
  1. `chdir(new_wp->cwd) == 0` -> `actual_cwd = new_wp->cwd`
  2. `home != NULL && chdir(home) == 0` -> `actual_cwd = home`
  3. `chdir("/") == 0` -> `actual_cwd = "/"`
  4. Otherwise `actual_cwd = NULL`.
- After fork, the parent restores its cwd (`chdir(path)`, else `home`, else `"/"`, `spawn.c:497–500`), and the child sets `PWD = actual_cwd` only if `actual_cwd != NULL` (`spawn.c:517–518`). `new_wp->cwd` (`#{pane_start_path}`) is never altered to `actual_cwd`.

---

## 4. Start environment

### 4.1 What is written into server state vs. ephemeral child state

| Command / flag | Writes to `s->environ` (server state)? | Stored on `window_pane`? | Notes | Source |
| --- | --- | --- | --- | --- |
| `new-session` (no `-E`, `c != NULL`) | **Yes**: `environ_update(global_s_options, c->environ, env)` | No | Runs before `-e`. Matches each `update-environment` pattern against `c->environ` via `fnmatch(pat, name, 0)`; copies all matches with `flags=0`; unmatched patterns insert cleared tombstones (`environ_clear`). If `c == NULL` or `-E`, skipped. | `cmd-new-session.c:281–283`, `environ.c:186–212` |
| `new-session -e STR` (repeatable) | **Yes**: `environ_put(env, STR, 0)` in argument order | No | Raw string (no format expansion). Splits at first `=`; missing `=` silently ignored. Overwrites earlier `-e` and `environ_update` entries/tombstones. Persists in `s->environ` for `show-environment` and all future windows/panes/respawns. **Ignored** when `new-session -A` attaches to an existing session. | `cmd-new-session.c:122–136,284–288`, `environ.c:153–168` |
| `attach-session` / `switch-client` (no `-E`) | **Yes**: `environ_update(s->options, client->environ, s->environ)` | No | Uses destination session's `update-environment` and attaching/target client's `environ`. | `cmd-attach-session.c:134–135,158–159`, `cmd-switch-client.c:159–160` |
| `new-window -e`, `split-window -e`, `new-pane -e`, `respawn-pane -e`, `respawn-window -e` | **No** (`s->environ` and `global_environ` completely untouched) | **No** (`sc.environ` and `child` are freed before returning) | Temporary `sc.environ` populated in argument order by `environ_put(..., 0)` (missing `=` ignored, no format expansion). Applied only to the spawned pane's child process; not inherited by a later `respawn-pane` without `-e`. | `cmd-new-window.c:142–148,186`, `cmd-split-window.c:196–202,319`, `cmd-respawn-pane.c:66–72,98`, `cmd-respawn-window.c:65–71,95`, `spawn.c:409–410,591` |

**Pane server state recorded in `spawn_pane`** (`spawn.c:379–405,427–433`, `tmux.h:1355–1358`):
- `wp->cwd` (§3.3).
- `wp->argc` / `wp->argv`: on non-respawn, positional argv if `sc->argc > 0`, else single element `[default-command]` if session `default-command` is nonempty, else `argc = 0, argv = NULL`. On respawn (`SPAWN_RESPAWN`), replaces `wp->argc`/`wp->argv` only if `sc->argc > 0`, else keeps existing `wp->argc`/`wp->argv` (never consults `default-command`).
- `wp->shell`: on non-respawn, session `default-shell` if `checkshell(tmp)` passes (starts with `'/'`, basename `!=` tmux program basename after stripping optional leading `'-'`, and `access(tmp, X_OK) == 0`, `tmux.c:98–124`), else `_PATH_BSHELL` (`"/bin/sh"`, `compat.h:106`). On respawn, preserves existing `wp->shell`.
- `child` environment is **never** stored on `wp`.

### 4.2 Exact child environment construction (`spawn_pane` + `environ_for_session` + `environ_push`)

Constructed in strict order (later steps overwrite earlier ones; `environ_set(..., 0, ...)` clears `ENVIRON_HIDDEN`):

1. Start empty `child = environ_create()` (`environ.c:259`).
2. `environ_copy(global_environ, child)` (`environ.c:260`): copies global values with their hidden bits, and global tombstones (`value == NULL`) via `environ_clear`.
3. `environ_copy(s->environ, child)` (`environ.c:261–262`): overlays session values (replacing value and hidden bit) and session tombstones (`environ_clear`, clearing value while preserving existing hidden bit).
4. Set terminal metadata with `flags = 0` (`no_TERM = 0`, `environ.c:264–270`):
   - `TERM` = `options_get_string(global_options, "default-terminal")` (server option, default `TMUX_TERM`, `options-table.c:377–382`).
   - `TERM_PROGRAM` = `"tmux"`
   - `TERM_PROGRAM_VERSION` = `getversion()` (`TMUX_VERSION`, e.g. `"3.8"`, `tmux.c:387–390`, `configure.ac:3`)
   - `COLORTERM` = `"truecolor"`
5. If compiled with `HAVE_SYSTEMD` (`environ.c:272–276`): `environ_clear` on `LISTEN_PID`, `LISTEN_FDS`, and `LISTEN_FDNAMES`.
6. Set `TMUX` with `flags = 0` (`environ.c:278–283`): `"<socket_path>,<server_pid>,<signed s->id>"` (or `-1` if `s == NULL`).
   - **Key consequence**: `new-session -e TERM=x -e TMUX=y` stores `TERM=x` and `TMUX=y` in `s->environ` (Step 3, visible in `show-environment`), yet Steps 4 and 6 overwrite them in `child` so panes do not receive `TERM=x` or `TMUX=y`.
7. If `sc->environ != NULL`: `environ_copy(sc->environ, child)` (`spawn.c:409–410`). Thus `-e` on `new-window`, `split-window`, `respawn-pane`, and `respawn-window` **does** override `TERM`, `TERM_PROGRAM`, `TERM_PROGRAM_VERSION`, `COLORTERM`, `TMUX`, and systemd clears!
8. Set `TMUX_PANE` with `flags = 0` (`spawn.c:411`): `"%<new_wp->id>"` (cannot be overridden by `-e`).
9. If `c != NULL && c->session == NULL` (unattached command client only) and `environ_find(c->environ, "PATH")` exists: set `PATH` to that client value with `flags = 0` (`spawn.c:418–422`), overwriting even `-e PATH=...` and tombstones.
10. If `environ_find(child, "PATH") == NULL`: set `PATH` to `_PATH_DEFPATH` (`"/usr/bin:/bin"`, `spawn.c:423–424`, `compat.h:125–126`). A **cleared** (`-r PATH`) or **hidden** (`-h PATH`) entry is still found by `environ_find`, so it blocks this fallback and leaves `PATH` unset in the child!
11. Set `SHELL` with `flags = 0` to `new_wp->shell` (`spawn.c:434`; cannot be overridden by `-e`).
12. In the child process (non-empty panes only), if `actual_cwd != NULL`: set `PWD` with `flags = 0` to `actual_cwd` (`spawn.c:517–518`; overrides `-e PWD=...` when `chdir` succeeded).
13. `environ_push(child)` (`spawn.c:544`, `environ.c:216–227`): installs a fresh empty `environ` and calls `setenv(name, value, 1)` in ascending `strcmp` order for each entry with `value != NULL && *name != '\0' && (~flags & ENVIRON_HIDDEN)`. Cleared tombstones, empty names (e.g. `-e =val`), and hidden variables are omitted from the child process.

---

## 5. `resize-window` against attached and control clients

### 5.1 Client size eligibility and per-client dimensions

1. **`ignore_client_size(c)`** (`resize.c:87–114`) returns `1` (ignored) iff ANY of:
   - `c->session == NULL` (unattached).
   - `c->flags & CLIENT_NOSIZEFLAGS` (`CLIENT_DEAD | CLIENT_SUSPENDED | CLIENT_EXIT`, `tmux.h:2325–2328`).
   - `c->flags & CLIENT_IGNORESIZE` **and** there exists ANY client `loop` across the **entire server** `&clients` with `loop->session != NULL && !(loop->flags & CLIENT_NOSIZEFLAGS) && !(loop->flags & CLIENT_IGNORESIZE)` (`resize.c:95–108`). Note: that server-wide scan does **not** check whether `loop` is an unsized control client, so an attached unsized control client without `ignore-size` causes all `ignore-size` clients to be ignored even though the unsized control client is itself ignored in the next check!
   - `(c->flags & CLIENT_CONTROL) && !(c->flags & CLIENT_SIZECHANGED) && !(c->flags & CLIENT_WINDOWSIZECHANGED)` (`resize.c:109–112`).
2. **Control client size flags (`refresh-client -C`, `cmd-refresh-client.c:63–105`)**:
   - `-C XxY` or `-C X,Y` (`1..10000` each): calls `tty_set_size(&tc->tty, x, y, 0, 0)`, sets `CLIENT_SIZECHANGED`, calls `recalculate_sizes_now(1)`.
   - `-C @w:XxY` (`1..10000` each): stores `(x, y)` for window `@w` in `tc->control_state->windows`, sets `CLIENT_WINDOWSIZECHANGED`, calls `recalculate_sizes_now(1)`.
   - `-C @w:`: deletes `@w` from `tc->control_state->windows` (**does NOT clear `CLIENT_WINDOWSIZECHANGED`**), calls `recalculate_sizes_now(1)`. Once `CLIENT_WINDOWSIZECHANGED` is set, the client participates in sizing every window in its session: windows with an entry use `(cw->sx, cw->sy)`; windows without an entry fall back to `tc->tty.sx × tc->tty.sy` (initially `80x24`, `server-client.c:299–300`).
3. **Effective size `(cx, cy)` of an eligible client `loop` for window `w`** (`resize.c:190–195`):
   - If `w != NULL && control_get_window_size(loop, w->id, &cx, &cy) && cx != 0 && cy != 0`: use `(cx, cy)`.
   - Otherwise: `cx = loop->tty.sx`, `cy = loop->tty.sy - status_line_size(loop)`, where `status_line_size(loop)` (`status.c:113–122`) is `0` when `CLIENT_CONTROL | CLIENT_STATUSOFF` is set, else `loop->session->statuslines` (cached by `status_update_cache`, `CLIENT_STATUSOFF` set whenever `tty.sy <= s->statuslines` or `CLIENT_CONTROL`, `resize.c:457–460`).

### 5.2 Two-pass `clients_calculate_size` (`resize.c:132–270`)

Given `(type, current, c, s, w, skip_client)`:

- **Initialize**: `(*sx, *sy)` = `(0, 0)` for `WINDOW_SIZE_LARGEST` (`0`); `(w->manual_sx, w->manual_sy)` for `WINDOW_SIZE_MANUAL` (`2`) when `w != NULL`; `(UINT_MAX, UINT_MAX)` for `WINDOW_SIZE_SMALLEST` (`1`) or `WINDOW_SIZE_LATEST` (`3`). `*xpixel = *ypixel = 0`.
- If `type == WINDOW_SIZE_LATEST && w != NULL`: compute `n = clients_with_window(w)` (counts non-ignored clients whose session has `w`, stopping at `2`; does **not** filter by `aggressive-resize`, `resize.c:117–129,161–162`).
- **Pass 1** (skipped entirely when `type == WINDOW_SIZE_MANUAL`, `resize.c:165–166`): walk `&clients`; skip `loop != c` if `ignore_client_size(loop)` or `skip_client(loop, type, current, s, w)`; if `type == WINDOW_SIZE_LATEST && n > 1 && loop != w->latest`, skip. Measure `(cx, cy)` per §5.1.3. Update `(*sx, *sy)` by componentwise `max` for `LARGEST` or componentwise `min` for `SMALLEST`/`LATEST`; update `(*xpixel, *ypixel)` when both strictly exceed current values (`resize.c:169–218`).
- **Pass 2 — per-window control-client cap** (runs for **all** modes including `WINDOW_SIZE_MANUAL` whenever `w != NULL`, `resize.c:229–250`): walk `&clients`; skip `loop != c` if `ignore_client_size(loop)` or `skip_client(loop, type, current, s, w)`; if `(loop->flags & CLIENT_WINDOWSIZECHANGED)` and `control_get_window_size(loop, w->id, &cx, &cy)`: clamp `*sx = min(*sx, cx)` (if `cx != 0`) and `*sy = min(*sy, cy)` (if `cy != 0`).
- **Return value (`changed`)**: `w != NULL` for `MANUAL`; `*sx != 0 && *sy != 0` for `LARGEST`; `*sx != UINT_MAX && *sy != UINT_MAX` for `SMALLEST`/`LATEST` (`resize.c:257–269`).

### 5.3 Exact `resize-window` procedure (`cmd-resize-window.c:47–115`)

Target resolves `(s, wl, w)` via `CMD_FIND_WINDOW`; entry carries `CMD_AFTERHOOK` (`after-resize-window`).

1. **Parse positional `[adjustment]`** (`cmd-resize-window.c:58–66`): default `1`; if supplied, `strtonum(arg, 1, INT_MAX)` else fail `adjustment <errstr>`. Validated even when `-x/-y/-a/-A` is used without `-L/-R/-U/-D`.
2. **Start from current visible size**: `sx = w->sx; sy = w->sy;` (`cmd-resize-window.c:68–69`).
3. **Parse `-x` and `-y`** (`cmd-resize-window.c:71–88`): each via `args_strtonum(..., 1, 10000)` (`WINDOW_MINIMUM..WINDOW_MAXIMUM`, `tmux.h:111,115–116`), else fail `width <cause>` or `height <cause>`. Validated even when `-A` or `-a` will overwrite them.
4. **Apply directional adjustment** (mutually exclusive `if/else if`, priority `-L > -R > -U > -D`, `cmd-resize-window.c:90–99`): `-L`: `if (sx >= adjust) sx -= adjust`; `-R`: `sx += adjust`; `-U`: `if (sy >= adjust) sy -= adjust`; `-D`: `sy += adjust`.
5. **Apply `-A` or `-a`** (priority `-A > -a`, `cmd-resize-window.c:101–107`):
   - `-A`: `default_window_size(NULL, s, w, &sx, &sy, &xpixel, &ypixel, WINDOW_SIZE_LARGEST)`.
   - `-a`: `default_window_size(NULL, s, w, &sx, &sy, &xpixel, &ypixel, WINDOW_SIZE_SMALLEST)`.
   - Inside `default_window_size` (`resize.c:273–340`): calls `clients_calculate_size(type, /*current=*/0, NULL, s, w, default_window_size_skip_client, ...)`. Because `current = 0` and `default_window_size_skip_client` skips iff `!session_has(loop->session, w)`, **`-A` and `-a` measure eligible clients of EVERY session linked to `w` and ignore `aggressive-resize`**. Pass 2 per-window caps already run inside this call (so `-A` stores the capped size when a linked client has a `@w` cap). If `clients_calculate_size` returns `0` (no eligible clients linked to `w`), falls back to `s->options`'s `default-size` (`sscanf("%ux%u")`, fallback `80x24`, `resize.c:320–324`). Clamps `sx` and `sy` independently to `1..10000` (`resize.c:331–338`).
6. **Commit manual size and immediately resize** (`cmd-resize-window.c:109–112`):
   - `options_set_number(w->options, "window-size", WINDOW_SIZE_MANUAL);`
   - `w->manual_sx = sx; w->manual_sy = sy;` (observable via `#{window_manual_width}` / `#{window_manual_height}`, which return `""` when `window-size != manual` and `w->manual_sx`/`w->manual_sy` when `manual`, `format.c:3215–3224,3417–3426`).
   - Call `recalculate_size(w, /*now=*/1)` (`resize.c:359–423`):
     - If `w->active == NULL`, returns early.
     - Calls `clients_calculate_size(WINDOW_SIZE_MANUAL, aggressive_resize, NULL, NULL, w, recalculate_size_skip_client, &sx, &sy, &xpixel, &ypixel)`: starts from `(w->manual_sx, w->manual_sy)`, skips Pass 1, and runs Pass 2 capping against every eligible client not skipped by `recalculate_size_skip_client` (skips if `loop->session->curw == NULL`, or `aggressive-resize && loop->session->curw->window != w`, or `!session_has(loop->session, w)`, `resize.c:343–356`).
     - Because `now == 1`, equality checks (`resize.c:389,392`) are bypassed and `resize_window(w, sx, sy, 0, 0)` runs unconditionally (`resize.c:43–84`): clamps to `1..10000`, unzooms if zoomed (with notify), calls `layout_resize(w, sx, sy)`, clamps `sx = max(sx, w->layout_root->g.sx)` and `sy = max(sy, w->layout_root->g.sy)` (tiled layout minimum, `resize.c:67–70`), calls `window_resize` (replacing `0, 0` pixels with `DEFAULT_XPIXEL=16, DEFAULT_YPIXEL=32`, discarding `cmd_resize_window_exec`'s local `xpixel`/`ypixel`, `window.c:575–578`), rezooms if zoomed, updates tty offsets, redraws, fires **`window-layout-changed`** then **`window-resized`**, clears `WINDOW_RESIZE`.
7. **Stored vs. visible divergence**: `w->manual_sx/sy` and visible `w->sx/sy` (`#{window_width}x#{window_height}`) diverge whenever:
   - Pass 2 of `recalculate_size(w, 1)` caps a `-x/-y/-L/-R/-U/-D` manual size (or a later `refresh-client -C @w:WxH` caps an existing manual size, including one set by `-A`/`-a`); clearing `@w:` later restores visible size to `w->manual_sx/sy`.
   - `resize_window`'s layout-minimum clamp (`resize.c:67–70`) keeps visible `w->sx/sy` strictly larger than `w->manual_sx/sy` (possible with both `-x/-y/-L/-R/-U/-D` and `-a`/`-A`).

---

## 6. Derived cases

Every case below is **DERIVED** from the cited C source on a fresh server (`default-command=""`, `default-shell="/bin/sh"`, `default-terminal="screen"`, `default-size="80x24"`, `detach-on-destroy="on"`, `destroy-unattached="off"`, `window-size="latest"`, `aggressive-resize="off"`, `renumber-windows="off"`, `base-index=0`, `cfg_finished=1`, `HOME="/home/u"`, no hooks or monitors, all forks succeed).

Control clients are named `C1` (`client-1001`), `C2` (`client-1002`), `C3` (`client-1003`), started with `-C` and attached with `-f no-output` (plus any extra flags stated) so no `%output` interferes. Unattached command client `U` (`client-2001`) has `c->session == NULL`. Unless stated otherwise, each setup step advances the clock strictly (`t1 < t2 < ...`). Commands sent by a control client carry `%begin T N 1` / `%end T N 1` (or `%error T N 1`) around printed output; **Control lines** lists notifications emitted after `%end` (for the issuer) or immediately (for other control clients), with async disconnect lines marked `[async]`. `∅` means zero lines; `␠` marks a significant trailing space. Common wire citations for every control case are `control.c:453–580`, `cmd-queue.c:594–656`, `control-notify.c:27–31`.

### 6.1 Client disposition, window fallback and `destroy-unattached` (Cases 01–27)

| Case | Starting state (fresh server) & one command | Control lines per client | Resulting `list-clients -F '#{client_name}:#{client_session}:#{client_last_session}'` | Resulting `list-sessions -F '#{session_name}:#{session_attached}'` | Sources |
| --- | --- | --- | --- | --- | --- |
| `01 DERIVED` | `new -d -s a -n w0`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%exit` | `∅` | `∅` | `cmd-kill-session.c:80–81`, `server-fn.c:493–526`, `client.c:417–422,646–651` |
| `02 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `C1` attaches to `a`; `C2` attaches to `b`.<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%exit`<br>`C2`: `%sessions-changed`, `%unlinked-window-close @0`, `[async] %client-detached client-1001` | `client-1002:b:` | `b:1` | `server-fn.c:493–526`, `session.c:197–228`, `server-client.c:508–511`, `control-notify.c:130–151,234–247,283–293` |
| `03 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `new -d -s c -n w2`; `set -t a detach-on-destroy off`; `C1` attaches to `a` (`c.activity > b.activity`).<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%session-changed $2 c`, `%sessions-changed`, `%unlinked-window-close @0` | `client-1001:c:` | `b:0`<br>`c:1` | `server-fn.c:457–475,494–495,513–526`, `server-client.c:451–480`, `control-notify.c:206–230` |
| `04 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `new -d -s c -n w2` (with `b.activity == c.activity`); `set -t a detach-on-destroy off`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%session-changed $1 b`, `%sessions-changed`, `%unlinked-window-close @0` | `client-1001:b:` | `b:1`<br>`c:0` | `server-fn.c:462–475`, `session.c:41–45` |
| `05 DERIVED` | `new -d -s b -n wb`; `new -d -s a -n wa`; `set -t a detach-on-destroy off`; `C1` attaches to `b`; `C1` runs `switchc -t a` (`C1.last_session = b`); `new -d -s c -n wc` (`c.activity > b.activity`).<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%session-changed $2 c`, `%sessions-changed`, `%unlinked-window-close @1` | `client-1001:c:` (`last_session` cleared!) | `b:0`<br>`c:1` | `server-fn.c:520–522`, `server-client.c:453–458`, `format.c:1634–1641` |
| `06 DERIVED` | `new -d -s a -n w0`; `new -d -s u -n w1`; `new -d -s b -n w2`; `set -t a detach-on-destroy no-detached`; `C1` attaches to `a`; `C2` attaches to `b` (`b` attached & newer, `u` unattached & older).<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%session-changed $1 u`, `%sessions-changed`, `%unlinked-window-close @0`<br>`C2`: `%client-session-changed client-1001 $1 u`, `%sessions-changed`, `%unlinked-window-close @0` | `client-1001:u:`<br>`client-1002:b:` | `b:1`<br>`u:1` | `server-fn.c:478–483,496–497,513–526`, `control-notify.c:206–230` |
| `07 DERIVED` | `new -d -s a -n w0`; `new -d -s u -n w1`; `set -t a detach-on-destroy no-detached`; `C1` attaches to `a`; `C2` attaches to `a`.<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%session-changed $1 u`, `%client-session-changed client-1002 $1 u`, `%sessions-changed`, `%unlinked-window-close @0`<br>`C2`: `%client-session-changed client-1001 $1 u`, `%session-changed $1 u`, `%sessions-changed`, `%unlinked-window-close @0` | `client-1001:u:`<br>`client-1002:u:` | `u:2` | `server-fn.c:496–497,513–526`, `control-notify.c:206–230` |
| `08 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `set -t a detach-on-destroy no-detached`; `C1` attaches to `a`; `C2` attaches to `b` (no unattached sessions).<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%exit`<br>`C2`: `%sessions-changed`, `%unlinked-window-close @0`, `[async] %client-detached client-1001` | `client-1002:b:` | `b:1` | `server-fn.c:478–483,496–497,509–525`, `client.c:417–422` |
| `09 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `C1` attaches to `a` with `-f no-output,no-detach-on-destroy`; `C2` attaches to `a`; `C3` attaches to `b` (`detach-on-destroy` is `on`).<br>**Cmd (`C2`)**: `kill-session -t a` | `C1`: `%session-changed $1 b`, `%sessions-changed`, `%unlinked-window-close @0`, `[async] %client-detached client-1002`<br>`C2`: `%end`, `%client-session-changed client-1001 $1 b`, `%exit`<br>`C3`: `%client-session-changed client-1001 $1 b`, `%sessions-changed`, `%unlinked-window-close @0`, `[async] %client-detached client-1002` | `client-1001:b:`<br>`client-1003:b:` | `b:2` | `server-fn.c:509–525`, `server-client.c:3142–3153`, `control-notify.c:27–31,206–230`, `control.c:545–580` |
| `10 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `set -t a detach-on-destroy no-detached`; `C1` attaches to `a` with `-f no-output,no-detach-on-destroy`; `C2` attaches to `b`.<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%session-changed $1 b`, `%sessions-changed`, `%unlinked-window-close @0`<br>`C2`: `%client-session-changed client-1001 $1 b`, `%sessions-changed`, `%unlinked-window-close @0` | `client-1001:b:`<br>`client-1002:b:` | `b:2` | `server-fn.c:496–497,509–525` |
| `11 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `new -d -s c -n w2` (`c` newest); `set -t b detach-on-destroy previous`; `C1` attaches to `b`.<br>**Cmd (`C1`)**: `kill-session -t b` | `C1`: `%end`, `%session-changed $0 a`, `%sessions-changed`, `%unlinked-window-close @1` | `client-1001:a:` | `a:1`<br>`c:0` | `server-fn.c:490,498–499`, `session.c:300–319`, `sort.c:186–188,479–499` |
| `12 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `new -d -s c -n w2`; `set -t a detach-on-destroy previous`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%session-changed $2 c`, `%sessions-changed`, `%unlinked-window-close @0` | `client-1001:c:` | `b:0`<br>`c:1` | `server-fn.c:490,498–499`, `session.c:315–318` |
| `13 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `new -d -s c -n w2`; `set -t c detach-on-destroy next`; `C1` attaches to `c`.<br>**Cmd (`C1`)**: `kill-session -t c` | `C1`: `%end`, `%session-changed $0 a`, `%sessions-changed`, `%unlinked-window-close @2` | `client-1001:a:` | `a:1`<br>`b:0` | `server-fn.c:490,500–501`, `session.c:292–295` |
| `14 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `C1` attaches to `a`; `C1` runs `switchc -t b` (`C1.last_session = a`).<br>**Cmd (`C1`)**: `kill-session -t a` | `C1`: `%end`, `%sessions-changed`, `%unlinked-window-close @0` | `client-1001:b:` (`session_alive(a) == 0`) | `b:1` | `session.c:59–68,207`, `format.c:1634–1641` |
| `15 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `set -t a detach-on-destroy off`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `kill-window -t a:0` | `C1`: `%end`, `%session-changed $1 b`, `%sessions-changed`, `%unlinked-window-close @0` | `client-1001:b:` | `b:1` | `cmd-kill-window.c:88`, `server-fn.c:250–254,440–454`, `session.c:344–348` |
| `16 DERIVED` | `new -d -s a -n w0`; `neww -t a:2 -n w2`; `neww -t a:1 -n w1` (`a:[0=@0,1=@2,2=@1]/1/[2,0]`); `C1` attaches to `a`.<br>**Cmd (`C1`)**: `kill-window -t a:1` | `C1`: `%end`, `%session-window-changed $0 @1`, `%window-close @2` | `client-1001:a:` | `a:1` | `server-fn.c:250–256`, `session.c:350–360,466–477`, `control-notify.c:130–151,297–317` |
| `17 DERIVED` | `new -d -s a -n w0`; `neww -d -t a:1 -n w1`; `neww -d -t a:2 -n w2` (`a:[0=@0,1=@1,2=@2]/0/[]`); `C1` attaches to `a`.<br>**Cmd (`C1`)**: `kill-window -t a:0` | `C1`: `%end`, `%session-window-changed $0 @2`, `%window-close @0` | `client-1001:a:` | `a:1` | `session.c:350–358,436–452,466–477` |
| `18 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `C1` attaches to `a`; `C2` attaches to `b`.<br>**Cmd (`C1`)**: `unlink-window -k -t a:0` | `C1`: `%end`, `%exit`<br>`C2`: `%sessions-changed`, `%unlinked-window-close @0`, `[async] %client-detached client-1001` | `client-1002:b:` | `b:1` | `cmd-kill-window.c:75–83`, `server-fn.c:345–351,440–454`, `client.c:417–422` |
| `19 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `linkw -d -s a:0 -t b:1` (`@0` ref=2); `set -t a detach-on-destroy off`; `C1` attaches to `a`; `C2` attaches to `b`.<br>**Cmd (`C1`)**: `unlink-window -t a:0` | `C1`: `%end`, `%session-changed $1 b`, `%sessions-changed`, `%window-close @0`<br>`C2`: `%client-session-changed client-1001 $1 b`, `%sessions-changed`, `%window-close @0` | `client-1001:b:`<br>`client-1002:b:` | `b:2` | `cmd-kill-window.c:75–83`, `session.c:383–390`, `server-fn.c:345–351,440–454`, `control-notify.c:144–149` |
| `20 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `set -t a detach-on-destroy off`; `C1` attaches to `a`; `C2` attaches to `b`.<br>**Cmd (`C1`)**: `move-window -d -s a:0 -t b:1` | `C1`: `%end`, `%window-add @0`, `%session-changed $1 b`, `%sessions-changed`, `%window-close @0`<br>`C2`: `%window-add @0`, `%client-session-changed client-1001 $1 b`, `%sessions-changed`, `%window-close @0` | `client-1001:b:`<br>`client-1002:b:` | `b:2` | `cmd-move-window.c:103–119`, `server-fn.c:331,345–351,440–454`, `control-notify.c:130–176` |
| `21 DERIVED` | `new -d -s a -n w0`; `neww -t a:1 -n w1`; `killw -t a:0`; `neww -d -t a:0 -n w0b`; `neww -d -t a:2 -n w2` (`a:[0=@2,1=@1,2=@3]/1/[]`); `C1` attaches to `a`.<br>**Cmd (`C1`)**: `move-window -d -s a:1 -t a:4` | `C1`: `%end`, `%window-add @1`, `%session-window-changed $0 @2`, `%window-close @1` | `client-1001:a:` | `a:1` | `cmd-move-window.c:103–109`, `server-fn.c:331–351`, `session.c:350–360,436–452` |
| `22 DERIVED` | `new -d -s a -n w0`; `new -d -s c -n w1`; `new -d -s b -t a` (group `a=[a,b]`, `b=$2`, `@0` shared); `set -t a detach-on-destroy next`; `set -t b detach-on-destroy on`; `C1` attaches to `a`; `C2` attaches to `c`.<br>**Cmd (`C1`)**: `kill-window -t a:0` | `C1`: `%end`, `%session-changed $2 b`, `%sessions-changed`, `%window-close @0`, `%exit`<br>`C2`: `%client-session-changed client-1001 $2 b`, `%sessions-changed`, `%unlinked-window-close @0`, `%sessions-changed`, `%unlinked-window-close @0`, `[async] %client-detached client-1001` | `client-1002:c:` | `c:1` | `server-fn.c:245–254,449–452,500–525`, `session.c:207–224`, `control-notify.c:27–31,144–149` |
| `23 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `C1` attaches to `a`; `set -t a destroy-unattached on`.<br>**Cmd (`C1`)**: `switch-client -t b` | `C1`: `%end`, `%session-changed $1 b`, `%sessions-changed`, `%unlinked-window-close @0` | `client-1001:b:` (`a` destroyed -> `last_session` dead) | `b:1` | `cmd-switch-client.c:162`, `server-client.c:451–480`, `server-fn.c:530–561` |
| `24 DERIVED` | `new -d -s a -n w0`; `new -d -s g1 -n w1`; `new -d -s g2 -t g1` (group `g1=[g1,g2]`); `C1` attaches to `a`; `C2` attaches to `g1`; `set -g destroy-unattached keep-last`.<br>**Cmd (`C1`)**: `switch-client -t g1` | `C1`: `%end`, `%session-changed $1 g1`, `%sessions-changed`, `%window-close @1`<br>`C2`: `%client-session-changed client-1001 $1 g1`, `%sessions-changed`, `%window-close @1` | `client-1001:g1:a`<br>`client-1002:g1:` | `a:0`<br>`g1:2` | `server-client.c:479`, `server-fn.c:539–560`, `session.c:619–628` |
| `25 DERIVED` | Same setup as `24`, except `set -g destroy-unattached keep-group`.<br>**Cmd (`C1`)**: `switch-client -t g1` | `C1`: `%end`, `%session-changed $1 g1`, `%sessions-changed`, `%unlinked-window-close @0`, `%sessions-changed`, `%window-close @1`<br>`C2`: `%client-session-changed client-1001 $1 g1`, `%sessions-changed`, `%unlinked-window-close @0`, `%sessions-changed`, `%window-close @1` | `client-1001:g1:`<br>`client-1002:g1:` | `g1:2` | `server-client.c:479`, `server-fn.c:539–560`, `compat/tree.h:521–585,659–677` |
| `26 DERIVED` | `new -d -s a -n w0`; `C1` attaches to `a`; `set -g destroy-unattached on`.<br>**Cmd (`C1`)**: `new-session -d -s b -n w1` | `C1`: `%end`, `%unlinked-window-add @1`, `%sessions-changed` | `client-1001:a:` | `a:1`<br>`b:0` | `cmd-new-session.c:328–345`, `options.c:1359–1476` |
| `27 DERIVED` | `new -d -s a -n w0`; `new -d -s b -n w1`; `new -d -s c -n w2`; `set -t b detach-on-destroy next`; `set -t c detach-on-destroy next`; `C1` attaches to `a`; `C2` attaches to `b`.<br>**Cmd (`C1`)**: `kill-session -a -t a` | `C1`: `%end`, `%client-session-changed client-1002 $2 c`, `%sessions-changed`, `%unlinked-window-close @1`, `%client-session-changed client-1002 $0 a`, `%sessions-changed`, `%unlinked-window-close @2`<br>`C2`: `%session-changed $2 c`, `%sessions-changed`, `%unlinked-window-close @1`, `%session-changed $0 a`, `%sessions-changed`, `%unlinked-window-close @2` | `client-1001:a:`<br>`client-1002:a:` | `a:2` | `cmd-kill-session.c:87–101`, `server-fn.c:500–526`, `session.c:277–296` |

### 6.2 Start directory (Cases 28–36)

Each case starts from a fresh server (with `C1` having `c->cwd = "/client/c1"` and unattached `U` having `c->cwd = "/client/u"`), runs one command, and observes `display-message -p -t <target> '#{session_path}|#{pane_start_path}|#{pane_start_command}'` (and `show-environment` where noted).

| Case | Starting state & one command | `display-message -p '#{session_path}\|#{pane_start_path}\|#{pane_start_command}'` | `show-environment` / extra notes | Sources |
| --- | --- | --- | --- | --- |
| `28 DERIVED` | `new -d -s a -c /tmp/a`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `new-session -d -E -s b -c /no/such/dir` | Target `b:0.0`: `/no/such/dir\|/no/such/dir\|` | `showenv -t b`: `∅`. No error printed; child OS cwd/`PWD` falls back to `/home/u` (or `/`) on fork. | `cmd-new-session.c:177–180,301`, `spawn.c:290–301,392–395,468–518`, `format.c:901–909,944–954,3043–3048` |
| `29 DERIVED` | `new -d -s a -c /tmp/a`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `new-session -d -E -s b -c sub` | Target `b:0.0`: `sub\|/tmp/a/sub\|` | `showenv -t b`: `∅`. `s->cwd` keeps verbatim `sub`; `wp->cwd` joins relative `sub` onto `server_client_get_cwd(C1, a) = "/tmp/a"`. | `cmd-new-session.c:177–180,301`, `spawn.c:265–267,290–301`, `server-client.c:3082–3097` |
| `30 DERIVED` | `new -d -s a -c /tmp/a`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `new-session -d -E -s b -c ''` | Target `b:0.0`: `\|/tmp/a\|` | `showenv -t b`: `∅`. Empty `-c` yields empty `s->cwd`, while `spawn_pane` joins without trailing slash (`*cwd != '\0'` is false). | `cmd-new-session.c:177–178`, `spawn.c:295–301` |
| `31 DERIVED` | `new -d -s a -c /tmp/a`; `C1` (`cwd=/client/c1`) attaches to `a`.<br>**Cmd (`C1`)**: `new-session -d -E -s b` | Target `b:0.0`: `/tmp/a\|/tmp/a\|` | Attached `C1` skips `c->cwd` in `server_client_get_cwd` and inherits `C1->session->cwd`. | `cmd-new-session.c:180`, `spawn.c:302–303`, `server-client.c:3088–3093` |
| `32 DERIVED` | `new -d -s a -c /tmp/a`; `C1` attaches to `a`.<br>**Cmd (`U`, unattached, `cwd=/client/u`)**: `new-window -d -t a:1` | Target `a:1.0`: `/tmp/a\|/client/u\|` | Unattached `U`'s `c->cwd` precedes `a->cwd` in `server_client_get_cwd(U, a)`; `a->cwd` stays `/tmp/a`. | `cmd-new-window.c:151`, `spawn.c:265–267,302–303`, `server-client.c:3088–3091` |
| `33 DERIVED` | `new -d -s a -c /tmp/a`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `new-window -d -t a:1 -c rel` | Target `a:1.0`: `/tmp/a\|/tmp/a/rel\|` | `a->cwd` unchanged; `wp->cwd` joins `rel` to `/tmp/a`. | `cmd-new-window.c:151`, `spawn.c:290–301` |
| `34 DERIVED` | `new -d -s a -c /tmp/a -n w0`; `neww -d -t a:1 -n w1` (`a.curw = 0`); `C1` attaches to `a`.<br>**Cmd (`C1`)**: `split-window -t a:1.0 -c '#{window_index}'` | Target `a:1.1`: `/tmp/a\|/tmp/a/0\|` | `spawn_pane` passes `wl=NULL, wp=NULL` to `format_single`, so `#{window_index}` expands from `a->curw` (`0`), not target window `1`! | `cmd-split-window.c:205`, `spawn.c:292–301`, `format.c:7015–7020` |
| `35 DERIVED` | `new -d -s a -c /custom/p sleep 99`; `C1` attaches to `a` with `-c /new/s` (`a->cwd` becomes `/new/s`, pane `%0` has `cwd=/custom/p`, `argv=["sleep","99"]`).<br>**Cmd (`C1`)**: `respawn-pane -k -t a:0.0` | Target `a:0.0`: `/new/s\|/custom/p\|sleep 99` | Omitting `-c` and argv on `SPAWN_RESPAWN` preserves `wp->cwd`, `wp->argc/argv`, and `wp->shell`. | `cmd-attach-session.c:103–107`, `cmd-respawn-pane.c:65,75–81`, `spawn.c:302–305,379–405,427–433`, `cmd.c:364–389` |
| `36 DERIVED` | End state of `35` (`a->cwd = /new/s`, `C1` attached to `a`).<br>**Cmd (`C1`)**: `respawn-pane -k -t a:0.0 -c sub 'echo hi'` (single positional arg `"echo hi"`) | Target `a:0.0`: `/new/s\|/new/s/sub\|"echo hi"` | Explicit `-c` updates `wp->cwd` with relative join; single arg containing space is double-quoted by `args_escape` inside `cmd_stringify_argv`. | `cmd-respawn-pane.c:65,75–81`, `spawn.c:290–301,392–405`, `cmd.c:364–389`, `arguments.c:606–649` |

### 6.3 Start environment (Cases 37–43)

In Cases 37–43, `C1` carries client env `{DISPLAY=:9, PATH=/c1/bin}` and unattached `U` carries `{PATH=/u/bin}`; server `global_environ` starts with `{GLOBAL=g, PATH=/srv/bin}`.

| Case | Starting state & one command | `display-message -p '#{session_path}\|#{pane_start_path}\|#{pane_start_command}'` & `show-environment -t <session>` | Spawned pane child env (`environ_push`) | Sources |
| --- | --- | --- | --- | --- |
| `37 DERIVED` | `new -d -s a -c /tmp/a`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `new-session -d -E -s b -e FOO=1 -e FOO=2 -e BARE -e EMPTY= -e =NONAME` | `b:0.0`: `/tmp/a\|/tmp/a\|`<br>`showenv -t b`:<br>`=NONAME`<br>`EMPTY=`<br>`FOO=2` | Contains `FOO=2`, `EMPTY=`, `GLOBAL=g`, `PATH=/srv/bin`, `TERM=screen`, `TERM_PROGRAM=tmux`, `TERM_PROGRAM_VERSION=3.8`, `COLORTERM=truecolor`, `TMUX=<sock>,<pid>,1`, `TMUX_PANE=%1`, `SHELL=/bin/sh`, `PWD=<actual>`. Omits `=NONAME` (`*name=='\0'`) and `BARE` (no `=`). | `cmd-new-session.c:281–288`, `environ.c:153–168,216–227,253–286`, `cmd-show-environment.c:80–85,137–141` |
| `38 DERIVED` | `new -d -s a -c /tmp/a`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `new-session -d -E -s b -e TERM=dumb -e TMUX=fake` | `b:0.0`: `/tmp/a\|/tmp/a\|`<br>`showenv -t b`:<br>`TERM=dumb`<br>`TMUX=fake` | `TERM=screen` and `TMUX=<sock>,<pid>,1` (NOT `dumb`/`fake` — `environ_for_session` overwrites `s->environ`!). | `cmd-new-session.c:284–288`, `environ.c:261–283` |
| `39 DERIVED` | `new -d -s a -c /tmp/a`; `C1` (`DISPLAY=:9`, no other default `update-environment` vars) attaches to `a`.<br>**Cmd (`C1`)**: `new-session -d -s b` (no `-E`) | `b:0.0`: `/tmp/a\|/tmp/a\|`<br>`showenv -t b`:<br>`DISPLAY=:9`<br>`-KRB5CCNAME`<br>`-MSYSTEM`<br>`-SSH_AGENT_PID`<br>`-SSH_ASKPASS`<br>`-SSH_AUTH_SOCK`<br>`-SSH_CONNECTION`<br>`-WAYLAND_DISPLAY`<br>`-WINDOWID`<br>`-XAUTHORITY`<br>`-XDG_CURRENT_DESKTOP`<br>`-XDG_SESSION_DESKTOP`<br>`-XDG_SESSION_TYPE` | Receives `DISPLAY=:9`; the 12 cleared names are omitted from child even if present in `global_environ`. | `cmd-new-session.c:282–283`, `environ.c:186–212,216–227`, `options-table.c:1210–1220`, `cmd-show-environment.c:80–85` |
| `40 DERIVED` | `new -d -E -s a -c /tmp/a`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `new-window -d -t a:1 -e FOO=win -e TERM=vt100 -e TMUX=override -e TMUX_PANE=%99 -e SHELL=/bin/fake` | `a:1.0`: `/tmp/a\|/tmp/a\|`<br>`showenv -t a`: `∅` (unchanged!) | Receives `FOO=win`, `TERM=vt100`, `TMUX=override` (from `sc->environ` after `environ_for_session`), but `TMUX_PANE=%1` and `SHELL=/bin/sh` (forced afterwards). | `cmd-new-window.c:142–148,186`, `spawn.c:408–434` |
| `41 DERIVED` | `new -d -E -s a -c /tmp/a`; `C1` attaches to `a`.<br>**Cmd (`C1`)**: `split-window -d -t a:0.0 -e BAR=pane` | `a:0.1`: `/tmp/a\|/tmp/a\|`<br>`showenv -t a`: `∅` (unchanged!) | Receives `BAR=pane`; not stored on `%1`, so a later `respawn-pane -k -t a:0.1` without `-e` does not get `BAR`. | `cmd-split-window.c:196–202,319`, `spawn.c:408–410,591` |
| `42 DERIVED` | `new -d -E -s a -c /tmp/a`; `C1` (`DISPLAY=:9`) is unattached.<br>**Cmd (`C1`)**: `new-session -A -s a -e FOO=ignored -c /newdir` | `a:0.0`: `/newdir\|/tmp/a\|`<br>`showenv -t a`: `DISPLAY=:9` plus the 12 `-...` tombstones (NO `FOO`!) | Delegates to `attach-session`: updates `a->cwd` to `/newdir`, runs `environ_update`, completely ignores `-e`. | `cmd-new-session.c:122–135`, `cmd-attach-session.c:103–107,158–159` |
| `43 DERIVED` | `new -d -E -s a -c /tmp/a`; `setenv -t a -r PATH`; `C1` attaches to `a`.<br>**Cmd (variant 1, `C1`)**: `new-window -d -t a:1`<br>**Cmd (variant 2, `U` with `PATH=/u/bin`)**: `new-window -d -t a:1 -e PATH=/e/bin` | `showenv -t a`: `-PATH`.<br>Variant 1 `a:1.0`: `/tmp/a\|/tmp/a\|`<br>Variant 2 `a:1.0`: `/tmp/a\|/client/u\|` | Variant 1: cleared tombstone `-PATH` is found by `environ_find`, blocking `_PATH_DEFPATH` -> child has **no `PATH`**. Variant 2: unattached `U`'s `PATH=/u/bin` overwrites `-e PATH=/e/bin` and tombstone -> child gets `PATH=/u/bin`. | `spawn.c:418–424`, `environ.c:86–98,135–149,221–225` |

### 6.4 `resize-window` with `-a`, `-A`, attached and control clients (Cases 44–52)

Each case observes the control client notifications, `list-clients -F '#{client_name}:#{client_session}:#{client_last_session}'`, `list-sessions -F '#{session_name}:#{session_attached}'`, and `display-message -p -t a:0 '#{window_width}x#{window_height}|#{window_manual_width}x#{window_manual_height}|#{window-size}'`.

| Case | Starting state (fresh server) & one command | Control lines per client | `list-clients` / `list-sessions` | `#{window_width}x#{window_height}\|#{window_manual_width}x#{window_manual_height}\|#{window-size}` | Sources |
| --- | --- | --- | --- | --- | --- |
| `44 DERIVED` | `new -d -s a -x 80 -y 24 -n w0` (`@0`); `new -d -s b -x 80 -y 24 -n w1` (`@1`); `linkw -d -s a:0 -t b:1`; `setw -t a:0 aggressive-resize on`; `setw -t a:0 window-size manual`; `C1` attaches to `a` and runs `refresh -C 120x30`; `C2` attaches to `b` and runs `refresh -C 100x40`.<br>**Cmd (`C1`)**: `resize-window -A -t a:0` | `C1`: `%end`, `%layout-change @0 aafd,120x40,0,0,0 aafd,120x40,0,0,0 *`<br>`C2`: `%layout-change @0 aafd,120x40,0,0,0 aafd,120x40,0,0,0␠` | `client-1001:a:`, `client-1002:b:`<br>`a:1`, `b:1` | `120x40\|120x40\|manual` (`-A` ignores `aggressive-resize` and takes componentwise max) | `cmd-resize-window.c:101–112`, `resize.c:144–218,273–281,318–340`, `control-notify.c:80–106`, `window.c:1374–1385` |
| `45 DERIVED` | Same starting state as `44`.<br>**Cmd (`C1`)**: `resize-window -a -t a:0` | `C1`: `%end`, `%layout-change @0 a87d,100x30,0,0,0 a87d,100x30,0,0,0 *`<br>`C2`: `%layout-change @0 a87d,100x30,0,0,0 a87d,100x30,0,0,0␠` | `client-1001:a:`, `client-1002:b:`<br>`a:1`, `b:1` | `100x30\|100x30\|manual` (`-a` ignores `aggressive-resize` and takes componentwise min) | `cmd-resize-window.c:104–112`, `resize.c:151–218,273–281` |
| `46 DERIVED` | `new -d -s a -x 90 -y 28 -n w0` (sets local `default-size` to `90x28`); `resizew -t a:0 -x 80 -y 24`; `C1` attaches to `a` (never runs `refresh -C`).<br>**Cmd (`C1`)**: `resize-window -A -t a:0` | `C1`: `%end`, `%layout-change @0 c29d,90x28,0,0,0 c29d,90x28,0,0,0 *` | `client-1001:a:`<br>`a:1` | `90x28\|90x28\|manual` (unsized control client ignored -> `default-size` fallback) | `cmd-new-session.c:274–280`, `cmd-resize-window.c:101–112`, `resize.c:109–112,261–263,318–327` |
| `47 DERIVED` | `new -d -s a -x 80 -y 24 -n w0`; `C1` attaches to `a` and runs `refresh -C @0:60x20`.<br>**Cmd (`C1`)**: `resize-window -x 120 -y 40 -t a:0` | `C1`: `%end`, `%layout-change @0 a1dd,60x20,0,0,0 a1dd,60x20,0,0,0 *` | `client-1001:a:`<br>`a:1` | `60x20\|120x40\|manual` (stored manual `120x40`, Pass 2 caps visible to `60x20`) | `cmd-resize-window.c:71–88,109–112`, `resize.c:147–166,229–250,359–413`, `format.c:3206–3224,3408–3426` |
| `48 DERIVED` | `new -d -s a -x 80 -y 24 -n w0`; `C1` attaches to `a` and runs `refresh -C 120x40`; `C2` attaches to `a` and runs `refresh -C @0:60x20`.<br>**Cmd (`C1`)**: `resize-window -A -t a:0` | `C1`: `%end`, `%layout-change @0 a1dd,60x20,0,0,0 a1dd,60x20,0,0,0 *`<br>`C2`: `%layout-change @0 a1dd,60x20,0,0,0 a1dd,60x20,0,0,0 *` | `client-1001:a:`, `client-1002:a:`<br>`a:2` | `60x20\|60x20\|manual` (Pass 2 runs inside `default_window_size` before storing manual) | `cmd-resize-window.c:101–112`, `resize.c:190–250,318–319` |
| `49 DERIVED` | `new -d -s a -x 80 -y 24 -n w0` (`@0`); `new -d -s b -x 80 -y 24 -n w1` (`@1`); `linkw -d -s a:0 -t b:1`; `setw -t a:0 aggressive-resize on`; `C1` attaches to `a`; `C2` attaches to `b` and runs `refresh -C @0:60x20`.<br>**Cmd (`C1`)**: `resize-window -x 120 -y 40 -t a:0` | `C1`: `%end`, `%layout-change @0 aafd,120x40,0,0,0 aafd,120x40,0,0,0 *`<br>`C2`: `%layout-change @0 aafd,120x40,0,0,0 aafd,120x40,0,0,0␠` | `client-1001:a:`, `client-1002:b:`<br>`a:1`, `b:1` | `120x40\|120x40\|manual` (`recalculate_size_skip_client` skips `C2` because `aggressive-resize` is on and `@0` is not `b`'s current window) | `cmd-resize-window.c:71–88,109–112`, `resize.c:229–250,343–356` |
| `50 DERIVED` | `new -d -s a -x 80 -y 24 -n w0`; `splitw -h -t a:0`; `setw -t a:0 window-size manual`; `C1` attaches to `a` and runs `refresh -C 2x20`.<br>**Cmd (`C1`)**: `resize-window -a -t a:0` | `C1`: `%end`, `%layout-change @0 56f4,3x20,0,0{1x20,0,0,0,1x20,2,0,1} 56f4,3x20,0,0{1x20,0,0,0,1x20,2,0,1} *` | `client-1001:a:`<br>`a:1` | `3x20\|2x20\|manual` (stored manual `2x20`, layout minimum clamps visible width up to `3`) | `cmd-resize-window.c:104–112`, `resize.c:64–71`, `layout.c:533,839–850` |
| `51 DERIVED` | `new -d -s a -x 80 -y 24 -n w0`; `new -d -s b -x 80 -y 24 -n w1`; `setw -t a:0 window-size manual`; `C1` attaches to `a` with `-f no-output,ignore-size` and runs `refresh -C 120x40`; `C2` attaches to `b` (no `ignore-size`, never runs `-C`).<br>**Cmd (`C1`)**: `resize-window -A -t a:0` | `C1`: `%end`, `%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *` | `client-1001:a:`, `client-1002:b:`<br>`a:1`, `b:1` | `80x24\|80x24\|manual` (server-wide `ignore-size` scan sees `C2`, ignoring `C1` -> `default-size` fallback) | `cmd-resize-window.c:101–112`, `resize.c:95–112,318–327` |
| `52 DERIVED` | End state of `47` (`@0` has `window-size manual`, stored `manual=120x40`, visible `60x20`, `C1` has `CLIENT_WINDOWSIZECHANGED` and `@0:60x20`).<br>**Cmd (`C1`)**: `refresh-client -C @0:` | `C1`: `%end`, `%layout-change @0 aafd,120x40,0,0,0 aafd,120x40,0,0,0 *` | `client-1001:a:`<br>`a:1` | `120x40\|120x40\|manual` (clearing `@0:` lifts Pass 2 cap and restores stored `manual=120x40`) | `cmd-refresh-client.c:83–89`, `control.c:264–276`, `resize.c:147–166,229–250,412–413` |

---

## 7. Lean shape and unsettled items

### 7.1 Extensions to `Pane`, `Window`, `Session`, `Client`, and `Given`

Extend `Tmuxspec/Server/Types.lean:9–122` (keeping existing fields intact):

- **`Pane`** (`Types.lean:9–19`): add `argv : List Bytes := []` (canonical source for `startCommand` via `stringifyArgv` and preserved by `respawn-*` when no argv is supplied) and `shell : Bytes := Parse.bytes "/bin/sh"` (preserved by `respawn-*`, passed to `Env.paneEnvironment`, and fallback for `default_window_name`).
- **`Window`** (`Types.lean:21–27`): add `manualSize : Nat × Nat := (80, 24)` (initialized to creation `(sx, sy)` per `window.c:433–434`, updated only by `resize-window` so stored manual size and capped/clamped visible `layout.root.sx/sy` never alias), `latestClient : Option Nat := none` (`w->latest`), and `pendingResize : Option (Nat × Nat) := none` (`WINDOW_RESIZE` + `new_sx`/`new_sy`).
- **`Session`** (`Types.lean:34–47`): already carries `cwd`, `environment`, `attached`, `activity`, `group`, `groupPosition`, `lastWindows`; add `statusLines : Nat := 1` (cached `s->statuslines` for terminal `status_line_size`).
- **`Client`** (`Types.lean:49–73`): add `cwd : Bytes := Parse.bytes "/"` (`MSG_IDENTIFY_CWD` after server check), `attached : Bool := false` (`CLIENT_ATTACHED`, retained after `server_destroy_session` clears `session` so `server_client_lost` still fires `client-detached`), `exiting : Bool := false` (`CLIENT_EXIT`, excluding `c` from control notifications, `attachedCount`, `ignore_client_size`, and `list-clients`), `exitType : ExitType := .return`, `exitMessage : Option Bytes := none`, and `statusOff : Bool := false` (`CLIENT_STATUSOFF`).
- **`Given`** (`Types.lean:114–121`): add `home : Option Bytes`, `cfgFinished : Bool := true`, `cfgClient : Option Nat := none`, `defaultPath : Bytes := Parse.bytes "/usr/bin:/bin"`, `socketPath : Bytes`, `serverPid : Int`, `version : Bytes`, and `systemd : Bool := false`.

### 7.2 Core functions

```lean
inductive ExitType where
  | return
  | shutdown
  | detach (session : Bytes) (kill : Bool)
deriving DecidableEq, Repr

inductive WindowSizeMode where
  | largest | smallest | manual | latest
deriving DecidableEq, Repr

structure ControlEmission where
  client : Nat
  line : Bytes
deriving DecidableEq, Repr

def serverClientGetCwd (g : Given) (st : State) (c : Option Nat) (s : Option Nat) : Bytes
def resolveSpawnCwd (g : Given) (st : State) (inv : Invocation) (targetSession : Option Nat)
    (rawCflag : Option Bytes) (respawn : Bool) : Option Bytes
def buildSessionEnv (g : Given) (st : State) (inv : Invocation) (skipUpdate : Bool)
    (eFlags : List Bytes) : Env.Environment
def buildPaneEnv (g : Given) (store : Env.Store) (st : State) (inv : Invocation)
    (sid pid : Nat) (eFlags : List Bytes) (shell : Bytes) (actualCwd : Option Bytes) : Env.Environment
def detachWindowLink (st : State) (sid idx : Nat) :
    Except (List Nat) (State × List Bytes × List ControlEmission)
def chooseDestroyTarget (g : Given) (st : State) (sid : Nat) : Option Nat × Option Nat
def destroySessionStep (g : Given) (st : State) (sid : Nat) :
    State × List Bytes × List ControlEmission
def checkUnattached (g : Given) (st : State) (fuel : Nat) :
    State × List Bytes × List ControlEmission
def controlExitLine (c : Client) : Option Bytes
def ignoreClientSize (st : State) (c : Client) : Bool
def defaultWindowSize (g : Given) (st : State) (c : Option Nat) (sid : Nat)
    (wid : Option Nat) (mode : Option WindowSizeMode) : Nat × Nat
def recalculateSize (g : Given) (st : State) (wid : Nat) (now : Bool) :
    State × List Bytes × List ControlEmission
def resizeWindowCmd (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step
```

### 7.3 Five theorems worth proving

In words: (1) destroying a live session preserves `WellFormed` and `ClientsWF`, clears `lastSession` on every client that was attached to the victim, and leaves no surviving non-exiting client attached to the victim; (2) for every reassigned client, its `%session-changed` / `%client-session-changed` notification precedes `%sessions-changed` in every eligible recipient's stream, and every client with no replacement receives bare `%exit` (when `exitMessage = none`) and no post-`CLIENT_EXIT` notifications; (3) detaching the current winlink of a session with at least two links always succeeds and selects the head of `lastWindows` if nonempty and distinct from `current`, else the wrapping index predecessor; (4) `-e` on `new-window`, `split-window`, `respawn-pane`, and `respawn-window` leaves both global and every session environment untouched, whereas `new-session -e` writes every `NAME=VALUE` entry in order into the new session's environment; (5) `resize-window` sets `window-size` to `manual`, records `manualSize`, and produces a visible size within `[1, 10000]` that is at least the layout minimum and (whenever the layout minimum does not force it larger) at most every eligible non-skipped control client's per-window `@w` cap while keeping `manualSize` uncapped.

```lean
theorem destroySessionStep_wf_and_clears_last
    (g : Given) (st : State) (sid : Nat) (wf : WellFormed st) (cf : Clients.ClientsWF st) :
    let (st', _, _) := destroySessionStep g st sid
    WellFormed st' ∧ Clients.ClientsWF st' ∧
    (∀ c ∈ st'.clients, !c.exiting → c.session ≠ some sid) ∧
    (∀ i c c', st.clients[i]? = some c → st'.clients[i]? = some c' →
      c.session = some sid → c'.lastSession = none)

theorem destroySessionStep_notify_before_close
    (g : Given) (st : State) (sid r : Nat) (c : Client)
    (hc : st.clients[r]? = some c) (hctrl : c.control = true) (hlive : c.exiting = false) :
    let (st', _, out) := destroySessionStep g st sid
    let lines := (out.filter (·.client == r)).map (·.line)
    (∀ i j, lines[i]? = some (Parse.bytes "%sessions-changed") →
      (∃ line, lines[j]? = some line ∧
        ((Parse.bytes "%session-changed ").isPrefixOf line ∨
         (Parse.bytes "%client-session-changed ").isPrefixOf line)) →
      j < i) ∧
    (st'.clients[r]?.any (fun c' => c'.exiting && c'.exitMessage.isNone) →
      (st'.clients[r]?.bind controlExitLine) = some (Parse.bytes "%exit") ∧
      Parse.bytes "%sessions-changed" ∉ lines)

theorem detachWindowLink_fallback_order
    (st : State) (sid : Nat) (s : Session)
    (hs : sessionById st sid = some s) (h2 : 2 ≤ s.links.length) (hv : s.Valid) :
    ∃ st' ev out s', detachWindowLink st sid s.current = .ok (st', ev, out) ∧
      sessionById st' sid = some s' ∧
      s'.current = match s.lastWindows with
        | h :: _ => if h != s.current then h else wrappingPrevIndex s.links s.current
        | [] => wrappingPrevIndex s.links s.current

theorem spawn_e_session_env_isolation
    (g : Given) (full : Exec.Full) (inv : Invocation) (cmd : Parse.Cmd)
    (hname : Sessions.entryName cmd ∈ [Parse.bytes "new-window", Parse.bytes "split-window",
      Parse.bytes "respawn-pane", Parse.bytes "respawn-window"]) :
    ∀ res, Exec.execute params full inv cmd = .step res →
      res.full.environment.global = full.environment.global ∧
      ∀ sid, res.full.environment.sessions[sid]? = full.environment.sessions[sid]?

theorem resizeWindowCmd_manual_and_cap_bounds
    (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (wid : Nat)
    (hres : (resizeWindowCmd g st inv cmd).status = .ok) :
    ∀ w' ∈ (resizeWindowCmd g st inv cmd).state.windows, w'.id = wid →
      Sessions.optionNumber g (resizeWindowCmd g st inv cmd).state (.window wid) "window-size" = 2 ∧
      1 ≤ w'.layout.root.sx ∧ w'.layout.root.sx ≤ 10000 ∧
      1 ≤ w'.layout.root.sy ∧ w'.layout.root.sy ≤ 10000 ∧
      (∀ c ∈ (resizeWindowCmd g st inv cmd).state.clients,
        eligibleForWindowCap g (resizeWindowCmd g st inv cmd).state c w' →
        ∀ cx cy, c.windowSizes.lookup wid = some (cx, cy) →
          (w'.layout.root.sx ≤ cx ∨ w'.layout.root.sx = minTiledWidth w'.layout.root) ∧
          (w'.layout.root.sy ≤ cy ∨ w'.layout.root.sy = minTiledHeight w'.layout.root))
```

### 7.4 Unsettled

- **Non-safe `RB_FOREACH` in `server_check_unattached` (`server-fn.c:539`, `compat/tree.h:521–585,659–677`)**: `session_destroy` calls `RB_REMOVE` without `_SAFE`. When multiple unattached sessions are destroyed in one pass, `RB_NEXT` follows stale `rbe_right`/`rbe_parent` links on the removed node, which can revisit nodes (as in Case 25) or depend on exact RB tree shape after rotations. Exact fidelity on multi-removal passes requires modelling the `compat/tree.h` RB structure rather than a sorted list; otherwise multi-removal order/completeness is an explicit partial-C boundary.
- **Stale saved successor `s1` in `server_kill_window` (`server-fn.c:245,252,449–452`)**: `RB_FOREACH_SAFE` caches `s1 = RB_NEXT(s)` before destroying `s`'s session group; if group destruction also removes `s1`, the next iteration reads `s1`'s deferred-free struct and follows `s1`'s stale RB links.
- **Allocator-dependent `c->last_session` pointer reuse (`server-fn.c:513–525`, `format.c:1636–1639`, `cmd-switch-client.c:129–132`, `session.c:180–193`)**: clients not attached to a destroyed session keep its raw `struct session *` in `last_session`. Once `session_free` releases that memory, a future `session_create` allocated at the same address would pass `session_alive` in C; a pure ID-based model never reuses session identities.
- **Asynchronous disconnect and `MSG_EXITING` timing (`server-client.c:485–567,2365,2391–2448,2733–2740`)**: `detach-client` and `CLIENT_EXIT` complete across client IPC and socket close, so the exact interleaving of `%client-detached`, `server_client_lost`'s `server_check_unattached()`, and commands from other clients (plus the 10-second `exit_timer`) belongs to the event-loop / scheduler boundary.
- **Host filesystem, OS, and build-time boundaries**: `pane_current_path` (`osdep_get_cwd`, `format.c:982–994`, `osdep-linux.c:64–89`), `MSG_IDENTIFY_CWD`'s `access(data, X_OK)` (`server-client.c:2970`), `checkshell`'s `access(shell, X_OK)` (`tmux.c:104`), `find_cwd()` (`tmux.c:340–363`), `find_home()` (`tmux.c:365–384`), fork-time `chdir` fallback (`spawn.c:468–501`), and build constants (`TMUX_TERM`, `HAVE_SYSTEMD`, `_PATH_BSHELL`, `_PATH_DEFPATH`, `TMUX_VERSION`, `socket_path`, `getpid()`) are host inputs supplied via `Given`.
- **Microsecond `activity_time` ties (`server-fn.c:474`, `session.c:152–154,249–257`)**: real tmux compares `(tv_sec, tv_usec)` with strict `>`, so same-microsecond creations/attaches tie-break by ascending `strcmp` name; a monotonic logical clock never creates ties unless injected.
- **Terminal client geometry and suspended clients (`tty.c:130–161`, `status.c:113–122`, `resize.c:451–460`, `server-client.c:600–610`)**: non-control clients obtain `tty.sx/sy/xpixel/ypixel` from `TIOCGWINSZ` and subtract `status_line_size(c)`; a `CLIENT_SUSPENDED` client keeps `c->session != NULL` while not incrementing `s->attached`, so `destroy-unattached` can collect its session and pass it through `server_destroy_session` while its process is stopped.
