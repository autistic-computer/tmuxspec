# Option effects

This memo specifies the pinned tmux 3.8 source. It extends the option-tree and command rules in `docs/spec/options.md` and `docs/spec/optcmds.md`, the session, window and link rules in `docs/spec/sessions-windows.md`, and the event and control rules in `docs/spec/events-control.md`. In this memo “effective” means lookup through the owner and then its option parents. `../.ref/tmux/options.c:270–296`, `NOTICE.md:7`.

## 1. Immediate effects

### Entry, exit and hook order

- Expand the name and optional `-F` value, resolve the canonical name and item key, choose the tree, and apply the ordinary local-entry, `-o`, array and conversion rules. A path that reaches the bottom of the mutation body calls `options_push_changes(name)` exactly once, even if the effective value is unchanged, or if a keyed unset finds the array but no matching item. A missing local entry on whole or keyed unset, quiet matching/scope/already-set skips, and failed validation/conversion bypass the call. An in-place array clear and successful prefix of assignment survive a later array error. Failed string validation restores the old effective value by a local write, which can create a local override. `../.ref/tmux/cmd-set-option.c:251–382`, `../.ref/tmux/options.c:568–574,638–679,1303–1315,1478–1495`.
- With `-U` and window scope, walk the target window's panes in pane-list order before the owner unset. Remove matching local entries or keys from those panes. If the selected owner has no local entry, return success after those removals, with no push. A failure also skips the push and preserves earlier mutations. This matters for cached scrollbar style and other derived state. With a global owner the pane loop still comes from the target window. A whole built-in unset in a global tree reinstalls the row default. `../.ref/tmux/cmd-set-option.c:281–341`, `../.ref/tmux/options.c:1478–1495`.
- Ordinary `set-hook @name value` sets the string and registers a sink before the push. Registering a name twice is idempotent. Unsetting removes the option and any monitor attached to the removed entry. The registry entry persists. A plain `set-option @name` does not create a sink. The option-entry and sink registry operations are functions of stores. A registered event can run arbitrary hook commands through the queue. `../.ref/tmux/cmd-set-option.c:334–349,382`, `../.ref/tmux/hooks.c:251–278,324–333`, `../.ref/tmux/options.c:298–310,406–420`.
- `set-hook -E @name` has first precedence. It fires the named event immediately with available client, session, window/index and pane payload, without writing an option. `-B` is next. It removes or installs a monitor in the selected owner, optionally writes or appends a string and calls the push before monitor installation, and captures target/scope and the truth-test flag. Installing without an existing option entry creates an empty local string. Removing a monitor leaves the entry and its string in place. The monitor requires format evaluation, a timer and prior observations. `-R` comes after those branches. It expands the supplied name and inserts its hook commands with NOHOOKS, using the target and hook format variable. None of these three paths takes the ordinary final push. `../.ref/tmux/cmd-set-option.c:90–132,135–216,241–259`, `../.ref/tmux/hooks.c:305–352,354–443`, `../.ref/tmux/monitor.c:493–533`.
- The three set entries have CMD_AFTERHOOK. After a successful body, including a quiet skip, the queue selects the valid command target, valid current state, or client-derived target, then dispatches `after-<entry name>` before its end guard. The built-in rows are `after-set-option` and `after-set-hook`. There is no `after-set-window-option` row. Failure goes through `command-error` before the error guard. NOHOOKS and the distinction between anchored queue hooks and unanchored events follow the event memo. At dispatch, counters/time and lookup use the post-mutation entry. Setting an applicable `after-set-option` can therefore run the very hook just installed. `../.ref/tmux/cmd-set-option.c:36–77`, `../.ref/tmux/cmd-queue.c:359–416,625–655`, `../.ref/tmux/options-table.c:1956–1960,1994`, `../.ref/tmux/hooks.c:118–193,201–249`, `../.ref/tmux/options.c:456–469`, `docs/spec/events-control.md:1`.

### Name-specific branches in execution order

`options_push_changes` receives the name alone. Every branch below walks its full registry, including for a local change. Window and pane RB iteration is by ID, sessions by name (strcmp), and client/pane TAILQ iteration follows list order. The classifications in this section describe the affected state. Section 3 uses a single primary class per row. `../.ref/tmux/options.c:1359–1475`, `../.ref/tmux/window.c:79–103,204–214`, `../.ref/tmux/session.c:37–55`.

| Trigger | Action and order | State and inputs | Source |
|---|---|---|---|
| `theme`, all `dark-theme-*`, all `light-theme-*` | For each client, rebuild theme colours, invalidate an open tty, request redraw. Terminal mode copies terminal colour indices. Otherwise use reported theme or derive from tty background, override with forced light/dark, expand each selected option with NOJOBS and client defaults, and use colour 8 for absent, invalid or recursively themed values. The reported-theme path is what fires `client-light-theme` or `client-dark-theme`. | Drawing cache and tty. Automatic theme needs reported theme/background and expansion inputs. | `../.ref/tmux/options.c:1368–1376`, `../.ref/tmux/server-client.c:1274–1318,3287–3315`, `../.ref/tmux/colour.c:29–88`, `../.ref/tmux/tty.c:2305–2333` |
| `automatic-rename` | For every window with an active pane and effective value on, set its active pane's PANE_CHANGED bit. This is a dirty mark. It leaves existing marks where the option is off. Actual rename runs on the client loop as in §2. | Dirty mark is pure with an added pane flag. Later naming needs clock and potentially process/screen/format inputs. | `../.ref/tmux/options.c:1379–1385`, `../.ref/tmux/server-client.c:1933–1943`, `../.ref/tmux/names.c:54–105` |
| `cursor-colour`, `cursor-style` | For each pane, update the default cursor of its current screen from its effective pane options. | Screen cursor state. Requires the active screen object. | `../.ref/tmux/options.c:1387–1394`, `../.ref/tmux/window.c:2584–2587`, `../.ref/tmux/screen.c:204–223` |
| `fill-character` | Recompute window fill cells from the option (the inside and outside variants, in that order. Each expands with its is_inside/is_outside flags, then draws one cell and accepts the result only at width one). | Drawing cache. Requires character-width and style machinery. | `../.ref/tmux/options.c:1395–1398`, `../.ref/tmux/window-border.c:41–74` |
| `key-table` | For every client, unref its current table and take a reference to its effective session table, creating it if needed. With no session or an empty name use `root`. Refresh the chosen table's shared activity time each time. | The client selection and key table registry are pure store operations. Exact timeout behavior needs time and subsequent key input, including the prefix timeout implementation. | `../.ref/tmux/options.c:1399–1402`, `../.ref/tmux/server-client.c:228–265,1572–1592`, `../.ref/tmux/key-bindings.c:138–185` |
| `user-keys` | Rebuild each open tty's key tree from its terminfo/features and global numbered user sequences. | Terminal input decoding. Requires an open tty and its capabilities. | `../.ref/tmux/options.c:1403–1408`, `../.ref/tmux/tty-keys.c:491–552` |
| `status`, `status-interval` | For every client, stop or initialize its status timer. If attached and status enabled, run its callback immediately, marking status dirty only with no active message/prompt, then schedule the nonzero session interval. | Drawing and timers. Needs prompt/message state and a clock. | `../.ref/tmux/options.c:1409–1411`, `../.ref/tmux/status.c:36–83` |
| `status`, `status-position`, `pane-border-indicators`, `pane-border-lines`, `pane-border-status`, `pane-scrollbars`, `pane-scrollbars-timeout`, `pane-scrollbars-position`, `pane-scrollbars-style` | Increment the scene generation of every window. Timeout alone does not restart existing scrollbar timers. | Drawing cache. The geometry pass for the subset below is separate. | `../.ref/tmux/options.c:1412–1421,1437–1459`, `../.ref/tmux/screen-redraw.c:1060–1075`, `../.ref/tmux/window.c:2650–2665` |
| `monitor-silence` | For every window, initialize its alert timer if necessary, clear WINDOW_SILENCE, cancel its timer, then schedule the effective nonzero seconds. Existing winlink alert flags and the queued-alert list survive this reset. No alert fires on reset. | Window dirty bit is pure with added alert state. Timer expiry needs a clock. | `../.ref/tmux/options.c:1422–1423`, `../.ref/tmux/alerts.c:42–68,129–179` |
| `window-style`, `window-active-style`, any `@…` | Mark all panes PANE_STYLECHANGED; built-in styles also mark PANE_THEMECHANGED. The client loop calls the first mode's style callback if present, then later updates live panes supporting MODE_THEME_UPDATES when the chosen theme differs from the last. The pane process gets the light/dark response, with no bytes for unknown. | Pure dirty bits, then screen modes and pane input/tty theme data. | `../.ref/tmux/options.c:1424–1432`, `../.ref/tmux/server-client.c:1907–1917,1945–1949`, `../.ref/tmux/window.c:2794–2868` |
| `pane-colours` | Rebuild every pane's option-derived palette from its effective array. Free the default palette when empty, otherwise initialize all 256 slots to -1 and fill numbered keys 0–255. | Drawing cache and screen colour resolution. Needs the pane palette, including its independent overrides. | `../.ref/tmux/options.c:1433–1436`, `../.ref/tmux/colour.c:1293–1323` |
| `pane-border-status`, `pane-scrollbars`, `pane-scrollbars-position` | Per window, reload both cached effective scrollbar mode and position; fix visible pane geometry as below. For a `pane-scrollbars` push only, afterwards visit all panes by ID and hide auto-hide bars: cancel an initialized timer, clear hover, and clear visibility and redraw when it was set. | Geometry is a state function with mode/alternate-screen predicates. Hiding also uses drawing and timer state. | `../.ref/tmux/options.c:1437–1451`, `../.ref/tmux/layout.c:420–485`, `../.ref/tmux/window.c:1560–1565,2601–2637,2686–2696` |
| `pane-scrollbars-style` | First recompute styles for all panes, then fix pane geometry for all windows. Start from the default parsed style; expand row default and effective style without pane/client context, parse effective style, parse the default again on failure, and replace width below one and negative pad with defaults, then set the scrollbar fill glyph. Geometry consumes the stored integer width even if the style supplied percent syntax. | Geometry is pure given the parsed style, mode and alternate-screen inputs. Arbitrary formats can need external observations. | `../.ref/tmux/options.c:1452–1459`, `../.ref/tmux/style.c:256–275,296–298,513–545`, `../.ref/tmux/layout.c:451–465`, `../.ref/tmux/tmux.h:1553–1555` |
| `codepoint-widths` | Clear the width cache, reinstall built-in entries, then process the global array in key order. | Screen/text primitive. Future width calculations need the width cache and platform width behavior. | `../.ref/tmux/options.c:1460–1461`, `../.ref/tmux/utf8.c:412–436` |
| `input-buffer-size` | Replace the global input parser size limit with the current number. Later sequence accumulation marks a sequence discarded when it would need to grow past the limit. | Pane input parser. Requires incoming bytes and parser state. | `../.ref/tmux/options.c:1462–1463`, `../.ref/tmux/input.c:1284–1298,3513–3517` |
| `history-limit` | Walk all sessions in name order, each session's links by index and each linked window's panes in list order. Set the base grid's limit from that session and collect history with all=1. If history is nonempty and at or above the limit, discard the oldest max(1, hsize − limit) lines (bounded by hsize), increase the collected count and cap hscrolled. Even an unchanged limit can trim one line at equality. Shared windows are visited once per link, so an earlier visit can already discard lines even if a later session supplies the final, larger limit. | Screen data. Needs the base grid and its scrollback, even for panes showing a mode. | `../.ref/tmux/options.c:1464–1467`, `../.ref/tmux/session.c:823–847`, `../.ref/tmux/grid.c:431–474` |

Pane geometry starts from each present visible cell's `(x,y,sx,sy)` in pane order. Tiled panes on the relevant top/bottom edge lose one row if height exceeds one, and top always adds one to the pane y offset. At each top-to-bottom ancestor, the cell must be on its first or last tiled branch respectively. Tiled panes use window status and map floating-only status to off; zoomed modes can hide pane status. A floating pane does not lose this row. A scrollbar reserves columns only in always/on mode, unless the pane base screen is alternate or the active zoomed mode hides bars. Modal and auto-hide do not reserve columns. With reservation, use width at least one and padding at least zero, subtract their sum subject to PANE_MINIMUM, and for a left bar shift x by the actual columns taken. The raw cell stays unchanged. Window cache values determine mode and side, and pane style determines width/pad. `../.ref/tmux/layout.c:350–485`, `../.ref/tmux/window.c:2601–2637,2917–2962`, `../.ref/tmux/tmux.h:110–116`.

On each changed pane size, stop synchronized screen writes, append the resize (old and new dimensions) to its resize queue, store the dimensions, resize its base screen and run the first mode's resize callback if present, then fire `pane-resized` with pane/window, width/height and old width/height. Offsets are stored before this event. An offset-only change invalidates the scene without a pane resize. This branch emits no direct window-layout notification. Later PTY delivery needs the process FD, queued sizes and a 250 ms or 10 ms timer. `../.ref/tmux/layout.c:432–485`, `../.ref/tmux/window.c:1702–1741`, `../.ref/tmux/screen-write.c:1050–1067`, `../.ref/tmux/server-client.c:1933–1941,1982–2040`.

### Common tail

Every push next refreshes cached status line count and edge for all sessions, calls `recalculate_sizes()` (which refreshes those caches again), then marks every client with a nonnull session for redraw. The common sizing pass can recompute attached counts, change pane and window geometry, queue a resize, or alter the tty viewport. It can fire resize/zoom events as in §4 even when the option's name has no special branch. The redraw pass can later read title settings. Direct internal option writes bypass this push unless the caller explicitly requests one. Pure attachment counts and sizing take client dimensions and eligibility as inputs. Rendering needs terminal state. `../.ref/tmux/options.c:1468–1475`, `../.ref/tmux/status.c:85–122`, `../.ref/tmux/resize.c:425–466`, `../.ref/tmux/tty.c:975–1076`, `../.ref/tmux/cmd-resize-window.c:109–112`, `../.ref/tmux/server-fn.c:59–67`, `../.ref/tmux/server-client.c:2584–2635`.

## 2. Reads at use

The table covers named reads that affect a command, later server transition, or a listed observation of the state, including the boundary readers requested for screens, input and redraw. “Yes” applies to the relevant supported command slice. “Partial” means some of the read changes that slice. “Outside” means a path needing the read is explicitly declined. “Ignored” means the current interpreter has no option-driven transition for that read. This table marks 18 ignored, counting distinct options with that status. Hook coverage is recorded separately below. Format-time lookup of arbitrary options and the universal push tail apply independently. `Tmuxspec/Server/Coverage.lean:30–116`, `Tmuxspec/Server/FormatsScope.lean:49–103`, `../.ref/tmux/format.c:4608–4678`, `../.ref/tmux/options.c:1468–1475`.

| Option | Reader and effect | Lean today |
|---|---|---|
| `base-index` | Start automatic allocation at this session index, encoded as `-1-base`. New/spawn, link/move and break use destination scope. Renumber starts here. Explicit window indices bypass allocation. `../.ref/tmux/spawn.c:184–193`, `../.ref/tmux/server-fn.c:315–351`, `../.ref/tmux/cmd-break-pane.c:171–185`, `../.ref/tmux/session.c:733–793`, `../.ref/tmux/window.c:256–297`. | Yes. `Tmuxspec/Server/SessionsCore.lean:94–107,148–176`, `Tmuxspec/Server/SessionsSpawn.lean:113–135`, `Tmuxspec/Server/Panes.lean:805–814`. |
| `pane-base-index` | Add to pane-list order for numeric pane lookup and listing/format indices. The pane ID is independent. `../.ref/tmux/window.c:1233–1291`, `../.ref/tmux/format.c:2454–2467`, `../.ref/tmux/cmd-find.c:546–615`. | Yes. `Tmuxspec/Server/Base.lean:85–97`, `Tmuxspec/Server/FormatsScope.lean:94–99`. |
| `renumber-windows` | After removal of a surviving session's link and after link-window or move-window (source renumber unless -s), rebuild indices from base-index in old index order and repair current, mark and last links. A kill that triggers group renumber checks the option on the iterated source session and renumbers each group member with its own base-index. Leave indices unchanged if they cannot fit. `move-window -r` explicitly invokes renumber independently. `../.ref/tmux/server-fn.c:239–275`, `../.ref/tmux/cmd-move-window.c:45–55,62–81,103–119`, `../.ref/tmux/session.c:733–805`. | Yes for supported link removals/moves, with exceptional history outside. `Tmuxspec/Server/SessionsCore.lean:148–176`, `Tmuxspec/Server/Panes.lean:142–160`, `Tmuxspec/Server/Coverage.lean:68,90`. |
| `default-size` | Session fallback for spawn and resize-window -A/-a when sizing fails, and global provisional new-session dimensions. See §4. `../.ref/tmux/resize.c:283–340`, `../.ref/tmux/cmd-new-session.c:215–279`, `../.ref/tmux/spawn.c:184–203`, `../.ref/tmux/cmd-resize-window.c:101–112`. | Partial. Detached fallback and explicit size storage. Resize-window -A/-a is outside. `Tmuxspec/Server/SessionsSpawn.lean:31–50,92–102,154–163`, `Tmuxspec/Server/Panes.lean:572–593`. |
| `window-size` | Global policy at spawn. Effective window policy for recalculation, latest client activity, and manual size formats. See §4. `../.ref/tmux/resize.c:289–328,359–422`, `../.ref/tmux/spawn.c:192–203`, `../.ref/tmux/server-client.c:1373–1388`, `../.ref/tmux/format.c:3213–3229,3415–3432`. | Partial. Control sizing has modes and caps, but current competing latest and terminal clients are outside. Spawn uses session fallback directly, and set does not invoke the sizing pass. `Tmuxspec/Server/ClientsControl.lean:122–163,190–207`, `Tmuxspec/Server/SessionsSpawn.lean:92–102`, `Tmuxspec/Server/ExecStores.lean:208–216`. |
| `aggressive-resize` | Restrict existing window candidates to sessions where their current link references that window. See §4. `../.ref/tmux/resize.c:342–382`. | Partial. Control candidate filtering uses it. The set command never invokes the pass. `Tmuxspec/Server/ClientsControl.lean:139–159`, `Tmuxspec/Server/ExecStores.lean:208–216`. |
| `status` | Client height subtraction uses cached count, with suppression as in §4. New-session uses its own one-row provisional subtraction. `../.ref/tmux/status.c:85–122`, `../.ref/tmux/resize.c:189–195,442–465`, `../.ref/tmux/cmd-new-session.c:249–279`. | Outside for terminal sizing. Control has zero status height and detached spawn has no terminal deduction. `Tmuxspec/Server/ClientsControl.lean:139–159`, `Tmuxspec/Server/SessionsSpawn.lean:31–50`, `Tmuxspec/Server/Coverage.lean:70,78`. |
| `main-pane-height` | Main-horizontal and mirrored variant read requested main height against window height minus one, percentage base and bound both that available height. Invalid text uses 24 before the clamp. See shared allocation rule below. `../.ref/tmux/layout-set.c:218–261,317–359`. | Yes for supported tiled presets. `Tmuxspec/Server/Panes.lean:621–646`, `Tmuxspec/Layout/Preset.lean:1`. |
| `main-pane-width` | Main-vertical and mirrored counterpart, available width minus one, invalid fallback 80. `../.ref/tmux/layout-set.c:416–459,515–558`. | Yes in that slice. `Tmuxspec/Server/Panes.lean:621–646`. |
| `other-pane-height` | Main-horizontal variants read desired other strip height if main leaves more than the minimum. Apply shared rule below. `../.ref/tmux/layout-set.c:244–261,343–360`. | Yes in that slice. `Tmuxspec/Server/Panes.lean:621–646`. |
| `other-pane-width` | Main-vertical variants read desired other strip width if main leaves more than the minimum. `../.ref/tmux/layout-set.c:442–459,541–558`. | Yes in that slice. `Tmuxspec/Server/Panes.lean:621–646`. |
| `tiled-layout-max-columns` | For tiled preset, grow rows first, and add a column only if still short of slots and cap is zero or permits another. `../.ref/tmux/layout-set.c:625–648`. | Yes. `Tmuxspec/Server/Panes.lean:630–646`. |
| `pane-border-status` | Pane projection as in §1; layout minimum/resize/split checks and preset equalization consult edge reservation. `../.ref/tmux/layout.c:408–475,530–692,1172–1202`, `../.ref/tmux/layout-set.c:149–202`, `../.ref/tmux/window.c:2917–2951`. | Partial. Read to project ordinary tiled geometry, not stored C pane geometry and its events. `Tmuxspec/Server/Base.lean:85–97`, `Tmuxspec/Server/Panes.lean:260–272,528–549`, `Tmuxspec/Server/ExecStores.lean:208–216`. |
| `pane-border-lines` | Window/pane border selection; floating clamp uses pad 0 for none or 1 otherwise, and floating status vanishes for none. `../.ref/tmux/layout.c:773–812`, `../.ref/tmux/window.c:2896–2951`, `../.ref/tmux/cmd-split-window.c:160–171,250–257`. | Ignored by the supported geometry. Floating behavior is outside the ordinary tiled resize slice. `Tmuxspec/Server/Base.lean:85–97`, `Tmuxspec/Server/Coverage.lean:107`. |
| `pane-scrollbars` | Initialize window cache and influence layout fitting, pane dimensions and scrollbar visibility. See §1. `../.ref/tmux/window.c:438–440,2601–2648`, `../.ref/tmux/layout.c:420–475,530–692`. | Outside for effectful writes. Visibility formats also require observation in the existing modeled special case. `Tmuxspec/Server/ExecStores.lean:46–49,63–75`, `Tmuxspec/Server/FormatsVariables.lean:145–150`. |
| `pane-scrollbars-position` | Cache at creation and on push. Side determines x offset of content when columns are reserved. `../.ref/tmux/window.c:439–440`, `../.ref/tmux/layout.c:451–472`. | Outside for effectful writes. `Tmuxspec/Server/ExecStores.lean:46–49,63–75`. |
| `pane-scrollbars-style` | Set geometry cache on pane creation or push. Width and pad feed fit and size projection. `../.ref/tmux/window.c:1460–1473`, `../.ref/tmux/style.c:515–545`, `../.ref/tmux/layout.c:451–472,530–692`. | Outside for effectful writes. `Tmuxspec/Server/ExecStores.lean:46–49,63–75`. |
| `history-limit` | New pane takes target session's history limit. The runtime value is then the base grid field (also used by `history_limit` format); §1 can replace/trim it. `../.ref/tmux/spawn.c:305–315,342–351`, `../.ref/tmux/session.c:825–839`, `../.ref/tmux/format.c:1940–1954`. | Outside for writes. Full screens and their histories are unavailable. `Tmuxspec/Server/ExecStores.lean:46–49,63–75`, `Tmuxspec/Server/Types.lean:9–19`. |
| `remain-on-exit` | On exit after status becomes ready, off removes, on/key retain, and failed/failed-key retain except normal status 0. First retain stores dead time, fires `pane-died` when notified and hides cursor; removal can fire `pane-exited` and kill the now-empty window. A non-mouse/non-paste key on the exited pane removes it for key/failed-key via local reset to off. Editor pane and special split flags can set a local value directly. `../.ref/tmux/server-fn.c:354–434`, `../.ref/tmux/server-client.c:1412–1427`, `../.ref/tmux/spawn.c:773–783`, `../.ref/tmux/cmd-split-window.c:257–264`. | Ignored for exit/dead-key transitions. Split seeds the option for -k/-m. `Tmuxspec/Server/Panes.lean:275–286`, `Tmuxspec/Server/Coverage.lean:83–92,107`, `Tmuxspec/Server/Types.lean:9–19`. |
| `remain-on-exit-format` | On the first retained-exit branch, if nonempty expand against the pane and draw the dead-pane message at the bottom, scrolling as necessary. Split -m writes a local override. `../.ref/tmux/server-fn.c:393–419`, `../.ref/tmux/cmd-split-window.c:257–264`. | Ignored as a screen transition, with the split write represented. `Tmuxspec/Server/Panes.lean:275–286`, `Tmuxspec/Server/Types.lean:9–19`. |
| `detach-on-destroy` | On session destruction choose most recent alternative (off), none (on), most recent detached (no-detached), or name-sorted previous/next with wrap. If no primary and mode on/no-detached, clients flagged no-detach-on-destroy may use the most recent alternative. Clear session/last and call session setter for each affected client; with no destination set EXIT, then recalculate. `../.ref/tmux/server-fn.c:459–527`, `../.ref/tmux/session.c:275–319`. | Yes for supported client/session dispositions. `Tmuxspec/Server/Clients.lean:466–510`, `Tmuxspec/Server/Coverage.lean:49–52`. |
| `destroy-unattached` | During client-session reassignment or client loss, scan unattached sessions. On destroys; keep-last destroys only when in a group with more than one member; keep-group preserves a sole group member and can destroy ungrouped. Runs destroy-client-disposition before destroying the session. The set body does not scan for destruction. The subsequent loss of even a one-shot command client can trigger the scan. `../.ref/tmux/server-client.c:451–480,560–566`, `../.ref/tmux/server-fn.c:529–560`, `../.ref/tmux/options.c:1359–1476`. | Outside when active. The option is read to detect that branch. `Tmuxspec/Server/Clients.lean:187–205`. |
| `automatic-rename` | The client loop walks all windows. Require active pane, effective on and its PANE_CHANGED flag. If the current timestamp is within the 500000 μs throttle (difference seconds zero and microseconds at most the interval, positive remainder), schedule the remainder only when no timer is pending. Otherwise save timestamp, cancel timer, clear mark, expand format, and on byte difference pass to window name sanitation/setter, which fires `window-renamed` on accepted name, then redraw borders/status. Spawn with explicit name, explicit rename, and break with explicit name set local off. `../.ref/tmux/server-client.c:1933–1943`, `../.ref/tmux/names.c:33–105,123–138`, `../.ref/tmux/tmux.h:118–119`, `../.ref/tmux/window.c:103–119,557–569`, `../.ref/tmux/spawn.c:216–224`, `../.ref/tmux/cmd-rename-window.c:54–67`, `../.ref/tmux/cmd-break-pane.c:129–143,166–176`. | Outside for writes that can enable auto naming. Direct disables and the spawn-derived initial name are represented. `Tmuxspec/Server/ExecStores.lean:51–75`, `Tmuxspec/Server/SessionsSpawn.lean:92–111`, `Tmuxspec/Server/Sessions.lean:20–28`, `Tmuxspec/Server/Panes.lean:754–785`. |
| `automatic-rename-format` | Expand with window and active-pane defaults at the name check. No mark is set by this option's own push. Default can need the current process name. `../.ref/tmux/names.c:93–104,123–138`, `../.ref/tmux/options-table.c:1314–1320`, `../.ref/tmux/format.c:956–981`, `../.ref/tmux/options.c:1379–1385`. | Ignored for live renaming. `Tmuxspec/Server/ExecStores.lean:46–75,208–216`, `Tmuxspec/Server/SessionsSpawn.lean:92–102`. |
| `allow-rename` | Accept the pane's rename escape only when effective on, valid UTF-8 and parser accepted it. Nonempty text locally disables automatic naming and sets the window name. Empty text clears its local automatic-rename entry, then sets an empty name if effective automatic rename is off. Explicit rename-window is independent. `../.ref/tmux/input.c:2823–2855`, `../.ref/tmux/cmd-rename-window.c:52–67`. | Ignored as a pane-output transition. `Tmuxspec/Server/Types.lean:9–19`, `Tmuxspec/Server/Sessions.lean:20–28`. |
| `allow-set-title` | Gate OSC 0/2 and APC title writes. Successful changes produce pane title events. Explicit select-pane -T writes through its own branch. `../.ref/tmux/input.c:2722–2731,2792–2810`, `../.ref/tmux/cmd-select-pane.c:257–271`. | Ignored for pane output. `Tmuxspec/Server/Types.lean:9–19`, `Tmuxspec/Server/Panes.lean:435–455`. |
| `default-command` | New pane without argv uses one shell-command argument if nonempty, otherwise the login-shell path. Explicit argv and respawn take other branches. Saved argv determines start-command and can determine initial unnamed window name. `../.ref/tmux/spawn.c:379–405,426–442,534–591`, `../.ref/tmux/names.c:107–120`, `../.ref/tmux/format.c:899–909`. | Yes for supported spawn and start-command. `Tmuxspec/Server/SessionsSpawn.lean:52–57,92–102`, `Tmuxspec/Server/ExecState.lean:180–190`. |
| `default-shell` | New pane validates its shell (absolute, executable, and not tmux itself), falls back to system Bourne shell, stores it and sets child SHELL; respawn keeps prior shell. Can affect unnamed initial window name. Job and popup paths have separate reads. `../.ref/tmux/spawn.c:426–434,548–591`, `../.ref/tmux/names.c:107–120`, `../.ref/tmux/job.c:94–110`, `../.ref/tmux/tmux.c:97–125`, `../.ref/tmux/cmd-display-menu.c:627–649`. | Partial. Spawn naming/validation uses it; job execution uses supplied outcomes. `Tmuxspec/Server/SessionsSpawn.lean:63–66,92–102`, `Tmuxspec/Server/ExecState.lean:9–42`. |
| `update-environment` | Unless -E on new, attach or switch, traverse effective pattern array and client env. Copy each fnmatch hit, or put a cleared entry named by the unmatched pattern. New uses global session options and applies explicit -e afterwards. `../.ref/tmux/environ.c:186–216`, `../.ref/tmux/cmd-new-session.c:281–288`, `../.ref/tmux/cmd-attach-session.c:129–161`, `../.ref/tmux/cmd-switch-client.c:156–160`. | Yes for supported import paths. `Tmuxspec/Server/ExecState.lean:131–157`, `Tmuxspec/Server/Clients.lean:162–184,325–352`. |
| `key-table` | Default on new/attach/switch absent repeat, and input fallback/reset. Empty or sessionless is root. Changing the option resets all current clients immediately, §1. `../.ref/tmux/cmd-new-session.c:334–345`, `../.ref/tmux/cmd-attach-session.c:129–163`, `../.ref/tmux/cmd-switch-client.c:156–166`, `../.ref/tmux/server-client.c:228–265,1537–1641`. | Partial. Transfer and list-clients fields exist, direct write is outside. `Tmuxspec/Server/Clients.lean:151–156`, `Tmuxspec/Server/ClientsFormats.lean:19–22,48–61`, `Tmuxspec/Server/ExecStores.lean:46–49`. |
| `window-style` | select-pane -g reads effective pane style and prints it; select-pane -P writes both window-style and window-active-style on that pane and marks redraw/style/theme dirty. Tty uses it to resolve ordinary pane colours. `../.ref/tmux/cmd-select-pane.c:206–222`, `../.ref/tmux/tty.c:3150–3160`. | Yes for option query/set in supported branch. `Tmuxspec/Server/Panes.lean:435–448`. |
| `set-titles` | Gate title and path updates on redraw with CLIENT_ALLREDRAWFLAGS. Turning off inhibits future updates. `../.ref/tmux/server-client.c:2584–2595,2637–2654`. | Ignored for redraw/title output. `Tmuxspec/Server/Types.lean:49–73`, `Tmuxspec/Server/Coverage.lean:78`. |
| `set-titles-string` | Expand with time and client defaults, update cached title and write tty title only when different. `../.ref/tmux/server-client.c:2612–2635`. | Ignored for redraw/title output. `Tmuxspec/Server/Types.lean:49–73`. |
| `monitor-bell` | Gate enqueue eligibility and subsequent window bell checking. See alert rules below. `../.ref/tmux/alerts.c:111–125,158–179,182–218`. | Outside for alert-aware selection; no modeled alert generation. `Tmuxspec/Server/Coverage.lean:73,77,90`. |
| `monitor-activity` | Gate enqueue eligibility and subsequent window activity checking. `../.ref/tmux/alerts.c:111–125,158–179,220–254`, `../.ref/tmux/window.c:394–407`. | Outside for alert-aware selection; no modeled alert generation. `Tmuxspec/Server/Coverage.lean:73,77,90`. |
| `monitor-silence` | Interval on reset, and nonzero gate for timer-triggered enqueue and check. `../.ref/tmux/alerts.c:42–49,111–179,256–290`. | Outside on write and alert-aware selection. `Tmuxspec/Server/ExecStores.lean:46–49`, `Tmuxspec/Server/Coverage.lean:73,77,90`. |
| `bell-action` | none/any/current/other gates bell event and notification; flags are processed separately. `../.ref/tmux/alerts.c:70–88,193–217`. | Ignored as a dispatch gate. `Tmuxspec/Server/Types.lean:29–47`, `Tmuxspec/Server/Coverage.lean:73,77,90`. |
| `activity-action` | Same action gate for activity. `../.ref/tmux/alerts.c:70–88,231–253`. | Ignored as a dispatch gate. `Tmuxspec/Server/Types.lean:29–47`, `Tmuxspec/Server/Coverage.lean:73,77,90`. |
| `silence-action` | Same action gate for silence. `../.ref/tmux/alerts.c:70–88,267–289`. | Ignored as a dispatch gate. `Tmuxspec/Server/Types.lean:29–47`, `Tmuxspec/Server/Coverage.lean:73,77,90`. |
| `visual-bell` | Select tty bell, status message, or both for selected alert. `../.ref/tmux/alerts.c:208–214,292–324`. | Ignored for alert delivery. `Tmuxspec/Server/Types.lean:49–73`. |
| `visual-activity` | Same delivery choice for activity. `../.ref/tmux/alerts.c:244–250,292–324`. | Ignored for alert delivery. `Tmuxspec/Server/Types.lean:49–73`. |
| `visual-silence` | Same delivery choice for silence. `../.ref/tmux/alerts.c:280–286,292–324`. | Ignored for alert delivery. `Tmuxspec/Server/Types.lean:49–73`. |
| `wrap-search` | Copy-mode search reads effective window flag and passes it to start-position adjustment and search jump to permit wrap across grid ends. `../.ref/tmux/window-copy.c:4699–4744`. | Outside. `Tmuxspec/Server/Coverage.lean:37,91`. |
| `word-separators` | Session separators in copy mode/prompt; global session separators for word at a grid coordinate. `../.ref/tmux/window-copy.c:2164–2188,2209–2218,2345–2357,2586–2595`, `../.ref/tmux/prompt.c:150–156`, `../.ref/tmux/format.c:7090–7145`. | Outside for these screen/input consumers. `Tmuxspec/Server/Coverage.lean:35–37,91`, `Tmuxspec/Server/Formats.lean:11–22`. |
| `buffer-limit` | Before adding nonempty automatic buffer, delete oldest automatic buffers until count is below the current limit. Named buffers do not count. Lowering limit waits for the next automatic addition. `../.ref/tmux/paste.c:148–208`, `../.ref/tmux/cmd-set-buffer.c:107–134`. | Yes. `Tmuxspec/Server/ExecStores.lean:286–310`, `Tmuxspec/Server/Buffers.lean:1`. |
| `command-alias` | Parser consults the server array, splitting at the first equals and expanding the first matching alias through command parsing. Existing parsed commands are already selected. `../.ref/tmux/cmd.c:431–457`, `../.ref/tmux/cmd-parse.y:777–835`. | Yes for supported parser and queue use, with parser-environment changes guarded. `Tmuxspec/Server/Exec.lean:151–177`, `Tmuxspec/Server/ExecStores.lean:195–205`. |
| `codepoint-widths` | Cache lookup overrides character widths, including in formatting primitives such as cell padding and width measurement. Later screen writes use character widths as well. `../.ref/tmux/utf8.c:282–436,556–586,962–1006`, `../.ref/tmux/format.c:6644–6656`, `../.ref/tmux/screen-write.c:2834–2887`. | Outside for writes and non-ASCII width effects. `Tmuxspec/Server/ExecStores.lean:46–49,63–75`, `NOTICE.md:14`. |
| `lock-after-time` | Session activity cancels/initializes the lock timer and arms it for an attached session with nonzero seconds. Expiry attempts to lock that session's clients. `../.ref/tmux/session.c:229–273`. | Outside for timed locking. `Tmuxspec/Server/Types.lean:34–47`, `Tmuxspec/Server/Coverage.lean:64–66`. |
| `lock-command` | At lock-client/session/server or timer lock, skip control and suspended clients. For a nonempty command fitting the message, stop the tty, mark the client suspended and send MSG_LOCK with the command. This affects attachment eligibility on later recalculation. `../.ref/tmux/cmd-lock-server.c:64–79`, `../.ref/tmux/server-fn.c:196–217`, `../.ref/tmux/session.c:229–246`, `../.ref/tmux/resize.c:86–114,451–461`. | Outside locking. `Tmuxspec/Server/Coverage.lean:64–66`. |
| `default-client-command` | Client default callback retrieves the global command list and inserts it, except read-only client gets a rejection callback if a command is not read-only. `../.ref/tmux/server-client.c:2803–2818,2864–2875`. | Ignored as a default invocation mechanism. `Tmuxspec/Server/Types.lean:109–114`, `Tmuxspec/Server/Exec.lean:151–177`. |
| `exit-empty` | After commands and client loop, false prevents ordinary exit unless server exit was requested. Also need client/job/wait checks. `../.ref/tmux/server.c:268–309`. | Ignored as process lifetime. `Tmuxspec/Server/Coverage.lean:50`, `Tmuxspec/Server/Types.lean:81–92`. |
| `exit-unattached` | Same loop. False keeps server while sessions exist, then both choices still check for clients with session, waiting clients and jobs. `../.ref/tmux/server.c:283–309`. | Ignored as process lifetime. `Tmuxspec/Server/Coverage.lean:50`, `Tmuxspec/Server/Types.lean:81–92`. |
| `focus-events` | Session-window and active-pane selection conditionally update focus for affected windows, potentially changing pane focus and emitting pane-focus-in/out and process focus input. `../.ref/tmux/session.c:504–525`, `../.ref/tmux/window.c:695–785`. | Outside for event paths that require focus observation. `Tmuxspec/Server/Events.lean:100–107`. |
| `focus-follows-mouse` | Mouse location change over a pane can choose focus based on new target and control modes, and requests mouse tracking in tty reset. `../.ref/tmux/server-client.c:1170–1204,2291–2311`. | Outside mouse input; no runtime transition. `Tmuxspec/Server/Coverage.lean:81,91`, `Tmuxspec/Server/Types.lean:49–73`. |
| `get-clipboard` | Reads on OSC query and on terminal reply. Off ignores, buffer answers from top, request uses terminal, both also adds reply to paste buffers. `../.ref/tmux/input.c:3341–3363,3641–3664`. | Outside clipboard. `Tmuxspec/Server/Coverage.lean:63,78,94`. |
| `set-clipboard` | On allows pane OSC 52 write, which can add an automatic buffer and fire pane-set-clipboard; copy mode checks option before requesting tty clipboard output. Mode external permits tmux's writes there. `../.ref/tmux/input.c:3370–3408,3415–3450`, `../.ref/tmux/window-copy.c:6098–6119,6188–6210`. | Outside clipboard. `Tmuxspec/Server/Coverage.lean:37,63,94`. |
| `synchronize-panes` | Pane key/paste input can replicate to eligible other panes with synchronization enabled; format reports pane's own flag. `../.ref/tmux/window.c:2014–2105`, `../.ref/tmux/format.c:2663–2674`. | Partial. Format only; direct paste uses a single destination and key command is outside. `Tmuxspec/Server/FormatsVariables.lean:185`, `Tmuxspec/Server/ExecStores.lean:291–315`, `Tmuxspec/Server/Coverage.lean:91`. |
| `prefix` | Default bind/list/unbind prefix key variants and send-prefix without -2; client dispatch switches table on the matching key. `../.ref/tmux/cmd-bind-key.c:60–87`, `../.ref/tmux/cmd-unbind-key.c:49–70,91–104`, `../.ref/tmux/cmd-list-keys.c:55–104`, `../.ref/tmux/cmd-send-keys.c:220–228`, `../.ref/tmux/server-client.c:1543–1555`. | Outside key commands. `Tmuxspec/Server/Coverage.lean:26,59,91–92,114`. |
| `prefix2` | send-prefix -2 and secondary prefix recognition. `../.ref/tmux/cmd-send-keys.c:220–228`, `../.ref/tmux/server-client.c:1543–1555`. | Outside key commands. `Tmuxspec/Server/Coverage.lean:91–92`. |
| `message-limit` | Log insertion evicts oldest diagnostics to current bound; non-terminal `show-messages` reads that log. `../.ref/tmux/cmd-queue.c:539–566`, `../.ref/tmux/server.c:540–567`, `../.ref/tmux/cmd-show-messages.c:73–106`. | Outside for log listing. `Tmuxspec/Server/Coverage.lean:102`. |
| `default-terminal` | Sets child TERM through environment assembly, and selects the outgoing italic compatibility sequence for screen/screen-* in the tty renderer. `../.ref/tmux/environ.c:245–279`, `../.ref/tmux/tty.c:727–740`, `../.ref/tmux/spawn.c:407–434`. | Ignored in child environment construction. Session and global stores are represented. `Tmuxspec/Server/SessionsSpawn.lean:92–102`, `Tmuxspec/Server/ExecState.lean:126–157`. |

**Preset allocation.** On the primary axis available size is the window axis minus one. If requested main size plus PANE_MINIMUM reaches that size, main is minimum when available is at most twice minimum, otherwise available minus minimum, and other gets minimum. Otherwise invalid/zero other size gets available minus main. A valid other size also gets capped there if its remainder would undershoot main. Otherwise keep other and give main the remainder. The first tiled pane is main. The orthogonal strip distributes the other tiled panes, with floats retained via the preset's cell assembly. Mirrored variants reverse the main/other placement. `../.ref/tmux/layout-set.c:218–313,317–412,416–511,515–611`, `../.ref/tmux/arguments.c:995–1038`.

**Alert flags and action order.** Pane output can queue activity or bell and reset silence; timer expiry queues silence. Any matching monitoring gate suffices to schedule the callback; that callback checks bell, activity, silence in order, clears transient window alert bits and removes its queue reference. Before each enabled check, clear SESSION_ALERTED for the window's links' sessions. Iterate window winlinks in their link-list order. Activity and silence skip an already flagged link, bell does not. If the link is noncurrent or session unattached, set the relevant link flag and request status redraw. Then action tests compare the exact winlink with curw, fire the `alert-*` event per applicable link, and do tty notification only once per session. On visual off send BEL, on sends a status message, both do both. Control clients are excluded from this notification. Alert-only next/previous selection scans those link flags. Client attachment clears current-link alerts and checks its session's windows, so a pending window alert can also be read there. `../.ref/tmux/alerts.c:42–179,182–324`, `../.ref/tmux/input.c:1044–1060,1313–1327`, `../.ref/tmux/window.c:394–407`, `../.ref/tmux/session.c:392–451,504–525`, `../.ref/tmux/cmd-select-window.c:95–125`, `../.ref/tmux/server-client.c:451–480`.

**Hook reads.** Every hook row in §3 participates in the same later dispatch lookup. An anchored after-command or command-error dispatch uses the queue event, and lifecycle dispatch uses the corresponding event payload. Find the option in session scope with inheritance, else pane and window fallback as in `hooks_insert`; an existing empty array shadows an inherited handler. Increment count/set time, and insert each nonnull list in array key order under NOHOOKS. A process, timer, mode or terminal event needs that occurrence as input. The Lean queue supports applicable after-hooks and command-error in its supported command slice, with after-hook coverage dependent on command metadata. Lifecycle-hook installation with an array value is explicitly outside in the current interpreter, and explicit -E/-B/-R/-T is outside. Some after-hook command producers are also outside. These are hook coverage boundaries and are excluded from the table's Ignored count. `../.ref/tmux/hooks.c:118–193,201–249,293–322`, `../.ref/tmux/cmd-queue.c:359–416,625–655`, `Tmuxspec/Server/QueueCore.lean:89–152`, `Tmuxspec/Server/Queue.lean:90–110,358–373`, `Tmuxspec/Server/ExecStores.lean:60–75,175–184`, `docs/spec/events-control.md:1`.

## 3. All option rows

One primary classification per table row, in C declaration order. **I** is an immediate name-specific effect or a change to the immediate common size calculation. **R** is a later read affecting state, command execution, or hook dispatch. **T** is terminal, input UI or drawing only for this scope of model. **P** is process or screen only. **N** means no independent effect. The common push and generic option/format reads still apply to every row. Rows with multiple uses take I first, then R if a modeled store or behavior is affected, with §2 also recording explicitly requested external consumers. Scope letters reproduce the table bits: G server, S session, W window, P pane; WP allows both. Hook row scopes are taken from the macro definitions. `../.ref/tmux/options-table.c:246–278,293–2074`, `../.ref/tmux/options.c:1359–1475`, `../.ref/tmux/format.c:4608–4678`.

46 I, 128 R, 87 T, 10 P, 1 N. The inventory was generated by matching the named initializers and four hook macros in `options_table[]`, expanding the `after-` prefix, and asserting 272 distinct names. The null sentinel and the alias table are outside that inventory. `../.ref/tmux/options-table.c:246–295,1926–2075`.

| Name | Scope | Class | Source and detail |
|---|---|---|---|
| `backspace` | G | P | `../.ref/tmux/options-table.c:295` · `../.ref/tmux/input-keys.c:593`, `../.ref/tmux/spawn.c:528` |
| `buffer-limit` | G | R | `../.ref/tmux/options-table.c:302` · §2 |
| `clear-on-attach` | G | T | `../.ref/tmux/options-table.c:312` · `../.ref/tmux/tty.c:357`, `../.ref/tmux/tty.c:487` |
| `command-alias` | G | R | `../.ref/tmux/options-table.c:322` · §2 |
| `codepoint-widths` | G | I | `../.ref/tmux/options-table.c:337` · §1 |
| `copy-command` | G | P | `../.ref/tmux/options-table.c:346` · `../.ref/tmux/window-copy.c:6133` |
| `cursor-colour` | WP | I | `../.ref/tmux/options-table.c:354` · §1 |
| `cursor-style` | WP | I | `../.ref/tmux/options-table.c:362` · §1 |
| `default-client-command` | G | R | `../.ref/tmux/options-table.c:370` · §2 |
| `default-terminal` | G | R | `../.ref/tmux/options-table.c:377` · §2 |
| `editor` | G | P | `../.ref/tmux/options-table.c:384` · `../.ref/tmux/spawn.c:724`, `../.ref/tmux/tmux.c:545` |
| `escape-time` | G | T | `../.ref/tmux/options-table.c:391` · `../.ref/tmux/tty-keys.c:993` |
| `exit-empty` | G | R | `../.ref/tmux/options-table.c:401` · §2 |
| `exit-unattached` | G | R | `../.ref/tmux/options-table.c:408` · §2 |
| `extended-keys` | G | T | `../.ref/tmux/options-table.c:416` · `../.ref/tmux/input.c:1535`, `../.ref/tmux/input.c:1537` |
| `extended-keys-format` | G | T | `../.ref/tmux/options-table.c:425` · `../.ref/tmux/input-keys.c:467` |
| `focus-events` | G | R | `../.ref/tmux/options-table.c:433` · §2 |
| `get-clipboard` | G | R | `../.ref/tmux/options-table.c:440` · §2 |
| `history-file` | G | T | `../.ref/tmux/options-table.c:452` · `../.ref/tmux/prompt-history.c:41` |
| `input-buffer-size` | G | I | `../.ref/tmux/options-table.c:460` · §1 |
| `menu-style` | W | T | `../.ref/tmux/options-table.c:469` · `../.ref/tmux/menu.c:190` |
| `menu-selected-style` | W | T | `../.ref/tmux/options-table.c:478` · `../.ref/tmux/menu.c:202` |
| `menu-border-style` | W | T | `../.ref/tmux/options-table.c:487` · `../.ref/tmux/menu.c:215` |
| `menu-border-lines` | W | T | `../.ref/tmux/options-table.c:496` · `../.ref/tmux/cmd-display-menu.c:540`, `../.ref/tmux/menu.c:608` |
| `message-limit` | G | R | `../.ref/tmux/options-table.c:505` · §2 |
| `prefix-timeout` | G | T | `../.ref/tmux/options-table.c:514` · `../.ref/tmux/server-client.c:1572` |
| `prompt-history-limit` | G | T | `../.ref/tmux/options-table.c:525` · `../.ref/tmux/prompt-history.c:186` |
| `set-clipboard` | G | R | `../.ref/tmux/options-table.c:534` · §2 |
| `terminal-overrides` | G | T | `../.ref/tmux/options-table.c:544` · `../.ref/tmux/tty-term.c:457` |
| `terminal-features` | G | T | `../.ref/tmux/options-table.c:553` · `../.ref/tmux/tty-term.c:619` |
| `theme` | G | I | `../.ref/tmux/options-table.c:565` · §1 |
| `dark-theme-black` | G | I | `../.ref/tmux/options-table.c:574` · §1 |
| `dark-theme-white` | G | I | `../.ref/tmux/options-table.c:582` · §1 |
| `dark-theme-light-grey` | G | I | `../.ref/tmux/options-table.c:590` · §1 |
| `dark-theme-dark-grey` | G | I | `../.ref/tmux/options-table.c:598` · §1 |
| `dark-theme-green` | G | I | `../.ref/tmux/options-table.c:606` · §1 |
| `dark-theme-yellow` | G | I | `../.ref/tmux/options-table.c:614` · §1 |
| `dark-theme-red` | G | I | `../.ref/tmux/options-table.c:622` · §1 |
| `dark-theme-blue` | G | I | `../.ref/tmux/options-table.c:630` · §1 |
| `dark-theme-cyan` | G | I | `../.ref/tmux/options-table.c:638` · §1 |
| `dark-theme-magenta` | G | I | `../.ref/tmux/options-table.c:646` · §1 |
| `light-theme-black` | G | I | `../.ref/tmux/options-table.c:654` · §1 |
| `light-theme-white` | G | I | `../.ref/tmux/options-table.c:662` · §1 |
| `light-theme-light-grey` | G | I | `../.ref/tmux/options-table.c:670` · §1 |
| `light-theme-dark-grey` | G | I | `../.ref/tmux/options-table.c:678` · §1 |
| `light-theme-green` | G | I | `../.ref/tmux/options-table.c:686` · §1 |
| `light-theme-yellow` | G | I | `../.ref/tmux/options-table.c:694` · §1 |
| `light-theme-red` | G | I | `../.ref/tmux/options-table.c:702` · §1 |
| `light-theme-blue` | G | I | `../.ref/tmux/options-table.c:710` · §1 |
| `light-theme-cyan` | G | I | `../.ref/tmux/options-table.c:718` · §1 |
| `light-theme-magenta` | G | I | `../.ref/tmux/options-table.c:726` · §1 |
| `user-keys` | G | I | `../.ref/tmux/options-table.c:734` · §1 |
| `variation-selector-always-wide` | G | P | `../.ref/tmux/options-table.c:745` · `../.ref/tmux/screen-write.c:2877` |
| `activity-action` | S | R | `../.ref/tmux/options-table.c:754` · §2 |
| `assume-paste-time` | S | T | `../.ref/tmux/options-table.c:762` · `../.ref/tmux/server-client.c:1350` |
| `base-index` | S | R | `../.ref/tmux/options-table.c:773` · §2 |
| `bell-action` | S | R | `../.ref/tmux/options-table.c:782` · §2 |
| `default-command` | S | R | `../.ref/tmux/options-table.c:790` · §2 |
| `default-shell` | S | R | `../.ref/tmux/options-table.c:798` · §2 |
| `default-size` | S | R | `../.ref/tmux/options-table.c:805` · §2 |
| `destroy-unattached` | S | R | `../.ref/tmux/options-table.c:813` · §2 |
| `detach-on-destroy` | S | R | `../.ref/tmux/options-table.c:822` · §2 |
| `display-time` | S | T | `../.ref/tmux/options-table.c:831` · `../.ref/tmux/status.c:369` |
| `focus-follows-mouse` | S | R | `../.ref/tmux/options-table.c:841` · §2 |
| `history-limit` | S | I | `../.ref/tmux/options-table.c:848` · §1 |
| `initial-repeat-time` | S | T | `../.ref/tmux/options-table.c:860` · `../.ref/tmux/server-client.c:1404` |
| `key-table` | S | I | `../.ref/tmux/options-table.c:872` · §1 |
| `lock-after-time` | S | R | `../.ref/tmux/options-table.c:880` · §2 |
| `lock-command` | S | R | `../.ref/tmux/options-table.c:890` · §2 |
| `message-command-style` | S | T | `../.ref/tmux/options-table.c:897` · `../.ref/tmux/prompt.c:143`, `../.ref/tmux/prompt.c:145` |
| `message-format` | S | T | `../.ref/tmux/options-table.c:909` · `../.ref/tmux/prompt.c:154`, `../.ref/tmux/status.c:506` |
| `message-line` | S | T | `../.ref/tmux/options-table.c:920` · `../.ref/tmux/status.c:134` |
| `message-style` | S | T | `../.ref/tmux/options-table.c:928` · `../.ref/tmux/prompt.c:142`, `../.ref/tmux/prompt.c:144` |
| `mouse` | S | T | `../.ref/tmux/options-table.c:942` · `../.ref/tmux/server-client.c:1500`, `../.ref/tmux/server-client.c:2294` |
| `prefix` | S | R | `../.ref/tmux/options-table.c:951` · §2 |
| `prefix2` | S | R | `../.ref/tmux/options-table.c:958` · §2 |
| `renumber-windows` | S | R | `../.ref/tmux/options-table.c:965` · §2 |
| `repeat-time` | S | T | `../.ref/tmux/options-table.c:973` · `../.ref/tmux/server-client.c:1400` |
| `set-titles` | S | T | `../.ref/tmux/options-table.c:984` · `../.ref/tmux/server-client.c:2589` |
| `set-titles-string` | S | T | `../.ref/tmux/options-table.c:991` · `../.ref/tmux/server-client.c:2621` |
| `silence-action` | S | R | `../.ref/tmux/options-table.c:998` · §2 |
| `status` | S | I | `../.ref/tmux/options-table.c:1006` · §1 |
| `status-bg` | S | T | `../.ref/tmux/options-table.c:1014` · `../.ref/tmux/status.c:252` |
| `status-fg` | S | T | `../.ref/tmux/options-table.c:1022` · `../.ref/tmux/status.c:249` |
| `status-format` | S | T | `../.ref/tmux/options-table.c:1030` · `../.ref/tmux/status.c:269` |
| `status-interval` | S | I | `../.ref/tmux/options-table.c:1042` · §1 |
| `status-justify` | S | T | `../.ref/tmux/options-table.c:1052` · `` |
| `status-keys` | S | T | `../.ref/tmux/options-table.c:1060` · `../.ref/tmux/prompt.c:155`, `../.ref/tmux/tmux.c:552` |
| `status-left` | S | T | `../.ref/tmux/options-table.c:1068` · `` |
| `status-left-length` | S | T | `../.ref/tmux/options-table.c:1075` · `` |
| `status-left-style` | S | T | `../.ref/tmux/options-table.c:1084` · `` |
| `status-position` | S | I | `../.ref/tmux/options-table.c:1093` · §1 |
| `status-right` | S | T | `../.ref/tmux/options-table.c:1101` · `` |
| `status-right-length` | S | T | `../.ref/tmux/options-table.c:1111` · `` |
| `status-right-style` | S | T | `../.ref/tmux/options-table.c:1120` · `` |
| `status-style` | S | T | `../.ref/tmux/options-table.c:1129` · `../.ref/tmux/status.c:248` |
| `pane-status-current-style` | W | T | `../.ref/tmux/options-table.c:1138` · `` |
| `pane-status-style` | W | T | `../.ref/tmux/options-table.c:1147` · `` |
| `prompt-cursor-colour` | S | T | `../.ref/tmux/options-table.c:1157` · `../.ref/tmux/prompt.c:150` |
| `prompt-command-cursor-colour` | S | T | `../.ref/tmux/options-table.c:1165` · `../.ref/tmux/prompt.c:152` |
| `prompt-cursor-style` | S | T | `../.ref/tmux/options-table.c:1174` · `../.ref/tmux/prompt.c:146` |
| `prompt-command-cursor-style` | S | T | `../.ref/tmux/options-table.c:1182` · `../.ref/tmux/prompt.c:148` |
| `session-status-current-style` | W | T | `../.ref/tmux/options-table.c:1191` · `` |
| `session-status-style` | W | T | `../.ref/tmux/options-table.c:1200` · `` |
| `update-environment` | S | R | `../.ref/tmux/options-table.c:1210` · §2 |
| `visual-activity` | S | T | `../.ref/tmux/options-table.c:1222` · `../.ref/tmux/alerts.c:250` |
| `visual-bell` | S | T | `../.ref/tmux/options-table.c:1231` · `../.ref/tmux/alerts.c:214` |
| `visual-silence` | S | T | `../.ref/tmux/options-table.c:1240` · `../.ref/tmux/alerts.c:286` |
| `word-separators` | S | P | `../.ref/tmux/options-table.c:1249` · `../.ref/tmux/format.c:7113`, `../.ref/tmux/prompt.c:156` |
| `aggressive-resize` | W | I | `../.ref/tmux/options-table.c:1262` · §1 |
| `allow-passthrough` | WP | T | `../.ref/tmux/options-table.c:1272` · `../.ref/tmux/input.c:2673` |
| `allow-rename` | WP | R | `../.ref/tmux/options-table.c:1283` · §2 |
| `allow-set-title` | WP | R | `../.ref/tmux/options-table.c:1291` · §2 |
| `alternate-screen` | WP | P | `../.ref/tmux/options-table.c:1299` · `../.ref/tmux/screen-write.c:3150`, `../.ref/tmux/screen-write.c:3183` |
| `automatic-rename` | W | I | `../.ref/tmux/options-table.c:1307` · §1 |
| `automatic-rename-format` | W | R | `../.ref/tmux/options-table.c:1314` · §2 |
| `clock-mode-colour` | W | T | `../.ref/tmux/options-table.c:1322` · `../.ref/tmux/window-clock.c:240` |
| `clock-mode-style` | W | T | `../.ref/tmux/options-table.c:1330` · `../.ref/tmux/window-clock.c:243` |
| `display-panes-active-colour` | W | T | `../.ref/tmux/options-table.c:1338` · `../.ref/tmux/window-panes.c:737` |
| `display-panes-border-style` | W | T | `../.ref/tmux/options-table.c:1346` · `../.ref/tmux/window-panes.c:236` |
| `display-panes-colour` | W | T | `../.ref/tmux/options-table.c:1355` · `../.ref/tmux/window-panes.c:739` |
| `display-panes-format` | W | T | `../.ref/tmux/options-table.c:1363` · `../.ref/tmux/window-panes.c:693`, `../.ref/tmux/window-panes.c:748` |
| `display-panes-time` | W | T | `../.ref/tmux/options-table.c:1372` · `../.ref/tmux/window-panes.c:911` |
| `copy-mode-match-style` | W | T | `../.ref/tmux/options-table.c:1382` · `../.ref/tmux/window-copy.c:5436` |
| `copy-mode-current-match-style` | W | T | `../.ref/tmux/options-table.c:1391` · `../.ref/tmux/window-copy.c:5438` |
| `copy-mode-mark-style` | W | T | `../.ref/tmux/options-table.c:1400` · `../.ref/tmux/window-copy.c:5440` |
| `copy-mode-position-format` | WP | T | `../.ref/tmux/options-table.c:1409` · `../.ref/tmux/window-copy.c:5475` |
| `copy-mode-position-style` | W | T | `../.ref/tmux/options-table.c:1421` · `../.ref/tmux/window-copy.c:5434` |
| `copy-mode-selection-style` | W | T | `../.ref/tmux/options-table.c:1430` · `../.ref/tmux/window-copy.c:5936` |
| `copy-mode-current-line-number-style` | W | T | `../.ref/tmux/options-table.c:1439` · `../.ref/tmux/window-copy.c:5448` |
| `copy-mode-current-line-style` | W | T | `../.ref/tmux/options-table.c:1448` · `../.ref/tmux/window-copy.c:5291`, `../.ref/tmux/window-copy.c:5442` |
| `copy-mode-line-number-style` | W | T | `../.ref/tmux/options-table.c:1457` · `../.ref/tmux/window-copy.c:5445` |
| `copy-mode-line-numbers` | W | T | `../.ref/tmux/options-table.c:1466` · `../.ref/tmux/window-copy.c:5257`, `../.ref/tmux/window-copy.c:5375` |
| `fill-character` | W | I | `../.ref/tmux/options-table.c:1474` · §1 |
| `main-pane-height` | W | R | `../.ref/tmux/options-table.c:1481` · §2 |
| `main-pane-width` | W | R | `../.ref/tmux/options-table.c:1489` · §2 |
| `mode-keys` | W | P | `../.ref/tmux/options-table.c:1497` · `../.ref/tmux/window-copy.c:592`, `../.ref/tmux/window-copy.c:1250` |
| `mode-style` | W | T | `../.ref/tmux/options-table.c:1505` · `../.ref/tmux/window-switch.c:292` |
| `monitor-activity` | W | R | `../.ref/tmux/options-table.c:1514` · §2 |
| `monitor-bell` | W | R | `../.ref/tmux/options-table.c:1521` · §2 |
| `monitor-silence` | W | I | `../.ref/tmux/options-table.c:1528` · §1 |
| `other-pane-height` | W | R | `../.ref/tmux/options-table.c:1539` · §2 |
| `other-pane-width` | W | R | `../.ref/tmux/options-table.c:1547` · §2 |
| `pane-active-border-style` | WP | T | `../.ref/tmux/options-table.c:1555` · `../.ref/tmux/window-border.c:163`, `../.ref/tmux/cmd-split-window.c:240` |
| `pane-base-index` | W | R | `../.ref/tmux/options-table.c:1567` · §2 |
| `pane-border-format` | WP | T | `../.ref/tmux/options-table.c:1576` · `../.ref/tmux/window-border.c:202` |
| `pane-border-indicators` | W | I | `../.ref/tmux/options-table.c:1594` · §1 |
| `pane-border-lines` | WP | I | `../.ref/tmux/options-table.c:1603` · §1 |
| `pane-border-status` | WP | I | `../.ref/tmux/options-table.c:1612` · §1 |
| `pane-border-style` | WP | T | `../.ref/tmux/options-table.c:1620` · `../.ref/tmux/window-border.c:167`, `../.ref/tmux/screen-redraw.c:1145` |
| `pane-colours` | WP | I | `../.ref/tmux/options-table.c:1629` · §1 |
| `pane-scrollbars` | W | I | `../.ref/tmux/options-table.c:1637` · §1 |
| `pane-scrollbars-timeout` | W | I | `../.ref/tmux/options-table.c:1645` · §1 |
| `pane-scrollbars-style` | WP | I | `../.ref/tmux/options-table.c:1655` · §1 |
| `pane-scrollbars-position` | W | I | `../.ref/tmux/options-table.c:1664` · §1 |
| `popup-style` | W | T | `../.ref/tmux/options-table.c:1672` · `../.ref/tmux/popup.c:112`, `../.ref/tmux/popup.c:629` |
| `popup-border-style` | W | T | `../.ref/tmux/options-table.c:1681` · `../.ref/tmux/popup.c:124`, `../.ref/tmux/popup.c:613` |
| `popup-border-lines` | W | T | `../.ref/tmux/options-table.c:1690` · `../.ref/tmux/popup.c:578`, `../.ref/tmux/cmd-display-menu.c:661` |
| `remain-on-exit` | WP | R | `../.ref/tmux/options-table.c:1699` · §2 |
| `remain-on-exit-format` | WP | P | `../.ref/tmux/options-table.c:1710` · `../.ref/tmux/cmd-split-window.c:260`, `../.ref/tmux/server-fn.c:403` |
| `scroll-on-clear` | WP | P | `../.ref/tmux/options-table.c:1723` · `../.ref/tmux/screen-write.c:1941`, `../.ref/tmux/screen-write.c:2093` |
| `switch-mode-match-style` | WP | T | `../.ref/tmux/options-table.c:1731` · `../.ref/tmux/window-switch.c:291` |
| `synchronize-panes` | WP | R | `../.ref/tmux/options-table.c:1740` · §2 |
| `tiled-layout-max-columns` | W | R | `../.ref/tmux/options-table.c:1747` · §2 |
| `tree-mode-border-style` | W | T | `../.ref/tmux/options-table.c:1757` · `../.ref/tmux/window-client.c:295`, `../.ref/tmux/window-client.c:349` |
| `tree-mode-preview-format` | WP | T | `../.ref/tmux/options-table.c:1766` · `../.ref/tmux/window-tree.c:636`, `../.ref/tmux/window-tree.c:785` |
| `tree-mode-preview-style` | W | T | `../.ref/tmux/options-table.c:1775` · `../.ref/tmux/window-tree.c:621`, `../.ref/tmux/window-tree.c:770` |
| `tree-mode-selection-style` | W | T | `../.ref/tmux/options-table.c:1788` · `../.ref/tmux/mode-tree.c:849` |
| `window-active-style` | WP | I | `../.ref/tmux/options-table.c:1797` · §1 |
| `window-pane-current-status-format` | W | T | `../.ref/tmux/options-table.c:1806` · `` |
| `window-pane-status-format` | W | T | `../.ref/tmux/options-table.c:1813` · `` |
| `window-size` | W | I | `../.ref/tmux/options-table.c:1821` · §1 |
| `window-style` | WP | I | `../.ref/tmux/options-table.c:1833` · §1 |
| `window-status-activity-style` | W | T | `../.ref/tmux/options-table.c:1842` · `` |
| `window-status-bell-style` | W | T | `../.ref/tmux/options-table.c:1851` · `` |
| `window-status-current-format` | W | T | `../.ref/tmux/options-table.c:1860` · `` |
| `window-status-current-style` | W | T | `../.ref/tmux/options-table.c:1867` · `` |
| `window-status-format` | W | T | `../.ref/tmux/options-table.c:1876` · `` |
| `window-status-last-style` | W | T | `../.ref/tmux/options-table.c:1884` · `` |
| `window-status-separator` | W | T | `../.ref/tmux/options-table.c:1893` · `` |
| `window-status-style` | W | T | `../.ref/tmux/options-table.c:1900` · `` |
| `wrap-search` | W | P | `../.ref/tmux/options-table.c:1910` · `../.ref/tmux/window-copy.c:4709` |
| `xterm-keys` | W | N | `../.ref/tmux/options-table.c:1918` · `` |
| `after-bind-key` | S | R | `../.ref/tmux/options-table.c:1927` · §2 hook reads |
| `after-capture-pane` | S | R | `../.ref/tmux/options-table.c:1928` · §2 hook reads |
| `after-copy-mode` | S | R | `../.ref/tmux/options-table.c:1929` · §2 hook reads |
| `after-display-message` | S | R | `../.ref/tmux/options-table.c:1930` · §2 hook reads |
| `after-display-panes` | S | R | `../.ref/tmux/options-table.c:1931` · §2 hook reads |
| `after-kill-pane` | S | R | `../.ref/tmux/options-table.c:1932` · §2 hook reads |
| `after-list-buffers` | S | R | `../.ref/tmux/options-table.c:1933` · §2 hook reads |
| `after-list-clients` | S | R | `../.ref/tmux/options-table.c:1934` · §2 hook reads |
| `after-list-keys` | S | R | `../.ref/tmux/options-table.c:1935` · §2 hook reads |
| `after-list-panes` | S | R | `../.ref/tmux/options-table.c:1936` · §2 hook reads |
| `after-list-sessions` | S | R | `../.ref/tmux/options-table.c:1937` · §2 hook reads |
| `after-list-windows` | S | R | `../.ref/tmux/options-table.c:1938` · §2 hook reads |
| `after-load-buffer` | S | R | `../.ref/tmux/options-table.c:1939` · §2 hook reads |
| `after-lock-server` | S | R | `../.ref/tmux/options-table.c:1940` · §2 hook reads |
| `after-new-session` | S | R | `../.ref/tmux/options-table.c:1941` · §2 hook reads |
| `after-new-window` | S | R | `../.ref/tmux/options-table.c:1942` · §2 hook reads |
| `after-paste-buffer` | S | R | `../.ref/tmux/options-table.c:1943` · §2 hook reads |
| `after-pipe-pane` | S | R | `../.ref/tmux/options-table.c:1944` · §2 hook reads |
| `after-refresh-client` | S | R | `../.ref/tmux/options-table.c:1945` · §2 hook reads |
| `after-rename-session` | S | R | `../.ref/tmux/options-table.c:1946` · §2 hook reads |
| `after-rename-window` | S | R | `../.ref/tmux/options-table.c:1947` · §2 hook reads |
| `after-resize-pane` | S | R | `../.ref/tmux/options-table.c:1948` · §2 hook reads |
| `after-resize-window` | S | R | `../.ref/tmux/options-table.c:1949` · §2 hook reads |
| `after-save-buffer` | S | R | `../.ref/tmux/options-table.c:1950` · §2 hook reads |
| `after-select-layout` | S | R | `../.ref/tmux/options-table.c:1951` · §2 hook reads |
| `after-select-pane` | S | R | `../.ref/tmux/options-table.c:1952` · §2 hook reads |
| `after-select-window` | S | R | `../.ref/tmux/options-table.c:1953` · §2 hook reads |
| `after-send-keys` | S | R | `../.ref/tmux/options-table.c:1954` · §2 hook reads |
| `after-set-buffer` | S | R | `../.ref/tmux/options-table.c:1955` · §2 hook reads |
| `after-set-environment` | S | R | `../.ref/tmux/options-table.c:1956` · §2 hook reads |
| `after-set-hook` | S | R | `../.ref/tmux/options-table.c:1957` · §2 hook reads |
| `after-set-option` | S | R | `../.ref/tmux/options-table.c:1958` · §2 hook reads |
| `after-show-environment` | S | R | `../.ref/tmux/options-table.c:1959` · §2 hook reads |
| `after-show-messages` | S | R | `../.ref/tmux/options-table.c:1960` · §2 hook reads |
| `after-show-options` | S | R | `../.ref/tmux/options-table.c:1961` · §2 hook reads |
| `after-split-window` | S | R | `../.ref/tmux/options-table.c:1962` · §2 hook reads |
| `after-swap-window` | S | R | `../.ref/tmux/options-table.c:1963` · §2 hook reads |
| `after-unbind-key` | S | R | `../.ref/tmux/options-table.c:1964` · §2 hook reads |
| `alert-activity` | S | R | `../.ref/tmux/options-table.c:1965` · §2 hook reads |
| `alert-bell` | S | R | `../.ref/tmux/options-table.c:1967` · §2 hook reads |
| `alert-silence` | S | R | `../.ref/tmux/options-table.c:1969` · §2 hook reads |
| `client-active` | S | R | `../.ref/tmux/options-table.c:1971` · §2 hook reads |
| `client-attached` | S | R | `../.ref/tmux/options-table.c:1974` · §2 hook reads |
| `client-created` | S | R | `../.ref/tmux/options-table.c:1976` · §2 hook reads |
| `client-closed` | S | R | `../.ref/tmux/options-table.c:1978` · §2 hook reads |
| `client-detached` | S | R | `../.ref/tmux/options-table.c:1980` · §2 hook reads |
| `client-focus-in` | S | R | `../.ref/tmux/options-table.c:1982` · §2 hook reads |
| `client-focus-out` | S | R | `../.ref/tmux/options-table.c:1984` · §2 hook reads |
| `client-resized` | S | R | `../.ref/tmux/options-table.c:1986` · §2 hook reads |
| `client-session-changed` | S | R | `../.ref/tmux/options-table.c:1988` · §2 hook reads |
| `client-light-theme` | S | R | `../.ref/tmux/options-table.c:1990` · §2 hook reads |
| `client-dark-theme` | S | R | `../.ref/tmux/options-table.c:1992` · §2 hook reads |
| `command-error` | S | R | `../.ref/tmux/options-table.c:1994` · §2 hook reads |
| `marked-pane-changed` | S | R | `../.ref/tmux/options-table.c:1996` · §2 hook reads |
| `pane-activity` | WP | R | `../.ref/tmux/options-table.c:1998` · §2 hook reads |
| `pane-bell` | WP | R | `../.ref/tmux/options-table.c:2000` · §2 hook reads |
| `pane-command-finished` | WP | R | `../.ref/tmux/options-table.c:2002` · §2 hook reads |
| `pane-command-started` | WP | R | `../.ref/tmux/options-table.c:2004` · §2 hook reads |
| `pane-created` | WP | R | `../.ref/tmux/options-table.c:2006` · §2 hook reads |
| `pane-died` | WP | R | `../.ref/tmux/options-table.c:2008` · §2 hook reads |
| `pane-exited` | WP | R | `../.ref/tmux/options-table.c:2011` · §2 hook reads |
| `pane-focus-in` | WP | R | `../.ref/tmux/options-table.c:2013` · §2 hook reads |
| `pane-focus-out` | WP | R | `../.ref/tmux/options-table.c:2016` · §2 hook reads |
| `pane-mode-changed` | WP | R | `../.ref/tmux/options-table.c:2019` · §2 hook reads |
| `pane-mode-entered` | WP | R | `../.ref/tmux/options-table.c:2021` · §2 hook reads |
| `pane-mode-exited` | WP | R | `../.ref/tmux/options-table.c:2023` · §2 hook reads |
| `pane-moved` | WP | R | `../.ref/tmux/options-table.c:2025` · §2 hook reads |
| `pane-prompt-closed` | WP | R | `../.ref/tmux/options-table.c:2027` · §2 hook reads |
| `pane-prompt-opened` | WP | R | `../.ref/tmux/options-table.c:2029` · §2 hook reads |
| `pane-resized` | WP | R | `../.ref/tmux/options-table.c:2031` · §2 hook reads |
| `pane-set-clipboard` | WP | R | `../.ref/tmux/options-table.c:2033` · §2 hook reads |
| `pane-shell-prompt` | WP | R | `../.ref/tmux/options-table.c:2036` · §2 hook reads |
| `pane-title-changed` | WP | R | `../.ref/tmux/options-table.c:2038` · §2 hook reads |
| `session-closed` | S | R | `../.ref/tmux/options-table.c:2040` · §2 hook reads |
| `session-created` | S | R | `../.ref/tmux/options-table.c:2042` · §2 hook reads |
| `session-added-to-group` | S | R | `../.ref/tmux/options-table.c:2044` · §2 hook reads |
| `session-renamed` | S | R | `../.ref/tmux/options-table.c:2046` · §2 hook reads |
| `session-removed-from-group` | S | R | `../.ref/tmux/options-table.c:2048` · §2 hook reads |
| `session-window-changed` | S | R | `../.ref/tmux/options-table.c:2050` · §2 hook reads |
| `window-created` | W | R | `../.ref/tmux/options-table.c:2052` · §2 hook reads |
| `window-closed` | W | R | `../.ref/tmux/options-table.c:2054` · §2 hook reads |
| `window-layout-changed` | W | R | `../.ref/tmux/options-table.c:2056` · §2 hook reads |
| `window-linked` | S | R | `../.ref/tmux/options-table.c:2058` · §2 hook reads |
| `window-pane-changed` | W | R | `../.ref/tmux/options-table.c:2060` · §2 hook reads |
| `window-renamed` | W | R | `../.ref/tmux/options-table.c:2062` · §2 hook reads |
| `window-resized` | W | R | `../.ref/tmux/options-table.c:2064` · §2 hook reads |
| `window-unzoomed` | W | R | `../.ref/tmux/options-table.c:2067` · §2 hook reads |
| `window-zoomed` | W | R | `../.ref/tmux/options-table.c:2069` · §2 hook reads |
| `window-unlinked` | S | R | `../.ref/tmux/options-table.c:2071` · §2 hook reads |


## 4. Window sizing procedure

1. **Recalculate all.** In session name order clear `attached` and refresh status count and edge. In client order increment the linked session's count for clients without DEAD/SUSPENDED/EXIT, independent of size eligibility. For each size-eligible client set STATUSOFF when tty height is at most its session's status line count, or for control; otherwise clear it. Status size is zero for control or STATUSOFF, global count for a sessionless client, otherwise the session's cached count. Then visit windows by ID. `../.ref/tmux/resize.c:425–466`, `../.ref/tmux/tmux.h:2318–2328`, `../.ref/tmux/status.c:85–122`.
2. **Eligibility.** Reject sessionless clients and DEAD/SUSPENDED/EXIT. Reject an ignore-size client if *any* attached client anywhere without those flags lacks ignore-size. The search does not test whether that competing client is a control client with dimensions or whether it links the window. Afterwards reject a control client that has neither SIZECHANGED nor WINDOWSIZECHANGED. The supplied creating client, when preserved by step 5, bypasses both this predicate and the normal caller filter in both passes. `../.ref/tmux/resize.c:86–114,169–177,229–239`.
3. **Window-pass filter.** Skip windows without an active pane. Read effective window `window-size` and `aggressive-resize`. Require the candidate's session to have a current link. With aggressive on, the current link's *window* must equal this window. With aggressive off, membership anywhere in the session suffices. For latest only, independently count eligible clients with the window linked, saturating at two, before this filter. If two or more, the first pass may accept only the pointer `w->latest`, even if this leaves no candidate. With one, behave like smallest. Latest is initialized from the spawn client, set on client session attachment, and updated on activity with a latest-policy recalculation where the pointer changes. Break-pane initializes it from its target client for the newly created window. Select-window and new-window -S selecting an existing window assign it when the invoking client is attached. `../.ref/tmux/resize.c:116–187,342–382`, `../.ref/tmux/spawn.c:192–203`, `../.ref/tmux/cmd-break-pane.c:159–166`, `../.ref/tmux/cmd-new-window.c:116–126`, `../.ref/tmux/cmd-select-window.c:143–147`, `../.ref/tmux/server-client.c:451–468,1371–1388`.
4. **Dimension selection.** Initialize dimensions to (0,0) for largest, saved manual dimensions for manual with a window, and (UINT_MAX,UINT_MAX) otherwise. Initialize pixel pair to zero. Manual skips the first pass. For each admitted client in order use its per-window size when both dimensions are nonzero, else use tty width and unsigned tty height minus status size. Take maxima for largest and minima otherwise, independently per coordinate. Replace the pixel pair only when both client pixel dimensions strictly exceed the current pair. Then for a supplied window iterate eligible filtered clients again, without the latest-pointer restriction. For a client with WINDOWSIZECHANGED and a size entry, cap each dimension independently by its nonzero special value. This also caps manual size. Success is a nonnull window for manual, both dimensions nonzero for largest, both different from UINT_MAX otherwise. `../.ref/tmux/resize.c:131–270`.
5. **New-window / explicit largest or smallest size.** `default_window_size` uses the *global window* policy when type is unspecified. If latest and the supplied client is eligible, immediately take its tty dimensions less status and its pixel pair, then clamp. Otherwise discard a supplied control client and run the two-pass algorithm, using membership if a window is supplied or session identity if no window. If unsuccessful parse the target session's `default-size` via `sscanf("%ux%u")`, requiring two conversions (suffix can remain), else use 80×24. Clamp each axis to [1,10000]. Normal `spawn_window` passes no window; a detached `new-session` supplies no creating client and its new session has no clients. `new-session` synthesizes a local `default-size` only when either explicit dimension flag is present. Each explicit dimension is 1..USHRT_MAX or `-` (client tty axis or 80/24). Missing axes come from its provisional size: attached non-control uses tty size with one row subtracted for any enabled global status and positive tty height; other cases scan global `default-size` or use 80/24, with explicit overrides and zero raised to one. The provisional pair is not passed to the spawn routine as a window size. `../.ref/tmux/resize.c:272–340`, `../.ref/tmux/spawn.c:184–203`, `../.ref/tmux/cmd-new-session.c:215–305`, `../.ref/tmux/tmux.h:110–116`.
6. **Schedule/apply an existing window.** With now=0, compare only raw requested cells to pending dimensions if pending, else current size. Pixel changes alone do not trigger a resize. On failure or equal dimensions, only update the tty viewport and leave any older pending resize intact. With a successful calculation, now=1 or manual applies immediately; otherwise write pending cell/pixel sizes, set WINDOW_RESIZE, and update the viewport. A pending size applies at the start of the client loop before redraw, only when some link to the window is its session's current link and that session has nonzero attached count. Command queues drain first, so another command in that drain can still see the old window dimensions. `../.ref/tmux/resize.c:359–423`, `../.ref/tmux/server.c:268–283`, `../.ref/tmux/server-client.c:1896–1905,1952–1970`, `../.ref/tmux/tty.c:1019–1054`.
7. **Apply.** Clamp axes, record old window dimensions, unzoom with notifications if zoomed, resize the layout, raise requested axes to the fitted root where necessary, store dimensions and pixels (zero pixel value means default, -1 retains previous), restore zoom if its pane survives, update viewport of each current-window client (only terminal clients perform viewport calculation), redraw, emit `window-layout-changed` then `window-resized` with old and final dimensions, and clear WINDOW_RESIZE. A successful forced resize emits that pair even when final dimensions equal old ones. Unzoom restores saved layout and fixes panes before `window-unzoomed` then `window-layout-changed`; rezoom can select a pane and fires `window-zoomed` then `window-layout-changed`. Pane-size events occur at the actual geometry updates. Layout shrink checks use window border status and, for every tiled leaf, the active pane’s style width/pad when the window caches always-on scrollbars. Horizontal/vertical availability sums along same-axis children and takes the minimum over tiled branches across the other axis. Fit clamps floating cells with a border-dependent pad and fixes offsets/panes, so a control cap constrains the request and can be smaller than the fitted layout. `../.ref/tmux/resize.c:25–83`, `../.ref/tmux/window.c:573–594,755–785,970–1077`, `../.ref/tmux/layout.c:510–564,566–692,770–870`, `../.ref/tmux/tty.c:1037–1076`.
8. **Control inputs.** `refresh-client -C` needs a control target. It tries `@%u:%ux%u` first, validates both axes [1,10000], creates/updates the override keyed by numeric window ID without testing membership/existence, sets WINDOWSIZECHANGED, and forces a full pass. If that scan fails and `@%u:` gives one conversion, remove that key, preserve WINDOWSIZECHANGED, and force a full pass. The fallback scan accepts even a missing literal colon or failed size tail once the ID converted. Otherwise parse `%u,%u` or `%ux%u`, validate, update tty cell size with zero pixel arguments, set SIZECHANGED, and force a full pass. Nonmatching syntax and out-of-range values error. Neither clear nor set directly emits `client-resized` in this branch. `../.ref/tmux/cmd-refresh-client.c:62–105,242–272`, `../.ref/tmux/control.c:223–276`, `../.ref/tmux/resize.c:432–466`, `../.ref/tmux/tty.c:163–170`.
9. **Manual baseline.** `window_create` initializes saved manual dimensions to its starting size. `resize-window` starts with current dimensions, applies explicit axes and first direction in L/R/U/D precedence, or replaces both from default-window-size with explicit largest/smallest for `-A`/`-a` (largest first). Then it writes local manual policy and the **requested** manual pair, and forces recalculation. A plain option write to manual reuses the saved pair and the common pass, rather than copying current dimensions into it. `../.ref/tmux/window.c:421–440`, `../.ref/tmux/cmd-resize-window.c:58–112`, `../.ref/tmux/resize.c:144–150,224–260,384–422`.

Ordinary recalculation also follows window selection, selection of an existing window by new-window -S, layout selection, link/move/swap, pane join/move, unlink/kill, client session assignment/loss, terminal resize and lock. These callers share the window policy, aggressive filter and status logic. `../.ref/tmux/cmd-select-window.c:143–147`, `../.ref/tmux/cmd-new-window.c:116–126`, `../.ref/tmux/cmd-select-layout.c:143–147`, `../.ref/tmux/cmd-move-window.c:72–81,103–119`, `../.ref/tmux/cmd-swap-window.c:89–95`, `../.ref/tmux/cmd-join-pane.c:515–523`, `../.ref/tmux/cmd-kill-window.c:75–89`, `../.ref/tmux/server-fn.c:221–263,513–527`, `../.ref/tmux/server-client.c:451–480,560–566,2710–2759`, `../.ref/tmux/cmd-lock-server.c:70–76`, `../.ref/tmux/session.c:231–244`.

## 5. Derived listing cases

Each row independently begins with **B** on a fresh isolated socket, with no configuration or attached client: `new-session -d -s main -x 80 -y 24 -n root 'exec sleep 86400'`. Assume successful process creation, no process output or exit in the observation interval, and no unrelated input/events. Explicit names pin automatic-rename off on those windows. ID allocation starts at zero. Advance between command requests, except where a case explicitly places actions in one queue drain. Control rows use a persistent control channel and await command completion. The expected bytes below are the ordinary listing lines, in order, one LF per listed line. A break between code spans in a cell marks the next line. Control framing/notifications are separate. `../.ref/tmux/cmd-new-session.c:215–305`, `../.ref/tmux/spawn.c:184–235,534–591`, `../.ref/tmux/window.c:64–72,416–420,438–449,1445–1459`, `../.ref/tmux/server.c:268–283`, `../.ref/tmux/cmd-queue.c:332–356,625–655`, `docs/spec/events-control.md:1`.

Named fixture extensions used below:

- **H** = B then `split-window -dh -t %0 'exec sleep 86400'`. **V** = B then `split-window -dv -t %0 'exec sleep 86400'`. **Three** = H then `split-window -dv -t %1 'exec sleep 86400'`. Default splits use the raw-axis split and retain old active pane with -d. `../.ref/tmux/cmd-split-window.c:148–217,334–352,399–424`, `../.ref/tmux/layout.c:1338–1363`, `../.ref/tmux/spawn.c:592–612`.
- **W** = B then `new-window -d -t main:3 -n spare 'exec sleep 86400'`. **Gaps** = W then `new-window -d -t main:7 -n far 'exec sleep 86400'`. **Peer** = B then `new-session -d -s peer -x 80 -y 24 -n peer 'exec sleep 86400'`. `../.ref/tmux/cmd-new-window.c:128–171`, `../.ref/tmux/cmd-new-session.c:272–305`, `../.ref/tmux/spawn.c:161–235`.
- **C** = B then start a persistent control client with `attach-session -t main`, and send `refresh-client -C 100x40` on it. **D** = C then attach another persistent control client to main the same way and send `refresh-client -C 70x50` on the second. On D, issue set/list commands from that second control channel. `../.ref/tmux/cmd-attach-session.c:121–173`, `../.ref/tmux/cmd-refresh-client.c:62–105,269–272`, `../.ref/tmux/server-client.c:451–480`, `../.ref/tmux/resize.c:116–187,189–215`.

Listing names stand for the following exact commands and format sources:

| Name | Command | Source |
|---|---|---|
| P | `list-panes -t main:0 -O index -F '#{pane_id}:#{pane_index}:#{pane_width}x#{pane_height}:#{pane_left},#{pane_top}'` | `../.ref/tmux/cmd-list-panes.c:143–163`, `../.ref/tmux/sort.c:224–227,562–582`, `../.ref/tmux/format.c:2438–2467,2520–2526,2688–2694,2782–2788` |
| A | `list-panes -t main:0 -O index -F '#{pane_id}:#{pane_active}'` | `../.ref/tmux/cmd-list-panes.c:143–163`, `../.ref/tmux/sort.c:224–227`, `../.ref/tmux/format.c:2210–2217` |
| T | `list-panes -t main:0 -O index -F '#{pane_id}:#{pane_title}'` | `../.ref/tmux/cmd-list-panes.c:143–163`, `../.ref/tmux/format.c:2677–2685` |
| W(main), W(peer) | `list-windows -t main -O index -F '#{window_index}:#{window_name}:#{window_width}x#{window_height}'` (substitute `peer` as indicated) | `../.ref/tmux/cmd-list-windows.c:73–110`, `../.ref/tmux/sort.c:263–266,612–632`, `../.ref/tmux/format.c:3206–3210,3237–3243,3329–3335,3408–3414` |
| H(main), H(peer) | `list-panes -t main:0 -O index -F '#{pane_id}:#{history_limit}:#{history_size}'` (substitute `peer:0` as indicated) | `../.ref/tmux/cmd-list-panes.c:143–163`, `../.ref/tmux/format.c:1940–1954` |
| Buf | `list-buffers -O name -F '#{buffer_name}:#{buffer_size}'` | `../.ref/tmux/cmd-list-buffers.c:58–83`, `../.ref/tmux/sort.c:64–102,429–448`, `../.ref/tmux/format.c:1495–1501,1528–1534` |
| Key | `list-clients -t main -F '#{client_session}:#{client_key_table}'` | `../.ref/tmux/cmd-list-clients.c:67–104`, `../.ref/tmux/format.c:1625–1632,1690–1696` |

“Setup” adds commands to the indicated fixture. “Action” is one set/unset or later read path. Command and argument quoting below is shell/control input spelling, with one command at each break unless a grouped command is shown. The listing's citations above apply to each row using its shorthand. `../.ref/tmux/cmd-parse.y:777–835`, `../.ref/tmux/cmd-queue.c:625–655`.

| Case | Setup | Action | Listing | Exact lines | Derivation |
|---|---|---|---|---|---|
| 01 DERIVED | B | `set-option -w -t main:0 pane-border-status top` | P | `%0:0:80x23:0,1` | `../.ref/tmux/options.c:1437–1447`, `../.ref/tmux/layout.c:367–382,408–449` |
| 02 DERIVED | B | `set-option -w -t main:0 pane-border-status bottom` | P | `%0:0:80x23:0,0` | `../.ref/tmux/options.c:1437–1447`, `../.ref/tmux/layout.c:385–449` |
| 03 DERIVED | B | `set-option -w -t main:0 pane-border-status top-floating` | P | `%0:0:80x24:0,0` | `../.ref/tmux/window.c:2917–2942`, `../.ref/tmux/layout.c:437–449` |
| 04 DERIVED | B | `set-option -p -t %0 pane-border-status top` | P | `%0:0:80x24:0,0` | `../.ref/tmux/options.c:1054–1064,1437–1447`, `../.ref/tmux/window.c:2929–2946` |
| 05 DERIVED | B; `set-option -gw pane-border-status bottom`; `set-option -w -t main:0 pane-border-status top` | `set-option -wu -t main:0 pane-border-status` | P | `%0:0:80x23:0,0` | `../.ref/tmux/cmd-set-option.c:334–341,382`, `../.ref/tmux/options.c:284–296,1437–1447`, `../.ref/tmux/layout.c:385–449` |
| 06 DERIVED | H | `set-option -gw pane-border-status top` | P | `%0:0:40x23:0,1`<br>`%1:1:39x23:41,1` | `../.ref/tmux/layout.c:367–382,420–449,1338–1363`, `../.ref/tmux/options.c:1437–1447` |
| 07 DERIVED | V | `set-option -gw pane-border-status top` | P | `%0:0:80x11:0,1`<br>`%1:1:80x11:0,13` | `../.ref/tmux/layout.c:320–329,367–382,420–449,1338–1363` |
| 08 DERIVED | V | `set-option -gw pane-border-status bottom` | P | `%0:0:80x12:0,0`<br>`%1:1:80x10:0,13` | `../.ref/tmux/layout.c:320–329,385–449,1338–1363` |
| 09 DERIVED | B | `set-option -w -t main:0 pane-scrollbars on` | P | `%0:0:79x24:0,0` | `../.ref/tmux/options.c:1437–1451`, `../.ref/tmux/options-table.c:1655–1668`, `../.ref/tmux/layout.c:451–475` |
| 10 DERIVED | B; `set-option -w -t main:0 pane-scrollbars on` | `set-option -w -t main:0 pane-scrollbars-position left` | P | `%0:0:79x24:1,0` | `../.ref/tmux/options.c:1437–1447`, `../.ref/tmux/layout.c:451–475` |
| 11 DERIVED | B; `set-option -w -t main:0 pane-scrollbars on` | `set-option -p -t %0 pane-scrollbars-style width=3,pad=2` | P | `%0:0:75x24:0,0` | `../.ref/tmux/options.c:1452–1459`, `../.ref/tmux/style.c:515–545`, `../.ref/tmux/layout.c:451–475` |
| 12 DERIVED | B; `set-option -w -t main:0 pane-scrollbars on`; `set-option -w -t main:0 pane-scrollbars-position left` | `set-option -p -t %0 pane-scrollbars-style width=3,pad=2` | P | `%0:0:75x24:5,0` | `../.ref/tmux/options.c:1452–1459`, `../.ref/tmux/layout.c:451–475` |
| 13 DERIVED | B; `set-option -w -t main:0 pane-scrollbars on` | `set-option -w -t main:0 pane-scrollbars modal` | P | `%0:0:80x24:0,0` | `../.ref/tmux/window.c:2601–2630`, `../.ref/tmux/layout.c:437–475` |
| 14 DERIVED | B; `set-option -w -t main:0 pane-scrollbars on` | `set-option -w -t main:0 pane-scrollbars auto-hide` | P | `%0:0:80x24:0,0` | `../.ref/tmux/options.c:1437–1451`, `../.ref/tmux/window.c:2601–2637,2686–2696` |
| 15 DERIVED | H | `set-option -gw pane-scrollbars on` | P | `%0:0:39x24:0,0`<br>`%1:1:38x24:41,0` | `../.ref/tmux/layout.c:437–475,1338–1363`, `../.ref/tmux/options.c:1437–1447` |
| 16 DERIVED | B; `set-option -w -t main:0 pane-scrollbars on`; `set-option -p -t %0 pane-scrollbars-style width=3,pad=2` | `set-option -wU -t main:0 pane-scrollbars-style` | P | `%0:0:75x24:0,0` | Pane entry removed, window entry absent, cached style retained. `../.ref/tmux/cmd-set-option.c:291–341`, `../.ref/tmux/options.c:1452–1459` |
| 17 DERIVED | Same as 16 plus `set-option -w -t main:0 pane-scrollbars-style width=2` | `set-option -wU -t main:0 pane-scrollbars-style` | P | `%0:0:79x24:0,0` | Owner exists; both overrides removed and default projected. `../.ref/tmux/cmd-set-option.c:291–341,382`, `../.ref/tmux/options.c:1452–1459,1482–1495`, `../.ref/tmux/options-table.c:1655–1661` |
| 18 DERIVED | W | `set-option -t main base-index 5` | W(main) | `0:root:80x24`<br>`3:spare:80x24` | Allocation policy changes without reindexing. `../.ref/tmux/options.c:1359–1475`, `../.ref/tmux/spawn.c:184–203`, `../.ref/tmux/session.c:733–805` |
| 19 DERIVED | B; `set-option -t main base-index 5` | `new-window -d -t main: -n new 'exec sleep 86400'` | W(main) | `0:root:80x24`<br>`5:new:80x24` | `../.ref/tmux/cmd-find.c:1129–1135,1163–1175`, `../.ref/tmux/cmd-new-window.c:136–163`, `../.ref/tmux/spawn.c:184–203`, `../.ref/tmux/window.c:250–295` |
| 20 DERIVED | Same as 19 setup | `new-window -d -t main:2 -n new 'exec sleep 86400'` | W(main) | `0:root:80x24`<br>`2:new:80x24` | `../.ref/tmux/spawn.c:161–203`, `../.ref/tmux/window.c:280–295` |
| 21 DERIVED | Gaps; `set-option -t main base-index 4` | `move-window -r -t main` | W(main) | `4:root:80x24`<br>`5:spare:80x24`<br>`6:far:80x24` | `../.ref/tmux/cmd-move-window.c:72–81`, `../.ref/tmux/session.c:733–805` |
| 22 DERIVED | Gaps | `set-option -t main renumber-windows on` | W(main) | `0:root:80x24`<br>`3:spare:80x24`<br>`7:far:80x24` | `../.ref/tmux/options.c:1359–1475`, `../.ref/tmux/server-fn.c:239–275` |
| 23 DERIVED | Gaps; `set-option -t main renumber-windows on`; `set-option -t main base-index 4` | `kill-window -t main:3` | W(main) | `4:root:80x24`<br>`5:far:80x24` | `../.ref/tmux/cmd-kill-window.c:85–89`, `../.ref/tmux/server-fn.c:239–275`, `../.ref/tmux/session.c:733–805` |
| 24 DERIVED | Peer; `set-option -t peer base-index 5` | `link-window -d -s main:0 -t peer:` | W(peer) | `0:peer:80x24`<br>`5:root:80x24` | `../.ref/tmux/cmd-move-window.c:83–107`, `../.ref/tmux/server-fn.c:329–339`, `../.ref/tmux/window.c:250–295` |
| 25 DERIVED | H | `set-option -w -t main:0 pane-base-index 7` | P | `%0:7:40x24:0,0`<br>`%1:8:39x24:41,0` | `../.ref/tmux/window.c:1272–1291`, `../.ref/tmux/layout.c:1338–1363` |
| 26 DERIVED | H; `set-option -w -t main:0 pane-base-index 7` | `select-pane -t main:0.8` | A | `%0:0`<br>`%1:1` | `../.ref/tmux/cmd-find.c:644–651`, `../.ref/tmux/window.c:1233–1253,755–785`, `../.ref/tmux/cmd-select-pane.c:274–290` |
| 27 DERIVED | H; `set-option -gw pane-base-index 3`; `set-option -w -t main:0 pane-base-index 7` | `set-option -wu -t main:0 pane-base-index` | P | `%0:3:40x24:0,0`<br>`%1:4:39x24:41,0` | `../.ref/tmux/options.c:284–296,1478–1495`, `../.ref/tmux/window.c:1272–1291`, `../.ref/tmux/layout.c:1338–1363` |
| 28 DERIVED | W | `set-option -t main default-size 100x31` | W(main) | `0:root:80x24`<br>`3:spare:80x24` | No eligible size client and no default-size fallback for recalculation. `../.ref/tmux/resize.c:359–423` |
| 29 DERIVED | B; `set-option -t main default-size 100x31` | `new-window -d -t main: -n wide 'exec sleep 86400'` | W(main) | `0:root:80x24`<br>`1:wide:100x31` | `../.ref/tmux/resize.c:272–340`, `../.ref/tmux/spawn.c:184–203` |
| 30 DERIVED | B; `set-option -g default-size 66x19` | `new-session -d -s peer -n peer 'exec sleep 86400'` | W(peer) | `0:peer:66x19` | `../.ref/tmux/cmd-new-session.c:249–305`, `../.ref/tmux/resize.c:283–340`, `../.ref/tmux/spawn.c:184–203` |
| 31 DERIVED | Same as 30 setup | `new-session -d -x 95 -s peer -n peer 'exec sleep 86400'` | W(peer) | `0:peer:95x19` | `../.ref/tmux/cmd-new-session.c:215–279`, `../.ref/tmux/resize.c:318–340` |
| 32 DERIVED | B; `set-option -t main default-size 0x11000` | `new-window -d -t main: -n tall 'exec sleep 86400'` | W(main) | `0:root:80x24`<br>`1:tall:1x10000` | `../.ref/tmux/options-table.c:805–810`, `../.ref/tmux/resize.c:318–340`, `../.ref/tmux/spawn.c:184–203` |
| 33 DERIVED | H; `set-option -w -t main:0 main-pane-width 25%` | `select-layout -t main:0 main-vertical` | P | `%0:0:19x24:0,0`<br>`%1:1:60x24:20,0` | `../.ref/tmux/arguments.c:995–1037`, `../.ref/tmux/layout-set.c:416–511`, `../.ref/tmux/layout.c:299–318` |
| 34 DERIVED | H; `set-option -w -t main:0 main-pane-height 25%` | `select-layout -t main:0 main-horizontal` | P | `%0:0:80x5:0,0`<br>`%1:1:80x18:0,6` | `../.ref/tmux/arguments.c:995–1037`, `../.ref/tmux/layout-set.c:218–313`, `../.ref/tmux/layout.c:320–329` |
| 35 DERIVED | H; `set-option -w -t main:0 main-pane-width 20`; `set-option -w -t main:0 other-pane-width 15` | `select-layout -t main:0 main-vertical-mirrored` | P | `%0:0:64x24:16,0`<br>`%1:1:15x24:0,0` | `../.ref/tmux/layout-set.c:515–605`, `../.ref/tmux/layout.c:299–318` |
| 36 DERIVED | H; `set-option -w -t main:0 main-pane-height 6`; `set-option -w -t main:0 other-pane-height 8` | `select-layout -t main:0 main-horizontal-mirrored` | P | `%0:0:80x15:0,9`<br>`%1:1:80x8:0,0` | `../.ref/tmux/layout-set.c:317–406`, `../.ref/tmux/layout.c:320–329` |
| 37 DERIVED | Three; `set-option -w -t main:0 tiled-layout-max-columns 1` | `select-layout -t main:0 tiled` | P | `%0:0:80x7:0,0`<br>`%1:1:80x7:0,8`<br>`%2:2:80x8:0,16` | `../.ref/tmux/layout-set.c:625–728`, `../.ref/tmux/layout.c:320–329`, `../.ref/tmux/spawn.c:342–369` |
| 38 DERIVED | B; `set-buffer one`; `set-buffer -b keep hi`; `set-buffer two` | `set-option -s buffer-limit 1` | Buf | `buffer0:3`<br>`buffer1:3`<br>`keep:2` | No retroactive eviction. `../.ref/tmux/paste.c:171–208,306–333`, `../.ref/tmux/options.c:1359–1475` |
| 39 DERIVED | Same as 38 setup plus `set-option -s buffer-limit 1` | `set-buffer three` | Buf | `buffer2:5`<br>`keep:2` | `../.ref/tmux/cmd-set-buffer.c:107–134`, `../.ref/tmux/paste.c:148–208` |
| 40 DERIVED | B | `set-option -t main history-limit 11` | H(main) | `%0:11:0` | `../.ref/tmux/options.c:1464–1467`, `../.ref/tmux/session.c:823–847`, `../.ref/tmux/grid.c:448–474` |
| 41 DERIVED | Peer; `link-window -d -s main:0 -t peer:2`; `set-option -t peer history-limit 17` | `set-option -t main history-limit 11` | H(main) | `%0:17:0` | `peer` sorts after `main`, so shared grid's last visit uses 17. `../.ref/tmux/session.c:40–45,823–847`, `../.ref/tmux/options.c:1464–1467` |
| 42 DERIVED | C | `set-option -t main key-table custom` | Key | `main:custom` | `../.ref/tmux/options.c:1399–1402`, `../.ref/tmux/server-client.c:228–265` |
| 43 DERIVED | C; `set-option -t main key-table custom` | `set-option -u -t main key-table` | Key | `main:root` | `../.ref/tmux/options.c:1399–1402,1478–1495`, `../.ref/tmux/server-client.c:228–265`, `../.ref/tmux/options-table.c:872–878` |
| 44 DERIVED | C | `set-option -t main status 4` | W(main) | `0:root:100x40` | Control ignores status height. `../.ref/tmux/status.c:111–122`, `../.ref/tmux/resize.c:189–195,442–465` |
| 45 DERIVED | C | `set-option -w -t main:0 window-size manual` | W(main) | `0:root:80x24` | Use saved creation size and apply synchronously. `../.ref/tmux/window.c:431–434`, `../.ref/tmux/resize.c:144–150,224–260,359–422` |
| 46 DERIVED | C; `set-option -w -t main:0 window-size manual` | `refresh-client -C @0:60x30` | W(main) | `0:root:60x24` | Override caps each saved manual axis independently. `../.ref/tmux/cmd-refresh-client.c:70–81`, `../.ref/tmux/resize.c:144–150,224–260,359–422` |
| 47 DERIVED | Same as 46 setup plus `refresh-client -C @0:60x30` | `refresh-client -C @0:` | W(main) | `0:root:80x24` | `../.ref/tmux/cmd-refresh-client.c:83–88`, `../.ref/tmux/control.c:262–276`, `../.ref/tmux/resize.c:144–150,224–260` |
| 48 DERIVED | D | `set-option -w -t main:0 window-size largest` | W(main) | `0:root:100x50` | After client-loop application, independent coordinate maxima. `../.ref/tmux/resize.c:169–215,359–423`, `../.ref/tmux/server-client.c:1896–1905,1952–1970` |
| 49 DERIVED | D | `set-option -w -t main:0 window-size smallest` | W(main) | `0:root:70x40` | After client-loop application, independent coordinate minima. `../.ref/tmux/resize.c:169–215,359–423`, `../.ref/tmux/server-client.c:1896–1905,1952–1970` |
| 50 DERIVED | D; `set-option -w -t main:0 window-size largest` | On first client, `refresh-client -C @0:60x45` | W(main) | `0:root:60x45` | Largest pass chooses 70×50; cap pass reduces it. `../.ref/tmux/cmd-refresh-client.c:70–81`, `../.ref/tmux/resize.c:189–215,224–249` |
| 51 DERIVED | B | `set-option -t main after-set-option 'rename-window -t main:0 hooked'` | W(main) | `0:hooked:80x24` | Own newly installed hook runs; await queue drain. `../.ref/tmux/cmd-set-option.c:359–382`, `../.ref/tmux/cmd-queue.c:625–655`, `../.ref/tmux/hooks.c:118–193`, `../.ref/tmux/cmd-rename-window.c:54–67` |
| 52 DERIVED | B; `set-option -t main after-set-option 'rename-window -t main:0 hooked'`; `rename-window -t main:0 root` | `set-option -u -t main after-set-option` | W(main) | `0:root:80x24` | Removal precedes hook lookup. `../.ref/tmux/cmd-set-option.c:334–341,382`, `../.ref/tmux/cmd-queue.c:625–655`, `../.ref/tmux/hooks.c:124–146` |
| 53 DERIVED | B; `set-option -w -t main:0 allow-rename off` | `rename-window -t main:0 explicit` | W(main) | `0:explicit:80x24` | Command rename follows its own path. `../.ref/tmux/cmd-rename-window.c:52–67`, `../.ref/tmux/input.c:2823–2855` |
| 54 DERIVED | B; `set-option -p -t %0 allow-set-title off` | `select-pane -t %0 -T explicit` | T | `%0:explicit` | Command title follows its own path. `../.ref/tmux/cmd-select-pane.c:257–271`, `../.ref/tmux/input.c:2722–2731,2792–2810` |
| 55 DERIVED | B; `set-option -t main default-command 'exec sleep 86400'` | `new-window -d -t main:` | W(main) | `0:root:80x24`<br>`1:sleep:80x24` | Default argv sets initial name. Append the listing to the new-window command list to observe before the later rename check. `../.ref/tmux/spawn.c:216–226,379–405`, `../.ref/tmux/names.c:107–120,141–173`, `../.ref/tmux/arguments.c:604–647`, `../.ref/tmux/cmd.c:362–388`, `../.ref/tmux/server.c:275–283` |
| 56 DERIVED | C; `set-option -w -t main:0 window-size manual`; `refresh-client -C @0:60x30` | `set-option -s escape-time 25` | W(main) | `0:root:60x24` | Unrelated mutation still reruns capped manual calculation. `../.ref/tmux/options.c:1468–1475`, `../.ref/tmux/resize.c:224–260,384–422` |
| 57 DERIVED | B; `set-option -w -t main:0 automatic-rename-format observed` | `set-option -w -t main:0 automatic-rename on` | W(main) | `0:observed:80x24` | After one client-loop pass, the fresh window's zero name timestamp and literal format make the rename independent of process names. `../.ref/tmux/window.c:411–421`, `../.ref/tmux/options.c:1379–1385`, `../.ref/tmux/names.c:42–105,123–138`, `../.ref/tmux/server-client.c:1933–1943` |
| 58 DERIVED | B; `set-option -w -t main:0 automatic-rename-format observed` | `set-option -w -t main:0 automatic-rename on` and W(main) in one command list | W(main) | `0:root:80x24` | Dirty mark precedes the listing; the rename check is after the queue drain. `../.ref/tmux/options.c:1379–1385`, `../.ref/tmux/server.c:275–283`, `../.ref/tmux/server-client.c:1933–1943` |
| 59 DERIVED | D | `set-option -w -t main:0 window-size largest` and W(main) in one command list | W(main) | `0:root:70x50` | Latest had selected the second client; the new largest dimensions are pending. `../.ref/tmux/server-client.c:451–466`, `../.ref/tmux/resize.c:161–187,384–423`, `../.ref/tmux/server.c:275–283` |
| 60 DERIVED | W then attach/size as C; `set-option -w -t main:3 aggressive-resize on` on the persistent channel | `refresh-client -C 60x30` | W(main) | `0:root:60x30`<br>`3:spare:100x40` | Spare got 100×40 on first forced pass and is no longer an eligible current-link match. `../.ref/tmux/cmd-refresh-client.c:91–104`, `../.ref/tmux/resize.c:342–382,432–466` |
| 61 DERIVED | Peer then attach/size as C; `set-option -t main detach-on-destroy off` | `kill-session -t main` on the persistent channel | `list-clients -F '#{client_session}'` | `peer` | Choose the only alternative. `../.ref/tmux/cmd-kill-session.c:73–83`, `../.ref/tmux/server-fn.c:456–527`, `../.ref/tmux/cmd-list-clients.c:83–104`, `../.ref/tmux/format.c:1690–1695` |
| 62 DERIVED | Peer then attach/size as C; `set-option -t main destroy-unattached on` on the persistent channel | `switch-client -t peer` on that channel | `list-sessions -O name -F '#{session_name}:#{session_windows}'` | `peer:1` | Reassign client, recalculate counts, then destroy unattached main. `../.ref/tmux/cmd-switch-client.c:159–166`, `../.ref/tmux/server-client.c:451–480`, `../.ref/tmux/server-fn.c:529–560`, `../.ref/tmux/cmd-list-sessions.c:65–95`, `../.ref/tmux/format.c:3034–3057` |
| 63 DERIVED | B; `set-option -t main update-environment EFFECTS_TOKEN`; start a control client with environment `EFFECTS_TOKEN=orange` | That client runs `attach-session -t main` without -E | `list-sessions -O name -F '#{session_name}:#{EFFECTS_TOKEN}'` | `main:orange` | Client identification carries the environment. Attach imports the named variable and the listing reads session environment. `../.ref/tmux/client.c:479–484`, `../.ref/tmux/server-client.c:2990–2996`, `../.ref/tmux/cmd-attach-session.c:158–167`, `../.ref/tmux/environ.c:186–211`, `../.ref/tmux/cmd-list-sessions.c:76–95`, `../.ref/tmux/format.c:4666–4676` |
| 64 DERIVED | B; `set-hook -p -t %0 pane-resized 'rename-window -t main:0 resized'` | `set-option -w -t main:0 pane-border-status top` | W(main) | `0:resized:80x24` | Pane shrinks, queues hook, and renames without a window size change. Observe after the queue drain. `../.ref/tmux/options.c:1437–1447`, `../.ref/tmux/layout.c:437–475`, `../.ref/tmux/window.c:1709–1740`, `../.ref/tmux/hooks.c:118–193,231–249`, `../.ref/tmux/cmd-rename-window.c:53–67` |
| 65 DERIVED | B; `set-option -w -t main:0 pane-border-status top`; `set-hook -p -t %0 pane-resized 'rename-window -t main:0 resized'` | `set-option -w -t main:0 pane-border-status top` | W(main) | `0:root:80x24` | Same size returns before event generation even though the push runs. `../.ref/tmux/cmd-set-option.c:350–382`, `../.ref/tmux/layout.c:437–475`, `../.ref/tmux/window.c:1702–1713` |

## 6. Lean shape

- Extend the option command result with a push marker containing the canonical name. Keep the existing resulting world and diagnostic, including partial mutations on errors and the -U missing-owner success. Determine the marker in the branch that executes the mutation, because equal worlds can still push and unequal worlds can skip it. Consume the marker after `ExecStores.runOptions` publishes the changed world. Preserve the existing show path. Dynamic event registration stays with the option command; monitor or hook execution belongs to the queue. `Tmuxspec/Options/Commands.lean:66–71,78–126,133–178`, `Tmuxspec/Options/Types.lean:115–119`, `Tmuxspec/Server/ExecStores.lean:31–38,63–75,175–216`, `../.ref/tmux/cmd-set-option.c:320–396`.
- Add an ordered state transition for the special pass and common tail. Preserve raw cells, visible fitted pane rectangles, saved/manual/pending window sizes, latest client identity, attachment bits, status projection and per-pane scrollbar style. Stored pane geometry matters when -U skips a push. Fit only visible cells and dispatch each resize event at the point of the mutation. Reuse the tiled operations and the existing client sizing entry points where their assumptions match. A pending resize commits in a server-loop transition between drains. `Tmuxspec/Server/Types.lean:9–73,81–106`, `Tmuxspec/Server/ClientsControl.lean:122–207`, `Tmuxspec/Server/Base.lean:85–97`, `Tmuxspec/Layout/Run.lean:69–126`, `../.ref/tmux/options.c:1437–1475`, `../.ref/tmux/window.c:1702–1741`, `../.ref/tmux/resize.c:359–466`, `../.ref/tmux/server.c:275–283`.
- Use event occurrences with resize payloads at their emission sites. Route their control rendering and hook lookup using the dispatch state, and run the existing queue finish step after the pushed effects. Model screen resize and tty operations as requests with explicit mode/screen input where a subsequent result uses it. Use separate observations for incoming pane bytes/exit, clocks and naming formats. The key table name can update without modeling terminal key input. `Tmuxspec/Server/Queue.lean:63–112,360–375`, `Tmuxspec/Server/ClientsFormats.lean:19–22,48–61`, `Tmuxspec/Server/Types.lean:100–106`, `../.ref/tmux/layout.c:420–485`, `../.ref/tmux/window.c:1702–1741`, `../.ref/tmux/names.c:54–105`, `../.ref/tmux/hooks.c:201–249`, `../.ref/tmux/control-notify.c:64–107`.
- At later command entry, keep existing lookup sites for indices, presets, spawn defaults and environment imports. Join new window creation and control refresh through the same candidate calculation, with separate filters/fallbacks. Introduce an alert/lifetime input transition that owns the transient window and persistent winlink flags and reads the options at the C sites. Keep renumber, migration and destruction separate from the option mutation. `Tmuxspec/Server/SessionsCore.lean:94–107,148–176`, `Tmuxspec/Server/SessionsSpawn.lean:31–66,92–102`, `Tmuxspec/Server/Panes.lean:623–646`, `Tmuxspec/Server/Clients.lean:162–205,466–510`, `../.ref/tmux/resize.c:131–355`, `../.ref/tmux/alerts.c:42–179,182–324`, `../.ref/tmux/server-fn.c:486–560`.

The following signatures name proposed helpers. `setOptionBody` is the parsed store mutation plus its synchronous push, with entry/exit hooks handled by the caller. `applySetMutation` is the store transition with a push marker. `fixPanes` is the window-only geometry projection with ordered typed events. `calculateSize` returns the §4 request given a well-formed sizing context, and `selectResize` records or applies it. `resetKeyTables` includes every registered client and `defaultKeyTable` returns the effective name or root. The resize event theorem concerns the pane geometry pass and its own event projection. `../.ref/tmux/cmd-set-option.c:320–382`, `../.ref/tmux/options.c:1399–1402,1437–1459`, `../.ref/tmux/layout.c:420–485`, `../.ref/tmux/window.c:1702–1741`, `../.ref/tmux/resize.c:131–270,359–422`, `../.ref/tmux/server-client.c:228–265`.

1. An unset with no local owner entry can return the changed option world while skipping every push effect. `../.ref/tmux/cmd-set-option.c:320–341,382`.
2. The pure pane geometry pass keeps the raw cell tree and emits exactly one pane-resized event per changed width/height, in pane traversal order. `../.ref/tmux/layout.c:420–485`, `../.ref/tmux/window.c:1702–1741`.
3. Each eligible override caps a successful requested dimension independently, also in manual mode. `../.ref/tmux/resize.c:144–150,224–270`.
4. A successful different nonmanual now=0 request schedules the pair without changing current window dimensions. `../.ref/tmux/resize.c:384–422`.
5. Immediately after key table reset each client uses the default name from its own session or the root fallback. `../.ref/tmux/options.c:1399–1402`, `../.ref/tmux/server-client.c:228–265`.

```lean
theorem unsetMissingOwnerSkipsPush (st : State) (a : Options.Command.SetAction)
    (h : unsetOwnerMissing a) (ok : (applySetMutation st.options a).error = none) :
    (setOptionBody st a).state = { st with options := (applySetMutation st.options a).world } ∧
    (setOptionBody st a).events = []

theorem fixPanesPreservesCellsAndReportsSizes (ctx : GeometryInputs) (w : Window) :
    (fixPanes ctx w).window.layout.root = w.layout.root ∧
    (fixPanes ctx w).events = changedPaneDimensions w (fixPanes ctx w).window

theorem overrideCapsRequestedAxis
    (ctx : SizeContext) (c : Client) (axis : Axis) (cap : Nat) (size : SizePair)
    (h : eligibleOverride ctx c axis = some cap) (nonzero : cap > 0)
    (chosen : calculateSize ctx = some size) :
    size.axis axis ≤ cap

theorem nonmanualResizeRemainsPending (w : SizedWindow) (request : SizePair)
    (policy : WindowSizePolicy) (h : policy ≠ .manual)
    (changed : request ≠ w.pending.getD w.current) :
    (selectResize w policy false (some request)).current = w.current ∧
    (selectResize w policy false (some request)).pending = some request

theorem resetKeyTableUsesOwnSession (st : State) (i : Nat) (c : Client)
    (h : st.clients[i]? = some c) :
    ((resetKeyTables st).clients[i]?).map Client.keyTable =
      some (defaultKeyTable st c.session)
```

### Unsettled

- Live PTY, screen-mode callbacks, terminal redraw and supplied event timing remain observation boundaries. The scalar geometry rules above use alternate-screen and active mode flags, but full mode resize/style side effects, tty capabilities and screen reflow require the corresponding external state. `../.ref/tmux/window.c:1709–1740,2601–2629`, `../.ref/tmux/server-client.c:1907–1917,1982–2040,2584–2635`.
- Live format observations, process-derived names, timer firing order and dead-pane status need an input trace. A literal format and stipulated loop phase suffice for cases 57–58. Hook monitors additionally require evaluation/cache input. `../.ref/tmux/names.c:42–105,123–138`, `../.ref/tmux/format.c:956–981`, `../.ref/tmux/server-fn.c:354–420`, `../.ref/tmux/monitor.c:493–533`.
- Portable outcomes for C integer or intrusive-container faults are open. Examples are automatic allocation with base-index INT_MAX (negation in winlink_add) and renumbering ambiguous duplicate-window history links (same node can be inserted twice). Extremely large scrollbar width/pad values also reach signed C subtraction in pane projection. Unsupported preset/scrollbar format and process traces are not asserted by the derived cases. `../.ref/tmux/spawn.c:184–188`, `../.ref/tmux/window.c:280–288`, `../.ref/tmux/session.c:783–805`, `../.ref/tmux/style.c:256–275,515–545`, `../.ref/tmux/layout.c:451–471`.
- All listing cases are source derivations. The proposed signatures describe proof obligations.
