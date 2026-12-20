# Zoom and floating panes at the tmux 3.8 pin

The C paths below are relative to this worktree. They identify the source at the pin in `NOTICE.md:7`. The procedures and transcripts are derived from the source. The event names and dispatch conventions follow `docs/spec/events-control.md:5–16,146–205`. In particular a command can mutate state and fire events before returning ERROR (`../.ref/tmux/cmd-queue.c:618–655,744–757`).

## A. Zoom

### State and ordering

- A window has a current `layout_root`, a `saved_layout_root`, a `WINDOW_ZOOMED` bit, and a separate resume slot (`WINDOW_WASZOOMED` plus nullable `was_zoomed`). A pane has current and saved cell pointers, `PANE_ZOOMED` and `PANE_FLOATOVERZOOM`. Pane list, z-list, last stack, actual pane rectangles, active and modal pointers survive independently of the cell pointers. A pane is visible when the window is unzoomed or its current cell is nonnull. (`../.ref/tmux/tmux.h:1302–1344,1445–1495`, `../.ref/tmux/window.c:2109–2114`)
- **Zoom(p).** Fail without mutation if already zoomed or the pane list contains exactly one pane, including floats. If p differs from active, try activating p unless the current active pane is floating with FLOATOVERZOOM. The modal guard can veto activation while zoom proceeds. Set p.ZOOMED. For each listed pane save its current cell and null the current pointer. Save the root. Make a fresh tiled leaf for p at (0,0) with window dimensions. Fix pane rectangles. In pane-list order, for each other pane with FLOATOVERZOOM and a saved floating cell, insert a fresh floating cell immediately after the zoom target, using the saved `g`. Fix panes after each assignment. The insertions reverse the relative tree order of these overlays. Move p to z-tail if its saved cell was floating. Set WINDOW_ZOOMED, fire `window-zoomed` then `window-layout-changed`, and invalidate the render scene. (`../.ref/tmux/window.c:755–786,971–1018`, `../.ref/tmux/layout.c:754–761,1106–1113,1503–1527`)
- **Unzoom(w, notify).** Fail without mutation if already unzoomed. Remember the pane marked PANE_ZOOMED. For every other FLOATOVERZOOM pane that has both cells, copy its current cell's `g` and `fg` to the saved cell. The fresh overlay's `fg` begins at sentinels, which matters even for an immediate round trip. Clear WINDOW_ZOOMED, free the current tree, install the saved root, clear the saved root, and restore each pane's current cell and clear its saved pointer and PANE_ZOOMED. If the zoom target is now floating, put it at z-head if active, otherwise just before the first nonfloat or at the tail. Fix panes, then if notify fire `window-unzoomed` followed by `window-layout-changed`. Invalidate the scene. Active and last stack are kept as they are at unzoom time. The server wrapper passes notify=1 and redraws on success. (`../.ref/tmux/window.c:1022–1078`, `../.ref/tmux/layout.c:59–83,86–116,1503–1527`, `../.ref/tmux/server-fn.c:564–568`)
- **Push(always, flag).** Find the current zoom target by scanning the z-list backwards for the first pane with a nonnull current nonfloating cell, provided WINDOW_ZOOMED is set. Replace the previous resume slot. Set WASZOOMED iff flag and (always or WINDOW_ZOOMED), and keep that candidate pointer iff WASZOOMED. Always attempt notifying unzoom and return whether it happened. **Pop.** If WASZOOMED is set, clear it and the pointer first, then prefer the active pane if it exists and is either currently tiled or lacks FLOATOVERZOOM. Otherwise prefer the saved candidate if still in this window, falling back to active. Attempt zoom on the resulting pane. The resume slot can be armed with a null pointer, and a second push overwrites it. `window_lost_pane` clears a matching saved candidate without clearing the bit. (`../.ref/tmux/window.c:1082–1145,1185–1198`)
- **Fix panes.** Visit the pane list in order, skipping null current cells and any explicit skip argument. Copy current cell offsets and dimensions. For tiled cells subtract a row for applicable pane-border-status when height >1 and add 1 to y for a top status row. An always-reserved scrollbar reduces width by max(1,width)+max(0,pad) with a one-column floor. On the left, add the reserved amount to x, or add cell width minus one when the floor applies. A size change updates the screen and fires `pane-resized` immediately, an offset-only change invalidates the scene without that event. Hidden panes retain their last actual rectangle. (`../.ref/tmux/layout.c:367–485`, `../.ref/tmux/window.c:1702–1740,2601–2630,2929–2951`)
- **Activate and raise.** Set-active returns false for same pane or a different modal, before checking visibility. Otherwise it unzooms a hidden candidate with notifications, removes it from the last stack, pushes the old active if any, and assigns active, active point and CHANGED. Terminal focus events, when enabled and eligible, precede notifying `window-pane-changed`. Raising is a separate redraw-switch helper. With the same two guards it moves a currently floating candidate to the z-head. Loss of an active pane instead assigns modal-last if eligible, then last-stack head, then list predecessor or successor. It emits `window-pane-changed` before updating focus and does not assign a new active point or raise. (`../.ref/tmux/window.c:707–786,798–845,1185–1235,2446–2462`)

### Commands and events

Here **U** denotes the unzoom procedure with notification, **Z(p)** the zoom procedure, **P(a,f)** push and **Q** pop. Each includes its own resize/focus/layout events as above, and a failed attempt emits none. The queue resolves source then target before execution. A failed lookup bypasses the executor. `after-*` here denotes a hook event fired where the executor or dispatcher reaches it, subject to NOHOOKS. The automatic form uses the dispatch target fallback. ERROR fires `command-error` after any effects already emitted. (`../.ref/tmux/cmd-queue.c:365–415,512–529,618–655`)

| Command | Source order |
| --- | --- |
| `resize-pane` | `-T` history branch wins, then `-M` mouse branch, then `-Z`. The latter performs U if zoomed regardless of target. Otherwise it performs Z(target). It redraws and returns success even with one pane. It ignores geometry flags. Ordinary resize uses U before any geometry validation when the target is currently nonfloating, including a hidden float or a zoomed former float. Reload cell afterwards. A visible float stays in the current tree. Process x, y, then U,D,L,R. A tiled adjustment reaching resize-layout fixes and fires a layout event, even for a zero/clamped adjustment. Success fixes again and emits a final layout event even without geometry flags. Error retains earlier edits and skips that final fix/event. Successful branches insert automatic `after-resize-pane`. Mouse handling has no explicit U, works on the current tree and activates/raises a dragged float. (`../.ref/tmux/cmd-resize-pane.c:44–221,349–419`, `../.ref/tmux/layout.c:874–1028`) |
| `select-pane` direct and option paths | Last path wins, then mark/unmark, then deprecated style setter/getter. Hidden `-m` returns immediately. Otherwise mark emits `marked-pane-changed`, then a currently floating requested pane is raised/activated. Style error/get returns before direction lookup. After direction lookup, input enable then disable then title take precedence over activation. The title path fires `pane-title-changed` on accepted title. For ordinary different-pane selection treat a modal veto as visible, else use current visibility. If hidden, P(0,-Z), raise and activate, set queue current on real change, insert `after-select-pane`, then Q if hidden. The manual after hook can be reached on a veto. Same-active and no directional candidate return before it. `-Z` on a visible target has no zoom effect. (`../.ref/tmux/cmd-select-pane.c:84–143,165–290`) |
| `select-pane -L/-R/-U/-D` | The first set flag in L,R,U,D order performs P(0,1), finds the neighbor on the now-unzoomed geometry and performs Q before inspecting the result. This happens even with no result or with an input/title-only continuation. The subsequent ordinary selection may perform its own P(0,-Z) and Q. Direction **target words** resolve before the executor and do not perform this preparatory cycle. (`../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/cmd-find.c:601–627`) |
| `last-pane` / `select-pane -l` | Choose last-stack head or the other pane if the list has exactly two. It errors if none. `-e/-d` affect only input. Otherwise P(0,-Z) only for hidden candidate with no modal veto, raise, try active change and update current on success, Q only if hidden. No direct after hook. (`../.ref/tmux/cmd-select-pane.c:165–204`) |
| `split-window`, `new-pane` entry | Record whether active is currently floating over zoom. For split-window, if target invisible clear this restore request. Unless restoring, U **before** deciding if the target is floating and before validating empty/border options. For new-pane decide floating from absence of `-L`, with no preliminary U. Reject a tiled `-O` and an existing modal. `-O` or floating `-A` makes new pane FLOATOVERZOOM and sets restore request if still zoomed. Floating `-M` without valid mouse and target client returns before allocation. (`../.ref/tmux/cmd-split-window.c:39–73,100–179`) |
| Cell reservation and spawn | For a tiled reservation reject a currently floating target and parse size before push. For a floating reservation compute/validate geometry first, including any edit to the existing float from splitting it. Push with (0,1) if active is over zoom, also for a float created with FLOATOVERZOOM. Otherwise use P(1,-Z). Tiled split space failure is **after** this push. Acquisition failure attempts Q only when the entry recorded restore. Spawn assigns cell (skipping the new pane's actual rectangle when SPAWN_ZOOM), fires `pane-created`, then modal or nondetached activation unless vetoed by modal, then `window-layout-changed`. Styles/options, optional title event and stdin preparation follow. A nondetached create writes queue current even if focus did not follow. Q on recorded restore or on tiled nonmodal success, then mouse update/print and manual `after-split-window` for both names. A regular floating success may leave WASZOOMED armed without popping. Fork failure already closes/removes the pane. A later failure closes the cell only for a tiled pane before removing it. Either common failure path pops iff restore or tiled, then returns error. (`../.ref/tmux/layout.c:1640–1724,1947–1955`, `../.ref/tmux/spawn.c:350–371,478–489,587–613`, `../.ref/tmux/cmd-split-window.c:180–352`) |
| `swap-pane` | Veto explicit resolved source or destination modal first. P(0,-Z) destination. `-D`, else `-U`, replaces source by cyclic next/previous tiled pane of destination. A floating destination triggers Q on destination before the error return. For a distinct source window P(0,-Z) there. Same pane goes straight to Q. Otherwise exchange pane-list positions, z positions, cells and ownership, resize source then target, apply active changes in source-then-destination order, fix, fire the two `pane-moved` events only across windows, then layout events for source and distinct destination. Q source then distinct destination. `-Z` alone never arms a previously plain window. (`../.ref/tmux/cmd-swap-pane.c:45–209`) |
| `rotate-window` | P(0,-Z), rotate the entire pane list and reassign geometry/cells, leaving z-list entries alone. `-D` moves tail to head and chooses previous of old active in new list. The default moves head to tail and chooses next, with wrap. Set-active, write queue current from chosen candidate even on veto, Q. No direct layout event for the permutation. (`../.ref/tmux/cmd-rotate-window.c:44–115`) |
| `break-pane` | Reject modal first. `-W` checks currently floating first, then rejects zoomed, and never unzooms. Ordinary path validates name and performs an optional window-index shuffle before U on source. A lone pane relinks its entire window. An occupied destination for the multi-pane case errors **after** U. Otherwise unlink pane from pane/z lists, lose-active handling, close old cell (fix, layout event), create destination and attach/link before initializing a tiled root, then `window-created`, `pane-moved`, optional session selection. No Q. (`../.ref/tmux/cmd-break-pane.c:50–86,106–208`, `../.ref/tmux/session.c:351–377,504–525`) |
| `join-pane` / `move-pane` | Move's mouse and floating placement are early branches on current cells with no explicit U. Usual join rejects source/destination modal first, U destination then source, then handles same pane (float tiles in place, tiled errors). Otherwise reserve a tiled destination cell, close source cell (fix/layout event), update old active across windows, move/reassign pane, recalculate sizes, optionally select it and its winlink, emit `pane-moved`, kill empty source or emit source layout event, emit destination layout event even when same window. The join path leaves zoom off. (`../.ref/tmux/cmd-join-pane.c:68–201,205–376,380–538`, `../.ref/tmux/layout.c:1532–1548,1640–1694`) |
| `kill-pane` | Filter without `-a` errors before U. `-a` U, visit other panes in pane-list order, test each filter after preceding removals, close cell (fix/layout event) then remove (active change if needed). This branch leaves the window unzoomed. Ordinary sole-pane kill delegates to window kill. Otherwise P(0,victim.FLOATOVERZOOM), close cell, remove, Q. That condition is a pane flag, including on a presently tiled pane. Successful forms insert automatic `after-kill-pane`. Explicit kill bypasses the process-exit event branches. Process-exit removal can fire `pane-exited` before the same push/close/remove/pop sequence, or `pane-died` on retained death. (`../.ref/tmux/cmd-kill-pane.c:39–114`, `../.ref/tmux/server-fn.c:221–263,354–437`) |
| `select-layout`, `next-layout`, `previous-layout` | Run U first and save the actual root dump to old-layout, using target client's format. Next wins over previous, then spread `-E`, then preset, old layout or supplied custom layout. Preset builders can emit a layout event, successful V1 application emits its own, V2 can emit activation changes. Changed branch recalculates sizes and emits its own layout event. Error restores old-layout slot and leaves U in effect. The plain no-layout branch keeps the new slot. Success inserts the canonical automatic after hook. No Q. (`../.ref/tmux/cmd-select-layout.c:32–153`, `../.ref/tmux/layout-set.c:73–123,193–202`, `../.ref/tmux/layout-custom.c:688–729,1179–1203`) |
| `select-window` family | No `-Z` and no direct U. Next/previous/last and `-T` select links only. Real change updates focus as applicable and emits `session-window-changed`. Errors before the tail, same-link success without a link change, and manual after-select-window on success (including same link) follow the executor branches. Successful paths update latest client when attached and recalculate sizes, which can indirectly cycle zoom. (`../.ref/tmux/cmd-select-window.c:32–149`, `../.ref/tmux/session.c:392–525`, `../.ref/tmux/resize.c:359–422`) |
| `switch-client` | Target with a `:`, `.`, `%`, or equal to `=` resolves as pane. Other targets resolve as session with prefer-unattached. Invalid target, permission, key table or sort can exit before pane selection. `-T` returns after setting the table. `-n/-p/-l` choose a session without pane activation. Direct branch with command client and resolved distinct pane does the visibility/modal check, P(0,-Z) only if hidden, redraw-switch and activate, Q only if hidden. It then sets link current and queue current when present. Environment update unless `-E`, then assign client session, update old focus, recalculate sizes, update new focus and session bookkeeping, and fire `client-session-changed` even when given the same session. (`../.ref/tmux/cmd-switch-client.c:68–166`, `../.ref/tmux/session.c:504–525`, `../.ref/tmux/server-client.c:393–419,449–481`) |
| `resize-window`, client-driven resize | Validate amounts/dimensions first. Explicit command installs manual size and recalculates immediately, including on equal dimensions, then automatic `after-resize-window`. Actual resize clamps requested dimensions to [1,10000], searches for zoom target by reverse z-list as push does, U if found, resizes the restored tree and clamps current floats to requested dimensions, raises actual window size to at least root size, updates the window, and Z(the same identity) if it still belongs. Then redraw, `window-layout-changed`, `window-resized` even for a same-size call. Nonmanual automatic recalculation can skip equal dimensions or schedule the actual resize for later. (`../.ref/tmux/cmd-resize-window.c:42–114`, `../.ref/tmux/resize.c:25–84,144–150,256–269,359–422`, `../.ref/tmux/layout.c:773–869`, `../.ref/tmux/tmux.h:111–116`) |
| `find-window`, `choose-tree`, `choose-client`, `choose-buffer`, `customize-mode`, `switch-mode` | A newly initialized mode with `-Z` records prior zoom and attempts Z(target) only if previously plain. On freeing, unzoom iff it recorded plain on entry, including when its zoom attempt originally failed. Empty buffer set/no clients, invalid sort, an already-current mode, or reuse of a stacked mode can bypass initialization. Find-window forwards `-Z` and a constructed filter to tree mode. Mode init zoom events precede `pane-mode-entered` then `pane-mode-changed`. Free-time unzoom precedes `pane-mode-exited` then `pane-mode-changed`. Resetting a no-stack mode or respawning a pane can run this cleanup too. (`../.ref/tmux/cmd-find-window.c:107–116`, `../.ref/tmux/cmd-choose-tree.c:32–104,122–155`, `../.ref/tmux/mode-tree.c:619–628,709–717`, `../.ref/tmux/window-tree.c:1148,1187`, `../.ref/tmux/window-client.c:461,483`, `../.ref/tmux/window-buffer.c:395,417`, `../.ref/tmux/window-customize.c:1619`, `../.ref/tmux/window-switch.c:380–402`, `../.ref/tmux/window.c:1744–1838`, `../.ref/tmux/spawn.c:312–349`) |
| `display-panes` | Reversed flag sense. With `-Z` record −1 and skip entry zoom. Otherwise record prior bit, prepare preview and try Z(target) only if plain. Timer/cancel frees mode, U only if it recorded plain. Selecting a valid pane explicitly U if still zoomed before executing the template and resetting the mode, even with `-Z`. An invalid delay produces a diagnostic and makes mode initialization return null before its zoom step. The shared executor still returns NORMAL after calling set-mode. Automatic `after-display-panes` follows the executor. (`../.ref/tmux/cmd-choose-tree.c:100–113,149–155`, `../.ref/tmux/window-panes.c:905–959,963–984,1076–1098`, `../.ref/tmux/window.c:1765–1779`) |
| Teardown and indirect entry points | Kill-window calls U before detaching each session's links (only the first successful U emits). Ordinary unlink or final-reference destruction may instead free both trees and clear zoom without unzoom notifications. Editor spawn uses P(0,1) and Q around creation of a modal float-over-zoom, including cleanup. Respawn-window is exceptional: the bulk path frees current layout and installs a new root without first running U or explicitly clearing the saved layout/wrapper flags. Mode teardown can add its own transitions. (`../.ref/tmux/cmd-kill-window.c:70–89`, `../.ref/tmux/server-fn.c:239–262,344–351`, `../.ref/tmux/window.c:458–478`, `../.ref/tmux/spawn.c:129–155,640–703,741–785`) |

### Observing a zoomed window

- `window_layout` dumps the saved root whenever nonnull, otherwise current root. `window_visible_layout` always dumps the current root. Both choose classic V1 only with a control format client lacking `new-layouts`. Other clients and a null format client use JSON V2. A control layout notification expands both at delivery for that client, with raw flags, and suppresses the line when the window is unlinked/rootless or the client is ineligible. (`../.ref/tmux/format.c:857–897`, `../.ref/tmux/server-client.c:3110–3117,3180–3184`, `../.ref/tmux/control-notify.c:64–106`)
- V1 projects out floating leaves and collapses empty/unary nodes before serializing. A pure float layout yields `0000,`. A zoomed tiled view with no surviving floats is a single pane at the window dimensions, and will also serialize as a single pane if it has floating overlays. V2 preserves the temporary wrapper and overlay leaves. Both roots' V2 leaves use the **current** active, last rank and pane index, even for saved cells. There is no zoom bit in the layout string. A saved float's z calculation can differ from current z, as specified in B. (`../.ref/tmux/layout-custom.c:268–308,310–399,402–505,536–553`)
- `window_zoomed_flag` and `pane_zoomed_flag` are independently 0/1. `window_flags` (also `#F`) and `window_raw_flags` append Z after M/O and prior flag characters while zoomed. The escaped form doubles an activity hash. Pane flags are `* - Z F A O` in that order, each appearing only if active, last-stack head, pane zoomed, currently floating, FLOATOVERZOOM, or modal. `window_panes` counts the pane list including hidden/floating. Window width and height are window fields. `pane_active` is the active pointer test. `pane_left/top/x/y/width/height` use actual pane fields, `pane_right/bottom` are inclusive endpoints. Hidden panes remain in `list-panes` with those cached rectangles. (`../.ref/tmux/format.c:223–230,2208–2220,2244–2253,2436–2452,2518–2527,2642–2651,2686–2693,2780–2829,3186–3193,3206–3210,3364–3379,3408–3438`, `../.ref/tmux/window.c:1328–1337,1359–1408`, `../.ref/tmux/cmd-list-panes.c:141–166`, `../.ref/tmux/sort.c:562–582`)
- `pane_unzoomed_width/height` choose saved cell, else current, else empty. Height uses the corresponding root and takes a status row only for a tiled cell on the applicable edge with height >1. For a saved tiled cell get window status directly. Width of saved cell reserves scrollbar iff its base grid is nonalternate and the window scrollbar mode is always. Width of current cell uses regular reservation including the zoom/mode test. Both clamp reserved width to at least 1. Saved overlay dimensions remain old until unzoom copies live geometry back. (`../.ref/tmux/format.c:2704–2777`, `../.ref/tmux/window.c:2601–2630,1029–1042`)

## B. Floating panes

### Geometry, tree and lists

A floating pane occupies a leaf flagged LAYOUT_CELL_FLOATING in the **shared** tree. Its parent can be anywhere, and it can be the root. Insertion creates a new sibling immediately after the designated cell, wrapping that cell in a top/bottom node of the old rectangle if it had no parent. The cell's `g` has unsigned width/height and signed x/y. Its independent `fg` records the rectangle used to float it again after tiling. New cells initialize both to UINT_MAX dimensions and INT_MAX offsets. Assigning a pane does not reset flags or `fg`. The actual pane rectangle is a separate cache. Current floating classification tests only the live cell, whereas the hidden-aware variant falls back to the saved one if current is absent. (`../.ref/tmux/tmux.h:1312–1319,1568–1593`, `../.ref/tmux/layout.c:59–83,198–219,419–485,1275–1293,1503–1527`, `../.ref/tmux/window.c:2955–2973`)

Tiled geometry ignores floating leaves and subtrees without tiled descendants when fixing offsets, measuring slack and distributing sizes. A floating root keeps its position. Closing a floating leaf releases no tiled space. Closing a tiled leaf transfers its size plus one to a suitable sibling, initially searching forward (backward first for the final child) then in the opposite direction. If none exists, transfer the containing node's space recursively. A parent with one remaining child is replaced by it, retaining a floating child's coordinates. Spread counts and edits only immediate tiled leaves, falling back up ancestors until a spread changes something. Full-size tiled split has a specific exception: its size **check** can count floating siblings, even though child resizing skips them. (`../.ref/tmux/layout.c:237–348,489–631,648–749,1154–1208,1213–1268,1410–1412,1553–1635`)

Pane-list order, cell-child order, z-list order and last-stack order are independent. Adding a nondirectional float normally appends to pane list. BEFORE inserts before target or at head with FULLSIZE. For z-order insert floats at head or just after an existing modal. Tiles go to z-tail. An optional raise precedes focus at selection call sites described in A. Setting focus alone keeps the z order. A modal can be the only eligible hit or active target. Rendering uses visible current panes, z occlusion, scrollbars and border padding. Display-panes preview prefers **saved** cells and treats them as visible, paints tiles and tiled borders, then paints floats in reverse z-order over them. This is a separate predicate from ordinary visibility and from per-row visible ranges. (`../.ref/tmux/window.c:755–786,798–845,849–926,1148–1181,2109–2114`, `../.ref/tmux/window-visible.c:83–123,125–220`, `../.ref/tmux/window-panes.c:150–168,840–870`, `../.ref/tmux/screen-redraw.c:364–431,678–731`, `../.ref/tmux/screen-write.c:178–212`)

### Creating and converting

1. **New floating rectangle.** For `new-pane` other than `-L`, start with empty/sentinel geometry. Also use this procedure for `break-pane -W`, starting from that cell's saved `fg`. Default content width is floor(window width/2) and height floor(window height/4), unless the supplied geometry already has that dimension. Apply present `-x/-y` after target format expansion, percentage relative to the corresponding window dimension. Numeric range initially [0,10000]. If border lines are anything but none, subtract 2 from explicit dimensions. Parse explicit X and Y against [−content width, window width] and [−content height, window height], with percentages also based on window dimensions. The percentage token accepts integer 0–1000 before multiplication/division, then checks the converted result. Parse failures say `position <cause>`. Apply +1 to explicit offsets when bordered. No initial screen-fit clamp. (`../.ref/tmux/cmd-split-window.c:103–110,163–179`, `../.ref/tmux/cmd-break-pane.c:50–75`, `../.ref/tmux/layout.c:1698–1778`, `../.ref/tmux/arguments.c:995–1061`, `../.ref/tmux/tmux.h:111–116`)
2. **Cascade.** After parsing, if no pane is currently floating, reset both remembered last-new coordinates to 0. Each sentinel axis picks 4 (x) or 2 (y) if its prior remembered value is zero, otherwise prior +4/+2, resetting that axis to 4/2 if the result plus size and border pad exceeds the window. Store the selected coordinate only for a sentinel axis. A stored or explicitly supplied coordinate does not advance that axis. The final content dimensions must each be [1,10000], with errors `invalid width` or `invalid height` after any cascade update. For new-pane determination runs before push, so hidden floats do not keep the cascade alive. (`../.ref/tmux/layout.c:1705–1724,1780–1830`, `../.ref/tmux/window.c:625–634`)
3. **Splitting a float.** Split targets a currently floating cell after the entry logic in A. It ignores `-l/-p`. Let B=1 when bordered, else 0. The bounds are left=3, right=window width−3, top=1, bottom=window height−1. In a local copy test left then right, top then bottom, moving each offending edge in to bound ±B. Copy old to new and shift only the split axis by old axis size+2B, subtracting for BEFORE. Check new overflow in left/right/top/bottom order and use the first match. For low overflow let S=old offset+old size−low−3B+1. For high overflow let S=high−old offset−3B+1. Set both axis sizes to C integer S/2. On low overflow place new at low+B, then old after new size+2B, and decrement old size if S even. On high overflow keep old anchor, place new after old size+2B, and decrement new size if S even. With FULLSIZE the new pane occupies orthogonal bound span minus 2B, offset low+B. On the split axis, BEFORE sets its offset to low+B and size to old offset−new offset−2B. For AFTER set size to high−new offset−B. The four dimensions are unsigned at the final test, which rejects any below 1. Commit the old rectangle only after this test, then push and insert the new float. Cell insertion is after the target even for BEFORE. (`../.ref/tmux/layout.c:1503–1527,1698–1724,1834–1955`, `../.ref/tmux/cmd-split-window.c:103–147`)
4. **Creating the pane.** Both command names use the split executor. `new-pane -L` is tiled, while `split-window` inherits the target's current classification. The common flags handle orientation, insertion, full size, detach, empty/stdin, cwd/env/process, style, title, printing, key-close/message and wait as defined in the split path. `-B` chooses creation padding, then sets pane-local pane-border-lines. `-s` sets both window styles, `-S/-R` active/inactive border style. Floating `-A` marks over-zoom, `-O` additionally installs modal and stores previous active as modal-last, forces activation even with `-d`, and rejects a second modal. Only modal `-K/-C/-D` install capture-all-keys / close-on-outside-click / close-on-Escape-or-Ctrl-C. The key path captures nonmouse keys with no mode when the pane has not exited. `-M` on floating new-pane installs drag creation after spawn, laying out the rectangle from the inclusive anchor/end span, subtracting borders with a width/height floor of one. (`../.ref/tmux/cmd-split-window.c:39–73,100–173,218–275,288–330,356–424`, `../.ref/tmux/spawn.c:350–371,594–612`, `../.ref/tmux/server-client.c:1068–1084,1515–1526,1804–1822`)
5. **Float an existing tile.** `break-pane -W -s p` converts in place, keeping location in the tree and pane list. After modal/floating/zoom guards, parse against `fg` using **window** border lines. Give the tiled space+separator to the nearest tiled sibling/subtree using the neighbor rule, or recurse up if none. Nonroot cells on that path have their geometry zeroed by the removal helper and retain their tree links. Set p's geometry to `fg`, flag it floating, move p to z-head, set active unless detached, fix offsets and panes, then layout event. A lone root can become floating. (`../.ref/tmux/cmd-break-pane.c:50–86,106–112`, `../.ref/tmux/layout.c:648–689,1963–1995`)
6. **Retile in place.** Ordinary join or move with identical resolved source and target reaches tiling if floating after U. With no explicit source, source resolution prefers the mark and otherwise the default pane, so use both IDs for a deterministic toggle. Save current `g` into `fg` before the space test. Root leaf becomes full-window at (0,0). Otherwise find nearest tiled sibling/subtree. If none, recursively tile the parent and set only the child's split dimension to parent dimension. If a neighbor exists, check it can split, using first tiled leaf for the minimum check. Assign the left/top default half to the converted cell and right/bottom half to the neighbor **even if the converted cell is later in child order**. Set cross dimension from parent. Clear floating flag only on success, put pane at z-tail, optionally set active, fix offsets/panes and emit layout event. No tree insertion or pane-list reorder. The helper's zoom rejection is normally bypassed by executor U. (`../.ref/tmux/cmd-find.c:987–1021`, `../.ref/tmux/cmd-join-pane.c:37–65,380–417,464–482`, `../.ref/tmux/layout.c:648–689,1298–1363,2003–2059`)

### Moving, resizing and transferring

| Operation | Geometry and side effects |
| --- | --- |
| `move-pane -P`, `-z`, `-X/-Y`, `-U/-D/-L/-R` | Requires a currently floating target. `-M` wins, then `-P`, then `-z`, then coordinate/direction mode. Named positions cover nine edge/center combinations plus four quadrant centers (centre and center spellings where used). Use pad for low edge, size−content−pad for high edge, (size−content)/2 for center, or size/4 or 3×size/4 minus content/2 for quadrants, with C truncation. `front` moves to z-head. `back` inserts before first hidden-aware nonfloat or at tail. `forward` crosses the nearest previous pane with a current cell, including a tile. `backward` crosses nearest next pane with a current cell only if floating. `forward-loop` wraps to back, `backward-loop` to head. Numeric z parses [0,UINT_MAX], removes target, counts visible floats until desired index or the first hidden-aware nonfloat, then inserts before stop or at tail. Named/z success always emits layout event. Coordinates accept target expansion and percent of window in [−window,window], then add border pad on explicitly set axes. U,D,L,R apply signed adjustments thereafter in that order (default 1), checking all before writing. No screen clamp. An actual coordinate change fixes panes and emits layout event. (`../.ref/tmux/cmd-join-pane.c:68–273,341–376,441–461`) |
| `resize-pane` float | Absolute x then y parses number/percentage **without** format expansion, range [0,10000], based on window extent. y may add 1 when effective window-wide top/bottom status and actual position meet the following test. For top status, add 1 iff actual y=1. For bottom status, add 1 iff actual y+actual height=window height−1. The C guard also excludes INT_MAX, outside the accepted argument range. In each absolute setter a bordered size of at least 3 loses 2, size 1 or 2 stays as given, and size 0 errors. Relative U,D,L,R apply signed amount to dimension, even for U/L. Opposite-edge mode moves the offset by minus amount. **Opposite latches** when U or L is seen. Later D/R in the same call inherit it. Reject resulting unsigned dimension outside [1,10000]. No clamp to window or rollback on later parse/error. Final fix copies geometry only on success, so printer and pane observations can temporarily disagree. (`../.ref/tmux/cmd-resize-pane.c:94–190`, `../.ref/tmux/layout.c:905–974`, `../.ref/tmux/arguments.c:975–993`) |
| Window resize | Clamp each current float independently using requested dimensions (before raising window size to the layout minimum). Size greater than available window−2×pad is reduced to max(1,available), with available floored at zero. If high-edge test then exceeds window, place offset at pad if size+2×pad ≥ extent, otherwise extent−size−pad. This C test uses unsigned size/extent arithmetic with signed offsets as written. No separate low-edge clamp. A sole floating root bypasses tiled resize and does only clamp and fix. Panes beyond the screen can otherwise persist until a window resize. (`../.ref/tmux/layout.c:773–869`, `../.ref/tmux/resize.c:48–77`) |
| Mouse | Move -M selects/raises the floating mouse pane for a matching client session and adds the mouse delta (status-adjusted). It fixes panes and redraws on motion. Resize -M dispatches tiled border drag or floating drag and selects/raises the latter. A floating top-border drag moves the pane. Side and bottom drags resize dimensions and selected corners change both dimensions. Bounds use actual pane dimensions and reserved scrollbar side, while edits write cell geometry. Left/top corner placement uses mouse coordinate+1 for that side. The floating drag geometry below gives each branch's guards and edits. Successful floating drags have fix/resize events without a direct layout event. (`../.ref/tmux/cmd-join-pane.c:275–338`, `../.ref/tmux/cmd-resize-pane.c:193–353,356–419`, `../.ref/tmux/window.c:1702–1740`) |
| Explicit `swap-pane` | Accepts float/float and tile/float pairs. Exchange cell owners (and therefore floating geometry, flag and saved float rectangle), pane-list slots and z slots. Pane flags such as FLOATOVERZOOM follow the pane identity. Same-window nondetached selects the old destination identity in its new cell. Detached sequentially tests source active==source, then destination active==destination after that first call. Cross-window nondetached activates the incoming pane in source then destination. Directional `-D/-U` refuses a floating destination and skips floats in its cyclic source search. (`../.ref/tmux/cmd-swap-pane.c:45–209`) |
| Break, join, kill | Ordinary break of a float among several panes yields a new full-window tiled leaf in the destination window, with pane identity preserved. A lone float is relinked with its window and stays floating. Join of a floating source to a distinct tiled destination makes source occupy a reserved tiled cell. A distinct floating destination fails at tiled reservation after both unzooms. Explicit ordinary join/break/swap modal veto is before unzoom. Killing a float removes its cell and z/list entry like any pane, with no tiled size transfer from the float. Kill and lost-modal selection follow A. A former float's pane-level flag survives reassignment. (`../.ref/tmux/cmd-break-pane.c:106–208`, `../.ref/tmux/cmd-join-pane.c:464–536`, `../.ref/tmux/layout.c:692–749,1532–1548,1649–1652`, `../.ref/tmux/server-fn.c:221–235`, `../.ref/tmux/window.c:1185–1235`) |
| Presets and spread | `select-layout` unzooms before applying. Presets count tiles only and return early for at most one. Even layouts put every cell under the new root in pane-list order but only reset/spread tile dimensions. Main/mirrored with one other tile link floats at root in pane-list order. With several other tiles floats are included in the other subnode, preserving their absolute rectangle. Tiled grid populates rows with tiles and appends floats at root. `-E` can spread above a float by visiting its parent and ancestors. Rotation acts on all pane slots, including floating cells. (`../.ref/tmux/cmd-select-layout.c:84–110`, `../.ref/tmux/layout-set.c:126–203,218–611,614–734`, `../.ref/tmux/layout.c:1553–1635`, `../.ref/tmux/cmd-rotate-window.c:55–113`) |

Border/status choices are window-or-pane options. Tile border lines use window scope. Floats use pane scope with inheritance. All choices except `none` give one cell of float border pad (including `spaces`). `top-floating` and `bottom-floating` map to off for tiles and top/bottom for floats. Floats with no border have no status line, and floating status does not consume a content row. Modes with HIDE_PANE_STATUS suppress it for a zoomed pane. Scrollbars, position and scrollbar style affect the geometry cache as in A. Border format/style and default key bindings control UI only. Window size, aggressive resize, and tiled preset options affect the underlying tiling/resize calls. Float defaults come directly from the geometry initializer and parser. (`../.ref/tmux/options-table.c:66–79,1264–1269,1543–1684,1821–1830`, `../.ref/tmux/window.c:2601–2630,2896–2952`, `../.ref/tmux/layout.c:437–472,1727–1815`, `../.ref/tmux/screen-redraw.c:678–731`, `../.ref/tmux/key-bindings.c:68–82,398–399,479–498`)


#### Floating drag geometry

Use the event's current and previous coordinates plus viewport offsets. For each y separately, subtract the client status height if status starts at 0 and the coordinate is at or after that height. If status starts at a positive row and the coordinate is at or past it, use status start−1. The mouse pane resolver uses event pane ID or active for −1, checks window membership, and refuses another pane while modal. A missing mouse pane clears the installed move/resize callback. The move callback adds current minus previous offsets to cell x/y, fixes panes and redraws if a coordinate changed. (`../.ref/tmux/cmd.c:817–841`, `../.ref/tmux/cmd-join-pane.c:275–338`, `../.ref/tmux/cmd-resize-pane.c:193–221,232–271`)

For floating resize use content cache (cx,cy,cw,ch) for edge detection. Left=cx−1, right=cx+cw, top=cy−1, bottom=cy+ch. Extend left or right for a reserved scrollbar by width+pad on its side. Let (X,Y) be new and (LX,LY) old event coordinates after conversion, and (gx,gy,gw,gh) cell geometry. Table order is dispatch order. Unlisted quantities keep their old values. A successful edit fixes pane caches and redraws, including window borders. (`../.ref/tmux/cmd-resize-pane.c:248–353`)

| Old event hits | Cell update |
| --- | --- |
| Top left (LX=left or left+1, LY=top) | width=max(1,gw+LX−X), height=max(1,gh+LY−Y), x=X+1, y=Y+1. |
| Top right (LX=right or right+1, LY=top) | width=max(1,X−gx), height=max(1,gh+LY−Y), y=Y+1. |
| Bottom left (LX=left or left+1, LY=bottom) | width=max(1,gw+LX−X), height=Y−gy, x=X+1. Discard if height<1. |
| Bottom right (LX=right or right+1, LY=bottom) | width=max(1,X−gx), height=max(1,Y−gy). |
| Right (LX=right) | width=X−gx. Discard if width<1. |
| Left (LX=left) | width=gw+LX−X, x=X+1. Discard if width<1. |
| Bottom (LY=bottom) | height=Y−gy. Discard if height<1. |
| Top (LY=top) | x=gx+X−LX, y=Y+1. |

### Targets, ranks and serialization

- IDs, pane indexes, signed cyclic offsets and last-stack head can resolve both hidden and floating panes. The mark is independently looked up by membership, so an existing mark can name a hidden pane. Positions top/bottom/left/right/corners use middle coordinates for unnamed axes, edges shifted for tiled top/bottom pane status, and then point hit-test. A modal is exclusive even at points outside it (no result). Otherwise try visible floats in z order before tiled status/borders. Float content with no border is half-open, with border includes a cell on each side. Hit rectangles include reserved scrollbar area. (`../.ref/tmux/cmd-find.c:59–75,555–659,684–704,1058–1066`, `../.ref/tmux/server.c:85–103`, `../.ref/tmux/window.c:650–676,849–967,1239–1273,2194–2213`)
- Direction words use the active pane's **actual** rectangle at lookup time. No visibility, z, floating or modal filter in any of the four candidate loops. Exclude reference pane. Use the exclusive far edge, defined as start+size. Left/up require candidate far edge plus 1 equal reference near edge. Right/down require candidate near edge equal reference far edge plus 1. Apply the window wrap rules below. Left wraps reference x=0 to width+1. Right wraps reference far+1≥width to 0. Up maps y=1 to height+1 for top status, y=0 to height for bottom and height+1 for off. Down wraps far+1≥height to 1 for top or 0 for off, and ≥height−1 to 0 for bottom. In the orthogonal axis C tests candidate start or inclusive end in [ref start,ref start+ref size], or strict span of that interval. Use scrollbar-inclusive rectangles except down's reference orthogonal x interval uses actual content directly. Choose greatest active point, first pane-list entry on ties. These functions can return a float exactly adjacent or a cached hidden pane while zoomed. The subsequent command decides whether to unzoom/raise. (`../.ref/tmux/cmd-find.c:607–627`, `../.ref/tmux/window.c:2172–2441`)
- `pane_floating_flag` reflects current cell or 0 if hidden. `pane_modal_flag` is pointer equality. `pane_z` counts currently floating entries before the pane plus 1 if the pane itself is nonfloating. A tiled pane can therefore report 1 even when there are no floats, and a hidden former float counts as nonfloating. `list-panes` defaults to pane-list order with no visibility filtering. Its built-in template includes x,y,z only for current floats. `-O z` sorts by that rank, then title. (`../.ref/tmux/format.c:1093–1128,2789–2829`, `../.ref/tmux/window.c:1293–1310,2955–2961`, `../.ref/tmux/cmd-list-panes.c:109–166`, `../.ref/tmux/sort.c:39–60,205–248,371–393,562–582`)
- Edge formats use the actual rectangle for both kinds of pane. `pane_at_left` tests x=0 and `pane_at_right` tests x+width=window width. `pane_at_top` tests y=1 with effective top status, else 0. `pane_at_bottom` tests y+height=window height−1 with effective bottom status, else window height. For a hidden float the current-pane status helper treats it as nonfloating. (`../.ref/tmux/format.c:1235–1275,2220–2242`, `../.ref/tmux/window.c:2929–2961`)
- **V2 dump** writes compact `{"V":2,"L":...}`. Nodes use ordered keys t,w,h,x,y,c, with t=h for left/right, v for top/bottom. Leaves use t=p,w,h,x,y, then a:true for current active or l for zero-based current last-stack rank if present, then i (pane-base-index plus current pane-list rank), optional z, then I (percent-prefixed pane ID as a string). Geometry is the **cell's**. z appears iff the dumped cell is floating. For this rank, use z-list order and count floating cells from the corresponding root generation (saved pointers for a saved cell, current otherwise). If dumping saved and active is the zoom target with a saved floating cell, give active z=0 and start other counts at 1, then count all preceding saved floats as written, even if the active saved float lies earlier in z-order. No modal, over-zoom flag, current visibility or `fg` key. Null/invalid layouts yield no JSON value. (`../.ref/tmux/layout-custom.c:282–308,310–399`, `../.ref/tmux/window.c:1276–1324`)
- **V1 dump** recursively drops floats and collapses zero/one-child nodes, resets offsets to zero if result is a leaf, prints geometry as `WxH,x,y` plus numeric pane ID on leaves and braces for horizontal or brackets for vertical children. Prefix four lowercase hex digits and comma, using a 16-bit accumulator rotated right by one before adding each byte. No tiles or a null root gives `0000,`. A V1 apply counts only existing tiles and retains float cells, assigning new tiled cells in pane-list order and appending retained floats at the new root (wrap a leaf in v first). A V1 layout trimmed down to a zero-child branch can still be installed beside a tiled sibling. The V1 projection prunes the empty branch, while a V2 dump of that tree fails at its child-count check and the format expands to empty. (`docs/spec/layout-json.md:146–151`, `../.ref/tmux/layout-custom.c:268–308,343–399,402–505,536–553,614–643,688–722,751–816`)
- **V2 apply** treats presence of z as FLOATING, accepts signed offsets within ±10000 and dimensions 1–10000, requires distinct i/z/l ranks where present, ignores I and uses ascending i to assign existing panes in pane-list order. Too many cells trims through last child recursively with no preference for floating, dropping its context. Top-level correction and size consistency ignore floating branches without a tile. A layout with no tiles skips the direct window size write. After assignment and fix, remove new floats from z-list and prepend them by descending z (yielding ascending ranks), set active via normal setter when a:true, then replace last stack from l ranks. Z or a metadata does not set pane-level modal/over-zoom flags or window zoom. On parse error, selection has already unzoomed. (`../.ref/tmux/layout-custom.c:556–729,733–749,970–1086,1133–1254`, `../.ref/tmux/cmd-select-layout.c:84–98,131–153`)

## Derived observations

Run each case on a separate freshly initialized server with no user config, attached client, installed hooks, or external pane exits. `S` is `new-session -d -x 80 -y 24 -s z 'exec sleep 3600'`. All named setup commands below run after S in the listed order, separately from the probe. Assume S starts successfully and retains its process. `-E` on later pane/window creates avoids child input, launch and exits. Pane IDs start at %0, pane-base-index is 0, pane-border-status and scrollbars are off, and lines are single. Detached sizing uses 80×24, including for additional windows. (`../.ref/tmux/cmd-new-session.c:215–305`, `../.ref/tmux/resize.c:289–337`, `../.ref/tmux/window.c:58–63,1148–1181,1436–1458`, `../.ref/tmux/spawn.c:197–232,350–371,458–463,587–613`, `../.ref/tmux/cmd-new-window.c:150–161`, `../.ref/tmux/options-table.c:1567–1574,1603–1617,1637–1642`)

Run the probe, then issue the observer as a **separate non-control command**, including after a failed probe. Unless stated otherwise, observe window `z:0`. For A the observer is `list-panes -t z:0 -F '#{pane_id}:#{pane_left},#{pane_top},#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}'`. For B append `:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}` inside that format. This gives compact V2 JSON and retains the default pane-list order. The code blocks are observer stdout only. The observer and field rules apply to every case below. (`../.ref/tmux/cmd-queue.c:748–757`, `../.ref/tmux/cmd-list-panes.c:95–109,141–166`, `../.ref/tmux/sort.c:39–60,371–393,562–582`, `../.ref/tmux/format.c:857–897,1102–1128,2208–2220,2436–2452,2518–2527,2686–2693,2780–2829,3428–3438`, `../.ref/tmux/window.c:1276–1324`, `../.ref/tmux/layout-custom.c:282–399`)

| Setup | Commands after S |
| --- | --- |
| H | `split-window -h -E -t %0` |
| HD | `split-window -h -d -E -t %0` |
| Z | H, then `resize-pane -Z -t %1` |
| Z0 | HD, then `resize-pane -Z -t %0` |
| ZW | Z, then `new-window -d -E -t z:1` |
| F | `new-pane -E -t %0` |
| FF | F, then `new-pane -E -t %0` |
| C | `new-pane -d -E -x 20 -y 10 -X 0 -Y 0 -t %0` |
| T | F, then `move-pane -P center -t %1`, then `join-pane -s %1 -t %1` |
| FZ | F, then `resize-pane -Z -t %0` |
| FS | `break-pane -W -s %0` |
| M | `new-pane -O -d -E -t %0` |
| O | Z, then `new-pane -A -E -t %1` |
| OM | O, then `move-pane -X 10 -t %2` |
| J | HD, then `new-pane -E -d -B none -x 12 -y 4 -X 41 -Y 3 -t %0`, then `select-pane -t %2`, then `select-pane -t %0` |

The setup geometry follows split sizes and attachment, default floating geometry, focus and zoom as above. (`../.ref/tmux/layout.c:1338–1363,1414–1495,1503–1527,1727–1830`, `../.ref/tmux/spawn.c:587–613`, `../.ref/tmux/window.c:971–1018,1148–1181`, `../.ref/tmux/cmd-join-pane.c:95–99,380–415`)

### A. Zoom cases

**DERIVED A01** · S → `resize-pane -Z -t %0`. The toggle succeeds at command level although zoom returns −1. (`../.ref/tmux/window.c:971–1078`, `../.ref/tmux/cmd-resize-pane.c:71–96`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}
```

**DERIVED A02** · H → `resize-pane -Z -t %1`. (`../.ref/tmux/window.c:971–1078`, `../.ref/tmux/cmd-resize-pane.c:71–96`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A03** · H → `resize-pane -Z -t %0`. (`../.ref/tmux/window.c:971–1078`, `../.ref/tmux/cmd-resize-pane.c:71–96`)

```text
%0:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
%1:41,0:39x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
```

**DERIVED A04** · Z → `resize-pane -Z -t %0`. A hidden target toggles the window off. (`../.ref/tmux/window.c:971–1078`, `../.ref/tmux/cmd-resize-pane.c:71–96`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:41,0:39x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A05** · Z → `resize-pane -T -Z -t %1`. History trimming takes precedence. (`../.ref/tmux/window.c:971–1078`, `../.ref/tmux/cmd-resize-pane.c:71–96`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A06** · Z → `resize-pane -x 23 -t %0`. (`../.ref/tmux/cmd-resize-pane.c:94–114,184–190`, `../.ref/tmux/layout.c:874–903,978–1028,1067–1101`)

```text
%0:0,0:23x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":23,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":56,"h":24,"x":24,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:24,0:56x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":23,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":56,"h":24,"x":24,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A07** · Z → `resize-pane -x nope -t %0`. ERROR after unzoom. (`../.ref/tmux/cmd-resize-pane.c:94–104`, `../.ref/tmux/window.c:1022–1078`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:41,0:39x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A08** · Z → `select-pane -t %0`. (`../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/window.c:755–786,1082–1145`)

```text
%0:0,0:40x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
%1:41,0:39x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
```

**DERIVED A09** · Z → `select-pane -Z -t %0`. (`../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/window.c:755–786,1082–1145`)

```text
%0:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
%1:41,0:39x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
```

**DERIVED A10** · Z → `select-pane -Z -t %1`. (`../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/window.c:755–786,1082–1145`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A11** · HD → `select-pane -Z -t %1`. Visible selection leaves the window plain. (`../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/window.c:755–786,1082–1145`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:41,0:39x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A12** · Z → `select-pane -R -t %1`. The lookup cycle rezooms before the final selection unzooms. (`../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/window.c:755–786,1082–1145`, `../.ref/tmux/window.c:2394–2441`)

```text
%0:0,0:40x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
%1:41,0:39x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
```

**DERIVED A13** · Z → `select-pane -R -Z -t %1`. (`../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/window.c:755–786,1082–1145`, `../.ref/tmux/window.c:2394–2441`)

```text
%0:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
%1:41,0:39x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
```

**DERIVED A14** · Z → `select-pane -U -t %1`. No vertical candidate, but the lookup cycle still runs. (`../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/window.c:755–786,1082–1145`, `../.ref/tmux/window.c:2220–2277`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A15** · Z → `select-pane -t 'z:0.{left}'`. The current full-window pane owns the hit. (`../.ref/tmux/cmd-find.c:646–659`, `../.ref/tmux/window.c:849–967`, `../.ref/tmux/cmd-select-pane.c:274–278`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A16** · Z → `select-pane -Z -t 'z:0.{right-of}'`. The cached hidden left pane wins after wrap. (`../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/window.c:755–786,1082–1145`, `../.ref/tmux/cmd-find.c:622–626`, `../.ref/tmux/window.c:2394–2441`)

```text
%0:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
%1:41,0:39x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
```

**DERIVED A17** · Z → `select-pane -t 'z:0.{left-of}'`. ERROR at resolution. The hidden pane's right edge plus one is 41. The lookup requires 81. (`../.ref/tmux/cmd-find.c:617–621`, `../.ref/tmux/cmd-queue.c:618–625`, `../.ref/tmux/window.c:2342–2389`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A18** · Z → `last-pane -t z:0`. (`../.ref/tmux/cmd-select-pane.c:165–204`, `../.ref/tmux/window.c:755–786,1108–1145`)

```text
%0:0,0:40x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
%1:41,0:39x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"}]}}
```

**DERIVED A19** · Z0 → `last-pane -Z -t z:0`. The two-pane fallback works with an empty history. (`../.ref/tmux/cmd-select-pane.c:165–204`, `../.ref/tmux/window.c:755–786,1108–1145`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A20** · Z → `last-pane -d -Z -t z:0`. Disables input on the last pane without selecting it. (`../.ref/tmux/cmd-select-pane.c:165–204`, `../.ref/tmux/window.c:755–786,1108–1145`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A21** · Z → `split-window -E -t %0`. (`../.ref/tmux/cmd-split-window.c:100–179,288–297`, `../.ref/tmux/layout.c:1338–1363,1414–1495,1640–1694`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1108–1145,1148–1179`)

```text
%0:0,0:40x12:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}
%2:0,13:40x11:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}
%1:41,0:39x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}
```

**DERIVED A22** · Z → `split-window -Z -E -t %0`. (`../.ref/tmux/cmd-split-window.c:100–179,288–297`, `../.ref/tmux/layout.c:1338–1363,1414–1495,1640–1694`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1108–1145,1148–1179`)

```text
%0:0,0:40x12:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}
%2:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}
%1:41,0:39x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}
```

**DERIVED A23** · H → `split-window -d -Z -E -t %0`. A plain starting window zooms the old active pane. The new hidden pane kept its initial actual rectangle. (`../.ref/tmux/cmd-split-window.c:100–179,288–297`, `../.ref/tmux/layout.c:1338–1363,1414–1495,1640–1694`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1108–1145,1148–1179`)

```text
%0:0,0:40x12:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":2,"I":"%1"}]}}
%2:0,0:80x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":2,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":2,"I":"%1"}]}}
```

**DERIVED A24** · H → `new-pane -L -Z -E -t %0`. (`../.ref/tmux/cmd-split-window.c:100–179,288–297`, `../.ref/tmux/layout.c:1338–1363,1414–1495,1640–1694`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1108–1145,1148–1179`)

```text
%0:0,0:40x12:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}
%2:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}
%1:41,0:39x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"v","w":40,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":12,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%2"}]},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":2,"I":"%1"}]}}
```

**DERIVED A25** · Z → `swap-pane -s %0 -t %1`. (`../.ref/tmux/cmd-swap-pane.c:73–118,123–209`, `../.ref/tmux/window.c:755–786,1108–1145`)

```text
%1:0,0:40x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%0"}]}}
%0:41,0:39x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%0"}]}}
```

**DERIVED A26** · Z → `swap-pane -Z -s %0 -t %1`. (`../.ref/tmux/cmd-swap-pane.c:73–118,123–209`, `../.ref/tmux/window.c:755–786,1108–1145`)

```text
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%0"}]}}
%0:41,0:39x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%0"}]}}
```

**DERIVED A27** · Z → `swap-pane -Z -d -s %0 -t %1`. (`../.ref/tmux/cmd-swap-pane.c:73–118,123–209`, `../.ref/tmux/window.c:755–786,1108–1145`)

```text
%1:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%0"}]}}
%0:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%0"}]}}
```

**DERIVED A28** · H → `rotate-window -D -Z -t z:0`. (`../.ref/tmux/cmd-rotate-window.c:55–113`, `../.ref/tmux/window.c:755–786,1108–1145`)

```text
%1:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%0"}]}}
%0:41,0:39x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%0"}]}}
```

**DERIVED A29** · Z → `rotate-window -D -Z -t z:0`. (`../.ref/tmux/cmd-rotate-window.c:55–113`, `../.ref/tmux/window.c:755–786,1108–1145`)

```text
%1:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%0"}]}}
%0:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%0"}]}}
```

**DERIVED A30** · Z → `join-pane -s %1 -t %0`. (`../.ref/tmux/cmd-join-pane.c:464–538`, `../.ref/tmux/layout.c:692–749,1414–1495,1532–1548`)

```text
%0:0,0:80x12:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]}}
%1:0,13:80x11:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A31** · Z → `join-pane -s %1 -t %1`. ERROR after unzoom. (`../.ref/tmux/cmd-join-pane.c:464–538`, `../.ref/tmux/layout.c:692–749,1414–1495,1532–1548`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:41,0:39x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A32** · Z → `break-pane -d -s %1 -t z:1`. Both windows survive. (`../.ref/tmux/cmd-break-pane.c:106–191`, `../.ref/tmux/layout.c:692–749,754–761`, `../.ref/tmux/window.c:1185–1225`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}
```

At `z:1` the same observer prints:

```text
%1:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%1"}}
```

**DERIVED A33** · Z → `break-pane -W -s %1`. ERROR without unzoom. (`../.ref/tmux/cmd-break-pane.c:50–65,106–112`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A34** · Z → `kill-pane -t %1`. (`../.ref/tmux/cmd-kill-pane.c:49–92`, `../.ref/tmux/server-fn.c:221–235`, `../.ref/tmux/layout.c:692–749`, `../.ref/tmux/window.c:1185–1235`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}
```

**DERIVED A35** · Z → `kill-pane -a -t %0`. (`../.ref/tmux/cmd-kill-pane.c:49–92`, `../.ref/tmux/server-fn.c:221–235`, `../.ref/tmux/layout.c:692–749`, `../.ref/tmux/window.c:1185–1235`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}
```

**DERIVED A36** · Z → `kill-pane -a -f 0 -t %1`. The filter matches no victim. The explicit unzoom still happens. (`../.ref/tmux/cmd-kill-pane.c:49–92`, `../.ref/tmux/server-fn.c:221–235`, `../.ref/tmux/layout.c:692–749`, `../.ref/tmux/window.c:1185–1235`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:41,0:39x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A37** · Z → `select-layout -t %1 even-vertical`. (`../.ref/tmux/cmd-select-layout.c:84–153`, `../.ref/tmux/layout-set.c:73–123,154–203`)

```text
%0:0,0:80x12:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]}}
%1:0,13:80x11:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A38** · Z → `select-layout -t %1 nonsense`. ERROR after unzoom. (`../.ref/tmux/cmd-select-layout.c:84–153`, `../.ref/tmux/layout-set.c:73–123,154–203`, `../.ref/tmux/layout-custom.c:1097–1110`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:41,0:39x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A39** · Z → `next-layout -t z:0`. (`../.ref/tmux/cmd-select-layout.c:84–153`, `../.ref/tmux/layout-set.c:73–123,154–203`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:41,0:39x24:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A40** · Z → `resize-window -t z:0 -x 83 -y 26`. The horizontal growth goes left, right, left. (`../.ref/tmux/cmd-resize-window.c:58–114`, `../.ref/tmux/resize.c:48–83,359–422`, `../.ref/tmux/layout.c:572–631,816–869`)

```text
%0:0,0:42x26:0:1:{"V":2,"L":{"t":"h","w":83,"h":26,"x":0,"y":0,"c":[{"t":"p","w":42,"h":26,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":26,"x":43,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:83x26:1:1:{"V":2,"L":{"t":"h","w":83,"h":26,"x":0,"y":0,"c":[{"t":"p","w":42,"h":26,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":26,"x":43,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A41** · Z → `resize-window -t z:0 -x 80 -y 24`. The same-size call still cycles zoom. (`../.ref/tmux/cmd-resize-window.c:58–114`, `../.ref/tmux/resize.c:48–83,359–422`, `../.ref/tmux/layout.c:572–631,816–869`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A42** · ZW → `select-window -t z:1`. The observer explicitly addresses the old window. (`../.ref/tmux/cmd-select-window.c:126–149`, `../.ref/tmux/session.c:504–525`, `../.ref/tmux/resize.c:359–422`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

**DERIVED A43** · Z → `select-pane -m -t %0`. A hidden pane cannot be freshly marked by this path. (`../.ref/tmux/cmd-select-pane.c:84–102,206–207`, `../.ref/tmux/window.c:2109–2114`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}
```

### B. Floating-pane cases

**DERIVED B01** · S → `new-pane -E -t %0`. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B02** · F → `new-pane -E -t %0`. Same tiled anchor, so the second float precedes the first in the tree but follows it in the pane list. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"a":true,"i":2,"z":0,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"}]}}:0:0,0:3:0
%1:4,2:40x6:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"a":true,"i":2,"z":0,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"}]}}:1:4,2:1:0
%2:8,4:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"a":true,"i":2,"z":0,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"}]}}:1:8,4:0:0
```

**DERIVED B03** · S → `new-pane -b -E -t %0`. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`)

```text
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":1,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":0,"z":0,"I":"%1"}]}}:1:4,2:0:0
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":1,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":0,"z":0,"I":"%1"}]}}:0:0,0:2:0
```

**DERIVED B04** · S → `new-pane -E -x 50% -y 50% -X 50% -Y 25% -t %0`. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/arguments.c:995–1061`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":38,"h":10,"x":41,"y":7,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:41,7:38x10:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":38,"h":10,"x":41,"y":7,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:41,7:0:0
```

**DERIVED B05** · S → `new-pane -B none -E -x 20 -y 10 -X 0 -Y 0 -t %0`. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":20,"h":10,"x":0,"y":0,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:0,0:20x10:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":20,"h":10,"x":0,"y":0,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:0,0:0:0
```

**DERIVED B06** · S → `new-pane -E -x 2 -t %0`. ERROR. The explicit bordered width becomes zero. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}:0:0,0:1:0
```

**DERIVED B07** · S → `new-pane -L -E -t %0`. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/layout.c:1338–1363,1414–1495,1640–1694`)

```text
%0:0,0:80x12:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]}}:0:0,0:1:0
%1:0,13:80x11:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]}}:0:0,13:1:0
```

**DERIVED B08** · S → `new-pane -L -O -E -t %0`. ERROR before reserving a cell. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}:0:0,0:1:0
```

**DERIVED B09** · F → `new-pane -L -E -t %1`. ERROR: cannot reserve a tiled split against the float. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/layout.c:1640–1652`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B10** · S → `new-pane -O -d -E -t %0`. Modal wins over detach. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:1
```

**DERIVED B11** · M → `new-pane -O -E -t %0`. ERROR before reserving another modal. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:1
```

**DERIVED B12** · M → `select-pane -t %0`. Modal veto leaves focus. (`../.ref/tmux/cmd-select-pane.c:189–202,224–290`, `../.ref/tmux/window.c:755–786,798–845`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:1
```

**DERIVED B13** · S → `new-pane -Z -E -t %0`. The window remains plain. The float has its initial actual rectangle because SPAWN_ZOOM skipped its fix. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:0,0:80x24:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:0,0:0:0
```

**DERIVED B14** · F → `split-window -h -l 2 -E -t %1`. The requested split size is ignored. Right-edge overflow repartitions both floats. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/layout.c:1834–1955`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":35,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"},{"t":"p","w":35,"h":6,"x":41,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:3:0
%1:4,2:35x6:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":35,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"},{"t":"p","w":35,"h":6,"x":41,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:4,2:1:0
%2:41,2:35x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":35,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"},{"t":"p","w":35,"h":6,"x":41,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:41,2:0:0
```

**DERIVED B15** · F → `split-window -E -t %1`. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/layout.c:1834–1955`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":10,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:3:0
%1:4,2:40x6:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":10,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:4,2:1:0
%2:4,10:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":10,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:4,10:0:0
```

**DERIVED B16** · F → `split-window -b -E -t %1`. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/layout.c:1834–1955`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":2,"x":4,"y":6,"l":0,"i":2,"z":1,"I":"%1"},{"t":"p","w":40,"h":2,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%2"}]}}:0:0,0:3:0
%2:4,2:40x2:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":2,"x":4,"y":6,"l":0,"i":2,"z":1,"I":"%1"},{"t":"p","w":40,"h":2,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%2"}]}}:1:4,2:0:0
%1:4,6:40x2:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":2,"x":4,"y":6,"l":0,"i":2,"z":1,"I":"%1"},{"t":"p","w":40,"h":2,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%2"}]}}:1:4,6:1:0
```

**DERIVED B17** · F → `split-window -f -E -t %1`. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/layout.c:1834–1955`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"},{"t":"p","w":72,"h":12,"x":4,"y":10,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:3:0
%1:4,2:40x6:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"},{"t":"p","w":72,"h":12,"x":4,"y":10,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:4,2:1:0
%2:4,10:72x12:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":1,"I":"%1"},{"t":"p","w":72,"h":12,"x":4,"y":10,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:4,10:0:0
```

**DERIVED B18** · F → `split-window -d -Z -E -t %1`. Detached floating split also skips the new actual rectangle and immediate pop. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/layout.c:1834–1955`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":10,"i":2,"z":0,"I":"%2"}]}}:0:0,0:3:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":10,"i":2,"z":0,"I":"%2"}]}}:1:4,2:1:0
%2:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":10,"i":2,"z":0,"I":"%2"}]}}:1:0,0:0:0
```

**DERIVED B19** · F → `resize-pane -x 20 -y 10 -t %1`. (`../.ref/tmux/cmd-resize-pane.c:94–190`, `../.ref/tmux/layout.c:419–485,905–974`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":18,"h":8,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:18x8:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":18,"h":8,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B20** · F → `resize-pane -x 1 -y 2 -t %1`. The absolute setters keep sizes below 3 as supplied. (`../.ref/tmux/cmd-resize-pane.c:94–190`, `../.ref/tmux/layout.c:419–485,905–974`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":1,"h":2,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:1x2:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":1,"h":2,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B21** · F → `resize-pane -L-4 -t %1`. (`../.ref/tmux/cmd-resize-pane.c:94–190`, `../.ref/tmux/layout.c:419–485,905–974`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":36,"h":6,"x":8,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:8,2:36x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":36,"h":6,"x":8,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:8,2:0:0
```

**DERIVED B22** · F → `resize-pane -U2 -D3 -L4 -R5 -t %1`. The opposite bit remains set for D and R. (`../.ref/tmux/cmd-resize-pane.c:94–190`, `../.ref/tmux/layout.c:419–485,905–974`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":49,"h":11,"x":-5,"y":-3,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:-5,-3:49x11:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":49,"h":11,"x":-5,"y":-3,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:-5,-3:0:0
```

**DERIVED B23** · F → `resize-pane -x 20 -y 0 -t %1`. ERROR. The cell width changed, but the actual width stays 40 until a fix. (`../.ref/tmux/cmd-resize-pane.c:94–190`, `../.ref/tmux/layout.c:419–485,905–974`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":18,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":18,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B24** · F → `move-pane -X-5 -Y50% -t %1`. (`../.ref/tmux/cmd-join-pane.c:68–273,341–376,441–461`, `../.ref/tmux/layout.c:419–485`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":-4,"y":13,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:-4,13:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":-4,"y":13,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:-4,13:0:0
```

**DERIVED B25** · F → `move-pane -P bottom-right -t %1`. (`../.ref/tmux/cmd-join-pane.c:68–273,341–376,441–461`, `../.ref/tmux/layout.c:419–485`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":39,"y":17,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:39,17:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":39,"y":17,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:39,17:0:0
```

**DERIVED B26** · F → `move-pane -D2 -L3 -t %1`. (`../.ref/tmux/cmd-join-pane.c:68–273,341–376,441–461`, `../.ref/tmux/layout.c:419–485`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":1,"y":4,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:1,4:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":1,"y":4,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:1,4:0:0
```

**DERIVED B27** · F → `move-pane -P front -t %0`. ERROR for a tiled target. (`../.ref/tmux/cmd-join-pane.c:68–273,341–376,441–461`, `../.ref/tmux/layout.c:419–485`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B28** · FF → `move-pane -P back -t %2`. Position changes without changing active. (`../.ref/tmux/cmd-join-pane.c:68–273,341–376,441–461`, `../.ref/tmux/layout.c:419–485`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"a":true,"i":2,"z":1,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:0:0,0:3:0
%1:4,2:40x6:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"a":true,"i":2,"z":1,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
%2:8,4:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"a":true,"i":2,"z":1,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:1:8,4:1:0
```

**DERIVED B29** · FF → `move-pane -z 0 -t %1`. (`../.ref/tmux/cmd-join-pane.c:68–273,341–376,441–461`, `../.ref/tmux/layout.c:419–485`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"a":true,"i":2,"z":1,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:0:0,0:3:0
%1:4,2:40x6:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"a":true,"i":2,"z":1,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
%2:8,4:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"a":true,"i":2,"z":1,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:1:8,4:1:0
```

**DERIVED B30** · FF → `select-pane -t %1`. Selection raises the newly selected float. (`../.ref/tmux/cmd-select-pane.c:189–202,224–290`, `../.ref/tmux/window.c:755–786,798–845`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"l":0,"i":2,"z":1,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:3:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"l":0,"i":2,"z":1,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
%2:8,4:40x6:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":8,"y":4,"l":0,"i":2,"z":1,"I":"%2"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:8,4:1:0
```

**DERIVED B31** · C → `select-pane -t 'z:0.{top-left}'`. The float's border covers the corner. (`../.ref/tmux/cmd-select-pane.c:189–202,224–290`, `../.ref/tmux/window.c:755–786,798–845`, `../.ref/tmux/cmd-find.c:646–659`, `../.ref/tmux/window.c:650–676,849–871,930–967`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":18,"h":8,"x":1,"y":1,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:1,1:18x8:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":18,"h":8,"x":1,"y":1,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:1,1:0:0
```

**DERIVED B32** · J → `select-pane -t 'z:0.{right-of}'`. The directly adjacent float wins on active point over the never-selected tiled pane. (`../.ref/tmux/cmd-select-pane.c:189–202,224–290`, `../.ref/tmux/window.c:755–786,798–845`, `../.ref/tmux/cmd-find.c:622–626`, `../.ref/tmux/window.c:2172–2213,2394–2441`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":12,"h":4,"x":41,"y":3,"a":true,"i":2,"z":0,"I":"%2"},{"t":"p","w":39,"h":24,"x":41,"y":0,"i":1,"I":"%1"}]}}:0:0,0:2:0
%1:41,0:39x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":12,"h":4,"x":41,"y":3,"a":true,"i":2,"z":0,"I":"%2"},{"t":"p","w":39,"h":24,"x":41,"y":0,"i":1,"I":"%1"}]}}:0:41,0:2:0
%2:41,3:12x4:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":12,"h":4,"x":41,"y":3,"a":true,"i":2,"z":0,"I":"%2"},{"t":"p","w":39,"h":24,"x":41,"y":0,"i":1,"I":"%1"}]}}:1:41,3:0:0
```

**DERIVED B33** · F → `swap-pane -s %1 -t %0`. (`../.ref/tmux/cmd-swap-pane.c:120–198`, `../.ref/tmux/window.c:1293–1310`)

```text
%1:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%0"}]}}:0:0,0:2:0
%0:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%0"}]}}:1:4,2:0:0
```

**DERIVED B34** · F → `swap-pane -D -t %1`. ERROR on a floating directional target. (`../.ref/tmux/cmd-swap-pane.c:73–99,206–209`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B35** · F → `rotate-window -D -t z:0`. The tiled pane precedes the float in the unchanged z list. (`../.ref/tmux/cmd-rotate-window.c:55–113`, `../.ref/tmux/window.c:1293–1310`)

```text
%1:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%0"}]}}:0:0,0:1:0
%0:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%0"}]}}:1:4,2:0:0
```

**DERIVED B36** · S → `break-pane -W -s %0`. The window now has a floating root. (`../.ref/tmux/cmd-break-pane.c:50–86,106–191`, `../.ref/tmux/layout.c:648–749,754–761,1963–1995`, `../.ref/tmux/window.c:1185–1225`)

```text
%0:4,2:40x6:1:0:{"V":2,"L":{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":0,"z":0,"I":"%0"}}:1:4,2:0:0
```

**DERIVED B37** · H → `break-pane -W -s %0`. (`../.ref/tmux/cmd-break-pane.c:50–86,106–191`, `../.ref/tmux/layout.c:648–749,754–761,1963–1995`, `../.ref/tmux/window.c:1185–1225`)

```text
%0:4,2:40x6:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":0,"z":0,"I":"%0"},{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":1,"I":"%1"}]}}:1:4,2:0:0
%1:0,0:80x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":0,"z":0,"I":"%0"},{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":1,"I":"%1"}]}}:0:0,0:2:0
```

**DERIVED B38** · F → `break-pane -W -s %1`. ERROR: already floating. (`../.ref/tmux/cmd-break-pane.c:50–86,106–191`, `../.ref/tmux/layout.c:648–749,754–761,1963–1995`, `../.ref/tmux/window.c:1185–1225`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B39** · T → `break-pane -W -s %1`. Retiling saved the moved float rectangle. (`../.ref/tmux/cmd-break-pane.c:50–86,106–191`, `../.ref/tmux/layout.c:648–749,754–761,1963–1995`, `../.ref/tmux/window.c:1185–1225`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":20,"y":9,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:20,9:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":20,"y":9,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:20,9:0:0
```

**DERIVED B40** · F → `break-pane -d -s %1 -t z:1`. The surviving source tile and new window both have tiled roots. (`../.ref/tmux/cmd-break-pane.c:50–86,106–191`, `../.ref/tmux/layout.c:648–749,754–761,1963–1995`, `../.ref/tmux/window.c:1185–1225`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}:0:0,0:1:0
```

At `z:1` the same observer prints:

```text
%1:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%1"}}:0:0,0:1:0
```

**DERIVED B41** · FS → `break-pane -d -s %0 -t z:1`. Observe `z:1`. The lone floating pane moves by relinking its window. (`../.ref/tmux/cmd-break-pane.c:50–86,106–191`, `../.ref/tmux/layout.c:648–749,754–761,1963–1995`, `../.ref/tmux/window.c:1185–1225`, `../.ref/tmux/server-fn.c:288–351`)

```text
%0:4,2:40x6:1:0:{"V":2,"L":{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":0,"z":0,"I":"%0"}}:1:4,2:0:0
```

**DERIVED B42** · F → `join-pane -s %1 -t %1`. The converted lower cell receives the larger half. (`../.ref/tmux/cmd-join-pane.c:380–416,464–538`, `../.ref/tmux/layout.c:648–749,1338–1363,1532–1548,2003–2059`)

```text
%0:0,0:80x11:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":11,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":12,"x":0,"y":12,"a":true,"i":1,"I":"%1"}]}}:0:0,0:1:0
%1:0,12:80x12:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":11,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":12,"x":0,"y":12,"a":true,"i":1,"I":"%1"}]}}:0:0,12:1:0
```

**DERIVED B43** · FS → `join-pane -s %0 -t %0`. The floating root becomes a full-window tile. (`../.ref/tmux/cmd-join-pane.c:380–416,464–538`, `../.ref/tmux/layout.c:648–749,1338–1363,1532–1548,2003–2059`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}:0:0,0:1:0
```

**DERIVED B44** · F → `join-pane -s %1 -t %0`. A reserved tiled split, as opposed to the in-place tile conversion. (`../.ref/tmux/cmd-join-pane.c:380–416,464–538`, `../.ref/tmux/layout.c:648–749,1338–1363,1532–1548,2003–2059`)

```text
%0:0,0:80x12:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]}}:0:0,0:1:0
%1:0,13:80x11:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":12,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":11,"x":0,"y":13,"a":true,"i":1,"I":"%1"}]}}:0:0,13:1:0
```

**DERIVED B45** · F → `join-pane -s %0 -t %1`. ERROR: distinct floating destination. (`../.ref/tmux/cmd-join-pane.c:380–416,464–538`, `../.ref/tmux/layout.c:648–749,1338–1363,1532–1548,2003–2059`, `../.ref/tmux/layout.c:1649–1652`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B46** · F → `kill-pane -t %1`. (`../.ref/tmux/server-fn.c:221–235`, `../.ref/tmux/layout.c:692–749,1532–1548`, `../.ref/tmux/window.c:1185–1235`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}:0:0,0:1:0
```

**DERIVED B47** · F → `select-layout -t %0 even-vertical`. There is just one tile. (`../.ref/tmux/cmd-select-layout.c:84–110,120–148`, `../.ref/tmux/layout-set.c:154–165`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B48** · F → `select-layout -t %0 b25d,80x24,0,0,0`. V1 applies to the tile and retains the float. (`../.ref/tmux/layout-custom.c:268–279,614–643,688–722,751–816`, `../.ref/tmux/cmd-select-layout.c:131–148`)

```text
%0:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B49** · F → `select-layout -t %0 '{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":1},{"t":"p","w":10,"h":5,"x":2,"y":3,"a":true,"i":0,"z":0}]}}'`. V2 changes which pane is floating. (`../.ref/tmux/layout-custom.c:614–643,654–722,733–749,1026–1069,1154–1203`)

```text
%0:2,3:10x5:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":10,"h":5,"x":2,"y":3,"a":true,"i":0,"z":0,"I":"%0"}]}}:1:2,3:0:0
%1:0,0:80x24:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":10,"h":5,"x":2,"y":3,"a":true,"i":0,"z":0,"I":"%0"}]}}:0:0,0:2:0
```

**DERIVED B50** · F → `resize-window -x 30 -y 8 -t z:0`. (`../.ref/tmux/cmd-resize-window.c:109–114`, `../.ref/tmux/resize.c:48–84`, `../.ref/tmux/layout.c:773–869`)

```text
%0:0,0:30x8:0:0:{"V":2,"L":{"t":"v","w":30,"h":8,"x":0,"y":0,"c":[{"t":"p","w":30,"h":8,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":28,"h":6,"x":1,"y":1,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:1,1:28x6:1:0:{"V":2,"L":{"t":"v","w":30,"h":8,"x":0,"y":0,"c":[{"t":"p","w":30,"h":8,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":28,"h":6,"x":1,"y":1,"a":true,"i":1,"z":0,"I":"%1"}]}}:1:1,1:0:0
```

**DERIVED B51** · F → `resize-pane -Z -t %1`. The zoom target ceases to be floating in the live tree. (`../.ref/tmux/cmd-resize-pane.c:83–96`, `../.ref/tmux/window.c:971–1145,2955–2973`, `../.ref/tmux/layout-custom.c:310–339`)

```text
%0:0,0:80x24:0:1:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:1:0
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":1,"z":0,"I":"%1"}]}}:0:0,0:1:0
```

**DERIVED B52** · F → `resize-pane -Z -t %0`. The hidden float has floating flag 0 and its cached rectangle. (`../.ref/tmux/cmd-resize-pane.c:83–96`, `../.ref/tmux/window.c:971–1145,2955–2973`, `../.ref/tmux/layout-custom.c:310–339`)

```text
%0:0,0:80x24:1:1:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:0:0,0:1:0
%1:4,2:40x6:0:1:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:0:4,2:1:0
```

**DERIVED B53** · FZ → `resize-pane -x 20 -t %1`. The hidden float forces unzoom before its floating resize. (`../.ref/tmux/cmd-resize-pane.c:94–190`, `../.ref/tmux/layout.c:419–485,905–974`, `../.ref/tmux/cmd-resize-pane.c:83–96`, `../.ref/tmux/window.c:971–1145,2955–2973`, `../.ref/tmux/layout-custom.c:310–339`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":18,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:18x6:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":18,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

**DERIVED B54** · FZ → `join-pane -s %1 -t %1`. Unzoom first, then classify and tile the same pane. (`../.ref/tmux/cmd-join-pane.c:380–416,464–538`, `../.ref/tmux/layout.c:648–749,1338–1363,1532–1548,2003–2059`, `../.ref/tmux/cmd-resize-pane.c:83–96`, `../.ref/tmux/window.c:971–1145,2955–2973`, `../.ref/tmux/layout-custom.c:310–339`)

```text
%0:0,0:80x11:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":11,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":12,"x":0,"y":12,"a":true,"i":1,"I":"%1"}]}}:0:0,0:1:0
%1:0,12:80x12:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":11,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":80,"h":12,"x":0,"y":12,"a":true,"i":1,"I":"%1"}]}}:0:0,12:1:0
```

**DERIVED B55** · Z → `new-pane -E -t %1`. An ordinary new float unzooms. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/cmd-resize-pane.c:83–96`, `../.ref/tmux/window.c:971–1145,2955–2973`, `../.ref/tmux/layout-custom.c:310–339`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%1:41,0:39x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:41,0:2:0
%2:4,2:40x6:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:4,2:0:0
```

**DERIVED B56** · Z → `new-pane -A -E -t %1`. The active float survives over a different zoom target. (`../.ref/tmux/cmd-split-window.c:39–73,100–179,288–297`, `../.ref/tmux/layout.c:1503–1527,1698–1830`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/window.c:1148–1181`, `../.ref/tmux/cmd-resize-pane.c:83–96`, `../.ref/tmux/window.c:971–1145,2955–2973`, `../.ref/tmux/layout-custom.c:310–339`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%1:0,0:80x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%2:4,2:40x6:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:4,2:0:0
```

**DERIVED B57** · O → `move-pane -X 10 -t %2`. Current geometry changes immediately. Saved layout geometry has its previous x. (`../.ref/tmux/cmd-join-pane.c:68–273,341–376,441–461`, `../.ref/tmux/layout.c:419–485`, `../.ref/tmux/cmd-resize-pane.c:83–96`, `../.ref/tmux/window.c:971–1145,2955–2973`, `../.ref/tmux/layout-custom.c:310–339`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%1:0,0:80x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%2:11,2:40x6:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:11,2:0:0
```

**DERIVED B58** · OM → `resize-pane -Z -t %1`. Unzoom writes back the overlay geometry. (`../.ref/tmux/cmd-resize-pane.c:83–96`, `../.ref/tmux/window.c:971–1145,2955–2973`, `../.ref/tmux/layout-custom.c:310–339`)

```text
%0:0,0:40x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":11,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%1:41,0:39x24:0:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":11,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:41,0:2:0
%2:11,2:40x6:1:0:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":11,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:11,2:0:0
```

**DERIVED B59** · O → `select-pane -t %1`. The zoom target is already visible. (`../.ref/tmux/cmd-select-pane.c:189–202,224–290`, `../.ref/tmux/window.c:755–786,798–845`, `../.ref/tmux/cmd-resize-pane.c:83–96`, `../.ref/tmux/window.c:971–1145,2955–2973`, `../.ref/tmux/layout-custom.c:310–339`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%2:4,2:40x6:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":2,"z":0,"I":"%2"}]}}:1:4,2:0:0
```

**DERIVED B60** · O → `kill-pane -t %2`. Removing the over-zoom float rezooms the surviving tile. (`../.ref/tmux/server-fn.c:221–235`, `../.ref/tmux/layout.c:692–749,1532–1548`, `../.ref/tmux/window.c:1022–1145,1185–1235`)

```text
%0:0,0:40x24:0:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}:0:0,0:1:0
%1:0,0:80x24:1:1:{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":40,"h":24,"x":0,"y":0,"l":0,"i":0,"I":"%0"},{"t":"p","w":39,"h":24,"x":41,"y":0,"a":true,"i":1,"I":"%1"}]}}:0:0,0:1:0
```

**DERIVED B61** · O → `resize-window -x 90 -y 30 -t z:0`. The over-zoom active pane stays active while the underlying zoom target remains %1. (`../.ref/tmux/cmd-resize-window.c:109–114`, `../.ref/tmux/resize.c:48–84`, `../.ref/tmux/window.c:983–1016,1082–1105`, `../.ref/tmux/layout.c:572–630,773–869`)

```text
%0:0,0:45x30:0:1:{"V":2,"L":{"t":"h","w":90,"h":30,"x":0,"y":0,"c":[{"t":"p","w":45,"h":30,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":44,"h":30,"x":46,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%1:0,0:90x30:0:1:{"V":2,"L":{"t":"h","w":90,"h":30,"x":0,"y":0,"c":[{"t":"p","w":45,"h":30,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":44,"h":30,"x":46,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:0:0,0:2:0
%2:4,2:40x6:1:1:{"V":2,"L":{"t":"h","w":90,"h":30,"x":0,"y":0,"c":[{"t":"p","w":45,"h":30,"x":0,"y":0,"l":1,"i":0,"I":"%0"},{"t":"p","w":44,"h":30,"x":46,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}:1:4,2:0:0
```

**DERIVED B62** · FZ → `swap-pane -D -Z -t %1`. ERROR after unzoom, followed by restoring zoom. (`../.ref/tmux/cmd-swap-pane.c:80–99,206–209`, `../.ref/tmux/window.c:1108–1145`)

```text
%0:0,0:80x24:1:1:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:0:0,0:1:0
%1:4,2:40x6:0:1:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:0:4,2:1:0
```

**DERIVED B63** · FZ → `swap-pane -D -t %1`. ERROR after unzoom. This push did not arm a pop. (`../.ref/tmux/cmd-swap-pane.c:80–99,206–209`, `../.ref/tmux/window.c:1108–1145`)

```text
%0:0,0:80x24:1:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:0:0,0:2:0
%1:4,2:40x6:0:0:{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"},{"t":"p","w":40,"h":6,"x":4,"y":2,"l":0,"i":1,"z":0,"I":"%1"}]}}:1:4,2:0:0
```

### Additional layout fields in the observations

For A02, with the same geometry and a V1 format client, `window_layout` is `8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1}` and `window_visible_layout` is `b25e,80x24,0,0,1`. With a V2 format client, the A02 visible layout is the following line. For B36 the V1 value of either field is `0000,`. For B56 the V1 values are again A02's two strings. (`../.ref/tmux/format.c:857–897`, `../.ref/tmux/layout-custom.c:268–308,343–399,402–505,536–553`)

```text
{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":1,"I":"%1"}}
```

For B56, the V2 visible layout uses the two live cells and the actual last/active context, so the active marker is on the overlay. B57 leaves that structure intact and changes the visible float x from 4 to 11. (`../.ref/tmux/window.c:983–1016`, `../.ref/tmux/layout.c:1503–1527`, `../.ref/tmux/cmd-join-pane.c:217–227,264–270`, `../.ref/tmux/format.c:881–897`, `../.ref/tmux/layout-custom.c:310–399`)

```text
{"V":2,"L":{"t":"v","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":80,"h":24,"x":0,"y":0,"l":0,"i":1,"I":"%1"},{"t":"p","w":40,"h":6,"x":4,"y":2,"a":true,"i":2,"z":0,"I":"%2"}]}}
```

A22's command events, before the separate observer, are `pane-resized(%1)`, `window-unzoomed`, `window-layout-changed`, `pane-resized(%0)`, `pane-created(%2)`, `window-pane-changed(%2)`, `window-layout-changed`, `window-zoomed`, `window-layout-changed`, `after-split-window`. The new pane begins 80×24, skips the spawn fix under SPAWN_ZOOM, and is already the right size when zoomed. A12's three size changes of %1 are 80→39, 39→80 and 80→39, each preceding the corresponding U/Z layout-event pair, before `window-pane-changed(%0)` and `after-select-pane`. B57 emits a layout change without a pane resize because only x changed. (`../.ref/tmux/cmd-split-window.c:100–111,288–315`, `../.ref/tmux/spawn.c:350–371,587–613`, `../.ref/tmux/cmd-select-pane.c:224–290`, `../.ref/tmux/window.c:755–786,971–1078,1436–1458,1702–1740`, `../.ref/tmux/cmd-join-pane.c:264–270`)

## Lean shape

Keep the existing tiled algorithms and proof vocabulary (`Tmuxspec/Layout/Cell.lean:3–68`, `Tmuxspec/Layout/Run.lean:12–43,53–60`). Add a layout tree for the server with explicit geometry on both branches and leaves and a projection to the tiled `Cell`. Keep the mixed tree authoritative for child order, reinsertion, full-size checks and exact V2 output, including unary and empty nodes. Make a leaf owner optional during reservation. Use signed offsets and unsigned dimension conversion at the C boundaries. Retain the root's dimensions separately from window size, and keep a nullable saved tree across zoom. As an implementation choice, an indexed tree with separate live/saved pane-to-leaf keys can represent the pointer operations and the provisional leaf. A normalized tree with identity-keyed leaves suffices on well-formed command paths. (`../.ref/tmux/tmux.h:1449–1481,1568–1594`, `../.ref/tmux/layout.c:59–83,1275–1293,1414–1495,1503–1527`, `../.ref/tmux/layout-custom.c:343–399,622–685`)

Extend the layout state with the window size, current root, optional saved root, pane order, z order and cascade coordinates. Retain existing manual-size and preset slots, and add the old-layout dump where the select-layout executor uses it. Store an armed resume record with an optional pane ID, so an armed record with none differs from a disarmed record. A pane stores the cached actual rectangle, active point, over-zoom bit and target zoom marker. Extend `Focus` with optional active during construction/teardown and modal/modal-last. Keep the last stack independent of zoom and z. Keep `WINDOW_ZOOMED`, PANE_ZOOMED and saved-root presence independently representable if covering bulk respawn or failure states. The server allocates global pane IDs and carries process/terminal state as in the existing pane/step records. (`Tmuxspec/Layout/Focus.lean:5–25`, `Tmuxspec/Server/Types.lean:9–26,62–88`, `../.ref/tmux/window.c:971–1145,1148–1235,1436–1458`, `../.ref/tmux/cmd-select-layout.c:93–99,150–153`, `../.ref/tmux/spawn.c:129–155`)

```lean
structure Rect where
  width : Nat
  height : Nat
  x : Int
  y : Int

inductive LayoutTree
  | leaf (owner : Option Nat) (geometry : Rect)
      (floating : Bool) (floatMemory : Option Rect)
  | node (axis : Dir) (geometry : Rect) (children : List LayoutTree)

structure ZoomResume where
  previous : Option Nat

structure PaneLayout where
  current : Option LayoutTree
  saved : Option LayoutTree
  zoomed : Bool
  resume : Option ZoomResume
  windowSize : Nat × Nat
  paneOrder : List Nat
  zOrder : List Nat
  lastNewFloat : Nat × Nat

structure PaneFocus where
  active : Option Nat
  last : List Nat
  modal : Option Nat
  modalLast : Option Nat

structure PaneGeometry where
  actual : Rect
  zoomTarget : Bool
  floatOverZoom : Bool
```

Use optional float memory for the all-sentinel state in the ordinary path. The literal C sentinel domains suffice if importing extreme inputs. Derive visibility/current-float/hidden-aware-float independently. Implement `fixOffsets` over tiled-bearing children and `fixPanes` over the actual pane list with an optional skip. Use explicit zoom, unzoom, push, pop, raise, activate and lose-active transitions. Add reservation and assignment, float creation/split/placement/resize, conversion, close, pane transfer and permutation, window refit, and the two print projections. Scope arithmetic wrappers to operations with mixed or potentially overflowing values. Compose these in the server executor after target resolution and preserve ordered events and intermediate state on error. Avoid an unconditional post-step refit, which would erase the caches exposed by A23/B13/B23. (`Tmuxspec/Layout/Run.lean:39–42`, `Tmuxspec/Server/Types.lean:73–88`, `../.ref/tmux/layout.c:59–83,301–348,419–485,905–974,1640–2060`, `../.ref/tmux/cmd-queue.c:618–655`, `../.ref/tmux/cmd-resize-pane.c:98–188`, `../.ref/tmux/cmd-split-window.c:291–297,334–352`, `../.ref/tmux/spawn.c:350–371`)

Five theorem signatures for the proposed interface follow. Here `PaneState` combines the layout, focus and pane-geometry records. `Ok` refers to transition success, and `ReadyToZoom` requires a live tree, an unzoomed window with at least two managed panes, a target with a current leaf and consistent owners/list membership. `noOverlayCopies` means no non-target float-over-zoom pane with a floating leaf. `stableGeometry` excludes callbacks that change layout or membership during a low-level geometry/resize transition. The signatures describe projected state where the C frame rule is only about that projection. (`../.ref/tmux/window.c:971–1078,1702–1740`, `../.ref/tmux/resize.c:48–83`, `../.ref/tmux/layout.c:419–485`)

1. Zoom then unzoom restores the **exact** root, including offsets, child order, floating flags and stored rectangles, when the round trip has no overlay copies and no intervening commands or layout-changing callbacks. A plain tiled window satisfies the overlay premise. The active/last/z state can change even on an immediate round trip. In the general case the root equals the original after applying just the specified overlay write-backs, which may reset float memory as well as move geometry. (`../.ref/tmux/window.c:983–1078`, `../.ref/tmux/layout.c:59–83,1503–1527`)
2. After a successful zoom from a consistent layout, the sole current tiled ID is the target, and each other visible pane is exactly an eligible preexisting floating overlay. (`../.ref/tmux/window.c:978–1016,2109–2114`)
3. A successful position update on a current float preserves the tiled projection. The coordinate path edits only that floating cell and fixes pane caches. (`../.ref/tmux/cmd-join-pane.c:217–270`, `../.ref/tmux/layout.c:419–485`)
4. Explicit resize of a well-formed zoom with stable membership restores the same zoom identity. The unzoomed root is resized before rezoom. (`../.ref/tmux/resize.c:48–83`, `../.ref/tmux/window.c:1082–1093`)
5. A successful same-window distinct swap in a plain window transfers floating status in both directions, since flags belong to the cells, while each pane takes the other's z-list slot. (`../.ref/tmux/cmd-swap-pane.c:117–198`, `../.ref/tmux/window.c:2955–2961`)

```lean
theorem zoomUnzoomRestoresLayout (s : PaneState) (p : Nat)
    (h : ReadyToZoom s p) (stable : stableGeometry s)
    (plain : noOverlayCopies s p) :
    (unzoom (zoom s p).state true).state.layout.current = s.layout.current

theorem zoomVisibleIff (s : PaneState) (p q : Nat)
    (h : ReadyToZoom s p) (stable : stableGeometry s)
    (member : s.layout.paneOrder.contains q = true) :
    currentTiledIds (zoom s p).state = [p] ∧
    (visible (zoom s p).state q ↔ q = p ∨ overlayEligible s p q)

theorem moveFloatPreservesTiles (s : PaneState) (p : Nat) (x y : Int)
    (floating : currentFloating s p = true) (stable : stableGeometry s)
    (h : (moveFloatTo s p x y).Ok) :
    tiledProjection (moveFloatTo s p x y).state.layout.current =
      tiledProjection s.layout.current

theorem resizeRetainsZoomTarget (s : PaneState) (w h : Nat) (p : Nat)
    (ready : ConsistentZoom s p) (stable : stableGeometry s) :
    zoomedPane (resizeWindow s w h).state = some p

theorem swapTransfersCellClassAndZ (s : PaneState) (p q : Nat)
    (ready : PlainSameWindowSwapReady s p q) (stable : stableGeometry s) :
    let t := (swapPanes s p q false false).state
    currentFloating t p = currentFloating s q ∧
    currentFloating t q = currentFloating s p ∧
    t.layout.zOrder = s.layout.zOrder.map (swapId p q)
```

## Unsettled

- **Lifetime edge paths.** The post-spawn error branch for a float removes the pane without calling `layout_close_pane`, leaving the parent tree's ownership ambiguous for later observers. Bulk respawn on a zoomed window frees only the current tree and can retain saved/root or z-list references across destruction. The stable command front needs an explicit failure or fault interpretation for those paths. (`../.ref/tmux/cmd-split-window.c:225–252,334–352`, `../.ref/tmux/window.c:1228–1235,1341–1355,1568–1629`, `../.ref/tmux/spawn.c:129–155`)
- **Fatal and C arithmetic edges.** The guard for tiled reservation checks current floating status before a push that can restore a floating leaf as the target. The split-space helper then has a fatal check. The float-in-place branch computes the address of `lc->fg` even before rejecting zoom, where a hidden target has null current cell. Signed overflow/unsigned wrap and degenerate trees need a precise machine/fault boundary before publishing a total executable claim. (`../.ref/tmux/layout.c:1298–1307,1649–1692,1834–1955,2003–2059`, `../.ref/tmux/cmd-break-pane.c:50–65`, `../.ref/tmux/cmd-join-pane.c:217–266`)
- **External scheduling.** The observations fix a detached, quiescent command sequence. Gesture streams, PTY death during a command sequence, injected hooks, pane-mode cleanup and client size scheduling need corresponding inputs to reproduce volatile traces. Runtime comparison of the derived observations remains pending. (`../.ref/tmux/cmd-resize-pane.c:193–419`, `../.ref/tmux/server-fn.c:354–437`, `../.ref/tmux/cmd-queue.c:365–415`, `../.ref/tmux/window.c:1797–1838`, `../.ref/tmux/resize.c:359–422`)
