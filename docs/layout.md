# Layout model

The detail behind the README: which upstream function each Lean definition restates, what each
theorem assumes, and how the comparison with tmux is run.

## What is modelled

A window is a tree of cells. A leaf is a pane with an id and a size. A node is a left-right or
top-bottom list of cells, and tmux draws a one-cell border between neighbours. Offsets are not
stored: they are computed from the sizes, as `layout_fix_offsets` does. A `Layout` holds the tree,
the next pane id, a requested window size if `resize-window` set one, the order of the window's
pane list where it differs from the tree's, and the preset options.

| tmux 3.8a | Lean | File |
| --- | --- | --- |
| `layout_resize_check` | `Cell.check` | `Adjust.lean` |
| `layout_resize_adjust` | `Cell.grow`, `Cell.shrink` (unit steps `grow1`, `shrink1`) | `Adjust.lean` |
| `layout_split_sizes`, `layout_split_pane` | `splitSizes`, `split` | `Ops.lean` |
| `layout_destroy_cell` | `kill`, `killChild`, `collapse` | `Ops.lean` |
| `layout_resize_pane`, `layout_resize_pane_to`, `layout_resize_layout` | `resize`, `resizeAt`, `resizeLoop` | `Ops.lean` |
| `layout_resize`, `resize_window` | `resizeWindow`, `Layout.refit` | `Ops.lean`, `Run.lean` |
| the size check in `cmd_resize_window_exec` | `WindowSizeInBounds` | `Run.lean` |
| `layout_split_pane` with `-f`, `layout_set_size_check`, `layout_resize_child_cells`, `layout_new_pane_size` | `splitFull`, `sizeCheck`, `refitTo`, `newPaneSize` | `Full.lean` |
| `cmd_swap_pane_exec`, `cmd_rotate_window_exec` | `swapPanes`, `rotateId`, `rotateWindow` | `Swap.lean` |
| `layout_set_lookup`, `layout_set_select`, `layout_set_next`, `layout_set_previous` | `lookup`, `select`, `next`, `previous` | `Preset.lean` |
| `layout_set_even`, `layout_set_even_h`, `layout_set_even_v` | `even`, `arrangeLeaves` | `Preset.lean` |
| `layout_set_main_h`, `layout_set_main_v`, their mirrored forms, `args_string_percentage` | `main`, `mainSizes`, `resolveSize` | `Preset.lean` |
| `layout_set_tiled` | `tiledGrid`, `shape`, `gridRows` | `Preset.lean` |
| `layout_spread_cell`, `layout_spread_out` | `spreadCell`, `spreadOut` | `Spread.lean` |
| `layout_dump`, `layout_append_v1`, `layout_checksum` | `print`, `dumpChars`, `checksum` | `Str.lean`, `Geometry.lean` |
| `layout_parse`, `layout_construct_v1`, `layout_construct_cell`, `layout_check` | `parse`, `construct`, `readCell`, `validate`, `layoutCheck` | `Str.lean` |
| `layout_assign` and its fallbacks, `layout_find_bottomright`, `layout_remove_tile`, as called by `cmd_select_layout_exec` | `select`, `prepare`, `trim`, `assignIds` | `Select.lean` |
| `layout_append_v2`, `layout_dump` | `snapshot`, `Snapshot.render`, `printV2` | `Json.lean` |
| `json_parse`, `json_tokenize_input`, `json_parse_tokens`, `json_error` | `readValue`, `tokenize`, `readObject`, `failAt` | `JsonLex.lean` |
| `layout_construct`, `layout_parse_json`, `layout_parse_json_layout`, `layout_parse_ctx_check_indexes` | `isJson`, `read`, `readCell`, `interpret`, `validateLeaves` | `JsonRead.lean`, `JsonApply.lean` |
| `layout_parse`, `layout_assign_from_ctx`, `layout_parse_apply_ctx` | `selectLayoutV2`, `prepareSelection`, `bindPanes`, `applyFocus` | `JsonApply.lean` |
| `layout_resize_check`, `layout_resize_adjust`, `layout_resize`, `layout_resize_pane`, `layout_new_pane_size` with `pane-scrollbars on` | `Cell.check`, `Cell.shrink`, `resizeWindow`, `resizeWindowBorder`, `resize`, `splitFull`, `Layout.exec`, `Layout.step`, each taking the scrollbar `extra` | `Adjust.lean`, `Ops.lean`, `Full.lean`, `Run.lean` |
| `layout_insert_tile`, `layout_resize_set_size` with `pane-scrollbars on` | `Floating.Tree.retile`, `Floating.Tree.replaceTileSize`, `Floating.Tree.applyCellSizes`, `Floating.Tree.retileMinSpan` | `MinWidthRetile.lean` |

The tiled layout model covers focus and the JSON form (`{"V":2,...}`) that
`#{window_layout}` prints by default at this pin. Control clients without
`new-layouts` receive the classic string. `select-layout` accepts both forms.
Floating panes, zoom, `pane-border-status`, scrollbars, `break-pane` and `join-pane`
are outside the layout model.

The server model supplies the client sizing rules and mixed-window operations.
A respawn of an unzoomed, nonmodal mixed window builds a one-cell layout at
the window's displayed width and height. In a mixed window, restoring a
zoomed float updates its starting position in the stack using the old focus.
A selection then raises the newly selected float. Rotation moves the saved
layout cell and the stored rectangle together, including when their dimensions
differ (`rotateMixedLayout_actual`); a zoomed window's displayed rectangle
can come from the live viewport instead.
[Server layouts](server.md#panes-and-layouts)

`Focus` holds the active pane id and the last-pane stack. It follows pane selection,
splits, kills, swaps and rotations, including the detached flag where it affects focus.
The V2 printer writes a compact object with no checksum, with cell geometry and
children in tree order. It writes the pane id as `I`, the window pane-list
position plus `pane-base-index` as `i`, and either
`a:true` for the active pane or `l` with the zero-based history rank for a pane on the
stack. A split with one child can be printed. A split with no children or a leaf
absent from the window pane list makes the dump fail.

The reader tokenizes the whole C-string prefix before reading an object and then
interpreting the layout envelope. Like tmux's reader it keeps escapes as raw bytes,
rejects duplicate raw keys and empty strings, accepts signed 64-bit integers and
booleans, and expects object members in arrays. The object depth limit is 200,
including the envelope. Reader errors such as `tokenization error`, `duplicate key`
and `invalid number` carry up to eight bytes of context at the error location,
with an ellipsis if more remain. The layout pass checks field types, version and
cell geometry, requires at least two children for each split, and checks active
marks and duplicate pane, floating and history ranks. It reports layout diagnostics
such as `version mismatch` and `duplicate pane index`. It ignores the printed pane
id `I`. A present boolean `a` of either value suppresses `l`.

`selectLayoutStringBytes` dispatches to JSON when the first byte after leading space
is `{`. JSON selection refuses a window with no panes or a window whose pane
count exceeds the input's leaf count. It answers `outside` for a floating rank
after those checks. For tiled input it trims the last leaf in tree order until
the counts agree, repairs the root size and checks `WF`. It binds the window's
existing panes by ascending `i`, preserving the pane list. It activates the pane
bound to the surviving `a:true` leaf, if there is one, and keeps the previous
active id otherwise. It rebuilds the last-pane stack from the surviving `l`
fields in ascending rank order and recomputes offsets from the installed tree.
`Main.lean` applies `refitRetained` to the successful result and reports JSON
errors with the input appended, as in `select-layout`.

A classic string can leave an empty split after its only child is trimmed. The
classic compatibility tree prunes that split, but the JSON dump follows the
unpruned tree and tmux expands `#{window_layout}` to empty bytes. The executable
remembers this case after classic selection. Its `json BASE` reply carries the
hex bytes of the JSON dump or `json none` for the empty result.

## Resize events of `-Z` commands

`pane-resized` has one source in the pinned tree: `window_pane_resize` (`window.c`). When the
new size differs from the pane's, it queues the change for the child, stores the new size and
fires the event with the size before as `old_width` and `old_height`. The queue is drained later
by `server_client_check_pane_resize` (`server-client.c`), which only sends `TIOCSWINSZ` and fires
nothing. So the hooks run in the order of the `window_pane_resize` calls, one per call that
changes a size. The callers these commands reach:

- `layout_fix_panes` (`layout.c`) walks the window's pane list in order and resizes each pane
  that has a layout cell, except the one it is told to skip, to its cell less the border status
  line and the scrollbar.
- `window_zoom` (`window.c`) clears every pane's cell, then `layout_init` gives the target the
  whole window and calls `layout_fix_panes`. Each float made with `-A` gets a floating cell back
  through `layout_assign_pane`, which fixes again. A hidden pane keeps its size.
- `window_unzoom` restores the saved cells and calls `layout_fix_panes`: every pane, in list
  order, then `window-unzoomed` and `window-layout-changed`.
- `window_push_zoom` unzooms and, with the flag, remembers to zoom again; `window_pop_zoom`
  zooms the active pane, or the remembered one when the active pane floats over the zoom.

`split-window -Z` (`cmd_split_window_exec`, `layout_get_tiled_cell`, `spawn_pane`):

1. Unless the active pane floats over the zoom, `window_unzoom` fixes every pane.
2. `layout_get_tiled_cell` calls `window_push_zoom(w, 1, Z)`. It unzooms here instead when the
   active pane floats over the zoom. `layout_split_pane` changes cells only.
3. `window_add_pane` makes the new pane at the window size, and `layout_assign_pane(lc, new, 1)`
   calls `layout_fix_panes(w, new)`: every other pane moves from its unzoomed size to its size
   after the split, and the new pane keeps the window size.
4. `pane-created`, `window-pane-changed` without `-d`, `window-layout-changed`, then
   `window_pop_zoom` zooms the active pane: only it and the `-A` floats are fixed. The new pane
   is fixed from the window size when it is the active pane, and otherwise at the next unzoom.

`swap-pane` (`cmd_swap_pane_exec`), with or without `-Z`:

1. A modal source or target fails with `pane is modal` before anything changes.
2. `window_push_zoom(dst_w, 0, Z)` unzooms the target window whether `-Z` is given or not; `-Z`
   only remembers to zoom it again.
3. With `-D` or `-U` the source is the next or previous tiled pane in the target window's list,
   wrapping (`cmd_swap_pane_next_tiled_pane`, `cmd_swap_pane_prev_tiled_pane`). A floating
   target fails here, and `window_pop_zoom(dst_w)` zooms the window again under `-Z`.
4. `window_push_zoom(src_w, 0, Z)` when the source window is another one: the target window
   unzooms first.
5. A pane swapped with itself skips to the pops of step 10.
6. The two panes change places in the lists and cells, and each takes the other's window, then
   `window_pane_resize(src, dst size)` and `window_pane_resize(dst, src size)`: each pane takes
   the other's size after the unzoom, and its event names its new window.
7. Without `-d`, `window_set_active_pane(src_w, dst)` and, across windows,
   `window_set_active_pane(dst_w, src)`. With `-d` the source window moves its focus to `dst`
   only when it was on `src`, then the target window to `src` only when it was on `dst`: in one
   window that can fire `window-pane-changed` twice.
8. `layout_fix_panes` of the source window when it is another one, then of the target window:
   a pane whose cell gives another size than the one it took is fixed.
9. Across windows, `pane-moved` for `src`, then for `dst`.
10. `window-layout-changed` for the source window, then for the target window when it is another
    one, then `window_pop_zoom(src_w)` and `window_pop_zoom(dst_w)`: the source window zooms
    again first, on its active pane.

`rotate-window -Z` (`cmd_rotate_window_exec`):

1. `window_push_zoom`.
2. Without `-D` the first pane moves to the end of the list, and walking back from the end each
   pane takes the cell and size of the pane before it; the new first pane takes the moved pane's
   old cell and size. The resizes go old first, old last, old last but one, down to old second.
   With `-D` the last pane moves to the front, and walking forward each pane takes the size of
   the pane after it: old last, old first, old second, and so on.
3. `window-pane-changed`, then `window_pop_zoom`. Rotation fires no layout change of its own.

The pinned tmux logs `#{hook_pane}:#{hook_old_width}>#{hook_width}` for these windows, each
with `%0` zoomed beside `%1` and a float `%2` (the `float-*-z-*` corpus cases):

| Command | Log |
| --- | --- |
| `split-window -Z -d -h -t %0` | `%0:80>40 %0:40>20 %0:20>80` |
| the unzoom after it | `%0:80>20 %3:80>19` |
| `split-window -Z -d -v -t %0` | `%0:80>40 %0:40>40 %0:40>80`, then `%0:80>40 %3:80>40` |
| `swap-pane -Z -s %0 -t %1` | `%0:80>40 %0:40>39 %1:39>40 %1:40>80` |
| `rotate-window -Z` after it | `%1:80>40 %1:40>40 %2:40>39 %0:39>40 %0:40>80` |
| `swap-pane -Z -s %0 -t %2` | `%0:80>40 %0:40>40 %2:40>40 %2:40>80` |
| `swap-pane -Z -s %2 -t %0` | `%0:80>40 %2:40>40 %0:40>40 %0:40>80` |
| `rotate-window -Z -D` | `%0:80>40 %2:40>40 %0:40>39 %1:39>40 %2:40>80` |

Across windows, with `%3` beside `%4` in a second window `@1` (the `float-swap-z-cross-*` cases;
`swap-z-cross-*` give the same orders without the float). Those cases also log heights and the
zoom, focus, `pane-moved` and layout events, in the order of the ten steps:

| Command | Log |
| --- | --- |
| `swap-pane -Z -s %0 -t %3`, `@0` zoomed | `%0:80>40 %3:40>80` |
| `swap-pane -Z -s %3 -t %0`, `@0` zoomed | `%0:80>40 %3:40>80` |
| `swap-pane -Z -s %0 -t %3`, `@1` zoomed on `%3` | `%3:80>40 %0:40>80` |
| `swap-pane -Z -s %0 -t %3`, both zoomed | `%3:80>40 %0:80>40 %3:40>80 %0:40>80` |
| `swap-pane -Z -s %3 -t %0`, both zoomed | `%0:80>40 %3:80>40 %0:40>80 %3:40>80` |
| `swap-pane -Z -s %2 -t %3`, both zoomed | `%3:80>40 %0:80>40 %2:40>40 %3:40>40 %3:40>80 %2:40>80` |
| `swap-pane -s %3 -t %0` after the first row | `%3:80>40` |

In the last but one row the float `%2` goes from 40x6 to `%3`'s 40x24 and `%3` the other way;
`@0` zooms again on `%3`, now its active float. With `%1` split over `%2` and a float `%3`
(`float-swap-z-up.txt`, `float-swap-z-down.txt`; `swap-z-up.txt` and `swap-z-down.txt`
without it), `swap-pane -Z -D -t %0` logs `%0:80>40 %1:39>40 %0:40>39 %0:39>80` and
`swap-pane -Z -U -t %0` logs `%0:80>40 %2:39>40 %0:40>39 %0:39>80`: the target keeps the focus
and is zoomed again in its new cell. A `swap-pane -D -t %1` after the first unzooms with
`%0:80>39`, then copies `%0:39>40 %1:40>39` before `%1` takes the focus.

A second float, or an active float made with `-A`, gives the same log for the split. Without
`-d` the new pane is the one zoomed: `%0:80>40 %0:40>20`, as its size is already the window's;
with `pane-scrollbars` on it is fixed from 80 to 79, with or without floats
(`float-split-z-events-bars.txt`, `split-z-events-bars.txt`).
`Exec.mixedOccurrences` (`ExecQueue.lean`) builds these events for a window with floats: the
split fits the other panes against the window still unzoomed and fits the new pane only in the
rezoom, from the window size, and a rotation resizes in the order above before the focus change.
`Exec.swapOccurrences` builds every `swap-pane` whose source or target window is zoomed or has
floats, with or without `-Z`, in the ten steps above.

## Scrollbar and border minimum sizes

In pinned tmux 3.8a (`f07aba2f`), `layout_resize_check` (`layout.c:511-565`) computes how many cells
can be removed from a tiled cell along `type`:

- Non-tiled cells (floating panes and nodes without a tiled descendant) return `0`.
- For a tiled leaf (`LAYOUT_WINDOWPANE`) along `LAYOUT_LEFTRIGHT`, if `w->sb == PANE_SCROLLBARS_ALWAYS`
  (`pane-scrollbars on`), the per-pane minimum width is
  `PANE_MINIMUM + sb_style->width + sb_style->pad` (`1 + width + pad`), where `sb_style` is
  `&w->active->scrollbar_style`, the window's active pane's cached scrollbar style (even when the
  active pane is floating or differs from `lc->wp`). Under `off`, `modal` and `auto-hide`, the
  minimum width is `PANE_MINIMUM` (`1`). `style_set_scrollbar_style_from_option` (`style.c:515-545`)
  clamps `width` to at least `1` and `pad` to at least `0`. The leaf returns
  `lc->g.sx > minimum ? lc->g.sx - minimum : 0`.
- For a tiled leaf along `LAYOUT_TOPBOTTOM`, scrollbars do not apply: `resize-window -y 1` with
  `pane-scrollbars on` still shrinks each pane to height `1` (`PANE_MINIMUM`), or `2`
  (`PANE_MINIMUM + 1`) when `layout_add_horizontal_border(root, lc, status)` holds for
  `pane-border-status` `top` or `bottom`.
- Same-direction nodes sum `layout_resize_check` over children; cross-direction nodes take the
  minimum over tiled children.

Every caller of `layout_resize_check` in pinned tmux:

- `layout_resize_check` recursively (`layout.c:549, 557`).
- `layout_resize` (`layout.c:840, 854`): clamps negative `xchange` to `-xlimit` and negative
  `ychange` to `-ylimit`, then calls `layout_resize_adjust` (`layout.c:850, 864`), fixes offsets,
  clamps floating panes against the requested `sx` and `sy` (`layout.c:868`), and fixes panes.
  A root consisting of a single floating pane skips the tiled resize (`layout.c:834-838`).
  `layout_resize` is called only by `resize_window` (`resize.c:64`), which raises `w->sx` and
  `w->sy` to at least `w->layout_root->g.sx` and `w->layout_root->g.sy` (`resize.c:67-71`).
  `resize_window` is called by `recalculate_size` (`resize.c:413`, from `cmd_resize_window_exec`
  in `cmd-resize-window.c:112`, `recalculate_sizes` in `resize.c:434`, option pushes in
  `options.c:1471`, `cmd_join_pane_exec` in `cmd-join-pane.c:518` synchronously before
  `window_set_active_pane` at line `524`, and layout selection in `cmd-select-layout.c:145`) and
  by `server_client_check_window_resize` (`server-client.c:1969`).
- `layout_resize_adjust` (`layout.c:623`): when shrinking a same-direction node, decrements each
  tiled child by `1` only while `layout_resize_check(w, lcchild, type) > 0`, breaking if a pass
  makes no change. Leaf cells and cross-direction nodes adjust `g.sx` or `g.sy` directly without
  checking `layout_resize_check`. Its shrinking callers are `layout_resize`,
  `layout_resize_pane_grow` (`layout.c:1068`), `layout_resize_pane_shrink` (`layout.c:1100`),
  `layout_resize_set_size` (`layout.c:645`, called only by `layout_insert_tile` at
  `layout.c:2034, 2045, 2046, 2057`), and `layout_spread_cell` (`layout.c:1599, 1610`, which
  adjusts every child that is a tiled leaf or has one below it, so a nested split along the
  spread direction shrinks through the same check).
- `layout_resize_pane_grow` (`layout.c:1045, 1055`) and `layout_resize_pane_shrink`
  (`layout.c:1083`), reached through `layout_resize_layout` (`layout.c:987, 991`),
  `layout_resize_pane` (`layout.c:1028`), `layout_resize_pane_to` (`layout.c:902`) and
  `cmd_resize_pane_exec` on tiled panes in both pure-tiled and mixed windows.
- `layout_new_pane_size` (`layout.c:1128`), which sets
  `min = max(2 * (count_left - 1), cur - layout_resize_check(w, lc, type))` and caps `new_size`
  at `size_left - min`. It is called by `layout_set_size_check` (`layout.c:1184`) and
  `layout_resize_child_cells` (`layout.c:1253, 1261`), both reached only from `layout_split_pane`
  with `SPAWN_FULLSIZE` (`-f` on `split-window`, `join-pane` and `move-pane`).

One other function in `layout.c` uses a per-pane scrollbar minimum:

- `layout_split_check_space(wp, lc, type)` (`layout.c:1298-1334`) reads `&wp->scrollbar_style`
  (the target pane, not `w->active`). Along `LAYOUT_LEFTRIGHT` with `pane-scrollbars on`, it
  requires `lc->g.sx >= 2 + sb_style->width + sb_style->pad` (at least `3`); otherwise it requires
  `3`. Along `LAYOUT_TOPBOTTOM`, scrollbars do not apply (`4` when
  `layout_add_horizontal_border` holds, else `3`). Its callers are `layout_split_pane`
  (`layout.c:1395`, both `-f` and non-`-f`) and `layout_insert_tile` (`layout.c:2041`, passing
  `lctiled->wp`, the first tiled pane in `lcneighbour`).

Paths that do not use the scrollbar minimum: the height axis in both checks, floating-pane
resize, clamping and splitting, `layout_split_sizes` (`layout.c:1338`), presets in `layout-set.c`,
`layout_spread_cell`, classic and JSON layout parsing in `layout-custom.c`, and
`cmd_resize_window_exec`'s `[1, 10000]` input validation.

Observed on pinned tmux 3.8a from an 80x24 window with a horizontal split (`%0`, `%1`) and a
floating pane (`%2`): setting `pane-scrollbars-style width=2` and `pane-scrollbars on`, then
`resize-window -x 3 -t @0`, leaves `window_width` at `7` (`3 + 1 + 3`, each tiled cell width `3`
and content width `1`, floating `%2` clamped against requested `3` to `1x6`). Under `off`, `modal`
or `auto-hide`, `window_width` reaches `3`. With `width=1,pad=1` and `on`, `window_width` stops at
`7`. With a vertical split and `width=2,pad=1` and `on`, `resize-window -x 1 -y 1` stops at `4x3`
(width `4`, height `3`). Turning `pane-scrollbars` `off` or narrowing `pane-scrollbars-style`
afterwards shrinks the window to the stored manual size (`3` or `5`).

Additional paths verified against pinned tmux 3.8a:

- Same-window `swap-pane` (`cmd-swap-pane.c`) and `rotate-window` (`cmd-rotate-window.c`) do not
  call `layout_resize` or `recalculate_sizes`, so the model executes `.swap` and `.rotate` without
  refitting (`scrollbar-min-swap-rotate.txt`).
- Cross-window `join-pane` (`cmd-join-pane.c:518`) calls `recalculate_sizes()` synchronously after
  removing the source pane and before activating the destination pane, so `transferPane` and
  `joinMixed` refit a surviving source window immediately using its post-removal active pane's
  scrollbar style (`scrollbar-min-join-source-refit.txt`).
- When `pane-scrollbars` is `on` and a relevant pane has no cached scrollbar dimensions (reachable
  by setting `pane-scrollbars-style` to an unexpandable format such as
  `#{?#{pid},width=2,width=1}`), `ScrollbarGeometry.extraOption` returns `none` and minimum-width
  checks answer `outside` with `"scrollbar style dimensions unavailable"`, matching
  `ScrollbarGeometry.project`.
- Border-aware refits (`manualRefit`, `fitMixed`, `arrangeJson`, `arrangeLayout`,
  `arrangeMixedStep`, `jsonLayoutWindow`) apply `pane-border-status` in `refitBorder`, keeping a
  mixed vertical split with `pane-border-status top` at 4 rows under `resize-window -y 2` (and
  `-y 1`; `border-min-mixed-refit.txt` uses `-y 2` because `window_manual_height == 1` is marked
  outside in `FormatsVariables.lean`).
- `Floating.Tree.replaceTileSize` applies `Cell.shrink` through `Floating.Tree.applyCellSizes`
  without clamping or recomputing container widths from leaves, matching `layout_resize_set_size`
  and `layout_resize_adjust` when tiling a floating pane beside a 3-wide `TB[LR[1,1],3]` neighbour
  narrows `%2` and both ancestor containers to width 1 (`retile-narrow-unclamped.txt`).

## Undefined steps

`Layout.exec` can return `undefined` on four command paths. The harness ends the sequence there.
`Layout.step` uses `refit` on the existing layout, so the final-state tiling theorem alone says
little about whether execution reached one of these paths.

| Path | Why it can be undefined | What the proofs establish |
| --- | --- | --- |
| Full-size split | `layout_resize_child_cells` subtracts the space of each child and its border from an unsigned remainder. An exhausted remainder can wrap and give the last child a huge size. | `RunSafe` excludes full-size splits. |
| Tiled preset | `layout_set_tiled` subtracts the row and column borders before computing cell sizes. A window narrower than the borders can make that subtraction wrap. | The tiled preset's `GridFits` condition in `RunSafe` rules out the undefined branch. |
| Other presets and spread | The horizontal spread adds the extra cell to a signed size change, which can overflow. Even and main presets use the same spread calculation. | For a `RunSafe` step, spread is defined when both window dimensions are at most 10000. The even and main presets are defined at those dimensions with at most 10000 pane ids, and are also defined with zero or one pane id at any dimensions. |
| Classic layout selection | `layout_find_bottomright` descends through the last child. A further trim can reach an empty split and follow a null child. | `selectLayout_exec_undefined_iff` says exactly when the parsed shape cannot complete the required rightmost removals at the actual pane count. `classic_undefined_runSafe` shows that `RunSafe` allows this path from one pane. |

`init_runSafe_exec_defined` (`RunDefinedThm.lean`) rules out an undefined `Layout.exec`
at any position of a `RunSafe` run from a single pane with positive dimensions, provided
`StepArithmeticSafe` holds at that position. That condition gives the preset and spread
bounds above. For a parsed classic string with an in-range pane count,
`RemovalsPossible` requires a path to a pane for each successive deletion on the tree's shape.
`trim_succeeds_iff` proves this criterion is exact. The definedness of arbitrary large preset and spread inputs outside those bounds
remains open here.

## The memos behind it

[spec/layout-json.md](spec/layout-json.md) follows the two layout forms through
`layout-custom.c`, the JSON reader in `json.c`, focus changes and the
`select-layout` call site. It derives printer and reader cases, including the
classic string whose surviving empty split suppresses the JSON dump.

## What is proved

### Tiling and classic strings

The proofs go through one invariant, `WF` (`Wf.lean`): a pane is at least 1x1; a node has at least
two children, each as long as the node across its direction, and their sizes plus the borders
between them add up to the node's size along it. `Tiling.lean` shows `WF` gives `Tiles`: every
cell of the window lies in exactly one pane or on exactly one border, no two panes share a cell,
no pane leaves the window, and every pane is at least 1x1. `WF` is the stronger of the two: a
split with a single child fails `WF` and still tiles.

- `panes_tile_window` (`Theorems.lean`) starts from one pane with positive dimensions. If
  `Cmd.mayBreakTiling` is false for every command, the final layout satisfies `Tiles`.
  `mayBreakTiling` is true for `split-window -f`, every preset, spread, and a classic layout
  string for which `LayoutV1.tilingInput` is false.
- `panes_tile_window_with_presets` (`PresetWf.lean`) also starts from one pane with positive
  dimensions. It requires `RunSafe`, meaning each step meets `StepSafe` in the layout where it
  runs. Presets use `Preset.Fits`, spread uses `SpreadSafe`, and classic layout selection uses
  `tilingInputFor` at the current pane count. Other commands use the `mayBreakTiling` guard. With at least two pane ids, the even and main presets bound the
  relevant dimensions and minimum spans below 2³². The main presets also require a main pane
  and a remainder of at least one cell each. The tiled preset bounds the root dimensions and
  requires `GridFits`. `SpreadSafe` requires the parent whose children are spread to have size below 2³²
  along the split direction, and each nested split among those children to be able to give up
  the cells that separate it from an even share (`Cell.spreadRoom`). A pane meets that at any
  size.
- `Preset.select_isSome` (`PresetWf.lean`) gives a successful preset selection for a `WF` root
  of at most 10000 cells a side, a pane list of length 2 to 10000 and a preset that meets
  `Preset.Fits`. For `tiled`, `Preset.shape_spec` proves grid coverage under its count and
  capacity bounds. `Preset.gridFits_of_window` takes those bounds, a window at least
  `2 * columns - 1` cells wide and `rows - 1` cells high, and `rows ≤ 2³¹`.
- `window_keeps_size` (`Theorems.lean`) assumes one pane with positive dimensions and commands
  for which both `mayBreakTiling` and `isWindow` are false. The latter excludes `resize-window`
  and classic layout selections. The window keeps its starting size.
- `resize_keeps_shape`: a run of `resize-pane` and `resize-window` commands keeps the tree with
  sizes erased: the same pane ids, directions and child order. No `WF` hypothesis.
- `Cell.swapPanes_geometry`, `Cell.rotateWindow_geometry`: swapping and rotating leave the list of
  pane rectangles and the window unchanged. `Cell.swapPanes_twice`: swapping the same pair twice
  gives back the tree.
- `LayoutV1.parse_print`: for a `WF` tree within tmux's limits (`Fits`: every size and offset at
  most 10000, depth at most 1000), parsing the printed string gives the tree back with pane ids
  cleared. `print_outside_v1_bounds` shows the limit matters: a pane 10001 wide prints a string the
  parser refuses.
- `LayoutV1.select_print`, `LayoutV1.select_print_self` and `Layout.selectLayout_own_string`
  (`SelectThm.lean`) assume `WF` and the same classic reader bounds as `LayoutV1.parse_print`
  (`StrThm.lean`). With as many pane ids as the tree has leaves, selection returns the tree
  with those ids assigned in tree order. Selecting with the tree's own ids restores the tree.
  The layout-level `exec` returns the original layout when its pane list equals the tree's
  pane ids in order.
- `LayoutV1.select_wf` (`SelectThm.lean`) gives `WF` on a successful selection when
  `tilingInput` is true. It checks each pane count obtained by deleting rightmost panes.
  Discard empty branches. The surviving root children must match the last child's cross
  size and pass the size checks on their own subtrees. tmux refuses a split root whose
  recorded dimensions both exceed the sizes derived from its children by one. For every
  candidate that passes these checks, each split must have at least two children and each
  leaf must have positive dimensions. `tilingInputFor` checks a single pane count.
  `tilingInput_iff` and `tilingInputFor_iff` prove equivalence to `SafeInput` and `SafeFor`.
- For an accepted input, `LayoutV1.select_done_iff` gives the trimmed tree after pruning
  empty branches, repairing the root, checking dimensions and assigning ids in window
  pane-list order. `LayoutV1.select_done_and_wf_iff` also requires each split to have at
  least two children and each leaf to have positive dimensions. The reader supplies positive
  leaf dimensions, and trimming, pruning and root repair preserve them. For an accepted input,
  `LayoutV1.select_done_tiles` and `Layout.selectLayout_exec_tiles` prove that the installed
  compatibility tree tiles its window, including when a split has one child.
  `LayoutV1.select_undefined_iff` covers the case where the string parses and the count is in
  range but the shape cannot complete the required removals. That path installs no layout.

- `run_ids_distinct`: from one pane of any size, after any list of commands, every command of
  the model included, the pane ids of the tree are pairwise distinct and all below the layout's
  next id.
- `spread_defined_in_window`: for a `WF` tree at most 10000 cells a side, which is every window
  tmux allows, spread is never undefined. `spread_step_defined_tiles`: with `SpreadSafe` as well,
  the step is defined and its result satisfies `Tiles`.

Where tmux itself leaves a layout that does not tile, the model returns the same layout and a
theorem shows `Tiles` fails: `splitFull_not_tiled` (a pane with zero rows),
`tiled_narrow_not_tiled` (a cell in no pane), `spread_squeeze_not_tiled` (a pane past the window's
edge) and `main_zero_not_tiled` (a pane with zero rows). Each has a companion that shows `WF`
fails: `splitFull_breaks_tiling`, `tiled_narrow_breaks_tiling`, `spread_squeeze_breaks_tiling`,
`main_zero_breaks_tiling`. The spread case is a nested split of four one-column panes that is
asked to give up two columns: tmux records the smaller size on the split and leaves the panes
as they are. `spread_mixed_tiles` is the mixed parent that 3.8 pushed out of the window; 3.8a
resizes its nested split and the result is `WF`. `selectLayout_unary_fails_wf` with `selectLayout_unary_tiles` is the
layout that tiles and fails `WF`. `tiled_narrow_undefined` shows an undefined tiled preset.
`selectLayout_empty_branch_undefined` shows the registered classic string with an empty
branch during trimming reaches the undefined path at one pane. At two panes the same
string installs a binary split after pruning the empty branch.

None of these uses `sorry`, and `#print axioms` on each lists only `propext`, `Classical.choice`
and `Quot.sound`.

### Focus and JSON printing

- `focus_ok` (`JsonThm.lean`) starts from one pane and assumes
  `Focus.FollowsPaneLists` for the action sequence. At each action the pane list
  must be included in the tree's pane ids. Under the command's `StepKeepsPanes`
  condition, surviving panes stay in the tree, an attached split that allocates
  a pane puts it in the tree, and a kill that removes a listed id leaves a
  nonempty pane list contained in the tree. The final active and last-pane ids
  all belong to the tree, and the history has distinct entries and excludes the
  active pane.
- `printV2_isSome` (`JsonThm.lean`) assumes `LayoutV2.Printable`, meaning every split has
  children and every leaf id belongs to the layout's pane list. Printing then
  succeeds for any focus and base index. `printV2_panes` in the same file assumes a successful
  snapshot preparation, distinct tree pane ids and an active id in the tree.
  The snapshot's leaf ids are the tree pane ids in order, and the list of
  ids marked active is exactly the singleton with the active id.
- `printV2_none_iff` (`JsonReadThm.lean`) characterizes the window printer, `printWindowV2`, for
  any layout, focus, base index and empty-split bit. It returns none exactly
  when that bit is set, the tree contains an empty split, or a leaf id in the
  tree is absent from the window pane list.

### Reading and applying JSON

`Snapshot.DecodeFits 199` bounds a printed tree to 199 cell objects on each
path, and its widths, heights, indices and last ranks to signed 64-bit maxima.
`Snapshot.Fits 199` uses the same depth with sizes from 1 to 10000, signed
offsets from −10000 to 10000, indices and last ranks through 2147483647, and
at least two children per split. `Snapshot.ValidRanks` requires at least one
leaf, at most one true active mark and no duplicate index or
last rank among the corresponding leaf fields. `snapshot_validRanks`
(`JsonReadThm.lean`) derives this from successful preparation and distinct
root pane ids.

The reader and selection theorems below are in [JsonReadThm.lean](../Tmuxspec/Layout/JsonReadThm.lean).

- `decode_print` assumes `Snapshot.DecodeFits 199`. The byte-level JSON reader
  decodes the rendered snapshot in its V2 envelope to that snapshot's JSON
  value. `read_print` assumes that `prepare` produced the snapshot, that
  `printV2` produced the input string, that the snapshot meets `Snapshot.Fits 199`
  and that the root pane ids are distinct. Reading the bytes returns the snapshot
  interpreted as a parsed layout.
- `read_render_iff` and `read_print_iff` (`JsonAcceptanceThm.lean`) say a rendered or
  successfully printed tiled snapshot reads back as `s.asRead` exactly when it meets
  `Snapshot.Fits 199` and `Snapshot.ValidRanks`. For an accepted input these give the
  reader's signed offset and numeric field bounds, depth, split arity and rank checks.
  The projection discards the printed pane id and has no floating rank. Distinct original
  pane ids suffice for the rank condition on a prepared snapshot. `read_floatLeafChars`
  reads a floating printer's pane record in a one-pane envelope and preserves the emitted
  rank as `some rank` within the reader's field bounds. `read_printV2_float_pane` gives
  the same result through the floating printer for a one-pane tree.
- `prepareSelection_ok_iff` and `accepted_read_applies_iff` (`JsonAcceptanceThm.lean`)
  characterize library application when the parsed tree is well formed. For an accepted
  input under that hypothesis, library application succeeds exactly when the current pane
  count is positive and at most the parsed leaf count, the leaves carry no floating ranks
  and the parsed shape permits the required removals. `trim_wf` proves that those removals
  preserve well-formedness. Some ill-formed input trees also apply after repair or after
  trimming away a mismatch.
- `forms_agree` adds `WF` and `LayoutV1.Fits (maxDepth + 1) 0 0` on the original
  tree to the hypotheses of `read_print`. The JSON reader gives the same
  normalized geometry as parsing the classic print. This erases pane metadata
  and compares tree shape, sizes and offsets.
- `select_own_json` assumes `WF` and `LayoutV1.Fits 199 0 0` on the root, and
  that `pane-base-index` plus the window pane count is at most 2147483648.
  The root pane ids must be a permutation of the distinct window pane ids.
  The active and last-pane ids must belong to the root, and the last-pane
  history must have distinct entries and exclude the active id. Under these
  hypotheses `printV2` produces a string whose bytes return the original layout
  and focus through `selectLayoutStringBytes`, with the empty-split flag false.
  `select_own_json_of_print` uses the same pane-list and focus conditions and
  `WF`, with successful preparation and printing and `Snapshot.Fits 199`.
  It gives the original layout and focus through `selectLayoutV2`.
- `select_own_json_refitted` adds the hypothesis that `refitRetained` fixes
  the layout and gives the round trip through the executable's refit as well.
  `select_own_json_run` starts from one pane with positive dimensions and assumes
  `RunSafe` for the actions' layout commands and `Focus.FollowsPaneLists` for the
  actions. If the final layout meets `LayoutV1.Fits 199 0 0` and the same bound on
  base index plus pane count, selecting the printed bytes returns the layout and
  focus, and `printWindowV2` on that result gives the same JSON. `Layout.run_panePerm`
  (`JsonRunThm.lean`) supplies the pane permutation for the run. It assumes
  the starting permutation, `IdsOk` and `RunSafe`.
- For an accepted input, `selectLayoutV2_wf` gives `WF` using the library's
  geometry check. The window pane list is unchanged, and the tree pane ids are a
  permutation of that list. For an accepted input, `selectLayoutV2_tiles` and
  `selectLayoutV2_refit_tiles` give tiling before and after `Layout.refit`. `selectLayoutV2_tiles` also gives live focus in
  the resulting tree if the original active pane is listed.

`JsonReadCases.lean` checks concrete diagnostics and selections. One decided
case prints a single pane of width 9223372036854775808 and height 1. The JSON
reader rejects the width with `invalid number: 92233720...`.

### Focus after JSON selection

- `selectLayoutStringBytes_focus` (`JsonReadThm.lean`) assumes JSON dispatch and
  a `.done` result with the empty-split flag false. It gives the successfully
  parsed tree and prepared bindings, with at most one `a:true` leaf in the
  parsed tree. The pane bound to that leaf becomes active if the leaf survives
  trimming. With no surviving true mark, the active id stays as it was. The
  history consists of the bound panes with an effective `l` rank in ascending
  order, and is empty when none has a rank. `rankedHistory_spec` (`JsonFocusThm.lean`)
  proves this order and that all ranked bindings are included.
- `selectLayoutStringBytes_multiple_active` (`JsonReadThm.lean`) assumes JSON
  dispatch, a successful byte-level read of an object with version 2, a
  successful `L` object and cell read, and more than one `a:true` leaf. Selection
  then rejects with `more than one active pane`, before trimming could remove
  any of the marks.
- `selectLayoutStringBytes_focus_ok_iff` (`JsonReadThm.lean`) assumes the same
  JSON dispatch and success as `selectLayoutStringBytes_focus`, plus distinct
  window pane ids. The resulting focus is live in the resulting tree and has
  valid history exactly when the chosen active pane is in the window pane list
  and no binding for that pane carries an effective `l`. A boolean `a` of
  either value suppresses `l` on its leaf, including an otherwise invalid `l`.

`JsonRegression.lean` checks an accepted layout without `a:true` in which pane
`%0` stays active and lands at the head of history `[0, 1]`. The registry
replays the tmux case as `layout.json-active-on-last-stack` in `compat/quirks.json`.

### Scrollbar and border minimum sizes

- `borderWF_resizeWindow`, `borderWF_step_resize` (`BorderWf.lean`), `step_resize_shape`
  (`Shape.lean`), `wf_resizeWindowBorder`, `wf_step_resize` and `shape_resizeWindowBorder`
  (`MinWidthSizeThm.lean`) prove that the resize, refit and pane-resize transitions preserve
  `BorderWF`, `WF` and tree shape for every `extra : Nat`.
- `sz_resizeWindow`, `resizeWindow_idempotent` (`FitThm.lean`), `resizeWindowBorder_idempotent`,
  `resizeWindow_check_zero`, `sz_eq_minSizeAt_add_check`, `minWidth_ge_base` and
  `sz_resizeWindow_of_leavesAtLeast` (`MinWidthSizeThm.lean`) characterize the resulting window
  dimensions, show the horizontal minimum with `extra` is at least the base minimum while the
  vertical minimum is unchanged, and prove idempotence without `WF`.
- `Floating.Tree.retile_wf`, `Floating.Tree.retileFits_editFloat` and
  `Floating.Tree.retile_narrow_breaks_wf` (`MinWidthRetile.lean`) preserve `Floating.Tree`
  ownership, `geometryFits`, `TiledPos`, `Bounded` and tiled `WF` for scrollbar-aware retiling
  when `retileFits` holds, and exhibit the narrow retile case where unclamped shrinking breaks `WF`.
- At the server layer, `Sizes.effectiveMinWidth`, `Sizes.sizedWindow_size`,
  `Sizes.sizedWindow_mixed_size`, `Sizes.scrollbar_reserve_of_minWidth`,
  `Sizes.fitMixed_size`, `Sizes.fitMixed_size_border` and the `resizeAll_manual_*` /
  `recalculate_*` theorems (`SizesLayoutThm.lean`, `SizesFloatingThm.lean`, `SizesThm.lean`)
  establish the window-size bounds under any scrollbar style, and `SizesScrollbarCases.lean`
  decides concrete tiled, modal, padded, border-status, mixed and vertical-split cases.
  `Sizes.resizeFloating_idempotent` requires unchanged `options` and equal `Panes.scrollbarExtra`
  for the window (`Sizes.sizedWindow_idempotent` already required unchanged `options` and
  `scrollbarStyles`).

## What is not proved

- That the Lean definitions say what the C says. That rests on reading the source, on a second
  reading of `layout.c` against `Adjust.lean`, `Ops.lean` and `Full.lean` by another model, and on
  the runs below. The second reading found one difference, since fixed: tmux refuses
  `resize-window` outside 1 to 10000 and the model accepted any size.
- Equivalence of the model's reader errors, selection and focus transitions
  with tmux for all inputs. The round-trip iff concerns reading the printed
  snapshot back as `s.asRead`. An applied JSON layout can put the active pane
  on the rebuilt history. Floating layouts and zoom fall outside these results.
  The saved bytes for `select-layout -o` live in the server's window options.
  The layout state carries the last preset.

## Comparison with tmux 3.8

The runs in the table used a build of commit `7f2a35ad` on 2026-11-28.

| Run | Steps compared | Mismatches |
| --- | --- | --- |
| 10,000 random sequences of up to 40 commands, seeds 1000 to 10999 | 366,905 | 0 |
| 6,000 random sequences of up to 80 commands, seeds 500000 to 505999 | 371,897 | 0 |
| The corpus's 283 scenario files, every layout command in a state and with arguments the model covers | 179 of 316 | 0 |
| The 22 `layout.` entries of `compat/quirks.json`, 12 of them about the JSON form | 22 replay | |
| JSON printing, first run | 21,277 | 0 |
| JSON printing, second run | 10,989 | 0 |

On 2026-12-19, after the pin moved to 3.8a (`f07aba2f`), the two random runs were repeated at
tmuxspec commit `778bbf2`: 398,124 steps compared in the 10,000 sequences and 468,161 in the
6,000, with no mismatch. 544 of the 16,000 sequences ended in a broken tiling that tmux and the
model agree on, and 56 in undefined arithmetic, the tmux server gone after 49 of them.

The layout line protocol is handled in [Tmuxspec/Layout/Exe.lean](../Tmuxspec/Layout/Exe.lean).
`step_bad_request` proves that a line rejected by the decoder leaves the driver state unchanged
and returns its fatal diagnostic.

Each step compares the layout string tmux gives a control client, byte for byte and checksum
included, with the one the model prints, and every pane's `list-panes` geometry, id and position
in the window's pane list. It also compares whether a split, a layout string or a
`resize-window` was refused. The random runs include classic layout strings captured from
earlier states, damaged strings and out-of-range window sizes.

With `--json`, `compat/difftest.py` also compares the bytes of `#{window_layout}` from
`display-message -p` with the model's JSON dump at the observed `pane-base-index`. It
compares empty results as well. The same option makes the random sequences apply JSON strings
with `select-layout`: a window's own JSON, the JSON of other states and windows, and damaged
forms that reach each error. The run `difftest.py --random 300 --steps 40 --seed 1 --json`
compared 11,377 steps, including 2,130 JSON selections. Tmux accepted 792 of them, and no
step differed. The first such run found three differences, all corrected in the model.
They concerned an invalid byte in an error's context, the size cap of `resize-pane -x`
and `-y`, and a full-size split after a classic string had left an empty split.

A sequence ends early when tmux and the model agree on a layout that no longer tiles (5,235 of
the 16,000, most of them a preset in a window too small for it) or when the model reports
undefined arithmetic (39, the tmux server gone after 36 of them).

The 137 corpus steps not compared: 56 use flags outside the model, 11 use arguments outside it,
59 start from a state outside it (floating panes, zoom, `pane-border-status`), 3 follow a
requested window size the harness could not track, 4 name a missing target, 3 do not parse, and 1
runs a command in the new pane that may exit and close it.
