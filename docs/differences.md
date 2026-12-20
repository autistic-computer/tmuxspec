# Known differences from tmux

The [source audit](audit.md) preserves the original findings and dated replays.
The entries here come from the current quirk registry, server harness rules and
executable outside paths.

## Recorded quirks

These are behaviors of the pinned tmux revision. Each ID in the
[registry](../compat/quirks.json) has replay inputs, expected observations and
a recorded disposition. [The quirk harness](../compat/quirks.py) runs those
inputs against tmux. Some replays also compare the model.

### Layouts

- `layout.full-split-zero-rows` — A full-width split can leave a pane with zero rows.
- `layout.zoomed-full-split-zero-rows` — A zoomed full split retains zero rows in the saved layout.
- `layout.border-status-minimum-even-vertical` — Even-vertical can skip spreading when the status row leaves insufficient space.
- `layout.full-split-server-exit` — A full-width split can end the server.
- `layout.split-before-oversize` — split-window -b -l larger than the pane gives one cell.
- `layout.requested-size-reapplied` — A requested window size is applied again after later commands.
- `layout.tiled-narrow-rows` — The tiled preset in a one-column window leaves rows narrower than the window.
- `layout.tiled-narrow-server-exit` — The tiled preset with seven panes in a one-column window ends the server.
- `layout.spread-squeezes-nested-split` — Spread can shrink a nested split below what its panes can give, leaving a pane outside the window.
- `layout.main-pane-height-zero` — main-pane-height 0 gives the main pane zero rows.
- `layout.string-single-child` — A layout string can install a split with a single child.
- `layout.string-empty-branch-server-exit` — A layout string with more cells than panes can end the server.
- `layout.json-active-on-last-stack` — A JSON layout without a puts the active pane on its own last-pane stack.
- `layout.json-false-active-hides-last` — Setting a to false suppresses both validation and recording of l on that pane.
- `layout.json-escaped-keys-raw` — JSON escapes are validated but never decoded, so escaped keys neither match nor collide.
- `layout.json-root-repair-off-by-one` — Root size repair skips a split whose width and height are both one cell too large.
- `layout.json-trim-exceeds-maximum` — Trimming excess JSON cells can grow a window past 10000 columns so its own dump is rejected.
- `layout.json-v1-unary-unroundtrippable` — A unary split installed by a classic string dumps as JSON that select-layout rejects.
- `layout.json-index-is-rank-id-ignored` — Pane IDs in JSON are ignored and i assigns cells by relative rank without reordering panes.
- `layout.json-no-active-clears-last` — A JSON layout omitting a and l keeps the active pane but empties the last-pane stack.
- `layout.json-unzooms-on-error` — A rejected JSON select-layout still unzooms a zoomed window.
- `layout.json-trim-checks-before-drop` — Duplicate marks in trimmed cells still fail, while a sole active mark in a trimmed cell is dropped.
- `layout.json-form-feed-leading-only` — A leading form feed dispatches to JSON while a form feed inside the JSON fails tokenization.
- `layout.json-empty-string-and-null-rejected` — Empty strings, null, floats and non-object arrays fail even on ignored unknown keys.
- `layout.retile-narrow-neighbour` — Retiling a floating pane can shrink a nested tiled neighbour below its minimum span.

### Parser

- `parse.assignment-after-semicolon` — A bare assignment after a semicolon discards earlier commands.
- `parse.escaped-nul-truncates` — An escaped NUL byte cuts off the rest of the word.
- `parse.byte-ff-as-eof` — A 0xff byte in a string is read as end of input.
- `parse.unicode-above-max` — \U accepts code points beyond Unicode.
- `parse.unterminated-quote` — A quote left open at the end of the input is accepted.
- `parse.repeated-optional-flag` — A repeated optional-value flag drops its argument when printed.
- `parse.print-drops-double-dash` — Printing a command drops -- before a dash-leading positional argument.
- `parse.elif-assignment-after-match` — Assignments in %elif and %else run even after an earlier %if matched.
- `parse.single-quote-vis-escape` — Single-quoted output backslash-escapes characters that single quotes keep literal.
- `parse.alias-disables-block-aliases` — Expanding a command-alias disables configured aliases inside its block arguments.
- `parse.nul-ends-percent-keyword` — A NUL byte in a sourced file ends a % keyword and leaves an empty condition.
- `parse.nul-protects-quoted-hash` — A NUL byte after # in a multiline quoted string suppresses comment stripping and truncates the word.
- `parse.plain-assign-clears-hidden` — A plain assignment to a hidden variable clears its hidden mark.

### Target resolution

- `find.active-session-unset` — @, {active} and {current} from an attached client leave the session unset.
- `find.active-server-exit` — Passing @, {active} or {current} to a session-type command from an attached client ends the server.
- `find.tmux-pane-uses-current` — TMUX_PANE selects only the session, so an empty target resolves its current window and active pane.
- `find.pane-exact-literal` — A bare =name is not stripped as an exact-match prefix on a pane-type target.
- `find.bare-dollar-session-id` — A bare $ is parsed as a session id instead of the highest-index window token.
- `find.double-link-ambiguous` — A window linked twice into one session makes its own exact name ambiguous.
- `find.exact-index-beats-name` — A numeric window name loses to the window at that index, even in exact mode.
- `find.pane-target-fallback` — A bare pane-type target that names no pane falls back to a window and then to a session.
- `find.link-window-breaks-mark` — link-window on the marked window leaves a mark that no longer validates.
- `find.large-offset-linear` — A large +N window offset is walked one step at a time up to INT_MAX.
- `find.quiet-exits-zero` — A quiet lookup failure such as move-window -r -t nosuch exits 0 with nothing printed.
- `find.fnmatch-utf8-bytes` — Pattern ?? matches a session named by one two-byte UTF-8 character.
- `find.fnmatch-range-limit` — A bracket range in a pattern skips characters above U+00FF under tmux's locale.
- `find.position-top-border` — A position word on a border row picks the lower pane when pane-border-status is top.
- `find.canfail-partial-state` — A failed CMD_FIND_CANFAIL lookup leaves partial state that display-message pairs with a foreign pane.
- `find.exact-window-maps-alias` — Exact window mode still expands special aliases such as {last} before exact lookup.
- `find.exact-window-session-prefix` — A bare =name on a window target still falls back to non-exact session prefix matching.
- `find.double-sign-offset` — Window offsets accept a second sign such as ++2 because the suffix is parsed with strtonum.

### Options

- `options.builtin-scope-flags` — Built-in options silently ignore -s, -w, set-window-option and non-pane -p, and -gp picks the pane over -g.
- `options.failed-string-local` — A failed validation check on a string option leaves a new local entry on a child tree.
- `options.failed-array-prefix` — A failed whole-array assignment leaves the array cleared with the valid items before the failing one.
- `options.append-unset-local` — set-option -a on an unset local option ignores the inherited value.
- `options.malformed-key-uninit` — A malformed array key reads an uninitialised ambiguous flag and can print either ambiguous option or invalid option.
- `options.unset-panes-exit` — set-option -U on a window scope with an unresolved target or no session ends the server.
- `options.user1000-truncated` — Key User1000 is accepted and printed truncated as User100.
- `options.gray50-rounds-down` — Colour gray50 rounds down to #7f7f7f instead of #808080.
- `options.default-size-glob` — default-size checks only the glob [0-9]*x[0-9]* and accepts values such as 0foox0bar.
- `options.default-shell-dir` — default-shell accepts an executable directory such as /tmp.
- `options.show-colour-hash` — show-options prints #rrggbb colour options unquoted, so reparsing treats # as a comment.
- `options.show-command-semi` — show-options prints command options unquoted, so a semicolon in the value splits commands on reparse.
- `options.unset-panes-with-o` — set-option -Uo fails with already set on a set option, whereas -uo succeeds.
- `options.show-scalar-index` — show-options accepts an array subscript on a scalar option and prints it with the normalised key.
- `options.empty-array-star` — An inherited empty array prints without * on single-option show-options -A and with * in a full -A listing.
- `options.hex-key-unicode` — Hex ASCII key 0x20 encodes as a Unicode key and prints as a raw space instead of Space.
- `options.caret-key-lower` — Short ^A key syntax lowercases letters to C-a, unlike C-A.
- `options.show-all-user-skip` — Full show-options -A omits inherited @ user options even though single-option -A prints them with *.
- `options.show-missing-key` — show-options on a missing array key exits 0 and prints a trailing space for colour arrays or '' for string arrays.
- `options.style-unknown-range` — style_parse accepts unknown range= kinds such as range=unknown|stuff.
- `options.style-format-skip` — Any #{ substring in a style or colour option bypasses validation completely.
- `options.monitor-target-junk` — set-hook -B accepts trailing garbage after a pane or window id in its target field.
- `options.choice-omit-local` — Omitting the value on a choice option at index 2 or higher writes a local copy of the inherited choice.
- `options.user-hook-hidden` — Registering @name with set-hook permanently hides any @name option on every tree from show-options without -H.

### Formats

- `format.display-message-strftime-prepass` — display-message -p runs strftime before scanning formats, collapsing %% even inside #{l:...}.
- `format.reentrant-loop-static-array` — Nesting a same-kind loop overwrites sort.c's static array and corrupts the outer iteration.
- `format.chained-loop-shared-sort` — Chained loop modifiers share one sort_crit, letting another loop's sort flags sort the winner.
- `format.trim-odd-hashes-marker` — Left truncation rewrites odd hash runs to even runs and appends the marker without truncating.
- `format.trim-detaches-combining-mark` — Truncation separates zero-width combining marks from their base character.
- `format.bad-utf8-width-trim-asymmetry` — Invalid UTF-8 is consumed differently by format_width, format_trim_left and format_trim_right.
- `format.pad-counts-style-bytes` — Padding p measures raw byte width including #[...] style escapes while w and = ignore them.
- `format.unclosed-style-zero-width` — An unclosed #[ collapses format_width to zero and prevents right truncation.
- `format.arithmetic-negative-precision` — Arithmetic e accepts negative precision and emits six decimal places even in integer mode.
- `format.arithmetic-epsilon-gap` — Floating-point e/== and e/!= both return 0.00 when the operands differ by exactly 1e-9.
- `format.arithmetic-div-by-zero` — Arithmetic e does not guard division by zero, printing inf, -nan, or INT64_MIN.
- `format.strip-drops-hashes-and-trailing` — format_strip on t/f strips every # in a run before a delimiter and strips a trailing #.
- `format.literal-escaped-close-truncates` — A trailing # before } in #{l:...} escapes the closing brace and truncates the outer scan.
- `format.modifier-args-expand-before-rollback` — An unknown modifier rolls back the prefix and falls back to inner-template expansion.
- `format.regsub-zero-length-skips-start` — s substitution skips a zero-length match at offset 0 but matches the empty end of string.
- `format.style-default-keeps-align` — #[default] resets colours and attributes but preserves align=, unlike #[noalign].
- `format.conditional-self-expansion-false` — A conditional treats an expanded condition as false when its output equals the condition text.
- `format.inner-template-skips-lookup-mods` — Lookup modifiers b, d, q and t are silently ignored when the body contains #{.
- `format.literal-unescape-brace-depth` — format_unescape decrements brace depth on #} inside nested #{...} and unescapes later escapes.

### Environment

- `env.show-g-rejects-missing-t` — show-environment -g fails when -t names a missing session, whereas set-environment -g ignores -t.
- `env.setenv-g-at-writes-and-fails` — set-environment -g -t @ without a client reports no current client yet still writes the global variable and exits 1.
- `env.setenv-h-r-preserves-hidden` — set-environment -hr leaves a new removed entry visible, while -r keeps an existing hidden entry hidden.
- `env.show-wrong-visibility-silent` — show-environment on a named variable with the wrong -h flag exits 0 with no output.
- `env.update-unmatched-wildcard-clear` — An unmatched wildcard in update-environment inserts a literal wildcard tombstone into the session environment.

### Paste buffers

- `buffers.clean-name-doubles-backslash` — Setting a buffer with a backslash in its name stores doubled backslashes, breaking lookup by the original name.
- `buffers.empty-data-skips-validation` — set-buffer with empty data succeeds silently even with an empty buffer name.
- `buffers.list-r-without-O-inert` — list-buffers -r without -O leaves the buffer order unchanged.
- `buffers.sample-clips-mid-escape` — buffer_sample truncates escaped text at byte 200 and can split a multi-byte escape sequence.
- `buffers.append-without-b-new-auto` — set-buffer -a without -b creates a new automatic buffer instead of appending to the top buffer.
- `buffers.only-named-three-outcomes` — With only named buffers present, default paste-buffer succeeds silently while show-buffer reports no buffers and delete-buffer reports no buffer.

### Key bindings

- `keys.unbind-q-exit-zero` — unbind-key -q on an error exits 0 with no output yet still aborts later commands in the same ; group.
- `keys.unbind-all-root-recreates` — unbind-key -aT root immediately recreates an empty root table instead of removing it.
- `keys.list-notes-missing-table-exit` — list-keys -N without -T ends the server after unbind-key -aT prefix.
- `keys.note-zero-falls-back` — A binding whose note is "0" prints its command instead of its note under list-keys -N.
- `keys.hex-ascii-distinct-from-char` — A binding on 0x41 prints as A in list-keys yet fails lookup by A with unknown key.
- `keys.ctrl-nul-strchr` — send-keys C-[NUL] writes a NUL byte to the pane because C strchr matches the string terminator.
- `keys.meta-ctrl-reject-partial` — send-keys M-C-# writes a stray ESC byte before falling back to literal M-C-#.

### Server

- `server.move-window-r-double-link-hang` — move-window -r hangs the server forever when a double-linked window has both links in lastw.
- `server.move-window-r-curw-in-lastw` — move-window -r inserts curw into its own lastw when the current window is also linked in lastw.
- `server.kill-window-a-double-link-destroys` — kill-window -a kills the targeted window too and destroys the session when it is linked twice.
- `server.swap-pane-cross-window-resurrects-mark` — Cross-window swap-pane hides the marked pane without clearing it, and swapping back resurrects the mark. The model reproduces it: it stores the mark as upstream does and decides validity as `server_check_marked` does.
- `server.break-pane-occupied-index-unzooms` — A rejected break-pane unzooms its mixed source window.
- `server.kill-pane-filter-unzooms-with-no-matches` — Bulk kill unzooms even when its filter rejects every pane.
- `server.rotate-window-keeps-unfitted-overlay-size` — Rotation copies the full-window display size of an unfitted zoom overlay.
- `server.tiled-new-pane-on-zoomed-float-exit` — new-pane -L aimed at a zoomed floating pane ends the server.
- `server.select-pane-direction-saves-overlay-geometry` — A directional selection saves changes to a zoom overlay even when focus stays put.
- `server.swap-pane-direction-error-unzooms` — A rejected directional swap unzooms a zoomed floating pane.
- `server.swap-pane-d-same-window-asymmetry` — swap-pane -d within one window keeps the active pane when it is -s but changes active when it is -t.
- `server.swap-window-d-selects-noncurrent` — swap-window -d switches the active window when swapping two non-current windows.
- `server.swap-window-breaks-target-mark` — swap-window breaks the mark when the target window holds the marked pane.
- `server.list-windows-panes-line-is-total` — list-windows and list-panes bind #{line} to the total row count n on every row instead of the 0-based index i.
- `server.new-window-S-b-clobbers-wl` — new-window -S -b -n misses an existing name and silently ignores -b because the scan clobbers wl to NULL.
- `server.last-pane-empty-stack-two-panes` — last-pane with an empty last_panes stack switches panes in a two-pane window but fails with three or more panes.
- `server.break-pane-d-single-pane-wraps-max` — break-pane -d on a single-pane current window at the minimum index wraps active_window_index to the maximum index.
- `server.canfail-options-vs-display-window` — For a CANFAIL target with valid session and missing window, display-message sees the current window while show-options rejects it.
- `server.canfail-ambiguous-window-writes-first` — set-window-option on an ambiguous window name silently succeeds and writes to the lowest-index matching window.
- `server.display-message-canfail-nulls-client` — From an attached client, display-message -p on a missing target clears the client instead of falling back to the client's session.
- `server.set-buffer-append-strips-automatic` — set-buffer -a -b buffer0 strips the automatic flag so bare delete-buffer and #{buffer_name} no longer see it.
- `server.group-current-replacement-failed-spawn` — A failed spawn while replacing a group's current slot can end the server.
- `server.group-rekey-history-alias-hang` — An automatic rekey after removal can make a grouped session's history query hang.
- `server.group-new-session-t-collision-desync` — new-session -t onto an ungrouped session whose name matches an existing group appends it without syncing its windows.
- `server.group-move-window-r-desync` — move-window -r renumbers only the target member of a session group and leaves peers out of step.
- `server.group-move-window-b-same-group-desync` — move-window -b shifts target indexes before rejecting same-group relocation.
- `server.group-kill-window-diff-base-index-desync` — kill-window with renumber-windows on renumbers each group peer with its own base-index.
- `server.group-move-window-implicit-renumber-desync` — move-window without -s with renumber-windows on renumbers only the source member of a group.
- `server.set-hook-R-cycle-hangs` — A cyclic set-hook -R hook runs without a recursion limit and hangs the server.
- `server.select-window-detached-rearms-activity` — Selecting a window in a detached session with monitor-activity on re-arms window_activity_flag after settling.
- `server.rotate-window-float-zorder` — rotate-window on a window with two floats leaves a tile before a float in list-panes -O z.
- `server.wait-for-signal-client-order` — wait-for -S resumes waiting clients in client-list order rather than wait arrival order.
- `server.new-window-k-resurrects-mark` — new-window -k leaves marked_pane dangling and allocator reuse can resurrect pane_marked_set on the replacement pane.
- `server.startup-source-file-depth-kept` — Each source-file run while the configuration loads raises the nesting depth for good, so the 51st is refused.
- `server.cli-show-buffer-consumes-stdout` — A CLI show-buffer consumes stdout for the command list.
- `server.cli-save-buffer-consumes-stdout` — A CLI save-buffer to - writes raw bytes and consumes stdout.
- `server.cli-print-before-show-buffer` — A CLI print prevents a following show-buffer from opening stdout.
- `server.list-panes-format-overwrites-sort-array` — A pane loop can make list-panes revisit a pane.
- `server.list-windows-format-overwrites-sort-array` — A window loop overwrites the per-session list-windows array.
- `server.list-sessions-format-overwrites-sort-array` — A session loop can make list-sessions revisit a session.
- `server.floating-only-resize-repeats-on-cli-exit` — A floating-only window can emit two resize events without changing size.
- `server.relink-after-foreign-link-resurrects-mark` — A mark that link-window moved onto another session's link can validate again once that link is freed and a new link of the window is made in the mark's session.

### Resolved

tmux no longer gives the recorded result for these replays. The registry keeps each record in
its `resolved` list with the upstream commit that fixed it, and the quirk harness fails if the
old result returns.

- `layout.border-status-mixed-spread` — Spread can place a pane outside the window when it skips a nested split. Last seen in 3.8, fixed in 3.8a.
- `layout.spread-mixed-parent` — Spreading a parent that mixes a pane with a nested split pushes a pane out of the window. Last seen in 3.8, fixed in 3.8a.
- `server.rotate-window-keeps-unfitted-float-size` — Rotation copies the full-window display size of an unfitted float. Last seen in 3.8, fixed in 3.8a.

## Reference binary

The Python comparison harnesses require the version in `tmux-pin`, `tmux 3.8a`, and check `tmux.commit`
beside the executable against the commit in the same file, which both setup scripts build. Where a
build has no record, they read `~/src/tmux` at `HEAD` if its built executable
matches the installed binary. [Pin](../tmux-pin) · [Reference check](../compat/reference.py)

JSON summaries record `tmux_commit`, `repo_commit` and `seeds`. `seeds` gives
the starting seeds from the command line, with an empty list for fixed inputs.
Set `TMUXSPEC_REPO_COMMIT` to the checkout's `git rev-parse HEAD` when uploading
the files without Git metadata. Run `python3 compat/checks_table.py <directory>`
to turn the summaries into a table. [Table generator](../compat/checks_table.py)

## Pin moves

The pin moved from tmux 3.8 (`7f2a35ad`) to 3.8a (`f07aba2f`) on 2026-12-19. The source readings
under `docs/spec` and the dated runs in the part documents cite 3.8 by file and line, and each
part document's comparison section keeps its 3.8 runs. The checks table in
[verification.md](verification.md#checks) holds the runs against the current pin. Between the two tags these upstream changes reach code the model
restates:

| Upstream commit | Change | Model |
| --- | --- | --- |
| [`566c2de68`](https://github.com/tmux/tmux/commit/566c2de6816acd345fd852387f3dbf940fcfe3fa) | `layout_spread_cell` counts a nested split as a child and resizes it. | `spreadCell` resizes every child that holds a pane, through `Cell.grow` and `Cell.shrink`. Two quirks resolved, `layout.spread-squeezes-nested-split` recorded. |
| [`839f682ce`](https://github.com/tmux/tmux/commit/839f682ce0b330a770977f3fdf569275a00c059f) | `cmd_split_window_exec` restores zoom after every creation. | A floating creation with `-Z` zooms the window (`mixedSpawnRestoresZoom`). One quirk resolved, `server.rotate-window-keeps-unfitted-overlay-size` recorded for `-A`. |
| [`0e33d1944`](https://github.com/tmux/tmux/commit/0e33d1944bdb6968ee3ed17a7320b0fbb65f2e8e) | An empty spawn clears the pane's process ID and tty. | `Maintenance.respawned` clears the tty for `-E`. |
| [`437f51848`](https://github.com/tmux/tmux/commit/437f518482ffb808e3f9213c9ac30ddb0c324e93) | The defaults of `light-theme-black` and `light-theme-white` swap their 256-colour values. | The options table was regenerated. |
| [`877535f12`](https://github.com/tmux/tmux/commit/877535f12cc977fa097651327426d96002ed4df9) | Keys queued behind a waiting prompt are offered to it. | No change: prompts are outside the model, and a wait without a prompt behaves as before. |

The other changes between the tags are to drawing, menus, popups, terminal queries, copy mode
and tree mode, all outside the model.

## Server harness skip rules

The server harness applies the following rules when passed
[`--skip-known compat/server_known.json`](../compat/server_known.json).
All four rules handle possible reuse of freed addresses, the only
reasons besides timing that a skip may cover.

| Rule | What the harness skips and why |
| --- | --- |
| `new-window-k-marked-reuse` | Skips `new-window -k` when its target is the marked winlink. As recorded in `server.new-window-k-resurrects-mark`, tmux may report the replacement pane as marked when it reuses the freed winlink, window and pane addresses. The model clears the mark through the overwritten link. [Replacement path](../Tmuxspec/Server/SessionsSpawn.lean) |
| `upstream-tmux-last-session-aba` | Omits `client_last_session` for a client whose remembered session ID has disappeared when a live session may have reused its address. Tmux can mistake that replacement for the destroyed session. The model clears the destroyed reference. [Model case](../Tmuxspec/Server/ExecFormatListingCases/Clients.lean#L10) |
| `upstream-tmux-last-session-aba-switch` | Skips `switch-client -l` under the same condition for the target client. Tmux can switch that client to the replacement session through the dangling pointer. [Model case](../Tmuxspec/Server/ExecFormatListingCases/Clients.lean#L10) |
| `upstream-tmux-marked-winlink-reuse` | A pane is marked and `link-window` links its window into another session. That link is then removed, including when the other session goes away, and a new link to the same window is created in the mark's own session. From then until the mark is set or cleared, omits mark validity from dumps and formats and skips `{marked}`, `~`, and commands that would use the mark as the default source. The new link can reuse the freed link's address, as recorded in `server.relink-after-foreign-link-resurrects-mark`. [Quirk registry](../compat/quirks.json) |

The last-session rules address pointer identity across session lifetimes.
The pinned `server-fn.c:513` clears the last-session pointer while handling
clients attached to the destroyed session. The later checks in
`format.c:1634` and `cmd-switch-client.c:129` call `session_alive`, which
tests pointer identity against the current session tree in `session.c:59`.
[Reference revision](../NOTICE.md)

Tmux prints epoch seconds in the first field of `%begin`, `%end` and `%error`.
The executable uses the queue clock's default of `0`. The harness uses the
original fields to pair opening and closing guards within a control transcript.
For notification comparison it replaces timestamps with `*` and compares
guard tags, flags and command numbers relative to the smallest number in each
set of notes. It also sorts consecutive detach notifications.
[Queue clock](../Tmuxspec/Server/QueueCore.lean#L348) · [Control reply parsing](../compat/servertest.py#L1296) · [Notification comparison](../compat/servertest.py#L998)

## Outside replies

The server harness counts the executable's reason in `outside_by_reason`.
An outside answer on a sequence step stops that sequence. An edge probe can
be counted and skipped while the sequence continues. The harness records an
`invariant` answer separately for investigation. A command wrapper can replace
a format evaluator's detailed reason with its own message.
[Step handling and reason counts](../compat/servertest.py) ·
[Format reasons](formats.md#outside-results)

`servertest.py --prefer-covered` is opt-in for random runs. The harness uses
the coverage table to identify partial and outside commands, and tries eligible
candidates on the current model state before sending them to tmux. An `outside`
answer leaves the model state unchanged, so the harness can draw another
candidate. `outside_by_reason` includes these replies and `outside_candidates`
counts them separately from edge probes and sequence ends. File inputs, paired
alert events and reasons that can denote invariant rejections use the ordinary
comparison path. A reply of `outside invariant` ends the sequence and makes
the harness exit nonzero. [Executable replies](../Tmuxspec/Server/ExecExe.lean)

Each run used the default surface with 100 sequences of up to 60 steps.
The reason rows give `outside_by_reason`, including rejected candidates and edge probes.
[Revision and seed details](verification.md#checks)

| Measure | Seed 1 off | Seed 1 on | Seed 3 off | Seed 3 on |
| --- | ---: | ---: | ---: | ---: |
| Mean steps compared per sequence | 55.63 | 59.87 | 57.53 | 59.94 |
| Sequence ends on `outside` | 11 | 0 | 8 | 0 |
| Outside edge probes | 13 | 13 | 6 | 6 |
| Outside candidates | 0 | 12 | 0 | 8 |
| Mismatched sequences | 0 | 0 | 0 | 0 |
| `automatic rename needs the 500 ms timer` | 0 | 0 | 2 | 2 |
| `display-message clock format` | 13 | 13 | 6 | 6 |
| `subscription timer` | 11 | 12 | 6 | 6 |

| Category | Reported reason or representative path | What coverage would require |
| --- | --- | --- |
| Whole commands outside coverage | `needs a pane's process or screen`, `needs a person at a client`, `needs the shell`, `needs the clock`, `interactive mode` | The corresponding pane process and screen, prompt, shell, clock or interaction model. The table gives the commands in each class. [Coverage table](verification.md#coverage) |
| Command routing and targets | `command implementation`, `missing coverage row`, `command queue`, `nested command argument`, `command outside model: <command>`, `buffer command`, `key command`, `option command`, `environment command`, `interactive command`, `new-session creation`, `attach-session client changes`, `switch-client client changes`, `new-pane floating or modal`, `respawn`, `target resolution`, `target resolver fatal path`, `invalid Find state`, `resolved target lacks required fields`, `target session unavailable`, `resolved key pane`, `resolved paste pane`, `unknown client`, `no such alert pane`, `clientless error callback`, `invalid if-shell arguments` | A route from the parsed command to a modelled implementation: a command list or nested block in one executable step, a command with no coverage row or none in its module, a queued command with no delegate, a prompt command from a caller that is not literal, `if-shell` with fewer than two arguments, an error callback with no client, and the session, pane and client tables' entries for commands another module takes. A target the resolver reports as fatal or that lacks the session or pane the command needs, and a request naming a client or alert pane that is gone, also end here. One that appears in a run needs triage. [Argument preparation](../Tmuxspec/Server/Exec.lean#L686) · [Dispatch](../Tmuxspec/Server/Exec.lean#L488) · [Queue delegate](../Tmuxspec/Server/Queue.lean#L464) · [Target resolution](../Tmuxspec/Server/SessionsCore.lean#L76) |
| Format evaluation | `display format`, `list format`, `list filter format`, `format expansion`, `format expansion unavailable`, `unspecified time render`, and the command-specific `print format`, `pane title format`, `split size format`, `split title format`, `split directory format`, `mixed tiled split size format`, `move size format`, `floating geometry format`, `floating coordinate format`, `float conversion format`, `kill-pane filter format`, `respawn directory format`, `repeat count format`, `format`, `buffer format expansion`, `option row format expansion`, `scrollbar style expansion`, `automatic rename format expansion`, `hook monitor format expansion`, `hook monitor command expansion`, `wait-for event filter expansion` | Supply the missing format values, sort keys, width and locale data, or support the operation that the specific expansion reached. The command-specific messages name the template that failed: a `-P` print, title, size, directory, floating geometry or offset, filter, repeat count, `list-keys -F`, buffer list, option row, scrollbar style, automatic rename name, hook monitor or event filter. A custom `t/f` overflow has an unspecified upstream result. [Display](../Tmuxspec/Server/Panes.lean#L1432) · [Lists](../Tmuxspec/Server/ExecState.lean#L214) · [Format reasons](formats.md#outside-results) |
| Display-message command modes | `display-message clock format`, `display-message -I pane input`, `display-message format enumeration`, `display-message format trace`, `terminal status message` | Status messages on a terminal client, stdin to an empty pane, the process and terminal values that `-a` lists and the `-v` expansion trace, or a clock and zone observation and the command's time-enabled scan for the clock path. [Display reply](../Tmuxspec/Server/ExecStores.lean#L133) |
| Shell, timer and wait | `shell outcome unavailable or ambiguous`, `detach shell command`, `subscription timer`, `automatic rename needs the 500 ms timer`, `timer delay outside decimal range`, `run-shell -C without command`, `asynchronous completion order unavailable`, `CLI caller waits`, `command queue exhausted` | A supplied, unambiguous shell result or signal and its delivery order, the shell command that `detach-client -E` runs, timed subscription polling and the automatic rename timer, a `run-shell -d` delay outside the decimal range the model reads, a delayed `run-shell -C` with no command, the completion order of concurrent jobs, or a persistent CLI connection that can receive later wakeups. A command-line wait that a hook on the global queue wakes also needs the command-line client's own queue. Queue exhaustion needs a sufficient bound for terminating runs or a way to represent divergence. [Shell outcomes](../Tmuxspec/Server/Queue.lean#L181) · [Run-shell](../Tmuxspec/Server/Queue.lean#L219) · [Subscriptions](../Tmuxspec/Server/Clients.lean#L328) · [Executable replies](../Tmuxspec/Server/ExecExe.lean#L60) |
| Command-line and global queues | `command-line commands behind a waiting hook`, `hook behind a command-line job`, `relative source-file in a hook with no client`, `command-line waiter name unavailable` | A queue for the command-line client apart from the global queue, so a waiting lifecycle hook holds only the global queue and a command-line item waiting on a job holds only the client's own. The server's home directory for a hook with no client, and the command-line client's name (`ttyname` or `client-<pid>`) for `wait-for -l` or non-empty `-w` reaching a command-line waiter. [Hold checks](../Tmuxspec/Server/ExecQueue.lean) · [Witnesses](../Tmuxspec/Server/ExecCoverageHookQueue.lean) · [Waiter name witness](../Tmuxspec/Server/ExecCoverageWaiterName.lean) |
| Option and hook effects | `option runtime effects`, `option conversion or scope`, `option command changes the parser environment`, `alias changes the parser environment`, `hook event, monitor or timing`, `hook monitors`, `stored hook command list unavailable`, `invalid hook option value`, `automatic rename needs the pane's running program`, `automatic rename needs the pane's running program or another unavailable observation` | Apply the affected options to runtime behavior, such as changing the pane input buffer size, and supply missing hook events or observations such as wall-clock fire time. Option values with four-byte or locale-sensitive key spellings need that conversion, and option or alias values that change how later arguments parse need the parser to follow them. `set-hook -B`, `-E`, `-R` or `-T` and `show-hooks -B` that reach the option store need the hook monitors, events and timing the queue keeps, and a stored hook value that does not parse back needs its command list. Automatic rename needs the pane's running program. [Option dispatch](../Tmuxspec/Server/ExecStores.lean#L267) · [Hook observations](../Tmuxspec/Server/ExecQueue.lean#L1050) · [Automatic rename](../Tmuxspec/Server/OptionEffects.lean#L191) |
| Client and pane input | `floating modal input`, `floating pane mouse`, `resize-pane mouse or mode`, `mode command`, `mouse event`, `pane input mode`, `pane input reset`, `pane key encoding or mode`, `pane key write size`, `bracketed paste screen mode`, and `key` | Modal client input and mouse events, the pane's mode and key encoding, the screen reset for `send-keys -R`, the pane's bracketed paste mode for `paste-buffer -p`, repeated writes above 1 MiB, and four-byte key spellings. [Modal input](../Tmuxspec/Server/PanesFloating.lean#L237) · [Mouse](../Tmuxspec/Server/Exec.lean#L19) · [Keys](../Tmuxspec/Server/Keys.lean#L662) · [Pane writes](../Tmuxspec/Server/ExecKeys.lean#L151) |
| Client keys | `client key repeat-time`, `client key prefix-timeout`, `client key mouse event`, `client key pane mode`, `client key pane exit prompt`, `client key overlay` | For `send-keys -K`, model the key timers and supply the mouse event, pane mode, exit prompt or overlay handling reached by the key. [Client key handling](../Tmuxspec/Server/ExecQueue.lean#L1167) · [Key dispatch](../Tmuxspec/Server/Keys.lean#L637) |
| Key listings | `missing notes table`, `key rendering`, `display width`, `key listing status line` | Notes for `list-keys -N` when the prefix or root table is missing, key names the model cannot render, display widths it is not given, and a terminal status line for `list-keys -1`. [Row selection](../Tmuxspec/Server/Keys.lean#L393) · [Rendering](../Tmuxspec/Server/Keys.lean#L480) · [Status line](../Tmuxspec/Server/ExecKeys.lean#L218) |
| Terminals and server state | `attach terminal`, `attach terminal parent signal`, `detach terminal parent signal`, `switch terminal client`, `terminal redraw`, `terminal offsets and redraw`, `terminal clipboard`, `terminal colour report`, `terminal lock without session`, `nonempty unlock protocol payload`, `list terminal client`, `prompt history terminal output`, `show-buffer client output mode`, `show-buffer needs a client`, `client clipboard`, `control output character width`, `client suspend signal`, `screen hyperlinks`, `server jobs`, `server message log or terminals` | A terminal for clients that are not control clients: attaching, switching, redrawing and locking them, detaching them with `-P`, and the output that `list-clients`, `show-prompt-history` and `show-buffer` write to them or to no client. The clipboard and colour report, the signal to a parent or suspended client, the unlock message's payload, character widths for control output, the pane screen's hyperlinks, and the server's job list and message log. [Attach](../Tmuxspec/Server/Clients.lean#L637) · [Refresh](../Tmuxspec/Server/Clients.lean#L328) · [Locks](../Tmuxspec/Server/Locks.lean#L115) · [Client commands](../Tmuxspec/Server/Clients.lean#L816) |
| Pane output | `pane output affects alerts or hooks` | Observe what pane input causes the pane to write so the queue can apply activity, bell and silence monitoring and deliver the resulting hooks and notifications. [Pane output guard](../Tmuxspec/Server/ExecQueue.lean#L1145) |
| Retirement order | `client retirement order`, `client loss and pending job order`, `lost client's source completion in another queue` | Model the order of detach and close events when multiple clients retire with detach or close hooks registered. Order a job's completion against the loss of a client that is exiting when the queues stop, where tmux orders them by time: a timer with a positive delay, a shell process, a `source-file` read, or a second job while the same exit is pending. The first `run-shell -C` timer without a delay and a background job with no commands are modelled. Lose a client while a source completion or a pending `source-file` read credited to it waits in another queue: a global hook's `source-file` runs with no client in tmux, which still finishes that read and runs that completion after the loss, and with the current client in the model, which would drop both with the client. [Retirement guard](../Tmuxspec/Server/ExecQueue.lean#L2215) · [Job guard](../Tmuxspec/Server/ExecQueue.lean#L1510) · [Loss cases](../Tmuxspec/Server/ExecLossOrderCases.lean) · [Job cases](../Tmuxspec/Server/ExecLossJobCases.lean) · [Job coverage witnesses](../Tmuxspec/Server/ExecCoverageJobOrder.lean) · [Source completion cases](../Tmuxspec/Server/ExecCoverageExclusions5.lean) |
| Unattached session sweep | `destroy-unattached`, `destroy-unattached sweep on fresh attachment`, `unattached sweep reentry`, `unattached sweep closed destination`, `unattached sweep closed saved next session`, `exit sweep disposes a locked or exiting client`, `exit sweep and pending job order`, `exit sweep and client exit order`, `unattached sweep walk skips a session` | Run the `destroy-unattached` sweep that `kill-session` starts, and the one a fresh `new-session` attachment starts for the session the client leaves. Re-enter a session an enclosing visit is disposing, which can repeat without end, or leave a client on a session the same visit closes. Finish a pane move after the sweep closed its destination session, where tmux reads that closed session or the window that went with it. Continue a window kill's walk from the stale tree links of the session it saved as its next step after a host's sweep closed it, while a later session still links the window; the guard takes every such case, including those where the stale links would still reach the later session. Dispose of a locked or exiting client in the scan run when a client is lost, order a background job's completion against the command-line client's exit, and order several client losses by event delivery. With nothing recounted since `detach-client` or a terminal `server-access` removal marked the client, or for a client that left another way, split its loss's scan into the one `MSG_EXITING` runs with the last recount, which closes the sessions already eligible, and the one at the loss. After a recount, run the hooks and event waits that the `MSG_EXITING` scan fires before the loss. Follow whether a command recounted where the model does not: `set-option`, `set-window-option` or `set-hook` with `-q`, `-u` or `-U` that leave the options as they were, `select-layout` without `-n`, `-p`, `-E` or a layout, `join-pane` or `move-pane` that move no pane, `set-hook -B` and any settlement with a hook monitor. Keep the session tree, whose stale links make the scan skip the session after one it closes when that session had two children; the guard takes every name-order scan that closes a session with an earlier one present and then the next, the scans inside a disposition visit included. [Visit sweep](../Tmuxspec/Server/EventsSessions.lean#L172) · [Pane moves](../Tmuxspec/Server/PanesGroups.lean#L40) · [Saved next session](../Tmuxspec/Server/Groups.lean#L224) · [Exit sweep](../Tmuxspec/Server/ExecQueue.lean#L2159) · [Walk check](../Tmuxspec/Server/Clients.lean#L601) · [Visit walk check](../Tmuxspec/Server/EventsSessions.lean#L240) · [Job coverage witnesses](../Tmuxspec/Server/ExecCoverageJobOrder.lean) |
| Session groups and client disposition | `new-session -t session group`, `new-window session group`, `kill-session -g session group`, `kill-session session group`, `kill-session client disposition`, `kill-window session group`, `kill-window client disposition`, `unlink-window session group`, `unlink-window client disposition`, `move/link-window session group`, `move-window client disposition`, `swap-window session group`, `session group client disposition`, `break-pane group shuffle`, `move-window group relocation`, `disposition renumber collision`, `grouped floating kill with renumber collision`, `grouped floating transfer with renumber collision` | The plain session commands answer these when a session group or the clients of a destroyed session are involved, and the dispatcher sends those cases to the grouped and disposition paths first. Those paths still leave out a `break-pane -a` or `-b` that moves a window's only pane within one group, a `move-window -r`, a move within one group or from a session with `renumber-windows` set, and window renumbering that would collide after a grouped kill or a floating kill or transfer. [Grouped commands](../Tmuxspec/Server/SessionsGroups.lean#L398) · [Disposition guard](../Tmuxspec/Server/Exec.lean#L341) · [Floating guard](../Tmuxspec/Server/Exec.lean#L184) |
| Attachment and pending work | `new-session -A attach` and `not yet modelled` when session removal intersects pending work or hooks | The existing-session attachment path and the queue, hook and notification behavior when clients or sessions leave while work is pending. [New session](../Tmuxspec/Server/SessionsSpawn.lean#L322) · [Removal guard](../Tmuxspec/Server/ExecQueue.lean#L1398) |
| Layouts | `undefined layout selection`, `undefined JSON layout selection`, `floating JSON layout`, `split layout`, `move layout`, `move source layout`, `kill layout`, `kill mixed layout`, `break layout`, `break mixed layout`, `mixed transfer removal`, `trimmed mixed JSON`, `missing floating anchor`, `floating target pane outside window`, `respawn window layout`, `scrollbar style dimensions unavailable`, and `not yet modelled` on the direct JSON fallback for a floating layout | Represent undefined layout results and handle floating JSON when restoring a saved layout on a tiled window or when only the tiled target lookup succeeds. The split, move, kill and break messages name a layout edit with no result in the model, and the mixed ones the same edit in a window with floating panes. A floating anchor the edit cannot find, a JSON pane tree the model cannot trim to the window's panes, a target pane missing from its window's floating layout and respawning a zoomed window or one with a modal pane need the same. Scrollbar dimensions need a scrollbar style the model can measure. [Layout selection](../Tmuxspec/Server/Panes.lean#L1045) · [Direct JSON fallback](../Tmuxspec/Server/Exec.lean#L271) · [Mixed kill](../Tmuxspec/Server/PanesFloating.lean#L765) · [Scrollbar](../Tmuxspec/Server/ScrollbarGeometry.lean#L38) |
| Zoom and floating pane flags | `split-window -I`, `split-window -W`, `swap-pane -Z`, `break-pane -W floating`, `floating stdin/wait`, `mixed tiled stdin/wait`, `floating cwd/environment`, `mixed tiled cwd/environment` | The `-Z` zoom handling on `swap-pane`, stdin and waiting for exit (`-I`, `-W`) on new panes, a floating target for `break-pane -W`, and the `-c` directory and `-e` environment of a pane created in a window with floating panes. [Split](../Tmuxspec/Server/Panes.lean#L598) · [Floating panes](../Tmuxspec/Server/PanesFloating.lean#L237) · [Tiled panes in a floating window](../Tmuxspec/Server/PanesFloating.lean#L377) |
| Paths, files and caller information | `caller directory unavailable`, `buffer file read`, `buffer file write`, `buffer store fault`, `CLI output descriptor reuse`, `source-file read unavailable`, `source-file cwd unavailable`, `source-file directory snapshot unavailable`, `source-file glob character class locale unavailable` | Supply the caller directory, filesystem, stdin and stream outcomes that the command needs, a directory listing for `source-file` globs, and locale classification for affected globs. The buffer store also needs indices past its last automatic name and character widths for `show-buffer`. File callbacks and ordinary CLI buffer stdout are already represented for supported cases. [Queue](../Tmuxspec/Server/ExecQueue.lean#L1225) · [Buffer file writes](../Tmuxspec/Server/ExecStores.lean#L601) · [Source path](../Tmuxspec/Server/Queue.lean#L246) · [Source globs](../Tmuxspec/Server/QueueSource.lean#L101) |
| Invariant failures | `invariant`, `command invariant`, `server state invariant check`, `invalid buffer store` | Examine the concrete case. A state check that fails inside the queue answers with its own message: `server state invariant check` for the session check, `command invariant` for the grouped session and disposition checks, `invalid buffer store` for the buffer store and `not yet modelled` for a JSON layout. Some recorded upstream states, such as stale marks and aliased renumbering history, violate modeled invariants and would need a state representation and transitions that can express them. An unexplained invariant failure still needs triage. [Mark witness](../Tmuxspec/Server/PanesWfThm.lean#L708) · [Renumbering case](../Tmuxspec/Server/ExecStoreCases.lean#L222) · [Harness diagnostics](../compat/servertest.py#L7179) |

The [command coverage table](../Tmuxspec/Server/Coverage.lean#L23) gives
the individual form exclusions. The [exclusion witnesses](../Tmuxspec/Server/ExecCoverageExclusions4.lean#L432)
check reachable cases for those listed exclusions. `compat/docreasons.py` checks that each reason
in the table above is one the model answers and that the table lists every reason it can answer.
