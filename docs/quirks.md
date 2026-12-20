# Quirks

Run `python3 compat/quirks_table.py` to regenerate this page from [compat/quirks.json](../compat/quirks.json).

The model matches `reproduce` cases, declines `outside` cases, and leaves `undefined` outcomes unspecified.

## layout

| Id | Title | Model |
| --- | --- | --- |
| `layout.full-split-zero-rows` | A full-width split can leave a pane with zero rows | `reproduce` |
| `layout.zoomed-full-split-zero-rows` | A zoomed full split retains zero rows in the saved layout | `reproduce` |
| `layout.border-status-minimum-even-vertical` | Even-vertical can skip spreading when the status row leaves insufficient space | `reproduce` |
| `layout.full-split-server-exit` | A full-width split can end the server | `undefined` |
| `layout.split-before-oversize` | split-window -b -l larger than the pane gives one cell | `reproduce` |
| `layout.requested-size-reapplied` | A requested window size is applied again after later commands | `reproduce` |
| `layout.tiled-narrow-rows` | The tiled preset in a one-column window leaves rows narrower than the window | `reproduce` |
| `layout.tiled-narrow-server-exit` | The tiled preset with seven panes in a one-column window ends the server | `undefined` |
| `layout.spread-squeezes-nested-split` | Spread can shrink a nested split below what its panes can give, leaving a pane outside the window | `reproduce` |
| `layout.main-pane-height-zero` | main-pane-height 0 gives the main pane zero rows | `reproduce` |
| `layout.string-single-child` | A layout string can install a split with a single child | `reproduce` |
| `layout.string-empty-branch-server-exit` | A layout string with more cells than panes can end the server | `undefined` |
| `layout.json-active-on-last-stack` | A JSON layout without a puts the active pane on its own last-pane stack | `reproduce` |
| `layout.json-false-active-hides-last` | Setting a to false suppresses both validation and recording of l on that pane | `reproduce` |
| `layout.json-escaped-keys-raw` | JSON escapes are validated but never decoded, so escaped keys neither match nor collide | `reproduce` |
| `layout.json-root-repair-off-by-one` | Root size repair skips a split whose width and height are both one cell too large | `reproduce` |
| `layout.json-trim-exceeds-maximum` | Trimming excess JSON cells can grow a window past 10000 columns so its own dump is rejected | `reproduce` |
| `layout.json-v1-unary-unroundtrippable` | A unary split installed by a classic string dumps as JSON that select-layout rejects | `reproduce` |
| `layout.json-index-is-rank-id-ignored` | Pane IDs in JSON are ignored and i assigns cells by relative rank without reordering panes | `reproduce` |
| `layout.json-no-active-clears-last` | A JSON layout omitting a and l keeps the active pane but empties the last-pane stack | `reproduce` |
| `layout.json-unzooms-on-error` | A rejected JSON select-layout still unzooms a zoomed window | `outside` |
| `layout.json-trim-checks-before-drop` | Duplicate marks in trimmed cells still fail, while a sole active mark in a trimmed cell is dropped | `reproduce` |
| `layout.json-form-feed-leading-only` | A leading form feed dispatches to JSON while a form feed inside the JSON fails tokenization | `reproduce` |
| `layout.json-empty-string-and-null-rejected` | Empty strings, null, floats and non-object arrays fail even on ignored unknown keys | `reproduce` |
| `layout.retile-narrow-neighbour` | Retiling a floating pane can shrink a nested tiled neighbour below its minimum span | `reproduce` |

## parse

| Id | Title | Model |
| --- | --- | --- |
| `parse.assignment-after-semicolon` | A bare assignment after a semicolon discards earlier commands | `reproduce` |
| `parse.escaped-nul-truncates` | An escaped NUL byte cuts off the rest of the word | `reproduce` |
| `parse.byte-ff-as-eof` | A 0xff byte in a string is read as end of input | `reproduce` |
| `parse.unicode-above-max` | \\U accepts code points beyond Unicode | `reproduce` |
| `parse.unterminated-quote` | A quote left open at the end of the input is accepted | `reproduce` |
| `parse.repeated-optional-flag` | A repeated optional-value flag drops its argument when printed | `reproduce` |
| `parse.print-drops-double-dash` | Printing a command drops -- before a dash-leading positional argument | `reproduce` |
| `parse.elif-assignment-after-match` | Assignments in %elif and %else run even after an earlier %if matched | `reproduce` |
| `parse.single-quote-vis-escape` | Single-quoted output backslash-escapes characters that single quotes keep literal | `reproduce` |
| `parse.alias-disables-block-aliases` | Expanding a command-alias disables configured aliases inside its block arguments | `reproduce` |
| `parse.nul-ends-percent-keyword` | A NUL byte in a sourced file ends a % keyword and leaves an empty condition | `reproduce` |
| `parse.nul-protects-quoted-hash` | A NUL byte after # in a multiline quoted string suppresses comment stripping and truncates the word | `reproduce` |
| `parse.plain-assign-clears-hidden` | A plain assignment to a hidden variable clears its hidden mark | `reproduce` |

## find

| Id | Title | Model |
| --- | --- | --- |
| `find.active-session-unset` | @, \{active\} and \{current\} from an attached client leave the session unset | `reproduce` |
| `find.active-server-exit` | Passing @, \{active\} or \{current\} to a session-type command from an attached client ends the server | `undefined` |
| `find.tmux-pane-uses-current` | TMUX\_PANE selects only the session, so an empty target resolves its current window and active pane | `reproduce` |
| `find.pane-exact-literal` | A bare =name is not stripped as an exact-match prefix on a pane-type target | `reproduce` |
| `find.bare-dollar-session-id` | A bare $ is parsed as a session id instead of the highest-index window token | `reproduce` |
| `find.double-link-ambiguous` | A window linked twice into one session makes its own exact name ambiguous | `reproduce` |
| `find.exact-index-beats-name` | A numeric window name loses to the window at that index, even in exact mode | `reproduce` |
| `find.pane-target-fallback` | A bare pane-type target that names no pane falls back to a window and then to a session | `reproduce` |
| `find.link-window-breaks-mark` | link-window on the marked window leaves a mark that no longer validates | `undefined` |
| `find.large-offset-linear` | A large +N window offset is walked one step at a time up to INT\_MAX | `reproduce` |
| `find.quiet-exits-zero` | A quiet lookup failure such as move-window -r -t nosuch exits 0 with nothing printed | `reproduce` |
| `find.fnmatch-utf8-bytes` | Pattern ?? matches a session named by one two-byte UTF-8 character | `reproduce` |
| `find.fnmatch-range-limit` | A bracket range in a pattern skips characters above U+00FF under tmux's locale | `reproduce` |
| `find.position-top-border` | A position word on a border row picks the lower pane when pane-border-status is top | `reproduce` |
| `find.canfail-partial-state` | A failed CMD\_FIND\_CANFAIL lookup leaves partial state that display-message pairs with a foreign pane | `reproduce` |
| `find.exact-window-maps-alias` | Exact window mode still expands special aliases such as \{last\} before exact lookup | `reproduce` |
| `find.exact-window-session-prefix` | A bare =name on a window target still falls back to non-exact session prefix matching | `reproduce` |
| `find.double-sign-offset` | Window offsets accept a second sign such as ++2 because the suffix is parsed with strtonum | `reproduce` |

## options

| Id | Title | Model |
| --- | --- | --- |
| `options.builtin-scope-flags` | Built-in options silently ignore -s, -w, set-window-option and non-pane -p, and -gp picks the pane over -g | `reproduce` |
| `options.failed-string-local` | A failed validation check on a string option leaves a new local entry on a child tree | `reproduce` |
| `options.failed-array-prefix` | A failed whole-array assignment leaves the array cleared with the valid items before the failing one | `reproduce` |
| `options.append-unset-local` | set-option -a on an unset local option ignores the inherited value | `reproduce` |
| `options.malformed-key-uninit` | A malformed array key reads an uninitialised ambiguous flag and can print either ambiguous option or invalid option | `undefined` |
| `options.unset-panes-exit` | set-option -U on a window scope with an unresolved target or no session ends the server | `undefined` |
| `options.user1000-truncated` | Key User1000 is accepted and printed truncated as User100 | `reproduce` |
| `options.gray50-rounds-down` | Colour gray50 rounds down to #7f7f7f instead of #808080 | `reproduce` |
| `options.default-size-glob` | default-size checks only the glob \[0-9\]\*x\[0-9\]\* and accepts values such as 0foox0bar | `reproduce` |
| `options.default-shell-dir` | default-shell accepts an executable directory such as /tmp | `reproduce` |
| `options.show-colour-hash` | show-options prints #rrggbb colour options unquoted, so reparsing treats # as a comment | `reproduce` |
| `options.show-command-semi` | show-options prints command options unquoted, so a semicolon in the value splits commands on reparse | `reproduce` |
| `options.unset-panes-with-o` | set-option -Uo fails with already set on a set option, whereas -uo succeeds | `reproduce` |
| `options.show-scalar-index` | show-options accepts an array subscript on a scalar option and prints it with the normalised key | `reproduce` |
| `options.empty-array-star` | An inherited empty array prints without \* on single-option show-options -A and with \* in a full -A listing | `reproduce` |
| `options.hex-key-unicode` | Hex ASCII key 0x20 encodes as a Unicode key and prints as a raw space instead of Space | `outside` |
| `options.caret-key-lower` | Short ^A key syntax lowercases letters to C-a, unlike C-A | `reproduce` |
| `options.show-all-user-skip` | Full show-options -A omits inherited @ user options even though single-option -A prints them with \* | `reproduce` |
| `options.show-missing-key` | show-options on a missing array key exits 0 and prints a trailing space for colour arrays or '' for string arrays | `reproduce` |
| `options.style-unknown-range` | style\_parse accepts unknown range= kinds such as range=unknown\|stuff | `reproduce` |
| `options.style-format-skip` | Any #\{ substring in a style or colour option bypasses validation completely | `reproduce` |
| `options.monitor-target-junk` | set-hook -B accepts trailing garbage after a pane or window id in its target field | `outside` |
| `options.choice-omit-local` | Omitting the value on a choice option at index 2 or higher writes a local copy of the inherited choice | `reproduce` |
| `options.user-hook-hidden` | Registering @name with set-hook permanently hides any @name option on every tree from show-options without -H | `reproduce` |

## format

| Id | Title | Model |
| --- | --- | --- |
| `format.display-message-strftime-prepass` | display-message -p runs strftime before scanning formats, collapsing %% even inside #\{l:...\} | `outside` |
| `format.reentrant-loop-static-array` | Nesting a same-kind loop overwrites sort.c's static array and corrupts the outer iteration | `outside` |
| `format.chained-loop-shared-sort` | Chained loop modifiers share one sort\_crit, letting another loop's sort flags sort the winner | `reproduce` |
| `format.trim-odd-hashes-marker` | Left truncation rewrites odd hash runs to even runs and appends the marker without truncating | `reproduce` |
| `format.trim-detaches-combining-mark` | Truncation separates zero-width combining marks from their base character | `outside` |
| `format.bad-utf8-width-trim-asymmetry` | Invalid UTF-8 is consumed differently by format\_width, format\_trim\_left and format\_trim\_right | `outside` |
| `format.pad-counts-style-bytes` | Padding p measures raw byte width including #\[...\] style escapes while w and = ignore them | `reproduce` |
| `format.unclosed-style-zero-width` | An unclosed #\[ collapses format\_width to zero and prevents right truncation | `reproduce` |
| `format.arithmetic-negative-precision` | Arithmetic e accepts negative precision and emits six decimal places even in integer mode | `reproduce` |
| `format.arithmetic-epsilon-gap` | Floating-point e/== and e/!= both return 0.00 when the operands differ by exactly 1e-9 | `outside` |
| `format.arithmetic-div-by-zero` | Arithmetic e does not guard division by zero, printing inf, -nan, or INT64\_MIN | `outside` |
| `format.strip-drops-hashes-and-trailing` | format\_strip on t/f strips every # in a run before a delimiter and strips a trailing # | `outside` |
| `format.literal-escaped-close-truncates` | A trailing # before \} in #\{l:...\} escapes the closing brace and truncates the outer scan | `reproduce` |
| `format.modifier-args-expand-before-rollback` | An unknown modifier rolls back the prefix and falls back to inner-template expansion | `reproduce` |
| `format.regsub-zero-length-skips-start` | s substitution skips a zero-length match at offset 0 but matches the empty end of string | `outside` |
| `format.style-default-keeps-align` | #\[default\] resets colours and attributes but preserves align=, unlike #\[noalign\] | `reproduce` |
| `format.conditional-self-expansion-false` | A conditional treats an expanded condition as false when its output equals the condition text | `reproduce` |
| `format.inner-template-skips-lookup-mods` | Lookup modifiers b, d, q and t are silently ignored when the body contains #\{ | `reproduce` |
| `format.literal-unescape-brace-depth` | format\_unescape decrements brace depth on #\} inside nested #\{...\} and unescapes later escapes | `reproduce` |

## env

| Id | Title | Model |
| --- | --- | --- |
| `env.show-g-rejects-missing-t` | show-environment -g fails when -t names a missing session, whereas set-environment -g ignores -t | `reproduce` |
| `env.setenv-g-at-writes-and-fails` | set-environment -g -t @ without a client reports no current client yet still writes the global variable and exits 1 | `outside` |
| `env.setenv-h-r-preserves-hidden` | set-environment -hr leaves a new removed entry visible, while -r keeps an existing hidden entry hidden | `reproduce` |
| `env.show-wrong-visibility-silent` | show-environment on a named variable with the wrong -h flag exits 0 with no output | `reproduce` |
| `env.update-unmatched-wildcard-clear` | An unmatched wildcard in update-environment inserts a literal wildcard tombstone into the session environment | `reproduce` |

## buffers

| Id | Title | Model |
| --- | --- | --- |
| `buffers.clean-name-doubles-backslash` | Setting a buffer with a backslash in its name stores doubled backslashes, breaking lookup by the original name | `reproduce` |
| `buffers.empty-data-skips-validation` | set-buffer with empty data succeeds silently even with an empty buffer name | `reproduce` |
| `buffers.list-r-without-O-inert` | list-buffers -r without -O leaves the buffer order unchanged | `reproduce` |
| `buffers.sample-clips-mid-escape` | buffer\_sample truncates escaped text at byte 200 and can split a multi-byte escape sequence | `reproduce` |
| `buffers.append-without-b-new-auto` | set-buffer -a without -b creates a new automatic buffer instead of appending to the top buffer | `reproduce` |
| `buffers.only-named-three-outcomes` | With only named buffers present, default paste-buffer succeeds silently while show-buffer reports no buffers and delete-buffer reports no buffer | `reproduce` |

## keys

| Id | Title | Model |
| --- | --- | --- |
| `keys.unbind-q-exit-zero` | unbind-key -q on an error exits 0 with no output yet still aborts later commands in the same ; group | `reproduce` |
| `keys.unbind-all-root-recreates` | unbind-key -aT root immediately recreates an empty root table instead of removing it | `reproduce` |
| `keys.list-notes-missing-table-exit` | list-keys -N without -T ends the server after unbind-key -aT prefix | `undefined` |
| `keys.note-zero-falls-back` | A binding whose note is "0" prints its command instead of its note under list-keys -N | `reproduce` |
| `keys.hex-ascii-distinct-from-char` | A binding on 0x41 prints as A in list-keys yet fails lookup by A with unknown key | `outside` |
| `keys.ctrl-nul-strchr` | send-keys C-\[NUL\] writes a NUL byte to the pane because C strchr matches the string terminator | `reproduce` |
| `keys.meta-ctrl-reject-partial` | send-keys M-C-# writes a stray ESC byte before falling back to literal M-C-# | `reproduce` |

## server

| Id | Title | Model |
| --- | --- | --- |
| `server.move-window-r-double-link-hang` | move-window -r hangs the server forever when a double-linked window has both links in lastw | `undefined` |
| `server.move-window-r-curw-in-lastw` | move-window -r inserts curw into its own lastw when the current window is also linked in lastw | `reproduce` |
| `server.kill-window-a-double-link-destroys` | kill-window -a kills the targeted window too and destroys the session when it is linked twice | `reproduce` |
| `server.swap-pane-cross-window-resurrects-mark` | Cross-window swap-pane hides the marked pane without clearing it, and swapping back resurrects the mark | `reproduce` |
| `server.break-pane-occupied-index-unzooms` | A rejected break-pane unzooms its mixed source window | `reproduce` |
| `server.kill-pane-filter-unzooms-with-no-matches` | Bulk kill unzooms even when its filter rejects every pane | `reproduce` |
| `server.rotate-window-keeps-unfitted-overlay-size` | Rotation copies the full-window display size of an unfitted zoom overlay | `reproduce` |
| `server.tiled-new-pane-on-zoomed-float-exit` | new-pane -L aimed at a zoomed floating pane ends the server | `undefined` |
| `server.select-pane-direction-saves-overlay-geometry` | A directional selection saves changes to a zoom overlay even when focus stays put | `reproduce` |
| `server.swap-pane-direction-error-unzooms` | A rejected directional swap unzooms a zoomed floating pane | `reproduce` |
| `server.swap-pane-d-same-window-asymmetry` | swap-pane -d within one window keeps the active pane when it is -s but changes active when it is -t | `reproduce` |
| `server.swap-window-d-selects-noncurrent` | swap-window -d switches the active window when swapping two non-current windows | `reproduce` |
| `server.swap-window-breaks-target-mark` | swap-window breaks the mark when the target window holds the marked pane | `reproduce` |
| `server.list-windows-panes-line-is-total` | list-windows and list-panes bind #\{line\} to the total row count n on every row instead of the 0-based index i | `reproduce` |
| `server.new-window-S-b-clobbers-wl` | new-window -S -b -n misses an existing name and silently ignores -b because the scan clobbers wl to NULL | `reproduce` |
| `server.last-pane-empty-stack-two-panes` | last-pane with an empty last\_panes stack switches panes in a two-pane window but fails with three or more panes | `reproduce` |
| `server.break-pane-d-single-pane-wraps-max` | break-pane -d on a single-pane current window at the minimum index wraps active\_window\_index to the maximum index | `reproduce` |
| `server.canfail-options-vs-display-window` | For a CANFAIL target with valid session and missing window, display-message sees the current window while show-options rejects it | `reproduce` |
| `server.canfail-ambiguous-window-writes-first` | set-window-option on an ambiguous window name silently succeeds and writes to the lowest-index matching window | `reproduce` |
| `server.display-message-canfail-nulls-client` | From an attached client, display-message -p on a missing target clears the client instead of falling back to the client's session | `reproduce` |
| `server.set-buffer-append-strips-automatic` | set-buffer -a -b buffer0 strips the automatic flag so bare delete-buffer and #\{buffer\_name\} no longer see it | `reproduce` |
| `server.group-current-replacement-failed-spawn` | A failed spawn while replacing a group's current slot can end the server | `undefined` |
| `server.group-rekey-history-alias-hang` | An automatic rekey after removal can make a grouped session's history query hang | `undefined` |
| `server.group-new-session-t-collision-desync` | new-session -t onto an ungrouped session whose name matches an existing group appends it without syncing its windows | `reproduce` |
| `server.group-move-window-r-desync` | move-window -r renumbers only the target member of a session group and leaves peers out of step | `reproduce` |
| `server.group-move-window-b-same-group-desync` | move-window -b shifts target indexes before rejecting same-group relocation | `reproduce` |
| `server.group-kill-window-diff-base-index-desync` | kill-window with renumber-windows on renumbers each group peer with its own base-index | `reproduce` |
| `server.group-move-window-implicit-renumber-desync` | move-window without -s with renumber-windows on renumbers only the source member of a group | `reproduce` |
| `server.set-hook-R-cycle-hangs` | A cyclic set-hook -R hook runs without a recursion limit and hangs the server | `reproduce` |
| `server.select-window-detached-rearms-activity` | Selecting a window in a detached session with monitor-activity on re-arms window\_activity\_flag after settling | `reproduce` |
| `server.rotate-window-float-zorder` | rotate-window on a window with two floats leaves a tile before a float in list-panes -O z | `reproduce` |
| `server.wait-for-signal-client-order` | wait-for -S resumes waiting clients in client-list order rather than wait arrival order | `reproduce` |
| `server.new-window-k-resurrects-mark` | new-window -k leaves marked\_pane dangling and allocator reuse can resurrect pane\_marked\_set on the replacement pane | `undefined` |
| `server.startup-source-file-depth-kept` | Each source-file run while the configuration loads raises the nesting depth for good, so the 51st is refused | `reproduce` |
| `server.cli-show-buffer-consumes-stdout` | A CLI show-buffer consumes stdout for the command list | `reproduce` |
| `server.cli-save-buffer-consumes-stdout` | A CLI save-buffer to - writes raw bytes and consumes stdout | `reproduce` |
| `server.cli-print-before-show-buffer` | A CLI print prevents a following show-buffer from opening stdout | `reproduce` |
| `server.list-panes-format-overwrites-sort-array` | A pane loop can make list-panes revisit a pane | `reproduce` |
| `server.list-windows-format-overwrites-sort-array` | A window loop overwrites the per-session list-windows array | `reproduce` |
| `server.list-sessions-format-overwrites-sort-array` | A session loop can make list-sessions revisit a session | `reproduce` |
| `server.floating-only-resize-repeats-on-cli-exit` | A floating-only window can emit two resize events without changing size | `reproduce` |
| `server.relink-after-foreign-link-resurrects-mark` | A mark that link-window moved onto another session's link can validate again once that link is freed and a new link of the window is made in the mark's session | `undefined` |

## resolved

tmux no longer gives the recorded result for these replays. `compat/quirks.py` runs each one against the pinned build and fails if the old result returns.

| Id | Title | Last seen in | Fixed in | Upstream commit |
| --- | --- | --- | --- | --- |
| `layout.border-status-mixed-spread` | Spread can place a pane outside the window when it skips a nested split | 3.8 | 3.8a | [`566c2de68`](https://github.com/tmux/tmux/commit/566c2de6816acd345fd852387f3dbf940fcfe3fa) |
| `layout.spread-mixed-parent` | Spreading a parent that mixes a pane with a nested split pushes a pane out of the window | 3.8 | 3.8a | [`566c2de68`](https://github.com/tmux/tmux/commit/566c2de6816acd345fd852387f3dbf940fcfe3fa) |
| `server.rotate-window-keeps-unfitted-float-size` | Rotation copies the full-window display size of an unfitted float | 3.8 | 3.8a | [`839f682ce`](https://github.com/tmux/tmux/commit/839f682ce0b330a770977f3fdf569275a00c059f) |
