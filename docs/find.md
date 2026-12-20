# Target resolution model

A target is the argument tmux has already parsed for a session, window or pane lookup. The
model takes a server snapshot, the command's context, a target type and flags. It returns what
the lookup found, or the diagnostic and the state left by a failed lookup.

## What is modelled

A find state holds optional references to a session, a winlink, a window and a pane, and a
separate signed index, initially `-1`. A winlink is a window's entry at one index in one
session. The same window can have several links in one session or across sessions. The
index can name a destination slot or come from an earlier choice even when the winlink is
present. Names, targets and diagnostics are lists of bytes.

Files in the table are under `Tmuxspec/Find`.

| Source | C | Lean | File |
| --- | --- | --- | --- |
| `cmd-find.c` | `cmd_find_clear_state`, `cmd_find_empty_state`, `cmd_find_valid_state`, `cmd_find_copy_state` | the defaults of `FindState`, `emptyState`, `validState`, copying the record in `defaultTarget` and the marked-target branch | `Types.lean`, `Server.lean`, `Target.lean` |
| `cmd-find.c` | `cmd_find_inside_pane`, `cmd_find_client_better`, `cmd_find_best_client`, `cmd_find_current_client`, `cmd_find_client` | `insidePane`, `newer`, `bestClient`, `currentClient`, `clientMatches`, `findClient` | `Server.lean` |
| `cmd-find.c` | `cmd_find_session_better`, `cmd_find_session_valid`, `cmd_find_best_session`, `cmd_find_best_session_with_window`, `cmd_find_best_winlink_with_window` | `sessionBetter`, `sessionValid`, `bestSession`, `bestSessionWithWindow`, `bestLinkTo`, `bestHost`, `bestLink` | `Server.lean`, `Target.lean` |
| `cmd-find.c` | `cmd_find_from_session`, `cmd_find_from_winlink`, `cmd_find_from_session_window`, `cmd_find_from_window`, `cmd_find_from_winlink_pane`, `cmd_find_from_pane`, `cmd_find_from_nothing`, `cmd_find_from_client`, and the no-event case of `cmd_find_from_mouse` | `fromSession`, `fromWinlink`, `fromSessionWindow`, `fromWindow`, `fromWinlinkPane`, `fromPane`, `fromNothing`, `fromClient`, `fromMouse` | `Server.lean` |
| `cmd-find.c` | `cmd_find_get_session`, `cmd_find_get_window`, `cmd_find_get_window_with_session`, `cmd_find_get_pane`, `cmd_find_get_pane_with_session`, `cmd_find_get_pane_with_window` | `getSession`, `getWindow`, `getWindowInSession`, `getPane`, `getPaneInSession`, `getPaneInWindow` | `Target.lean` |
| `cmd-find.c` | `cmd_find_map_table`, `cmd_find_target` | `applyAliases`, `splitTarget`, `preparePart`, `selectCurrent`, `resolveParts`, `resolveWithCurrent`, `resolve`, `resolveTarget` | `Target.lean`, `Resolve.lean` |
| `session.c`, `server.c` | `session_alive`, `session_find`, `session_find_by_id`, `session_find_by_id_str`, `session_has`, `server_check_marked` | session membership in `validState` and `sessionValid`, `sessionByName`, `sessionById`, `sessionByIdText`, `sessionHas`, `checkMarked` | `Server.lean` |
| `window.c` | `window_find_by_id`, `window_find_by_id_str`, `window_pane_find_by_id`, `window_pane_find_by_id_str`, `winlink_find_by_index`, `winlink_find_by_window`, `window_has_pane` | `windowById`, `windowByIdText`, `paneById`, `paneByIdText`, `linkAt`, `firstLinkTo`, `windowHasPane` | `Server.lean` |
| `window.c` | `winlink_next_by_number`, `winlink_previous_by_number`, `window_pane_next_by_number`, `window_pane_previous_by_number`, `window_pane_at_index` | `cycle`, `paneAtIndex` | `Target.lean` |
| `window.c` | `window_find_string`, `window_get_active_at`, `window_pane_contains` | `position`, `positionTable`, `Geometry.activeAt`, `Geometry.topStatusHit`, `Geometry.contains` | `Geometry.lean` |
| `window.c` | `window_pane_find_up`, `window_pane_find_down`, `window_pane_find_left`, `window_pane_find_right`, `window_pane_choose_best` | `neighbor`, `Geometry.adjacent`, `Geometry.crossMatches`, `Geometry.chooseBest`, `Geometry.preferActive` | `Geometry.lean` |
| C library or `compat/strtonum.c` | `strtonum` and its decimal `strtoll` conversion as used by the lookups | `strtonum`, `Resolution.decimal` | `Server.lean` |
| C library and `compat.h` | `strcmp`, `strncmp`, `strlen`, `strchr` and `strcasecmp` as used for equality, prefixes, splitting and position words, and `timercmp` for recency | byte equality and length, `hasPrefix`, `splitFirst`, `Geometry.asciiLower`, `newer` | `Server.lean`, `Target.lean`, `Geometry.lean` |
| glibc 2.39, `posix/fnmatch.c` and `posix/fnmatch_loop.c` | `fnmatch(pattern, name, 0)`, the conversion with `mbsrtowcs` and the `internal_fnwmatch` and `internal_fnmatch` passes | `fnmatchWith`, `fnmatch`, `FnmatchImpl.decode`, `FnmatchImpl.wideMatch`, `FnmatchImpl.matchCore` | `Fnmatch.lean` |

The current state is chosen before any target is read. A valid mark wins with
`DEFAULT_MARKED`, then a valid command queue current state, then the state found from the
command's client. An attached client supplies its session's current window and active pane.
For an unattached client the resolver tries an open pane TTY match, then `TMUX_PANE`. If that
finds a pane in a linked window, it uses the best session hosting that window. The result names
that session's current link, window and active pane, and keeps the index of the containing
window's chosen link. The fallback is the best valid session over all sessions. The most recent
session wins, with ties kept in name order. `PREFER_UNATTACHED` puts sessions with no attached
clients first. Within a chosen session, the current link to a window wins if it matches,
followed by the first matching link in index order.

An omitted or empty target uses the chosen current state, resetting its index in
`WINDOW_INDEX` mode. The whole targets `@`, `{active}` and `{current}` use the command's own
attached client and leave the result's session unset. The mark has its own whole targets
`~` and `{marked}`. The other targets split at the first colon and then at the first dot in
the remainder, or at the first dot in the whole string if there is no colon. A bare target
starting with `$`, `@` or `%` has the type of that sigil. Other bare targets start with the
requested type.

A session part tries an id or an exact session or client name, then a unique session name
prefix, then a unique pattern match. Within a session a window part tries an id, a relative
offset, a history or endpoint token, an index, then exact name, prefix and pattern in that order.
Name matches count links, so two links to the same named window can be ambiguous. A pane part
tries an id, the last pane, a direction, a relative offset, a pane index and a position word.
Without a colon, a failed window lookup can try a session. A bare pane lookup can try a
window if its pane lookup fails. One leading `=` on a session or window part selects exact
mode for that part.
Session exact mode skips prefix and pattern. Window exact mode also skips offsets and the
history and endpoint tokens. Both parts still allow ids, and an exact window part still accepts
a numeric index. Aliases such as window `{last}` and pane `{top-left}` are replaced before
lookup, even in exact mode.

With `WINDOW_INDEX`, a number can name an unused window slot and an offset is added to the
current link's index. Ordinary offsets count existing links or panes cyclically in their
respective list orders. A parsed pane part is refused in destination-index mode.

The model takes these as given:

- The sessions in bytewise name order, with ids, stored names, attachment counts, activity
  order, indexed links, current links and window history. The links are in index order.
- Windows with ids, stored names, sizes, effective `pane-base-index` and border status, ordered
  pane lists, active and last panes, a modal pane if set, and z-order. A pane has an id, TTY,
  open-PTY bit, activity point, raw and full rectangles, visibility, and floating and borderless
  bits. The full rectangle includes reserved scrollbar space.
- Clients in queue order, with names, TTYs, optional sessions, activity order and optional
  `TMUX_PANE` values. The snapshot also carries the marked state, and the context supplies the
  command's client and queue current state.
- `resolve` takes pattern, position and direction functions in `Given`. `resolveTarget` uses
  the definitions in `Fnmatch.lean` and `Geometry.lean`.

Fixed in the model are 32-bit id and index bounds, decimal conversion with an optional sign
and leading ASCII whitespace, `/dev/` for the shortened client TTY, and ASCII case folding for
the position words. The pattern matcher has the flags-zero glibc 2.39 rules with UTF-8
`LC_CTYPE`, C collation and `POSIXLY_CORRECT` unset. It tries decoded symbols first, accepting
glibc's one- to six-byte forms, and then tries bytes if conversion or wide matching fails.
It handles wildcards, escapes and bracket expressions, including ranges, classes, equivalence
classes, collating symbols and malformed forms. Neither slash nor leading dot has special
meaning.

Outside the model:

- Mouse events. `=` and `{mouse}` behave as with no event.
- Computing pane rectangles, visibility and floating state from layout, zoom and scrollbar
  options. The geometry lookups use those fields as supplied.
- The non-ASCII tables for `alpha`, `lower`, `upper`, `punct` and `combining`.
  `fnmatchWith` takes membership in those five classes as a parameter. The built-in `fnmatch`
  supplies false for those queries, which also affects classes derived from them.
- Server transitions, including changes to links and marks, object lifetimes, and the
  command queue's handling of a lookup result. Links are identified by session and index
  within one snapshot. A diagnostic records whether it is reported. The command's return
  status and the delivery of the diagnostic are outside the result.
- Activity times beyond their order. The model takes the activity values as given and
  compares seconds, then microseconds, preserving ties.
- NUL in C string inputs and allocation failure.

## The memos behind it

[spec/find.md](spec/find.md) and [spec/find-helpers.md](spec/find-helpers.md) are the readings of
the target resolver and its helpers at the pinned commit. They give the dispatch order, the
state each branch leaves and the inputs read from the server, with C file and line references.
[spec/fnmatch.md](spec/fnmatch.md) gives the flags-zero glibc rules and the locale settings the
model uses. [spec/find-observe.md](spec/find-observe.md) shows how to build a state and observe
the lookup through commands on a real server.

## What is proved

`WellFormed` describes the snapshot in the theorems that require it. Session, window and pane
ids are distinct in their own registries. Sessions are strictly ordered by name, links are
strictly ordered by index within each session, and every link points to a recorded window.
Each session's current link and each window's active pane exist in their respective lists.
History entries are distinct and belong to those lists, and pane history excludes the active
pane. A modal pane, if any, is the active pane. Each z-order lists the same ids as the pane
list, and each attached client names a recorded session. Ids, attachment counts, window sizes,
pane sizes and activity points fit unsigned 32-bit values. Link indices fit nonnegative signed
32-bit values, pane base indices are at most 65535 and raw and full offsets fit signed 32-bit
values. Stored names, TTYs and `TMUX_PANE` values are NUL-free.

### Never fatal

- `resolve_not_fatal` and `Resolution.neverFatal` say that on a `WellFormed` snapshot,
  `resolve` never returns `fatal`, for any given matching and geometry functions, context,
  target, type and flags. `Resolution.fromClient_valid` shows that on the same snapshot, a
  state returned by `fromClient` passes `validState`.

### What a found state is

`validState` requires all four references. The session must exist, the link must belong to the
session and name the window, and the pane must belong to that window. The separate index does
not take part in the test. `GivenSound` asks only that for each window in the snapshot,
successful position and direction queries return an id from that window's pane list.

- `resolve_found_shape` assumes `WellFormed`, `GivenSound` and a `found` result. The state
  passes `validState`, or it comes from whole `@`, `{active}` or `{current}` and is a valid state
  with its session cleared, or it is a destination state with `WINDOW_INDEX` set and no pane.
  A `DestinationState` has a recorded session and its current link's window, with no link in
  the result and no link in that session at the result index converted to a natural number.
- `resolve_found_consistent` takes the same hypotheses. Each session and window reference
  present resolves to a recorded object. A present link resolves within its own session and
  agrees with the session and window fields where present. A present pane belongs to the
  window named in the result.
- `resolve_found_valid` takes the same hypotheses with `WINDOW_INDEX` off and the three
  whole client-current targets excluded. The state passes `validState`.
- `resolve_empty` assumes `WellFormed` and an omitted or empty target, with any `Given`.
  It returns the chosen current state, with index `-1` in `WINDOW_INDEX` mode, or an empty
  failed state with `no current target` if no current state is chosen. Either quiet flag
  silences that message.

### Which object an id or a name picks

All of the following assume `WellFormed`. The theorems about `resolve` in this group also
assume that `selectCurrent` returns some state. They allow any `Given`.

- `id_lookups_exact` says a numeric session or window lookup returns an object exactly when
  it belongs to its registry and has that id. A pane lookup returns a window and pane exactly
  when the window is recorded, the pane belongs to it and the pane has that id.
  `session_target_state_exact` assumes the session belongs to the snapshot and identifies
  the session-only result as its current link, that link's window and its active pane, with
  the separate index `-1`.
- `ranked_host_none_iff` says the ranked session and link lookup has no result exactly when
  no session has a link to the window id, for any flags.
- `resolve_session_id`, `resolve_window_id` and `resolve_pane_id` take a bare sigil followed
  by one or more ASCII digits of value `n`, allowing leading zeros, for any requested type.
  `$n` uses the session with that id and its session-only state. `@n` uses the window's ranked
  host and link and the window's active pane. `%n` uses the owning window's ranked host and
  link and the named pane. The latter two set the separate index to the selected link's
  index. A missing id gives the corresponding `can't find …` error with an empty state.
  If the window or pane exists and its window has no host, the failure retains the window
  or the window and pane respectively. With `WINDOW_INDEX` set the pane theorem instead
  gives `can't specify pane here` and an empty state, regardless of whether the pane exists.
- `session_exact_wins` takes a bare session-type target equal to the name of a session in the
  snapshot. The name must be a `PlainName`: nonempty, free of colons and dots, with no leading
  `$`, `@`, `%` or `=`, and unequal to the whole targets
  `@`, `{active}`, `{current}`, `=`, `{mouse}`, `~` and `{marked}`. It returns that
  session's session-only state for any flags.
- `session_prefix` takes a bare session-type `PlainName` with no exact session-name or client
  lookup hit (the latter with empty context) and at least one session name with that prefix.
  It returns the session-only state if exactly one prefixed name exists and `EXACT_SESSION`
  is off. Otherwise it fails.
  `session_pattern` takes the same kind of target with no exact hit and zero prefix hits.
  It returns the session-only state if exactly one name matches the given pattern predicate
  and `EXACT_SESSION` is off. Otherwise it fails.
- `session_exact_flag` takes a session-type target of the form `=name` with a `PlainName`
  after the equals sign. It returns the session-only state of the exact session name or,
  if absent, the session of the client lookup. If neither yields a session, it fails. The
  session name theorems that can fail give `can't find session: ` with the component as
  searched, an empty state and the usual quiet rules.
- `window_exact_wins` and `window_ambiguous` take `session:window` for any requested
  type. The session must be in the snapshot and its name must be nonempty, contain no
  colon and start with neither `$` nor `=`. The window part must be a `PlainName` that
  starts with neither `+` nor `-`, fails conversion to an index in 0 through 2147483647,
  differs from `!`, `^` and `$`, and is unchanged by the window alias table. If exactly
  one link has that name, the former returns the session, that link, its window, the active
  pane and the link's index. If at least two links have the exact name, the latter gives
  `can't find window: ` with that name and the usual quiet rules. Its failure keeps the
  session, the first matching link and the session's current window, with no pane and index
  `-1`.

`NamesThm.lean` also has concrete cases for those conditions. In `pane_index_counterexample`
an existing, hosted `%1` is refused in destination-index mode. In
`exact_session_counterexamples` a unique prefix and a unique pattern match both fail in
session exact mode. `exact_flag_window_counterexample` shows `=alp` as a window target still
falling back to a session prefix. `window_alias_counterexamples` use one and two exact
`{start}` links, both bypassed by the alias, which selects the first window.
`window_session_sigil_counterexample` shows `$10:regular` using session id 10 despite a
different session named `$10` with an exact `regular` link.

### The failure messages and the quiet flags

- `resolve_failed_message` assumes only that `resolve` returns `failed`. Its message is one
  of `no current target`, `no current client`, `no mouse target`, `no marked target`,
  `can't specify pane here`, or `can't find session: `, `can't find window: ` or
  `can't find pane: ` followed by bytes. The resolver uses the part as searched after
  exact-prefix removal and alias replacement for that last group.
- `resolve_reported` takes the same hypothesis. A diagnostic is reported exactly when both
  `QUIET` and `CANFAIL` are off or the message is `no current client`.
- `resolve_quiet_only_silences` holds for all inputs. Setting either quiet flag to true
  preserves the outcome after erasing the reported bit. This includes the failure's message
  and partial state, as well as any success or fatal outcome.

### The geometry lookups

- `position_mem` and `neighbor_mem` say a returned id belongs to the given window's pane
  list. `neighbor_ne` says a returned neighbor differs from the source id. These assume
  only that the respective lookup returned an id.
- `position_unknown` says position lookup returns none if lowercasing the input in ASCII
  does not yield one of the eight position words.
- `geometry_given_sound` supplies `GivenSound` for these geometry functions on any
  snapshot and with any pattern predicate. In particular it applies to the functions
  `resolveTarget` uses.

The position words are `top`, `bottom`, `left`, `right`, and the four corners. They name points
at the window's midpoints and edges, with the top or bottom status row allowed for. When a
modal pane is set it is the only pane tested for a point hit. Otherwise the lookup scans
in z-order for floating hits, then top status line hits where applicable, then ordinary hits.
Direction lookup tests the next edge, wrapping at the window boundary. Its cross-axis
bounds use the source's raw rectangle for down and right and its full rectangle for up
and left. Candidates use their full rectangles. The largest activity point wins, with ties
kept in pane-list order.

The examples in `GeometryThm.lean` compute all eight positions and the four directions
from each pane of a four-pane grid with border status off and at the top. Another example
changes a floating pane's activity point and changes which pane an upward lookup picks.

### Joined to the layout model

`LayoutBridge.lean` builds the window the resolver sees from a layout tree: `windowOf` gives one
pane per pane of the tree, in tree order, with the rectangle the layout model computes, visible,
tiled, border status off. The other fields (name, active pane, activity points) are parameters.
tmux's own pane list can differ from tree order after a mirrored preset, which matters only for
ties between activity points.

- `position_corner`: for a `WF` tree with distinct pane ids and sides below 2³², each of the four
  corner words returns the one pane whose rectangle holds that corner cell. `position_some`: under
  the same conditions every one of the eight position words returns some pane.
  `position_top_left` needs only `WF`. `position_overflow_counterexample` and
  `duplicate_id_counterexample` show the two conditions are needed.
- `neighbor_adjacent`: for a `WF` tree with distinct ids, a pane the direction lookup returns is a
  different pane of the tree, across a one-cell border from the source or at the opposite edge when
  the lookup wraps, and it overlaps the source on the other axis.
  `neighbor_edge_overlap_counterexample` shows the overlap can be a single shared boundary point.
- `neighbor_some`: under the same conditions the lookup succeeds exactly when the source does not
  span the window along the direction of travel. `neighbor_column_counterexample` is a two-pane
  column with no left or right neighbour.
- `run_position`: from one pane of positive size, after any run the tiling theorems cover, with
  sides below 2³², the two position results hold for the window built from the result.

### `fnmatch`

The theorems in `FnmatchThm.lean` hold for every non-ASCII class predicate.

- `fnmatch_literal`: with no `*`, `?`, `[` or backslash byte in the pattern, the match
  holds exactly when pattern and name are byte-for-byte equal.
- `fnmatch_star`: `*` matches every byte list.
- `fnmatch_prefix_star`: with an ASCII literal prefix (the same four bytes excluded),
  that prefix followed by `*` matches exactly the byte lists that start with the prefix.
- `fnmatch_question_ascii`: for an ASCII name, `?` matches exactly a one-byte name.
- `fnmatch_escape`: for an ASCII byte, backslash followed by that byte matches exactly
  the one-byte name containing it.

The core equations in `Fnmatch.lean` hold in either pass and for any class predicate.
`FnmatchImpl.matchCore_nil` matches an empty pattern exactly to an empty name.
`FnmatchImpl.matchCore_literal_nil` refuses a pattern beginning with a literal symbol on
an empty name. `FnmatchImpl.matchCore_literal_cons` on a nonempty name and the same kind
of pattern requires equal first symbols and then matches their tails. A literal symbol
excludes the four special byte symbols above. `FnmatchImpl.matchCore_star` matches any
symbol list with a single star, `FnmatchImpl.matchCore_question` matches exactly one symbol
with a single question mark, and `FnmatchImpl.matchCore_escape` matches exactly the
escaped symbol with a backslash and that symbol.

## What is not proved

- That the Lean definitions say what the C says. That rests on the readings, a second
  reading of `Server.lean`, `Target.lean` and `Geometry.lean` against the C that found no
  difference, and the comparison below.
- That live server operations establish or preserve `WellFormed`, or that a command can
  safely use every state that resolution returns. The three attached-client whole targets
  have a successful result with an unset session.
- A full characterization of all target spellings, fallback paths and retained failure
  states. The id theorems cover digit-only suffixes. The name theorems have the form and
  lookup conditions above.
- The complete point and direction selection rules or the complete glibc pattern
  semantics. For example, the geometry theorems give membership, while activity
  tie-breaking is part of the definition. The bracket and multibyte cases have examples
  and comparisons with libc.

## Comparison with tmux 3.8

Run on 2026-11-28 against a build of commit `7f2a35ad`.

| Run | Inputs compared | Resolved | Refused | Skipped | Mismatches | Server exits |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 1,000 random server states, seed 1000 | 673,087 | 379,609 | 293,478 | 2,009 | 0 | 0 |
| 1,000 random server states, seed 500000 | 672,516 | 380,158 | 292,358 | 2,081 | 0 | 0 |
| 2,000,000 random pattern and name pairs against libc, seed 7 | 2,000,000 | | | | 0 | |
| 2,000,000 random pattern and name pairs against libc, seed 99 | 2,000,000 | | | | 0 | |

`compat/findtest.py --random N` takes the number of states and `--targets` the number of
targets per state, 150 by default. It builds each state on a private tmux socket with no
configuration file and with automatic renaming off. It creates detached sessions, windows
at sparse indices and tiled panes. There can be repeated window names, several links to one
window, and links shared across sessions. It sets base indices and pane border status, selects
panes and windows to make histories, and can mark a pane at a particular link.

The harness attaches a `-C` client to the chosen session with
`no-output,ignore-size,new-layouts`. Each control line starts with an empty queue current
state, so the attached client's session fixes the current state unless a probe asks for a
valid mark as its default. The flags suppress pane output, keep attachment from resizing
windows and enable JSON layout output. The harness reads the state after attachment.
`display-message` reads the current context. `list-sessions`, `list-windows -a`,
`list-panes -a` and `list-clients` read the registries, links, options, geometry and mark.
The session stack and JSON layout give window and pane history. The harness uses ranks from
the activity-sorted session and client lists, and checks its setup's pane activity order
against `list-panes -O activity`. It supplies the tiled z-order from creation order.

[Tmuxspec/Find/Exe.lean](../Tmuxspec/Find/Exe.lean) handles the `tmuxspec-find` line protocol.
`step_bad_request` proves that a line rejected by the decoder leaves the state unchanged and answers `bad`.
The harness sends `reset`, then
records for sessions, windows, panes, links, history, clients, the mark and the context.
The driver sorts sessions by name and links by index and keeps the supplied pane order.
Its pane records use the same raw and full rectangles, visible and tiled. A
`resolve TYPE FLAGS TARGET` line takes `session`, `window` or `pane`, a decimal flag
mask, and `none` for an omitted target or hex bytes for a supplied one, with `-` for empty.
The mask bits are 1 for `PREFER_UNATTACHED`, 2 for `QUIET`, 4 for `WINDOW_INDEX`, 8 for
`DEFAULT_MARKED`, 16 for `EXACT_SESSION`, 32 for `EXACT_WINDOW` and 64 for `CANFAIL`.
The result is `found` with the four references and the separate index, `failed` with the
reported bit, hex diagnostic and retained state, or `fatal`. A link is sent back as
`session:index` with a numeric session id.

| Type or flag | Probe | What is compared |
| --- | --- | --- |
| Session, flags zero | `list-windows -t T -f '#{window_active}' -F '#{session_id}'` | Session id, or the error bytes. |
| Window, flags zero | `list-panes -t T -f '#{pane_active}'` with a format | Session id, window id and link index, or the error bytes. The format fills a missing session from the attached client. |
| Pane, flags zero | `resize-pane -M -t T` followed in the same command group by `display-message -p -t T` | With no mouse event the first command only checks the lookup. On success the second prints the session id, window id, link index and pane id. On failure the first gives the error bytes and cancels the second. |
| `CANFAIL`, pane | `display-message -p -t T` alone | The same four fields, including the format's defaults for absent references, and any diagnostic that still prints. A failed lookup can print a line. |
| `WINDOW_INDEX`, window | `link-window -d -s SENTINEL -t T` | The harness detects the new session and index by differencing winlinks, then unlinks the new entry and checks the snapshot. It compares the index alone for `index in use` and `same index`, and compares resolver error bytes on refusal. A model index of `-1` predicts the first free index from that session's `base-index`. |
| `DEFAULT_MARKED`, pane | `move-pane -M -s T -t VALID`, then `join-pane -l bogus -s T -t CANDIDATE` | The first checks the source and gives error bytes on refusal. In the second the same-pane diagnostic identifies the chosen source. A different pane reaches the invalid size diagnostic before a move. |
| `EXACT_SESSION`, `EXACT_WINDOW` | A leading `=` on the session or window part in the probes above | The same observations as for the enclosing probe. |

The ordinary probes compare acceptance or refusal, the observable fields on acceptance, and
the error bytes in a control-mode `%error` block on refusal. The displayed index is normally the
link's index. The destination probe also tests the independent index through its effect.
It counts an occupied slot as resolved when tmux reports the selected index.
The random harness covers quiet reporting through `CANFAIL`. It has no separate run for
`QUIET` or `PREFER_UNATTACHED`. In the observation memo, `move-window -r -t T` exposes a
quiet failure as an empty `%error` block. A separate control client running `attach-session`
with a bare session target or no target exposes unattached preference through
`%session-changed`. Renumbering can change indices and attaching changes activity order.

Of the 4,090 skipped probes, 3,271 were session-type uses of `@`, `{active}` or `{current}`. From
an attached client they leave the session unset, and `list-windows` then exits the server.
The other 819 were destination-index probes with the same targets, which the harness skips
before attempting to link with the incomplete target. No probe that ran ended the server.

`compat/findtest.py --fnmatch N` compares `N` pattern and name pairs independently of the
server. It sends hex pairs to `fnmatch_observe.py`, which calls the host's `fnmatch` with flags
zero under tmux's locale settings. The model's `fnmatch PATTERN NAME` line returns `match`
or `nomatch`. The generator includes wildcards, escapes, brackets, classes, collating and
equivalence forms, multibyte text, invalid encodings and byte mutations. It removes NUL and
avoids wide class tests that depend on the five omitted tables, and unterminated brackets
ending in a hyphen when the decoded name contains a code point above 0xff.
Server target generation also adjusts those cases and offsets that would take more than
10000 steps in tmux's numbered navigation.
