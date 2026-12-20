# Format language model

A format takes bytes and a context and returns expanded bytes or a reason the
expansion is outside the model. The scanner and modifiers are in `Tmuxspec/Format`.
The interpretation of names and loop scopes over a server snapshot is in
`Tmuxspec/Server/Formats*.lean`.

## What is modelled

`Format.expand` works over a scope of any type and a `Given` record. The record
supplies lookup, ordered loop rows, object presence and name membership, client
queries, theme colours, optional glob answers, clock seconds, an optional fixed-offset time zone, the animation timer
origin and character widths through `Given.width : Nat → Option Nat`. A width of
`none` means the caller supplied no width for that code point. Lookup can return
missing, text, typed seconds or an outside reason.
`Formats.given` implements the parts of this interface that the Lean server state
can supply and forwards the width provider from `Formats.Context`. Both format
and server executables use `referenceWidths`. The interface
allows the format language to be compared using observations from tmux before
the definitions that compute those observations are compared.

Expanded command arguments can read the pinned `version`, a recorded pane
title and a recoverable starting argument list. `display-message` can also
read the current paste buffer's name, size, sample and contents. Mouse fields
are absent in these invocations, and process, clock and
terminal fields whose subject is absent can return missing. The format
prepass handles `%%`, `%n` and `%t` in `display-message` and time-enabled
rescans without a clock. Dates and times still need the clock and time zone.

### Scanning and evaluation

Input to each scan ends at the first NUL. The scanner copies literal bytes, finds
nested `#{…}` with the hash-aware delimiter scan, and recognizes balanced `#(…)`
by counting raw parentheses. A balanced job contributes empty text with jobs
disabled. An unmatched opener or a replacement that fails to produce a value stops
that scan at its accumulated prefix. An ordinary lookup miss contributes empty text
and scanning continues. A reported outside reason propagates through the expansion.

A run of hashes immediately before `[` is copied in full with the opening bracket.
The scan continues inside the style and suppresses letter aliases through its
matching `]`, if found. Other runs reduce in pairs, with an odd final hash either
scanned with the next byte or dropped at end of input. `#,` and `#}` emit the
escaped byte. The aliases `#D #F #H #I #P #S #T #W #h` stand for `pane_id`,
`window_flags`, `host`, `window_index`, `pane_index`, `session_name`,
`pane_title`, `window_name` and `host_short`, respectively. Other hash pairs
copy through.

A replacement can have a colon-terminated prefix of semicolon-separated modifiers.
Arguments can be attached or wrapped in punctuation. The parser unescapes and
expands them as it goes, so an argument can be evaluated before a malformed prefix
falls back to the original body. A body with an inner template can be expanded
directly. Text returned by lookup is appended as-is unless a modifier requests a
rescan. Exhausting the nesting limit of 100 yields empty bytes at that entry.

| Form | Behaviour |
| --- | --- |
| `#{name}`, `l`, `?` | Ordinary lookup, literal text with depth-sensitive hash unescaping, and conditional chains. A conditional tries the raw condition as a name before expanding it. An unchanged expansion after a lookup miss is false. The first true condition selects its branch. A lone remaining fragment is the fallback. |
| `!`, `!!`, `&&`, `\|\|` | Negation, conversion to a truth value, and short-circuit conjunction and disjunction over visible comma-separated operands. Empty bytes and the single byte `0` are false. Boolean results are `0` or `1`. |
| `==`, `!=`, `<`, `>`, `<=`, `>=`, `m` | Lexicographic byte comparisons and matching. `m` uses a supplied glob answer or the model's glob rules, with `i` for case folding. `m/r` matches POSIX extended regular expressions with glibc 2.44 semantics (below), with `i` for case folding. `mz` tests for a fuzzy match and `mp` prints visible matched columns. The fuzzy path covers scored subsequences, exact terms with prefix, suffix or inversion markers, space-separated terms and alternative groups, with ASCII case folding and style alignment. |
| `e` | Addition, subtraction, multiplication, division, remainder (`%` or `m`) and the six numeric comparisons. Non-floating mode truncates admitted decimal operands toward zero before operating on integers. The decimal subset has at most six fractional digits and magnitude at most 67,108,864. Floating mode requires dyadic operands, excludes negative-zero operands and restricts results to a bounded exact subset. Decimal printing rounds ties to even, with the requested precision where admitted. |
| `a`, `c`, `cf`, `cb`, `R`, `A` | Printable ASCII from a number, RGB text or foreground/background SGR escapes, repetition and status animation. Repetition accepts counts 1 through 10000 and at most 65536 output bytes. Animation chooses a raw comma-separated frame from the supplied timer origin, in units of 100 milliseconds times the step, when status mode is on and cycling is enabled. |
| `N`, `Nw`, `Ns`, `C`, `Ic`, `If`, `Ie` | Exact window or session name tests, the no-pane result of pane search (`0`), and client capability, feature and environment queries through the supplied context. A window name test without a session stops the scan. |
| `b`, `d`, `q`, `qs`, `qe`, `qh`, `qa`, `t` | Basename, dirname, shell escaping, single-quoted shell text, hash doubling, argument quoting, and time lookup. Time lookup skips environment fallback and accepts nonzero typed seconds or nonzero numeric text parsed in the range 0 through `INT64_MAX`. Plain `t`, pretty `t/p` and custom `t/f` use the effective time zone. Relative `t/r` gives an age for timestamps at or before the supplied time, and `t/d` prints the signed difference. Both work without a time zone. |
| `E`, `T`, `s`, `=`, `p`, `n`, `w` | Postprocessing runs in that order, with `E` taking precedence over `T`. `E` rescans and `T` requests a time-enabled rescan. Substitutions are visited in prefix order and run `regsub` over the regular-expression matcher, with empty text or pattern as a no-op and `\0`–`\9` back-substitutions. Trim takes a prefix for positive limits or a suffix for negative limits and adds a marker when the result changes. Padding measures columns with style bytes counted as ordinary text and adds spaces on the right for positive lengths or the left for negative lengths. `n` counts bytes. `w` counts display cells, skipping complete styles and accounting for hash runs. Both trim and width have paths for unfinished styles. |
| `S`, `W`, `P`, `L`, `O`, `V` | Loop over sessions, winlinks in a session, panes in a window, clients, options or environment entries. |

`Display.lean` follows tmux's UTF-8 byte handling, including malformed input.
On a failed decode it keeps the first byte as a unit without a code point.
The `w` scan adds zero columns for a failed sequence and skips any bytes
remaining within the length implied by a recognized multibyte lead. ASCII
widths and tmux's fixed overrides are built in. Padding, trimming, `w` and
fuzzy alignment use `Given.width` for the other code points they measure.

A session, window or pane loop can take separate ordinary and current-row templates.
Loops concatenate expansions in the supplied row order and bind `loop_index` and
`loop_last_flag`. Window rows also bind adjacency to the active window and the
previous and next rows' indices, active bits and local user options. The `r` flag
reverses the order. For `S`, `W` and `L`, `i` chooses default order, `n` name
order and `t` activity order, in that priority. The server layer defaults to
session id order, window link index order and attached client-list order. A pane
loop selects pane index with `i`, otherwise z-order with `z` or creation order
by default. `Pi` uses pane-list position. The tiled server model sorts `Pz` by
title through the comparator's tie-breaker. It reports `observation` for `Pz`
in a window with multiple panes if any pane has an empty title. The expander
can take z-order rows from the supplied context.

Option loops select the server, session, window or pane tree, or a global session
or global window root. They bind the option name, value, array and hook indicators,
user indicator and array key, index, count and first/last flags. A nonempty array
emits one row per item. Environment loops select
session, global or creation-client environment and expose name, value, hidden and
removed fields. Loop rows supply their own scope and local entries.

### Regular expressions

`m/r` and `s///` are modelled in `Tmuxspec/Format/RegexSyntax.lean` and
`Tmuxspec/Format/Regex.lean` against glibc 2.44's `regcomp`/`regexec`
(`REG_EXTENDED`, with `REG_ICASE` for `i` and `REG_NOSUB` for `m/r`) and
tmux's `regsub`. Patterns longer than 512 bytes, subjects longer than 4,096
bytes, missing locale character data, ambiguous bounded-interval backreferences
and searches that exhaust the step budget (`matchBudget = 20000`) return
`.error .regex`. Invalid patterns compile to no match (or a no-op substitution),
as in tmux.

glibc 2.44 diverges from POSIX extended regular expressions in several ways
that the model follows:

- **Two-phase matching instead of POSIX leftmost-longest subexpressions**:
  glibc chooses the leftmost start byte and longest overall end byte (group 0),
  then takes the first deterministic depth-first derivation reaching that end
  offset: left branch before right in `a|b`, non-empty before empty in `a|`/`|a`
  (and `a{0,0}|E`), and greedy quantifiers. Thus `(a|ab)(c|bcd)(d*)` on `abcd`
  captures `a`, `bcd`, empty rather than POSIX's `ab`, `c`, `d`. Inner captures
  are retained across iterations that do not re-enter them (`((a)|b)*` on `ab`
  captures `b` in group 1 and `a` in group 2).
- **Bounded intervals `E{m,n}` and capture order**: `{0}` and `{0,0}` discard
  `E` and lower to empty. For `n > 0`, glibc lowers `E{m,n}` (`m ≤ n`) to `m`
  mandatory copies followed by `n - m` left-nested optional copies
  `opt_k(E) = opt(seq(opt_{k-1}(E), E))`, trying optional derivations in
  strictly decreasing copy count (`n - m` down to `0`) and keeping the last
  iteration's capture. Consequently `(.{1,3}){,2}` on `abc` prefers two copies
  (`ab` then `c`, capturing `c`) over one (`abc`), while `(.{1,3}){1,2}` takes
  `abc` in the mandatory copy and skips the optional copy (capturing `abc`).
- **`opt_subexp` rollback and `duplicate_tree`**: when a direct capture group
  `E` is repeated as `E{m,n}` (`m ≥ 1`, `m < n`) or `E{m,}` (`m ≥ 1`) outside a
  duplicated subtree, an empty match of the first optional copy (directly under
  `OP_DUP_QUESTION`) after a progressing mandatory copy rolls captures back to
  the last progressing mandatory copy (`(a?){1,2}`, `(a?){2,3}`, `(a?){2,}` and
  `(a*){1,2}` on `a`/`aa` keep the non-empty capture, `(a|()|b){1,3}` on `ab`
  erases group 2 whereas `(a|()|b){1,4}` keeps it, and `(a?){,2}` and `(a?){1,3}`
  capture empty). On an
  unduplicated `*`-repeated outer capture whose body contains a repeated empty
  group (`()+`, `()*`, `()?`), glibc's single backup array in `update_regs`
  reverts the outer group's start offset to the start of the loop (`(a()+)*` on
  `aaa` captures `aaa`, whereas `(a()+)+` and `(a()+){,2}` capture `a`).
- **Unbounded loops with nullable bodies (`eps_via_nodes`) and left-associative
  `|`**: alternation associates left-to-right; at a fixed byte offset,
  unbounded loops record visited alternation branches and suppress revisiting
  the same branch until the position advances (`((x*|a+?){2})+?` on `abc` skips
  `x*` in copy 1 to take `a+?` and then takes `x*` in copy 2; `(x*|a|aa)+` and
  `(x*|aa|a)+` differ on `aa`). After a zero-width iteration, glibc tries
  exiting the loop before re-entering at the same offset, so
  `(é*|\S{2})*(.{1,3})?` on `σΣς` exits `*` after empty `é*` and matches the
  whole string in group 2 (leaving group 1 empty); if prior progress occurred
  on an unduplicated capture body (including `{1}`), the zero-width iteration
  rolls captures back to the last progressing cursor while keeping the visited
  branch tags.
- **Anchor dropping in `duplicate_tree` copies**: when a repeat invokes
  `duplicate_tree` (`{m,n}` with `n ≥ 2` and `m ≤ n`, or `{m,}` with `m ≥ 1`,
  not `*`), glibc marks every node in the duplicated copy as already
  duplicated, causing `calc_eclosure` to drop an anchor's constraint whenever
  its successor node lies inside a duplicated copy. Under `REG_NOSUB` (`m/r`),
  no subexpression nodes intervene, so interior anchors in duplicated copies
  and exit anchors preceding another duplicated copy are dropped while anchors
  exiting into an unduplicated node remain enforced (`(\x80|\S$){2}` matches
  `ba` in `Ababa`, whereas `(\b){2}` still enforces `\b` on its last copy).
  Without `REG_NOSUB` (`s///`), subexpression boundaries block the drop across
  capture edges, and `set_regs` still enforces start anchors (`^`, `` \` ``,
  `\<`) while dropping `$`, `\'`, `\b`, `\>`, `\B` inside duplicated copies
  (so `(\b.){1,3}` on `σΣς` matches the whole string in one pass, while
  `(^.+?){1,3}` on `abc` and `(^a?\S+?){2}` on `σΣς` fail because the greedy
  forward match crosses a false dropped `^` and `set_regs` rejects it).
- **Multibyte `sift_states_iter_mb` next-constraint omission**: during Phase 2
  capture sifting (`sift_states_backward`), `build_sifted_states` checks
  `accept_mb` atoms (`.`, `[...]`, `\w`/`\W`, `\s`/`\S`, not literals or
  backreferences) via `sift_states_iter_mb`, which checks
  `check_node_accept_bytes` and `sifted_states[pos + size]` without checking
  `NOT_SATISFY_NEXT_CONSTRAINT`. Consequently, whenever a forward Phase 1 match
  exists and reaches the atom's exit node at `pos + size`, an assertion whose
  `PREV_*` constraint holds at `pos` (`$`, `\'`, `\b`, `\B`, or `\<`/`\>` when
  its previous-word check passes, never `^` or `` \` ``) can succeed before an
  `accept_mb` transition consuming a character whose folded UTF-8 length exceeds
  one byte (so `(($)|(.?){1,3}){1,3}` on `界😀` takes `($)` in the first two
  copies and captures `界😀` in group 1, whereas on `ab` it captures empty, and
  `((a)$|a).` under `i` captures `a` in group 2 on `aé` but not on `aı`).
- **Internal newline anchors and end-of-match tie-breaking**: even without
  `REG_NEWLINE`, glibc's transition context treats `\n` as a line break inside
  a match while start-of-match and end-of-match checks do not: `^` matches at
  offset 0 or inside a match immediately after `\n` (unlike `` \` ``, offset 0
  only), and `$` matches at end of input or before `\n` when at least one
  further byte is consumed (unlike `\'`, end of input only), so `[^]a]{,2}^` on
  `a\nb` matches `\n`. At equal match end offsets, a derivation that executed
  an assertion after its last consumed byte loses tie-breaks to one that did
  not: `(.{,2})+\b|\w|a{2}|.+?` on `é_É` picks `.+?` (leaving group 1
  unmatched) and `(^)?`/`(\b)*` leave the group unmatched at match end, whereas
  `(\b)*b` on `b` clears the trailing-assertion flag when consuming `b`.
- **GNU ERE syntax, case folding and matching quirks**: ERE allows
  backreferences `\1`–`\9` (scoped to groups closed before the reference), GNU
  escapes (`\w`, `\W`, `\s`, `\S`, `\b`, `\B`, `\<`, `\>`, `` \` ``, `\'`),
  omitted interval bounds `{,n}` and `{,}`, and stacked quantifiers (all
  greedy; `a*?` means `(a*)?`). `REG_ICASE` folds via `towupper` only, rewrites
  `[[:lower:]]` and `[[:upper:]]` to `[[:alpha:]]`, and folds ASCII bracket
  range endpoints before checking order. Bounded intervals over captured groups
  referenced later only match at the minimum or maximum count (glibc bug 25322);
  for `(E*){m,n}` or `(E+){m,n}` (`n > 1`, `m ≠ 1`) when `lo > 0` or without
  `REG_NOSUB`, the backreference itself fails, so `(a*){2}\1` fails without
  `REG_NOSUB` while `(a*){2}\1*` and `(a*){2}\1?` still match by skipping `\1`.
- **UTF-8 surrogates and invalid bytes**: `.` accepts RFC 2279 1–6 byte UTF-8
  including surrogates, whereas brackets, `\w`/`\W` and `\s`/`\S` reject
  surrogates and invalid bytes; literal invalid bytes in a pattern match raw
  bytes even inside a multibyte character. Word-boundary assertions (`\b`,
  `\B`, `\<`, `\>`) check invalid UTF-8 bytes and surrogates as their Latin-1
  code points with `iswalnum`, treating the 65 Latin-1 alphanumeric bytes
  (e.g. `0xE7`) as word characters even though `\w` rejects them.

### Time formatting

With time mode enabled, a scan whose C-string input contains a percent byte
runs the time prepass before interpreting hash syntax. A supplied `Given.zone`
provides the offset and abbreviation for `Given.now`. With a valid calendar, the
model renders the whole prepass output through 8191 bytes. A longer render or
an invalid calendar yields empty bytes. Without a supplied zone the prepass
returns `strftime`. A scan without time mode or a percent byte bypasses the
prepass. Tmux checks the return from its 8192-byte prepass buffer in
`format_expand1`. [Model prepass](../Tmuxspec/Format/Strftime.lean#L187) ·
[Pinned source revision for `format.c:6706`](../NOTICE.md)

For timestamp lookup, a supplied zone takes precedence. Without one,
`Given.timestampZone` can use UTC for a text value when `utcTimestamps` is
enabled and pretty mode is off. The executable enables this fallback when
its startup environment supplies a recognized UTC spelling for `TZ`. The
fallback does not provide a zone for typed seconds, pretty mode or the
time prepass. The server's `display-message` clock-format guard still declines
nonliteral templates containing a percent byte, and also declines the default
template in that mode. [Timestamp lookup](../Tmuxspec/Format/Modifiers.lean#L166) ·
[Server context](../Tmuxspec/Server/ExecState.lean#L117) ·
[Command guard](../Tmuxspec/Server/Exec.lean#L19)

Custom `t/f` returns a missing value for an invalid calendar and the complete
render through 511 bytes for a valid calendar. A longer valid render returns
`unspecified time render`. In this path tmux passes a 512-byte buffer to
`strftime` and uses the buffer without checking the return value, so the model
declines to specify its bytes. A command wrapper may report its own outside
reason for a failed expansion. [Lookup equation](../Tmuxspec/Format/StrftimeThm.lean#L137) ·
[Pinned source revision for `format.c:4697`](../NOTICE.md)

### Outside results

Expansion reports a reason when evaluation reaches the corresponding operation,
so an unselected branch can contain an outside form. The reasons are defined
in [Types.lean](../Tmuxspec/Format/Types.lean#L8).

| Reason | What it would need |
| --- | --- |
| Job (`job`) | A balanced enabled job needs the process, cache, timer and output observations for that invocation. |
| Regex (`regex`) | A pattern above 512 bytes, a subject above 4,096 bytes, missing locale character entries, an ambiguous bounded-interval backreference or a search exceeding `matchBudget` needs the C library's full matcher. |
| Time formatting (`strftime`) | The prepass needs a supplied time zone. A calendar lookup needs an effective timestamp zone after any applicable UTC fallback. |
| Pane search (`paneSearch`) | A `C` query with a pane needs the pane's visible grid rows and tmux's row search, including its match flags. |
| Floating-point arithmetic (`arithmetic`) | Inputs or results beyond the admitted subset, including division or remainder by zero, need the pin's double conversion, arithmetic, exceptional values and printing behaviour. |
| Missing display width (`nonAsciiWidth`) | A width, trim, pad or fuzzy scan needs the width of a decoded code point with no built-in width and no value supplied by `Given.width`. |
| Same-kind loop re-entry (`loopReentry`) | A nested session, window, pane or client loop of the same kind needs the effects of reusing tmux's shared sorting storage. |
| Unspecified custom time render (`unspecifiedTimeRender`) | A custom timestamp render that exceeds 511 bytes reaches tmux’s unchecked buffer case. Comparing bytes there would need a defined upstream result or an observation specific to the reference build and invocation. |
| Locale-dependent glob (`globLocale`) | With no supplied result, folded globs beyond the ASCII bracket-free subset, or class patterns against non-ASCII text without folding, need the locale's folding or classification rules. |
| Unmodelled server observation (`observation`) | A lookup or loop that reaches an unavailable part of the server state needs that observation, such as pane runtime data, linked-list order or a missing sort key. |

### Server variables and lookup order

`scopeOf` takes the invocation's client and the resolved target's session, winlink
and pane. `defaults` sets the scope kind from the supplied pane, link or session
before filling missing slots from the client's session, the session's current link
and the window's active pane. The window comes from the link, or from the pane
when the link supplies none. `expandFor` uses this scope and plain expansion,
mapping an outside result to `none`. The variables provider uses the server's
logical clock and the option and environment stores. The zoom flag reads the
window’s zoom state. A control creator without new layouts requests classic
`window_layout` and `window_visible_layout`. Other creators get the applicable
JSON representation. [Window variables](../Tmuxspec/Server/FormatsVariables.lean#L172)

Alert variables read the low three bits supplied in `Session.linkAlerts`
for each link index. A missing entry gives zero. `window_activity_flag`,
`window_bell_flag` and `window_silence_flag` test their respective bits.
`window_flags` and `window_raw_flags` include `#`, `!` and `~` for those
alerts before the current, last and marked flags. `window_flags` doubles
the activity `#`. `session_alerts` joins the indices and raw alert flags
of alerted links with commas, up to 1,023 bytes. `session_alert` lists
each alert flag once at its first occurrence, and the three session alert
booleans test whether any link has the corresponding bit. The alert model
updates `Session.linkAlerts` on supplied alert inputs and during settling.
[Alerts](../Tmuxspec/Server/Alerts.lean#L61)

Lookup searches effective options first, starting at the server tree and then
the pane, window, global-window, session and global-session nodes, skipping absent
objects. It parses array keys, uses the option model's inheritance and renames and
prints in numeric mode. Then it tries the built-in table, loop locals, supplied
scope names, and finally the session environment followed by the global
environment. A session removal masks a global entry and a hidden entry can still
be read. Time lookup skips both environments. A recognized built-in can return
missing or outside without falling through to locals or environment.

`builtinClassification` in `FormatsBuiltins.lean` accounts for all 214 names.
The table labels 69 names `modelled` and 27 `conditional`. The observable-result
theorem uses `BuiltinObservationsFor` for the requested key. The readiness
conditions below apply when that key’s scope object is present. The class labels
and readiness predicates are defined separately. [Classification and readiness](../Tmuxspec/Server/FormatsBuiltins.lean)

| Variables | Readiness for the given key |
| --- | --- |
| `active_window_index`, `session_stack` | The scoped session has its current link. |
| `last_window_index` | The scoped session has a last link in link order. |
| `client_height` | The client is in control mode or is unattached with an empty tty. |
| `session_path`, `pane_start_path` | The stored path differs from `/`. |
| `pane_current_path` | For a live pane with a nonzero pid, the stored start path differs from `/`. |
| `pane_at_bottom`, `pane_at_top`, `pane_bottom`, `pane_height`, `pane_top`, `pane_y` | The pane has a visible rectangle. |
| `pane_at_left`, `pane_at_right`, `pane_left`, `pane_right`, `pane_width`, `pane_x` | The pane has a visible rectangle and `pane-scrollbars` differs from 2. |
| `pane_unzoomed_height`, `pane_unzoomed_width` | The unzoomed rectangle exists. Width also requires `pane-scrollbars` to differ from 2. |
| `window_active_sessions_list`, `window_linked_sessions_list` | All names in the relevant list are equal after truncation at NUL, including the empty or singleton cases. |
| `window_active_clients`, `window_active_clients_list` | The active-client query resolves, including its required session and link lookups. |
| `window_manual_height`, `window_manual_width` | In manual mode, a requested size is present and the dimension for this key differs from both 1 and 10000. |

With the required scope objects present and readiness for the requested key,
`builtinScopedMissing` gives these remaining cases.

| Variables | Missing when |
| --- | --- |
| `client_height` | The supported scoped client has no started tty. The C callback requires `TTY_STARTED`. |
| `client_session` | The client has no resolved session. |
| `pane_current_path` | The process path is unavailable. The model uses a zero pid or dead pane. The C callback tests whether `osdep_get_cwd` succeeds. |
| `pane_index` | The pane has no index in its window. |
| `session_group`, `session_group_attached`, `session_group_many_attached`, `session_group_size` | The session has no group. |
| `session_group_list`, `session_group_attached_list` | The session has no group or the selected names have no nonempty printed name. |
| `session_attached_list`, `window_active_clients_list`, `window_active_sessions_list`, `window_linked_sessions_list` | The selected names have no nonempty printed name. |
| `window_modal_pane` | The window has no modal pane. |
| `window_layout`, `window_visible_layout` | The selected JSON layout fails to render. |

The other 118 names return the same outside reason, `observation`, from
`Formats.builtin`. The executable also has a client-command callback layer
with its own supported keys. The Lean classification records what each group needs.

| Lean class | Count | Missing observation |
| --- | ---: | --- |
| `paneRuntime` | 62 | Pane process, grid, cursor, history, terminal modes and other live pane data |
| `client` | 25 | Live client, terminal, identity and viewport data |
| `process` | 9 | Server process, host, user and build data |
| `mouse` | 8 | A mouse event and its target data |
| `buffer` | 5 | The format's paste buffer and its contents or metadata |
| `configuration` | 4 | Loaded configuration files and mode format defaults |
| `clock` | 4 | Window activity and session creation, activity and last attachment timestamps |
| `argv` | 1 | The original argument vector for `pane_start_command_list` |

The server provider also reports outside for a window loop sorted by activity
when the session links more than one window, for a pane loop sorted by z-order
when an untitled pane shares its floating rank with another pane, and for a
creation-client environment loop with a creator present. Client loops never
report it. Its client queries use the default empty answer of `Given`.

## The memos behind it

[spec/format-engine.md](spec/format-engine.md) reads the scanner, modifier engine,
helpers and loop dispatch in `format.c` and its callees. It gives the derived
format cases and the runtime inputs on which their results depend.
[spec/format-vars.md](spec/format-vars.md) and its
[variable catalog](spec/format-vars.json) give the context construction, lookup
order and source of each variable. The coverage counts above come from the Lean
classification.

## What is proved

For the results below, a `Framed` key means that its complete `#{…}` spelling
has no NUL and the delimiter scanner finds the final brace. Where a theorem
excludes the time prepass, it allows time mode if the entire input to that scan
contains no percent byte. The `plainName` test rules out a recognized modifier
prefix, a leading `?` and an inner template. The outer expansion starts at depth
100, leaving 99 for its nested calls.

### Hashes, styles and aliases

- `expandAt_admitted` reduces expansion at positive depth to the scan and its
  replacement function on the C-string prefix when there is no time prepass.
  `expand_plain` returns that prefix when it also contains no hash.
  `cString_nonzero` gives the original bytes when no byte is zero.
- `scan_framed_result` reduces a scan of one framed key to replacement, with
  no replacement value giving empty bytes and an error propagating.
  `expandAt_framed` gives the same rule at positive depth with no time prepass
  and the replacement's nested evaluator at one less depth.
- `expand_hash_hash` gives half the number of hashes, rounded down, for an
  all-hash input. `scan_even_hashes` removes one hash per pair in an even
  prefix when the remainder starts with neither a hash nor an opening bracket.
  `expand_hash_hash_prefix` gives the corresponding two-hash result for
  expansion, using the C-string remainder.
- `scan_hash_style` copies a nonempty hash run and opening bracket, computes
  the style bound from the matching scan and resumes on the remainder.
  `style_ordinary_hash` copies the hash and following byte inside that bound
  when the byte is outside the six special cases `( { [ # , }`.
  `alias_spec` equates each standalone alias in the table with its braced
  lookup for any scope, provider and flags.

### Conditionals

- `truth_iff` characterizes true as every byte string except empty and `0`.
  `conditional_select` factors evaluation into branch selection and expansion
  of the selected branch, returning empty if no branch is selected.
  `conditional_found` uses the truth of a successful lookup. With a lookup
  miss and a successful condition expansion, `conditional_missing` takes the
  branch exactly when the expansion changed the condition bytes and is true.
- `expand_conditional` gives that branch-selection rule for a framed bare
  conditional without a time prepass. It uses the visible comma split and
  expands the selected branch at depth 99.

### Comparisons, booleans and arithmetic

- `byteCompare_eq` identifies equality of bytes and `byteCompare_lt` identifies
  strict lexicographic byte order. `expand_comparison` covers the six bare
  byte comparison operators with a framed key, no time prepass and a successful
  two-operand split. It expands left then right and renders the comparison
  result. Errors from operand expansion propagate.
- `expand_negation` gives the negated truth of the expanded body for framed
  bare `!` without a time prepass. `booleanFold_sequence` equates the fold
  with a left-to-right short-circuit evaluator. `expand_boolean` uses it on
  the visible comma split for framed bare `&&` or `||` without a time prepass.
- `arithmetic_integer` assumes one operator argument, a recognized operator,
  a successful body split and two successfully expanded and parsed operands.
  It gives integer arithmetic on the two values truncated toward zero, then
  decimal printing with zero fractional digits on success. `expand_integer`
  lifts this to a framed key without a time prepass, with that single modifier
  as the parse result and a body that does not start with `?`. Both statements
  retain the possible arithmetic error.

### Modifiers

- `parse_single_modifier` assumes a modifier step followed immediately by the
  terminating colon. It says that the arguments are unescaped and expanded
  in order and the parsed modifier keeps the body after the colon.
  `parse_bare` gives the no-argument parse for the listed bare tokens.
  `replace_single` assumes that parsing found exactly one modifier and gives
  its base evaluation followed by postprocessing if there is a value.
- `expand_literal` returns the body after depth-zero unescaping, for a framed
  `l` key without a time prepass. `expand_lookup_transform` gives basename,
  dirname or ordinary shell quoting for a framed bare `b`, `d` or `q`,
  with no time prepass and a plain key that resolves to text. The transform
  sees only the text up to NUL.
- `expand_rescan` takes the same framing, outer prepass and text-lookup
  hypotheses for `E` or `T`. The result is the nested expansion of that
  text's C-string prefix at depth 99, with time mode enabled for `T`.
  `time_pass_outside` gives the `strftime` error at positive depth in time
  mode when the C-string input has a clock-dependent directive and the
  source has no supplied zone.
  `expand_colour` gives the RGB conversion of the expanded body for a framed
  bare `c` without a time prepass, using the model's colour table and an
  empty result on a failed conversion.

### Decoding, width, padding and trimming

These theorems are in [WidthThm.lean](../Tmuxspec/Format/WidthThm.lean).

- `decode_total` recovers any input byte list by concatenating the raw bytes
  of the decoded units. `decode_ascii` assumes every byte is below 128 and
  gives one unit carrying its code point per byte. It also shows that
  `pointWidth` returns one for those code points for any width provider.
- `width_append` assumes that decoding the concatenation gives the same units
  as decoding its two parts separately. Under that hypothesis `unitsWidth`
  adds the two widths on success and propagates a width error. The checked
  example with bytes `C2` and `A9` gives one column decoded together and
  zero decoded separately with a provider that returns one for every point.
- `pad_width` assumes successful measurement of the decoded units and that
  the input width and absolute limit are both below 2³². Measuring the padded
  result with `cstrWidth` gives the larger of the input width and the absolute
  limit.
- `trim_width` assumes that every decoded unit carries a code point that is
  either non-ASCII or printable ASCII other than `#` (`TrimText`), that the
  decoded width is known and below 2³², and that the limit is nonzero. With
  an empty marker, trim returns the raw bytes of a prefix of whole decoded
  units for a positive limit or a suffix for a negative limit. The width
  of those units is at most the absolute limit.
- `trimPrefix_singleCell` and `trimSuffix_singleCell` reduce to taking and
  dropping bytes for printable ASCII without hashes. `displayWidth_singleCell`
  gives the initial width plus byte length when that sum is below 2³².
  `trim_singleCell` gives the prefix plus marker or marker plus suffix when
  the requested limit cuts this text, and the original text for zero or a
  sufficient limit. It assumes length below 2³². `pad_printable` and
  `pad_printable_length` assume printable ASCII, including hashes, and
  length below 2³². They give space padding on the indicated side and length
  equal to the larger of the absolute limit and original length.
- `expand_trim_lookup` and `expand_pad_lookup` lift the decoded-width formulas
  to framed keys without a time prepass. Each assumes a parse of just the stated
  modifier, a numeric limit in −10000 through 10000 and a plain name resolving
  to text. Trim uses the `TrimText` and nonzero-limit hypotheses and permits a
  marker. Pad gives the bytes with the prescribed space padding and their column
  count. The text and width hypotheses apply after truncation at NUL.
- `referenceWidths_valid` gives a width in 0 through 2 for every point.
  `unitsWidth_total_bound` bounds successful measurement by twice the number of
  decoded units for any provider with that property. With this bound below 2³²,
  `expand_trim_lookup_available` and `expand_pad_lookup_available` give the
  same formulas without assuming a measured width. The byte formulas for ASCII
  are `expand_trim_lookup_ascii` and `expand_pad_lookup_ascii`.

### Loops

- `expandLoop_rows` assumes `LoopReady` and no error from the row provider.
  `LoopReady` asks for the requisite session, window or pane for a scoped
  loop and excludes the loop kind from the ancestors for the four loops
  that use sorting storage. The result is the concatenation of the selected
  templates expanded in row order with the row scope and locals, or the
  first expansion error. `loop_spec` lifts this to a framed key without a
  time prepass, parsed as a single loop modifier with arguments selecting
  the stated kind and scope, with scratch disabled as in ordinary server
  expansion. `loop_spec_with_scratch` describes the same result passed through
  `resumeScratch`.
  [Loop equations](../Tmuxspec/Format/LoopThm.lean#L147)
- `renderListFormat_spec` covers the shared renderer for sessions, windows
  and panes. It walks the original index range in order, selecting each row
  using the preceding row's scratch and starting with the command's preload.
  The filter expands first. A passing filter supplies its scratch to the
  row's template, and a rejected filter supplies its scratch to the next
  index without emitting a line. The result joins the emitted lines in order
  or returns the first rendering error. `renderListFormat_independent` uses
  ordinary `expand` on each initial row scope when each filter and template
  agrees with ordinary expansion and leaves the initial scratch unchanged.
  [List renderer theorem](../Tmuxspec/Server/ExecListFormatThm.lean#L57) ·
  [Independent rows](../Tmuxspec/Server/ExecListFormatThm.lean#L142) ·
  [List replays](differences.md#recorded-quirks)
- `window_loop_spec` reduces a framed bare `W` with a scoped session to
  rendering its links in stored order. `window_loop_index_order` says the
  default row indices are the session's link indices and strictly increase,
  assuming a well-formed server and that the scoped session belongs to it.
  `window_rows_named` gives the name-sort expression for a scoped session
  with either setting of reverse.
- `pane_loop_creation` reduces a framed bare `P` with a scoped window to
  rendering the provider's creation-order rows. `pane_rows_registry_order`
  concerns the provider's default `SortCriteria`, whose order is `natural`.
  With a well-formed server and a recorded scoped window, those rows' pane
  ids are the layout's pane ids in its pane-list order.
  `pane_loop_layout_order_counterexample` exhibits a well-formed state and
  valid target where `P` prints `%0%1%2` and `Pi` prints `%0%2%1`.
- `session_rows_index` gives the rows for ascending id with name as tie-breaker,
  with the client's attached session marked current. `session_loop_spec`
  reduces a framed bare `S` to rendering those rows.
- `LoopOrderThm.lean` proves sorting, tie-breaking and reversal (`-r`) as
  plain `List.Perm` and `List.Pairwise` properties for all four loop modes
  and every sort option tmux accepts:
  - Sessions (`S:`): `session_loop_order` covers every non-natural `SortCriteria`
    (`index` by ascending id, `name`/`zIndex` by ascending name, `creation` by
    ascending creation time, `activity` by descending activity, each breaking
    ties by ascending session name, reversed for `-r`). Under `WellFormed`,
    `session_loop_wf_order` upgrades every order (including `natural`) to strict
    pairwise ordering (`SessionStrictOrder`) and `session_loop_wf_name_exact`
    identifies `Sn`/`Snr` with `st.sessions` / `st.sessions.reverse`.
  - Windows (`W:`): `window_loop_order` assumes a well-formed server, a
    recorded scoped session and a sort with no observation error. It proves
    the links are a permutation of their input and pairwise ordered by
    `WindowOrder`, reversed for `-r`. `window_loop_name_stable` gives the
    index tie-break for equal names. `window_loop_creation_clock_order`
    proves time order from window ID order under `strictCreationClock`, the
    assumption that the reference clock's creation timestamps strictly
    increase with window ID. A timestamp tie in tmux uses window names.
    `#{W;P:…}` selects creation order. `window_loop_activity_outside` covers
    `Wt` with more than one distinct window. Its per-window activity time is
    absent from the server state and the server request protocol has no
    input for it. The standalone format executable accepts already ordered
    rows with `loop-sort`.
    [Window loop proofs](../Tmuxspec/Format/LoopOrderThm.lean#L1145)
  - Panes (`P:`): `pane_loop_order` gives a permutation of the pane list for
    a scoped window and a non-natural sort. The `creation`, `index` and
    `activity` relations compare pane id, pane-list position and activity point,
    respectively, then title. The `name` relation compares title. `zIndex`
    compares the pane's rank in the floating layout, then title.
    Reversal switches the relation for `-r`. Under `WellFormed`,
    `pane_loop_wf_creation_strict` gives strict id order and
    `pane_loop_wf_index_exact` identifies index order with `w.panes` and
    `w.layout.paneIds` up to reversal. `pane_loop_z_outside` characterizes
    the observation error by a pair of distinct panes tied on rank with
    a missing title.
    [Pane loop proofs](../Tmuxspec/Format/LoopOrderThm.lean#L1409)
  - Clients (`L:`): `client_loop_natural_order` proves `natural` (bare `L`,
    `Li`) returns attached clients (`c.session.isSome`) in stored order
    (reversed for `-r`). `client_loop_order` proves `activity` (`Lt`) orders by
    descending `client.activity`, `creation` by ascending `client.created`,
    and `name`/`index`/`zIndex` by ascending `client.name`, reversed for `-r`.
    Equal activity or creation values break ties by name.
    `client_loop_available` gives no sort observation error for any criterion.
    The `L` modifier selects natural, name or activity order.
  - `expand_session_loop_order`, `expand_window_loop_order`,
    `expand_pane_loop_order` and `expand_client_loop_order` lift these row-order
    theorems to framed `#{S...}`, `#{W...}`, `#{P...}` and `#{L...}` keys under
    `expandIn` for any plain alphabetic flag string.

### Lookup order and target fields

- `lookup_order` gives the option, built-in, local and environment precedence
  above for any state and either lookup mode. `lookup_builtin` gives the
  ordinary lookup result when a built-in is found and no option shadows it.
  `catalog_no_builtin` proves disjointness for the generated catalog.
  `option_builtin_absent` extends absence to a named built-in in a disjoint
  catalog when all stored option names are user names or catalog names.
- `builtinClassification_complete` checks that the list of classified names
  equals the built-in name list and has length 214.
  `builtinClassification_callbacks` checks that callback presence agrees
  with the two implemented classes across the table. For a classified name
  outside those classes, `builtin_outside` gives `observation` when the
  fallback has no value. `builtin_fallback` gives the fallback value when
  there is no registered callback. For a
  classified implemented name, `builtin_defined` assumes
  `BuiltinObservationsFor` for that name and gives an observable result
  from `Formats.builtin`. `BuiltinObservations.forKey` supplies the per-key
  premise from the stronger scope-wide `BuiltinObservations` used by
  `expandFor_conditionals_total`.
  The result is missing exactly when `builtinScopePresent` fails or
  `builtinScopedMissing` holds. The missing cases include a missing process
  path, an empty list of printed names, and JSON layout render failure.
  `executableBuiltin_defined` covers the merged callback table. Readiness
  requires a registered name, the client height observation when applicable
  for a client-command callback, and the base per-key observations for a
  base callback. The selected value is observable and is missing exactly
  when `executableBuiltinMissing` holds. The missing cases account for
  absent clients and sessions, stale session references, empty printed name
  lists and unavailable active-client lists. `executableBuiltin_lookup`
  gives the option override for either lookup mode. Checked instances return
  `client_name` from the client layer and `pane_id` from the base table, and
  return missing for a `client_last_session` that refers to no live session.
  [Merged callback contract](../Tmuxspec/Server/FormatsExecutableThm.lean)
- `expand_lookup` renders the ordinary lookup on a plain framed name without
  a time prepass, including a miss as empty, nonzero typed seconds as decimal
  and an outside value as its error. `expandIn_lookup` gives the successful
  server case for a plain framed name whose lookup returns text.
- `scopeOf_target` assumes a well-formed server and `TargetExists`, which
  supplies the session, link, window and pane of a consistent target. It
  identifies these objects in the scope. `expandFor_target_fields` also
  needs a disjoint catalog and valid stored option names. It gives six
  expansions on those objects. `session_name` is the stored name up to NUL.
  `session_id`, `window_id` and `pane_id` are the decimal ids with
  `$`, `@` and `%` respectively. `window_index` is the link's index.
  `pane_index` is the pane's position in the window pane list plus the
  effective `pane-base-index`. The individual `scoped_session_name`,
  `scoped_session_id`, `scoped_window_index`, `scoped_window_id`,
  `scoped_pane_id` and `scoped_pane_index` theorems assume the corresponding
  slot and no option shadow, with a successful pane-position query for the
  last one.

### Time equations

- `timePass_size_spec` gives the full prepass render with a valid calendar
  through 8191 bytes and empty output on overflow or an invalid calendar.
  `timePass_total` gives success with a supplied zone and bounds prepass
  output by 8191 bytes when time mode and a percent byte trigger the pass.
  `timePass_without_clock_total` gives success without a supplied zone for
  input whose directives need no clock.
- `strftime_total` assumes a nonzero typed timestamp, a valid calendar, a
  custom format and no relative, difference or pretty flag. It gives the
  complete result up to 511 bytes and proves `unspecifiedTimeRender` occurs
  exactly when the full render is longer.
- `lookupValue_time_total` assumes time lookup, a lookup value that is not
  outside, and `TimeRenderFits` at the effective `timestampZone`. This
  predicate bounds the byte length of the full render by 511 when the
  custom calendar branch is used. The
  timestamp cases in the rich totality and length proofs use that same zone.
  `utcFallback_lookup_witness` checks success and the 511-byte bound using
  the text fallback with no supplied zone.
  [Time theorems](../Tmuxspec/Format/StrftimeThm.lean) ·
  [Rich availability](../Tmuxspec/Format/TotalRichThm.lean#L1905) ·
  [UTC witness](../Tmuxspec/Format/WitnessThm.lean#L1456)
- An oversized custom time render yields `outside` with the reason
  `unspecified time render` in `display-message`, the session, window,
  pane, client, command and buffer listings, shared session argument and
  filter expansion, and direct store expansion. The checked server fixture
  uses a 512-byte custom format under UTC in `display-message`, a session
  listing template, a pane listing filter and a client listing template.
  [Server overflow cases](../Tmuxspec/Server/ExecFormatListingCases.lean)

### Listing rows

`list-sessions`, `list-windows`, `list-panes`, `list-clients` and
`list-buffers` expand `-f` in the candidate row's scope. A row that
passes expands `-F` in the same scope, or uses the command's default.
A failed expansion answers `outside` for the command. With fixed UTC
formatting, the session listing can format a session's recorded creation
time. With an unknown clock, its default needs a time observation only
for rows that pass the filter.

`renderListFormat_outside_iff` characterizes the session, winlink and pane
renderer by the first failing row reached in order. Earlier rows pass
their scratch state forward, including when a filter skips their output.

### Totality on the stated fragments

Here totality means returning a successful result. The scanner and recursive
expander also have termination arguments in their definitions.

- `scan_keys_total` assumes the scanner's key pass succeeds and each listed
  replacement returns `ok`, possibly with no replacement value. The scan
  returns `ok`. `expand_flat_format_total` applies this to `FlatFormat`, where
  the time prepass is absent, the key scan succeeds, and each key is a
  literal or a plain lookup in a given set whose ordinary lookups never
  return outside.
- `conditional_total` assumes successful lookups on its admitted keys and
  successful evaluation on its admitted fragments. In `BranchGrammar`
  every condition is an admitted key and fragment, every branch is an
  admitted fragment and so is the fallback, if present. Under those
  hypotheses the conditional returns `ok`.
  `expandAt_conditionals_total` and `expand_conditionals_total` use
  `ConditionalFormat`, which adds such conditional keys to the flat
  fragment and checks the nested fragments at one less depth. At zero
  depth every input is admitted and expands to empty. The theorems require
  that ordinary lookup of any admitted key never returns outside.
- `expandFor_conditionals_total` uses the same grammar at the depth limit
  with default flags and only names in the implemented built-in classes.
  It assumes `BuiltinObservations` in the invocation's scope and concludes
  that `expandFor` returns some bytes. It takes no target-validity
  hypothesis. `expandFor_plain` returns the C-string prefix for an input
  without a hash, and `expandFor_plain_nonzero` returns the whole input
  if it also has no NUL.
- `RegexTotalThm.lean` defines the decidable pattern check `regexPatternSafe`
  (pattern length ≤ 512, subject bound ≤ 4096, no ambiguous bounded intervals,
  and step bound `maxSteps ≤ matchBudget` on the character-table-independent
  skeleton; invalid regexes pass immediately because tmux treats them as
  non-matching/no-op). Under `CompleteCharacters`, `regex_test_total` proves
  `Regex.test` returns `ok` and `regex_substitute_total_bound` proves
  `Regex.substitute` returns `ok` with length bounded by `substituteBound`.
- `TotalRichThm.lean` defines one grammar `RichFormat` (parameterized by
  capability switches `Caps`, flags, admitted names, observation and loop
  bounds, active loop ancestors and depth) covering the full expander surface:
  combined modifiers (`l`, `a`, `c`, `A`, `I`, `N`, `C`, `R`, `!`, `!!`, `||`,
  `&&`, comparisons `m`/`==`/`!=`/`<`/`>`/`<=`/`>=` including glob, regex and
  fuzzy `m/z`/`m/p`, arithmetic `e:`, conditionals `?`, template bodies, time
  `t:` including `t/p`/`t/r`/`t/d`/`t/f`, quoting `q:`, `b:`/`d:`, `E:`/`T:`
  rescans, `s///` substitution chains, `=:` trimming with markers, `p:`
  padding, `n:`/`w:` lengths, and loops `S:`/`W:`/`P:`/`L:`/`O:`/`V:` nested
  to `depthLimit`). `RichReachable` closes `(scope, locals)` under loop steps
  through `sources.loopRows` on loops enabled by `loopEnabled` (when
  `caps.loops = true`, and holds only at `(scope, locals)` when
  `caps.loops = false`). `expand_rich_total` proves `expand` returns `ok` from
  input-only `RichFormat` and observation availability `RichAvailable`, which
  quantifies lookup availability, pane-search absence, loop errors (restricted
  to enabled loops) and rescan `RichFormat` (restricted to admitted `name` keys
  for lookups) only over pairs `(sc, loc)` in `RichReachable` from `(scope, [])`.
  `flatFormat_implies_rich` and `conditionalFormat_implies_rich` embed the two
  earlier grammars into `RichFormat`, yielding `expand_flat_format_total_of_rich`
  and `expand_conditionals_total_of_rich` as corollaries.
- For the executable format engine, `expand_executable_rich_total` supplies
  width availability from `referenceWidths_valid`. The grammar can use its
  width, trim, pad and fuzzy forms with that table. The hypothesis
  `RichAvailable` with `requireWidths := false` keeps the lookup, loop,
  rescan, time and other observation clauses for the same grammar. Linked
  session names with unknown order still use the conditional lookup clause.
  [Executable totality](../Tmuxspec/Server/FormatsExecutableThm.lean)
- `renderRows_total` concatenates successful evaluations of the selected
  row templates. `expandSortedLoop_total` applies it to ready window
  creation loops, pane z-order loops without a rank tie involving a
  missing title, and client loops. It requires successful evaluation of
  each selected row template with its row scope and locals. The theorem
  concerns the selected sort, so it also covers creation loops over several
  windows when activity order in that scope is unavailable.
  [Selected sorts](../Tmuxspec/Server/FormatsLoopThm.lean)
- Under `RichBounded` (for every `(sc, loc)` reachable from `(scope, [])`,
  ordinary lookup lengths on admitted `name` keys and client-query lengths are
  ≤ `maxObs`, and when `caps.loops = true` enabled `loopRows` sizes are
  ≤ `maxLoop`), `expand_rich_length_bound` bounds the output length of any
  `RichFormat` input by `richLengthBound maxObs maxLoop depthLimit input.length`,
  and `expand_rich_exact_bound` proves the tighter syntax-directed bound
  `exprBound maxObs maxLoop flags depthLimit input`. `WitnessRich.lean`
  discharges `RichAvailable` and `RichBounded` on `Fixture` (extended with total
  character and width tables) with loops, regex and rescan enabled, and on a
  concrete small server state (`Server.Formats.given`) with loops, rescan and
  `RichBounded` enabled. `expand_executable_rich_total` gives both bounds
  under `RichBounded` for the executable engine with the reference widths.

`Fixture.lean` supplies fixed observations. `Derived.lean` checks concrete
expansions against those observations, including selected and skipped branches,
self-rescan at the depth limit, modifier ordering, display styles and loop
contexts. `FormatsThm.lean` also checks concrete server states.
[Witness.lean](../Tmuxspec/Format/Witness.lean) defines concrete scenes and
[WitnessThm.lean](../Tmuxspec/Format/WitnessThm.lean) proves that the headline
format theorems' hypotheses hold on them and yield concrete conclusions.

## What is not proved

- That the Lean definitions agree with the C implementation on every input.
  The equations above apply to the model. The expander leaves out the elapsed
  time checks, runtime jobs and the other operations listed under outside
  results. It gives no bound on running time, or on output size outside
  `RichFormat`.
- Totality for inputs outside `RichFormat`, specifically: runtime jobs `#(...)`
  when `noJobs = false` (`.job`); active pane search `C:` when a pane is in
  scope (`.paneSearch`), time prepasses without a supplied zone or calendar
  lookups without an effective timestamp zone (`.strftime`), custom `t/f`
  renders exceeding 511 bytes (`.unspecifiedTimeRender`), same-kind
  sort-scratch loop reentry
  (`S`/`W`/`P`/`L` nested inside the same kind, which enters `Reentry.lean`
  and can return `.loopReentry`); regex patterns that are dynamic or exceed
  `regexPatternSafe` (pattern > 512, subject bound > 4096, ambiguous bounded
  intervals or `maxSteps > matchBudget`, which can return `.regex`); and
  dynamic `E:`/`T:` rescans whose base value is neither statically covered nor
  supplied by `caps.rescan`. Individual equations for operations can assume
  successful parses, admitted observations or successful operands. The decoded
  width equations have the stated conditions on widths, bounds and input.
  There is no general floating-point or fuzzy matching correctness
  theorem.
- `RichAvailable` still quantifies over every enabled loop kind and sort in
  a reachable scope. Availability for one chosen sort is sufficient for
  `expandSortedLoop_total` under its row-template hypotheses.
- Row ordering when the sort observation is unavailable. `loopError` returns
  `.observation` for activity sorts of multiple distinct windows and pane
  z-index ties where a title is missing. Window creation order relies on the
  stated assumption about the creation clock.
  [Sort observation guard](../Tmuxspec/Server/FormatsLoops.lean#L160)
- That a well-formed server supplies every conditional observation, or that
  arbitrary invocations recover tmux's format defaults. For example,
  `linked_session_list_counterexample` has a well-formed state and valid
  target where `window_linked_sessions_list` returns outside. The callback
  visits the window's live winlinks in attachment order, including multiple
  links in the same session. `Session.links` records membership by index and
  `linkBirths` numbers births within each session. Appending a link in `beta`
  and one in `gamma` in either order gives the same session-local link data
  and changes the callback's output. The missing observation is the ordered
  sequence of `(session id, link index)` pairs on each window. When all
  printed names coincide their order is immaterial and the model supplies
  the list. The six target-field equations have their own target and option
  hypotheses. Command-specific context construction and the effects of
  emitting or drawing the resulting bytes are beyond the expansion theorems.

## Comparison with tmux 3.8

`compat/formattest.py --random N` creates `N` seeded tmux servers with sessions,
windows, panes, clients, options and environments, and generates random formats
for observed contexts. `--fixture` takes the derived cases from the engine memo.
The harness supplies observations to `tmuxspec-format` from `FormatMain.lean`,
including lookup values, typed seconds and loop rows. `compat/extract_widths.py`
runs the pin's `utf8_fromwc` against its default width cache and glibc 2.39
under `en_US.UTF-8`, the first locale available to tmux on the reference box.
It groups runs of zero- and two-column code points into an
ordered table searched by code point. Other decoded code points take one
column. Custom `codepoint-widths` changes are outside the server model.
Random inputs include accented letters, CJK, combining marks, emoji, joiners
and malformed UTF-8. The request `width <first> <last> <columns>` can still
supply an inclusive range before the table lookup. The executable takes hex
format bytes with a scope id and returns either `ok` with hex output or
`outside` with a hex reason. The harness compares the expansion bytes and
counts outside answers separately.

| Run | Formats compared | Outside | Mismatches |
| --- | ---: | ---: | ---: |
| First random run | 77,415 | 5,985 | 0 |
| Second random run | 316,670 | 24,930 | 0 |
| Third random run | 155,257 | 11,943 | 0 |
| Memo fixture, earlier run, 215 derived cases | 174 | 38 | 0 |
| `--fixture`, 215 derived cases, 212 checked | 187 | 25 | 0 |
| `--random 30 --seed 2 --formats 200` | 93,950 | 3,250 | 0 |

In the first run the outside reasons were non-ASCII display width 3,188,
floating-point arithmetic 982, locale-dependent glob 389, job 369, regex
334, strftime 293, pane search 228, same-kind loop re-entry 196 and time
overflow 6. In a later run with seed 1 the reasons were floating-point
arithmetic 1,055, locale-dependent glob 474, job 403, regex 357, strftime 298,
pane search 246, same-kind loop re-entry 215, time overflow 5 and non-ASCII
display width 0.

Three memo cases could not be built. The comparison found that
the memo treated `status` as a flag where the pin has a choice. The model's
cases were corrected. The 19 entries with ids starting `format.` in
`compat/quirks.json` record behaviours a reader of the manual would not
expect and replay against tmux.

`compat/varstest.py` compares every built-in name the model defines at
each session, window and pane target in four server states, through
`display-message` directly and through the session, window and pane
loops. The run made 11,328 comparisons over 95 names, with 0 mismatches
and 72 answers outside. The server harness also compares formatted
session, window and pane listings after each state change.
[docs/server.md](server.md) has the server harness counts.
