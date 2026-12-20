# Options model

An option is stored in a tree at one scope and can be read through that tree's parents.
The model takes the option trees, a parsed set or show command and its resolved target.
It returns the resulting trees, the lines the command prints and any diagnostic.

## What is modelled

`World` holds six kinds of tree. A local entry is one stored in the selected tree, which
can itself be a global tree.

| Tree | Parent |
| --- | --- |
| Server (`global_options`) | None |
| Global session (`global_s_options`) | None |
| Global window (`global_w_options`) | None |
| Session | Global session |
| Window | Global window |
| Pane | The pane's owning window |

Names and text are lists of bytes. A row describes a built-in's scope, base type, flags,
bounds, choices, defaults, separator, pattern and unit. An entry stores a string, a
number, a printed command list or an array of those scalars. Numbers also represent keys,
colours, flags and choice indices. User names begin with `@` and store scalar strings.
Trees keep entries in bytewise name order. Array keys consisting entirely of digits are
normalized to unsigned decimal and sort numerically before textual keys, which sort
bytewise. Empty keys and all-digit keys above 4294967295 are rejected.

Files in the table are under `Tmuxspec/Options` unless a different directory is given.

| Source | C | Lean | File |
| --- | --- | --- | --- |
| `options.c` | `options_create`, `options_get_parent`, `options_set_parent`, `options_free`, `options_cmp`, `options_first`, `options_next`, `options_name`, `options_owner`, `options_table_entry` | `addSession`, `addWindow`, `addPane`, `parent`, `reparentPane`, `options_free`, ordered insertion and traversal of `Tree.entries`, `Entry.name`, the owner in `Located`, `options_table_entry` | `Types.lean`, `Tree.lean` |
| `options.c` | `options_map_name`, `options_search`, `options_get_only`, `options_get`, `options_parent_table_entry` | the same names, with `lookupEntries`, `get` and `chain` | `Tree.lean` |
| `options.c` | `options_parse`, `options_parse_get`, `options_match`, `options_match_get` | the same names, with `prefixRows`, `matchRows`, `parseKeyWrite`, `matchWrites` and `matchGetWrites` | `Tree.lean` |
| `options.c` | `options_add`, `options_empty`, `options_default`, `options_remove`, `options_remove_or_default` | the same names, with `options_replace` and `emptyEntry` | `Tree.lean` |
| `options.c` | `options_array_key_to_number`, `options_array_correct_key`, `options_array_cmp`, `options_array_item`, `options_array_new`, `options_array_free`, `options_array_clear`, `options_array_get`, `options_array_getv` as used by assignment, `options_array_first`, `options_array_next`, `options_array_item_key`, `options_array_item_value`, `options_array_set`, `options_array_assign` | `digits`, `options_array_correct_key`, `keyBytes`, `compareKey`, list search, insertion and deletion, `options_array_clear`, `options_array_get`, ordered traversal of `options_array_items` and its pairs, `options_array_set`, `setItem`, `options_array_assign`, `assign`, `assignParts`, `splitParts` and `firstGap` | `Types.lean`, `Tree.lean` |
| `options.c` | `options_is_array`, `options_is_string`, `options_get_string`, `options_get_number`, `options_get_command`, `options_set_string`, `options_set_number`, `options_set_command` | the same names, with `entryType`, `numberType` and `setScalar` | `Tree.lean` |
| `options.c` | `options_from_string`, `options_from_string_check`, `options_from_string_flag`, `options_find_choice`, `options_from_string_choice`, `options_string_to_style` | the same names, with `storeString` and `storeNonString`. The style lookup returns the accepted text. | `Tree.lean` |
| `options.c` | `options_default_to_string`, `options_value_to_string`, `options_to_string`, `options_scope_from_name`, `options_scope_from_flags` | the same names, with `printNumber`, `localScope`, `sessionScope` and `windowScope` | `Tree.lean` |
| `options-table.c` | `options_table`, `options_other_names` | `catalog.rows`, `catalog.renames` | `Table.lean` |
| `cmd-set-option.c` | `cmd_set_option_exec` and the argument checks of `cmd_set_hook_event_exec` | `setOption`, `Command.resolve`, `Command.setPlan`, `Command.setAt`, `Command.applySet`, `Command.unsetPanes`, `Command.arrayBase`, `Command.setArray` | `Commands.lean` |
| `cmd-show-options.c` | `cmd_show_options_exec`, `cmd_show_options_all`, `cmd_show_options_print` with the default format | `showOptions`, `Command.showLines`, `Command.showNamed`, `Command.picked`, `Command.showAll`, `Command.printEntry`, `Command.printLine` | `Commands.lean` |
| `hooks.c` | User event registration in `hooks_add_event` and the registered-name test `hooks_is_event` | `Command.registerEvent`, `Command.isEvent` | `Commands.lean` |
| `colour.c` | `colour_fromstring`, `colour_byname`, `colour_tostring`, RGB packing and unpacking in `colour_join_rgb` and `colour_split_rgb`, and the X11 names in `colours` | `colourFromString`, `Colour.readBuiltin`, `Colour.byName`, `colourToString`, `Colour.rgbValue`, `Colour.rgbDigits`, `colourNames` | `Colour.lean`, `ColourNames.lean` |
| `style.c`, `attributes.c` | Acceptance in `style_parse`, `style_parse_colour`, `attributes_fromstring` | `styleValid`, `colourValid`, `Style.tokenValid`, `Style.assignmentValid`, `Style.attributesValid`, and the checks in `options_from_string_check` | `Style.lean`, `Colour.lean`, `Tree.lean` |
| `key-string.c` | `key_string_lookup_string`, `key_string_search_table`, `key_string_get_modifiers`, `key_string_lookup_key` with `with_flags=0`, and `key_string_table` | `keyFromString`, `KeyConversion.findCode`, `KeyConversion.parseModified`, `keyToString`, `keyNames` | `Key.lean`, `KeyNames.lean` |
| `tmux.c` | The option initialization in `main`, with the selected shell and editor supplied and the result of `checkshell` supplied per path | `initial`, `Startup`, `Host.shells`, `convert` | `Tree.lean`, `Types.lean`, `Model.lean` |
| `compat/strtonum.c` | `strtonum` and its decimal `strtoll` conversion as used by these routines | `strtonumCause`, `strtonum`, `Colour.readDecimal` | `Tree.lean`, `Colour.lean` |
| `arguments.c`, `cmd-parse.y`, `cmd.c` | `args_string` on text and command blocks, `args_escape`, `cmd_parse_from_string`, `cmd_parse_from_arguments`, `cmd_get_alias`, `cmd_list_print` | `Command.positionals`, `Command.printLine`, `parseCommand`, `runArguments`, `splitAlias`, and the reused `Parse.parseString`, `Parse.parseArguments`, `Parse.printList` and `Parse.escape` | `Commands.lean`, `Model.lean`, `Tmuxspec/Parse` |

`compat/extract_options.py` generates the 272 option rows and seven renames, 578 X11
colour names and 1379 key-name rows from the pinned configured tmux build. For each
source file it takes the compiler and flags from that file's make recipe. A small C
driver includes `options-table.c` or `key-string.c`, or lifts the local table declaration
from `colour_byname` in `colour.c`. Running the driver reads the compiled initializers,
including build constants and the mouse-key macros, in declaration order. The generator
writes Lean data, distinguishing absent strings and arrays from empty ones and keeping
aliases and repeated values in the name tables.

Startup installs table defaults at the three roots. The supplied shell becomes global
session `default-shell`. A supplied editor, even an empty string, sets server `editor`.
Its basename selects vi for `status-keys` and `mode-keys` if it contains `vi`, and emacs
otherwise. A whole built-in unset at a root restores the table default, which can differ
from the startup value. New session, window and pane nodes start with empty local trees.

There are two name lookups. `get` tries the literal spelling and then a single exact
rename at each tree before continuing to its parent. An empty array shadows the whole
parent array. Command name matching splits at the first `[`. The first following `]`
must end the input and enclose a valid key. Matching then passes through `@` names and
applies the rename table to built-ins before scanning for a prefix. An exact hit wins
if it is reached before the scan would report two inexact matches. A built-in name fixes
the scope, with `-g` selecting the session or window root and `-p` selecting the pane
for window-and-pane rows. A user name or a listing with no name uses the flags in order
`-s`, `-p`, window command or `-w`, then session. A target supplies the ids needed by
the selected scope.

`set-option`, `set-window-option` and `set-hook` share the setter. `-o` checks for a local
entry or item. `-u` removes an item or an override, or restores a whole built-in default
at a root. In a window scope `-U` removes the corresponding overrides from the panes in
the target window before unsetting the selected entry. `-q` can silence name, scope and
already-set errors. Scalar string append uses the row separator for an existing local
string, and a user string or keyed string item appends without a separator. An inherited
string supplies no append prefix. A failed scalar string check restores the old effective
text, which can leave a new local override. A new local array starts empty. Whole-array
assignment clears it first unless `-a` is present, splits on any separator byte and skips
empty parts. The fallback separators are space and comma. An empty separator keeps the
whole nonempty value as one item. Whole-array items take the first free numeric slots.
If all indices below 4294967295 are occupied, the split form stops and the unsplit form
uses index 4294967295. A failed conversion can leave the new array, the clear and any
items already set. User hooks are strings whose names stay registered for listing
purposes even after the option that registered the name is removed.

`show-options`, `show-window-options` and `show-hooks` share the default printer. `-A`
enables inherited reads. A listing prints local user entries first in name order, then
built-ins in table order, using the scope and the hook filter. `-H` includes hooks in an
ordinary listing. Named reads skip the hook filter. An inherited value gets `*` after
its name or key. A named read of an empty inherited array drops the star, while the list
keeps it. `-v` prints raw values only. An unkeyed empty array prints no line with `-v`,
while a missing key in a present array prints an empty value. A key on a named scalar
read appears in the name and the scalar still supplies the value.

The model takes the following inputs as given.

- The resolved session, window and pane ids, with absent ids permitted, and each pane's
  owning window. The option commands receive these separately from the `-t` text.
- Which paths pass `checkshell`, the startup shell already chosen from `SHELL`, the
  passwd shell and the build fallback, and the optional editor chosen from `VISUAL`
  then `EDITOR`.
- The global environment in which command values are parsed. The parser uses the live
  server `command-alias` values from the model and stores the printed command list.
  `Convert` supplies the value converters and expansion to the command model.

Fixed in the model are the generated build defaults, ASCII case folding where the
converters use it, 32-bit unsigned array indices and signed 64-bit decimal conversion.
Decimal conversion takes leading ASCII whitespace and an optional sign, with at least
one digit and the whole suffix consumed. A number must also fit the row's bounds.
Flags accept `1`, `on`, `yes`, `0`, `off` and `no` without regard to ASCII case. An
omitted or empty flag value toggles its effective truth. A choice requires an exact
label. Omission toggles indices 0 and 1 and leaves a valid higher index at its old value.

The key converter uses tmux's 64-bit codes, named keys, modifiers, `User` codes, and
hexadecimal and UTF-8 spellings. It packs one to three UTF-8 bytes with their size and
width using the pinned build's default width cache and the harness's `C.UTF-8` locale.
Hexadecimal ASCII values from `0x20` through `0x7f` use packed codes distinct from
their bare ASCII spellings. The printer emits modifiers in `C-`, `M-`, `S-` order and
takes the first name for the masked code when using the table. The colour converter
covers the basic, bright, indexed, RGB, theme and X11 forms, including the grey ramp. Numeric RGB colours print
in lowercase hex. String styles accept tokens of up to 255 bytes separated by spaces,
commas or newlines. Style and colour validation keep the stored spelling, and literal
`#{` bypasses those checks. The executable uses the parser's argument quoting and the
target model's `fnmatch` for the string pattern check.

Two upstream cases have an assigned result. A malformed array key such as `user-keys[]`
can make tmux read an uninitialized ambiguity flag. The model reports `invalid option:`
with the supplied name. `set-option -gU allow-rename` on a server with no session ends
tmux. The model gives the client's `server exited unexpectedly` diagnostic when the
window is absent on that path.

The following behavior is outside the model.

- Format expansion, including `-F` on show commands, `#` in an option name, and `#` in a
  set value under `-F`. The executable supplies the identity as `Convert.expand`.
- Monitors (`-B`), executing a hook (`-R`) or firing the commands attached to an event
  (`-E`), and hook fire counts and times. The model covers the `-E` argument checks and
  the option-tree result of a hook request before dispatch.
- Effects of `options_push_changes` in the standalone executable and applying a
  style to a cell. The server interpreter covers the effects described below.
- Four-byte key values need tmux's server-wide UTF-8 index. Single high bytes in caret
  notation are outside the option converter because they depend on the locale. Key
  printing covers the option form with `with_flags=0`.
- Environment writes inside a command value. `Model.parseCommand` takes the parser's
  result and discards its environment writes. The outer argv parser returns its own
  environment to the executable.
- C allocation, memory ownership and object lifetimes. Tree creation, deletion and
  pane reparenting have pure helpers. The options executable has setup messages for
  additions, and the option commands act on the ids supplied to them.

The server interpreter uses the option mutation plan to identify a successful push.
A push of `automatic-rename` marks the active panes of windows whose effective flag is on.
After the command queue drains, the server expands `automatic-rename-format` in the
window and active pane scope. A listing in the same command list sees the old name.
Once checked, the window is checked again when its active pane or activation changes.
An expansion requiring the pane's running program answers `outside`. The client-loop
transition covers the naming pass when due. The wall-clock timer is outside the model.

On a `pane-border-status` push, the server compares actual pane sizes before and after
the option write. Each visible pane whose dimensions change emits `pane-resized` in
pane order, with its old and new dimensions. An offset-only change emits no resize.
The top and bottom edge rules apply to tiled panes even when the window also has
floating panes. The raw layout cells are preserved.

A visible scrollbar reserves its width plus padding inside each pane's layout cell.
A left scrollbar also moves the pane's content origin to the right. Each pane
records its scrollbar width and padding when it is made, from the style in force
then, and every pane records them again when `pane-scrollbars-style` is pushed.
A later change to a value the style reads, such as a user option, reaches only
the panes made after it. The server projects the recorded dimensions into the
pane formats, target lookup and the resize event. Modal and auto-hide modes
leave ordinary panes without a reservation. A zoom does not refit the hidden
panes: each keeps the width and offset it had when the window zoomed, so a
scrollbar change during the zoom reaches only the visible panes. In a window
with floating panes, the floats that stay visible over the zoom take the
current reservation like the zoomed pane. The unzoom, or a resize of the zoomed
window, applies the current reservation and emits `pane-resized` for each
hidden pane whose size changes. A pane split under the zoom without a fit keeps
the full window rectangle until the unzoom. A pane that a command places
without a fit keeps that rectangle until a command changes the window's
geometry: a floating pane made with `-Z` keeps the full window rectangle, and
`rotate-window` gives each pane the rectangle of the pane whose place it takes.
Formats, target lookup, `pane-resized` and the next zoom read the kept
rectangle. Target lookup sees the zoomed pane's content after its reservation
and each hidden pane's cached rectangle widened by the current reservation. In
an unzoomed window, a directional lookup measures the source pane's edge on its
content after the reservation and matches candidates on their content widened
by the reservation, so a pane narrowed to one column can fall outside a
neighbour's range. The `pane-resized` hook payloads carry content sizes after
the reservation. When `-U` removes a pane value but finds no window entry to
unset, there is no push and the recorded dimensions persist.
The model covers the ordinary pane geometry and the scrollbar minimum widths
under `pane-scrollbars on` in `resize-window`, window recalculation,
`resize-pane`, full-size and narrow splits, layout refits and retiling (from
the active pane's cached style for shrink checks and the target pane's cached
style for split-space checks). Terminal drawing, mode transitions, auto-hide
timing and hidden screen snapshots remain open. So does a style that needs a
value the model cannot observe when a pane is made: the pane then has no
recorded dimensions, formats that project its size answer outside, layout
minimums fall back to `0` extra columns, and a zoom and `pane-resized` use its
layout cell.

A `history-limit` push walks sessions in name order and visits each linked pane
in that order. Each visit sets the pane's history limit and collects rows from
the supplied summary of its base grid. A shared pane keeps the last visited
limit, and rows removed during earlier visits stay gone. At equality, a nonempty
history loses one row. The model carries the number of rows and the collection
and scroll counters. It starts an unrecorded pane with empty history. Reading
PTY output, storing cells and screen reflow remain outside the model.

A `key-table` push switches every client to its effective session table, creating
it if absent. An empty name or a client without a session uses `root`. The model
carries tables and bindings. Their activity timestamps and terminal input remain
outside this effect.

## The memos behind it

[spec/options.md](spec/options.md) reads the tree, name, array and value operations in
`options.c` at the pin. [spec/optcmds.md](spec/optcmds.md) reads the table, startup,
the two command files and the value converters. It gives the order of checks, what
survives an error and how each type prints. [spec/options-observe.md](spec/options-observe.md)
shows how the same behavior is observed on a server and records the changes that can
interfere with a test of the trees.

## What is proved

### Lookup is total

`Complete` requires each table row's name to occur in the server, global session and
global window roots for which its server, session and window bits are set, respectively.
It is a condition on the presence of entries by name. The statements allow any `Convert`.

- `initial_complete` gives `Complete` after `initial` for any startup inputs, assuming
  `FixedRowNames`. That condition requires mapping every catalog row's name through the
  rename table to return the same name.
- `add_complete` assumes `Complete` and preserves it through each of `addSession`,
  `addWindow` and `addPane`, for any ids.
- `run_complete` assumes `Complete`, `BuiltinRowNames` and that `run` returns an output
  for the command. The output's world is complete, including on error. `BuiltinRowNames`
  requires that no row name starts with `@`.
- `lookup_total` assumes `Complete` and gives `LookupTotal`. For each row with the server
  bit, `get` finds its name at the server root. For the session bit, it finds the name
  at the global session root and at any session id. For the window bit, it finds the
  name at the global window root, at any window id and at every existing pane, whether
  or not the row has the pane bit. Session and window ids can be absent from the world
  because their parent roots are fixed. `lookup_missing_pane` says that if the pane tree
  is absent, `get` from that pane returns none for any name.
- `reachable_total` gives `LookupTotal` for every `Reachable` world under both catalog
  conditions. A reachable world starts at `initial` and is extended by the three add
  operations and by `run` whenever it returns an output. `catalog_fixed_names` and
  `catalog_builtin_names` establish both conditions for the generated catalog.

`initial_alias_counterexample` uses rows `a` and `b` in that order and a rename from
`b` to `a`. Startup loses the server entry for `a`. In `run_user_row_counterexample`,
`set-option -su @x` removes the server entry for a catalog row named `@x`. These are
cases without the respective catalog conditions.

### Lookup through the parent chain

- `get_local_first` assumes local lookup returns an entry owned by the starting node.
  The effective lookup returns that same owner and entry. `get_from_parent` gives the
  rule for any input. Try local lookup, then, on a miss and with a parent, run `get`
  from the parent.
- `get_total` assumes a node belongs to the starting node's `chain` and local lookup
  there has a result. Effective lookup from the starting node then has a result.
  `lookup_deterministic` assumes two successful effective lookups of the same name at
  the same node in the same world and catalog. The two owner-entry pairs are equal.
- `get_after_remove` assumes a parent edge. After deleting the stored name locally,
  lookup uses the remaining local entries and falls back to lookup at the parent in
  the original world. `remove_then_get` additionally assumes lookup in those filtered
  entries misses, so the result is the parent's lookup. `remove_canonical_then_get`
  assumes the parent edge and a name unchanged by renaming. Removing that name and
  looking it up gives the parent's lookup.

### Name matching

`match_spec` assumes the input has no `[` and allows any catalog. The result is
`invalid` exactly for empty input. A name starting with `@` succeeds with the input
unchanged and no key. For other nonempty inputs, map the input through the rename table
and take the rows with that prefix in table order. The match succeeds without a key
with the mapped name if either of the first two candidates has that exact name, or
with a different candidate name if it is the only candidate. At least two candidates
whose first two names are both inexact give `ambiguous`. No candidates gives `unknown`.

### What set and show do

- `show_does_not_change` says `showOptions` returns the input world for any catalog,
  converters, world, target and parsed command.
- `set_error_keeps_or_says` assumes `setOption` returns an error. It gives the exact
  test for whether the returned world equals the input world, by plan. For a scalar,
  compare the world from `options_from_string` with the input. For a keyed array, compare
  the world after preparing the local array. For a whole array, compare the world after
  writing back the result of assignment, with an initial clear if append is off. For
  an unset, compare the result of the pane removals. All other failing plans return
  the input world.
- `set_then_show_value` takes setter positionals `[name, value]` and viewer positionals
  `[name]`, with the same scope flags and target. The setter has none of `-a`, `-u`,
  `-U`, `-o` and `-F`, and resolution of the expanded name succeeds without a key. The
  viewer has `-v`, no `-F` and no `show-hooks -B`. The setter must return the updated
  world successfully with zero lines, and local lookup there must return an entry for
  which `options_is_array` is false. The viewer returns that world and the one line
  from `options_to_string` with no key and numeric mode off, without an error.
- `unset_then_show_inherits` takes a setter with a name as its first positional and a
  viewer with just that name. The setter has `-u` and no `-U`, and a `set-hook` setter
  has none of `-E`, `-B` and `-R`. The expanded name resolves without a key, both commands
  have the same scope flags and target, and the viewer has `-A` with no `-v`, `-F` or
  `show-hooks -B`. The selected node has a parent and a local hit, deleting the hit's
  stored name leaves no local hit, and effective lookup at the parent finds an entry.
  The viewer returns the world with the local hit removed and prints the parent's hit
  with the inherited marker, except for an empty array. It returns no error.

The scalar round trips in `TotalThm.lean` use `ScalarSite`. The selected tree must
exist, the row's name must be a built-in name, exact catalog search must return that
row, the row must have its array bit clear, and effective lookup of its name must find
an entry stored under that same name. `ScalarRoundTrip` says that `options_from_string`
with append off succeeds, local lookup then finds the stated numeric scalar under the
row's name, and `options_to_string` with no key and numeric mode off prints the stated
text.

- `flag_set_show` assumes a flag row and a `FlagWord`. After ASCII case folding, `1`,
  `on` and `yes` store 1 and print `on`, while `0`, `off` and `no` store 0 and print
  `off`. `flag_toggle` assumes a flag row and a successful numeric read of the effective
  old value. With no value supplied, it stores 1 and prints `on` if the old value is
  zero, otherwise stores 0 and prints `off`.
- `choice_set_show` assumes a choice row, a supplied text that belongs to the choices
  and at most 2⁶³ choices. `options_find_choice` returns an index at which the choice
  is that text. The write stores that index and prints the supplied text.
  `choice_toggle` assumes a choice row with exactly two choices and a successful
  numeric read of 0 or 1. With no value supplied it writes the other index and prints
  the corresponding choice.
- `number_set_show` assumes a number row and a `DecimalText` of value `n`. This is
  optional leading ASCII whitespace, an optional sign and at least one ASCII digit,
  with all the bytes consumed. The number must be within the row's inclusive bounds
  and at most 9223372036854775807. The write stores `n` and prints its decimal spelling.

The concrete theorems in `TotalThm.lean` give the edges of these conditions.
`number_text_examples` uses a server number row with bounds 0 through 20. `08` and
` +08` print `8`, `-0` prints `0`, and `-1` and `8 ` produce no result in the example's
conversion-and-print function. `number_limit_counterexample` gives `too large` for
`9223372036854775808` even with a bound that high. `missing_tree_set_counterexample`
has a numeric option visible by inheritance at a missing session id, but the conversion
there leaves no local entry. `choice_invalid_value_counterexample` starts a two-choice
row at index 2 and shows that an omitted value succeeds and leaves index 2.

### Colours and styles

- `colour_hex` assumes six bytes after `#` and successful `Colour.hexDigit` conversion
  of every byte to the given digits. Parsing gives the packed RGB value for those
  digits, for any name table. `colour_prefix_commits` assumes the prefix folds in
  ASCII to `colour` or `color`, and the remaining bytes fail `strtonum` in 0 through
  255. Parsing fails for any name table.
- `colour_print_parse` prints and reads back the same integer with any name table. It
  assumes the integer is in 0 through 9 or 90 through 97, or is `indexedFlag` plus a
  value in 0 through 255, `rgbFlag` plus a value in 0 through 0xffffff, or `themeFlag`
  plus a value in 0 through 9.
- `styleValid_empty` accepts empty style text for any name table. `styleValid_append`
  says that for any name table and two byte lists, the style formed by joining them
  with one comma is accepted exactly when both lists are accepted separately.

### Keys

- `key_ascii` takes one byte in `0x20` through `0x7e`, for any key table. Its parse
  result is the byte's numeric value.
- `key_ctrl_letter` takes a lowercase ASCII letter `b` and any key table. `C-` followed
  by `b` parses to that byte with the control bit set. This code prints as the same
  text exactly when the table's first name matching the masked base is absent or is
  just the byte `b`.
- `key_print_parse_named` assumes membership in its ten-entry `namedKeys` table
  (`F1`, `IC`, `Insert`, `Space`, `BSpace`, `Tab`, `Enter`, `Escape`, `Up`, `Down`).
  In that table the first name for the masked code exists. Printing the code with or
  without implied meta gives that name, and parsing the name gives the code with implied
  meta cleared.
- `key_print_not_inverse` uses that same table. Code 127 prints `C-?`, which parses
  to byte 63 with the control bit set, a different code.

### The generated tables

These statements are about the generated data and have no input hypotheses.
`catalogRowCount` and `catalogRenameCount` give 272 rows and seven renames.
`catalogNamesDistinct` says the row names are distinct. `catalogTypeCounts`,
`catalogScopeCounts` and `catalogTypeScopeCounts` give the totals and their cross
counts. The scope totals are 47 server, 114 session, 70 window and 41 window-and-pane.

| Type | Server | Session | Window | Window and pane | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| String | 29 | 19 | 42 | 11 | 101 |
| Number | 6 | 10 | 5 | 0 | 21 |
| Key | 1 | 2 | 0 | 0 | 3 |
| Colour | 0 | 2 | 0 | 1 | 3 |
| Flag | 5 | 4 | 6 | 5 | 20 |
| Choice | 5 | 15 | 9 | 5 | 34 |
| Command | 1 | 62 | 8 | 19 | 90 |

`catalogFlagCounts` gives 97 array, 89 hook, 38 style and 26 colour-validated rows.
`catalogFlagMaskCounts` gives 111 rows with no flags, 8 with array alone, 89 with array
and hook, 38 with style alone and 26 with colour validation alone. `catalogChoiceDefaults`
says every choice row has a nonempty choice list with its default index in bounds.
`catalogNumberDefaults` says every number row's minimum is at most its maximum and its
default lies between them, inclusive. `colourNameCount` and `keyNameCount` give 578
colour-name and 1379 key-name rows.

## What is not proved

- That the Lean definitions say what the C says. That rests on the readings and the
  comparison below. A second reading of `Tree.lean` against `options.c` found one
  difference in `options_array_assign`. On a table-backed scalar with an empty value,
  C returns success and Lean returns `not an array`. Both C callers pass arrays.
- Alias entries without `=` differ in the executable and tmux. `splitAlias` gives the
  whole entry an empty expansion in the Lean parser's alias context. `cmd_get_alias`
  skips the entry in C.
- That any lookup result has the expected value shape or can be read by a particular
  typed getter. `Complete` guarantees a stored name at a root. The scalar round trips
  have their own site and input conditions. `Reachable` covers additions and option
  commands, without arbitrary tree deletion or reparenting.
- A round trip for every printed scalar, for whole arrays, or for command-valued options.
  The colour theorem covers the stated canonical codes. The key theorem about named
  keys uses the ten-entry table. Neither is a proof about all generated spellings.
- A full characterization of set and show, including bracketed name matching, every
  failure and ordering case, style validation against C, or the correctness of table
  extraction. The source readings and comparisons cover different parts of that work.

## Comparison with tmux 3.8

Run on 2026-11-28 against a build of commit `7f2a35ad`.

| Run | Steps compared | Tree dumps compared | Sequences stopped at `outside` | Mismatches | Server exits |
| --- | ---: | ---: | ---: | ---: | ---: |
| 400 random sequences of 80 steps, seed 1000 | 32,000 | 445,482 | 0 | 0 | 0 |
| 400 random sequences of 80 steps, seed 500000 | 32,000 | 422,054 | 0 | 0 | 0 |
| The option commands of the corpus's scenario files, 75 sequences | 829 | 3,870 | 13 | 0 | 0 |
| The 24 `options.` entries of `compat/quirks.json` | 24 reproduce | | | | |

tmux accepted 42,199 of the 64,000 random steps and refused 21,801. 525 steps carried a
malformed array key, where tmux reads an uninitialised variable; each was counted as agreeing
under the rule below. With `--all-forms`, which also generates the forms the model answers
`outside` to, 200 sequences of 60 steps (seed 1) compared 11,016 steps with no mismatch, 27
sequences stopping at `outside` and one ending the tmux server on `-U` with a target that did
not resolve.

`compat/optionstest.py --random N` takes the number of sequences. `--steps` sets the
limit per sequence, 60 by default, and `--seed` gives the first seed. Each successive
sequence adds one to the seed. The harness starts each sequence on a private tmux socket
with `-u`, no configuration file and `LC_ALL=C.UTF-8`. It varies `SHELL`, `VISUAL` and
`EDITOR`, and creates one to three detached sessions, one to three windows per session
and one to three panes per window before testing options. Each pane runs a supplied
sleep command. Later invocations use `-N` so a step cannot start a replacement server.

The random generator draws from scalar, array, user and hook sets, unsets, shows, and
malformed inputs. It uses command aliases and prefixes, old option names, valid and
ambiguous prefixes, named and full shows, and scopes with good, bad or partial targets.
Some names and keys are reused to exercise existing entries. Values cover each scalar
type, string quoting, keyed and whole-array writes, appending, omission and conversion
failure. `--corpus` takes option and hook command lines from the corpus's scenario files, skips
lines containing `#` and replays each file's selected lines on its own fixed topology.
`--tmux-only` records the server answers. The table above is a run with the model.

The harness classifies the argv by its first command and extracts its last `-t` value.
It obtains the target from tmux with `display-message -p` for pane-finder commands and
`show-window-options -F` on the server option `escape-time` for window-finder commands.
Those probes print the three ids and `session_format`, `window_format` and `pane_format`.
The presence bits keep the probe's fallback format values from filling in components
that the finder left absent. The same argv and the resulting ids go to the options
executable. Target lookup itself is therefore observed on tmux for this comparison.

[Tmuxspec/Options/Exe.lean](../Tmuxspec/Options/Exe.lean) handles the `tmuxspec-options` line protocol. It takes
`reset SHELL EDITOR`, with `none` for an absent editor, and `session ID`, `window ID`
and `pane ID WINDOW` for the objects created by setup. `env NAME VALUE` loads the
global environment read from the server. `shell PATH` supplies an accepted path. The
harness checks candidate shell paths on the host and can add one before a set. A line
`run SESSION WINDOW PANE ARG...` takes decimal ids with `-` for an absent component.
Shell and editor text, environment fields, paths and arguments use lowercase hex bytes,
with `-` for an empty byte string. The run reply is `ok N` or `error N TEXT` followed
by `N` hex-encoded output records, or `outside`. `TEXT` is the hex diagnostic. Setup
messages answer `ok`. `step_bad_request` proves that a line rejected by the decoder leaves
the state unchanged and answers `bad`.

Each covered step compares acceptance and stdout byte for byte. A tmux success has
exit status zero and empty stderr. A model refusal must have a nonzero tmux exit status
and matching stderr after dropping one final newline if present. The harness adds one
newline per model output record to compare stdout, so it distinguishes silence from a
blank line and also handles a string value containing a newline. After each step
classified as mutating whose answer agrees, including refused sets, it compares local
dumps of all trees. The three roots use `show-options -sH`, `-gH` and `-gwH`. It then
uses `-H`, `-wH` and `-pH` with explicit ids for sessions, windows and panes. These
dumps include hooks and omit `-A`, so an override equal to its parent is still visible
as a local entry. Inherited views are exercised by the show steps themselves.

The random generator leaves `exit-empty`, `exit-unattached` and `destroy-unattached`
alone because they can destroy sessions or end a detached server, `history-file`
because it can write a file on exit, and `default-command` because tmux can run it in
a new pane. For `command-alias` it chooses aliases that leave the harness's command
names available. It excludes `after-set-option`, `after-show-options`,
`after-display-message`, `after-set-hook`, `command-error`, `after-list-buffers`,
`after-list-clients`, `after-list-keys`, `after-list-panes`, `after-list-sessions`,
`after-list-windows`, `after-show-environment`, `after-show-messages`, `window-renamed`,
`window-resized`, `window-layout-changed`, `pane-resized` and `alert-silence`, because
those hooks can run during a command, a probe, a dump or a side effect of a set. The
other generated built-in hook values come from short command examples and parser-error
cases. The observation memo lists additional options to leave fixed in a harness that
depends on stable geometry, names or timers, or that creates objects after a set.

The executable replies `outside` for a command other than the six option commands, for a
custom output format and for a monitor form, for an option name that contains `#` and for
a value under `-F` that does, for a command value whose parsing would write the
environment, for a hook being run (`-E` and `-R`), for key spellings requiring the
server-wide four-byte index or a high byte after `^`, for `-U` when the target
gave no window, and for every command once one of
twelve hooks that can fire during these commands holds a command in any tree:
`after-set-option`, `after-set-hook`, `after-show-options`, `after-show-hooks`,
`command-error`, `pane-resized`, `window-layout-changed`, `window-resized`,
`window-renamed`, `alert-activity`, `alert-bell` and `alert-silence`. `Model.lean` holds
these tests; the theorems are about `run`, which they wrap. The harness stops that
sequence at the reply and excludes the step from the mismatch and comparison counts.
`compat/options_outside.json` lists the same forms for the generator, which leaves them
out of a `--random` run unless `--all-forms` is given, so that sequences run their full
length. The corpus mode replays the corpus's lines as they are. For a malformed option name the harness accepts tmux's
`ambiguous option:` in place of the model's `invalid option:` only with the same name
bytes. It counts that case separately. A server exit has its own count.
