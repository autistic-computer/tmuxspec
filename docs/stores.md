# Environment, paste buffer and key-binding models

The environment model stores named values at global and session scope and builds
the environment for a pane process. The buffer model stores named and automatic
byte strings and returns command output, store changes and requests for effects
such as writing bytes to a pane or file.
The key-binding model stores named key tables, lists their bindings and
returns key and text inputs for a pane.

## What is modelled

### Environment

`Env.Store` holds a global map and a map from session ids to session maps. Keys
and values are byte strings truncated at the first NUL on conversion to
`CStringBytes`. Entries sort by bytewise name. A name can be absent, present
with a value (including empty bytes), or present with a removal entry. Each
entry also carries a hidden bit. Clearing a name preserves its existing hidden
bit and creates a visible removal entry for an absent name. Unsetting erases
the entry. Assignment splits at the first equals sign. A copy overlays stored
values with their hidden bits and applies the destination's clear operation
for a source removal. For each update pattern, the model copies all matching
client values as visible entries or, if none match, clears the literal
pattern name. The caller supplies the matcher and the client environment.

- `set-environment` checks for an empty name or an equals sign in the name.
  `-t` supplies a session target and `-g` selects the global map even if an
  explicit session lookup supplied no session. `-F` expands a supplied
  value through the caller's expander. `-u` unsets and takes precedence
  over `-r`, which clears. Both reject a supplied value. An ordinary set
  requires a value and sets its hidden bit according to `-h`.
- `show-environment` takes an optional name, `-g` or a session scope, and
  `-t`. A supplied target with no resolved session gives an error even
  with `-g`. A named read uses exactly the selected scope and gives
  `unknown variable` for a miss. Both named and full reads print only
  entries whose hidden bit equals the presence of `-h`, so a named read
  of an entry with the other visibility succeeds silently. A full read
  walks the map in name order. The default output is `NAME=value` or
  `-NAME`. With `-s` the printer emits shell assignments with export or
  unset commands. In the value it escapes dollar signs, backticks, double
  quotes and backslashes inside double quotes.

Format lookup takes the session entry when present, including a removal that
masks the global value, and otherwise tries global. Hidden entries are visible
to this lookup. The parser interface supplies the global values and hidden
bits to the text parser and copies the returned environment back into the
global store.

The session environment builder copies global then session entries, inserts
`TERM`, `TERM_PROGRAM`, `TERM_PROGRAM_VERSION` and `COLORTERM` unless
`noTerm` is set, optionally clears the three systemd listener variables
and writes `TMUX` from the socket path, server pid and session id. The pane
builder enables the terminal assignments, applies spawn overrides, inserts
`TMUX_PANE` and any supplied unattached-client `PATH`, and supplies a
default `PATH` only when the entry is absent. It then sets `SHELL` and
sets `PWD` when the actual directory is supplied. Shell selection takes
a stored respawn shell if present. Otherwise it uses an executable
absolute default shell whose basename differs from the program name, or
the fallback. The final process list excludes removals, hidden entries and
names that are empty or contain an equals sign.

`Env.run` takes a resolved target and an expander. The standalone
`tmuxspec-env` executable takes a session id from its caller and returns
`outside` for every `set-environment -F`, which needs the invocation's
format context. In the server interpreter the supported format fragment can
serve that request. The standalone runner also returns `outside` for
commands beyond the two store commands and for parsed lists of more than
one command, which need the server command queue.

### Paste buffers

`Buffers.Store` holds a list of records and two unsigned 32-bit counters,
`nextIndex` for automatic name probes and `nextOrder` for insertions. A
record carries a name, arbitrary data bytes, its named or automatic kind,
creation time and order. The store derives name order and descending
unsigned order from the list. An omitted `-b` selects the greatest-order
automatic buffer for read, delete, rename and paste. An explicit name uses
exact lookup up to NUL. Insertion or rename to an explicit name accepts
printable ASCII and multibyte sequences accepted by the model's UTF-8
decoder, and doubles backslashes. Automatic insertion keeps at most
`buffer-limit - 1` old automatic buffers in descending order before
proposing a fresh name. The default prefix is `buffer` and the suffix
probe skips occupied names. Evictions are reported oldest first, followed
by the change event. Named buffers are exempt from the automatic quota.

Format scopes use the greatest-order automatic buffer by default. In
`list-buffers`, each row's template and filter start with that row's
buffer. Format loops inside either start with the automatic default.

| Command | Forms |
| --- | --- |
| `set-buffer` | `-b` writes a named buffer. With no name a nonempty write creates an automatic buffer. `-a` prepends the old data only if an explicit name resolves. Empty data succeeds without validating the name. `-n` takes the rename path even if data was supplied. A changed name replaces any destination, makes the source named and preserves its data, creation time and order. `-w` can request clipboard output through a supplied client selector and `-t` supplies that selector's target. |
| `delete-buffer` | Deletes the buffer selected by `-b` or the automatic default and returns a deletion event. |
| `list-buffers` | Prints name, byte length and escaped sample by default. The sample starts with at most 200 input bytes and may be cut at 200 output bytes, even inside an escape, before adding an ellipsis. `-F` supplies a template and `-f` a truth filter using the row's buffer variables and the supplied expander. `-O` selects order, creation (descending stored order with name ties), size (ascending with name ties), or name. The other recognized sort words `activity`, `index`, `key`, `modifier`, `title` and `z` also use name order. `-r` reverses only when a sort was supplied. |
| `show-buffer` | Uses the same selection as deletion. Raw output is the entire data. Control output takes the C-string prefix. An attached pane-view result splits at LF and truncates each line at NUL. A missing client sink faults after a successful lookup. |
| `load-buffer` | Expands the path, reads the supplied file result and writes the data with optional `-b`. The low-level `-w` and `-t` clipboard request is as for `set-buffer`. |
| `save-buffer` | Selects with optional `-b`, expands the path and requests a write of the exact bytes. `-a` requests append. A successful write to path `-` returns those bytes as output. |
| `paste-buffer` | `-t` supplies the pane target and `-b` the buffer name. A missing or exited pane gives an error. With a live pane and no selected buffer, omission of `-b` succeeds silently and a supplied name gives an error. The model splits the payload at LF and joins with CR by default, LF under `-r`, or the literal `-s` separator. `-S` passes each segment verbatim, otherwise the model applies its safe byte encoder. `-p` adds bracketed-paste escapes only if the pane reports that mode. Disabled input suppresses the bytes. `-d` still removes a selected buffer when input is disabled. |

`Buffers.Context` supplies time, quota, pane state, format and path
expansion, file results and clipboard client selection. The reply carries
output and diagnostics, byte input for the pane, optional file and
clipboard effects, and buffer change and deletion events. In
`tmuxspec-buffers`, list templates or filters need a format context,
clipboard forms need a client and clipboard effect, and a load or save path
containing a hash needs path expansion. Those forms return `outside`.
The standalone runner uses one supplied pane observation and one supplied
file payload. Commands beyond this family and parsed lists of more than
one command also return `outside`. Buffer faults (exhausted automatic
names, a live order collision or the missing-client show sink) describe
cases beyond the normal store operations. The standalone runner reports a
fault as `outside`.

In the server interpreter, admitted format and path expansion are
available, including the buffer locals for listing. File operations need
the supplied read or write result, `-w` needs a clipboard path, and a
paste that reaches the `-p` screen check needs the pane's bracketed mode.
A show with a registered client requires a control client. The server
executable supplies raw show output for a clientless call.

### Key bindings

`Keys.Store` holds tables sorted by bytewise name. Each table has active
and startup-default bindings sorted by unsigned key code. Stored codes
retain the key and modifier bits and drop the flag bits. A binding stores
a parsed command list, an optional note and a repeat bit. On startup the
model installs all 308 strings from `DefaultBindings.lean` in order and
snapshots the active maps. `compat/extract_bindings.py` generates those
strings from `key-bindings.c` in the configured build.

A bind can create an empty table. Removing a key drops the table from
the registry when both maps become empty. Removing a whole table drops
both maps. The standalone runner models the command client's reference
to `root`, so `unbind-key -aT root` recreates an empty `root` immediately.
Each new argv request acquires `root`, creating it if needed.
Single-key and whole-table reset operations restore saved defaults for
keys still active and remove active keys with no default. Removed keys
stay absent on reset.

| Command | Forms |
| --- | --- |
| `bind-key` | `-T` selects the table, otherwise `-n` selects `root` and omission selects `prefix`. Unknown keys and `None` give an error. A command block, command string or argument list supplies a replacement body. `-N` supplies a note and `-r` allows repeat. A bind without a body edits the note and repeat bit of an existing binding, preserving the body, any note omitted by the caller and a repeat bit already set. |
| `unbind-key` | Uses the same table selection. `-a` requires an existing table and no key. Single-key removal gives an error for a missing explicit `-T` table. A missing implicit table or binding is a silent success. `-q` suppresses the body diagnostic while keeping error status. |
| `list-keys` | Takes an optional key and `-T` for one table. `-N` selects notes mode, using `prefix` then `root` without `-T`. `-a` includes bindings without notes in that mode. `-1` keeps the first row and can return it as a status message for a non-control sink in the model. `-P` overrides the prefix text. `-F` expands a row template with key, table, command, note, prefix, repeat and width fields. `-O` takes the sort and `-r` reverses explicit sorts. The default output prints padded binding commands or notes, with an empty note or `0` falling back to the command. |
| `send-keys` | Uses named keys with a literal fallback and `-l` for literal text. `-H` takes precedence over `-l` and emits literal byte key codes for valid hex bytes, skipping invalid arguments. `-N` validates a count from 1 through 2³² − 1 after expansion and repeats the argument vector in order. With no arguments and neither `-N` nor `-R`, the model uses the supplied event key. `-F` leaves ordinary argument decoding unchanged. `-X` reports `not in a mode` when the pane has no mode. The ordinary send rejects a read-only client. |
| `send-prefix` | Sends the supplied session prefix, or the second prefix with `-2`. It checks the read-only bit. |

`Keys.Context` supplies the parser environment, display widths, row and
count expansion, sort ties, prefixes, client and event observations, and
the predicate for accepting a key at the pane. `tmuxspec-keys` supplies
display widths for the harness's `C.UTF-8` locale and expands only `##` and supplied `#{name}` values in list
templates and repeat counts. A form beyond those defaults needs the
corresponding width or format context. It uses `C-b` as the first prefix
and `None` as the second prefix and event key. Bindings and named sends
use packed UTF-8 codes for characters up to three bytes. Four-byte named keys
need the server-wide UTF-8 index. Literal input can send four-byte characters
directly. Notes mode without `-T` answers outside if `prefix`
or `root` is missing. Tmux dereferences a null table pointer on that path.

The standalone runner answers outside for `-c` or `-t`. The server interpreter
resolves `-c` quietly, including from a command-line caller, and resolves the pane
independently. With `synchronize-panes` enabled on the target, both send commands
produce direct writes to eligible live, visible peers with synchronization enabled.
The queue still answers outside on nonempty pane writes at its alert and hook guard.
`-K` with an attached client looks up keys in its current table, including a
table selected with `switch-client -T`. Prefix keys enter the prefix table.
After a binding or table miss, the client returns to its default table. A key
unbound in the default table goes to the client's active pane when that was the
first table checked. A miss in a temporary table retries bindings in the default
table before dropping the key. Timed repeat bindings, prefix expiry, mouse keys,
pane modes, pane-exit prompts and overlays answer outside. `-K` with no attached
client sends nothing.
`-M` needs a mouse event, and `-R` resets screen and palette state.
Screen-dependent encodings and repeat expansion needing missing observations
stay outside. A single literal pass has no byte cap. Repeated batches larger
than 1 MiB stay outside because the reply materializes the repeated bytes.

## The memos behind it

[spec/env-buffers-keys.md](spec/env-buffers-keys.md) reads the environment
operations in `environ.c`, the session and spawn environment construction,
and the environment commands. It reads `paste.c`, the buffer commands,
the output sinks and the byte encoder. It also reads `key-bindings.c`,
key conversion, the bind, unbind, list and send commands, and the client
and pane paths that receive key events. It gives derived cases for all
three stores.

## What is proved

### Environment edits and reads

- `set_find_other` and `clear_find_other` preserve lookup at any different
  name. `unset_find` gives absence at the erased name and the previous lookup
  elsewhere. `copy_find_absent` preserves the destination lookup when the
  source lacks the name. With a stored source value and hidden bit,
  `copy_find_value` gives that exact entry in the result. With a source
  removal, `copy_find_clear` gives a removal with the destination's previous
  hidden bit, or false if the destination name was absent.
- `show_environment_ordered` assumes successful scope selection and excludes
  a supplied target text with no session. For a full show it gives the
  strictly name-ordered rows of the selected map filtered by the requested
  hidden bit, and their rendering for either setting of shell mode.
  `run_show_environment_ordered` gives the ordered rows and corresponding
  raw output for the full-show argv forms, with the same scope and target
  hypotheses.
- `run_editArgv` reduces the constructed set, hide, expand, unset and
  remove argv forms to the command body. `edit_then_show` assumes a
  nonempty name without equals, successful scope selection and no supplied
  target text without a session. The edit succeeds. A subsequent named
  raw show emits the visible value or removal line, is silent for the
  other visibility, or gives `unknown variable` after unset. Expansion
  uses the supplied expander and truncates its result at NUL.

### Environment update, inheritance and process projection

- `update_sets_and_clears` gives lookup after folding the patterns in order
  for any supplied matcher. For one pattern, `update_copies_matching_source`
  assumes the name matches and its source lookup gives the supplied value.
  It yields that value with hidden false. `update_clears_unmatched_pattern`
  assumes no source row matches and gives a clear of the literal pattern.
  `update_keeps_destination_only` preserves a name absent from the source
  when every supplied pattern equal to that name matches some source row.
- `format_lookup_spec` gives the session-entry-first lookup for any store
  and optional session. `global_edit_then_session_lookup` assumes a
  nonempty name without equals and an absent local entry. It shows that a
  global set makes the value available to the session's format lookup,
  and a subsequent local removal makes it missing. Both edits succeed.
- `pane_environment_lookup` gives the entry at any name after the exact
  sequence of overlays, clears and assignments in the pane builder.
  `process_environment_spec` characterizes membership in the resulting
  process list as a nonempty name without equals whose pane environment
  entry contains that visible value. `environ_push_keys_distinct` and
  `pane_process_keys_distinct` give duplicate-free process names without
  extra hypotheses.
- `session_removal_masks_global` excludes every value of a removed local
  name from the pane process list. It assumes no terminal assignment to
  the name, that the name differs from `TMUX` and `SHELL`, and that no
  spawn override, pane assignment or supplied working-directory assignment
  writes it. A systemd clear or the default path rule cannot undo the
  removal. `pane_process_inherits` gives the process membership rule
  directly from local-or-global lookup for names unaffected by terminal
  assignments, systemd clears, `TMUX`, overrides, pane assignments,
  `PATH`, `SHELL` and the supplied working-directory assignment.
- `parseString_default_store` gives the parser result and global-map
  copy-back in the default parse context for any store and text input.
  The copy uses the environment from the text parser, including when the
  command parse reports an error.

### Buffer order and invariants

- `paste_walk_perm` and `paste_walk_newest_first` give a permutation of
  the records in nonincreasing unsigned order. `byName_sorted` and
  `list_by_name_sorted` give nondecreasing bytewise name order for the
  store's name view and the unreversed name sort. `paste_get_top_none`
  characterizes absence of a top buffer as having no automatic record.
  `paste_get_top_iff_greatest` assumes distinct live orders and
  characterizes selection as membership, automatic kind and greatest
  order among the automatic records.
- `run_distinct` and `run_orders_distinct` assume distinct input names
  and distinct input live orders, respectively, and that the buffer
  interpreter returns a reply. Each preserves its corresponding
  invariant in that reply.

### Buffer insertion, eviction and removal

- `prune_spec` keeps the first quota of automatic records in the given
  traversal, evicts the remaining automatic records in traversal order
  and retains the named records in order. `paste_add_exact` assumes a
  successful nonempty automatic add. It gives the inserted record with
  the supplied time and previous next order, the retained prefix of old
  automatics, the named records in walk order, the count bound and deletion
  events in reverse eviction-list order followed by the change event.
  `paste_add_keeps_newest_by_order` also assumes every old automatic
  order is at most the insertion order and gives the retained automatics
  as a prefix of the resulting nonincreasing candidate list.
- `paste_add_existence` gives success exactly for empty data or a successful
  bounded name probe and a fresh insertion order among the records kept
  after pruning. It characterizes both faults and rules out an ordinary
  error. `paste_set_unnamed_existence` equates an unnamed set to an
  automatic add with the default prefix. `paste_set_named_existence`
  gives success for empty data or a nonempty valid name with no order
  collision after removing the destination. It specifies the empty-name,
  invalid-name and live-order-collision cases. `paste_set_named_count`
  says a successful named set cannot increase the automatic count.
- `paste_rename_existence` gives success exactly when both names are
  nonempty after truncation, the new one is valid and the old one is found.
  It gives the diagnostics in that order of checks. `paste_rename_exact`
  assumes success, successful source lookup and successful cleaning of
  the new name. It gives unchanged counters, an empty-effect no-op if
  the cleaned name equals the old stored name, and otherwise the exact
  replacement records and events. `paste_rename_walk_in_place` adds
  distinct names, distinct orders and a changed name. After the old
  destination is filtered out, the renamed record takes the source's
  position in the descending walk.
- `delete_buffer_exact` assumes distinct names and that the change lookup
  selected a buffer. The command succeeds, removes exactly its name,
  preserves both counters, emits one deletion event and lowers the
  automatic count by one exactly when the deleted buffer was automatic.

### Buffer output and pane bytes

- `show_buffer_exact` and `save_buffer_exact` assume successful read
  lookup, `requireForRead store name = .ok buffer`. The first gives exact
  raw data, the C-string prefix for a control sink in UTF-8 mode, the
  sanitized prefix or a width fault for a control
  sink outside UTF-8 mode, the per-line C-string view for an attached sink
  or the missing client fault. The second gives the write request and
  the completed reply for `context.writeResult write`, including raw
  data on a successful write to an expanded path of `-`.
  `show_save_missing` gives the two read diagnostics when selection fails,
  according to whether a name was supplied. `show_buffer_readOnly`,
  `save_buffer_readOnly` and `list_buffers_readOnly` preserve the store
  for all inputs.
- `paste_bytes_spec` assumes a selected buffer and a live target.
  It gives the encoded payload and brackets, the empty output for disabled
  input, the exact records and events with or without deletion, unchanged
  counters and no error. `run_paste_bytes_spec` assumes the parsed command
  names `paste-buffer`, the selected buffer exists and the context's
  target is live. It gives a reply with the corresponding byte, record
  and event formulas for the parsed flags.
  `paste_buffer_without_payload` gives the missing target, exited target
  and live-target missing-buffer replies.

### Key bindings, removal and reset

- `lookup_erase` and `lookup_put` give lookup after erasing or writing
  an entry. At the edited key lookup gives `none` or `some value`,
  respectively. At other keys it gives the previous lookup. Both assume
  `[BEq α] [LawfulBEq α] [DecidableEq α]`, and `lookup_put` also takes
  `[Ord α]`. `find_updated` gives the supplied binding at the updated
  table name and key, with no extra hypotheses.
- `overwrite` gives the supplied commands, note and repeat bit at the
  normalized key after a bind with a body. `bodyless` assumes
  `findBinding store name (normalize key) = some binding` and gives
  the old commands, the supplied note if present or the old note, and
  the disjunction of the supplied and old repeat bits.
- `unlink_table_no_insert`, `remove_table_no_insert`, `remove_no_insert`
  and `unbind_no_insert` each assume a lookup of `some binding` after
  the corresponding removal or unbind operation. The lookup at the same
  table and key gave that same binding before the operation.
  `unbind_table_success` assumes `unbindTable store name args = .ok next`
  and identifies `next` as the result of removing the table.
  `unbind_one_success` assumes `unbindOne store name explicit args = .ok next`
  and gives a code whose removal produces `next`.
- `reset_absent` assumes `findBinding store name (normalize key) = none`
  and gives the original store after key reset. `reset_default` assumes
  `lookup name store.tables = some current`,
  `(lookup (normalize key) current.active).isSome = true` and
  `lookup (normalize key) current.defaults = some binding`.
  It gives that default binding at the normalized key after reset.

### Key listing and pane input

- `list_store` preserves the store for every listing. `list_after_add`
  gives the result of rendering exactly the added binding for a request
  for its table and normalized key. The equation retains rendering
  errors. `bind_then_list` gives the same result at command level. It
  assumes `bindableKey (valueText first) = .ok key`,
  `bindingCommands ctx args = (.ok (some commands), env)` and
  `readListRequest listFlags listArgs = .ok (exactRequest (targetTable flags) spelling (normalize key))`.
- `send_fallback` assumes `Options.keyFromString Options.keyNames text = .key code`,
  `(UInt64.ofNat code == noneKey) = false`, `mouseKey (UInt64.ofNat code) = false` and
  `ctx.accepts (UInt64.ofNat code) = false`. It gives the attempted
  key followed by the literal text units. `send_repeats_in_order`
  assumes `args.isEmpty = false`, `ctx.readOnly = false`, `ctx.paneHasMode = false`, absence of
  `-X`, `-M` and `-K`, `sendCount ctx flags = .ok count` and
  `args.mapM (sendArgument ctx flags) = .ok inputs`. The pane projection
  is the flattened decoded input repeated `count` times in order.
- `send_mode_command_without_mode` gives the diagnostic from an accepted
  repeat count and an absent pane mode. `send_client_without_attachment`
  gives an empty batch for an argument-bearing `-K` from a writable client,
  without `-X` or `-M`, with no attached target, once its repeat count is valid. `runKeys_send_emits` publishes a
  decoded and encoded send or prefix batch without changing the server state.
  `keyPaneWrites_literal` gives one literal write of any length on a live pane
  with input enabled and no synchronized peers.
- `parse_separator` gives `⟨.ok [], env⟩` for parsing the single argv
  separator `;` in the default key parser context with any environment.
  Concrete examples in `KeysThm.lean` also check root-table recreation,
  quiet errors, row formatting and literal input.

### Default key bindings

`default_bindings_parse_and_bind` covers 305 of the 308 default bindings.
Its statement is `(defaultBindingsExcept [111, 135, 136]).all defaultParsesAndBinds = true`.
The excluded zero-based indexes are 111, `prefix` `>` (Display pane menu),
135, `root` `MouseDown3Pane`, and 136, `root` `M-MouseDown3Pane`.
For each included string, parsing and installing it in an empty store
succeeds and leaves at least one active binding.

`compat/gen_keys_defaults.py` generates one lemma per included binding
in `KeysDefaults1.lean` through `KeysDefaults5.lean`. A single proof over
the bindings needed more memory than the machine has. A binding's lemma
evaluates the grammar with a bounded token budget and checks a bounded
replay of command building, then checks installation on that parse
result. The generated lemmas all use this check. `replay_sound` says
that a replay returning `some result`
gives `.ok result` from the matching builder on the same inputs.
`replay_parse` equates the replay parser, which falls back to the ordinary
parser when needed, with `parseString` for any context, environment and
text. `checked_default` uses `checkDefault text tokenFuel buildFuel = true`
to conclude `defaultParsesAndBinds text = true` for the ordinary parser
and installer.

## What is not proved

The equations describe the Lean operations. There is no general equivalence
proof with the C implementation. Environment updates use the supplied
matcher, and the spawn equations use supplied client, path and shell
observations. The standalone environment comparison exercises the store
commands with targets obtained from tmux. The parser, attach and process
launch paths have additional inputs.

No invariant bounds the automatic count after lowering the limit alone.
The eviction theorem concerns a successful insertion. The descending walk
orders unsigned serials. Chronological order across a wrap and C's behavior
after a live order collision are beyond that result. The model also leaves
actual file I/O, deferred file completion and clipboard delivery to the
caller. The pane paste equations stop at the emitted bytes. Process
and screen handling of those bytes is outside those equations.

For `show-buffer` on a control client outside UTF-8 mode, tmux replaces
bytes before printing. The model sanitizes the C-string prefix and uses
the supplied widths for accepted multibyte units. A missing width gives
a fault (`Tmuxspec/Server/Buffers.lean:178`).

The default-binding theorem checks installation of each included string
in an empty store. It gives no result for the three omitted bindings,
the ordered startup fold over the complete list, or equality with tmux's
startup maps. The key listing equations concern the model's row renderer
with the supplied context. The send equations stop at pane input tokens.
Terminal encoding, application input and screen behaviour are beyond
those equations. Client references to unlinked table objects, key-table
timeouts, mode dispatch and execution of stored commands are outside the
standalone model.

## Comparison with tmux 3.8

`compat/storestest.py` generates sequences with `--env`, `--buffers` or `--keys`
and `--random N`. It runs the same argv through tmux on a private socket
and through the matching standalone executable. It compares success,
diagnostics and output, with a raw byte comparison for buffer stdout.
An `outside` reply stops that sequence and is counted separately.

The environment harness seeds the model from tmux's global environment
and supplies session ids from tmux target probes. After sets it compares
visible and hidden dumps of global and session scopes. The buffer harness
supplies the quota, load payload and the pane's input mode to the model.
It compares paste bytes captured in the pane and checks saved file bytes.
After mutations it compares default buffer listings and the full data of
each named record in the listing.

The keys harness compares pane bytes from a reader pane against the
encoding of the model's key and text tokens. After a bind or unbind it
compares `list-keys` and per-table notes listings. A following command
in the same group detects a silent `unbind-key -q` error when tmux
exits successfully.

The environment protocol in [Tmuxspec/Server/EnvExe.lean](../Tmuxspec/Server/EnvExe.lean) takes `reset`,
`global NAME VALUE`, `session ID` and `run SESSION ARG...`, with `-`
for an absent session. The buffer protocol in [Tmuxspec/Server/BuffersExe.lean](../Tmuxspec/Server/BuffersExe.lean) takes
`reset`, `limit N`, `pane EXISTS INPUT-OFF BRACKETED` with 0/1 bits,
`file BYTES` and `run ARG...`. Byte fields and output records are lowercase
hex with `-` for empty bytes. The environment decoder rejects NUL.
Run replies are `ok N` or `error N TEXT` and then `N` output records,
or `outside`. The buffer reply adds a `pane BYTES` record for each
ordinary result. Malformed protocol lines answer `bad`.

The keys protocol in [Tmuxspec/Server/KeysExe.lean](../Tmuxspec/Server/KeysExe.lean) takes `reset` and `run ARG...` with
at least one hex argument. Reset restores the startup store and clears
the parser environment. Run uses the same reply headers and output
records. When the reply carries pane input batches it appends a `keys`
record with repeated tokens, using eight big-endian bytes for each key
code and the literal bytes for each text unit. Each store's `step_bad_request`
proves that a line rejected by its decoder leaves the state unchanged and answers `bad`.

| Store | Sequences | Steps compared | Mismatches | Outside |
| --- | ---: | ---: | ---: | ---: |
| Environment | 60 | 3,029 | 0 | 17 |
| Paste buffers | 60 | 2,820 | 0 | 24 |
| Key bindings | 60 | 2,742 | 0 | 25 |

The first run found one difference shared by both executables. An empty
parsed command list is a silent success in tmux. Both executables now give
that result. Every observable derived case for the two stores in the memo
was run on tmux, and none was contradicted. The eleven entries with ids
starting `env.` or `buffers.` in `compat/quirks.json` record behaviours a
reader of the manual would not expect.

One key sequence ended when the reference tmux stopped. The first key
run found two model differences, both corrected. `unbind-key -aT root`
had removed the table where tmux recreates it empty. A rejected Ctrl
key had skipped tmux's literal fallback. The seven `keys.` entries in
`compat/quirks.json` record replay cases for key commands.
