# tmux 3.8 command arguments and canonical printing

## Source and interfaces

The source paths below are files of the upstream source at commit `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53` (also recorded in `NOTICE.md:7`). This contract distinguishes a vector of typed values passed directly to `cmd_parse`, text passed to `cmd_parse_from_string`, and already split argv passed to `cmd_parse_from_arguments`. They have different entry rules. A successful parse constructs commands and argument values. Command execution can impose additional syntax, range, target, and arity requirements. Numeric conversion and the delayed parsing of string-valued commands are separate operations. `cmd.c:512–548`, `cmd-parse.y:967–982`, `cmd-parse.y:1065–1136`, `arguments.c:819–855`, `arguments.c:908–1108`.

## Command table and lookup

The command table has **92 entries**, in the order of the pointer array up to its null sentinel. Each row records the table symbol, canonical `name`, nullable built-in `alias`, template, integer lower and upper bounds, exact `usage`, callback, and field provenance. Usage joins the C string literals with no intervening bytes and expands the usage macros. A value of `-1` in either bound disables that check. The extractor scans all `cmd-*.c` definitions, including files that define more than one entry, and joins them by symbol. The single special-case entry is **display-menu**. Its callback uses the already parsed positional values, so the extractor matches that callback body and emits a small value-dependent rule. The other 13 entries with callbacks use extracted ordered rules with a default. `cmd.c:123–217`, `tmux.h:1953–1968`, `tmux.h:2505–2514`, `arguments.c:331–345`, `cmd-display-menu.c:37–45`, `cmd-display-menu.c:70–92`.

`compat/extract_table.py` reads it from the pinned source and writes `Tmuxspec/Parse/Table.lean`.

```sh
python3 compat/extract_table.py <pinned source> > Tmuxspec/Parse/Table.lean
```

1. In `cmd_find`, start with no match and ambiguity clear. Walk entries in array order. For each entry, first compare the whole input to its non-null alias using bytewise, case-sensitive equality. On equality, select it, clear ambiguity, and stop. Otherwise compare the first input-length bytes of the canonical name to the input. If they match, set ambiguity if a match was already found, remember this entry, and stop if this is an exact canonical-name match. An exact-name stop does **not** clear ambiguity. An exact alias can therefore override already collected prefixes if the scan reaches that alias. Alias prefixes do not participate. `cmd.c:462–487`.
2. If ambiguous, rescan canonical names alone in table order, append each matching name and `, ` to the 8192-byte C buffer, break if an append hits its capacity, then chop two bytes off the end. Return `ambiguous command: %s, could be: %s`. The whole pinned table fits, even for the empty query, so the candidates are simply the matching canonical names joined by `, `. If nothing matched, return `unknown command: %s`. Otherwise return the remembered entry. The empty string matches every canonical name. `cmd.c:477–507`.
3. `cmd_parse` requires a nonempty vector whose zero element is `ARGS_STRING`. Failure here is `no command`. Run `cmd_find` on that string and propagate lookup errors verbatim. Run `args_parse` with a fresh null local error. On failure with null error, report `usage: %s %s` using the canonical name and exact usage, retaining the space if usage is empty. On failure with a cause, report `command %s: %s`, using the canonical name even if looked up by alias or prefix. On success, store the table entry, args, incoming parse flags, source line and optional file. The command is zero-initialized until a list assigns a group. `cmd.c:219–230`, `cmd.c:510–548`, `cmd.c:608–614`.
4. The server option `command-alias` is a separate expansion stage before ordinary lookup in the text and argv list builders. `cmd_get_alias` reads the global option directly, walks its array in comparator order (numeric keys first by number, then other keys by `strcmp`), and returns the suffix after the first `=` of the first exact left-side match. Entries without `=` are skipped. The defaults are `split-pane=split-window`, `splitp=split-window`, `server-info=show-messages -JT`, `info=show-messages -JT`, `choose-window=choose-tree -w`, and `choose-session=choose-tree -s`. With `CMD_PARSE_NOALIAS` clear, build an empty success for a missing or non-string first argument. If it has a matching option alias, parse the replacement as text using the same input context and propagate its syntax error if any. An empty expansion produces an empty list and discards the original tail. Otherwise remove the original first argument and append its remaining typed arguments to the **last** command of the expansion. Build that result with `CMD_PARSE_NOALIAS` set throughout, then clear the bit. Built-in aliases still work. With the bit set at entry, skip this entire expansion stage and let `cmd_parse` enforce its own first-element rule. `cmd.c:429–458`, `options.c:79–99`, `options.c:270–280`, `options.c:681–705`, `options-table.c:322–335`, `cmd-parse.y:767–861`, `tmux.h:2021–2027`.

## Typed argument parser

A value is `ARGS_NONE`, a NUL-terminated byte string `ARGS_STRING` (which can be empty), or `ARGS_COMMANDS` holding a parsed command list (which can be empty). The parsed structure has an ordered positional vector and a tree keyed by unsigned flag byte. Each flag entry stores its count, entry flags, and encountered values in order. Inserting a flag for the first time sets its count to one and fixes its entry flags. Each later occurrence increments the count without updating those flags. Null and `ARGS_NONE` values have no queue element. Thus a missing optional occurrence is counted, but its position among that flag's supplied values is lost. `tmux.h:1931–1947`, `arguments.c:32–81`, `arguments.c:663–683`.

1. Create an empty tree and vector. The direct helper `args_parse` returns those immediately if vector length is zero, bypassing even the lower bound. Otherwise skip index zero and scan a leading run of flags. For the current element, a non-string, a string not starting with `-`, or exactly `-` stops the scan **without consuming** it. Exactly `--` stops the scan **and consumes** it. Once the scan stops, all remaining elements are positional, including any later `--`. `arguments.c:134–143`, `arguments.c:207–225`, `arguments.c:256–281`.
2. Consume a flag word before processing the bytes after its first `-`, left to right. A `?` encountered as a flag immediately fails with **no cause**, giving the usage message at the command layer. Any other byte failing C `isalnum` is `invalid flag -%c`. An alphanumeric byte absent from the template is `unknown flag -%c`. Use the **first** occurrence of the byte in the C template. If it is not followed by `:`, record a bare occurrence and continue through the word. A following `:` means required value unless the next byte is also `:`, which means optional. This flag ends the cluster, even if the rest would otherwise be legal flags. Under the usual UTF-8 C library profile the alphanumeric classification of individual input bytes accepts ASCII letters and digits. `arguments.c:223–251`, `tmux.c:403–410`.
3. If a value-taking flag has any bytes left in its word, copy **all** those bytes verbatim as its value. This handles both arities without looking at the next element. Neither `=` nor a second dash is stripped. Otherwise inspect the next vector element. If it exists and is anything other than a string, fail with `-%c argument must be a string` even for an optional flag. With no next element, a required flag fails with `-%c expects an argument` and an optional flag records a missing value. If a next string exists, a required flag takes it regardless of spelling. An optional flag leaves it unconsumed and records a missing value exactly when its first byte is `-` and its second byte is `-` or passes C `isalpha`. Both `--` and `--foo` meet this test. A lone `-`, `-7`, `-?`, `-` followed by punctuation other than a dash, and an empty string are consumed as values. Setting an occurrence with a value passes entry flags zero. Setting an omitted optional passes `ARGS_ENTRY_OPTIONAL_VALUE` (numeric value 1), which sticks only if the occurrence is first for that byte. `arguments.c:36–42`, `arguments.c:145–203`, `arguments.c:663–683`.
4. Visit remaining elements in order. Before appending each one, call `args_parse.cb(args, idx, cause)` if present, with parsed flags and the already accepted prefix, and `idx` equal to the zero-based positional index. Without a callback use `ARGS_PARSE_STRING`. `ARGS_PARSE_INVALID` fails immediately with whatever cause the callback set, or usage if it left the command's local cause null. The callbacks in this table do not set causes or return `ARGS_PARSE_INVALID`. `ARGS_PARSE_STRING` requires `ARGS_STRING` and otherwise fails with `argument %u must be "string"`. `ARGS_PARSE_COMMANDS` requires `ARGS_COMMANDS` and otherwise fails with `argument %u must be { commands }`. These errors use **one-based** positional numbering. `ARGS_PARSE_COMMANDS_OR_STRING` copies the value as-is, with no additional type check, so even a synthetic `ARGS_NONE` survives on this typed interface. Strings stay strings, even if their contents look like commands or braces. A valid block stays a command list. No table callback returns the commands-only kind, but the generic C parser implements it. `arguments.c:83–99`, `arguments.c:280–328`, `tmux.h:1953–1968`. The callback definitions are cited below.
5. After **all** positionals pass their type checks, check the lower bound first and upper bound second. The respective causes are `too few arguments (need at least %u)` and `too many arguments (need at most %u)`. Only positionals count. There is no early upper-bound stop, so a type error on an excess positional can win. On failure free partially built args. Before each positional callback C also converts the incoming value to a string for debug logging. A block is printed and cached for that use, while an out-of-enum type is fatal with `unexpected argument type`. The switch contains a second fatal with the same text for an invalid policy tag explicitly handled earlier. `arguments.c:101–132`, `arguments.c:269–345`.

### Positional callbacks

The rows give the policy for **every** index, including indices that later exceed an upper bound. `either` means `ARGS_PARSE_COMMANDS_OR_STRING` and `string` means `ARGS_PARSE_STRING`. The JSON rules apply in order, with the first match winning. `flagPresent` tests a nonzero occurrence count. `arguments.c:288–327`, `arguments.c:651–661`.

| Entries | Return rule | C source |
| --- | --- | --- |
| `bind-key` | Either for every index, including index zero. | `cmd-bind-key.c:39`, `cmd-bind-key.c:48–52` |
| `choose-buffer`, `choose-client`, `choose-tree`, `display-panes`, `switch-mode` | Either for every index. | `cmd-choose-tree.c:36`, `cmd-choose-tree.c:50`, `cmd-choose-tree.c:64`, `cmd-choose-tree.c:91`, `cmd-choose-tree.c:104`, `cmd-choose-tree.c:116–120` |
| `command-prompt` | Either for every index. | `cmd-command-prompt.c:45`, `cmd-command-prompt.c:76–80` |
| `confirm-before` | Either for every index. | `cmd-confirm-before.c:44`, `cmd-confirm-before.c:60–64` |
| `if-shell` | Either at indices 1 and 2, string everywhere else, including the shell expression at 0. | `cmd-if-shell.c:45`, `cmd-if-shell.c:64–70` |
| `run-shell` | Either everywhere when `-C` was parsed, string everywhere otherwise. | `cmd-run-shell.c:47`, `cmd-run-shell.c:70–76` |
| `set-option`, `set-window-option`, `set-hook` | Either everywhere if `-B` was parsed (only the `set-hook` template permits it). Otherwise either at 1 and string everywhere else. | `cmd-set-option.c:43`, `cmd-set-option.c:56`, `cmd-set-option.c:69`, `cmd-set-option.c:80–88` |
| `display-menu` | Start at index 0. At each item start, the name index is string. If the requested index is the name, return immediately. Otherwise the prior name is available. A name whose first byte is NUL consumes one slot. A nonempty name consumes three slots, with string at its key slot and either at its command slot. Advance to the next item and repeat until reaching the requested index. Empty keys do not shorten an item. The callback does not enforce complete triples. | `cmd-display-menu.c:41`, `cmd-display-menu.c:70–92`, `arguments.c:742–748` |

## Printing bytes

`cmd_print` uses the canonical command name, then appends one ASCII space and `args_print` only if the latter is nonempty. `cmd_list_print` iterates in queue order and joins adjacent command strings by the separators below, where every displayed separator has one ASCII space on each side. There is no trailing separator, newline, or C terminator in the specified output bytes. The empty list prints zero bytes. `CMD_LIST_PRINT_ESCAPED` is bit 1 and escapes the **outer separators only**. `CMD_LIST_PRINT_NO_GROUPS` is bit 2 and forces the single separator. Blocks always call the list printer with zero flags. `cmd.c:578–592`, `cmd.c:683–720`, `tmux.h:3161–3163`, `arguments.c:522–543`.

| Group comparison | Ordinary | Escaped |
| --- | --- | --- |
| Same group or `NO_GROUPS` | ` ; ` | ` \; ` |
| Different groups with groups enabled | ` ;; ` | ` \;\; ` |

`args_print` builds one byte string in three passes. Both flag passes visit ascending unsigned-byte order.

1. For flags with an empty value queue and no sticky optional-missing bit, emit a single cluster. Emit its opening `-` only once and repeat each byte by its occurrence count. `arguments.c:66–71`, `arguments.c:546–571`.
2. For every sticky optional-missing entry, emit a separate `-X` once and ignore its stored values and count in this pass. For other entries with values, emit one separate `-X VALUE` for each queued value in occurrence order within that entry. Space-separate these pieces from earlier nonempty output. Track the last entry emitted in this second pass. If it was sticky optional-missing, append ` --` even when there are no positionals. In particular, a later bare-only flag in byte order cannot suppress this marker, since bare-only flags are in the first pass. A later valued entry can suppress it. `arguments.c:573–595`.
3. Append positionals in vector order. Before each value, add one space if the current buffer is nonempty. For `ARGS_STRING`, add `args_escape(s)`. For `ARGS_COMMANDS`, add `{ ` followed by the ordinary printed list and then ` }`. An empty block is `{  }` with two spaces. For `ARGS_NONE`, add zero value bytes, but keep any preceding space just added. An initial run of only NONE values therefore produces nothing, while NONE after output can create extra or trailing spaces. There is no general `--` inserted to protect dash-leading positionals. `arguments.c:522–544`, `arguments.c:594–602`.

`args_escape` uses this decision procedure on the raw NUL-terminated bytes.

1. For empty input, emit two single quotes `''`. Otherwise, choose double quotes if any input byte is ASCII space or is in the set `#';${}%`. Failing that, choose single quotes if there is an ASCII double quote. Otherwise choose no wrapper. (The C single-quote test also lists space, which the first test already caught.) If the input is exactly one byte other than a space, and a wrapper was chosen or the byte is `~`, return the byte preceded by one backslash and skip the remaining steps. `arguments.c:604–627`.
2. Run `utf8_stravis` with `VIS_OCTAL | VIS_CSTYLE | VIS_TAB | VIS_NL`, plus `VIS_DQ` only in double-quote mode. Scan the byte string left to right. At lead bytes C2–DF, E0–EF, F0–F4, try a 2-, 3-, or 4-byte UTF-8 sequence. On acceptance copy the entire sequence byte-for-byte. On failure resume at its lead byte and process one byte normally. Acceptance uses tmux's continuation-byte check, `utf8_towc`, and a width in 0–255 from the tmux width cache or the selected backend. Without utf8proc, a negative `wcwidth` becomes 0 for U+0080–U+009F and 1 otherwise. The no-width bypass is scoped to reading width overrides, and is clear for ordinary command printing. `arguments.c:629–632`, `utf8.c:377–401`, `utf8.c:556–609`, `utf8.c:703–753`, `utf8.c:760–808`.
3. In double-quote mode, handle ASCII `$` with a next byte in the original string specially. Emit `\$` before a following byte that passes `isalpha` or is `_` or `{`, and emit `$` otherwise. All other bytes that were not copied as a UTF-8 sequence go through `vis`, with next byte or NUL. Under the bundled `vis`, ASCII graphical bytes and space are literal except that backslash always doubles and double quote gains a backslash in double-quote mode. Encode LF, CR, BS, BEL, VT, TAB, FF as `\n`, `\r`, `\b`, `\a`, `\v`, `\t`, `\f` respectively. Encode all remaining nonliteral bytes as backslash plus exactly three octal digits, using the unsigned byte. A terminating NUL is outside the input. Configure can instead choose the host's `vis` when it has the required interfaces including `VIS_DQ`. The bundled rules specify the compatibility profile used for the byte examples. Locale and UTF-8 width/decoding backend are model inputs for behavior that calls them. `utf8.c:768–794`, `compat/vis.c:40–118`, `configure.ac:799–815`, `tmux.c:403–410`.
4. With single quotes, wrap the escaped bytes with one single quote on each side. With double quotes, wrap with one double quote on each side and prefix the interior with an extra backslash if it starts with `~`. With no quotes, prefix a backslash only when the escaped string starts with `~`. This procedure applies VIS escaping even in single-quote mode. The text reader leaves backslashes literal inside those quotes, which can change reparsed bytes. `arguments.c:629–648`, `cmd-parse.y:1703–1731`.

## Text and argv at the parser boundary

### Text input

`cmd_parse_from_string` forces `CMD_PARSE_ONEGROUP` and invokes the buffer reader on `strlen(s)` bytes. A zero-length buffer is an empty success. File and buffer readers otherwise run the lexer and yacc grammar first, then the builder. The first lexer or grammar error wins. With a file name, errors are wrapped as `%s:%u: %s` using the line in the parse input at error construction. Without a file name the cause is unchanged. The grammar uses yacc's ordinary `syntax error` for rejection when no more specific cause was recorded. `cmd-parse.y:601–609`, `cmd-parse.y:684–730`, `cmd-parse.y:940–982`, `cmd-parse.y:1033–1062`, `cmd-parse.y:1139–1156`, `configure.ac:51`.

- File input uses `getc`, while buffer input promotes its plain `char` to `int` and uses the supplied length. On a signed-char host a raw buffer byte 0xFF can therefore look like EOF. The character reader collapses a run of consecutive backslashes followed by LF if the run is odd. It drops one backslash and the LF, increments the line, and continues collecting backslashes. Otherwise, it yields the saved backslashes followed by the next character. This happens before quote handling, including inside single quotes. The lexer increments the line after an ordinary newline token and synthesizes one final newline before EOF. It skips ASCII spaces and tabs between tokens, treats CRLF as LF, and emits `;`, `{`, `}` as individual tokens when encountered at a token boundary. `cmd-parse.y:1184–1241`, `cmd-parse.y:1262–1321`.
- At a token boundary, `#` starts a comment through LF or EOF, except a `#{` immediately after a condition token starts a FORMAT token. That reader tracks nested `#{` and unescaped `}`, consumes a byte after every `#`, and rejects EOF or LF before the matching close. A leading `%` takes the whole word up to space, tab, LF or EOF without normal token processing. All-percent/digit words are TOKENs. Otherwise the only keywords are `%hidden`, `%if`, `%elif`, `%else`, and `%endif`, and any other spelling returns ERROR. `cmd-parse.y:1243–1259`, `cmd-parse.y:1269–1274`, `cmd-parse.y:1323–1379`, `cmd-parse.y:1402–1439`.
- A regular token collects bytes in unquoted, single-quoted, or double-quoted state. Matching quote bytes toggle that quote state and are removed. The other quote kind is ordinary text. Adjacent pieces concatenate, and empty quotes yield an empty token. Unquoted space, TAB, LF, `;`, and `}` terminate a token without consuming the delimiter. An interior `{` is ordinary text. CRLF is normalized only when unquoted. Inside quotes an LF is retained and increments the line, then spaces and tabs immediately following it are discarded. A following `#` starts a comment unless followed by one of `,#{}:`, in which case that `#` is preserved. EOF ends the token with the bytes collected even in a quote state, subject to failures inside the escape/expansion routines. Classification as EQUALS is done **after** assembling the token, even if some or all bytes were quoted. It requires a nonempty name of alphanumeric bytes or underscore, with a first byte that is not a digit, followed by `=`. `cmd-parse.y:1158–1166`, `cmd-parse.y:1381–1399`, `cmd-parse.y:1637–1761`.
- Outside single quotes, a backslash consumes the next character. The single-character translations are `a b e f s v r n t` → BEL, BS, ESC, FF, space, VT, CR, LF, TAB. A leading octal digit requires exactly three octal digits including the first, with that first digit in `0`–`3`, or reports `invalid octal escape`. Thus `\000` can construct a NUL in a C buffer whose later string consumers stop there. `\u` and `\U` require four and eight hex digits respectively and encode the resulting number via `wctomb`. EOF or LF while reading those digits yields ERROR without an explicit cause. An invalid hex digit or failed conversion reports `invalid \u argument` or `invalid \U argument`. Escaped EOF likewise has no explicit cause. Every other escaped character is appended literally. `cmd-parse.y:1442–1538`, `cmd-parse.y:1703–1708`, `cmd-parse.y:1753–1757`, `cmd-parse.y:837–844`.
- Outside single quotes, `$` tries shell-like variable expansion. Unbraced names use alphanumeric/underscore, with no initial digit. If the first byte is invalid, append the dollar and unget that byte (EOF instead returns ERROR). Braced names read until `}`, allow the ordinary noninitial name characters at all positions, and fail with `invalid environment variable` on EOF or a bad character before the close. A name that would exceed 1022 bytes fails with `environment variable is too long`. A found global environment value is appended as bytes without relexing. An absent or null value appends nothing. At the beginning of a token or a transition into a different quote state, `~` also expands except in single quotes. Read its username until EOF or `/`, space, TAB, LF, or either quote, leaving that delimiter for the outer reader. More than 1022 username bytes gives `user name is too long`. An empty username uses nonempty global `HOME` or the current user's passwd home. A nonempty username uses that user's passwd home. No home yields ERROR without an explicit cause. The actual start test is `last != state`, with `last` initially START and updated after adding an ordinary byte or finishing an escape/expansion, and unchanged when a quote delimiter is consumed. `cmd-parse.y:1158–1166`, `cmd-parse.y:1541–1635`, `cmd-parse.y:1643–1646`, `cmd-parse.y:1703–1752`.
- The command grammar allows one optional leading environment assignment followed by a TOKEN as the name, or an assignment-only command. In positional context TOKEN and EQUALS both produce string values. Bare `{` begins a recursive list of statements ending at `}`, including an empty list. The grammar distinguishes lexical escape/quote state from typed args. By the time a value reaches flag parsing, quotes and escapes carry no provenance, so quoting a token such as `"-x"` does not make it positional. `cmd-parse.y:396–474`, `cmd-parse.y:555–596`, `cmd-parse.y:837–861`, `arguments.c:207–225`.
- Statements can be empty and are separated by newlines. Within a command sequence semicolon permits another command or an inline conditional, or is retained as an empty separator after a sequence. In particular two semicolons here are **two ordinary semicolon tokens**. They start no new group. An assignment-only command creates an empty argument list and is dropped by the first-command production. In `commands ';' command`, an empty right-hand command or a false current scope discards the accumulated left-hand sequence too. `cmd-parse.y:136–186`, `cmd-parse.y:396–443`, `cmd-parse.y:1308–1321`.
- The enclosing grammar also handles `%hidden EQUALS`, ordinary EQUALS assignment, and both multiline `%if/elif/else/endif` statements and inline conditionals in command sequences. Conditions expand a TOKEN or FORMAT with `FORMAT_NOJOBS` and format defaults from a valid input target state or the client-derived state. Empty and exactly `0` are false. The first true branch supplies the resulting command list, or the else branch if present. Branch expressions and assignments run during grammar reductions, so an unselected branch can still write an assignment if its scope flags allow it at that point. Scope for `%if` pushes the prior scope, `%elif` replaces the current scope's flag with its expression truth, `%else` replaces it with the negated current scope flag, and `%endif` restores the prior scope. Command productions inspect the current scope and the selected conditional productions discard unselected command lists. Assignment checks the conjunction of active scope flags, including the stack, and writes the global environment unless `CMD_PARSE_PARSEONLY` is set. `%hidden` marks that assignment hidden. Both assignment forms report `environment variable is too long` for a post-lexing assignment longer than 16384 bytes. A format expansion engine and global environment can be supplied to this grammar as context. `cmd-parse.y:40`, `cmd-parse.y:155–266`, `cmd-parse.y:268–394`, `cmd-parse.y:396–434`, `cmd-parse.y:476–553`, `format.c:4891–4898`.
- The builder first attempts option alias expansion. Otherwise it converts the raw arguments in order. It recursively **builds every nested command list before invoking outer `cmd_parse`**, so an invalid nested command can preempt an outer lookup, arity, or type error. A prebuilt block is reused by reference. On outer command failure, use the then-current parse-input line for the file-qualified cause. Internally the source line of a raw command was stamped by the grammar when it reduced that production, and nested builders and alias parsing share and can change the mutable line. `cmd-parse.y:436–474`, `cmd-parse.y:767–875`, `cmd-parse.y:903–924`.
- The builder visits raw commands in order. Without ONEGROUP, it batches consecutive raw commands by equal recorded line, flushing on change. With ONEGROUP, all are in one batch. Every command list starts with a fresh group number. Appending a command or appending a source list wholesale assigns the destination group to those commands. Flushing a batch moves commands into the result while **preserving** their assigned groups, then reserves a new group for the result list. Groups in a built alias list are overwritten when that list is appended into its caller's batch. A nested block uses a recursive builder, with that builder's own groups. When a list has no raw commands the result is an empty success. With VERBOSE and a queue item, each batch is printed with ordinary output as `%s:%u: %s` with a file, or `%u: %s` without one. On any build failure the partially built lists are freed. `cmd-parse.y:612–625`, `cmd-parse.y:878–938`, `cmd.c:233–234`, `cmd.c:594–649`.

### Already split argv

`cmd_parse_from_arguments` takes typed values and splits them into raw commands before the same builder. For each string, inspect only the last byte. If it is `;`, drop that byte. If the new last byte is backslash, replace that backslash with a literal `;` and keep the same command. Otherwise terminate the current command, retaining the shortened value unless it is now empty. Exactly `;` therefore ends a command without adding a string value. With no delimiter keep the whole value, including the empty string. A `;;` word ends the command and leaves a literal `;` value. There is no even/odd backslash test. A block value is attached as an already built command list. Other tags are fatal with `unknown argument type`. Each raw command starts with the input line, even just after a separator. A terminal empty pending command is dropped. The builder resolves option aliases and built-in names as above. This interface does no ordinary token unquoting, brace recognition, or variable expansion outside option-alias text. `cmd-parse.y:1064–1137`, `cmd-parse.y:767–875`.

## Argument operations after parsing

| Operation | Behavior | C source |
| --- | --- | --- |
| `args_create`, `args_copy_value` | Empty args have an empty tree and vector. Copy value tag, duplicate a string, or retain the same block by incrementing its reference count. NONE has no payload. Do not copy the cached string as part of the value. | `arguments.c:83–99`, `arguments.c:134–143` |
| `args_type_to_string`, internal `args_value_as_string` | Debug tags are `NONE`, `STRING`, `COMMANDS`, and `INVALID` for other tags. As a string, NONE gives empty, a string gives its bytes, and a block lazily caches ordinary list print without outer braces. An unknown tag in the latter switch is fatal with `unexpected argument type`. | `arguments.c:101–132` |
| `args_has`, `args_get`, `args_first_value`, `args_next_value` | Count with zero for no such flag. Get returns the last **stored** value's string, null if no entry or empty queue. Iteration gives first queued value or null, and then each successor or null. These accessors can still see values omitted by the printer's sticky-bit branch. | `arguments.c:651–661`, `arguments.c:685–696`, `arguments.c:890–906` |
| `args_first`, `args_next` | In-order iteration over unsigned flag bytes, with 0 and a null entry pointer at end. | `arguments.c:66–71`, `arguments.c:698–716` |
| `args_count`, `args_values`, `args_value`, `args_string` | Positional count, whole vector, value at zero-based index, or its as-string view. Out-of-range indexed access returns null. | `arguments.c:718–748` |
| `args_to_vector` | Start with zero count and null vector, append only positionals. Skip NONE, duplicate STRINGS unchanged, and append ordinary printed blocks without braces as strings. The output has exactly count elements and no added null sentinel. | `arguments.c:462–485`, `cmd.c:270–276` |
| `args_from_vector` | Allocate and duplicate the specified argv strings as typed STRINGS, including empty strings. No quote or flag handling. The implementation's `xcalloc` treats count zero as a fatal `xcalloc: zero size`. `cmd_stringify_argv` instead escapes each argv string, joins with single spaces, and returns empty for zero count. | `arguments.c:488–501`, `xmalloc.c:41–51`, `cmd.c:362–389` |
| `args_free_value`, `args_free_values`, `args_free` | Release strings or command-list references and cached strings. Value-array free visits its specified elements. Args free also destroys the positional allocation, flag tree entries, and their value queues. Lists release their contents on the final reference. | `arguments.c:410–460`, `cmd.c:551–559`, `cmd.c:635–649` |

### Copy and delayed commands

- `args_copy(args, argc, argv)` constructs a fresh tree and vector. For an entry with an empty queue, reinsert its flag `count` times with null value and zero entry flags. With a nonempty queue, clone and reinsert each queued value with zero entry flags, once per value. The sticky bit is always lost and the new count for a nonempty queue is its length. Positional count and order are copied. For every string payload, apply `cmd_template_replace` successively for `argv[0]` with index 1 through `argv[argc-1]` with index `argc`, even if an earlier substitution introduced new percent signs. NONE remains NONE. For a block recurse into `cmd_list_copy`. `arguments.c:348–408`.
- `cmd_template_replace` scans one template copy from left to right. At a percent, first test a following single digit `1`–`9` equal to the current index. Consume both and replace with the supplied value, unescaped, or consume a third percent and use double-quote escaping. This can repeat for every numbered match, even after an anonymous substitution. Otherwise consume and replace the first as-yet-unreplaced `%%` in that pass, or `%%%` if a third percent follows. The anonymous match is used at most once in that pass. A two-percent anonymous replacement escapes every apostrophe by emitting four bytes (apostrophe, backslash, apostrophe, apostrophe). For a three-percent anonymous or percent-suffixed numbered replacement, prefix a backslash to each double quote, backslash, dollar, semicolon, or tilde in the value. These modes do not add wrapping quotes. Unmatched template bytes pass through. Inserted bytes are not rescanned in the same pass. Before a substitution, `strlen(value) >= SIZE_MAX / 4` or `len > SIZE_MAX - 4 * strlen(value) - 1` is fatal with `argument too long`. Before a literal byte, the same fatal applies if `len > SIZE_MAX - 2`. `cmd.c:843–917`.
- `cmd_copy` keeps the entry and file/line, copies args as above, and because of zero initialization leaves parse flags and group zero until assigned. `cmd_list_copy` creates new group identifiers, preserving boundaries between adjacent commands of different source groups. It walks in queue order, starting with its fresh group and allocating a new one whenever the visited source group differs from the last source group tracked. `cmd.c:561–576`, `cmd.c:594–614`, `cmd.c:652–681`.
- `args_make_commands_prepare` on a positional block retains and returns that existing list immediately. Otherwise use the positional string, or the default command when the index is absent. Absence without a default is fatal with `argument out of range`. Optionally expand the string with the queue item's target format, else duplicate it. Save the originating source file/line, retain the target client (if any), copy target state, and retain the item pointer if `wait` was requested. `arguments.c:769–816`, `format.c:6918–6945`.
- `args_make_commands` on a prepared block returns another reference directly when no substitution argv is passed, otherwise a list copy with substitutions. On a prepared string, apply the same sequential template replacements and then call `cmd_parse_from_string` with the saved input context. Return its list or transfer its error. An unexpected parser status is fatal with `invalid parse return state`. `args_make_commands_now` prepares with no default and no wait, runs with zero substitutions, reports a returned parse error to the queue with `%s`, and frees the prepared state. State free releases the block/client references, copied source name, and command string. `args_make_commands_get_command` returns the first command's canonical name (empty for an empty prebuilt list), or the prefix of the prepared string before the first ASCII space or comma. `arguments.c:750–767`, `arguments.c:818–888`, `cmd.c:391–396`, `cmd.c:722–727`.

### Numeric values

On the bundled `strtonum` path, use signed `long long` base-10 `strtoll` conversion. In the normal locale profile this is leading C whitespace, an optional single ASCII `+` or `-`, and one or more decimal digits, with **no** leftover bytes, including whitespace. Leading zeros are decimal. A bare sign, `0x10`, fractions, exponents, empty input and digits followed by junk are `invalid`. Test inverted bounds first (`invalid`), then no conversion or unconsumed suffix (`invalid`), then signed underflow or below the inclusive low bound (`too small`), then signed overflow or above the inclusive high bound (`too large`). Out-of-range digits followed by junk are therefore `invalid`. Success returns the integer and null cause, including for successful zero, while errors return zero and the cause. The library fallback sets `EINVAL` for invalid and `ERANGE` for range errors, preserving incoming errno on success. Configure selects the bundled implementation if host `strtonum` is unavailable or fails the configure probe. `compat/strtonum.c:30–67`, `configure.ac:197–206`, `tmux.c:403–410`.

| Helper | Decision procedure | C source |
| --- | --- | --- |
| `args_strtonum`, `args_strtonum_and_expand` | Use last queued flag value. No entry, no queued value, non-string tag, or null string yields `missing`. Convert the bytes using the caller's limits. The expanding variant first runs target-format expansion, even for an empty string. Propagate `strtonum`'s cause. | `arguments.c:908–973`, `format.c:6918–6945` |
| `args_percentage`, `args_percentage_and_expand` | No such flag yields `missing`, empty value queue yields `empty`. Otherwise pass the last queued value's string to the corresponding string helper. These wrappers assume a valid string payload, as the flag parser produces. They do not check its type or pointer. | `arguments.c:975–993`, `arguments.c:1040–1062` |
| `args_string_percentage` | Empty string yields `empty`. If the last byte is `%`, remove just that byte and parse the remaining integer with bounds 0 to 1000 inclusive. On success calculate `(curval * percentage) / 100` with C signed division toward zero. Check the resulting lower bound first, then the upper bound, with `too small` and `too large` respectively. With no final percent, call `strtonum` directly with the requested bounds. Return zero on failure and null cause on success. A percentage is an integer and may exceed 100. A final space after `%` disables the percentage branch. The multiplication is evaluated in signed `long long` and signed overflow has no specified C parse result. | `arguments.c:995–1038`, `compat/strtonum.c:49–64` |
| `args_string_percentage_and_expand` | Decide which branch to take by checking the **original** final byte. If percent, strip it and expand the prefix, then use the same percentage conversion and result checks. Otherwise expand the entire string and run ordinary `strtonum` with caller bounds. A percent introduced by expansion is not reclassified. This variant has **no** empty guard before evaluating `value[valuelen - 1]`. Empty input has no defined result here. A nonempty input that expands to an empty numeric string gives `invalid`. Expansion uses the target client and target state via `format_single_from_target`. | `arguments.c:1064–1109`, `format.c:6918–6945` |

Fatal messages above are internal failures, distinct from ordinary parse causes. Other hard limits in the followed helpers are `buffer is too big` when growing a lexer buffer would overflow, and `UTF-8 character overflow` or `UTF-8 character size too large` if the UTF-8 append helper violates its buffer invariants. Allocation and formatting failures use `xmalloc: allocating %zu bytes`, `xcalloc: allocating %zu bytes`, `xreallocarray: allocating %zu bytes`, `xrecallocarray: allocating %zu bytes`, `xstrdup`, or `xvasprintf` with the system error. Guard failures use `xmalloc: zero size`, `xcalloc: zero size`, `xcalloc: nmemb * size > SIZE_MAX`, `xreallocarray: zero size`, or `xrecallocarray: zero size`. `cmd-parse.y:1168–1182`, `utf8.c:727–735`, `xmalloc.c:27–102`, `xmalloc.c:131–145`.

## Hard cases

All rows are **DERIVED** from the C. None was executed in tmux. Text uses the string entry point, Typed passes the displayed JSON array of strings directly to `cmd_parse`, and Argv passes it to `cmd_parse_from_arguments`. The context has no source file and uses the bundled VIS and UTF-8 locale profile. The default option aliases are available on the list interfaces. Successful outputs use ordinary printing. The `kill-server -?` cause has one final ASCII space. `ls` is the built-in alias of `list-sessions`. `cmd-list-sessions.c:42–45`, `cmd.c:528–537`, `cmd-parse.y:967–982`, `cmd-parse.y:1064–1137`.

| Status | Interface and input | Printed bytes or error | Decisive C paths |
| --- | --- | --- | --- |
| DERIVED | Text `new -dP` | `new-session -Pd` | `cmd.c:471`, `arguments.c:561`, `cmd-new-session.c:42` |
| DERIVED | Text `neww -Pddb -nName echo -X` | `new-window -Pbdd -n Name echo -X` | `cmd-new-window.c:41`, `arguments.c:155`, `arguments.c:561` |
| DERIVED | Text `display -pvvp msg` | `display-message -ppvv msg` | `cmd-display-message.c:42`, `arguments.c:243`, `arguments.c:561` |
| DERIVED | Text `send-prefix -22t%3` | `send-prefix -22 -t "%3"` | `cmd-send-keys.c:51`, `arguments.c:155`, `arguments.c:608` |
| DERIVED | Text `list-keys -a1r` | `list-keys -1ar` | `cmd-list-keys.c:47`, `arguments.c:233`, `arguments.c:561` |
| DERIVED | Text `display -pvFfoo` | `display-message -pv -F foo` | `cmd-display-message.c:42`, `arguments.c:155`, `arguments.c:243`, `arguments.c:561` |
| DERIVED | Text `display -Fpv` | `display-message -F pv` | `cmd-display-message.c:42`, `arguments.c:155`, `arguments.c:243` |
| DERIVED | Text `display -F=fmt` | `display-message -F =fmt` | `arguments.c:155`, `arguments.c:585` |
| DERIVED | Text `display -F -p` | `display-message -F -p` | `arguments.c:184`, `arguments.c:194` |
| DERIVED | Text `display -F --` | `display-message -F --` | `arguments.c:184`, `arguments.c:194` |
| DERIVED | Text `display -F -` | `display-message -F -` | `arguments.c:184`, `arguments.c:194` |
| DERIVED | Text `display -F ''` | `display-message -F ''` | `arguments.c:194`, `arguments.c:613` |
| DERIVED | Text `display -d-7` | `display-message -d -7` | `cmd-display-message.c:42`, `arguments.c:155`, `arguments.c:585` |
| DERIVED | Text `display -d` | Error `command display-message: -d expects an argument` | `cmd.c:533`, `arguments.c:172` |
| DERIVED | Text `display -d { list-sessions }` | Error `command display-message: -d argument must be a string` | `arguments.c:161`, `cmd-parse.y:845` |
| DERIVED | Text `display -d { no-such-command }` | Error `unknown command: no-such-command` | `cmd-parse.y:845`, `cmd.c:488` |
| DERIVED | Text `display -p?` | Error `usage: display-message [-aCIjlNpv] [-c target-client] [-d delay] [-F format] [-t target-pane] [message]` | `arguments.c:231`, `cmd.c:529`, `cmd-display-message.c:43`, `tmux.h:2506` |
| DERIVED | Text `kill-server -?` | Error `usage: kill-server ` | `arguments.c:231`, `cmd.c:529`, `cmd-kill-server.c:37` |
| DERIVED | Text `display -p_` | Error `command display-message: invalid flag -_` | `arguments.c:233`, `cmd.c:533` |
| DERIVED | Text `display --name` | Error `command display-message: invalid flag --` | `arguments.c:224`, `arguments.c:233`, `cmd.c:533` |
| DERIVED | Text `display -Q` | Error `command display-message: unknown flag -Q` | `cmd-display-message.c:42`, `arguments.c:238`, `cmd.c:533` |
| DERIVED | Text `resize-window "-5"` | Error `command resize-window: unknown flag -5` | `cmd-parse.y:1733`, `cmd-resize-window.c:36`, `arguments.c:238` |
| DERIVED | Text `resize-window -- -5` | `resize-window -5` | `arguments.c:224`, `arguments.c:594`, `arguments.c:644` |
| DERIVED | Text `display -- --` | `display-message --` | `arguments.c:224`, `arguments.c:594` |
| DERIVED | Text `display -- -` | `display-message -` | `arguments.c:221`, `arguments.c:224` |
| DERIVED | Text `display --` | `display-message` | `arguments.c:224`, `cmd.c:584` |
| DERIVED | Text `neww echo -- -p` | `new-window echo -- -p` | `arguments.c:221`, `arguments.c:270` |
| DERIVED | Text `neww - -- -d` | `new-window - -- -d` | `arguments.c:221`, `arguments.c:270` |
| DERIVED | Text `neww '' -p` | `new-window '' -p` | `arguments.c:221`, `arguments.c:613` |
| DERIVED | Text `resizep -D` | `resize-pane -D --` | `cmd-resize-pane.c:44`, `arguments.c:172`, `arguments.c:594` |
| DERIVED | Text `resizep -D -` | `resize-pane -D -` | `arguments.c:184`, `arguments.c:585` |
| DERIVED | Text `resizep -D -7` | `resize-pane -D -7` | `arguments.c:184`, `arguments.c:585` |
| DERIVED | Text `resizep -D -?` | `resize-pane -D -?` | `arguments.c:184`, `arguments.c:585` |
| DERIVED | Text `resizep -D -- -7` | `resize-pane -D -- -7` | `arguments.c:184`, `arguments.c:224`, `arguments.c:594` |
| DERIVED | Text `resizep -D -T` | `resize-pane -T -D --` | `cmd-resize-pane.c:44`, `arguments.c:561`, `arguments.c:594` |
| DERIVED | Text `resizep -D -Z -x10` | `resize-pane -Z -D -x 10` | `cmd-resize-pane.c:44`, `arguments.c:573` |
| DERIVED | Text `resizep -D -L9` | `resize-pane -D -L 9` | `cmd-resize-pane.c:44`, `arguments.c:184`, `arguments.c:573` |
| DERIVED | Text `resizep -D -D7` | `resize-pane -D --` | `arguments.c:575`, `arguments.c:669` |
| DERIVED | Text `resizep -D7 -D` | `resize-pane -D 7` | `arguments.c:583`, `arguments.c:669` |
| DERIVED | Text `resizep -D -D` | `resize-pane -D --` | `arguments.c:575`, `arguments.c:669` |
| DERIVED | Text `resizep -D5 -D6` | `resize-pane -D 5 -D 6` | `arguments.c:585`, `arguments.c:679` |
| DERIVED | Text `resizep -D--foo` | `resize-pane -D --foo` | `arguments.c:155`, `arguments.c:585` |
| DERIVED | Text `resizep -D-foo` | `resize-pane -D -foo` | `arguments.c:155`, `arguments.c:585` |
| DERIVED | Text `resizep -D --foo` | Error `command resize-pane: invalid flag --` | `arguments.c:184`, `arguments.c:224`, `arguments.c:233` |
| DERIVED | Text `resizep -D { list-sessions }` | Error `command resize-pane: -D argument must be a string` | `arguments.c:161` |
| DERIVED | Text `resizep -D ''` | `resize-pane -D ''` | `arguments.c:184`, `arguments.c:613` |
| DERIVED | Text `resizep -MDZ` | `resize-pane -M -D Z` | `cmd-resize-pane.c:44`, `arguments.c:155`, `arguments.c:243` |
| DERIVED | Text `resizep -t -x -L` | `resize-pane -L -t -x` | `cmd-resize-pane.c:44`, `arguments.c:194`, `arguments.c:573` |
| DERIVED | Text `bind` | Error `command bind-key: too few arguments (need at least 1)` | `cmd-bind-key.c:39`, `arguments.c:331` |
| DERIVED | Text `display a b` | Error `command display-message: too many arguments (need at most 1)` | `cmd-display-message.c:42`, `arguments.c:338` |
| DERIVED | Text `display a { list-sessions }` | Error `command display-message: argument 2 must be "string"` | `arguments.c:294`, `arguments.c:304`, `arguments.c:338` |
| DERIVED | Text `display { list-sessions }` | Error `command display-message: argument 1 must be "string"` | `arguments.c:294`, `arguments.c:304` |
| DERIVED | Text `if true { display ok } 'list-sessions'` | `if-shell true { display-message ok } list-sessions` | `cmd-if-shell.c:64`, `arguments.c:534`, `cmd-parse.y:845` |
| DERIVED | Text `if { list-sessions } quit` | Error `command if-shell: argument 1 must be "string"` | `cmd-if-shell.c:64`, `arguments.c:304` |
| DERIVED | Text `if true` | Error `command if-shell: too few arguments (need at least 2)` | `cmd-if-shell.c:45`, `arguments.c:331` |
| DERIVED | Text `if true a b { list-sessions }` | Error `command if-shell: argument 4 must be "string"` | `cmd-if-shell.c:64`, `arguments.c:304` |
| DERIVED | Text `run { list-sessions }` | Error `command run-shell: argument 1 must be "string"` | `cmd-run-shell.c:70`, `arguments.c:304` |
| DERIVED | Text `run -C { list-sessions } { }` | `run-shell -C { list-sessions } {  }` | `cmd-run-shell.c:70`, `arguments.c:534`, `cmd-parse.y:587` |
| DERIVED | Text `bind { list-sessions }` | `bind-key { list-sessions }` | `cmd-bind-key.c:48`, `arguments.c:534` |
| DERIVED | Text `menu '' label l { ls } '' next n 'display later'` | `display-menu '' label l { list-sessions } '' next n "display later"` | `cmd-display-menu.c:71`, `cmd-list-sessions.c:43`, `arguments.c:608` |
| DERIVED | Text `menu label { ls } command` | Error `command display-menu: argument 2 must be "string"` | `cmd-display-menu.c:83`, `arguments.c:304` |
| DERIVED | Text `menu label k { ls } { ls }` | Error `command display-menu: argument 4 must be "string"` | `cmd-display-menu.c:76`, `arguments.c:304` |
| DERIVED | Text `menu label '' { ls }` | `display-menu label '' { list-sessions }` | `cmd-display-menu.c:80`, `arguments.c:613` |
| DERIVED | Text `menu label` | `display-menu label` | `cmd-display-menu.c:41`, `cmd-display-menu.c:76`, `arguments.c:331` |
| DERIVED | Text `set opt { ls }` | `set-option opt { list-sessions }` | `cmd-set-option.c:80`, `arguments.c:534` |
| DERIVED | Text `set { ls } val` | Error `command set-option: argument 1 must be "string"` | `cmd-set-option.c:80`, `arguments.c:304` |
| DERIVED | Text `set-hook -Bvalue { ls }` | `set-hook -B value { list-sessions }` | `cmd-set-option.c:69`, `cmd-set-option.c:83`, `arguments.c:155` |
| DERIVED | Text `set-option -Bvalue { ls }` | Error `command set-option: unknown flag -B` | `cmd-set-option.c:43`, `arguments.c:238` |
| DERIVED | Text `res` | Error `ambiguous command: res, could be: resize-pane, resize-window, respawn-pane, respawn-window` | `cmd.c:180`, `cmd.c:494` |
| DERIVED | Text `list-pa` | `list-panes` | `cmd.c:158`, `cmd.c:477`, `cmd.c:584` |
| DERIVED | Text `next` | `next-window` | `cmd.c:171–172`, `cmd.c:471`, `cmd-select-window.c:47` |
| DERIVED | Text `show` | `show-options` | `cmd.c:202`, `cmd.c:471`, `cmd-show-options.c:52` |
| DERIVED | Text `disp` | Error `ambiguous command: disp, could be: display-menu, display-message, display-popup, display-panes` | `cmd.c:140`, `cmd.c:494` |
| DERIVED | Text `DISPLAY` | Error `unknown command: DISPLAY` | `cmd.c:471`, `cmd.c:477`, `cmd.c:488` |
| DERIVED | Text `info -tclient` | `show-messages -JT -t client` | `options-table.c:326`, `cmd-parse.y:812`, `cmd-show-messages.c:41` |
| DERIVED | Text `display "one;two" ;; ls` | `display-message "one;two" ; list-sessions` | `cmd-parse.y:407`, `cmd-parse.y:981`, `cmd.c:693` |
| DERIVED | Text `display '' ''` | Error `command display-message: too many arguments (need at most 1)` | `cmd-display-message.c:42`, `cmd-parse.y:1722`, `arguments.c:338` |
| DERIVED | Text `display \400` | Error `invalid octal escape` | `cmd-parse.y:1451` |
| DERIVED | Text `display "abc` | `display-message abc` | `cmd-parse.y:1652`, `cmd-parse.y:1753` |
| DERIVED | Text `display { ls` | Error `syntax error` | `cmd-parse.y:580`, `cmd-parse.y:1279` |
| DERIVED | Typed `[]` | Error `no command` | `cmd.c:520` |
| DERIVED | Typed `["display"," "]` | `display-message " "` | `arguments.c:608`, `arguments.c:622` |
| DERIVED | Typed `["display","a\"b"]` | `display-message 'a"b'` | `arguments.c:619`, `arguments.c:634` |
| DERIVED | Typed `["display","a\"b\\c"]` | `display-message 'a"b\\c'` | `arguments.c:619`, `arguments.c:634`, `compat/vis.c:59` |
| DERIVED | Typed `["display","a\"b\tc"]` | `display-message 'a"b\tc'` | `arguments.c:619`, `arguments.c:634`, `compat/vis.c:90` |
| DERIVED | Typed `["display","\""]` | `display-message \"` | `arguments.c:619`, `arguments.c:622` |
| DERIVED | Typed `["display","a \"b"]` | `display-message "a \"b"` | `arguments.c:617`, `arguments.c:629`, `compat/vis.c:59` |
| DERIVED | Typed `["display","#"]` | `display-message \#` | `arguments.c:608`, `arguments.c:622` |
| DERIVED | Typed `["display",";"]` | `display-message \;` | `arguments.c:608`, `arguments.c:622` |
| DERIVED | Typed `["display","${HOME} $x $9 $$"]` | `display-message "\${HOME} \$x $9 $$"` | `arguments.c:608`, `utf8.c:781` |
| DERIVED | Typed `["display","~ a"]` | `display-message "\~ a"` | `arguments.c:634` |
| DERIVED | Typed `["display","~"]` | `display-message \~` | `arguments.c:622` |
| DERIVED | Typed `["display","x\ny"]` | `display-message x\ny` | `arguments.c:629`, `compat/vis.c:68` |
| DERIVED | Typed `["display","a\u001bb"]` | `display-message a\033b` | `arguments.c:629`, `compat/vis.c:112` |
| DERIVED | Typed `["display","é"]` | `display-message é` | `utf8.c:710`, `utf8.c:768` |
| DERIVED | Argv `["display","hello;","ls"]` | `display-message hello ; list-sessions` | `cmd-parse.y:1097`, `cmd.c:693` |
| DERIVED | Argv `["bind","x","ls;;"]` | `bind-key x "ls;"` | `cmd-parse.y:1097`, `arguments.c:608` |
| DERIVED | Argv `["display","\\;"]` | `display-message \;` | `cmd-parse.y:1100`, `arguments.c:622` |
| DERIVED | Argv `["display","{ ls }"]` | `display-message "{ ls }"` | `cmd-parse.y:1097`, `arguments.c:608` |

Additional DERIVED results identify losses in the typed state and the meaning of list printer flags. Each pair uses the byte separator displayed in the printing section.

| Status | Input or operation | Result | C source |
| --- | --- | --- | --- |
| DERIVED | Inspect parsed `resizep -D -D7` | Count 2, sticky missing bit set, values `["7"]`, and `args_get('D')` gives `7`. | `arguments.c:172–201`, `arguments.c:663–696` |
| DERIVED | Inspect parsed `resizep -D7 -D` | Count 2, sticky bit clear, values `["7"]`, and `args_get('D')` still gives `7`. | `arguments.c:172–201`, `arguments.c:663–696` |
| DERIVED | Copy args of `resizep -D -D7` with no substitutions | Copied count 1, sticky bit clear, values `["7"]`, prints `resize-pane -D 7` when used in the copied command. | `arguments.c:386–407`, `arguments.c:573–595`, `cmd.c:567–588` |
| DERIVED | Copy args of `resizep -D -D` with no substitutions | Copied count 2, sticky bit clear, empty value queue, prints `resize-pane -DD`. Reparse takes the second `D` as the first one's value. | `arguments.c:386–397`, `arguments.c:560–571`, `arguments.c:154–159` |
| DERIVED | Print two adjacent `list-sessions` commands in different groups, ordinary mode | `list-sessions ;; list-sessions`. Text reparse puts both in one group. | `cmd.c:693–713`, `cmd-parse.y:396–430`, `cmd-parse.y:976–982` |
| DERIVED | Same list, ESCAPED | `list-sessions \;\; list-sessions` | `cmd.c:691–713` |
| DERIVED | Same list, ESCAPED and NO_GROUPS | `list-sessions \; list-sessions` | `cmd.c:691–713` |
| DERIVED | Same list, NO_GROUPS | `list-sessions ; list-sessions` | `cmd.c:691–713` |
| DERIVED | Convert positionals from `bind x { ls }` to argv and back to values | The output vector is `["x","list-sessions"]` and both values become strings. | `arguments.c:462–501`, `cmd-list-sessions.c:41–45` |

Here `num` is bundled `strtonum` with full signed 64-bit bounds unless specified. `pct(s)` is `args_string_percentage(s, 0, 1000, 81, cause)`. JSON notation for input strings exposes tabs and spaces.

| Status | Input | Value or exact cause | C source |
| --- | --- | --- | --- |
| DERIVED | `num("\t+001")` | 1 | `compat/strtonum.c:49–59` |
| DERIVED | `num("1 ")` | `invalid` | `compat/strtonum.c:52–54` |
| DERIVED | `num("+")` | `invalid` | `compat/strtonum.c:52–54` |
| DERIVED | `num("0x10")` | `invalid` | `compat/strtonum.c:52–54` |
| DERIVED | `num("9223372036854775808")` | `too large` | `compat/strtonum.c:57–58` |
| DERIVED | `num("-9223372036854775809")` | `too small` | `compat/strtonum.c:55–56` |
| DERIVED | `num("9223372036854775808z")` | `invalid` | `compat/strtonum.c:52–58` |
| DERIVED | `pct("")` | `empty` | `arguments.c:1005–1008` |
| DERIVED | `pct("%")` | `invalid` | `arguments.c:1009–1018` |
| DERIVED | `pct("  +50%")` | 40 | `arguments.c:1009–1019` |
| DERIVED | `pct("125%")` | 101 | `arguments.c:1009–1028` |
| DERIVED | `pct("1000%")` | 810 | `arguments.c:1013–1019` |
| DERIVED | `pct("1001%")` | `too large` | `arguments.c:1013–1017` |
| DERIVED | `pct("-1%")` | `too small` | `arguments.c:1013–1017` |
| DERIVED | `pct("25.0%")` | `invalid` | `arguments.c:1013–1017` |
| DERIVED | `pct("25% ")` | `invalid` | `arguments.c:1009–1033` |
| DERIVED | Expanding percent helper on `"#{n}"`, with expansion `"25%"` | `invalid` | `arguments.c:1076–1104` |
| DERIVED | Expanding percent helper on `"#{n}%"`, with prefix expansion `"25"` and pct bounds/base | 20 | `arguments.c:1076–1096` |

## Lean 4 model and round trip

Use a NUL-free byte-string representation over `ByteArray`. Typed strings and diagnostics can contain non-UTF-8 bytes. Preserve those bytes through copying and apply the C escaping rules on print. Use a locale/encoding profile for the host-dependent calls (`isalnum`, `isalpha`, decimal conversion, UTF-8 decoding and width, `vis`, and lexer `wctomb`). Instantiate the usual UTF-8 compatibility profile first. Use a byte-order-preserving list of flag entries or a core ordered map, with a separate count and ordered values per byte. A flag's optional-missing bit is entry state, independent of the table's template arity. `arguments.c:32–81`, `arguments.c:145–251`, `arguments.c:663–683`, `utf8.c:556–609`, `utf8.c:703–808`, `cmd-parse.y:1514–1538`.

A suggested kernel, using core types, has these data shapes. A table entry's `policy = none` selects the implicit string policy. Use a typed `TableId` or a checked index into the ordered table. Include `usage` so errors do not reconstruct it from the template.

```lean
abbrev Bytes := ByteArray
abbrev TableId := Nat

inductive PosKind where
  | string
  | commands
  | either
  | invalid (cause : Option Bytes)

inductive PosTest where
  | flagPresent (flag : UInt8)
  | indexIn (indices : List Nat)

inductive PosPolicy where
  | rules (tests : List (PosTest × PosKind)) (otherwise : PosKind)
  | menuItems

structure Entry where
  name : Bytes
  alias : Option Bytes
  template : Bytes
  lower : Option Nat
  upper : Option Nat
  usage : Bytes
  policy : Option PosPolicy

structure FlagEntry where
  count : Nat
  missingFirst : Bool
  values : List Bytes

mutual
  inductive Value where
    | missing
    | string (bytes : Bytes)
    | commands (list : List ParsedCmd)

  inductive ParsedCmd where
    | mk (entry : TableId) (group : Nat)
         (flags : List (UInt8 × FlagEntry)) (positionals : List Value)
end

structure ParsedArgs where
  flags : List (UInt8 × FlagEntry)
  positionals : List Value
```

Flag payloads in a successful parse are strings. If also modeling direct calls to `args_set`, allow its wider programmatic value type and keep the distinction in the accessors' domains. Use metadata separately from payload equality, or add file/line/parse flags to `ParsedCmd` and project them away in the equality below. Use natural counts for inputs small enough to fit C's unsigned counts. Bound failures operate on positionals only. `cmd.c:219–230`, `cmd.c:539–546`, `arguments.c:36–52`, `arguments.c:145–203`, `arguments.c:331–345`, `arguments.c:663–695`.

Suggested signatures, with the text lexer/builder layered above the typed parser.

```text
lookup      : Array Entry → Bytes → Except Bytes TableId
parseArgs   : Profile → Entry → List Value → Except (Option Bytes) ParsedArgs
parseCmd    : Profile → Array Entry → List Value → Except Bytes ParsedCmd
escape      : Profile → Bytes → Bytes
printCmd    : Profile → Array Entry → ParsedCmd → Bytes
print       : Profile → Array Entry → PrintFlags → List ParsedCmd → Bytes
parseText   : ParseContext → Bytes → Except Bytes (List ParsedCmd)
```

`parseArgs` takes the whole typed vector, including the skipped head. Its `Except.error none` represents no C cause, and `some cause` carries the argument error bytes. `parseCmd` alone adds the usage or canonical-name wrapper. Evaluate the callback with flag counts, prior positionals and the zero-based index. In `parseText`, build blocks and apply option aliases before the typed call. Recursive types and structural or well-founded fuel measures over finite command trees suffice for printing. For the front end, recurse over the raw tree using a decreasing tree size between alias expansions and a decreasing allowance for the single expansion level. `cmd.c:462–548`, `cmd.c:578–592`, `cmd.c:683–720`, `arguments.c:256–345`, `arguments.c:522–544`, `cmd-parse.y:767–875`.

### Conditional round trip

Let `payload` retain canonical table identifiers, flags sorted by byte with their exact counts, sticky bits and value sequences, positional kinds and bytes, and command order recursively. It erases source file/line, parse flags, caches, and absolute group numbers. It retains, in every list, a boundary bit where adjacent group numbers differ. It does not retain raw token spelling, option aliases used, flag interleaving across distinct flag bytes, the position of an omitted optional occurrence, or an explicit input `--` that was consumed. That information is absent in the parsed structure or ordinary output. `cmd.c:219–230`, `cmd.c:539–548`, `cmd.c:578–614`, `cmd.c:683–720`, `arguments.c:32–52`, `arguments.c:215–225`, `arguments.c:546–602`, `arguments.c:663–683`.

Use the fixed pinned table and the same UTF-8 compatibility profile on both sides. Use ordinary print flags `0` and a string parser with option alias expansion disabled, or an option map that has no match for any printed canonical name. All 92 pinned canonical names resolve to their own table entries. The theorem is a conditional left inverse, including for a single command as a singleton list. `cmd.c:123–217`, `cmd.c:462–507`, `cmd-parse.y:767–819`.

```text
ParsedByPinnedTable(cs) ∧ CanonicalReparseDomain(profile, cs)
  → (parseText(ctx, print(profile, table, 0, cs))).map payload
      = Except.ok (payload cs)
```

`CanonicalReparseDomain` requires all the following at every depth. The precondition is stated directly in terms of the data and the encoding profile.

1. Each list has one contiguous group, or is empty. The string entry point forces ONEGROUP, so this is automatic for its original output, including nested blocks. File/buffer lists and lists from other callers can have multiple groups. Ordinary print uses ` ;; ` for a boundary, but reparsing this as text consumes two normal semicolons and does not recreate the boundary. If group boundaries are projected away, this restriction can be dropped for ordinary text printing. ESCAPED is a transport display mode and its backslashed separators are literal token bytes to this text parser. `cmd.c:691–713`, `cmd-parse.y:396–430`, `cmd-parse.y:903–929`, `cmd-parse.y:976–982`, `cmd-parse.y:1442–1512`.
2. A sticky entry has exactly one occurrence and an empty queue. An unmarked value-taking entry has count equal to the number of queued values. Each value of an optional flag also passes the lookahead test as a **separate** string, meaning it does not start with `--` or dash plus a letter as classified by the profile. Bare flags have no further restriction within C ranges. With the same bytes recovered by the lexer, these checks guarantee the two flag-print passes reconstruct the entry counts, values and sticky bits. For a missing optional, either the next printed flag word is dash plus a letter (all optional-emission successors in the pinned table meet the lookahead test), or the synthetic `--` follows it. If a generic future table used a numeric value-taking flag after a missing one, this successor condition would need checking explicitly. `arguments.c:145–203`, `arguments.c:561–595`, `arguments.c:663–683`, `cmd.c:123–217`.
3. There are no synthetic NONE positionals. If there is a first positional string of length at least two starting with dash, the printed flag sequence must emit its terminating `--` via the last sticky entry in the second pass. Other first values stop the flag scanner without a delimiter, including a lone dash, empty string, or block. Later positionals may start with any byte. For example `resize-window -- -5` prints `resize-window -5`, which gives an unknown flag on reparse. `display -- --` prints `display-message --`, which reparses successfully with zero positionals. `display -- -p` prints `display-message -p`, which changes a positional into a flag. `arguments.c:215–225`, `arguments.c:522–544`, `arguments.c:594–599`, `cmd-resize-window.c:36`, `cmd-display-message.c:42`.
4. For each string payload that uses the single-quoted wrapper (after the one-byte shortcut), its `utf8_stravis` output equals its input. For the bundled VIS rules, this means it has no backslash and no byte that falls through to a C-style or octal escape, after recognizing copied UTF-8. With normal paired UTF-8/ctype behavior, the bare and double-quoted branches invert on the lexer, with the printer's octal or C-style escapes, conditional dollar escapes and leading tilde escape. The single-quoted wrapper passes VIS-added escape bytes literally. For example raw `a"b` plus TAB and `c` prints with single quotes around `a"b\tc` and reparses with backslash and `t` in place of TAB. A raw backslash in the wrapper becomes two backslashes. For a different native VIS or locale profile, require the corresponding lexical inverse of the chosen escape encoding as a profile hypothesis. `arguments.c:604–648`, `utf8.c:768–794`, `compat/vis.c:40–118`, `cmd-parse.y:1442–1512`, `cmd-parse.y:1541–1591`, `cmd-parse.y:1703–1752`.

The flag restrictions are substantive. `resizep -D -D7` drops the queued value and one occurrence on print. `resizep -D7 -D` keeps the queued value and drops the later occurrence. `resizep -D -D` drops one count with no value involved. `resizep -D--foo` prints `resize-pane -D --foo`, whose optional lookahead rejects `--foo` and whose next flag scan reports `invalid flag --`. Glued `-D-foo` similarly prints a newly flag-looking value. Quoting these printed words would leave the same post-lexing tokens. The conditional theorem preserves the exact C output in these cases. `arguments.c:154–201`, `arguments.c:215–250`, `arguments.c:561–599`, `arguments.c:663–683`, `cmd-parse.y:1722–1742`.

A canonical name can be shadowed by a runtime option alias on reparse, even if it was emitted from an initial alias expansion performed with NOALIAS. A text-source comparison also loses original spacing, escapes, assignments, directives, source locations, and group identifiers. `args_copy`, `args_to_vector`, and `args_from_vector` have their own losses and are outside this left inverse. Passing printed text as one argv value, or passing the shell-transport representation directly to the text lexer, changes which grammar runs. `cmd.c:429–458`, `cmd.c:578–592`, `cmd-parse.y:221–266`, `cmd-parse.y:767–819`, `cmd-parse.y:1064–1137`, `arguments.c:348–408`, `arguments.c:462–501`.
