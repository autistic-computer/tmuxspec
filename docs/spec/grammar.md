# tmux 3.8 command grammar and construction

Source paths are files of the upstream source at commit `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53`. The companion [lexer](lexer.md) page supplies the lexer, including terminal payloads and line-cursor changes. The ordered command table and its argument descriptors are builder parameters. `cmd-parse.y:33`, `cmd-parse.y:117`, `cmd-parse.y:1262`, `cmd.c:123`, `cmd.c:512`.

## Grammar

```text
lines               ::= ε | statements
statements          ::= statement LF | statements statement LF
statement           ::= ε | hidden_assignment | condition | commands

format              ::= FORMAT | TOKEN
expanded            ::= format
optional_assignment ::= ε | assignment
assignment          ::= EQUALS
hidden_assignment   ::= HIDDEN EQUALS

if_open             ::= IF expanded
if_else             ::= ELSE
if_elif             ::= ELIF expanded
if_close            ::= ENDIF

condition           ::= if_open LF statements if_close
                      | if_open LF statements if_else LF statements if_close
                      | if_open LF statements elif if_close
                      | if_open LF statements elif if_else LF statements if_close
elif                ::= if_elif LF statements | if_elif LF statements elif

commands            ::= command
                      | commands ';'
                      | commands ';' condition1
                      | commands ';' command
                      | condition1
command             ::= assignment
                      | optional_assignment TOKEN
                      | optional_assignment TOKEN arguments

condition1          ::= if_open commands if_close
                      | if_open commands if_else commands if_close
                      | if_open commands elif1 if_close
                      | if_open commands elif1 if_else commands if_close
elif1               ::= if_elif commands | if_elif commands elif1

arguments           ::= argument | argument arguments
argument            ::= TOKEN | EQUALS | '{' argument_statements
argument_statements ::= statement '}' | statements statement '}'
```

Production sources in order are `cmd-parse.y:136`, `cmd-parse.y:188`, `cmd-parse.y:221`, `cmd-parse.y:268`, `cmd-parse.y:317`, `cmd-parse.y:367`, `cmd-parse.y:396`, `cmd-parse.y:436`, `cmd-parse.y:476`, `cmd-parse.y:526`, `cmd-parse.y:555`, `cmd-parse.y:568` and `cmd-parse.y:587`.

- Each top-level statement ends in an LF token. Empty statements contribute an empty list. Concatenate statement lists in input order. At the token level the lexer emits one synthetic LF at its first EOF, even after a real terminal LF, then returns EOF. A zero-length buffer bypasses the parser. `cmd-parse.y:136`, `cmd-parse.y:1047`, `cmd-parse.y:1279`.
- Semicolons chain elements of `commands`. The list must start with a `command` or `condition1`, possibly one whose output is empty. Trailing and repeated `;` are then accepted. `;;` has no separate grammar meaning or group effect. A leading `;` and a semicolon adjoining a `hidden_assignment` are syntax errors. An inline condition can start a command list or follow a semicolon. A multiline condition occupies a whole statement. `cmd-parse.y:144`, `cmd-parse.y:155`, `cmd-parse.y:317`, `cmd-parse.y:396`, `cmd-parse.y:904`.
- A block is one argument with a nested list. It contains zero or more LF-terminated statements plus one final statement terminated by `}`, which can be empty. Thus `{}`, `{\n}` and `{ display-message x }` are valid blocks. A closing brace can directly follow the final command or condition in the token stream. Blocks recur via commands in their statements. A block requires a command name before it and can appear among other arguments. A directive in a block uses the block's statement grammar. A block in an inline branch can itself span multiple lines. `cmd-parse.y:458`, `cmd-parse.y:476`, `cmd-parse.y:555`, `cmd-parse.y:587`.
- Keep argument order. Store the name `TOKEN` as string argument zero. Subsequent `TOKEN` and `EQUALS` arguments are strings. `FORMAT` appears only in `format`. For raw input the lexer scans the directive word until whitespace or EOF, so `%endif;` produces `ERROR` while `%endif ;` supplies separate terminals. `cmd-parse.y:188`, `cmd-parse.y:444`, `cmd-parse.y:555`, `cmd-parse.y:1244`, `cmd-parse.y:1344`.
- A command captures the shared input line at **reduction**, even for an empty argument vector. Ordinary LF lookahead advances the cursor on the next lexer call. A `#` comment ending in LF advances it before returning LF, so a command reduced on that lookahead can have the next line's number. Continuations and multiline quoted tokens can also advance the cursor. A command containing a multiline block ordinarily captures the closing line. Preserve the cursor at reduction, including any lookahead already fetched, for grouping and errors. `cmd-parse.y:436`, `cmd-parse.y:1213`, `cmd-parse.y:1269`, `cmd-parse.y:1308`, `cmd-parse.y:1323`, `cmd-parse.y:1664`.

Preserve action order when fetching lookahead. Reduce a recognized `assignment` or `hidden_assignment` immediately after shifting its `EQUALS`, before fetching a following token. After a normal assignment, only a `TOKEN` lookahead extends it into the prefixed command. A named command consumes its full argument sequence and consults the following terminal to end that sequence before sampling the line. Expand a conditional expression and update the scope before fetching its body. ELSE and ENDIF run their scope actions on their own reductions before reading the following token. These action points matter even if a following terminal later causes failure. `cmd-parse.y:197`, `cmd-parse.y:221`, `cmd-parse.y:268`, `cmd-parse.y:436`, `cmd-parse.y:555`, `cmd-parse.y:694`.

### Assignments and command-list reductions

- A normal assignment can occupy a whole `command` or be its single prefix before the `TOKEN` name. A second adjacent `EQUALS` there is a syntax error. After a name, `EQUALS` becomes a string argument and performs no write. A hidden assignment is a standalone `statement` with empty output. It is valid inside a block or multiline branch and unavailable as an inline branch command or command prefix. `cmd-parse.y:155`, `cmd-parse.y:221`, `cmd-parse.y:246`, `cmd-parse.y:436`, `cmd-parse.y:476`, `cmd-parse.y:574`.
- On either assignment reduction, compute the conjunction of the current branch flag and all saved ancestor flags, defaulting to true outside conditionals. Reject `strlen(EQUALS payload) > 16384` even if that conjunction is false or `PARSEONLY` is set. This counts bytes of the entire C string, including name and equals sign. For an enabled assignment without `PARSEONLY`, call `environ_put(global_environ, payload, flags)` with `0` or `ENVIRON_HIDDEN`. Split at the first `=` and store the remainder, including further equals signs or the empty string. Replacement updates both value and flags. `cmd-parse.y:40`, `cmd-parse.y:224`, `cmd-parse.y:246`, `environ.c:112`, `environ.c:153`.
- The write occurs during parsing and is global to tmux. It remains visible after the command or block and is available to later lexing and formats. A block writes even if its built commands never execute. A hidden variable remains readable within tmux and `environ_push` skips it when populating a child's real environment. Successful writes survive later parse or build failure. A listed `set-environment` command acts through its executor at run time. `cmd-parse.y:241`, `cmd-parse.y:263`, `cmd-parse.y:580`, `cmd-parse.y:954`, `cmd-parse.y:1584`, `format.c:4666`, `environ.c:216`, `cmd-set-environment.c:32`.
- For `commands ::= command`, emit a singleton only when the argument vector is nonempty and the current scope is absent or true. For `commands ';' command`, append the right command under the same test. When that test fails, **replace the accumulated list with empty**. Thus `display-message a ; X=1` writes `X` and drops the display command, and `display-message a ; X=1 ; display-message b` keeps only `b`. For `commands ';'` keep the accumulated list. For either `condition1` production use or concatenate its selected list directly. On `statement ::= commands | condition` discard the resulting list if the current scope exists and is false. `cmd-parse.y:165`, `cmd-parse.y:396`, `cmd-parse.y:436`.

### Conditional actions

1. Expand the single `TOKEN` or `FORMAT` after each `IF` or `ELIF`. Take `c = pi->c` and use `pi->fs` if `cmd_find_valid_state` accepts it. Otherwise call `cmd_find_from_client(&fs, c, 0)` and use that state regardless of return value. Create `format_create(c, pi->item, FORMAT_NONE, FORMAT_NOJOBS)`, call `format_defaults(ft, c, fs.s, fs.wl, fs.wp)`, call `format_expand(ft, text)` and free the tree. The tree includes the queue item's format context if present. Defaults fill missing session/window/pane from the client/current window/active pane as available. The expansion-state flags are zero and the tree's `FORMAT_NOJOBS` makes `#(...)` expand to empty. `format_true` is false for NULL, empty, or exactly `0`, and true for every other string, including `00`. `cmd-parse.y:188`, `cmd-parse.y:268`, `cmd-parse.y:294`, `cmd-find.c:684`, `cmd-find.c:839`, `cmd-find.c:879`, `format.c:4282`, `format.c:4893`, `format.c:6773`, `format.c:6905`, `format.c:7015`.
2. Keep a current scope and a LIFO stack of prior scopes. `if_open` pushes the old scope if present, installs the IF truth bit and returns that original bit to the production. Each `if_elif` replaces the current scope with its own truth bit and returns it. `if_else` replaces the current scope with the inverse of the **immediately previous** branch bit, meaning the last ELIF bit if present. `if_close` frees the current scope and restores the head or NULL. Each scope stores just one flag. `cmd-parse.y:42`, `cmd-parse.y:87`, `cmd-parse.y:268`.
3. After parsing all branches and closing the scope, select IF's list if its original bit was true, otherwise the first true ELIF list, otherwise ELSE's list if supplied, otherwise empty. Each right-recursive `elif` or `elif1` returns a flag plus a list, so a true branch with an empty list still wins. The surrounding statement applies its scope filter after the close. Ordinary command and statement reductions test the current flag only. Assignment reductions test the entire stack. Every branch is syntactically parsed and every condition is expanded, even under a false ancestor. Unselected branches can fail lexing or grammar, while lookup and argument checking apply only to the retained tree. `cmd-parse.y:165`, `cmd-parse.y:197`, `cmd-parse.y:224`, `cmd-parse.y:317`, `cmd-parse.y:367`, `cmd-parse.y:396`, `cmd-parse.y:476`, `cmd-parse.y:526`, `cmd-parse.y:954`.
4. A true ELIF can write an assignment even if IF already won. ELSE can write if the last test was false even when an earlier test won. A false ancestor suppresses all assignments inside these branches. `cmd-parse.y:231`, `cmd-parse.y:253`, `cmd-parse.y:282`, `cmd-parse.y:350`, `cmd-parse.y:378`, `cmd-parse.y:509`.
5. Choose `condition` if LF follows IF's expression and IF starts a statement. All branch headers then take LF, and each body needs at least one `statement LF` (a blank line suffices). The enclosing statement needs its LF or block close after ENDIF. Choose `condition1` if a `commands` element follows the expression. Each inline body needs a syntactic list even if it has empty output. The delimiters themselves terminate that list, and a trailing semicolon before a delimiter is allowed. Inline bodies cannot have bare LF between commands, while a nested block consumes its own LFs. Conditions nest through statements, command lists and blocks. The innermost pending matching condition consumes its branch delimiter. A multiline condition cannot fill a command-list slot after `;`. `cmd-parse.y:144`, `cmd-parse.y:317`, `cmd-parse.y:367`, `cmd-parse.y:396`, `cmd-parse.y:476`, `cmd-parse.y:526`, `cmd-parse.y:587`.

## Intermediate values and public entry points

- `cmd_parse_commands` is an ordered tail queue of `cmd_parse_command` records, each with a captured unsigned line and an ordered argument queue including the name when present. A `cmd_parse_argument` has one active kind. `CMD_PARSE_STRING` owns the string. `CMD_PARSE_COMMANDS` owns the recursive raw queue from braces. `CMD_PARSE_PARSED_COMMANDS` holds a reference to an already built `cmd_list` supplied in an `ARGS_COMMANDS` input vector, retaining its nested grouping and metadata. `cmd-parse.y:47`, `cmd-parse.y:580`, `cmd-parse.y:627`, `cmd-parse.y:845`, `cmd-parse.y:1114`.
- `cmd_parse_input` supplies flags, optional filename, unsigned line cursor, queue item, client and find state. A null input means a zeroed local record, including initial line **0**. Config loaders set line **1** and a filename. `cmd_parse_result` carries `CMD_PARSE_ERROR = 0` with an owned error string or `CMD_PARSE_SUCCESS = 1` with a referenced, possibly empty command list. Read the field selected by status. After a nested argument has been built, an error can leave a stale `cmdlist` field that refers to a freed list. File, buffer and argv entry points each use a static result record reset on entry, and string shares buffer's record. `tmux.h:2011`, `cmd-parse.y:832`, `cmd-parse.y:845`, `cmd-parse.y:861`, `cmd-parse.y:940`, `cmd-parse.y:966`, `cmd-parse.y:1033`, `cmd-parse.y:1064`, `cfg.c:116`, `cfg.c:169`.
- `cmd_parse_do_file` and `cmd_parse_do_buffer` zero the single static `parse_state`, then set its input pointer and either stream or buffer and explicit length (offset starts at 0). `cmd_parse_run_parser` clears the command pointer, initializes the saved-scope queue, runs `yyparse` and frees remaining saved scopes. Normal close actions free active scopes. On nonzero yacc return, return NULL with `*cause = ps->error`. On zero, return the queue installed by `lines`, or allocate an empty queue if none was installed. The entire raw tree is read before any command build. `cmd-parse.y:71`, `cmd-parse.y:136`, `cmd-parse.y:307`, `cmd-parse.y:684`, `cmd-parse.y:710`, `cmd-parse.y:721`, `cmd-parse.y:954`.
- `cmd_parse_from_file` parses an open `FILE *` from its current position. The caller handles open and close. `cmd_parse_from_buffer` uses the specified byte length and returns a fresh empty success for `len == 0`. Both return the grammar error directly or build and free the raw queue. `cmd_parse_from_string` ORs `ONEGROUP` into the supplied input **in place** and passes `strlen(s)` to the buffer API. It leaves the flag set. `cmd-parse.y:940`, `cmd-parse.y:966`, `cmd-parse.y:1033`, `cmd-parse.y:1185`.
- `cmd_parse_and_insert` and `cmd_parse_and_append` call the string parser. Return its status. On error pass the owned string through `char **error` when supplied or free it. On success call `cmdq_get_command(cmdlist, state)`, insert the chain after the supplied item or append to the supplied client's queue, then release the list reference. A null append client denotes the global queue. Even an empty successful list yields a normal no-op callback item. `cmd-parse.y:985`, `cmd-parse.y:1009`, `cmd-queue.c:308`, `cmd-queue.c:332`, `cmd-queue.c:458`.

### The argv path

1. `args_from_vector` converts each argv word to one `ARGS_STRING`. `cmd_parse_from_arguments` also accepts typed `ARGS_COMMANDS`, copied by reference as `CMD_PARSE_PARSED_COMMANDS`. Other types, including `ARGS_NONE`, cause `fatalx("unknown argument type")`. Initialize the first raw command at `pi->line` and give every split command the same line. `arguments.c:488`, `cmd-parse.y:1064`, `cmd-parse.y:1089`.
2. Copy each string. Examine only its **last byte**. If it is `;`, remove it and inspect the last byte of the shortened string. If that byte is `\`, **replace that byte with `;`** and keep the string without ending the command. This immediate-predecessor test applies even after an even run of backslashes. Otherwise mark end-of-command and include the shortened string as an argument only if nonempty. A string without a terminal semicolon is always included, even if empty. Internal semicolons are unchanged. `cmd-parse.y:1095`.
3. At each marked end append the command, even if its arguments are empty, and start a fresh command. Append the residual command only if nonempty. Run the same builder and free the raw queue. Unless `NOALIAS` is set, an empty vector or a first value of command-list type becomes successful empty output via the alias precheck. With `NOALIAS`, the empty vector or already built first value reaches `cmd_parse` and yields `no command`. `cmd-parse.y:776`, `cmd-parse.y:822`, `cmd-parse.y:1122`, `cmd.c:512`.
4. Argv skips the lexer and grammar for input words. It preserves spaces, quotes, newlines, braces, directive words, dollar and tilde bytes, and `NAME=value` as supplied, subject to the terminal-semicolon algorithm. Joining words with spaces and parsing as a string reinterprets them as source. Alias replacement text still goes through the lexer and grammar on both paths. `cmd-parse.y:793`, `cmd-parse.y:966`, `cmd-parse.y:1095`, `cmd-parse.y:1262`, `cmd-parse.y:1638`.

## Building executable commands

### Configured aliases

- `cmd_parse_build_command` zeroes the result and tries `cmd_parse_expand_alias` first. With `NOALIAS`, the helper immediately declines. Otherwise it clears the result again and returns a fresh empty success for missing or non-string argument zero. For a string, look up `options_get_only(global_options, "command-alias")`. Traverse this server option array in ascending key order (numeric keys numerically, then string keys by `strcmp`). Split each value at its first `=` and compare the entire left field byte-for-byte with the name. Ignore entries without `=`. The first exact match wins, including an empty RHS. On no match, build the original command. This lookup precedes canonical names, abbreviations and built-in aliases. `cmd-parse.y:767`, `cmd-parse.y:822`, `cmd.c:429`, `options.c:79`, `options.c:271`, `options.c:682`, `options-table.c:322`.
- Parse the RHS with `cmd_parse_do_buffer(rhs, strlen(rhs), pi, &cause)`. This starts fresh lexer and scope state but uses the same mutable input, so the original command's line is the starting cursor and flags/context/file carry through. It runs even for empty text and leaves `ONEGROUP` as supplied. On failure propagate the cause. If the raw alias has no retained commands, return a fresh empty success and ignore the caller suffix. Otherwise remove the caller's name and append **all** remaining values, including raw or built blocks, to the last retained raw alias command. The suffix arrives after grammar decisions. `cmd-parse.y:721`, `cmd-parse.y:788`, `cmd-parse.y:801`.
- Set `NOALIAS` during the recursive replacement build and clear it on return, including on error, then free the replacement tree. Configured aliases are disabled throughout that build, including in nested raw blocks from the RHS or caller suffix. Built-in lookup still runs and a later original command can expand its own alias. Already built argument lists are only referenced. The replacement is grouped recursively, then all its outer commands are relabeled into the enclosing current group by `cmd_list_append_all`. `cmd-parse.y:776`, `cmd-parse.y:809`, `cmd-parse.y:845`, `cmd-parse.y:923`, `cmd.c:462`, `cmd.c:618`.

The pinned default alias option contains `split-pane=split-window`, `splitp=split-window`, `server-info=show-messages -JT`, `info=show-messages -JT`, `choose-window=choose-tree -w` and `choose-session=choose-tree -s`. The option is a comma-separated string array by default. `options-table.c:322`, `options.c:324`, `options.c:638`.

### Building one command

1. If alias handling declined, visit arguments left to right. Copy text as `ARGS_STRING`. Build each raw block with the **same input record** and stop at the first nested build error. Pass built nested or prebuilt lists as `ARGS_COMMANDS`, incrementing the reference for a prebuilt list. All raw blocks are built before calling `cmd_parse`, including when the outer name or arguments will fail validation. `cmd-parse.y:822`.
2. Call `cmd_parse(values, count, pi->file, pi->line, pi->flags, &cause)` with the cursor after any argument builds. Require a nonempty vector with string argument zero. Resolve the string in the ordered table. At each entry, an exact built-in alias match clears ambiguity and stops. Otherwise skip canonical names without the supplied prefix, mark ambiguity if an earlier prefix matched, record this entry, and stop on an exact canonical match. An exact canonical match does not explicitly clear prior ambiguity. A unique prefix succeeds. On ambiguity rescan canonical prefix matches in table order, accumulating each name and `, ` in an 8192-byte buffer via `strlcat` and stopping on truncation. Strip the last two bytes before interpolating the candidate string. `cmd-parse.y:861`, `cmd.c:462`, `cmd.c:512`.
3. Give the entry descriptor and values to `args_parse`. Beginning at index 1, exact `--` stops flag scanning and is consumed. A lone `-`, a nonflag string or a block stops it without consumption. Scan clustered flags by byte. `?` requests usage. Other flags must be alphanumeric and occur in the template. With no following colon, record the flag and continue the cluster. One colon requires a string value and two make it optional. A nonempty same-word remainder is that value. Otherwise look at the next value, which must be a string if present. Omit an optional value at vector end or if the next string starts with `-` followed by `-` or an alphabetic byte. That string is left for the next iteration. Either kind of value-taking flag ends the cluster. `arguments.c:147`, `arguments.c:207`, `arguments.c:256`.
4. Process the remaining positionals in order. The descriptor callback, when present, receives accumulated arguments and the zero-based next index. Its type can be string, commands, either, or invalid. Default to string. Type errors use the one-based positional number. Check lower then upper bound after positional validation, with `-1` disabling that check. Success stores the entry, parsed arguments, flags and file/line metadata. The grammar builder wraps failure once with `cmd_parse_get_error` or inserts the success command in a fresh singleton list. Release temporary values in either case. `arguments.c:280`, `arguments.c:331`, `cmd.c:528`, `cmd-parse.y:861`.

### Groups, source metadata and flags

- `cmd_parse_build_commands` returns a new empty success immediately for a raw empty queue. Otherwise log the queue, allocate a result and walk raw commands in order. Track the previous raw line (initially `UINT_MAX`). Start a new current list on each change of raw line unless `ONEGROUP` is set, and allocate one if none exists. Before replacing the current list, print it if verbose, move its contents to the result and free it. Then set both tracked line and `pi->line` to the raw line, build the command and append all built commands to the current list with its group id. On failure free the current and result lists and return. On completion flush the remaining current list, log the rendered result and return success. `cmd-parse.y:878`, `cmd.c:618`.
- Every `cmd_list_new` consumes a process-global unsigned group id, initially 1. Single append and append-all set each command's group to the destination list's group. Move concatenates with per-command groups intact and consumes a fresh id for the destination list's own group, even if moving an empty list. Empty lists, the result, current lists, temporary singleton results and recursive builds all affect the counter. Group ids can have gaps and a list's own id can differ from every member's group. `cmd.c:219`, `cmd.c:233`, `cmd.c:596`, `cmd.c:610`, `cmd.c:618`, `cmd.c:629`.
- Groups track consecutive **stored raw lines**. Same-line semicolons share a group and ordinary LF-separated commands ordinarily get different groups. Raw nested blocks use their own grouping pass with inherited flags. Prebuilt lists keep their groups. No operation restores `pi->line` after a block build or alias parse/build. Recursion can affect the outer command's source and errors and the verbose prefix. The loop flushes before resetting `pi->line` to the next raw line. Queue items copy per-command groups and an execution failure removes subsequent items in the same nonzero group. `cmd-parse.y:793`, `cmd-parse.y:845`, `cmd-parse.y:904`, `cmd-queue.c:441`, `cmd-queue.c:482`, `cmd-queue.c:748`.

| Flag and bit | Effect |
| --- | --- |
| `CMD_PARSE_QUIET` `0x1` | Passed into constructed commands. Startup config suppresses open failure only for ENOENT with this flag. `source-file -q` suppresses glob no-match. Parser errors still propagate. `tmux.h:2023`, `cmd-parse.y:861`, `cmd.c:539`, `cfg.c:109`, `cmd-source-file.c:209`, `cmd-source-file.c:239`. |
| `CMD_PARSE_PARSEONLY` `0x2` | Skip grammar assignment writes. Continue lexing, syntax, condition expansion, alias resolution, validation, construction and any verbose printing. Config loaders discard a successful list instead of queuing it. `tmux.h:2024`, `cmd-parse.y:197`, `cmd-parse.y:241`, `cmd-parse.y:263`, `cmd-parse.y:878`, `cfg.c:130`, `cfg.c:182`. |
| `CMD_PARSE_NOALIAS` `0x4` | Skip configured alias expansion and its empty/non-string-head shortcut. Built-in name resolution remains active. Set temporarily during alias builds and retained in the metadata of commands built with it. `tmux.h:2025`, `cmd-parse.y:776`, `cmd-parse.y:815`, `cmd.c:462`, `cmd.c:539`. |
| `CMD_PARSE_VERBOSE` `0x8` | Print built groups when an item exists. `source-file -v` or an inherited verbose parse flag enables it for source-file except with a control client. `tmux.h:2026`, `cmd-parse.y:613`, `cmd-source-file.c:209`. |
| `CMD_PARSE_ONEGROUP` `0x10` | Keep a single current group per build call. The string wrapper sets it even on empty input. Other public entry points respect the supplied bit. Argv ordinarily has one group because all split commands have the same raw line. `tmux.h:2027`, `cmd-parse.y:904`, `cmd-parse.y:966`, `cmd-parse.y:1091`, `cmd-parse.y:1122`. |

### Printing and logging

- `cmd_parse_print_commands` requires an item and `VERBOSE`. It calls `cmd_list_print(list, 0)` and submits exactly `"%s:%u: %s"` (file, live `pi->line`, rendering) or `"%u: %s"` (line, rendering) without a filename. The format string contains no LF. `cmdq_print` routes the text to the item's client. Unattached non-control output adds LF, control clients get control output, and attached ordinary clients get pane view output. The route sanitizes for non-UTF-8 unattached/control clients. A NULL client gets no user-facing output. Flushing can print inside nested/alias builds and before a later failure. An empty raw list skips printing, while a nonempty raw run that builds to empty can print a prefix with empty rendering. `cmd-parse.y:613`, `cmd-parse.y:889`, `cmd-parse.y:904`, `cmd-queue.c:811`, `server-client.c:3218`.
- `cmd_list_print(list, 0)` joins commands with literal `" ; "` within a group and `" ;; "` across groups, with no final separator. An empty list renders as empty text. `cmd_print` prints the canonical entry name and, if `args_print` is nonempty, one space and its rendering. `cmd.c:580`, `cmd.c:685`.
- `args_print` iterates flags in ascending flag-byte order. First print flags with neither values nor an optional-value marker as one `-xyz` cluster, repeating each flag by its count. Then visit value flags in ascending order and print separate `-x value` pairs with values in insertion order. An optional-value-marked entry prints just `-x` once. The marker is set only on creation, and later occurrences increment its count and append any values. If the last entry printed in the second pass has the marker, append ` --`. Then print positionals in order. Every value adds a space if the buffer is nonempty. A nested list renders as `"{ %s }"` recursively, including `{  }` for empty. `ARGS_NONE` adds no value text. `arguments.c:68`, `arguments.c:524`, `arguments.c:548`, `arguments.c:665`.
- `args_escape` prints the empty string as `''`. Choose double quotes if any byte belongs to the set space, hash, apostrophe, semicolon, dollar, braces or percent. Otherwise choose single quotes if any byte is space or double quote. A lone nonspace byte that would require quotes or is `~` instead prints as backslash plus that byte. Otherwise call `utf8_stravis` with `VIS_OCTAL|VIS_CSTYLE|VIS_TAB|VIS_NL` and add `VIS_DQ` for double quotes. It copies valid UTF-8 sequences, escapes `$` before an alphabetic byte, underscore or open brace under `VIS_DQ`, and calls `vis` for other bytes. In unquoted or double-quoted output escape a leading `~` in the result, then apply the selected quoting. The bundled `vis` preserves visible ASCII (with slash and double-quote escapes as applicable), uses C-style escapes for recognized control bytes, and three octal digits for remaining nonvisible bytes under `VIS_OCTAL`. Configure may select the platform routine instead. `arguments.c:606`, `utf8.c:761`, `utf8.c:799`, `compat/vis.c:41`, `configure.ac:810`.
- `cmd_parse_log_commands` numbers commands and arguments independently from zero. It logs strings with `"%s %u:%u: %s"` (prefix, command index, argument index, string), recurses into a raw block with prefix `"%s %u:%u"`, and logs prebuilt lists using `cmd_list_print(list, 0)` as the string. Empty queues or argument vectors yield no leaf entries. Nonempty builds log the raw queue and the completed rendering as `"%s: %s"` (function name, rendering). Alias expansion also logs `"%s: %u alias %s = %s"` (function, line, name, RHS) and the raw replacement after suffix attachment. `cmd-parse.y:733`, `cmd-parse.y:791`, `cmd-parse.y:813`, `cmd-parse.y:889`, `cmd-parse.y:932`.

## Errors and stopping points

`cmd_parse_get_error(file, line, cause)` duplicates the cause verbatim if `file == NULL`, otherwise formats `"%s:%u: %s"`. There is no appended LF. `yyerror` keeps the first diagnostic and captures the shared cursor at the call. The builder formats `cmd_parse` causes at the shared cursor after any successful nested builds. A nested or alias parse error propagates as already formatted. `cmd-parse.y:600`, `cmd-parse.y:793`, `cmd-parse.y:845`, `cmd-parse.y:861`, `cmd-parse.y:1140`.

| Cause before filename prefix | Trigger and location |
| --- | --- |
| `syntax error` | Default yacc diagnostic for unexpected terminal, misplaced directive or punctuation, missing token, or unterminated condition/block. Lexer `ERROR` has no production, so a lexical failure without a prior `yyerror` also produces this. Report the cursor at `yyerror`, generally the unexpected lookahead or synthetic LF/EOF cursor, including any lexer line changes. Parser generation is delegated to the selected yacc. A generator's resource-failure diagnostic also goes through `yyerror` and a nonzero return. `cmd-parse.y:117`, `cmd-parse.y:134`, `cmd-parse.y:694`, `cmd-parse.y:1140`, `cmd-parse.y:1279`, `configure.ac:51`, `configure.ac:294`, `regress/options-values.sh:154`. |
| `environment variable is too long` | Ordinary or hidden assignment exceeds 16384 bytes. Use the reduction cursor and explicitly abort. A lexical variable name exceeding its scanner limit yields the same text at the scanner cursor. `cmd-parse.y:40`, `cmd-parse.y:237`, `cmd-parse.y:259`, `cmd-parse.y:1576`. |
| `invalid octal escape` | Lexical octal starts with `4`–`7`, or starts with `0`–`3` and lacks two further octal digits. Use the scanner cursor. `cmd-parse.y:1451`. |
| `invalid \u argument` or `invalid \U argument` | Unicode escape has a nonhex digit, fails conversion or fails the `wctomb` checks. Direct LF or EOF before required digits is a silent token failure and uses the syntax diagnostic. `cmd-parse.y:1501`, `cmd-parse.y:1514`. |
| `invalid environment variable` | Braced variable reference encounters a non-name byte or EOF before closing. Use the scanner cursor. `cmd-parse.y:1550`, `cmd-parse.y:1564`. |
| `user name is too long` | Tilde username exceeds the scanner limit. Unresolved home is a silent token failure, as are unknown directives, incomplete unquoted condition-format tokens and EOF immediately after an expanded dollar or escape. These yield the syntax diagnostic. The quote scanner itself can return a token at EOF while still quoted. `cmd-parse.y:1323`, `cmd-parse.y:1344`, `cmd-parse.y:1413`, `cmd-parse.y:1471`, `cmd-parse.y:1550`, `cmd-parse.y:1603`, `cmd-parse.y:1629`, `cmd-parse.y:1651`, `cmd-parse.y:1753`. |
| `no command` | Vector passed to `cmd_parse` is empty or has a non-string first value. Default alias precheck intercepts these inputs. `cmd.c:520`, `cmd-parse.y:776`. |
| `unknown command: NAME` | No built-in alias or canonical prefix for supplied name. `cmd.c:462`. |
| `ambiguous command: NAME, could be: CANDIDATE1, CANDIDATE2...` | The table search ends with ambiguity. The candidates are canonical prefix matches in table order subject to the buffer rule above. The ellipsis represents further candidates. `cmd.c:486`. |
| `usage: CANONICAL USAGE` | Argument parser failed with NULL detail, in particular on `?` in a flag cluster. The entry's literal usage string follows one space. `arguments.c:227`, `arguments.c:270`, `cmd.c:528`. |
| `command CANONICAL: invalid flag -F` | Non-alphanumeric flag byte F, except `?`. `arguments.c:227`, `cmd.c:533`. |
| `command CANONICAL: unknown flag -F` | Alphanumeric flag byte F absent from the template. `arguments.c:238`, `cmd.c:533`. |
| `command CANONICAL: -F argument must be a string` | Required or optional option value has no attached remainder and the next value is a command list. `arguments.c:147`, `cmd.c:533`. |
| `command CANONICAL: -F expects an argument` | Required option value missing at vector end. `arguments.c:172`, `cmd.c:533`. |
| `command CANONICAL: argument N must be "string"` | Positional N requires string and received another type. N is one-based. `arguments.c:297`, `cmd.c:533`. |
| `command CANONICAL: argument N must be { commands }` | Generic positional validator requires a command list at N. `arguments.c:317`, `cmd.c:533`. |
| `command CANONICAL: too few arguments (need at least N)` | Positional count below lower bound. `arguments.c:331`, `cmd.c:533`. |
| `command CANONICAL: too many arguments (need at most N)` | Positional count above upper bound. `arguments.c:338`, `cmd.c:533`. |
| `command CANONICAL: DETAIL` or `usage: CANONICAL USAGE` | Generic path for descriptor callback returning `ARGS_PARSE_INVALID`, depending on whether it sets detail. `arguments.c:288`, `cmd.c:528`. |

The grammar has no recovery production. A syntax failure or explicit abort stops the parse and returns no commands. If raw parsing succeeds but building fails, stop at the first failure and free the accumulated and current lists. A file whose line 3 fails returns **zero** commands from that input, including lines 1 and 2. Grammar assignments already reduced and verbose output already emitted remain. A build failure occurs after the entire original grammar pass, so even assignments later in the original input remain. Later alias builds and their assignment writes do not occur. Separate source files use separate parse calls. `cmd-parse.y:134`, `cmd-parse.y:237`, `cmd-parse.y:684`, `cmd-parse.y:878`, `cmd-parse.y:954`, `cfg.c:89`, `cmd-source-file.c:128`.

The file scanner treats `getc` returning EOF as EOF without checking `ferror`. Startup open failure is a loader diagnostic `"%s: %s"` (path, `strerror(errno)`), subject to QUIET. `source-file` read and glob diagnostics use the same shape with the error text first. Invalid typed argv is fatal with `unknown argument type`. Lexer buffer overflow is fatal with `buffer is too big`. Allocation failures may be fatal, including an explicit `out of memory` from verbose queue printing. These paths are outside the returned parse status. `cmd-parse.y:1121`, `cmd-parse.y:1168`, `cmd-parse.y:1185`, `cfg.c:109`, `cmd-source-file.c:131`, `cmd-source-file.c:239`, `cmd-queue.c:820`, `xmalloc.c:27`.

## Call sites in the pinned tree

| Entry or route | User-visible path and handoff |
| --- | --- |
| File | Initial server configuration: the first client's identify completion calls `start_cfg`, which loops over `cfg_files` using `load_cfg` and an open binary file. The default path list is the configured sysconfdir's `tmux.conf`, `~/.tmux.conf`, `$XDG_CONFIG_HOME/tmux/tmux.conf` and `~/.config/tmux/tmux.conf` in the Makefile build, with the header fallback `/etc/tmux.conf:~/.tmux.conf`. First `tmux -f path` replaces the default list and disables quiet startup loading, and additional `-f` arguments append paths. The loader starts at line 1 and records the path. It queues successful lists globally at startup and records load errors as config causes. `Makefile.am:14`, `tmux.h:91`, `tmux.c:423`, `tmux.c:442`, `server-client.c:3052`, `cfg.c:64`, `cfg.c:96`. |
| Buffer | `source-file` (`source`) reads path/glob matches or `-` for stdin through `file_read`. For each successful closed nonempty buffer, `cmd_source_file_done` calls `load_cfg_from_buffer`, which passes path, line 1, flags, item and client into `cmd_parse_from_buffer` and inserts the commands unless parse-only. The target state passed to the loader feeds the **queued execution state**. The loader's parse input `fs` stays zeroed. `-F` formats paths, `-n` checks without queuing, `-q` suppresses glob no-match, `-v` requests verbose subject to the control-client check. The fuzzer also directly calls buffer with QUIET and no queue item. String wraps buffer, whereas the alias expander calls the lower-level `cmd_parse_do_buffer` directly. `cmd-source-file.c:38`, `cmd-source-file.c:115`, `cmd-source-file.c:209`, `cmd-source-file.c:263`, `file.c:367`, `cfg.c:155`, `fuzz/cmd-parse-fuzzer.c:36`, `cmd-parse.y:793`, `cmd-parse.y:966`. |
| Argv | Shell invocations with nonempty command argv are first scanned in `client_main` to decide `CLIENT_STARTSERVER`, discarding any parse error there, and parsed again from the unpacked `MSG_COMMAND` arguments by `server_client_dispatch_command`. The latter queues the parsed list or reports the parse error. Zero argv dispatches the `default-client-command` option instead (default `new-session`). The main `tmux -c shell-command` route sends `MSG_SHELL` and bypasses command argv. `tmux.c:430`, `tmux.c:582`, `client.c:247`, `server-client.c:2803`, `server-client.c:2837`, `options-table.c:370`. |
| Bind string, argv or existing list | At `bind-key` (`bind`) execution, one value after the key means reuse its block list or parse its string. More than one value after the key means parse the remaining vector with argv rules, including typed blocks. Key without a command takes the separate no-command binding path. Built-in default key-binding definitions are parsed as strings during key initialization. `cmd-bind-key.c:35`, `cmd-bind-key.c:79`, `key-bindings.c:739`. |
| String, delayed command arguments | `args_make_commands_prepare` reuses prebuilt block values. For a string or default, it can format-expand it, preserve the originating command's file/line, pass a target client and find state, and set the queue item when waiting. `args_make_commands` substitutes each template argument and parses the resulting string, or returns/copies the prebuilt list. Users reach this through `command-prompt` (including default entered command), `confirm-before`, `if-shell` (chosen branch, including format-test and shell-result paths), `run-shell -C` and `display-panes` (selected pane substitution). `arguments.c:750`, `arguments.c:769`, `arguments.c:819`, `cmd-command-prompt.c:110`, `cmd-command-prompt.c:238`, `cmd-confirm-before.c:78`, `cmd-if-shell.c:89`, `cmd-if-shell.c:107`, `cmd-if-shell.c:157`, `cmd-run-shell.c:135`, `cmd-run-shell.c:225`, `window-panes.c:928`, `window-panes.c:1005`. |
| String, options and hooks | `options_default` parses command-valued scalar defaults, `options_array_set` parses command-valued elements, and `options_from_string` parses scalar command option values. User routes include `set-option` (and `set-window-option`), `set-hook` for built-in command arrays, and customize-mode option edits. `hooks_parse` handles user `@` hook strings and string hook options that are re-expanded at dispatch (monitor events), with optional format expansion before parsing. Regular prebuilt hook list entries execute by reference. `options.c:313`, `options.c:547`, `options.c:1277`, `options-table.c:246`, `cmd-set-option.c:39`, `cmd-set-option.c:342`, `window-customize.c:463`, `window-customize.c:1726`, `hooks.c:80`, `hooks.c:156`, `hooks.c:362`. |
| String, customize keys | Customize mode parses key commands from edited values, the set-command prompt and a new binding's key-plus-command prompt. `cmd-choose-tree.c:74`, `window-customize.c:499`, `window-customize.c:2387`, `window-customize.c:2515`. |
| String via append | Control mode parses each nonempty LF-delimited command line. Menu selection parses the prepared formatted command when no selection callback takes over (including user `display-menu` items). Mode-tree selection applies template substitution then parses for `choose-client`, `choose-buffer` and `choose-tree`, including the tree's entered command. `switch-mode` does similarly for its selected session/window. These append callers pass NULL parse input, even when they provide a queue target through `state`. `control.c:696`, `cmd-display-menu.c:509`, `menu.c:131`, `menu.c:508`, `mode-tree.c:1820`, `window-client.c:567`, `window-buffer.c:480`, `window-tree.c:1258`, `window-tree.c:1556`, `cmd-choose-tree.c:137`, `window-switch.c:431`. |
| String via insert | The helper is declared and implemented, with no caller in the pinned tree. `tmux.h:3183`, `cmd-parse.y:985`. |

## DERIVED examples

Every row is **DERIVED** from the cited source. `S` means the string entry with null input, `F` means a file named `f` with cursor 1 and default flags, and `A` means argv with null input. In source columns `\n` denotes a physical LF, while backslashes in argv vectors are written as JSON strings. `[]` means a successful empty list. Other successful outputs use the canonical list printer, with ` ; ` for same group and ` ;; ` for a group break. Error outputs are returned text, before any caller display transformation. Each row uses a fresh fixture, no variable `GS_TEST` or `GS_OTHER` initially, the pinned command table, and no configured aliases unless shown. Relevant command descriptors are `cmd-display-message.c:38`, `cmd-bind-key.c:35` and `cmd-select-pane.c:32`. Printer and entry conventions come from `cmd.c:685`, `cmd-parse.y:940`, `cmd-parse.y:966`, `cmd-parse.y:1064` and `cfg.c:116`.

| Entry and input | DERIVED result and any observable effects | Rule source |
| --- | --- | --- |
| S `""` (zero bytes) | `[]` | `cmd-parse.y:1047` |
| F `# only a comment\n\n` | `[]` | `cmd-parse.y:155`, `cmd-parse.y:1323` |
| S `; display-message a` | `syntax error` | `cmd-parse.y:155`, `cmd-parse.y:396` |
| F `display a ;; display b ;\ndisplay c` | `display-message a ; display-message b ;; display-message c` | `cmd-parse.y:396`, `cmd-parse.y:904`, `cmd.c:469` |
| S `display a\ndisplay b` | `display-message a ; display-message b` | `cmd-parse.y:966` |
| F `display a # trailing\ndisplay b` | `display-message a ; display-message b`. Both command source lines are 2. | `cmd-parse.y:458`, `cmd-parse.y:915`, `cmd-parse.y:1323` |
| S `GS_TEST=a ;` | `[]`. Write normal `GS_TEST=a`. | `cmd-parse.y:224`, `cmd-parse.y:396` |
| S `display a ; GS_TEST=b` | `[]`. Write normal `GS_TEST=b`. | `cmd-parse.y:224`, `cmd-parse.y:417` |
| S `display a ; GS_TEST=b ; display $GS_TEST` | `display-message b`. Write normal `GS_TEST=b`. | `cmd-parse.y:224`, `cmd-parse.y:417`, `cmd-parse.y:1584` |
| S `GS_TEST=a=b display $GS_TEST` | `display-message a=b`. Write normal `GS_TEST=a=b` (value is `a=b`). | `cmd-parse.y:224`, `cmd-parse.y:458`, `cmd-parse.y:1584`, `environ.c:153` |
| S `display GS_TEST=b` | `display-message GS_TEST=b`. No environment write. | `cmd-parse.y:574` |
| S `GS_TEST=a GS_OTHER=b` | `syntax error`. First write remains, second does not occur. | `cmd-parse.y:224`, `cmd-parse.y:436` |
| S `%hidden GS_TEST=z\ndisplay $GS_TEST` | `display-message z`. Write hidden `GS_TEST=z`. | `cmd-parse.y:246`, `cmd-parse.y:1584` |
| S `%hidden GS_TEST=z ; display a` | `syntax error`. The hidden write already occurred. | `cmd-parse.y:155`, `cmd-parse.y:246` |
| S `bind x { %hidden GS_TEST=z } ; display $GS_TEST` | `bind-key x {  } ; display-message z`. The variable is hidden. | `cmd-parse.y:246`, `cmd-parse.y:580`, `cmd-parse.y:587`, `arguments.c:531` |
| S `bind x { bind y { display a ; display b } }` | `bind-key x { bind-key y { display-message a ; display-message b } }` | `cmd-parse.y:580`, `cmd-parse.y:845` |
| F `bind x {\ndisplay a\ndisplay b\n}` | `bind-key x { display-message a ;; display-message b }`. Inner source lines 2 and 3, outer source line 3 despite raw line 4. | `cmd-parse.y:458`, `cmd-parse.y:845`, `cmd-parse.y:904` |
| F `display {\ndisplay a\n}` | `f:2: command display-message: argument 1 must be "string"`. Nested build moved the cursor from raw line 3 to 2. | `cmd-parse.y:845`, `cmd-parse.y:861`, `arguments.c:304` |
| F `bind x {\ndisplay a\n` | `f:3: syntax error` at the synthetic LF/EOF cursor. | `cmd-parse.y:587`, `cmd-parse.y:1140`, `cmd-parse.y:1269` |
| S `%if 00 display yes %else display no %endif` | `display-message yes` | `cmd-parse.y:485`, `format.c:4893` |
| S `%if "#(echo 1)" display yes %else display no %endif` | `display-message no` | `cmd-parse.y:197`, `cmd-parse.y:485`, `format.c:6773` |
| S `display a ; %if 0 zz_noncommand %endif ; display b` | `display-message a ; display-message b`. The discarded name is never looked up. | `cmd-parse.y:411`, `cmd-parse.y:476` |
| S `display a ; %if 1\ndisplay b\n%endif` | `syntax error`. The list slot requires an inline conditional. | `cmd-parse.y:411`, `cmd-parse.y:476` |
| F `%if 0\n; display bad\n%endif` | `f:2: syntax error` even though the test is false. | `cmd-parse.y:317`, `cmd-parse.y:396` |
| F `%if 1\n%endif` | `f:2: syntax error`. An empty branch needs an empty LF-terminated statement. | `cmd-parse.y:144`, `cmd-parse.y:317` |
| F `%if 1\n\n%endif` | `[]` | `cmd-parse.y:144`, `cmd-parse.y:317` |
| S `%if 1 %endif` | `syntax error`. An inline body needs a command-list production. | `cmd-parse.y:476` |
| S `%if 1 display a %endif; display b` | `syntax error`. The directive word includes the semicolon. | `cmd-parse.y:1244`, `cmd-parse.y:1344` |
| S `%if 1 GS_TEST=won %else display fallback %endif` | `[]`. The true empty branch wins and writes `GS_TEST=won`. | `cmd-parse.y:224`, `cmd-parse.y:396`, `cmd-parse.y:485` |
| S `%if 1 display winner %elif 1 GS_TEST=leak %endif ; display $GS_TEST` | `display-message winner ; display-message leak`. The unselected ELIF writes. | `cmd-parse.y:224`, `cmd-parse.y:294`, `cmd-parse.y:495` |
| F `%if 0\ndisplay if\n%elif 1\ndisplay first\n%elif 0\ndisplay last\n%else\n%hidden GS_TEST=leak\n%endif\ndisplay $GS_TEST` | `display-message first ;; display-message leak`. ELSE writes hidden even though an ELIF won. | `cmd-parse.y:246`, `cmd-parse.y:282`, `cmd-parse.y:350` |
| S `%if 0 %if 1 GS_TEST=bad %endif %else display $GS_TEST %endif` | `display-message ''`. The false ancestor suppresses the nested write. | `cmd-parse.y:224`, `cmd-parse.y:485`, `cmd-parse.y:1584` |
| S `bind x {%if 0\ndisplay a\n%else\ndisplay b\n%endif }` | `bind-key x { display-message b }` | `cmd-parse.y:326`, `cmd-parse.y:587`, `cmd-parse.y:1316` |
| F with PARSEONLY, `GS_TEST=x display $GS_TEST` | `display-message ''`. No write. | `cmd-parse.y:241`, `cmd-parse.y:1584` |
| F with PARSEONLY, `%if 0\nGS_TEST=` plus 16377 `x` bytes plus `\n%endif` | `f:2: environment variable is too long`. Payload is 16385 bytes despite disabled writes and a false scope. | `cmd-parse.y:40`, `cmd-parse.y:237` |
| F `display a\ndisplay b\nzz_noncommand\nGS_TEST=after` | `f:3: unknown command: zz_noncommand`. No commands returned. Normal write `GS_TEST=after` occurred before the build. | `cmd-parse.y:224`, `cmd-parse.y:917`, `cmd-parse.y:954`, `cmd.c:488` |
| F `GS_TEST=before\ndisplay b\n%bad\nGS_OTHER=after` | `f:3: syntax error`. Only the first write occurred. | `cmd-parse.y:685`, `cmd-parse.y:1344` |
| F `display a\ndisplay b\ndisplay \400` | `f:3: invalid octal escape` | `cmd-parse.y:1140`, `cmd-parse.y:1451` |
| F `display \u00xz` | `f:1: invalid \u argument` | `cmd-parse.y:1514` |
| S `display -?` | `usage: display-message [-aCIjlNpv] [-c target-client] [-d delay] [-F format] [-t target-pane] [message]` | `arguments.c:231`, `cmd.c:528`, `cmd-display-message.c:42`, `tmux.h:2506` |
| S `display -Q` | `command display-message: unknown flag -Q` | `arguments.c:238`, `cmd.c:533` |
| S `display -!` | `command display-message: invalid flag -!` | `arguments.c:233`, `cmd.c:533` |
| S `display -F` | `command display-message: -F expects an argument` | `arguments.c:172`, `cmd-display-message.c:42` |
| S `display -F {}` | `command display-message: -F argument must be a string` | `arguments.c:161`, `cmd-display-message.c:42` |
| S `display -- -p` | `display-message -p` where `-p` is positional. Canonical print does not preserve the input terminator here. | `arguments.c:221`, `arguments.c:597` |
| S `display -vp -t%1 -F fmt` | `display-message -pv -F fmt -t "%1"`. | `arguments.c:147`, `arguments.c:548`, `arguments.c:606` |
| S `bind` | `command bind-key: too few arguments (need at least 1)` | `arguments.c:331`, `cmd-bind-key.c:35` |
| S `display a b` | `command display-message: too many arguments (need at most 1)` | `arguments.c:338`, `cmd-display-message.c:42` |
| S `list` | `ambiguous command: list, could be: list-buffers, list-clients, list-commands, list-keys, list-panes, list-sessions, list-windows` | `cmd.c:155`, `cmd.c:494` |
| S `zz_alias extra` with `zz_alias=display first ; display` | `display-message first ; display-message extra` | `cmd.c:429`, `cmd-parse.y:801` |
| F `zz_alias extra\ndisplay outside` with RHS `display first\ndisplay` | `display-message first ; display-message extra ;; display-message outside`. Command source lines are 1, 2, 2. | `cmd-parse.y:793`, `cmd-parse.y:923`, `cmd.c:618` |
| S `zz_alias surplus` with `zz_alias=GS_TEST=written` | `[]`. Write normal `GS_TEST=written` and drop suffix. | `cmd-parse.y:224`, `cmd-parse.y:793`, `cmd-parse.y:801` |
| S `zz_alias` with `zz_alias=bind x { zz_inner }` and `zz_inner=display ok` | `unknown command: zz_inner`. Alias guard also covers the nested block. | `cmd-parse.y:815`, `cmd-parse.y:845`, `cmd.c:488` |
| S `display arg` with `display=bind x` | `bind-key x arg`. Option alias shadows built-in `display`. | `cmd-parse.y:788`, `cmd-parse.y:812`, `cmd-bind-key.c:35` |
| S `zz_alias\nGS_TEST=late` with `zz_alias=display $GS_TEST` | `display-message late`. Alias lexing starts at build time after the original grammar write. | `cmd-parse.y:224`, `cmd-parse.y:793`, `cmd-parse.y:1053`, `cmd-parse.y:1584` |
| F `display a\nzz_alias` with RHS `display ok\n;` | `f:3: syntax error`. Alias parsing starts at caller line 2, advances to 3, and returns no outer commands. | `cmd-parse.y:793`, `cmd-parse.y:915`, `cmd-parse.y:1269` |
| A `[";","display","a;",";","display","b"]` | `display-message a ; display-message b`. Empty vectors are successful empty results. | `cmd-parse.y:776`, `cmd-parse.y:1095` |
| A with NOALIAS, `[";","display","a"]` | `no command` | `cmd-parse.y:776`, `cmd-parse.y:1122`, `cmd.c:520` |
| A `["display","x;y"]` | `display-message "x;y"`. Joined as S, `display x;y` instead fails with `unknown command: y`. | `cmd-parse.y:1095`, `cmd-parse.y:1677`, `cmd.c:488` |
| A `["display","x;;","display","b"]` | `display-message "x;" ; display-message b`. Only the last semicolon in the word splits. | `cmd-parse.y:1095` |
| A `["display","\\;"]` | `display-message \;`, one positional consisting of semicolon. | `cmd-parse.y:1100`, `arguments.c:622` |
| A `["display","\\\\;"]` | One display command with positional bytes backslash then semicolon. Two original backslashes still escape the terminal semicolon by the immediate-predecessor test. | `cmd-parse.y:1100` |
| A `["display",""]` | `display-message ''`. Joining as S supplies no positional. | `cmd-parse.y:1107`, `arguments.c:613` |
| A `["GS_TEST=a","display","$GS_TEST"]` | `unknown command: GS_TEST=a` and no write. Joining as S gives `display-message a` and writes the variable. | `cmd-parse.y:224`, `cmd-parse.y:1095`, `cmd.c:488` |
| A `["display","{}"]` | `display-message "{}"`. Joining as S gives `command display-message: argument 1 must be "string"`. | `cmd-parse.y:580`, `cmd-parse.y:1095`, `arguments.c:304` |
| Typed A `[block([display-message a]), "ignored"]` | `[]`. With NOALIAS, `no command`. With ordinary argv, brace text cannot produce this value. | `cmd-parse.y:776`, `cmd-parse.y:1114`, `cmd.c:520` |
| F with VERBOSE and item, `bind x {\ndisplay a\n}\nzz_noncommand` | `f:4: unknown command: zz_noncommand`. Earlier print payloads in order are `f:2: display-message a` and `f:2: bind-key x { display-message a }`. No commands returned. | `cmd-parse.y:613`, `cmd-parse.y:845`, `cmd-parse.y:904` |
| Direct buffer, line 7, VERBOSE with item and no filename, `display a\ndisplay b` | `display-message a ;; display-message b`. Print payloads `7: display-message a` and `8: display-message b`. | `cmd-parse.y:613`, `cmd-parse.y:904`, `cmd-parse.y:1033` |
| S with the default alias option, `info` | `show-messages -JT`. | `options-table.c:322`, `cmd-show-messages.c:37`, `cmd-parse.y:788` |
| F `zz_noncommand # trailing\ndisplay later` | `f:2: unknown command: zz_noncommand`. The comment's LF advanced the cursor before the line-1 command reduced. | `cmd-parse.y:444`, `cmd-parse.y:1323`, `cmd.c:488` |
| F `GS_TEST=` followed by 16376 `x` bytes | `[]`. Write a normal variable. The 16384-byte payload fits. | `cmd-parse.y:40`, `cmd-parse.y:237` |

## Proposed Lean 4 interface

Use core types for lexer cursor steps, the retained grammar tree and the executable list. Preserve bytes to represent lexical lengths, quoting and C-string truncation. Use 32-bit unsigned line and group fields for the pinned build. The raw command permits an empty vector because argv produces those. Executable commands have resolved entries and typed arguments. `cmd-parse.y:40`, `cmd-parse.y:47`, `cmd-parse.y:436`, `cmd-parse.y:966`, `cmd-parse.y:1095`, `cmd.c:219`, `arguments.c:35`.

```lean
abbrev CmdBytes := ByteArray

structure ParseFlags where
  quiet : Bool := false
  parseOnly : Bool := false
  noAlias : Bool := false
  verbose : Bool := false
  oneGroup : Bool := false

structure FlagUse where
  flag : UInt8
  count : Nat
  optionalValueOmitted : Bool
  values : List CmdBytes

mutual
  inductive BuiltArg (Entry : Type) where
    | text (bytes : CmdBytes)
    | block (listGroup : UInt32) (commands : List (BuiltCommand Entry))

  inductive BuiltCommand (Entry : Type) where
    | mk (entry : Entry) (file : Option CmdBytes) (line group : UInt32)
        (parseFlags : ParseFlags) (flags : List FlagUse)
        (positionals : List (BuiltArg Entry))
end

structure BuiltList (Entry : Type) where
  group : UInt32
  commands : List (BuiltCommand Entry)

inductive RawArg (Entry : Type) where
  | text (bytes : CmdBytes)
  | block (commands : List (UInt32 × List (RawArg Entry)))
  | prebuilt (commands : BuiltList Entry)

abbrev RawCommand (Entry : Type) := UInt32 × List (RawArg Entry)
abbrev RawCommands (Entry : Type) := List (RawCommand Entry)

inductive ArgvValue (Entry : Type) where
  | text (bytes : CmdBytes)
  | prebuilt (commands : BuiltList Entry)

structure ParseError where
  file : Option CmdBytes
  line : UInt32
  cause : CmdBytes

abbrev ParseResult (Entry : Type) := Except ParseError (BuiltList Entry)
```

The shared state carries flags, filename, mutable line, target inputs, the tmux global environment, the next group number and the print/log trace. Keep local lexer and scope state per text parse. An `ExceptT ParseError (StateM Runtime)` shape retains state on errors and supports propagating the same diagnostic through nested calls. Render it once using `cmd_parse_get_error` semantics. The typed argv interface represents the two accepted variants. A model exposing invalid C vector values can represent their fatal exit separately. `tmux.h:2011`, `cmd-parse.y:71`, `cmd-parse.y:224`, `cmd-parse.y:600`, `cmd-parse.y:721`, `cmd-parse.y:918`, `cmd-parse.y:1121`, `cmd.c:233`.

| Function boundary | Inputs and behavior |
| --- | --- |
| `nextToken` | Inject the lexer with a fresh-state initializer for stream/buffer text and a step taking the current line and environment. Each reply supplies the token and payload, updated lexer state and line, and any explicit lexical diagnostic. Fetch lazily with one cached lookahead. On-demand lexing and reduction scheduling preserve environment writes and line numbers. `cmd-parse.y:117`, `cmd-parse.y:224`, `cmd-parse.y:436`, `cmd-parse.y:694`, `cmd-parse.y:1262`. |
| `parseTokens` | Implement the productions and actions, returning `RawCommands` or failure. Keep the current and saved branch bits. Give the retain test and environment write test separate actions. Inject target validity/fallback and a format expander carrying client/item/target and no-jobs mode. Invoke these during reduction and commit enabled environment writes immediately. Use yacc-equivalent lookahead and reduction scheduling on invalid input too. `cmd-parse.y:134`, `cmd-parse.y:197`, `cmd-parse.y:224`, `cmd-parse.y:268`, `cmd-parse.y:396`. |
| `splitArguments` | Convert typed argv to raw commands with the terminal-semicolon transform, stamping one supplied line. This entry requires no lexer state. `cmd-parse.y:1064`. |
| `buildCommand` | Inject the ordered configured alias values and command table, including canonical name, optional built-in alias, usage, flag template, positional bounds and a positional-type callback. The callback takes parsed flags and preceding positionals plus the index. Factor `lookupAlias`, `findEntry` and `parseEntryArgs` so descriptor data is independent. Use the same lexer interface for the alias RHS and disable aliases during the replacement build. A no-alias structural builder over raw blocks and an alias-enabled builder using it on expanded trees provide a termination argument without an arbitrary alias-depth cutoff. `cmd-parse.y:767`, `cmd-parse.y:822`, `cmd.c:429`, `cmd.c:462`, `cmd.c:512`, `arguments.c:280`. |
| `buildCommands` | Group consecutive commands by stored raw line or `oneGroup`, with shared line and group-allocation effects. Use `renderCommandList` and the live cursor for verbose output. Inject byte/locale escaping if modeling exact output across different platform builds. `cmd-parse.y:613`, `cmd-parse.y:878`, `cmd.c:596`, `cmd.c:685`, `arguments.c:606`. |
| `fromFile`, `fromBuffer`, `fromString`, `fromArguments` | Compose the relevant reader or splitter and builder. String adds `oneGroup` before using the buffer entry. Buffer short-circuits zero byte length. Queue wrappers use the result to generate queue effects after parsing. `cmd-parse.y:940`, `cmd-parse.y:966`, `cmd-parse.y:985`, `cmd-parse.y:1009`, `cmd-parse.y:1033`, `cmd-parse.y:1064`. |
