# Observing tmux 3.8 Command Parsing from Outside

All source citations refer to the pinned tmux 3.8 tree (`7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53`) cited as `file:line`. All live experiments were run on the cloud box against `/usr/local/bin/tmux` (`tmux 3.8`) using private sockets (`-L`/`-S`, `-f /dev/null`) and stopped afterwards.

## 1. Parser Entry Points and Canonical Printing in tmux 3.8

Every command parse in tmux 3.8 enters through one of four functions in `cmd-parse.y`:

| Entry point | Source | Reader / flags | Callers |
| --- | --- | --- | --- |
| `cmd_parse_from_file` | `cmd-parse.y:941-964` | `getc(ps->f)` (unsigned `0..255` or `EOF`), `CMD_PARSE_ONEGROUP` off | `cfg.c:123` (`load_cfg`, only from `start_cfg` for `-f`) |
| `cmd_parse_from_buffer` | `cmd-parse.y:1034-1062` | `ps->buf[ps->off++]` (signed `char`!), `CMD_PARSE_ONEGROUP` off | `cfg.c:176` (`load_cfg_from_buffer`, only from `cmd-source-file.c:134`) |
| `cmd_parse_from_string` | `cmd-parse.y:967-983` | Sets `CMD_PARSE_ONEGROUP`, delegates to `cmd_parse_from_buffer(s, strlen(s), pi)` | `options.c:341,577,1344`; `cmd-bind-key.c:92`; `arguments.c:846`; `hooks.c:90,98`; `control.c:719`; `key-bindings.c:740`; `menu.c:532`; `mode-tree.c:1830`; `window-switch.c:472`; `window-customize.c:508,2401,2543` |
| `cmd_parse_from_arguments` | `cmd-parse.y:1065-1137` | No `yylex`/`yyparse`; splits `args_value[]` on trailing unescaped `;` (`cmd-parse.y:1100-1106`), calls `cmd_parse_build_commands` | `client.c:263` (discards result); `server-client.c:2873` (executes); `cmd-bind-key.c:94` (stores without executing) |

Canonical printing goes through `cmd_list_print` (`cmd.c:685-720`) -> `cmd_print` (`cmd.c:580-592`) -> `args_print` (`arguments.c:548-602`) -> `args_escape` (`arguments.c:606-649`):

- `cmd_list_print(cmdlist, 0)`: joins same-group commands with ` ; ` and different-group commands with ` ;; `.
- `cmd_list_print(cmdlist, CMD_LIST_PRINT_ESCAPED|CMD_LIST_PRINT_NO_GROUPS)` (used by `list-keys`, `cmd-list-keys.c:160-161`): joins all commands with ` \; ` and suppresses group boundaries.
- `args_print` emits boolean flags sorted in ASCII order (`-JT`), then valued flags sorted in ASCII order (`-D 5 -L --`, appending `--` only if the last valued flag has `ARGS_ENTRY_OPTIONAL_VALUE`, `arguments.c:594-595`), then positional arguments (`{ ... }` for `ARGS_COMMANDS`, `args_escape` for `ARGS_STRING`). It does **not** emit `--` before a positional argument starting with `-` (e.g. `display-message -- -p` prints as `display-message -p`).
- `args_escape` wraps empty strings as `''`, single special chars (other than space) as `\c` (including `\;` and `\~`, `arguments.c:622-627`), double-quotes strings containing any of `" #';${}%"`, single-quotes strings containing `"` (and not the former), and escapes control/non-UTF-8 bytes via `utf8_stravis(..., VIS_OCTAL|VIS_CSTYLE|VIS_TAB|VIS_NL)` (`arguments.c:629-632`).
- **UTF-8 client flag**: Unless `CLIENT_UTF8` is set (via `-u`, `$TMUX`, or a UTF-8 `LC_ALL`/`LC_CTYPE`/`LANG`, `tmux.c:478-480,509-522`), both `server_client_print` (`server-client.c:3244-3250`) and `cmdq_error` (`cmd-queue.c:870-874`) pass output through `utf8_sanitize` (`utf8.c:855-886`), replacing non-ASCII UTF-8 characters with `_` (e.g. `café` -> `caf_`). Always pass `-u`.

Error strings across the parser (`cmd-parse.y`, `cmd.c`, `arguments.c`), formatted by `cmd_parse_get_error` (`cmd-parse.y:601-610`) with `%s:%u: %s` iff `pi->file != NULL`:

- Lex/grammar (`yyerror`, `cmd-parse.y:1140-1156`): `syntax error`, `invalid octal escape`, `invalid \u argument`, `invalid \U argument`, `invalid environment variable`, `environment variable is too long`, `user name is too long`.
- Command lookup (`cmd_find`, `cmd.c:488-507`): `unknown command: <name>`, `ambiguous command: <name>, could be: <c1>, <c2>, ...`.
- Argument parse (`cmd_parse`, `cmd.c:520-537`; `args_parse`, `arguments.c:166-344`): `no command`, `usage: <cmd> <usage>` (for `-?`, `arguments.c:231-232`), `command <cmd>: invalid flag -<c>`, `command <cmd>: unknown flag -<c>`, `command <cmd>: -<c> expects an argument`, `command <cmd>: -<c> argument must be a string`, `command <cmd>: argument <n> must be "string"`, `command <cmd>: argument <n> must be { commands }`, `command <cmd>: too few arguments (need at least <n>)`, `command <cmd>: too many arguments (need at most <n>)`.

---

## 2. Catalogue of Candidate Observation Channels

### 2.1 `set-option -s default-client-command` + `show-options -sv` (found in source — recommended for strings)

- **Exact invocation**:
  ```sh
  tmux -u -N -S "$SOCK" -f /dev/null set-option -s default-client-command "<escaped-text>"
  tmux -u -N -S "$SOCK" -f /dev/null show-options -sv default-client-command
  ```
  (Escape a trailing `;` in `<text>` as `\;` so the outer `cmd_parse_from_arguments` passes `<text>` verbatim.)
- **Parser**: `cmd_parse_from_string(value, NULL)` via `cmd-set-option.c:351` -> `options.c:1344` (`default-client-command` has type `OPTIONS_TABLE_COMMAND`, scope `OPTIONS_TABLE_SERVER`, `options-table.c:370-375`). Does not execute the stored command unless a client later connects with `argc == 0`.
- **Valid output**: `show-options -sv default-client-command` calls `options_value_to_string` (`options.c:193-194`) -> `cmd_list_print(ov->cmdlist, 0)` to stdout (followed by `\n`; empty command list prints `\n`). Clean single line; no `file:line:` prefix; ` ; ` between commands (distinguishing `send-keys \; list-sessions` from `send-keys ; list-sessions`).
- **Error output**: `cmdq_error(item, "%s", cause)` (`cmd-set-option.c:355`) prints exact `pr->error` (no `file:line:` prefix because `pi == NULL`) to **stderr** with exit code `1` and empty stdout.
- **Aliases**: Both built-in `.alias` (`ls` -> `list-sessions`) and `command-alias` (`splitp -h` -> `split-window -h`, `info` -> `show-messages -JT`) are expanded cleanly and printed once.
- **`%if`**: Evaluated (`cmd-parse.y:197-219`, `FORMAT_NOJOBS`, `pi->c == NULL`, empty `fs`).
- **Assignments & `%hidden`**: Executed (`CMD_PARSE_PARSEONLY` is **not** set, `cmd-parse.y:241,263`), so `FOO=hello\ndisplay-message -p $FOO` expands to `display-message -p hello` and `%hidden SECRET=42\ndisplay-message -p $SECRET` expands to `display-message -p 42`. Assignments themselves do not appear in `cmdlist`, and they **mutate `global_environ`** even if a later line errors (`FOO=1\n%endif` still sets `FOO=1`). A harness reusing a server must detect and reset `global_environ` (e.g. via `show-environment -g`/`-gh` + restart or `set-environment -gu`).
- **Limits**:
  - Transported over CLI `MSG_COMMAND` (`client.c:374`, `compat/imsg.h:30`): max packed argv is `16384 - 16 - 4 = 16364` bytes, leaving `~16326` bytes for `<text>` (above `16326` fails with `failed to send command`, above `~16342` with `command too long` because `client.c:374` omits `IMSG_HEADER_SIZE`). Cannot reach `CMD_PARSE_MAX_ENVIRON_LEN` (`16384`, `cmd-parse.y:40`).
  - Cannot carry NUL (`\0`) bytes (CLI `execve` argv).
  - Byte `0xff` is sign-extended to `EOF` in `yylex_getc1` (`cmd-parse.y:1196`), acting as a token/input boundary.
  - Sets `CMD_PARSE_ONEGROUP` (`cmd-parse.y:981`), collapsing multi-line groups into `;` even inside `{ ... }`.
  - Stops at the first syntax or build error.

### 2.2 `set-hook -g <hook>[0]` + `show-options -gv <hook>[0]` (found in source)

- **Exact invocation**:
  ```sh
  tmux -u -N -S "$SOCK" -f /dev/null set-hook -g alert-bell[0] "<escaped-text>"
  tmux -u -N -S "$SOCK" -f /dev/null show-options -gv alert-bell[0]
  ```
  (Or `show-hooks -g -F '#{option_value}' alert-bell[0]`.)
- **Parser**: `cmd_parse_from_string(value, NULL)` via `cmd-set-option.c:374` -> `options.c:577` (built-in hooks are `OPTIONS_TABLE_COMMAND | OPTIONS_TABLE_IS_ARRAY`, `options-table.c:246-274`).
- **Behavior & limits**: Identical to `set-option -s default-client-command` in output (`options.c:194`, `cmd_list_print(..., 0)`), errors (stderr, exit 1), aliases, `%if`, assignments, and 16KB / no-NUL / `CMD_PARSE_ONEGROUP` limits. Note: passing an unindexed `set-hook -g alert-bell ""` skips `options_array_set` (`options.c:649-650`), so an explicit index `[0]` is required to handle empty inputs; `default-client-command` is simpler because it is a scalar server option.

### 2.3 `source-file -n -v FILE` (and `source-file -n -v -` on stdin)

- **Exact invocation**:
  ```sh
  tmux -u -N -S "$SOCK" -f /dev/null source-file -n -v FILE
  tmux -u -N -S "$SOCK" -f /dev/null source-file -n -v - < FILE
  ```
- **Parser**: `cmd-source-file.c:134` -> `load_cfg_from_buffer` (`cfg.c:176`) -> `cmd_parse_from_buffer(bdata, bsize, &pi)` (`cmd-parse.y:1034`) with `pi.flags = CMD_PARSE_PARSEONLY | CMD_PARSE_VERBOSE` (`cmd-source-file.c:211-216`), `pi.file = path` (or `"-"`), `pi.line = 1`, `CMD_PARSE_ONEGROUP` **off**. (Note: `source-file` never calls `cmd_parse_from_file`!)
- **Valid output**: For each line that yields commands, `cmd_parse_print_commands` (`cmd-parse.y:613-625`) prints `<file>:<line>: <cmd_list_print(current, 0)>` to stdout (`cmdq_print`). Empty/comment/skipped-`%if` lines print nothing. Continuation lines and multiline quotes report the **ending** line number (`cmd-parse.y:441,450,464`). Multi-line `{ ... }` preserves `;;` between lines.
  - **Severe verbosity quirks**:
    1. `cmd_parse_expand_alias` (`cmd-parse.y:816`) recurses into `cmd_parse_build_commands(cmds, pi, pr)` without clearing `CMD_PARSE_VERBOSE`, so every `command-alias` prints **twice** (e.g. `splitp -h` prints `-:1: split-window -h\n-:1: split-window -h\n`).
    2. `cmd_parse_build_command` (`cmd-parse.y:846`) recurses into `cmd_parse_build_commands(arg->commands, pi, pr)` without clearing `CMD_PARSE_VERBOSE`, so every `{ ... }` argument prints its inner commands as **separate lines before** the enclosing command (e.g. `if-shell -F 1 { splitp -h }` prints 3 lines!). This happens **even when the outer command subsequently fails** (`display-message { list-sessions }` prints `-:1: list-sessions\n-:1: command display-message: argument 1 must be "string"\n`).
- **Error output**: `load_cfg_from_buffer` calls `cfg_add_cause("%s", pr->error)` (`cfg.c:178`), sets `c->retval = 1` (`cmd-source-file.c:107-110`, when detached), and `cmd_source_file_complete_cb` calls `cfg_print_causes` (`cmd-source-file.c:91` -> `cfg.c:233`), which writes `<file>:<line>: <error>` to **stdout** (not stderr!). On build errors after an earlier valid line (e.g. `list-sessions\nbogus`), earlier valid lines were already printed to stdout before the error line (`cmd-parse.y:907`).
- **Aliases**: Expanded (built-in once; `command-alias` printed twice as above).
- **`%if`**: Evaluated (`FORMAT_NOJOBS`, with `pi.c = c`, `pi.fs = target`).
- **Assignments & `%hidden`**: Parsed and length-checked (`CMD_PARSE_MAX_ENVIRON_LEN = 16384`), but `CMD_PARSE_PARSEONLY` **suppresses `environ_put`** (`cmd-parse.y:241,263`). Thus assignments never show and `$VAR` later in the same file expands to `''` — diverging from real `source-file` execution!
- **Limits**:
  - **No 16KB size limit** (`file_read` streams over `MSG_READ_DATA` into an `evbuffer`; tested 100KB).
  - Carries NUL (`\0`) bytes into the buffer (lexer appends them to token buffer, then C string ops truncate the token at `\0`, so `a\0b` becomes `a`).
  - Byte `0xff` sign-extends to `EOF` in `yylex_getc1` (`cmd-parse.y:1196`): mid-token `a\xffb` splits into two tokens `a` and `b`; two `0xff` at token boundary (`\xff\xff...`) terminate parsing early!
  - Paths containing glob metacharacters (`*`, `?`, `[`) are glob-expanded (`cmd-source-file.c:239`); `-` (stdin) bypasses `glob` (`cmd-source-file.c:228`).
  - `-v` is silently disabled in control mode (`cmd-source-file.c:213`).
  - Stops at first error **within** a file (`cmd-parse.y:921`), but when given multiple files continues parsing later files and dumps all collected errors at the end (`cmd-source-file.c:141-143`).

### 2.4 `source-file -n FILE` (without `-v`)

- **Exact invocation**: `tmux -u -N -S "$SOCK" -f /dev/null source-file -n FILE` (or `-`).
- **Parser**: Same `cmd_parse_from_buffer` path (`cfg.c:176`) with `CMD_PARSE_PARSEONLY` only.
- **Valid / Error output**: Prints **nothing** on valid input (exit 0); prints `<file>:<line>: <error>` to **stdout** on error (exit 1), without the stdout pollution from earlier lines. Cannot observe what valid input parsed into — only pass/fail and error messages. Same `CMD_PARSE_PARSEONLY` assignment suppression and `0xff`/NUL/size properties as `-n -v`.

### 2.5 Server Startup with `-f FILE`

- **Exact invocation**: `tmux -u -L <sock> -f FILE start-server` (or with `-C`).
- **Parser**: **Only** caller of `cmd_parse_from_file` (`cfg.c:90,123` -> `cmd-parse.y:941`). Uses `getc(ps->f)` so `0xff` is read as `255 != EOF` (verified: `set-option -s @ff a\xffb` sets `@ff` to `a\xffb`, unlike `source-file`).
- **Why it does not work as a parse-only channel**: `start_cfg` (`cfg.c:65-93`) never sets `CMD_PARSE_PARSEONLY` or `CMD_PARSE_VERBOSE`. Valid files **execute** all commands immediately (verified: `@ran` was set) and print nothing. On parse error, `start-server` exits `0` with empty stdout/stderr while `cfg_causes` stays queued (`cfg.c:269`) until a client attaches, `-C` is used (`%config-error <file>:<line>: <error>`), or a subsequent `source-file` drains `cfg_print_causes`.

### 2.6 `bind-key` + `list-keys` (recommended for argv; also supports 1-arg string)

- **Exact invocation (argv mode)**:
  ```sh
  tmux -u -N -S "$SOCK" -f /dev/null bind-key -T tbl -- F12 <escaped-argv...>
  tmux -u -N -S "$SOCK" -f /dev/null list-keys -T tbl -F '#{key_command}' F12
  ```
  - Every element of `argv` ending in `;` must have `\` inserted before its final `;` so outer `cmd_parse_from_arguments` passes it through literally.
  - **1-element argv trap**: `cmd-bind-key.c:91-96` calls `cmd_parse_from_string` when `count == 2` (`len(argv) == 1`) and `cmd_parse_from_arguments` only when `count > 2` (`len(argv) >= 2`). To force `cmd_parse_from_arguments` for `len(argv) == 1`, append a second argument `\;` (delivering `";"` to inner `bind-key`); for `len(argv) == 0`, pass `\; \;`. Because `cmd_parse_expand_alias` (`cmd-parse.y:780-785`) turns any trailing empty command into an empty `cmdlist`, `[A, ";"]` produces the exact same result as `[A]` for every `A` (verified against direct CLI `server-client.c:2873` on `""`, `";"`, `"list-sessions;"`, `"display-message hi"`, `"bogus"`).
- **Exact invocation (1-arg string mode)**: `bind-key -T tbl -- F12 <escaped-str>` (`count == 2`) calls `cmd_parse_from_string` (`cmd-bind-key.c:92`), same as `set-option` except with `list-keys`'s lossy readback below.
- **Parser**: `cmd_parse_from_arguments(args_values(args) + 1, count - 1, NULL)` (`cmd-bind-key.c:94`) for `count > 2` — the **only** non-executing caller of `cmd_parse_from_arguments` in tmux 3.8.
- **Valid output**: `list-keys -T tbl -F '#{key_command}' F12` (`cmd-list-keys.c:160-162`) prints `cmd_list_print(bd->cmdlist, CMD_LIST_PRINT_ESCAPED|CMD_LIST_PRINT_NO_GROUPS)`.
  - **Escaping collision**: `CMD_LIST_PRINT_ESCAPED` prints command separators as ` \; `, which is **byte-for-byte identical** to a literal `";"` argument printed by `args_escape(";")` (`arguments.c:622-627`). Verified: `["send-keys", "\\;", "list-sessions"]` (1 command) and `["send-keys", ";", "list-sessions"]` (2 commands) both print `send-keys \; list-sessions`.
  - **Empty output suppression**: When `bd->cmdlist` is empty (`[";"]`), `cmd-list-keys.c:247` skips `cmdq_print`, outputting 0 bytes (exit 0).
  - **Auto-start hazard**: `list-keys` has `CMD_STARTSERVER` (`cmd-list-keys.c:51`); pass `-N` so a probe never silently starts a new server if the server crashed.
- **Error output**: `cmdq_error(item, "%s", pr->error)` (`cmd-bind-key.c:99`) to **stderr**, exit `1`, no `file:line:` prefix (`pi == NULL`).
- **Aliases / `%if` / assignments (in argv mode)**: Both `.alias` and `command-alias` (including multi-command aliases) **are** expanded (`cmd-parse.y:1134` -> `cmd_parse_build_commands` -> `cmd_parse_expand_alias`). `%if`, comments, quotes, braces, and assignments are **not** lexed or evaluated (`cmd_parse_from_arguments` bypasses `yyparse`/`yylex`).
- **Limits**:
  - `cmd_unpack_argv` caps total `argc <= 1000` (`cmd.c:310`); `bind-key -T tbl -- F12` consumes 5 slots, leaving **995** argv elements (verified: 995 ok, 996 -> `command too long`).
  - `MAX_IMSGSIZE` = 16384 (`client.c:374`, `compat/imsg.h:30`); ~16340 bytes total across packed argv.
  - Cannot carry NUL (`\0`); **can** carry `0xff` cleanly (verified: `display-message a\377b`).
  - Stops at the first build error.

### 2.7 `command-prompt` Templates (does NOT work)

- **Code & behavior**: `cmd-command-prompt.c:49` has `CMD_CLIENT_TFLAG` without `CMD_CLIENT_CANFAIL`, failing with `no current client` unless a client is attached. Even with an attached PTY client, `cmd_command_prompt_exec` calls `args_make_commands_prepare` (`cmd-command-prompt.c:110`), which stores the raw string without parsing it and extracts the prompt label by splitting on `" ,"` (`arguments.c:885`: `command-prompt -b bogus` exits `0` and displays `(bogus)` without error). Parsing only occurs on prompt submission in `cmd_command_prompt_callback` (`cmd-command-prompt.c:238`), which immediately queues the commands for execution.

### 2.8 `confirm-before` Templates (does NOT work; crashes server on empty cmdlist)

- **Code & behavior**: `cmd-confirm-before.c:48` requires an attached client (`no current client` otherwise). Line 78 calls `args_make_commands_now(self, item, 0, 1)` (`expand = 1`), which **format-expands** the string before `cmd_parse_from_string` (`arguments.c:799,846`) — corrupting any input with `#{...}` (verified: `confirm-before -b "#{?1,ls,bogus}"` expanded to `bogus` and failed). On valid non-empty input it only displays `Confirm '<first-cmd-name>'? (y/n) ` in the attached client's status line (no flags, no arguments, no later commands).
- **Server exit input**: With an attached client, `confirm-before -b ""` made the tmux server exit (`server exited unexpectedly`; see `cmd-confirm-before.c:106`).

### 2.9 `if-shell -F` (does NOT work alone; hacky with `show-messages`)

- **Code & behavior**: In `cmd-if-shell.c:87-103`, `if-shell -F 0 <str>` (2 args) returns immediately without calling `args_make_commands_now` — `<str>` is never parsed (verified: `if-shell -F 0 bogus` exits `0` silently). `if-shell -F 1 <str>` parses `<str>` via `cmd_parse_from_string` (`arguments.c:846`) and immediately executes it (`cmd-if-shell.c:99-101`).
- **Combined with `show-messages`**: Passing `if-shell -F 0 { <input> }` to a file/string parser (e.g. `control mode` or `source-file`) parses `{ <input> }` without executing it, and `cmdq_add_message` (`cmd-queue.c:544,586-587`) records `cmd_print` (`if-shell -F 0 { ... }`) in `message_log`, readable via `show-messages` (`cmd-show-messages.c:95-103`). This is strictly inferior to `set-option`: it cannot carry unmatched `}`, fails on top-level `%if` outside braces, and mixes with other server messages.

### 2.10 Verbose Server Logs (`tmux -v` / `tmux -vv`)

- **Exact invocation**: Start server with `tmux -u -v -S "$SOCK" -f /dev/null start-server \; set-option -s exit-empty off` (or `-vv`) and read `tmux-server-<pid>.log` in the server's cwd (`log.c:55-71`).
- **What is logged**:
  - At `-v` (`log_level >= 1`): `cmd_parse_log_commands` (`cmd-parse.y:734-765`, called at lines `813,895` — dumps raw unbuilt AST tokens `i:j: tok`), `cmd_parse_build_commands: <cmd_list_print(result, 0)>` (`cmd-parse.y:932-934`, preserving `;;` group splits!), and `key_bindings_add: 0x... = <cmd_list_print(bd->cmdlist, 0)>` (`key-bindings.c:261-263`).
  - At `-vv` (`log_level >= 2`): adds `cmdq_fire_command` (`cmd-queue.c:588-592`) and `tty_create_log()` (`server.c:205`).
  - Client-side pre-parse (`client.c:263`) runs before `proc_start("client")` (`client.c:275`) and is never logged.
- **Limits & drawbacks**:
  - Not itself parse-only: must still be paired with `source-file -n`, `bind-key`, or `set-option` to avoid execution.
  - `log_vwrite` (`log.c:111`) passes every line through `stravis(..., VIS_OCTAL|VIS_CSTYLE|VIS_TAB|VIS_NL)`, which **double-escapes backslashes** and encodes UTF-8 as octal (`café` -> `caf\303\251`), requiring `unvis` decoding.
  - Startup logs ~2 MB of default key bindings before the first test runs; empty command lists return early at `cmd-parse.y:890-894` without emitting `cmd_parse_build_commands:`.
  - **Only unique advantage**: paired with `bind-key`, `key_bindings_add:` logs `cmd_list_print(bd->cmdlist, 0)` (unescaped ` ; `), breaking `list-keys`'s ` \; ` vs `\;` ambiguity if needed.

### 2.11 Other Commands Checked in Source (all unsuitable)

- **Control mode (`tmux -C`)**: `control.c:708-725` reads one line at a time (`evbuffer_readln(..., EVBUFFER_EOL_LF)`, cannot test multiline inputs), calls `cmd_parse_and_append` (executes valid lines immediately), and prints `parse error: <err>` (`control.c:679`) on error.
- **`run-shell -C` (`cmd-run-shell.c:73,148,225`), `display-menu` (`cmd-display-menu.c:87`, `menu.c:532`), `choose-tree`/`switch-mode`/`display-panes` (`cmd-choose-tree.c:119`, `mode-tree.c:1830`, `window-switch.c:472`, `window-panes.c:1005`)**: all defer string parsing until trigger/selection and then execute.
- **`customize-mode` (`window-customize.c:614,946`)**: prints `cmd_list_print(bd->cmdlist, 0)` only inside an interactive TUI pane.
- **`list-commands <name>` (`cmd-list-commands.c:94`)**: only calls `cmd_find`, not `cmd_parse`.

### 2.12 Summary Comparison

| Channel | Parser | Non-exec? | Output form | Errors (stream) | Aliases | `%if` | Assigns (`$V`) | Size / bytes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `set-option -s default-client-command` + `show-options -sv` | `cmd_parse_from_string` | Yes | `cmd_list_print(..., 0)` | Exact, no prefix (stderr) | Clean 1x | Yes | Yes (mutates env) | ~16KB, no NUL, `0xff`=EOF |
| `set-hook -g h[0]` + `show-options -gv` | `cmd_parse_from_string` | Yes | `cmd_list_print(..., 0)` | Exact, no prefix (stderr) | Clean 1x | Yes | Yes (mutates env) | ~16KB, no NUL, `0xff`=EOF |
| `source-file -n -v -` | `cmd_parse_from_buffer` | Yes | `<file>:<line>: ...` (**2x alias, extra `{}` lines**) | `<file>:<line>: ...` (**stdout**, mixed) | 2x printed | Yes | **No** (`PARSEONLY`) | Unlimited, NUL truncates, `0xff`=EOF |
| `source-file -n -` | `cmd_parse_from_buffer` | Yes | None (pass/fail only) | `<file>:<line>: ...` (**stdout**) | Yes (silent) | Yes | **No** (`PARSEONLY`) | Unlimited, NUL truncates, `0xff`=EOF |
| `bind-key` (multi-arg) + `list-keys -F '#{key_command}'` | `cmd_parse_from_arguments` | Yes | `cmd_list_print(..., ESCAPED\|NO_GROUPS)` | Exact, no prefix (stderr) | Clean 1x | No | No | ~16KB, <=995 args, no NUL, `0xff` ok |
| `bind-key` (1-arg) + `list-keys` | `cmd_parse_from_string` | Yes | `cmd_list_print(..., ESCAPED\|NO_GROUPS)` | Exact, no prefix (stderr) | Clean 1x | Yes | Yes (mutates env) | ~16KB, no NUL, `0xff`=EOF |
| `-f FILE` | `cmd_parse_from_file` | **No** | Executes | Buffered in `cfg_causes` | Yes | Yes | Yes | Unlimited, `0xff` ok |
| `tmux -v` / `-vv` log | Whatever wrapper used | Only w/ wrapper | `stravis`-escaped debug log | Not printed cleanly | Yes | Per wrapper | Per wrapper | Disk log, ~2MB startup |
| `command-prompt` / `confirm-before` / `if-shell -F` | Defer / expand / exec | **No** | Unusable (`confirm-before -b ""` crashes) | Mixed / client required | N/A | N/A | N/A | Requires client / executes |

---

## 3. Recommended Channels for a Differential Harness

1. **Strings (and general command-grammar inputs <= 16 KB)**: **`set-option -s default-client-command <escaped>` + `show-options -sv default-client-command`**.
   - Directly invokes `cmd_parse_from_string` (`options.c:1344`) and prints clean, unambiguous `cmd_list_print(..., 0)` (`options.c:194`) on stdout, with exact errors on stderr.
   - Avoids all three `source-file -n -v` distortions (duplicated `command-alias` output, extra lines for `{ ... }` blocks even on errors, and `CMD_PARSE_PARSEONLY` breaking `FOO=1; display $FOO`).
   - Requires resetting `global_environ` whenever an input containing `=` mutates `show-environment -g`/`-gh` (restarting a `start-server ; set-option -s exit-empty off` server takes ~13 ms).
2. **Files / buffer-specific behavior (> 16 KB, NUL bytes, error line numbers, or multi-line `;;` group splits)**: **`source-file -n -v -`** (piped via stdin) as a secondary channel when specifically testing `cmd_parse_from_buffer` properties (`file:line:` diagnostics, `CMD_PARSE_MAX_ENVIRON_LEN` > 16384, or per-line grouping). The harness must model its recursive `CMD_PARSE_VERBOSE` prints (and stdout errors) or cross-check `source-file -n -` for error-only cases. (For the lone `0xff` difference between `cmd_parse_from_file` and `cmd_parse_from_buffer`, only `-f FILE` exercises `getc(f)`.)
3. **CLI argv**: **`bind-key -T <tbl> -- <key> <escaped-argv...>` + `list-keys -T <tbl> -F '#{key_command}' <key>`**.
   - The **only** non-executing path to `cmd_parse_from_arguments` (`cmd-bind-key.c:94`).
   - Must apply (i) trailing-`;` escaping (`x;` -> `x\;`), (ii) the 1-arg trailing-`\;` trick (`len(argv) == 1` -> `[esc(a), "\\;"]`, `len(argv) == 0` -> `["\\;", "\\;"]`) to avoid `cmd-bind-key.c:92` routing to `cmd_parse_from_string`, (iii) `-N` on every probe command, and (iv) `-u` for UTF-8.
   - The model should compare against `cmd_list_print(..., CMD_LIST_PRINT_ESCAPED|CMD_LIST_PRINT_NO_GROUPS)` for this channel (and optionally inspect `-v` log `key_bindings_add:` if specifically testing the `send-keys \; cmd` vs `send-keys ; cmd` collision).

### Top Surprises an Implementer Must Know

1. **`source-file -n -v` is misleading on aliases, braces, assignments, and errors**: `cmd-parse.y:816,846` recurse with `CMD_PARSE_VERBOSE` still set (printing `command-alias` twice and `{ ... }` blocks as separate lines even on failing commands), `-n` sets `CMD_PARSE_PARSEONLY` which skips `environ_put` (`cmd-parse.y:241,263`) so `FOO=1\ndisplay $FOO` expands to `''`, and parse errors go to **stdout** after any earlier printed lines (`cfg.c:233`).
2. **`bind-key` switches parsers on arg count and `list-keys` collides `;` with `\;`**: `bind-key` with 1 command arg (`count == 2`) calls `cmd_parse_from_string`, not `cmd_parse_from_arguments` (`cmd-bind-key.c:91-95`), so 1-element `argv` must append a trailing `";"` (outer `\;`); every argv element ending in `;` must escape that `;` for outer `bind-key`; and `list-keys` prints `CMD_LIST_PRINT_ESCAPED` (` \; `), colliding with `args_escape(";")` (`\;`) while printing 0 bytes on an empty `cmdlist`.
3. **Byte/encoding & transport landmines**: `yylex_getc1` reads `ps->buf[ps->off++]` as signed `char` (`cmd-parse.y:1196`), making raw `0xff` act as `EOF` in buffer/string parsers (splitting tokens or halting on `\xff\xff`), unlike `-f` (`getc`) and argv; without `-u` (or a UTF-8 locale env), tmux silently mangles non-ASCII output/errors to `_` via `utf8_sanitize`; and `list-keys` has `CMD_STARTSERVER` (`cmd-list-keys.c:51`), so probes must pass `-N` to detect `server_gone`.

---

## 4. `compat/parse_observe.py` Verification

`compat/parse_observe.py` implements the `set-option`/`show-options` string channel and `bind-key`/`list-keys` argv channel against a private `tmux -u -S <tmpdir>/s -f /dev/null start-server \; set-option -s exit-empty off` server, using `-N` on all probes, resetting the server when an input containing `=` mutates `show-environment -g`/`-gh`, and detecting/recovering from `server_gone` (verified with a wrapper `--tmux` script that kills the server on trigger inputs for both `string` and `argv`, returning `{"ok": false, "server_gone": true}` and cleanly resuming on a fresh server).

All 87 inputs below were run on the box via `python3 compat/parse_observe.py <inputs.json>` (completed in 0.92 s, exit code 0, zero leftover tmux servers or sockets).

---

## 5. Observed Outputs on 87 Inputs (`compat/parse_observe.py` on tmux 3.8)

| # | Category | Input JSON | tmux 3.8 Output JSON |
| --- | --- | --- | --- |
| 1 | basic | `{"kind": "string", "text": ""}` | `{"ok": true, "commands": ""}` |
| 2 | basic | `{"kind": "string", "text": "list-sessions"}` | `{"ok": true, "commands": "list-sessions"}` |
| 3 | basic | `{"kind": "string", "text": "   \t  list-sessions  \t  "}` | `{"ok": true, "commands": "list-sessions"}` |
| 4 | basic | `{"kind": "string", "text": "list-sessions\r\nlist-windows\r\n"}` | `{"ok": true, "commands": "list-sessions ; list-windows"}` |
| 5 | quoting | `{"kind": "string", "text": "display-message 'hello world'"}` | `{"ok": true, "commands": "display-message \"hello world\""}` |
| 6 | quoting | `{"kind": "string", "text": "display-message \"hello world\""}` | `{"ok": true, "commands": "display-message \"hello world\""}` |
| 7 | quoting | `{"kind": "string", "text": "display-message 'a \"b\" $HOME ~ \\n'"}` | `{"ok": true, "commands": "display-message \"a \\\"b\\\" \\$HOME ~ \\\\n\""}` |
| 8 | quoting | `{"kind": "string", "text": "display-message \"a 'b' c\""}` | `{"ok": true, "commands": "display-message \"a 'b' c\""}` |
| 9 | quoting | `{"kind": "string", "text": "display-message ''"}` | `{"ok": true, "commands": "display-message ''"}` |
| 10 | quoting | `{"kind": "string", "text": "display-message \"\""}` | `{"ok": true, "commands": "display-message ''"}` |
| 11 | quoting | `{"kind": "string", "text": "display-message 'foo'\"bar\"baz"}` | `{"ok": true, "commands": "display-message foobarbaz"}` |
| 12 | quoting | `{"kind": "string", "text": "display-message \"line1\n   line2\n   # comment\n   #{fmt}\""}` | `{"ok": true, "commands": "display-message \"line1\\nline2\\n\\n#{fmt}\""}` |
| 13 | quoting | `{"kind": "string", "text": "display-message \"unterminated"}` | `{"ok": true, "commands": "display-message unterminated"}` |
| 14 | escapes/tilde | `{"kind": "string", "text": "display-message \\a\\b\\e\\f\\r\\n\\t\\v\\s"}` | `{"ok": true, "commands": "display-message \"\\a\\b\\033\\f\\r\\n\\t\\v \""}` |
| 15 | escapes/tilde | `{"kind": "string", "text": "display-message \"\\101\\102\\040\\012\""}` | `{"ok": true, "commands": "display-message \"AB \\n\""}` |
| 16 | escapes/tilde | `{"kind": "string", "text": "display-message \"\\400\""}` | `{"ok": false, "error": "invalid octal escape"}` |
| 17 | escapes/tilde | `{"kind": "string", "text": "display-message \"\\01\""}` | `{"ok": false, "error": "invalid octal escape"}` |
| 18 | escapes/tilde | `{"kind": "string", "text": "display-message \"\\u00e9\""}` | `{"ok": true, "commands": "display-message é"}` |
| 19 | escapes/tilde | `{"kind": "string", "text": "display-message \"\\U0001f600\""}` | `{"ok": true, "commands": "display-message 😀"}` |
| 20 | escapes/tilde | `{"kind": "string", "text": "display-message \"\\u123g\""}` | `{"ok": false, "error": "invalid \\u argument"}` |
| 21 | escapes/tilde | `{"kind": "string", "text": "display-message \"\\Uffffffff\""}` | `{"ok": false, "error": "invalid \\U argument"}` |
| 22 | escapes/tilde | `{"kind": "string", "text": "display-message \"\\$HOME \\\\ \\\" \\;\""}` | `{"ok": true, "commands": "display-message \"\\$HOME \\\\ \\\" ;\""}` |
| 23 | escapes/tilde | `{"kind": "string", "text": "display-message a\\ b"}` | `{"ok": true, "commands": "display-message \"a b\""}` |
| 24 | escapes/tilde | `{"kind": "string", "text": "send-keys ~/sub a~b \"~\" '~'"}` | `{"ok": true, "commands": "send-keys /home/user/sub a~b /home/user \\~"}` |
| 25 | escapes/tilde | `{"kind": "string", "text": "display-message ~no_such_user_xyz_999"}` | `{"ok": false, "error": "syntax error"}` |
| 26 | semicolon (string) | `{"kind": "string", "text": "list-sessions ; list-windows"}` | `{"ok": true, "commands": "list-sessions ; list-windows"}` |
| 27 | semicolon (string) | `{"kind": "string", "text": "list-sessions;list-windows"}` | `{"ok": true, "commands": "list-sessions ; list-windows"}` |
| 28 | semicolon (string) | `{"kind": "string", "text": "list-sessions ;"}` | `{"ok": true, "commands": "list-sessions"}` |
| 29 | semicolon (string) | `{"kind": "string", "text": "list-sessions ; ; list-windows"}` | `{"ok": true, "commands": "list-sessions ; list-windows"}` |
| 30 | semicolon (string) | `{"kind": "string", "text": "; list-sessions"}` | `{"ok": false, "error": "syntax error"}` |
| 31 | semicolon (string) | `{"kind": "string", "text": "send-keys \\; list-sessions"}` | `{"ok": true, "commands": "send-keys \\; list-sessions"}` |
| 32 | semicolon (string) | `{"kind": "string", "text": "send-keys ; list-sessions"}` | `{"ok": true, "commands": "send-keys ; list-sessions"}` |
| 33 | semicolon (argv) | `{"kind": "argv", "argv": ["list-sessions", ";", "list-windows"]}` | `{"ok": true, "commands": "list-sessions \\; list-windows"}` |
| 34 | semicolon (argv) | `{"kind": "argv", "argv": ["list-sessions;", "list-windows"]}` | `{"ok": true, "commands": "list-sessions \\; list-windows"}` |
| 35 | semicolon (argv) | `{"kind": "argv", "argv": ["display-message", "foo\\;"]}` | `{"ok": true, "commands": "display-message \"foo;\""}` |
| 36 | semicolon (argv) | `{"kind": "argv", "argv": ["display-message", "foo;bar"]}` | `{"ok": true, "commands": "display-message \"foo;bar\""}` |
| 37 | semicolon (argv) | `{"kind": "argv", "argv": ["send-keys", "\\;", "list-sessions"]}` | `{"ok": true, "commands": "send-keys \\; list-sessions"}` |
| 38 | braces | `{"kind": "string", "text": "if-shell -F 1 { list-sessions }"}` | `{"ok": true, "commands": "if-shell -F 1 { list-sessions }"}` |
| 39 | braces | `{"kind": "string", "text": "if-shell -F 1 { }"}` | `{"ok": true, "commands": "if-shell -F 1 {  }"}` |
| 40 | braces | `{"kind": "string", "text": "if-shell -F 1 {\nlist-sessions\nlist-windows\n}"}` | `{"ok": true, "commands": "if-shell -F 1 { list-sessions ; list-windows }"}` |
| 41 | braces | `{"kind": "string", "text": "if-shell -F 1 { if-shell -F 1 { list-sessions } }"}` | `{"ok": true, "commands": "if-shell -F 1 { if-shell -F 1 { list-sessions } }"}` |
| 42 | braces | `{"kind": "string", "text": "display-message { list-sessions }"}` | `{"ok": false, "error": "command display-message: argument 1 must be \"string\""}` |
| 43 | braces | `{"kind": "string", "text": "display-message -t { list-sessions }"}` | `{"ok": false, "error": "command display-message: -t argument must be a string"}` |
| 44 | braces | `{"kind": "string", "text": "if-shell -F 1 { list-sessions"}` | `{"ok": false, "error": "syntax error"}` |
| 45 | braces | `{"kind": "string", "text": "if-shell -F 1 {list-sessions}"}` | `{"ok": true, "commands": "if-shell -F 1 { list-sessions }"}` |
| 46 | comments | `{"kind": "string", "text": "# full line comment"}` | `{"ok": true, "commands": ""}` |
| 47 | comments | `{"kind": "string", "text": "list-sessions # trailing comment"}` | `{"ok": true, "commands": "list-sessions"}` |
| 48 | comments | `{"kind": "string", "text": "display-message foo#bar"}` | `{"ok": true, "commands": "display-message \"foo#bar\""}` |
| 49 | comments | `{"kind": "string", "text": "display-message '#not a comment'"}` | `{"ok": true, "commands": "display-message \"#not a comment\""}` |
| 50 | continuation | `{"kind": "string", "text": "display-message \\\n-p \\\nhello"}` | `{"ok": true, "commands": "display-message -p hello"}` |
| 51 | continuation | `{"kind": "string", "text": "display-message foo\\\nbar"}` | `{"ok": true, "commands": "display-message foobar"}` |
| 52 | continuation | `{"kind": "string", "text": "display-message foo\\\\\nlist-sessions"}` | `{"ok": true, "commands": "display-message foo\\\\ ; list-sessions"}` |
| 53 | continuation | `{"kind": "string", "text": "display-message foo\\\\\\\nbar"}` | `{"ok": true, "commands": "display-message foo\\\\bar"}` |
| 54 | assignments/$VAR | `{"kind": "string", "text": "FOO=hello\ndisplay-message -p $FOO"}` | `{"ok": true, "commands": "display-message -p hello"}` |
| 55 | assignments/$VAR | `{"kind": "string", "text": "FOO=hello\ndisplay-message -p ${FOO}world"}` | `{"ok": true, "commands": "display-message -p helloworld"}` |
| 56 | assignments/$VAR | `{"kind": "string", "text": "%hidden SECRET=42\ndisplay-message -p $SECRET"}` | `{"ok": true, "commands": "display-message -p 42"}` |
| 57 | assignments/$VAR | `{"kind": "string", "text": "INLINE=99 display-message -p $INLINE"}` | `{"ok": true, "commands": "display-message -p 99"}` |
| 58 | assignments/$VAR | `{"kind": "string", "text": "display-message -p KEY=VAL"}` | `{"ok": true, "commands": "display-message -p KEY=VAL"}` |
| 59 | assignments/$VAR | `{"kind": "string", "text": "list-sessions ; DROP=1"}` | `{"ok": true, "commands": ""}` |
| 60 | assignments/$VAR | `{"kind": "string", "text": "display-message \"${bad-var}\""}` | `{"ok": false, "error": "invalid environment variable"}` |
| 61 | assignments/$VAR | `{"kind": "string", "text": "display-message -p $FOO"}` | `{"ok": true, "commands": "display-message -p ''"}` |
| 62 | %if | `{"kind": "string", "text": "%if 1\nlist-sessions\n%else\nbogus\n%endif"}` | `{"ok": true, "commands": "list-sessions"}` |
| 63 | %if | `{"kind": "string", "text": "%if 0\nbogus\n%elif #{==:#{version},3.8}\nlist-windows\n%else\nbogus2\n%endif"}` | `{"ok": true, "commands": "list-windows"}` |
| 64 | %if | `{"kind": "string", "text": "%if 1 list-sessions %else bogus %endif"}` | `{"ok": true, "commands": "list-sessions"}` |
| 65 | %if | `{"kind": "string", "text": "%if 0\nSKIPVAR=1\n%endif\ndisplay-message -p $SKIPVAR"}` | `{"ok": true, "commands": "display-message -p ''"}` |
| 66 | %if | `{"kind": "string", "text": "%if 1\nlist-sessions"}` | `{"ok": false, "error": "syntax error"}` |
| 67 | %if | `{"kind": "string", "text": "%bogus 1"}` | `{"ok": false, "error": "syntax error"}` |
| 68 | alias/prefix | `{"kind": "string", "text": "ls"}` | `{"ok": true, "commands": "list-sessions"}` |
| 69 | alias/prefix | `{"kind": "string", "text": "splitp -h"}` | `{"ok": true, "commands": "split-window -h"}` |
| 70 | alias/prefix | `{"kind": "string", "text": "info"}` | `{"ok": true, "commands": "show-messages -JT"}` |
| 71 | alias/prefix | `{"kind": "string", "text": "list-s"}` | `{"ok": true, "commands": "list-sessions"}` |
| 72 | alias/prefix | `{"kind": "argv", "argv": ["splitp", "-h"]}` | `{"ok": true, "commands": "split-window -h"}` |
| 73 | unknown/ambiguous | `{"kind": "string", "text": "no-such-cmd"}` | `{"ok": false, "error": "unknown command: no-such-cmd"}` |
| 74 | unknown/ambiguous | `{"kind": "string", "text": "list"}` | `{"ok": false, "error": "ambiguous command: list, could be: list-buffers, list-clients, list-commands, list-keys, list-panes, list-sessions, list-windows"}` |
| 75 | unknown/ambiguous | `{"kind": "argv", "argv": ["display-message hi"]}` | `{"ok": false, "error": "unknown command: display-message hi"}` |
| 76 | unknown/ambiguous | `{"kind": "argv", "argv": [""]}` | `{"ok": false, "error": "ambiguous command: , could be: attach-session, bind-key, break-pane, capture-pane, choose-buffer, choose-client, choose-tree, clear-history, clear-prompt-history, clock-mode, command-prompt, confirm-before, copy-mode, customize-mode, delete-buffer, detach-client, display-menu, display-message, display-popup, display-panes, find-window, has-session, if-shell, join-pane, kill-pane, kill-server, kill-session, kill-window, last-pane, last-window, link-window, list-buffers, list-clients, list-commands, list-keys, list-panes, list-sessions, list-windows, load-buffer, lock-client, lock-server, lock-session, move-pane, move-window, new-pane, new-session, new-window, next-layout, next-window, paste-buffer, pipe-pane, previous-layout, previous-window, refresh-client, rename-session, rename-window, resize-pane, resize-window, respawn-pane, respawn-window, rotate-window, run-shell, save-buffer, select-layout, select-pane, select-window, send-keys, send-prefix, server-access, set-buffer, set-environment, set-hook, set-option, set-window-option, show-buffer, show-environment, show-hooks, show-messages, show-options, show-prompt-history, show-window-options, source-file, split-window, start-server, suspend-client, swap-pane, swap-window, switch-client, switch-mode, unbind-key, unlink-window, wait-for"}` |
| 77 | unknown/ambiguous | `{"kind": "argv", "argv": [";"]}` | `{"ok": true, "commands": ""}` |
| 78 | flags/arg-counts | `{"kind": "string", "text": "list-sessions -Z"}` | `{"ok": false, "error": "command list-sessions: unknown flag -Z"}` |
| 79 | flags/arg-counts | `{"kind": "string", "text": "list-sessions -!"}` | `{"ok": false, "error": "command list-sessions: invalid flag -!"}` |
| 80 | flags/arg-counts | `{"kind": "string", "text": "list-sessions -?"}` | `{"ok": false, "error": "usage: list-sessions [-r] [-F format] [-f filter] [-O order]"}` |
| 81 | flags/arg-counts | `{"kind": "string", "text": "display-message -t"}` | `{"ok": false, "error": "command display-message: -t expects an argument"}` |
| 82 | flags/arg-counts | `{"kind": "string", "text": "resize-pane -L -D 5"}` | `{"ok": true, "commands": "resize-pane -D 5 -L --"}` |
| 83 | flags/arg-counts | `{"kind": "string", "text": "display-message -- -p"}` | `{"ok": true, "commands": "display-message -p"}` |
| 84 | flags/arg-counts | `{"kind": "string", "text": "rename-session"}` | `{"ok": false, "error": "command rename-session: too few arguments (need at least 1)"}` |
| 85 | flags/arg-counts | `{"kind": "string", "text": "list-sessions extra"}` | `{"ok": false, "error": "command list-sessions: too many arguments (need at most 0)"}` |
| 86 | flags/arg-counts | `{"kind": "argv", "argv": ["display-message", "-p", "a", "b"]}` | `{"ok": false, "error": "command display-message: too many arguments (need at most 1)"}` |
| 87 | flags/arg-counts | `{"kind": "argv", "argv": ["if-shell", "-F", "1", "{ list-sessions }"]}` | `{"ok": true, "commands": "if-shell -F 1 \"{ list-sessions }\""}` |
