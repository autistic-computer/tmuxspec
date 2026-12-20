# Observing tmux 3.8 Options (`options.c`, `options-table.c`, `cmd-set-option.c`, `cmd-show-options.c`)

Investigation against pinned tmux 3.8 (`7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53`), verified on live tmux 3.8 on the cloud box using private sockets (`-f /dev/null`).

## 1. Reading (`show-options`)

### Option Tree Hierarchy

tmux maintains six option trees (`tmux.c:524-534`, `cmd-new-session.c:273`, `window.c:438`, `window.c:1444`):

| Tree | C object | Parent | Entries in `options_table` (non-hook + hook) | Exact `show-options` invocation (own tree, with hooks) |
| --- | --- | --- | --- | --- |
| Server | `global_options` | `NULL` | 47 + 0 = 47 | `show-options -sH` |
| Global session | `global_s_options` | `NULL` | 52 + 62 = 114 | `show-options -gH` |
| Global window | `global_w_options` | `NULL` | 84 + 27 = 111 (`WINDOW` and `WINDOW\|PANE`) | `show-options -gwH` |
| Session `<target>` | `s->options` | `global_s_options` | subset of 52 + 62 | `show-options -H -t <target>` |
| Window `<target>` | `wl->window->options` | `global_w_options` | subset of 84 + 27 | `show-options -wH -t <target>` |
| Pane `<target>` | `wp->options` | `w->options` | subset of 22 + 19 (`WINDOW\|PANE` only) | `show-options -pH -t <target>` |

Always invoke the client with `-u` (`CLIENT_UTF8`, `tmux.c:510`). Without `-u` and under a non-UTF-8 locale (`LC_ALL=C`), both `server_client_print` (`server-client.c:3244-3250`) and `cmdq_error` (`cmd-queue.c:870-874`) pass output through `utf8_sanitize` (`utf8.c:855-886`), turning UTF-8 characters like `café` into `caf_`.

Also note two startup/topology effects on a fresh server:
- `tmux.c:540-554` overrides `default-shell` from `$SHELL`/passwd and overrides `editor`, `status-keys`, and `mode-keys` if `$VISUAL` or `$EDITOR` is set. A harness must unset `EDITOR` and `VISUAL` in the server environment.
- `new-session -n <name>` and `new-window -n <name>` automatically set `automatic-rename off` in `w->options` (`spawn.c:223`), so named windows start with one local option entry (`automatic-rename off`) rather than an empty tree.

### Flags: `-A`, `-H`, `-v`, `-q`

All flag dispatch lives in `cmd_show_options_exec` (`cmd-show-options.c:90-181`), `cmd_show_options_print` (`cmd-show-options.c:184-261`), and `cmd_show_options_all` (`cmd-show-options.c:340-395`), with default template `SHOW_OPTIONS_TEMPLATE` (`cmd-show-options.c:30-37`):

```
#{?option_value_only,#{option_value},#{option_name}#{?option_has_array_key,[#{option_array_key}],}#{?option_is_parent,*,}#{?option_has_value, #{?option_is_string,#{q/a:option_value},#{option_value}},}}
```

- **Without `-A`**: lists only entries stored directly in `oo` (`options_get_only`, `cmd-show-options.c:381`). On a global tree (`-s`, `-g`, `-gw`), every built-in option of that scope is pre-populated at startup (`tmux.c:527-534`), so `-A` changes nothing. On a child tree (session, window, pane), only locally overridden options appear; querying a single unset built-in option returns exit `0` with empty stdout, while querying an unset user option (`@name`) returns exit `1` with `invalid option: @name` (`cmd-show-options.c:163-167`).
- **With `-A` (inherited values)**: walks `oo->parent` via `options_get` (`options.c:284-296`) and appends `*` right after the option name (or after `[key]` for arrays, e.g. `update-environment[12]* XDG_SESSION_TYPE`, `repeat-time* 500`, `allow-rename* on`). For a pane (`-pA`), `*` marks values inherited from either the window or `global_w_options` (the two ancestors are not distinguished).
  - **Asymmetry 1 — user options (`@name`)**: `cmd_show_options_all` (`cmd-show-options.c:349-369`) iterates only `oo` (`options_first(oo)`), so `show-options -A -t s0` **never lists inherited `@name` user options**, even though single-option lookup `show-options -A -t s0 @u_gs` DOES walk the parent and prints `@u_gs* gs` (`cmd-show-options.c:145-147`).
  - **Asymmetry 2 — inherited empty arrays**: single-option lookup clears `print_parent = 0` for empty arrays (`cmd-show-options.c:156-159`), so `show-options -pA -t %0 pane-bell` prints `pane-bell` (no `*`). Full listing (`cmd-show-options.c:392`) does not clear `parent`, so `show-options -pAH -t %0` prints `pane-bell*` (with `*`).
- **With `-H` (hooks)**:
  - Without `-H`, full listing (`args_count == 0`) skips built-in hooks (`OPTIONS_TABLE_IS_HOOK`, `cmd-show-options.c:374-379`) and skips `@` user options whose name is registered in `hooks_events` (`set-hook`) or has `monitor_data != NULL` (`set-hook -B`, `cmd-show-options.c:354-364`).
  - Because `hooks_is_event(name)` (`hooks.c:270-279`) is global across all trees, a `@foo` registered via `set-hook -g @foo ...` is ALSO hidden from `show-options -s` if `@foo` exists on the server tree — unless `-sH` is used. Therefore a full-state dump MUST pass `-H` on all six trees (`-sH`, `-gH`, `-gwH`, `-H -t s`, `-wH -t w`, `-pH -t p`).
  - Single-option lookup (`show-options -t s0 alert-bell`) ignores `-H` and prints the hook regardless.
  - `show-hooks` (`cmd-show-options.c:76-87`) accepts `-g`, `-w`, `-p`, `-t`, `-B`, `-F`, NOT `-s` (`command show-hooks: unknown flag -s`), and lists only hooks (empty built-in hooks print bare names on global trees).
- **With `-v` (value only)**: omits option name, `[key]`, `*`, and `#{q/a:...}` quoting (`cmd-show-options.c:31-32`). Works both for single-option lookup and full listing (`show-options -sv`). On an empty array without `-F`, prints nothing (`cmd-show-options.c:213-214`). On a non-existent array key (`show-options -sv user-keys[99]`), prints a blank line (`\n`, exit `0`); without `-v`, prints `user-keys[99] ''` (`options.c:751-752`). On an unset child built-in option without `-A`, prints nothing (exit `0`).
- **With `-q` (quiet)**: suppresses errors (returns exit `0`, empty stdout/stderr) for unknown option, ambiguous prefix, missing target, and unset single user option (`cmd-show-options.c:106,127,138,164`).

### Value Types, Arrays, User Options, and Exact Output Lines

All 7 `enum options_table_type` types (`tmux.h:2457-2465`, `options.c:188-223`):

| Kind | Example command | Exact `show-options` line | Exact `show-options -v` line | Notes |
| --- | --- | --- | --- | --- |
| `STRING` (plain) | `set -s copy-command "xclip -in"` | `copy-command "xclip -in"` | `xclip -in` | Quoted via `#{q/a:...}` (`args_escape`). |
| `STRING` (`IS_STYLE`) | `set -g status-style bg=red,fg=white,bold` | `status-style bg=red,fg=white,bold` | `bg=red,fg=white,bold` | Validated by `style_parse` unless `#{` present (`options.c:1199-1204`). |
| `STRING` (`IS_COLOUR`) | `set -gw cursor-colour "#FF00aa"` | `cursor-colour "#FF00aa"` | `#FF00aa` | Raw string preserved (not normalized), quoted via `#{q/a:...}`. |
| `NUMBER` | `set -s escape-time 25` | `escape-time 25` | `25` | `%lld` (`options.c:198`), unquoted. |
| `KEY` | `set -g prefix C-a` / `set -s backspace BSpace` / `prefix2 None` | `prefix C-a` / `backspace BSpace` / `prefix2 None` | `C-a` / `BSpace` / `None` | `key_string_lookup_key(..., 0)` (`options.c:201`); default backspace `0x7f` prints `C-?`; unquoted. |
| `COLOUR` | `set -g status-bg color196` / `#FF00AA` / `themeblue` | `status-bg colour196` / `status-bg #ff00aa` / `status-bg themeblue` | `colour196` / `#ff00aa` / `themeblue` | Only 3 options (`status-bg`, `status-fg`, `pane-colours`); normalized via `colour_tostring` (`colour.c:226-291`); **unquoted** (even `#rrggbb`). |
| `FLAG` | `set -s focus-events 1` / `no` | `focus-events on` / `focus-events off` | `on` / `off` | Accepts `1`/`on`/`yes` and `0`/`off`/`no` (case-insensitive, `options.c:1222-1229`); prints `on`/`off`. |
| `CHOICE` | `set -g status 2` | `status 2` | `2` | Exact string from `oe->choices[n]` (`options.c:213`), unquoted. |
| `COMMAND` | `set -s default-client-command 'display-message "hi there" ; list-sessions'` | `default-client-command display-message "hi there" ; list-sessions` | `display-message "hi there" ; list-sessions` | `cmd_list_print(ov->cmdlist, 0)` (`options.c:194`); **unquoted** (`options_is_string` is false). |
| Array (non-empty) | `set -s user-keys[007] "abc def"`, `[2] val0`, `[alpha] val1`, `[beta] val2` | `user-keys[2] val0` / `user-keys[7] "abc def"` / `user-keys[alpha] val1` / `user-keys[beta] val2` | one value per line | One line per item (`cmd-show-options.c:202-211`). Leading-zero numeric keys normalize (`007` -> `7`, `options.c:62-76`). Non-numeric string keys are valid. |
| Array (colour) | `set -gw pane-colours[0] "#112233"`, `[foo] color42` | `pane-colours[0] #112233` / `pane-colours[foo] colour42` | `#112233` / `colour42` | Unquoted (`OPTIONS_TABLE_COLOUR`). |
| Array (empty) | `show -s codepoint-widths` | `codepoint-widths` | *(no output)* | Bare name with no trailing space (`cmd-show-options.c:213-216`). |
| User option (`@name`) | `set -s @u_srv srv` | `@u_srv srv` | `srv` | Always `OPTIONS_IS_STRING` (`options.c:127`), quoted via `#{q/a:...}`. Bare `@` is accepted as a name. |

### String Quoting Rules (`#{q/a:option_value}` -> `args_escape`)

`SHOW_OPTIONS_TEMPLATE` applies `#{q/a:...}` -> `args_escape` (`arguments.c:606-649`) -> `utf8_stravis(..., VIS_OCTAL|VIS_CSTYLE|VIS_TAB|VIS_NL[|VIS_DQ])` (`utf8.c:761-809`) to `OPTIONS_TABLE_STRING` and `@` user options:

1. Empty string `""` -> `''`.
2. Quote selection: if the value contains any of `dquoted = " #';${}%"` (note leading space), choose `"..."` (`VIS_DQ` added); else if it contains `squoted = " ""` (i.e. `"` with no `dquoted` char), choose `'...'`; else unquoted.
3. Single-character special case (`arguments.c:622-627`): if `len == 1`, `s[0] != ' '`, and (`quotes != 0` or `s[0] == '~'`), returns `\<c>` directly (e.g. `#` -> `\#`, `'` -> `\'`, `"` -> `\"`, `~` -> `\~`, `;` -> `\;`).
4. `utf8_stravis` passes valid UTF-8 sequences verbatim, escapes `$` before `[A-Za-z_{]` as `\$` when `VIS_DQ` is set (`utf8.c:781-786`), and runs OpenBSD `vis(3)` on ASCII/invalid bytes (`\` -> `\\`, `\n` -> `\n`, `\t` -> `\t`, `\r` -> `\r`, `"` -> `\"` under `VIS_DQ`, control bytes and invalid UTF-8 bytes -> `\OOO` octal).
5. Leading `~` gets prefixed with `\` when unquoted or double-quoted (`~foo` -> `\~foo`, `~ foo` -> `"\~ foo"`), NOT when single-quoted (`~"a` -> `'~"a'`).

Exact observed lines for `@q`:

| Input | `show-options -s @q` | `show-options -sv @q` |
| --- | --- | --- |
| `""` | `@q ''` | *(empty line)* |
| `hello` | `@q hello` | `hello` |
| `hello world` | `@q "hello world"` | `hello world` |
| `it's` | `@q "it's"` | `it's` |
| `say "hi"` | `@q "say \"hi\""` | `say "hi"` |
| `a'b"c` | `@q "a'b\"c"` | `a'b"c` |
| `#foo` | `@q "#foo"` | `#foo` |
| `a\b` | `@q a\\b` | `a\b` |
| `a"b\c` | `@q 'a"b\\c'` | `a"b\c` |
| `a\nb` (LF) | `@q a\nb` | `a<LF>b` |
| `a\tb` (TAB) | `@q a\tb` | `a<TAB>b` |
| `a\x01b` | `@q a\001b` | `a<0x01>b` |
| `~ foo` | `@q "\~ foo"` | `~ foo` |
| `$HOME` | `@q "\$HOME"` | `$HOME` |
| `a;b` | `@q "a;b"` | `a;b` |
| `café 日本語` | `@q "café 日本語"` | `café 日本語` |
| `a<0xff>b` | `@q a\377b` | `a\xffb` (raw `0xff`) |

### Line Ordering

The output order is **fixed and deterministic, but NOT alphabetical** (`cmd-show-options.c:349-393`):
1. **User options (`@*`) first**, sorted by ASCII `strcmp` from the option tree's red-black tree (`options.c:148-151`).
2. **Built-in options second**, in the exact declaration order of `options_table[]` in `options-table.c` (`cmd-show-options.c:370`), NOT sorted by name. There are 11 alphabetical inversions in `SERVER` (e.g. `command-alias` before `codepoint-widths`, `theme` before `dark-theme-black`), 3 in `SESSION` (`status-style` before `prompt-cursor-colour`), and 12 in `WINDOW` (`menu-style`, `pane-status-*`, `session-status-*` appear before `aggressive-resize`; `display-panes-*` before `copy-mode-*`). Hooks appear at the end of `options_table[]`.
3. **Within an array option**, items are ordered by `options_array_cmp` (`options.c:79-98`): numeric keys (`0..UINT_MAX`, all ASCII digits) sort numerically first, followed by non-numeric keys sorted by `strcmp` (e.g. `2`, `7`, `alpha`, `beta`).

---

## 2. Writing (`set-option`)

### Working Examples for Every Scope and Flag

| Scope / Flag | Working example | Effect |
| --- | --- | --- |
| `-s` (server) | `set-option -s escape-time 25` | Sets `escape-time` in `global_options`. |
| `-g` (global session) | `set-option -g display-time 800` | Sets `display-time` in `global_s_options`. |
| `-gw` (global window) | `set-option -gw clock-mode-style 12` | Sets `clock-mode-style` in `global_w_options`. |
| `-t` (session) | `set-option -t s0 display-time 900` | Sets `display-time` in `s0->options`. |
| `-w -t` (window) | `set-option -w -t s0:0 clock-mode-style 24` | Sets `clock-mode-style` in `s0:0->options`. |
| `-p -t` (pane) | `set-option -p -t %0 allow-rename on` | Sets `allow-rename` in `%0->options`. |
| `-a` (append) | `set-option -ga status-style underscore` | Appends using `oe->separator` (`,` for styles, `""` for plain/user strings; `options.c:942-950`). **Quirk**: checks `options_get_only(oo, name)` — on an unset child option (`set -a -t s0 status-left CHILD`), `-a` overwrites instead of appending to the parent value! Same for unset child arrays (`set -a -t s0 update-environment MYVAR` creates `[0] MYVAR` only). |
| `-F` (format value) | `set-option -F -t s0 @fmt "#{session_name}:#{window_name}"` | Expands value via `format_single_from_target` (`cmd-set-option.c:276-279`) -> `s0:w0`. Note: the **option name** (`argv[0]`) is ALWAYS format-expanded even without `-F` (`cmd-set-option.c:252`), e.g. `set -t s0 @dyn_#{session_name} ok` sets `@dyn_s0`. |
| `-o` (only if unset) | `set-option -o -t s0 repeat-time 100` | Succeeds only if option (or array element) is not locally present in `oo` (`cmd-set-option.c:301-318`). On global trees, built-in scalar options are always already present at startup, so `-go` always fails for them (`already set: ...`). |
| `-q` (quiet) | `set-option -sq no-such-opt 1` | Exit `0` for unknown option, ambiguous prefix, bad target, and `-o` already set (`cmd-set-option.c:264,285,313`). **Does NOT suppress** bad value, `not an array`, or `empty value` (all still exit `1`). |
| `-u` (unset) | `set-option -u -t s0 repeat-time` / `set-option -su escape-time` | Removes entry from child tree, or removes `@name`/single array key from any tree, or **resets to table default** for built-in options on global trees (`options.c:1479-1495`). Silent no-op if already unset. |
| `-U` (unset window + panes) | `set-option -U -w -t s0:0 allow-rename` | When `scope == OPTIONS_TABLE_WINDOW`, unsets the option on every pane in `target->w->panes` and on the window (`cmd-set-option.c:321-341`). **Bug 1**: `-Uo` fails with `already set:` because line 301 checks `!args_has(args, 'u')` but forgets `!args_has(args, 'U')`. **Bug 2 (server exit)**: `set-option -gU allow-rename` on a server with no sessions exits the server (`server exited unexpectedly`, exit `1`; `cmd-set-option.c:321-322`). |

Additional writing details:
- **Missing value on `FLAG` and `CHOICE`**: does NOT error (`options.c:1220-1221,1263-1267`). Missing value (or `""`) on a `FLAG` toggles `0 <-> 1`. Missing value on a `CHOICE` toggles `0 <-> 1` if current index `< 2`, and leaves it unchanged (writing it into `oo`) if `>= 2`.
- **US-spelling aliases (`options_other_names`, `options-table.c:281-290`)**: 7 exact aliases (`display-panes-color`, `display-panes-active-color`, `clock-mode-color`, `cursor-color`, `prompt-cursor-color`, `prompt-command-cursor-color`, `pane-colors`) map to their `-colour`/`-colours` canonical names (`options.c:154-163`).

### Error Messages, Exit Status, and Output Stream

All errors from a non-attached command client go to **`stderr` of the command client** with **exit status `1`** (stdout is empty): `cmdq_error` (`cmd-queue.c:839-886`) calls `file_error` (`file.c:261-289`, `STDERR_FILENO`) and sets `c->retval = 1` (`cmd-queue.c:878-879`). (Note: when replaying commands via `source-file -`, parse-time argument errors like `too many arguments` are printed to stdout by `source-file`, whereas runtime `cmdq_error` messages go to stderr.)

| Error case | Command | Exit | Exact `stderr` | Source |
| --- | --- | --- | --- | --- |
| Unknown option | `set-option -g no-such-option 1` | 1 | `invalid option: no-such-option` | `cmd-set-option.c:269` |
| Ambiguous prefix | `set-option -g stat off` (also `default-`, `pane-c`) | 1 | `ambiguous option: stat` | `cmd-set-option.c:267` |
| Bad `STRING` (`IS_STYLE`) | `set-option -g status-style notastyle` | 1 | `invalid style: notastyle` | `options.c:1202` |
| Bad `STRING` (`IS_COLOUR`) | `set-option -gw cursor-colour notacolour` | 1 | `invalid colour: notacolour` | `options.c:1208` |
| Bad `STRING` (`pattern`) | `set-option -g default-size bogus` | 1 | `value is invalid: bogus` | `options.c:1196` (note: `fnmatch("[0-9]*x[0-9]*", ...)` accepts `0foox0bar`!) |
| Bad `STRING` (`default-shell`) | `set-option -g default-shell /nonexistent/sh` | 1 | `not a suitable shell: /nonexistent/sh` | `options.c:1192` |
| Bad `NUMBER` (non-numeric) | `set-option -s escape-time abc` | 1 | `value is invalid: abc` | `options.c:1319` |
| `NUMBER` below minimum | `set-option -s buffer-limit 0` / `escape-time -1` | 1 | `value is too small: 0` / `value is too small: -1` | `options.c:1319` |
| `NUMBER` above maximum | `set-option -g status-left-length 32768` / `escape-time 2147483648` | 1 | `value is too large: 32768` / `value is too large: 2147483648` | `options.c:1319` |
| Bad `KEY` | `set-option -g prefix NotAKey` | 1 | `bad key: NotAKey` | `options.c:1327` |
| Bad `COLOUR` | `set-option -g status-bg notacolour` / `pane-colours[0] notacolour` | 1 | `bad colour: notacolour` | `options.c:1334`, `options.c:617` |
| Bad `FLAG` | `set-option -s focus-events maybe` | 1 | `bad value: maybe` | `options.c:1231` |
| Bad `CHOICE` | `set-option -g status bogus` | 1 | `unknown value: bogus` | `options.c:1251` |
| Bad `COMMAND` (unknown / flag / syntax) | `set-option -s default-client-command no-such-cmd` / `"set-option -Z"` / `"%endif"` | 1 | `unknown command: no-such-cmd` / `command set-option: unknown flag -Z` / `syntax error` | `options.c:1347`, `options.c:581` |
| Missing value (non-flag/non-choice) | `set-option -s copy-command` (same for `NUMBER`, `KEY`, `COLOUR`, `COMMAND`, array, `@user`) | 1 | `empty value` | `options.c:1291`, `cmd-set-option.c:344,361` |
| `-o` on set option | `set-option -go repeat-time 300` / `set-option -o -t s0 repeat-time 200` | 1 | `already set: repeat-time` | `cmd-set-option.c:315` |
| Array index on non-array | `set-option -g status[0] off` / `set-option -s @u_srv[0] x` | 1 | `not an array: status[0]` / `not an array: @u_srv[0]` | `cmd-set-option.c:296` |
| Malformed array key (`[]`, overflow, unclosed) | `set-option -s user-keys[] a` | 1 | `ambiguous option: user-keys[]` *(or `invalid option:`!)* | **Upstream bug**: `options_match` (`options.c:829-830`) returns `NULL` without setting `*ambiguous = 0`, leaving stack variable `ambiguous` (`cmd-set-option.c:238`, `cmd-show-options.c:97`) uninitialized! |
| Bad target | `set-option -t nosuch display-time 1` / `-w -t s0:99 ...` / `-p -t %999 ...` | 1 | `no such session: nosuch` / `no such window: s0:99` / `no such pane: %999` | `options.c:1046,1057,1072` |
| Missing current target (no sessions) | `set-option -s base-index 1` / `set-option -s clock-mode-style 12` / `set-option -p allow-rename on` | 1 | `no current session` / `no current window` / `no current pane` | `options.c:1048,1059,1074` |
| **Option used at a scope it does not have** | `set-option -w -t s0:0 escape-time 33`, `set-option -s base-index 5`, `set-option -p -t %0 clock-mode-style 12`, `set-option -gp -t %0 scroll-on-clear off`, `set-window-option escape-time 44` | **0** | *(none — silently succeeds!)* | `options_scope_from_name` (`options.c:1036-1081`) **ignores `-s`, `-w`, and (for non-pane options) `-p` on all built-in options**, routing solely by `oe->scope` (plus `-g`, and `-p` only when `oe->scope == WINDOW\|PANE`, where `-p` overrides `-g`). Only `@` user options honor `-s`/`-w`/`-p`/`-g` (`options_scope_from_flags`, `options.c:1085-1137`). |

### Inputs That Caused the tmux Server to Exit

Recorded and not further investigated, per instructions:
- `set-option -s exit-unattached on` on a detached server with default `exit-empty on` (server exits when command client disconnects).
- `set-option -g destroy-unattached on` (and `keep-group`) on a detached server with default `exit-empty on` (destroys ungrouped sessions, then server exits).
- `set-option -s exit-empty on` on a server with no sessions (server exits when command client disconnects).
- `set-option -gU allow-rename` on a server with no sessions (client exits `1` with `server exited unexpectedly`, server exits immediately).

---

## 3. What to Avoid (272-Option Sweep)

### Methodology

Every one of the **272** entries in `options_table[]` (183 non-hooks + 89 built-in hooks) was tested one at a time on a fresh detached server (`new-session -d -s s0 "sleep 300"`, `new-window -d -t s0 "sleep 300"`, `split-window -d -t s0:0 "sleep 300"`, private `-L` socket, private empty `$HOME`, `EDITOR`/`VISUAL` unset):
1. Snapshot all 6 option trees (`-sH`, `-gH`, `-gwH`, `-H -t s0`, `-wH -t s0:0`, `-pH -t %0`), sessions, windows (name/size/layout), panes (size/position/title/dead), server child processes (`ps --ppid`), and files in `$HOME`.
2. Set the option to a valid non-default value derived from `options-table.c` (for hooks, `set-option -s @hook_fired "<name>"` so any hook execution mutates the server tree and is immediately caught).
3. Re-snapshot after 50ms.
4. Unset (`-su`/`-gu`/`-gwu`), re-snapshot after 50ms, then `kill-server` and re-check files.
5. Supplemented with targeted precondition probes: `history-file` without unset before `kill-server`, `exit-empty` with 0 sessions, `exit-unattached` with `exit-empty off` vs `on`, all 4 `destroy-unattached` choices, `automatic-rename` + `automatic-rename-format` with `#(...)` over `>500ms` (`NAME_INTERVAL`), `pane-scrollbars` + `-style` + `-position` + `pane-border-status`, `command-alias` shadowing `show-options`, `EDITOR=vim` startup override + unset, `renumber-windows`, `monitor-silence` over `1.5s`, and `command-error`.

### Direct Sweep Hits (12 of 272) + Precondition Hits

In the isolated single-option sweep, **260** options produced zero effects outside their own option entry and restored cleanly on unset; **12** produced immediate side effects:
- Server exit (2): `exit-unattached`, `destroy-unattached`
- Pane resize (2): `pane-border-status`, `pane-scrollbars`
- Pane renumbering (1): `pane-base-index`
- Unset did not restore startup value (1): `default-shell` (`/bin/bash` -> `/bin/sh`)
- Hooks fired during set/snapshot (6): `after-set-option`, `after-show-options`, `after-display-message`, `after-list-sessions`, `after-list-windows`, `after-list-panes`

Targeted precondition probes confirmed 9 more non-hook hazards (`exit-empty`, `history-file`, `command-alias`, `pane-scrollbars-style`, `pane-scrollbars-position`, `automatic-rename`, `automatic-rename-format`, `monitor-silence`, `window-size`, plus `default-command` on pane creation) and confirmed all remaining hooks (`command-error`, `alert-silence`, etc.) execute commands when their events fire.

### List A — Options to Leave Alone (105 of 272)

#### Non-hook options (16)

| Option | Reason |
| --- | --- |
| `command-alias` | SERVER/STRING(ARRAY) — expanded before built-in command lookup (`cmd.c:431-458`); an entry like `show-options=...` or `set-option=...` hijacks subsequent harness commands. Observed: `show-options` hijacked by `command-alias[0]`. |
| `exit-empty` | SERVER/FLAG — setting `on` on a server with no sessions (or once the last session exits) causes the server to exit immediately (`server.c:285-309`). Observed: server exited on sessionless server. |
| `exit-unattached` | SERVER/FLAG — setting `on` while `exit-empty` is `on` (default) causes a detached server to exit immediately when the command client disconnects (`server.c:285-309`). Observed: server exited after set. |
| `history-file` | SERVER/STRING — any value starting with `/` or `~/` causes `prompt_save_history` (`server.c:261`, `prompt-history.c:36-53,110-138`) to write a file on disk when the server exits. Observed: file created on `kill-server`. |
| `default-command` | SESSION/STRING — executed as a shell command inside any new pane created without an explicit command; unsafe if a harness creates panes after mutating options. |
| `default-shell` | SESSION/STRING — validated against the host filesystem via `checkshell` (`options.c:1191`, `tmux.c:98-107`: must start with `/`, be `X_OK`, basename != `tmux`); also global `-u` resets to compile-time `/bin/sh` instead of startup `$SHELL`/`passwd` (`tmux.c:540`). Observed: unset left `/bin/sh` instead of `/bin/bash`. |
| `destroy-unattached` | SESSION/CHOICE — setting `on` or `keep-group` causes `server_client_lost` -> `server_check_unattached` (`server-client.c:565`, `server-fn.c:530-561`) to destroy every ungrouped detached session when the command client disconnects, exiting the server if `exit-empty` is `on`. Observed: server exited on `on`; session destroyed on `on` and `keep-group`. |
| `automatic-rename` | WINDOW/FLAG — setting `on` marks active panes `PANE_CHANGED` (`options.c:1379-1386`), causing `check_window_name` (`names.c:54-105`) to rename windows asynchronously. |
| `automatic-rename-format` | WINDOW/STRING — expanded by `format_window_name` (`names.c:124-139`) without `FORMAT_NOJOBS`; any `#(...)` spawns a shell subprocess even on a detached server. Observed: `#(touch ...)` created file and renamed window. |
| `monitor-silence` | WINDOW/NUMBER — non-zero values start a real timer via `alerts_reset_all` (`options.c:1422-1423`, `alerts.c:43-49`) that sets `window_silence_flag` and fires `alert-silence` even on a detached server. Observed: flag set and hook fired after 1s. |
| `pane-base-index` | WINDOW/NUMBER — immediately renumbers existing panes' indices in all windows, invalidating positional targets like `s0:0.0`. Observed: layout indices `0,1` -> `1,2`. |
| `pane-border-status` | WINDOW\|PANE/CHOICE — `top`/`bottom` immediately invokes `layout_fix_panes` (`options.c:1437-1446`), resizing panes (height shrinks by 1 row, `pane_top` shifts on `top`). Observed: `%0` 80x12 -> 80x11, `%1` 80x24 -> 80x23. |
| `pane-scrollbars` | WINDOW/CHOICE — `on` immediately invokes `layout_fix_panes` (`options.c:1437-1451`), resizing panes (width shrinks by scrollbar width). Observed: panes 80 -> 79 columns. |
| `pane-scrollbars-style` | WINDOW\|PANE/STRING(STYLE) — invokes `layout_fix_panes` (`options.c:1452-1459`), resizing panes via `width=`/`pad=` whenever `pane-scrollbars` is active. Observed: `width=3,pad=1` shrank pane 79 -> 76 columns. |
| `pane-scrollbars-position` | WINDOW/CHOICE — invokes `layout_fix_panes` (`options.c:1437-1446`), shifting `pane_left` when `pane-scrollbars` is active. Observed: `left` shifted `pane_left` 0 -> 4. |
| `window-size` | WINDOW/CHOICE — triggers `recalculate_sizes` (`options.c:1471`, `resize.c:359-413`), resizing windows if an attached client exists or `manual_sx`/`manual_sy` differs from current window dimensions. |

#### Built-in hook options (89 — all `OPTIONS_TABLE_IS_HOOK` entries)

All 89 built-in hooks (`options-table.c:1927-2072`, type `COMMAND|IS_ARRAY|IS_HOOK`) execute arbitrary tmux commands when their event fires (`hooks.c:105-197`), including during `set-option` itself (`after-set-option`), during `show-options` dumps (`after-show-options`), on errors (`command-error`), and on routine queries/lifecycle events:

`after-bind-key`, `after-capture-pane`, `after-copy-mode`, `after-display-message`, `after-display-panes`, `after-kill-pane`, `after-list-buffers`, `after-list-clients`, `after-list-keys`, `after-list-panes`, `after-list-sessions`, `after-list-windows`, `after-load-buffer`, `after-lock-server`, `after-new-session`, `after-new-window`, `after-paste-buffer`, `after-pipe-pane`, `after-refresh-client`, `after-rename-session`, `after-rename-window`, `after-resize-pane`, `after-resize-window`, `after-save-buffer`, `after-select-layout`, `after-select-pane`, `after-select-window`, `after-send-keys`, `after-set-buffer`, `after-set-environment`, `after-set-hook`, `after-set-option`, `after-show-environment`, `after-show-messages`, `after-show-options`, `after-split-window`, `after-swap-window`, `after-unbind-key`, `alert-activity`, `alert-bell`, `alert-silence`, `client-active`, `client-attached`, `client-created`, `client-closed`, `client-detached`, `client-focus-in`, `client-focus-out`, `client-resized`, `client-session-changed`, `client-light-theme`, `client-dark-theme`, `command-error`, `marked-pane-changed`, `pane-activity`, `pane-bell`, `pane-command-finished`, `pane-command-started`, `pane-created`, `pane-died`, `pane-exited`, `pane-focus-in`, `pane-focus-out`, `pane-mode-changed`, `pane-mode-entered`, `pane-mode-exited`, `pane-moved`, `pane-prompt-closed`, `pane-prompt-opened`, `pane-resized`, `pane-set-clipboard`, `pane-shell-prompt`, `pane-title-changed`, `session-closed`, `session-created`, `session-added-to-group`, `session-renamed`, `session-removed-from-group`, `session-window-changed`, `window-created`, `window-closed`, `window-layout-changed`, `window-linked`, `window-pane-changed`, `window-renamed`, `window-resized`, `window-unzoomed`, `window-zoomed`, `window-unlinked`

### List B — Options Safe to Set at Random (167 of 272)

All 167 remaining non-hook options caused no server exit, hang, resize, rename, cross-option mutation, subprocess spawn, or file write when set to valid values and unset on a detached server (with `EDITOR` and `VISUAL` removed from the server environment):

- **SERVER (43)**: `backspace`, `buffer-limit`, `clear-on-attach`, `codepoint-widths`, `copy-command`, `default-client-command`, `default-terminal`, `editor`, `escape-time`, `extended-keys`, `extended-keys-format`, `focus-events`, `get-clipboard`, `input-buffer-size`, `message-limit`, `prefix-timeout`, `prompt-history-limit`, `set-clipboard`, `terminal-overrides`, `terminal-features`, `theme`, `dark-theme-black`, `dark-theme-white`, `dark-theme-light-grey`, `dark-theme-dark-grey`, `dark-theme-green`, `dark-theme-yellow`, `dark-theme-red`, `dark-theme-blue`, `dark-theme-cyan`, `dark-theme-magenta`, `light-theme-black`, `light-theme-white`, `light-theme-light-grey`, `light-theme-dark-grey`, `light-theme-green`, `light-theme-yellow`, `light-theme-red`, `light-theme-blue`, `light-theme-cyan`, `light-theme-magenta`, `user-keys`, `variation-selector-always-wide`
- **SESSION (49)**: `activity-action`, `assume-paste-time`, `base-index`, `bell-action`, `default-size`, `detach-on-destroy`, `display-time`, `focus-follows-mouse`, `history-limit`, `initial-repeat-time`, `key-table`, `lock-after-time`, `lock-command`, `message-command-style`, `message-format`, `message-line`, `message-style`, `mouse`, `prefix`, `prefix2`, `renumber-windows`, `repeat-time`, `set-titles`, `set-titles-string`, `silence-action`, `status`, `status-bg`, `status-fg`, `status-format`, `status-interval`, `status-justify`, `status-keys`, `status-left`, `status-left-length`, `status-left-style`, `status-position`, `status-right`, `status-right-length`, `status-right-style`, `status-style`, `prompt-cursor-colour`, `prompt-command-cursor-colour`, `prompt-cursor-style`, `prompt-command-cursor-style`, `update-environment`, `visual-activity`, `visual-bell`, `visual-silence`, `word-separators`
- **WINDOW (55)**: `menu-style`, `menu-selected-style`, `menu-border-style`, `menu-border-lines`, `pane-status-current-style`, `pane-status-style`, `session-status-current-style`, `session-status-style`, `aggressive-resize`, `clock-mode-colour`, `clock-mode-style`, `display-panes-active-colour`, `display-panes-border-style`, `display-panes-colour`, `display-panes-format`, `display-panes-time`, `copy-mode-match-style`, `copy-mode-current-match-style`, `copy-mode-mark-style`, `copy-mode-position-style`, `copy-mode-selection-style`, `copy-mode-current-line-number-style`, `copy-mode-current-line-style`, `copy-mode-line-number-style`, `copy-mode-line-numbers`, `fill-character`, `main-pane-height`, `main-pane-width`, `mode-keys`, `mode-style`, `monitor-activity`, `monitor-bell`, `other-pane-height`, `other-pane-width`, `pane-border-indicators`, `pane-scrollbars-timeout`, `popup-style`, `popup-border-style`, `popup-border-lines`, `tiled-layout-max-columns`, `tree-mode-border-style`, `tree-mode-preview-style`, `tree-mode-selection-style`, `window-pane-current-status-format`, `window-pane-status-format`, `window-status-activity-style`, `window-status-bell-style`, `window-status-current-format`, `window-status-current-style`, `window-status-format`, `window-status-last-style`, `window-status-separator`, `window-status-style`, `wrap-search`, `xterm-keys`
- **WINDOW|PANE (20)**: `cursor-colour`, `cursor-style`, `allow-passthrough`, `allow-rename`, `allow-set-title`, `alternate-screen`, `copy-mode-position-format`, `pane-active-border-style`, `pane-border-format`, `pane-border-lines`, `pane-border-style`, `pane-colours`, `remain-on-exit`, `remain-on-exit-format`, `scroll-on-clear`, `switch-mode-match-style`, `synchronize-panes`, `tree-mode-preview-format`, `window-active-style`, `window-style`

Notes for a harness using List B:
- Drop `EDITOR` and `VISUAL` from the server environment so `editor`, `status-keys`, and `mode-keys` start at compile-time defaults (`/usr/bin/vi`, `emacs`, `emacs`) and restore cleanly on `-u`.
- `base-index`, `default-size`, `renumber-windows`, and `remain-on-exit` do not affect existing objects on `set-option`, but alter subsequent `new-window`/`kill-window`/pane-exit behavior; leave them fixed if the harness also tests layout/window creation.
- `history-limit` trims existing pane scrollback (`session.c:825-847`), `codepoint-widths` rebuilds `utf8_width_cache` (`utf8.c:430-435`), and `input-buffer-size` updates `input_buffer_size` (`input.c:3513-3517`; minimum `1048576`). None affects option trees, layout, files, or processes.
- `copy-command`, `lock-command`, `editor`, and `default-client-command` are passive on a detached server unless copy/lock/edit/attach actions are invoked.

---

## 4. Round Trip

Test: build a server (`s0`, 2 windows `w0`/`w1`, 2 panes `%0`/`%2` in `w0`), dump all trees (`show-options -sH`, `-gH`, `-gwH`, `-H -t s0`, `-wH -t s0:0`, `-wH -t s0:1`, `-pH -t %0`, `-pH -t %2`, `-pH -t %1`), build a fresh server with the same topology, and replay every dumped line as `set-option <scope-flags> <line>` via `tmux source-file -`.

### Results

- **Fresh default server (without `-H`)**: **second dump is byte-identical**, but replay produces **3 errors** (`empty value` on `codepoint-widths`, `user-keys`, `pane-colours`). The dumps match only by coincidence because those arrays start empty on the fresh server.
- **Fresh default server (with `-H`)**: **second dump is byte-identical**, but replay produces **92 errors** (`empty value` on the same 3 arrays + all 89 empty built-in hooks).
- **Populated server with non-default values**: **NOT byte-identical**. Seven distinct mechanisms break round-tripping:

| # | Mechanism | Example in dump 1 | What happens on `source-file -` replay | Dump 2 result |
| --- | --- | --- | --- | --- |
| 1 | **Empty arrays** | `command-alias` (after `set -s command-alias ""`), `update-environment` (child `s0` emptied) | `set-option -s command-alias` fails with `empty value` (rc=1). | Global keeps default `command-alias[0..5]`; child `s0` loses its empty override and inherits global. |
| 2 | **Shortened default arrays** | Only `command-alias[0] ...` present | Replaying `[0]` leaves default `[1..5]` intact on fresh server. | Extra `[1..5]` entries remain unless the array is cleared (`""`) first. |
| 3 | **`OPTIONS_TABLE_COMMAND` unquoted** | `default-client-command display-message "hi there" ; list-sessions`, `alert-bell[0] display-message bell ; list-sessions` | Not `option_is_string`, so printed unquoted. Multi-word commands fail with `command set-option: too many arguments (need at most 2)`; `;` splits the command list and **executes** the trailing command (`list-sessions`) on the fresh server! | Option stays at default (`new-session` / empty hook). |
| 4 | **`OPTIONS_TABLE_COLOUR` `#rrggbb` unquoted** | `status-bg #ff00aa`, `pane-colours[0] #ff00aa` | Not `option_is_string`, so `#ff00aa` is printed unquoted; `source-file` treats `#...` as a **comment**, failing with `empty value` (rc=1). | Option stays at default (`default` / empty). |
| 5 | **`OPTIONS_TABLE_KEY` syntax chars unquoted** | `prefix #`, `prefix ;`, `prefix '`, `prefix "`, `prefix \` | Not `option_is_string`; `#` is a comment (`empty value`), `;` is a separator (`empty value`), `'`/`"` parse as empty string (`bad key: `), `\` is line continuation (`empty value`). | `prefix` stays `C-b`. |
| 6 | **`args_escape` single-quote + `vis` double-escape bug** | `@bs_dq 'a"b\\c'`, `@dquote_nl 'a"b\nc'`, `@dquote_tab 'a"b\tb'`, `@dquote_nonutf8 'a"\377'` | When a string contains `"` AND (`\`, `\n`, `\t`, control byte, or non-UTF-8 byte) with NO char from ` #';${}%`, `args_escape` (`arguments.c:617-635`) chooses single quotes `'...'` while still applying `utf8_stravis`. tmux's parser does **not** unescape backslashes inside single quotes, so `\\`, `\n`, `\t`, `\377` are stored literally! | Doubles backslashes / corrupts escapes: `@bs_dq 'a"b\\\\c'`, `@dquote_nl 'a"b\\nc'`, `@dquote_nonutf8 'a"\\377'`. |
| 7 | **User hooks (`set-hook`) & format-containing `@` names** | `@uhook "display-message uh"` | Replaying via `set-option` does not call `hooks_add_event`, turning a user hook into a plain user option (visible without `-H`). Unquoted `@` names containing spaces or `#{...}` are split or format-expanded on replay (`cmd-set-option.c:252`). | Visibility under `-H` vs non-`-H` (or option name) differs. |

Note: strings with `~ foo` (`"\~ foo"`), `$FOO` (`"\$FOO"`), `a\b` (`a\\b`), `a\nb` (`a\nb`), `a<0xff>b` (`a\377b`), and `word-separators` DO round-trip cleanly through `source-file -` because tmux unescapes backslashes in both unquoted and double-quoted tokens (only the single-quoted `"` + `\`/ctrl case in #6 breaks).

---

## 5. Observer Script (`compat/options_observe.py`)

Implemented in `compat/options_observe.py` (standard library only, no comments, no docstrings).

### Invocation & Input Format

```bash
python3 compat/options_observe.py [--tmux /path/to/tmux] input.json
```

Passing `-` reads the JSON input from stdin. Input JSON object:
- `"setup"` (optional, default `[]`): list of `argv` arrays run after starting the private server (`-u -S <tmpdir>/tmux.sock -f /dev/null`). The server boots with `start-server ; set-option -s exit-empty off` so sessionless setups survive; if `setup` creates at least one session and does not explicitly reference `exit-empty`, `set-option -su exit-empty` restores `exit-empty` to its clean default (`on`) before step 1.
- `"steps"`: list of `{"argv": [...]}` objects. Each `argv` element is a UTF-8 `str`, or `{"hex": "<hex>"}` to pass arbitrary raw non-UTF-8 bytes in an argument.
- `"dump"` (optional): list of tree specs chosen from `"server"`, `"global-session"`, `"global-window"`, `"session:<target>"`, `"window:<target>"`, `"pane:<target>"`.

### Output Format & Non-UTF-8 Byte Encoding

For each step, `options_observe.py` runs `tmux -u -N -S <sock> -f /dev/null <argv>` and prints:
1. One JSON line: `{"exit": <int>, "stdout": "<str>", "stderr": "<str>"}`.
2. Liveness check via `tmux -u -N ... show-options -sv exit-empty`. If the server is gone, prints `{"server_gone": true}` and stops immediately.
3. Otherwise, when `"dump"` is present, prints one JSON line `{"dump": {<spec>: "<show-options output>", ...}}` where each tree is read without `-A` and with `-H` (`-sH`, `-gH`, `-gwH`, `-H -t <target>`, `-wH -t <target>`, `-pH -t <target>`). If a target no longer exists while the server is still alive, its value is `null`.

**Non-UTF-8 byte encoding (`encode_output`)**: raw `stdout`/`stderr` bytes are decoded with Python's `utf-8` + `surrogateescape`; every valid UTF-8 character (including ASCII and multi-byte Unicode) is emitted verbatim as a Unicode character in the JSON string, while every byte `0x80..0xff` that is not part of a valid UTF-8 sequence (mapped to lone surrogate `U+DC80..U+DCFF`) is emitted as the 4-character lowercase escape `\xNN` (e.g. raw `b"a\xffb"` -> `"a\\xffb"`). Literal `\` in valid UTF-8 output is not doubled so `show-options` output stays verbatim.

`EDITOR`, `VISUAL`, `TMUX`, `TMUX_PANE`, `ZZ_*`, and secret-like environment variables are stripped before launching tmux, and `finally:` always runs `kill-server` on the private socket and deletes the temporary directory.

### `server_gone` Verification Runs on the Box

1. `setup`: `new-session -d -s s0 "sleep 60"`, step 1: `["set-option", "-s", "exit-unattached", "on"]`, step 2: `["show-options", "-s", "exit-unattached"]`, `dump: ["server"]`:
   ```json
   {"exit": 0, "stdout": "", "stderr": ""}
   {"server_gone": true}
   ```
2. `setup`: `[]`, step 1: `["set-option", "-gU", "allow-rename"]`, step 2: `["show-options", "-s", "exit-empty"]`, `dump: ["server"]`:
   ```json
   {"exit": 1, "stdout": "", "stderr": "server exited unexpectedly\n"}
   {"server_gone": true}
   ```

---

## 6. 197-Step Box Run Table (`compat/options_observe.py`)

Setup: `new-session -d -s s0 -n w0 "sleep 300"`, `new-window -d -t s0 -n w1 "sleep 300"`, `split-window -d -t s0:0 "sleep 300"`.
Dump after every step: `["server", "global-session", "global-window", "session:s0", "window:s0:0", "pane:%0"]`.
Executed on the box with `python3 compat/options_observe.py --tmux /usr/local/bin/tmux -` (394 JSONL output lines, exit 0).

| # | Case | Command (`argv`) | Exit | `stdout` | `stderr` | Trees changed in `dump` |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | read server (-s) | `show-options -s` | 0 | (54 lines) `backspace C-?` ... `variation-selector-always-wide on` | *(empty)* | - |
| 2 | read server+hooks (-sH) | `show-options -sH` | 0 | (54 lines) `backspace C-?` ... `variation-selector-always-wide on` | *(empty)* | - |
| 3 | read server+inherited (-sA) | `show-options -sA` | 0 | (54 lines) `backspace C-?` ... `variation-selector-always-wide on` | *(empty)* | - |
| 4 | read global session (-g) | `show-options -g` | 0 | (66 lines) `activity-action other` ... `` word-separators "!\"#$%&'()*+,-./:;<=>?@[\\]^`{\|}~... `` | *(empty)* | - |
| 5 | read global session+hooks (-gH) | `show-options -gH` | 0 | (128 lines) `activity-action other` ... `window-unlinked` | *(empty)* | - |
| 6 | read global window (-gw) | `show-options -gw` | 0 | (84 lines) `cursor-colour ''` ... `xterm-keys on` | *(empty)* | - |
| 7 | read global window+hooks (-gwH) | `show-options -gwH` | 0 | (111 lines) `cursor-colour ''` ... `window-zoomed` | *(empty)* | - |
| 8 | read global window via showw | `show-window-options -g` | 0 | (84 lines) `cursor-colour ''` ... `xterm-keys on` | *(empty)* | - |
| 9 | read session s0 (empty) | `show-options -t s0` | 0 | *(empty)* | *(empty)* | - |
| 10 | read session s0+inherited (-A) | `show-options -A -t s0` | 0 | (66 lines) `activity-action* other` ... `` word-separators* "!\"#$%&'()*+,-./:;<=>?@[\\]^`{\|}... `` | *(empty)* | - |
| 11 | read session s0+hooks (-H) | `show-options -H -t s0` | 0 | *(empty)* | *(empty)* | - |
| 12 | read session s0+inherited+hooks (-AH) | `show-options -AH -t s0` | 0 | (128 lines) `activity-action* other` ... `window-unlinked*` | *(empty)* | - |
| 13 | read window s0:0 | `show-options -w -t s0:0` | 0 | `automatic-rename off` | *(empty)* | - |
| 14 | read window s0:0+inherited (-wA) | `show-options -wA -t s0:0` | 0 | (84 lines) `cursor-colour* ''` ... `xterm-keys* on` | *(empty)* | - |
| 15 | read window s0:0+hooks (-wH) | `show-options -wH -t s0:0` | 0 | `automatic-rename off` | *(empty)* | - |
| 16 | read window s0:0+inherited+hooks (-wAH) | `show-options -wAH -t s0:0` | 0 | (111 lines) `cursor-colour* ''` ... `window-zoomed*` | *(empty)* | - |
| 17 | read window s0:1 | `show-options -w -t s0:1` | 0 | `automatic-rename off` | *(empty)* | - |
| 18 | read pane %0 (empty) | `show-options -p -t %0` | 0 | *(empty)* | *(empty)* | - |
| 19 | read pane %0+inherited (-pA) | `show-options -pA -t %0` | 0 | (22 lines) `cursor-colour* ''` ... `window-style* default` | *(empty)* | - |
| 20 | read pane %0+hooks (-pH) | `show-options -pH -t %0` | 0 | *(empty)* | *(empty)* | - |
| 21 | read pane %0+inherited+hooks (-pAH) | `show-options -pAH -t %0` | 0 | (41 lines) `cursor-colour* ''` ... `pane-title-changed*` | *(empty)* | - |
| 22 | read pane %2 (empty) | `show-options -p -t %2` | 0 | *(empty)* | *(empty)* | - |
| 23 | read value-only server (-sv) | `show-options -sv escape-time` | 0 | `10` | *(empty)* | - |
| 24 | read value-only unset session (-v) | `show-options -v -t s0 display-time` | 0 | *(empty)* | *(empty)* | - |
| 25 | read value-only inherited (-Av) | `show-options -Av -t s0 display-time` | 0 | `750` | *(empty)* | - |
| 26 | read quiet unknown (-q) | `show-options -q no-such-option` | 0 | *(empty)* | *(empty)* | - |
| 27 | read quiet bad target (-q -t) | `show-options -q -t nosuch` | 0 | *(empty)* | *(empty)* | - |
| 28 | read quiet ambiguous (-sq) | `show-options -sq stat` | 0 | *(empty)* | *(empty)* | - |
| 29 | set plain string | `set-option -s copy-command "xclip -in"` | 0 | *(empty)* | *(empty)* | server |
| 30 | show plain string | `show-options -s copy-command` | 0 | `copy-command "xclip -in"` | *(empty)* | - |
| 31 | show plain string (-sv) | `show-options -sv copy-command` | 0 | `xclip -in` | *(empty)* | - |
| 32 | set style string | `set-option -g status-style bg=red,fg=white,bold` | 0 | *(empty)* | *(empty)* | global-session |
| 33 | show style string | `show-options -g status-style` | 0 | `status-style bg=red,fg=white,bold` | *(empty)* | - |
| 34 | set IS_COLOUR string | `set-option -gw cursor-colour #FF00aa` | 0 | *(empty)* | *(empty)* | global-window |
| 35 | show IS_COLOUR string | `show-options -gw cursor-colour` | 0 | `cursor-colour "#FF00aa"` | *(empty)* | - |
| 36 | set number | `set-option -s escape-time 25` | 0 | *(empty)* | *(empty)* | server |
| 37 | show number | `show-options -s escape-time` | 0 | `escape-time 25` | *(empty)* | - |
| 38 | set key C-a | `set-option -g prefix C-a` | 0 | *(empty)* | *(empty)* | global-session |
| 39 | show key | `show-options -g prefix` | 0 | `prefix C-a` | *(empty)* | - |
| 40 | set key None | `set-option -g prefix2 None` | 0 | *(empty)* | *(empty)* | - |
| 41 | set key BSpace | `set-option -s backspace BSpace` | 0 | *(empty)* | *(empty)* | server |
| 42 | show key BSpace | `show-options -s backspace` | 0 | `backspace BSpace` | *(empty)* | - |
| 43 | set colour color196 | `set-option -g status-bg color196` | 0 | *(empty)* | *(empty)* | global-session |
| 44 | show colour color196 | `show-options -g status-bg` | 0 | `status-bg colour196` | *(empty)* | - |
| 45 | set colour #FF00AA | `set-option -g status-bg #FF00AA` | 0 | *(empty)* | *(empty)* | global-session |
| 46 | show colour #FF00AA | `show-options -g status-bg` | 0 | `status-bg #ff00aa` | *(empty)* | - |
| 47 | set colour themeblue | `set-option -g status-bg themeblue` | 0 | *(empty)* | *(empty)* | global-session |
| 48 | show colour themeblue | `show-options -g status-bg` | 0 | `status-bg themeblue` | *(empty)* | - |
| 49 | set flag 1 | `set-option -s focus-events 1` | 0 | *(empty)* | *(empty)* | server |
| 50 | show flag on | `show-options -s focus-events` | 0 | `focus-events on` | *(empty)* | - |
| 51 | set flag no | `set-option -s focus-events no` | 0 | *(empty)* | *(empty)* | server |
| 52 | show flag off | `show-options -s focus-events` | 0 | `focus-events off` | *(empty)* | - |
| 53 | set choice status 2 | `set-option -g status 2` | 0 | *(empty)* | *(empty)* | global-session |
| 54 | show choice | `show-options -g status` | 0 | `status 2` | *(empty)* | - |
| 55 | set command multi | `set-option -s default-client-command "display-message \"hi there\" ; list-sessions"` | 0 | *(empty)* | *(empty)* | server |
| 56 | show command multi | `show-options -s default-client-command` | 0 | `default-client-command display-message "hi there" ; list-sessions` | *(empty)* | - |
| 57 | show command multi (-sv) | `show-options -sv default-client-command` | 0 | `display-message "hi there" ; list-sessions` | *(empty)* | - |
| 58 | set array num leading 0 | `set-option -s user-keys[007] "abc def"` | 0 | *(empty)* | *(empty)* | server |
| 59 | set array named beta | `set-option -s user-keys[beta] val2` | 0 | *(empty)* | *(empty)* | server |
| 60 | set array named alpha | `set-option -s user-keys[alpha] val1` | 0 | *(empty)* | *(empty)* | server |
| 61 | set array num 2 | `set-option -s user-keys[2] val0` | 0 | *(empty)* | *(empty)* | server |
| 62 | show array sorted | `show-options -s user-keys` | 0 | (4 lines) `user-keys[2] val0` ... `user-keys[beta] val2` | *(empty)* | - |
| 63 | show array values (-sv) | `show-options -sv user-keys` | 0 | (4 lines) `val0` ... `val2` | *(empty)* | - |
| 64 | show array missing key [99] | `show-options -s user-keys[99]` | 0 | `user-keys[99] ''` | *(empty)* | - |
| 65 | show array missing key (-sv) | `show-options -sv user-keys[99]` | 0 | *(blank line)* | *(empty)* | - |
| 66 | set colour array [0] | `set-option -gw pane-colours[0] #112233` | 0 | *(empty)* | *(empty)* | global-window |
| 67 | set colour array [foo] | `set-option -gw pane-colours[foo] color42` | 0 | *(empty)* | *(empty)* | global-window |
| 68 | show colour array | `show-options -gw pane-colours` | 0 | `pane-colours[0] #112233<LF>pane-colours[foo] colour42` | *(empty)* | - |
| 69 | show empty array | `show-options -s codepoint-widths` | 0 | `codepoint-widths` | *(empty)* | - |
| 70 | show empty array (-sv) | `show-options -sv codepoint-widths` | 0 | *(empty)* | *(empty)* | - |
| 71 | quote empty | `set-option -s @q ""` | 0 | *(empty)* | *(empty)* | server |
| 72 | show quote empty | `show-options -s @q` | 0 | `@q ''` | *(empty)* | - |
| 73 | quote spaces | `set-option -s @q "hello world"` | 0 | *(empty)* | *(empty)* | server |
| 74 | show quote spaces | `show-options -s @q` | 0 | `@q "hello world"` | *(empty)* | - |
| 75 | quote single quote | `set-option -s @q "it's"` | 0 | *(empty)* | *(empty)* | server |
| 76 | show quote single quote | `show-options -s @q` | 0 | `@q "it's"` | *(empty)* | - |
| 77 | quote double quote | `set-option -s @q "say \"hi\""` | 0 | *(empty)* | *(empty)* | server |
| 78 | show quote double quote | `show-options -s @q` | 0 | `@q "say \"hi\""` | *(empty)* | - |
| 79 | quote both quotes | `set-option -s @q "a'b\"c"` | 0 | *(empty)* | *(empty)* | server |
| 80 | show quote both quotes | `show-options -s @q` | 0 | `@q "a'b\"c"` | *(empty)* | - |
| 81 | quote hash | `set-option -s @q #foo` | 0 | *(empty)* | *(empty)* | server |
| 82 | show quote hash | `show-options -s @q` | 0 | `@q "#foo"` | *(empty)* | - |
| 83 | quote backslash | `set-option -s @q a\b` | 0 | *(empty)* | *(empty)* | server |
| 84 | show quote backslash | `show-options -s @q` | 0 | `@q a\\b` | *(empty)* | - |
| 85 | quote dquote+backslash | `set-option -s @q "a\"b\\c"` | 0 | *(empty)* | *(empty)* | server |
| 86 | show quote dquote+backslash | `show-options -s @q` | 0 | `@q 'a"b\\c'` | *(empty)* | - |
| 87 | quote newline | `set-option -s @q "a\nb"` | 0 | *(empty)* | *(empty)* | server |
| 88 | show quote newline | `show-options -s @q` | 0 | `@q a\nb` | *(empty)* | - |
| 89 | quote tab | `set-option -s @q "a\tb"` | 0 | *(empty)* | *(empty)* | server |
| 90 | show quote tab | `show-options -s @q` | 0 | `@q a\tb` | *(empty)* | - |
| 91 | quote tilde+space | `set-option -s @q "~ foo"` | 0 | *(empty)* | *(empty)* | server |
| 92 | show quote tilde+space | `show-options -s @q` | 0 | `@q "\~ foo"` | *(empty)* | - |
| 93 | quote dollar var | `set-option -s @q $HOME` | 0 | *(empty)* | *(empty)* | server |
| 94 | show quote dollar var | `show-options -s @q` | 0 | `@q "\$HOME"` | *(empty)* | - |
| 95 | quote semicolon | `set-option -s @q a;b` | 0 | *(empty)* | *(empty)* | server |
| 96 | show quote semicolon | `show-options -s @q` | 0 | `@q "a;b"` | *(empty)* | - |
| 97 | quote UTF-8 | `set-option -s @q "café 日本語"` | 0 | *(empty)* | *(empty)* | server |
| 98 | show quote UTF-8 | `show-options -s @q` | 0 | `@q "café 日本語"` | *(empty)* | - |
| 99 | quote non-UTF-8 raw | `set-option -s @q hex:61ff62` | 0 | *(empty)* | *(empty)* | server |
| 100 | show quote non-UTF-8 | `show-options -s @q` | 0 | `@q a\377b` | *(empty)* | - |
| 101 | show quote non-UTF-8 (-sv) | `show-options -sv @q` | 0 | `a\xffb` | *(empty)* | - |
| 102 | set user opt server (-s) | `set-option -s @u_srv srv` | 0 | *(empty)* | *(empty)* | server |
| 103 | set user opt global-sess (-g) | `set-option -g @u_gs gs` | 0 | *(empty)* | *(empty)* | global-session |
| 104 | set user opt global-win (-gw) | `set-option -gw @u_gw gw` | 0 | *(empty)* | *(empty)* | global-window |
| 105 | set user opt session (-t) | `set-option -t s0 @u_s0 s0` | 0 | *(empty)* | *(empty)* | session:s0 |
| 106 | set user opt window (-w -t) | `set-option -w -t s0:0 @u_w0 w0` | 0 | *(empty)* | *(empty)* | window:s0:0 |
| 107 | set user opt pane (-p -t) | `set-option -p -t %0 @u_p0 p0` | 0 | *(empty)* | *(empty)* | pane:%0 |
| 108 | show inherited user opt without -A (err) | `show-options -t s0 @u_gs` | 1 | *(empty)* | `invalid option: @u_gs` | - |
| 109 | show inherited user opt with -A | `show-options -A -t s0 @u_gs` | 0 | `@u_gs* gs` | *(empty)* | - |
| 110 | show inherited empty array single (-pA) | `show-options -pA -t %0 pane-bell` | 0 | `pane-bell` | *(empty)* | - |
| 111 | append style with sep (-ga) | `set-option -ga status-style underscore` | 0 | *(empty)* | *(empty)* | global-session |
| 112 | show appended style | `show-options -g status-style` | 0 | `status-style bg=red,fg=white,bold,underscore` | *(empty)* | - |
| 113 | append unset child overwrites (-a -t) | `set-option -a -t s0 status-left CHILD` | 0 | *(empty)* | *(empty)* | session:s0 |
| 114 | show appended unset child | `show-options -t s0 status-left` | 0 | `status-left CHILD` | *(empty)* | - |
| 115 | append user opt (-sa) | `set-option -sa @u_srv _tail` | 0 | *(empty)* | *(empty)* | server |
| 116 | show appended user opt | `show-options -s @u_srv` | 0 | `@u_srv srv_tail` | *(empty)* | - |
| 117 | format value (-F) | `set-option -F -t s0 @fmt #{session_name}:#{window_name}` | 0 | *(empty)* | *(empty)* | session:s0 |
| 118 | show formatted value | `show-options -t s0 @fmt` | 0 | `@fmt s0:w0` | *(empty)* | - |
| 119 | format name without -F | `set-option -t s0 @dyn_#{session_name} ok` | 0 | *(empty)* | *(empty)* | session:s0 |
| 120 | show format-named opt | `show-options -t s0 @dyn_s0` | 0 | `@dyn_s0 ok` | *(empty)* | - |
| 121 | only-if-unset child succeeds (-o) | `set-option -o -t s0 repeat-time 100` | 0 | *(empty)* | *(empty)* | session:s0 |
| 122 | only-if-unset child fails (-o) | `set-option -o -t s0 repeat-time 200` | 1 | *(empty)* | `already set: repeat-time` | - |
| 123 | only-if-unset global builtin fails (-go) | `set-option -go repeat-time 300` | 1 | *(empty)* | `already set: repeat-time` | - |
| 124 | quiet unknown (-sq) | `set-option -sq no-such-opt 1` | 0 | *(empty)* | *(empty)* | - |
| 125 | quiet ambiguous (-sq) | `set-option -sq stat off` | 0 | *(empty)* | *(empty)* | - |
| 126 | quiet bad target (-q -t) | `set-option -q -t nosuch display-time 1` | 0 | *(empty)* | *(empty)* | - |
| 127 | quiet already set (-qo) | `set-option -qo -t s0 repeat-time 200` | 0 | *(empty)* | *(empty)* | - |
| 128 | quiet does NOT hide bad val (-sq) | `set-option -sq escape-time abc` | 1 | *(empty)* | `value is invalid: abc` | - |
| 129 | quiet does NOT hide not-array (-sq) | `set-option -sq escape-time[0] 1` | 1 | *(empty)* | `not an array: escape-time[0]` | - |
| 130 | quiet does NOT hide empty val (-sq) | `set-option -sq escape-time` | 1 | *(empty)* | `empty value` | - |
| 131 | unset child (-u) | `set-option -u -t s0 repeat-time` | 0 | *(empty)* | *(empty)* | session:s0 |
| 132 | unset global resets to default (-su) | `set-option -su escape-time` | 0 | *(empty)* | *(empty)* | server |
| 133 | show reset global | `show-options -s escape-time` | 0 | `escape-time 10` | *(empty)* | - |
| 134 | unset global user opt (-su) | `set-option -su @q` | 0 | *(empty)* | *(empty)* | server |
| 135 | unset single array key (-su) | `set-option -su user-keys[2]` | 0 | *(empty)* | *(empty)* | server |
| 136 | setup -U window | `set-option -w -t s0:0 allow-rename on` | 0 | *(empty)* | *(empty)* | window:s0:0 |
| 137 | setup -U pane %0 | `set-option -p -t %0 allow-rename off` | 0 | *(empty)* | *(empty)* | pane:%0 |
| 138 | setup -U pane %2 | `set-option -p -t %2 allow-rename on` | 0 | *(empty)* | *(empty)* | - |
| 139 | unset window+panes (-U -w) | `set-option -U -w -t s0:0 allow-rename` | 0 | *(empty)* | *(empty)* | window:s0:0, pane:%0 |
| 140 | verify -U cleared pane %0 | `show-options -p -t %0 allow-rename` | 0 | *(empty)* | *(empty)* | - |
| 141 | verify -U cleared pane %2 | `show-options -p -t %2 allow-rename` | 0 | *(empty)* | *(empty)* | - |
| 142 | setup -Uo bug | `set-option -w -t s0:0 allow-rename on` | 0 | *(empty)* | *(empty)* | window:s0:0 |
| 143 | unset -Uo fails already set | `set-option -Uo -w -t s0:0 allow-rename` | 1 | *(empty)* | `already set: allow-rename` | - |
| 144 | set session hook | `set-option -g alert-bell[0] "display-message bell-g"` | 0 | *(empty)* | *(empty)* | global-session |
| 145 | set window hook | `set-option -w -t s0:0 window-renamed[0] "display-message wr-w0"` | 0 | *(empty)* | *(empty)* | window:s0:0 |
| 146 | set pane hook | `set-option -p -t %0 pane-bell[0] "display-message pb-p0"` | 0 | *(empty)* | *(empty)* | pane:%0 |
| 147 | set user hook via set-hook | `set-hook -g @uhook "display-message uh"` | 0 | *(empty)* | *(empty)* | global-session |
| 148 | show-hooks global | `show-hooks -g` | 0 | (63 lines) `@uhook "display-message uh"` ... `window-unlinked` | *(empty)* | - |
| 149 | toggle flag missing value | `set-option -s focus-events` | 0 | *(empty)* | *(empty)* | server |
| 150 | toggle flag empty string | `set-option -s focus-events ""` | 0 | *(empty)* | *(empty)* | server |
| 151 | toggle choice >=2 noop | `set-option -g status` | 0 | *(empty)* | *(empty)* | - |
| 152 | set choice on then toggle | `set-option -g status on` | 0 | *(empty)* | *(empty)* | global-session |
| 153 | toggle choice <2 flips | `set-option -g status` | 0 | *(empty)* | *(empty)* | global-session |
| 154 | US spelling alias cursor-color | `set-option -gw cursor-color green` | 0 | *(empty)* | *(empty)* | global-window |
| 155 | err unknown option | `set-option -g no-such-option 1` | 1 | *(empty)* | `invalid option: no-such-option` | - |
| 156 | err ambiguous stat | `set-option -g stat off` | 1 | *(empty)* | `ambiguous option: stat` | - |
| 157 | err ambiguous default- | `set-option -s default- x` | 1 | *(empty)* | `ambiguous option: default-` | - |
| 158 | err ambiguous pane-c | `set-option -gw pane-c red` | 1 | *(empty)* | `ambiguous option: pane-c` | - |
| 159 | err bad style | `set-option -g status-style notastyle` | 1 | *(empty)* | `invalid style: notastyle` | - |
| 160 | err bad IS_COLOUR | `set-option -gw cursor-colour notacolour` | 1 | *(empty)* | `invalid colour: notacolour` | - |
| 161 | err bad pattern default-size | `set-option -g default-size bogus` | 1 | *(empty)* | `value is invalid: bogus` | - |
| 162 | quirk pattern glob 0foox0bar | `set-option -g default-size 0foox0bar` | 0 | *(empty)* | *(empty)* | global-session |
| 163 | err bad default-shell | `set-option -g default-shell /nonexistent/sh` | 1 | *(empty)* | `not a suitable shell: /nonexistent/sh` | - |
| 164 | err bad number non-numeric | `set-option -s escape-time abc` | 1 | *(empty)* | `value is invalid: abc` | - |
| 165 | err number too small min=1 | `set-option -s buffer-limit 0` | 1 | *(empty)* | `value is too small: 0` | - |
| 166 | err number too small neg | `set-option -s escape-time -1` | 1 | *(empty)* | `value is too small: -1` | - |
| 167 | err number too large SHRT_MAX | `set-option -g status-left-length 32768` | 1 | *(empty)* | `value is too large: 32768` | - |
| 168 | err number too large INT_MAX | `set-option -s escape-time 2147483648` | 1 | *(empty)* | `value is too large: 2147483648` | - |
| 169 | err bad key | `set-option -g prefix NotAKey` | 1 | *(empty)* | `bad key: NotAKey` | - |
| 170 | err bad colour | `set-option -g status-bg notacolour` | 1 | *(empty)* | `bad colour: notacolour` | - |
| 171 | err bad colour array | `set-option -gw pane-colours[0] notacolour` | 1 | *(empty)* | `bad colour: notacolour` | - |
| 172 | err bad flag | `set-option -s focus-events maybe` | 1 | *(empty)* | `bad value: maybe` | - |
| 173 | err bad choice | `set-option -g status bogus` | 1 | *(empty)* | `unknown value: bogus` | - |
| 174 | err bad command unknown | `set-option -s default-client-command no-such-cmd` | 1 | *(empty)* | `unknown command: no-such-cmd` | - |
| 175 | err bad command flag | `set-option -s default-client-command "set-option -Z"` | 1 | *(empty)* | `command set-option: unknown flag -Z` | - |
| 176 | err bad command syntax | `set-option -s default-client-command %endif` | 1 | *(empty)* | `syntax error` | - |
| 177 | err bad hook command | `set-option -g alert-bell[0] no-such-cmd` | 1 | *(empty)* | `unknown command: no-such-cmd` | - |
| 178 | err missing val string | `set-option -s copy-command` | 1 | *(empty)* | `empty value` | - |
| 179 | err missing val number | `set-option -s escape-time` | 1 | *(empty)* | `empty value` | - |
| 180 | err missing val key | `set-option -g prefix` | 1 | *(empty)* | `empty value` | - |
| 181 | err missing val colour | `set-option -g status-bg` | 1 | *(empty)* | `empty value` | - |
| 182 | err missing val command | `set-option -s default-client-command` | 1 | *(empty)* | `empty value` | - |
| 183 | err missing val array | `set-option -s user-keys` | 1 | *(empty)* | `empty value` | - |
| 184 | err missing val user opt | `set-option -s @missing` | 1 | *(empty)* | `empty value` | - |
| 185 | err not an array builtin | `set-option -g status[0] off` | 1 | *(empty)* | `not an array: status[0]` | - |
| 186 | err not an array user opt | `set-option -s @u_srv[0] x` | 1 | *(empty)* | `not an array: @u_srv[0]` | - |
| 187 | err bad array key empty (uninit ambig) | `set-option -s user-keys[] a` | 1 | *(empty)* | `ambiguous option: user-keys[]` | - |
| 188 | err bad array key overflow | `set-option -s user-keys[99999999999] a` | 1 | *(empty)* | `ambiguous option: user-keys[99999999999]` | - |
| 189 | err bad array key unclosed | `set-option -s user-keys[0 a` | 1 | *(empty)* | `ambiguous option: user-keys[0` | - |
| 190 | scope mismatch: server opt with -w | `set-option -w -t s0:0 escape-time 33` | 0 | *(empty)* | *(empty)* | server |
| 191 | scope mismatch: session opt with -s | `set-option -s base-index 5` | 0 | *(empty)* | *(empty)* | session:s0 |
| 192 | scope mismatch: window opt with -p | `set-option -p -t %0 clock-mode-style 12` | 0 | *(empty)* | *(empty)* | window:s0:0 |
| 193 | scope mismatch: win\|pane opt with -gp | `set-option -gp -t %0 scroll-on-clear off` | 0 | *(empty)* | *(empty)* | pane:%0 |
| 194 | scope mismatch: setw on server opt | `set-window-option escape-time 44` | 0 | *(empty)* | *(empty)* | server |
| 195 | err bad session target | `set-option -t nosuch display-time 1` | 1 | *(empty)* | `no such session: nosuch` | - |
| 196 | err bad window target | `set-option -w -t s0:99 clock-mode-style 12` | 1 | *(empty)* | `no such window: s0:99` | - |
| 197 | err bad pane target | `set-option -p -t %999 allow-rename on` | 1 | *(empty)* | `no such pane: %999` | - |
