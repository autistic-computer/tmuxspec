# tmux 3.8 option table, trees, and commands

This memo uses the tmux revision `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53` named in `NOTICE.md:7`. Upstream files are cited as `file:line` at that revision. Command results below describe the option operation and its command-queue output. The companion memo specifies the tree primitives in detail.

## 1. Option metadata

The table is an ordered sequence ending at the first row whose `name` is null. `enum options_table_type` has, in order, `STRING`, `NUMBER`, `KEY`, `COLOUR`, `FLAG`, `CHOICE`, `COMMAND`, with C values 0 through 6 and the prefix `OPTIONS_TABLE_`. Scope bits are `SERVER=1`, `SESSION=2`, `WINDOW=4`, `PANE=8`, with `NONE=0`. In the separate flags field, `IS_ARRAY=1`, `IS_HOOK=2`, `IS_STYLE=4`, `IS_COLOUR=8`. `tmux.h:2456–2476`, `options-table.c:293`, `options-table.c:2074`.

| Field | C type and meaning | Source |
| --- | --- | --- |
| `name` | `const char *`, canonical spelling and local tree key. Null terminates the table. | `tmux.h:2479`, `options.c:299–307`, `options.c:809–817` |
| `alternative_name` | `const char *`, declared metadata slot. No initializer in this table uses it, and name matching uses the separate alias map below. | `tmux.h:2480`, `options-table.c:293–2074`, `options.c:154–163`, `options.c:821–864` |
| `type` | Enum above. For an array it is the item type. | `tmux.h:2481`, `options.c:576–634` |
| `scope` | `int` bit mask. Supports both window and pane on selected rows. | `tmux.h:2482`, `options.c:1036–1080` |
| `flags` | `int` bit mask. Arrays, built-in hooks, style-validated strings, and colour-validated strings. A colour-validated string keeps its spelling. | `tmux.h:2483`, `options.c:1184–1211`, `options.c:1303–1315`, `cmd-show-options.c:370–379` |
| `minimum`, `maximum` | `u_int`, inclusive `NUMBER` limits. | `tmux.h:2485–2486`, `options.c:1316–1323` |
| `choices` | `const char **`, null-terminated array. Exact string position is the stored number. | `tmux.h:2487`, `options.c:212–214`, `options.c:1239–1254` |
| `default_str` | `const char *`, literal string, command source, or array assignment source when `default_arr` is null. Preserve null versus empty. | `tmux.h:2489`, `options.c:324–349` |
| `default_num` | `long long`, numeric representation, including key bits, colour number, flag bit or choice index. | `tmux.h:2490`, `options.c:193–215`, `options.c:351–353` |
| `default_arr` | `const char **`, null-terminated initial items, assigned to decimal keys starting at zero. Only `status-format` supplies this field. | `tmux.h:2491`, `options.c:324–333`, `options-table.c:238–243`, `options-table.c:1030–1035` |
| `separator` | `const char *`. For whole-array assignment, null means the two delimiters space and comma, empty means one unsplit item, and other values are delimiter byte sets. For appending a local scalar built-in string it is inserted literally between the two strings, with null meaning empty. | `tmux.h:2493`, `options.c:645–675`, `options.c:941–949` |
| `pattern` | `const char *`, optional `fnmatch(pattern, candidate, 0)` validation of the resulting scalar string. Only `default-size` supplies it. | `tmux.h:2494`, `options-table.c:805–810`, `options.c:1195–1198` |
| `text`, `unit` | `const char *` each. Human description and optional physical unit label, with no unit conversion on set or show. | `tmux.h:2496–2497`, `options-table.c:391–398`, `options.c:196–198`, `options.c:1316–1323` |

### Counts

Counts exclude the sentinel and expand the hook macros. The scope columns below are exact masks. The window bit occurs on 111 rows and the pane bit on 41. Source ranges for the designated rows and hooks are `options-table.c:295–1924` and `options-table.c:1927–2072`, with expansions at `options-table.c:246–278`.

| Type | Server only | Session only | Window only | Window + pane | Total |
| --- | ---: | ---: | ---: | ---: | ---: |
| String | 29 | 19 | 42 | 11 | 101 |
| Number | 6 | 10 | 5 | 0 | 21 |
| Key | 1 | 2 | 0 | 0 | 3 |
| Colour | 0 | 2 | 0 | 1 | 3 |
| Flag | 5 | 4 | 6 | 5 | 20 |
| Choice | 5 | 15 | 9 | 5 | 34 |
| Command | 1 | 62 | 8 | 19 | 90 |
| **Total** | **47** | **114** | **70** | **41** | **272** |

`IS_ARRAY` occurs on 97 rows, `IS_HOOK` on 89, `IS_STYLE` on 38 and `IS_COLOUR` on 26. The exact flag masks have counts 111 for zero, 8 for array only, 89 for array plus hook, 38 for style only and 26 for colour only. The eight array-only rows are `command-alias`, `codepoint-widths`, `terminal-overrides`, `terminal-features`, `user-keys`, `status-format`, `update-environment` and `pane-colours`. The sole non-hook command row is the server scalar `default-client-command`. `options-table.c:322`, `options-table.c:337`, `options-table.c:370`, `options-table.c:544–563`, `options-table.c:734–743`, `options-table.c:1030`, `options-table.c:1210`, `options-table.c:1629`, `options-table.c:1927–2072`.

The 41 multi-scope rows all have exactly `WINDOW|PANE`. In table order they are:

- `cursor-colour`, `cursor-style`. `options-table.c:354–367`.
- `allow-passthrough`, `allow-rename`, `allow-set-title`, `alternate-screen`, `copy-mode-position-format`. `options-table.c:1272–1305`, `options-table.c:1409–1419`.
- `pane-active-border-style`, `pane-border-format`, `pane-border-lines`, `pane-border-status`, `pane-border-style`, `pane-colours`, `pane-scrollbars-style`. `options-table.c:1555`, `options-table.c:1576`, `options-table.c:1603–1635`, `options-table.c:1655`.
- `remain-on-exit`, `remain-on-exit-format`, `scroll-on-clear`, `switch-mode-match-style`, `synchronize-panes`, `tree-mode-preview-format`, `window-active-style`, `window-style`. `options-table.c:1699–1745`, `options-table.c:1766`, `options-table.c:1797`, `options-table.c:1833`.
- `pane-activity`, `pane-bell`, `pane-command-finished`, `pane-command-started`, `pane-created`, `pane-died`, `pane-exited`, `pane-focus-in`, `pane-focus-out`, `pane-mode-changed`, `pane-mode-entered`, `pane-mode-exited`, `pane-moved`, `pane-prompt-closed`, `pane-prompt-opened`, `pane-resized`, `pane-set-clipboard`, `pane-shell-prompt`, `pane-title-changed`. `options-table.c:256–264`, `options-table.c:1998–2039`.

### Choice lists and aliases

Each name in the left column is the infix in `options_table_<name>_list`. Values are in numeric order starting at zero. A row can reuse another option's list, so extract the initializer's reference directly. For example, `menu-border-lines` uses `popup_border_lines`. `options-table.c:496–501`.

| Name | Values | Source |
| --- | --- | --- |
| `mode_keys` | `emacs vi` | `options-table.c:35` |
| `clock_mode_style` | `12 24 12-with-seconds 24-with-seconds` | `options-table.c:38` |
| `status` | `off on 2 3 4 5` | `options-table.c:41` |
| `message_line` | `0 1 2 3 4` | `options-table.c:44` |
| `status_keys` | `emacs vi` | `options-table.c:47` |
| `status_justify` | `left centre right absolute-centre` | `options-table.c:50` |
| `status_position` | `top bottom` | `options-table.c:53` |
| `bell_action` | `none any current other` | `options-table.c:56` |
| `visual_bell` | `off on both` | `options-table.c:59` |
| `cursor_style` | `default blinking-block block blinking-underline underline blinking-bar bar` | `options-table.c:62` |
| `pane_scrollbars` | `off modal on auto-hide` | `options-table.c:66` |
| `pane_scrollbars_position` | `right left` | `options-table.c:69` |
| `pane_status` | `off top bottom top-floating bottom-floating` | `options-table.c:72` |
| `pane_border_indicators` | `off colour arrows both` | `options-table.c:75` |
| `pane_border_lines` | `single double heavy simple number spaces none` | `options-table.c:78` |
| `popup_border_lines` | `single double heavy simple rounded padded none` | `options-table.c:81` |
| `set_clipboard` | `off external on` | `options-table.c:84` |
| `get_clipboard` | `off buffer request both` | `options-table.c:87` |
| `window_size` | `largest smallest manual latest` | `options-table.c:90` |
| `remain_on_exit` | `off on failed key failed-key` | `options-table.c:93` |
| `destroy_unattached` | `off on keep-last keep-group` | `options-table.c:96` |
| `detach_on_destroy` | `off on no-detached previous next` | `options-table.c:99` |
| `extended_keys` | `off on always` | `options-table.c:102` |
| `extended_keys_format` | `csi-u xterm` | `options-table.c:105` |
| `allow_passthrough` | `off on all` | `options-table.c:108` |
| `theme` | `detect terminal light dark` | `options-table.c:111` |
| `copy_mode_line_numbers` | `off default absolute relative hybrid` | `options-table.c:114` |

`options_other_names` is an exact, case-sensitive rewrite of these seven spellings before built-in prefix matching. Old names do not contribute prefixes of their own. `options.c:154–163`, `options.c:828–855`.

| Old | Canonical | Source |
| --- | --- | --- |
| `display-panes-color` | `display-panes-colour` | `options-table.c:282` |
| `display-panes-active-color` | `display-panes-active-colour` | `options-table.c:283` |
| `clock-mode-color` | `clock-mode-colour` | `options-table.c:284` |
| `cursor-color` | `cursor-colour` | `options-table.c:285` |
| `prompt-cursor-color` | `prompt-cursor-colour` | `options-table.c:286` |
| `prompt-command-cursor-color` | `prompt-command-cursor-colour` | `options-table.c:287` |
| `pane-colors` | `pane-colours` | `options-table.c:288` |

### Extraction contract

1. Preserve declaration order and line provenance. Follow `compat/extract_table.py:42–54` for comment handling and `compat/extract_table.py:64–67` for the idea of token-wise string assembly, then tokenize balanced braces, parentheses, string and character literals, and top-level commas. Read the ordered outer initializer of `options_table[]` directly. This table has designated structs and macro invocations inline, while the command extractor joins an ordered pointer list to definitions and callback bodies in other files. Stop at the null sentinel and require all preceding entries to be understood. `compat/extract_table.py:99–155`, `options-table.c:293`, `options-table.c:322–335`, `options-table.c:1927–2075`.
2. Fold backslash-newline continuations, recursively substitute object-like and function-like macros and concatenate adjacent C string literals after decoding escapes as bytes, with no implicit separator. Respect punctuation inside literals. `OPTIONS_TABLE_STATUS_FORMAT1/2/3` expand into the three elements of the only default array. `OPTIONS_TABLE_HOOK(name,default,text)` gives `COMMAND`, `SESSION`, `IS_ARRAY|IS_HOOK`, `default_str=default`, `separator=""`, with the given name and description. `OPTIONS_TABLE_WINDOW_HOOK` changes the scope to `WINDOW`, and `OPTIONS_TABLE_PANE_HOOK` to `WINDOW|PANE`. `OPTIONS_TABLE_AFTER_HOOK(command)` expands to the session form with name `"after-" command`, empty default and description `"Run after the " command " command completes."`. There are 38 after-hook invocations, 24 other session hook invocations, 8 window-only hook invocations and 19 pane hook invocations. `options-table.c:119–243`, `options-table.c:246–278`, `options-table.c:1927–2072`.
3. Collect each designated field by name. Emit `name, type, scopeBits, flags, minimum, maximum, choices, defaultStr, defaultNum, defaultArr, separator, pattern, unit`, with optional `text` and `alternative_name`. An absent pointer is null, an absent integer is zero. Resolve list references by reading the referenced initializer in order up to its null terminator. Keep null pointers, an empty string, and a non-null list distinct. Keep fields even if irrelevant to the type, and extract `options_other_names` separately. Reject duplicate row names, unknown fields, unresolved expressions for the chosen build profile, and any missing or extra entries relative to the counts above. `tmux.h:2478–2503`, `options-table.c:35–116`, `options-table.c:238–289`, `options-table.c:1030–1039`.
4. Evaluate integer literals, C character literals, referenced macros and enum values, and bitwise OR with C widths and signedness. Examples include backspace `'\177' = 127`, `'b'|KEYC_CTRL`, `KEYC_NONE`, `INPUT_BUF_DEFAULT_SIZE`, `INT_MAX`, `UINT_MAX`, `SHRT_MAX`, `USHRT_MAX`, and enums or defines used as choice indexes. Colour numbers are the encoded integers in `default_num` when the row has type `COLOUR`, while a `STRING` row with `IS_COLOUR` has a string default. `options-table.c:295–306`, `options-table.c:460–465`, `options-table.c:574–582`, `options-table.c:951–962`, `options-table.c:1014–1028`, `options-table.c:1075–1081`, `options-table.c:1567–1573`, `tmux.h:135–166`, `tmux.h:341–355`, `tmux.h:3439`.
5. Use a build profile for header and configure constants or retain explicit parameters for them. The pinned `options-table.c` contains no conditional row initializers. The build/profile distinction still matters because `tmux.h` has `#ifndef` fallbacks for `TMUX_TERM`, `TMUX_LOCK_CMD` and `TMUX_MOUSE`, `Makefile.am` supplies configured term and lock values and `TMUX_MOUSE=1`, and `compat.h` supplies `_PATH_BSHELL` and `_PATH_VI` only when missing. A source extractor should check for new conditional rows and evaluate them under the selected profile before counting. Never silently take both branches or assume the fallback is the effective configured value. No build or probe is required to extract symbolic defaults. `options-table.c:19–23`, `options-table.c:293–2075`, `options-table.c:377–387`, `options-table.c:798–802`, `options-table.c:890–895`, `options-table.c:942–945`, `tmux.h:100–108`, `compat.h:105–107`, `compat.h:129–131`, `Makefile.am:11–17`.

## 2. Constructing the trees

- `global_options`, `global_s_options` and `global_w_options` are the server, session-default and window-default roots. Each starts as an empty tree with a null parent. For every row, independently test the server, session and window bits and insert the corresponding default in each selected root. There is no pane root. Window+pane rows seed the window root. `tmux.c:36–38`, `tmux.c:524–534`, `options.c:225–234`.
- A default creates or replaces the local entry. For arrays, make an empty map, assign the default string with the usual splitter when the default array is absent, or assign its elements at `0,1,…` with per-item conversion. For scalars, duplicate a string, parse a command with null parse input, or copy the numeric default. The default constructor supplies no recoverable diagnostic to its caller. `options.c:299–355`, `options.c:390–403`.
- Override global session `default-shell` with the first acceptable value from `SHELL`, the real UID's passwd shell, and finally the unconditional `_PATH_BSHELL` fallback. A shell passes `checkshell` if non-null, absolute, with basename different from the program name after dropping one initial `-` from the program name, and `access(path,X_OK)` succeeds. This is also the user-set validator. `tmux.c:80–123`, `tmux.c:536–541`, `options.c:1189–1194`.
- If `VISUAL` exists, use it even if empty. Otherwise use `EDITOR` if it exists. Write that value to server `editor` and inspect its basename (after the last slash) for the case-sensitive substring `vi`. Match selects vi (1), else emacs (0), for global session `status-keys` and global window `mode-keys`. When both variables are absent, the table values stand. `tmux.c:543–554`, `tmux.h:675–676`.
- The runtime terminal environment does not overwrite `default-terminal` here. That row uses build-time `TMUX_TERM`. Configure accepts explicit `--with-TERM` matching `screen*` or `tmux*`, or starts with `screen` and probes `screen-256color`, `tmux`, then `tmux-256color` in that order. Each successful probe sets its candidate, with separate cross-compile fallbacks to `screen`. The client's `TERM` describes the external terminal, while `default-terminal` is read when constructing the environment for a child. Copying the process environment and patching its `PWD` in `global_environ` are separate from option initialization. `options-table.c:377–381`, `configure.ac:99–112`, `configure.ac:923–989`, `tmux.c:418–423`, `tmux.c:524–554`, `client.c:303–331`, `client.c:363–365`, `environ.c:265`.
- Server initialization registers event sinks for built-in hook rows and sets server `exit-empty` to 0 on the no-fork path (for example tmux `-D`). Configuration can later run its own setters. A whole built-in unset at a root runs the table default constructor, so it need not recover the environment or no-fork override. `tmux.c:433–435`, `server.c:217–233`, `hooks.c:293–303`, `server-client.c:3060`, `cfg.c:65–95`, `options.c:1479–1493`.
- A new session inherits directly from `global_s_options`. The caller `cmd_new_session_exec` allocates the tree and sets local `default-size` to decimal `<x>x<y>` when either `-x` or `-y` was given, using the resolved dimension for an omitted axis. `session_create` stores the supplied tree pointer. New windows inherit directly from `global_w_options`, and new panes from their owning window's tree. On break, join or cross-window swap, the surviving pane tree's parent is updated to the new window. There is no session-to-window parent link. `cmd-new-session.c:272–289`, `session.c:111–126`, `window.c:438`, `window.c:1444`, `cmd-break-pane.c:161`, `cmd-join-pane.c:506`, `cmd-swap-pane.c:151–154`.
- Lookup with inheritance takes the first whole entry encountered starting at the given tree. This includes a local empty array. The same traversal applies to user options with the selected tree as its start. `options.c:270–296`, `cmd-show-options.c:144–161`.

## 3. Setting options

### Entry points and shared inputs

| Command | Alias | Exact flag template | Positional arguments | `-t` finder | Source |
| --- | --- | --- | --- | --- | --- |
| `set-option` | `set` | `aFgopqst:uUw` | 1–2 | Pane | `cmd-set-option.c:39–50` |
| `set-window-option` | `setw` | `aFgoqt:u` | 1–2 | Window | `cmd-set-option.c:52–63` |
| `set-hook` | none | `agpERTt:uB:w` | 0–2 | Pane | `cmd-set-option.c:65–77` |

A colon in a template means that flag consumes a string argument, attached or in the next word. For these three entries the positional callback accepts a string or parsed command block at index 1 (zero-based), and at every index when `-B` is present. Otherwise the position must be a string. `args_string` on a command block yields `cmd_list_print(list,0)` without adding exterior braces. The execution path consumes that string, even when the source argument was a block. `args_get` uses the last value of a repeated valued flag. `arguments.c:119–130`, `arguments.c:145–201`, `arguments.c:227–250`, `arguments.c:687–696`, `arguments.c:742–748`, `cmd-set-option.c:79–88`.

All six entries in this memo are `CMD_AFTERHOOK` and resolve the target before running the option procedure. Use the result of the declared pane/window finder, a tuple of session, link, window and pane, possibly with missing components. `CMD_FIND_CANFAIL` implies quiet ordinary lookup failure and lets execution proceed; a failing compound target can leave components found before failure. An absent or empty `-t` means current in the finder, but the scope helper distinguishes absent from supplied on error. The special finder target `@`, `{active}` or `{current}` can emit `no current client` directly if there is a current state but the command's client is absent or unattached. That diagnostic is outside the option `-q` checks, and the finder still returns normally under `CANFAIL`. `cmd-queue.c:512–530`, `cmd-queue.c:618–625`, `cmd-find.c:953–955`, `cmd-find.c:988–1025`, `cmd-find.c:1163–1205`, `cmd-find.c:1244–1273`.

Use the given format function for `format_single_from_target`. It receives the command's target client and target state. Always pass the name through this function. The setter's `-F` is a boolean controlling independent expansion of a supplied value. The show commands' `-F` takes the output template string. `format.c:6918–6945`, `cmd-set-option.c:251–279`, `cmd-show-options.c:123–125`, `cmd-show-options.c:190–191`, `cmd-show-options.c:220–221`.

#### Name resolution shared by set and show

1. The expanded input must be nonempty. If it contains `[`, use the first `[` and the first subsequent `]`. The intervening key must be nonempty, and the `]` must be the last byte. An inner `[` in the key is an ordinary byte. Without `[`, the entire input is the base name and there is no key. For all-digit keys, use base-10 `strtonum` in `[0,UINT_MAX]` and canonical unsigned decimal spelling, so `001` becomes `1`. Any key with a nondigit is used verbatim, including `-1`. Overflow of an all-digit key fails parsing. `options.c:40–76`, `options.c:758–784`.
2. A base starting with `@` is accepted literally, including `@` itself. Otherwise rewrite a complete old name through the alias map, then scan table order, case-sensitively. For each row test exact equality first and stop successfully on that row. Otherwise remember a prefix match, or fail immediately as ambiguous on the second prefix match. No match means invalid. Match is independent of the requested scope. The diagnostic interpolates the original expanded argument, with its original alias or key spelling. `options.c:154–163`, `options.c:821–864`, `cmd-set-option.c:262–269`, `cmd-show-options.c:125–132`.
3. On match failure, `-q` makes either command return success without output. Otherwise the texts are `ambiguous option: %s` and `invalid option: %s`. If `options_parse` itself fails, `options_match` leaves the caller's uninitialized `ambiguous` untouched. The callers branch on that value without `-q`. The pin therefore supplies no deterministic nonquiet diagnostic for malformed brackets, overlarge digit-only keys, or an empty expanded input. Treat this path as unspecified in the model and omit it from exact nonquiet comparisons. `options.c:821–833`, `cmd-set-option.c:235–269`, `cmd-show-options.c:95–132`.

#### Scope selection shared by set and show

With a named built-in, use `options_scope_from_name`. A server entry always goes to the server root. A session entry goes to the session root with `-g`, else the target session. A window+pane entry goes to the target pane if `-p` is present, including with `-g`. A window-only entry, or a window+pane entry with no `-p`, goes to the window root with `-g`, else the target window link's underlying window. Named built-ins ignore `-s`, `-w` and the window command variant for scope selection, and `-p` has no effect for a window-only, session-only or server-only row. `options.c:1014–1081`.

With a user name or with no name for show, use `options_scope_from_flags` in this priority order:

1. `-s` selects the server root.
2. `-p` selects the target pane, even with `-g` or `-w`.
3. `-w` or the window command variant selects the window root with `-g`, else the target window.
4. Otherwise, select the session root with `-g`, else the target session.

Only the selected local scope requires its target component. A missing component gives `no such session: %s`, `no such window: %s` or `no such pane: %s` when `-t` was supplied (interpolate its raw string), otherwise `no current session`, `no current window` or `no current pane`. The name-based helper also contains `unknown option: %s` for a missing built-in row, which a successful `options_match` precludes for this table. The normal set/show paths suppress these scope errors with `-q`. `options.c:1025–1136`, `cmd-set-option.c:281–290`, `cmd-show-options.c:102–110`, `cmd-show-options.c:135–143`.

### `cmd_set_option_exec` in execution order

1. Set the window-variant bit only for `set-window-option`. For `set-hook`, dispatch first on `-E`, then `-B`, to the procedures below. Otherwise a count of zero errors `missing argument`. Expand the first positional as the name. For `set-hook -R` call `hooks_run(item, expandedName)` and return success immediately, before matching a name, reading a value or choosing scope. An extra positional within the template bound is ignored by `-R`. `cmd-set-option.c:229–259`.
2. Resolve the name and optional key. Read value as null if the positional is absent, else its string form, including an explicitly empty string. If supplied with `-F`, expand the value now using the same target. Choose scope and tree. Read `o = local(name)` and `effective = nearest(name)`. `cmd-set-option.c:261–292`, `options.c:270–296`.
3. If there is a key and the name is user-defined or the effective entry is scalar, error `not an array: %s` with the expanded argument. This is before `-o` or either unset action and is never suppressed by `-q`. `cmd-set-option.c:294–298`.
4. With `-o` and without lowercase `-u`, test local presence of the entry if no key, else local presence of the item. Inheritance never counts for this test. If present, error `already set: %s` with the expanded argument or succeed silently with `-q`. Uppercase `-U` alone does not bypass the `-o` check. `cmd-set-option.c:300–318`.
5. If `-U` and the resolved scope is `WINDOW`, visit each pane of `target->w` in window pane-list order, applying unset to its local entry if any, with the same key if supplied. This also happens for `-gU` on a global window write, on the target window's panes alone. An error from the helper aborts at that point. The code dereferences `target->w` directly, so a global window scope with `-U` and null target window has undefined behavior rather than a normal option result. `cmd-set-option.c:320–333`.
6. If either `-u` or `-U` is present, return successful no-op immediately when `o` is absent. Pane removals from step 5 have already happened, and this early return skips `options_push_changes`. Otherwise remove/default `o` and proceed to step 10. With no key, an unset restores the compiled table default for a built-in entry at any of the three roots, and removes any other local entry, including its monitor metadata. With a key, it only deletes the local item if present, even at a root, leaving its array entry in place. The supplied value plays no part in removal. Any helper diagnostic is forwarded unchanged. `cmd-set-option.c:334–341`, `options.c:407–419`, `options.c:547–574`, `options.c:1478–1495`.
7. For a user name, missing value errors `empty value`. Store the supplied string verbatim, or concatenate to the local old string with `-a` and a local entry. If the entry exists only through inheritance, set just the supplied value. If invoked as `set-hook`, register the name as an event, even if the string would fail to parse as a command. The event-name registry is idempotent and independent of the continued existence of this particular option. `cmd-set-option.c:342–349`, `options.c:929–965`, `hooks.c:251–279`.
8. For a built-in scalar without a key, call `options_from_string`. Pass the canonical table row, canonical name, nullable value and append flag. For string append, combine with an existing local value using the row's separator, or use just the supplied string when no local entry exists. Validation tests the resulting string. A rejected value restores the previously effective string by a local write, which may create a local override equal to what was inherited. The remaining scalar types ignore append. Forward the errors below. `cmd-set-option.c:350–358`, `options.c:929–965`, `options.c:1277–1355`.
9. For an array, missing value errors `empty value` before creating the local entry. If needed, create a local empty array using the effective entry's metadata. With a key, set just that item. `-a` concatenates to an existing local string item with no separator and has no effect on an existing command or colour item, which is replaced on a successful conversion. With no key, clear the entire local array unless `-a`. Assign one item at each first free decimal index starting the search from zero each time, skipping empty pieces, using `strsep` with the row's delimiter set (default space and comma). Empty delimiter set treats the entire nonempty string as one item, and an empty value adds nothing either way. Both paths scan indices below `UINT_MAX`; on exhaustion the empty-delimiter branch uses `UINT_MAX`, while the split branch stops successfully. There is no merge with a parent array. An error can leave a new empty local entry, a cleared array or the items assigned before failure. `cmd-set-option.c:359–380`, `options.c:547–679`.
10. Call `options_push_changes(canonicalName)` once on the normal mutation path, then return success. No early-success path, failure, or special dispatch comes through this final call. `cmd-set-option.c:382–396`.

Scalar and array causes forwarded by steps 6, 8 and 9:

| Exact text | Trigger | Source |
| --- | --- | --- |
| `empty value` | Missing scalar value except `FLAG` and `CHOICE`. Supplied empty strings still undergo the applicable conversion. | `options.c:1287–1293` |
| `not a suitable shell: %s` | Final scalar `default-shell` fails `checkshell`. | `options.c:1184–1194` |
| `value is invalid: %s` | Scalar string fails `fnmatch` against the row pattern. For `default-size` its pattern only requires a digit at the start and immediately after some `x`, with arbitrary bytes under the stars. | `options.c:1195–1198`, `options-table.c:805–810` |
| `invalid style: %s` / `invalid colour: %s` | Final style/colour-validated string has no literal `#{` substring and its validator rejects. A `#{` anywhere bypasses this validation, even if the format is malformed. Colour-validated strings accept empty. | `options.c:1199–1211`, `style.c:477–496` |
| `value is invalid: %s` / `value is too small: %s` / `value is too large: %s` | `NUMBER` conversion fails with that `strtonum` cause. | `options.c:1316–1323`, `compat/strtonum.c:40–58` |
| `bad key: %s` | Key lookup returns `KEYC_UNKNOWN`. | `options.c:1324–1331` |
| `bad colour: %s` | `COLOUR` scalar or item lookup returns `-1`. | `options.c:615–628`, `options.c:1332–1338` |
| `bad value: %s` | Flag input is neither exact `1`/`0` nor case-insensitive `on`/`yes` or `off`/`no`. Null or empty toggles effective truth. | `options.c:1215–1235` |
| `unknown value: %s` | Choice input supplied with no exact case-sensitive match, including empty. An absent value toggles effective indexes 0 and 1, or writes the same effective index when at least 2. | `options.c:1239–1273` |
| Parser error, verbatim | Command string or item fails the command parser in section 5. | `options.c:576–585`, `options.c:1343–1351` |
| `not an array` / `bad array key: %s` / `wrong array type` / `bad option name` | Defensive helpers for a non-array entry, bad key handed directly to the array setter, unsupported item type, or calling scalar conversion with no table row and a non-`@` name. Normal matched inputs and the pinned table prevent these after the earlier checks. | `options.c:547–565`, `options.c:631–634`, `options.c:1294–1301` |

For string validation and scalar conversions the `%s` is the candidate value, including an already-appended string for string validation. `-q` is checked only at the name, scope and `-o` conflicts in the regular setter, so conversion and missing-value errors still propagate. `options.c:1303–1348`, `cmd-set-option.c:262–380`.

Shared parser diagnostics, before execution and outside `-q`, have prefix `command <canonical-command>: ` followed by `unknown flag -%c`, `invalid flag -%c`, `-%c expects an argument`, `-%c argument must be a string`, `argument %u must be "string"` (1-based), `too few arguments (need at least %u)` or `too many arguments (need at most %u)` with the entry's bound. `-?` produces `usage: %s %s` with canonical command name and the entry's usage string. Lexer and command-name diagnostics come from the existing parser. `arguments.c:145–181`, `arguments.c:227–250`, `arguments.c:280–344`, `cmd.c:510–537`.

For `-?`, substitute the canonical name and the corresponding usage text into `usage: %s %s`. The usage text is:

| Command | Usage | Source |
| --- | --- | --- |
| `set-option` | `[-aFgopqsuUw] [-t target-pane] option [value]` | `cmd-set-option.c:39–49` |
| `set-window-option` | `[-aFgoqu] [-t target-window] option [value]` | `cmd-set-option.c:52–62` |
| `set-hook` | `[-agpERTuw] [-B name:what:format] [-t target-pane] [hook] [command]` | `cmd-set-option.c:65–76` |
| `show-options` | `[-AgHpqsvw] [-F format] [-t target-pane] [option]` | `cmd-show-options.c:50–60` |
| `show-window-options` | `[-gv] [-F format] [-t target-window] [option]` | `cmd-show-options.c:63–73` |
| `show-hooks` | `[-Bgpw] [-F format] [-t target-pane] [hook]` | `cmd-show-options.c:76–86` |

The target text is from `tmux.h:2505–2508`.

### Hook dispatch

- `set-hook -E` takes priority over `-B` and `-R`. It requires exactly one positional argument. Zero errors `missing argument`, two errors `too many arguments`. Format-expand the argument and require initial `@`, else error `event name must start with @`. Call `events_fire` with that full name and the target state plus available client, session, window, pane and window index (link index takes precedence over the fallback finder index, included if different from -1). It returns normal without changing an option directly. `cmd-set-option.c:90–133`, `cmd-set-option.c:241–245`.
- `set-hook -B spec` takes at most one positional command/string, else errors `too many arguments`. Parse `name:what:format` using the first two colons, preserving the full suffix as the format (empty is allowed). `what` in test order is `%*`, `%` followed by a C `%d` conversion yielding a nonnegative number, `@*`, `@` followed by such a conversion, or empty for the session. The conversions do not require exhaustion of `what`. Missing colons or invalid `what` give `invalid subscription: %s` with the full original spec, except with `-u`, where failed parsing treats the entire raw spec as the name. Require initial `@` in either case, else `monitor hook name must start with @`. The name is neither format-expanded nor parsed for brackets. Select scope as for a user option. `cmd-set-option.c:135–178`, `monitor.c:589–630`.
- With `-Bu` remove the monitor metadata for the local name (if any), leaving the option and its string, then return normal. Otherwise, if a positional value was supplied, replace its local string, or append with `-a` when local. This write pushes changes. There are internal checks for `-F` and `-o` in this branch, but the `set-hook` template admits neither. Then register or replace the monitor for the entry, creating an empty string option if one does not exist. Pass the copied target and use its session for a local tree, or null to monitor across sessions for a root. `-T` adds `MONITOR_NOTIFY_TRUE`. Adding/removing monitor metadata alone does not push. `cmd-set-option.c:65–76`, `cmd-set-option.c:178–216`, `hooks.c:338–352`, `hooks.c:421–443`.
- `set-hook -R` passes the raw expanded name to `hooks_run`. Resolve target state (fall back to a current state when empty/invalid). Look up the name in the effective session tree (session root if no session), then effective pane, then effective window, until found. Missing is silent. Increment the found entry's fire count and record time. For `@`, parse the string when firing and log parse failures; for built-ins execute the stored command arrays in array order. The direct path does not check `IS_HOOK` or parse an item subscript. A non-command built-in array can therefore send a non-command union field to the command runner, outside its valid-input contract. Queued hook commands run with the no-hooks state. Actual command execution can produce its own output and errors. `cmd-set-option.c:254–259`, `hooks.c:59–100`, `hooks.c:105–197`, `hooks.c:305–322`, `options.c:447–451`.

### Effects after a set

The push handler updates client theme colours/redraw and tty invalidation for `theme` and either theme-colour prefix. It marks eligible panes changed for `automatic-rename`, recomputes pane cursor defaults for `cursor-colour`/`cursor-style`, fixes fill cells for `fill-character`, resets client key tables for `key-table`, and rebuilds opened tty key tables for `user-keys`. It restarts all status timers for `status` or `status-interval`, invalidates redraw scenes for `status`, `status-position`, `pane-border-indicators`, `pane-border-lines`, `pane-border-status`, `pane-scrollbars` or any of its `-timeout`, `-position` and `-style` rows, and resets alerts for `monitor-silence`. `options.c:1358–1423`.

The handler marks pane style and theme flags for `window-style` or `window-active-style` and style flags for any `@` name, reloads palettes for `pane-colours`, refreshes window scrollbar fields and fixes pane geometry for `pane-border-status`, `pane-scrollbars` or `pane-scrollbars-position`, hides scrollbars for `pane-scrollbars`, and recomputes scrollbar styles and fixes geometry for `pane-scrollbars-style`. It updates the UTF-8 width cache for `codepoint-widths`, sets the input buffer limit for `input-buffer-size`, and updates session histories for `history-limit`. Every push updates all session status caches, recalculates sizes and redraws attached clients. `options.c:1424–1475`.

Separately, the queue can fire `after-<canonical-command-name>` on success (including quiet early success) or `command-error` on command error. For the success event it uses a valid target, then valid current state, then the state from the client if available. For the error event those are attempted in the same order, with a null target allowed. A no-hooks queue state suppresses these events. Thus an option-operation no-op can still lead to hook effects. `cmd-queue.c:360–385`, `cmd-queue.c:625–655`.

## 4. Showing options

| Command | Alias | Exact flag template | Positions | `-t` finder | Source |
| --- | --- | --- | --- | --- | --- |
| `show-options` | `show` | `AgF:Hpqst:vw` | 0–1 string | Pane | `cmd-show-options.c:50–61` |
| `show-window-options` | `showw` | `F:gvt:` | 0–1 string | Window | `cmd-show-options.c:63–74` |
| `show-hooks` | none | `BF:gpt:w` | 0–1 string | Pane | `cmd-show-options.c:76–87` |

### `cmd_show_options_exec`

1. Set the window-variant bit only for `show-window-options`. Without a name, choose the scope by flags. On error forward the scope cause, or succeed without output if `-q`. For `show-hooks -B`, traverse the chosen local tree in `strcmp` name order and call the monitor printer for every entry. Otherwise call the all-option procedure below. `cmd-show-options.c:100–122`, `options.c:147–151`, `options.c:258–268`, `options.c:1084–1137`.
2. With a name, expand it, match it and resolve its scope as specified in section 3. The name and scope errors there are the full set for these steps. They are quieted by `-q`. Find the local entry. If absent and `-A` is present, use the effective lookup and set the inherited bit. Otherwise the inherited bit is false. Consequently `-g` chooses a root but does not itself affect the inherited bit. `cmd-show-options.c:123–149`, `options.c:270–296`.
3. If no entry was found, a built-in returns success with no line, and a user option errors `invalid option: %s` with the expanded argument unless `-q` is present. When an entry is found, `show-hooks -B` calls the monitor printer and discards any parsed subscript. Otherwise call the regular printer. A named, unsubscripted empty array is passed with inherited bit cleared, even when obtained from a parent. `cmd-show-options.c:150–180`.
4. A named read has no `IS_HOOK`/`-H` filtering. It does not validate that a subscript belongs to an array. Scalar conversion ignores the key but the printer retains it in the output name, including for `@`. A requested missing array item yields an empty value, while a missing entry obeys step 3. The parser errors and special finder diagnostic in section 3 also apply. `cmd-show-options.c:144–168`, `cmd-show-options.c:200–219`, `options.c:720–755`.

### `cmd_show_options_print`

1. With a key, stringify that item (or the scalar) using `options_to_string(o,key,0)`. Keep `option_has_value=1` even when the array key is missing. Without a key and with a nonempty array, recursively emit one record per item. Use canonical numeric keys in numeric order, then string keys in `strcmp` order, with the original inherited bit on every record. An empty array without a key emits one record with empty value and `option_has_value=0`, except when using the default template with `-v`, where it emits none. An ordinary scalar emits one record of its value. `cmd-show-options.c:184–219`, `options.c:40–99`, `options.c:681–703`, `options.c:720–755`.
2. Stringify numbers in signed decimal, flags as `on`/`off`, choices as their indexed string, keys via `key_string_lookup_key(key,0)`, numeric colours via `colour_tostring` and commands via `cmd_list_print(list,0)`. A string, including a colour-validated string or style, keeps its value verbatim before output quoting. `options.c:126–142`, `options.c:188–222`.
3. Use the supplied `-F` template, if any, with a format tree initialized from the target client and state. Bind `option_name` (canonical tree name), `option_value` (unquoted), `option_value_only` (`args_has('v')`, which is the flag count), `option_is_parent`, `option_is_array`, `option_is_string` (user entry or `STRING` type), `option_is_hook` (table hook flag), `option_is_user` (no table row), `option_has_value`, `option_array_key` (empty when absent) and `option_has_array_key`. Boolean fields are decimal 0/1. With `show-hooks`, also bind `hook_fire_count` as decimal and `hook_fire_time` as the entry timestamp when nonzero. Ordinary user hooks still have `option_is_hook=0` in this printer. Expand the template and submit the resulting text to `cmdq_print` once. `cmd-show-options.c:220–260`, `options.c:126–142`, `options.c:447–463`, `arguments.c:651–661`, `format.c:6947–6977`.
4. The default template emits only the raw value under `-v`. Otherwise emit `option_name`, optionally `[option_array_key]`, then optionally `*` for inheritance. If `option_has_value=1`, add one space and the value, applying `#{q/a:option_value}` to string types only. Thus a missing key in a string array prints `name[key] ''`, while a missing key in a command or colour array prints `name[key]` followed by one space. An empty unsubscripted array prints its name and any applicable star, with no value or following space. `cmd-show-options.c:30–37`, `cmd-show-options.c:200–219`, `cmd-show-options.c:229–254`, `options.c:746–755`.

`q/a` is argument quoting via `args_escape`. Empty gives `''`. Any byte in the set space, `#`, `'`, `;`, `$`, `{`, `}` and `%` selects double quotes; otherwise a double quote selects single quotes. A one-byte non-space string which would be quoted, or a lone tilde, is emitted with a leading backslash instead. In other cases escape with `utf8_stravis` using `VIS_OCTAL|VIS_CSTYLE|VIS_TAB|VIS_NL` and also `VIS_DQ` for double quotes. Add the chosen quote pair and protect a leading tilde with a backslash for double quotes or no quotes. The UTF-8 helper also backslash-escapes a dollar followed by a C alphabetic byte, underscore or opening brace when double-quoting. There is no escaping of the name or the key in the line template. A normal UTF-8 command-line client gets one trailing newline per print, including an empty result. This can differ from the attached client's copy-mode display or a control client's framing. `format.c:4740–4744`, `format.c:6166–6176`, `arguments.c:604–648`, `utf8.c:755–809`, `compat/vis.c:48–177`, `cmd-queue.c:812–835`, `server-client.c:3218–3284`.

### `cmd_show_options_all` and the monitor printer

1. Visit the chosen tree's local entries in `strcmp` order, printing user entries first. A user entry is classified as a user hook when its name begins with `@` and the event name is registered or the entry has monitor data. `show-hooks` lists only that class in this pass. The other forms omit that class unless `-H` is present. This pass uses no parent traversal, even with `-A`. `cmd-show-options.c:349–369`, `options.c:147–151`, `options.c:258–268`.
2. Then visit built-ins in option-table order. Keep rows for which the row's scope mask contains the chosen scope bit. For `show-hooks` keep only `IS_HOOK` rows. For the other forms exclude `IS_HOOK` unless `-H` is present. Use the local entry if present, otherwise use the nearest inherited entry only with `-A`, and skip if still absent. Pass the inherited bit through unchanged, including for an empty array. Thus an empty inherited array has a star in the all-option list, while a named query suppresses it. Sorting entries by name here would alter output. `cmd-show-options.c:150–161`, `cmd-show-options.c:370–395`.
3. The `show-hooks -B` printer skips any entry without monitor metadata. Its default is `name:target:format` with the target rendered as empty for session, `%N` for one pane, `%*` for all panes, `@N` for one window and `@*` for all windows. `option_value` is that entire triple, unescaped. With `-F` supply the same target context and ordinary option fields, plus `hook_monitor_target` and `hook_monitor_format`, `hook_fire_count`, and nonzero `hook_fire_time` from the monitor. Pin `option_is_string`, `option_is_hook`, `option_is_user` and `option_has_value` to 1, all other boolean fields to 0, and the array key to empty. This alternate path is local, with the same missing-name rules as the regular named path. `cmd-show-options.c:38–39`, `cmd-show-options.c:112–121`, `cmd-show-options.c:150–168`, `cmd-show-options.c:263–337`, `hooks.c:445–511`.

## 5. Value conversion outside the option tree

### `strtonum`

The probed system implementation is used if available, otherwise this bundled implementation. With inclusive bounds, `min>max` returns 0, cause `invalid`, errno `EINVAL`. Otherwise call `strtoll(s, &end, 10)` with cleared errno. It accepts initial C whitespace and an optional single sign before decimal digits. No conversion or any unconsumed byte gives `invalid`, before overflow/range checks. This rejects a trailing space, `0x`, a bare sign and an empty string, and interprets a leading zero in base ten. Next, negative signed overflow or value below min gives `too small` with `ERANGE`. Positive signed overflow or value above max gives `too large` with `ERANGE`. On error return 0. On success return the number, report no cause and restore incoming errno. This gives a pure result if modelling only the returned number/cause. `configure.ac:197–206`, `compat/strtonum.c:26–66`.

### Colours

`COLOUR_FLAG_256=0x01000000`, `COLOUR_FLAG_RGB=0x02000000`, `COLOUR_FLAG_THEME=0x04000000`. RGB packs `r<<16 | g<<8 | b` into the low 24 bits. Indexed and theme values use the low byte. `tmux.h:745–747`, `colour.c:170–185`, `colour.c:234–249`, `colour.c:406–427`.

`colour_fromstring` tries these rules in order:

1. Exactly `#` plus six hex digits, upper or lower case, returns the packed RGB value. `colour.c:395–404`.
2. Case-insensitive prefix `colour` or `color`, followed by any `strtonum` input in 0–255, gives indexed colour. If that prefix is detected and the numeric suffix fails, immediately return -1. `colour.c:406–417`.
3. Case-insensitive `default` and `terminal` yield 8 and 9. Decimal strings `8` and `9` have no corresponding alias. `colour.c:419–422`, `colour.c:429–461`.
4. Case-insensitive theme names in slot order 0–9 are `themeblack`, `themewhite`, `themelightgrey`, `themedarkgrey`, `themegreen`, `themeyellow`, `themered`, `themeblue`, `themecyan` and `thememagenta`. Return the index with the theme flag. `colour.c:29–86`, `colour.c:424–427`.
5. Case-insensitive `black red green yellow blue magenta cyan white` give 0–7 respectively and are aliases for the exact single digits `0` through `7`. The same names with initial `bright` give 90–97 respectively and are aliases for the exact two-digit strings `90` through `97`. `colour.c:429–460`.
6. Otherwise use `colour_byname`. An initial case-insensitive `grey` or `gray` takes precedence over the X11 table. The bare name gives RGB `#bebebe`. A suffix must be a valid `strtonum` in 0–100, then all channels are `round(2.55 * n)` using C double arithmetic and C `round` (half away from zero for the actual floating result). Reject an invalid suffix or a result outside 0–255. Otherwise scan 578 ordered X11 name/value rows, matching by `strcasecmp` and returning the first matching RGB plus the RGB flag. Spaces in those spellings are significant; the input has no blanket trimming or punctuation normalization. Unmatched inputs return -1. The X11 table is given in the appendix. `colour.c:461`, `colour.c:566–1172`.

`colour_tostring` first prints -1 as `none`. Otherwise, check theme, RGB and 256 flags in that order. Render a theme by exact slot name or `invalid` if the low byte is out of range, RGB as lowercase `#rrggbb`, and indexed as `colour<N>` with an unsigned decimal low byte. With no recognized flag use the canonical names for 0–9 and 90–97 above, else `invalid`. The `none` sentinel spelling is output-only for this parser. The separate `colour_parseX11` function handles additional syntax for its own callers, such as `rgb:…` and `cmyk:…`, and is not the option converter. `colour.c:226–291`, `colour.c:387–462`, `colour.c:1155–1213`.

### Keys

`key_string_lookup_string`, in order:

1. Case-insensitive complete `None` and `Any` map to the special codes. A leading literal lowercase `0x` is the hexadecimal path, taking one C `sscanf("%x")` conversion with no end-of-input check. Below 32 return the raw number. Otherwise use locale `wctomb`, require exactly one element after converting the multibyte string through `utf8_fromcstr`, and pack it via `utf8_from_data`. This branch precedes modifier parsing and can consume a hexadecimal prefix of a longer input. `key-string.c:253–280`.
2. An initial caret with exactly one following byte returns lowercase of that unsigned byte with CTRL. A caret with more bytes sets CTRL and continues. Consume any number of `C-`, `M-` and `S-` modifiers case-insensitively in any order by ORing bits. Unrecognized `X-` shape or exhausted input fails. `key-string.c:213–239`, `key-string.c:282–293`.
3. A single ASCII byte 32–127 is its raw value plus modifiers. Lower raw control bytes fail in this path. Otherwise, a multibyte UTF-8 lead must have exactly the expected total length and pass `utf8_append` and `utf8_from_data`. Those helpers validate completed characters through the pinned width/UTF-8 logic, and pack up to three UTF-8 bytes directly or intern a larger encoded character with size/width bits. The stored key is not the Unicode scalar. `key-string.c:295–312`, `utf8.c:440–525`, `utf8.c:590–609`, `utf8.c:711–753`.
4. Otherwise, scan the ordered case-insensitive key-name table. On table miss a case-sensitive C `sscanf("User%u")` conversion with no exhaustion check accepts values up to and including `KEYC_NUSER=1000`, and returns `KEYC_USER+value`. If a named key is found, strip its `KEYC_IMPLIED_META` bit unless META was explicit, then OR the user modifiers. Failure returns `KEYC_UNKNOWN`. `key-string.c:194–209`, `key-string.c:314–323`, `tmux.h:164–166`, `tmux.h:341–355`.

The one shared name table used in both directions has 79 literal entries (27 initial function and common names, 32 C0 spellings, 4 arrows and 16 keypad keys) plus 65 mouse macro calls expanding to 20 rows each, for **1,379 entries**. The mouse calls span down/up/drag/drag-end and second/double/tripleclick for buttons 1,2,3,6–11, plus wheel up/down. Their suffixes are `Pane, Status, StatusLeft, StatusRight, StatusDefault, ScrollbarUp, ScrollbarSlider, ScrollbarDown, Empty, Border, Control0…Control9` in macro order. Use the spelling and key constants of the pin, preserving aliases and order. `key-string.c:31–192`, `tmux.h:235–297`.

`key_string_lookup_key` prints a literal key as its low byte and skips modifiers for that case. Otherwise it emits `C-`, `M-`, `S-` in that order if enabled, then masks flags/modifiers off. It handles special codes `None, Unknown, Any, FocusIn, FocusOut, PasteStart, PasteEnd, ReportDarkTheme, ReportLightTheme, Mouse, Dragging, MouseMovePane, MouseMoveStatus, MouseMoveStatusLeft, MouseMoveStatusRight, MouseMoveBorder` before user keys (`User<N>`). Next it uses the first entry with matching masked key, so `Insert` prints `IC` and `PageDown` prints `NPage`. Next it unpacks Unicode keys to UTF-8. A remaining key above 255 replaces the prefix and output with `Invalid#<saved-key-in-lowercase-hex>`. The remaining ASCII cases emit bytes 33–126 literally and 127 as `C-?`, with the octal `\…` fallback for 128–255 in the code after the Unicode test. If `with_flags` is nonzero and any flag bits are set, append brackets listing the enabled flags in order `LKCIBS` for literal, keypad, cursor, implied-meta, build-modifiers and sent; sets containing only unlisted flags yield empty brackets. Options use `with_flags=0`. Raw control codes use the table's C0 names, and parse/print need not be inverses (for example `127` from hex prints `C-?`, which the string parser treats as literal `?` with a modifier). `key-string.c:325–485`, `tmux.h:145–166`, `tmux.h:210–216`, `options.c:200–202`.

### Styles

The setter validates the final, locally stored scalar string after the write and only when the bytes do not include `#{`. For `IS_STYLE`, acceptance means `style_parse(&sy,&grid_default_cell,value)==0`. The setter neither records the parsed style as the option value nor normalizes its spelling. For `IS_COLOUR`, `style_parse_colour` initializes the style from the base, accepts an empty string as foreground -1, otherwise calls `colour_fromstring`, fails at -1 and maps colour 8 to the base foreground. `options.c:1183–1211`, `options.c:1303–1315`, `style.c:477–504`.

`style_parse` accepts empty input or a sequence of nonempty tokens separated by any run of ASCII space, comma or LF, including runs at the ends. A tab is not a token separator. Tokens are at most 255 bytes. Tests below are case-insensitive unless stated, and come in the order shown. The routine applies tokens left to right to the supplied style relative to the base cell, restoring the saved style and returning -1 on error. Successful completion returns 0. For option validation only the status is used. `style.c:68–95`, `style.c:291–299`, `options.c:1199–1203`.

| Accepted token | Exact acceptance and effect | Source |
| --- | --- | --- |
| `default` | Reset cell fg/bg/underline-colour/attributes/flags to base and clear link. Other style fields stay as they were. | `style.c:96–102` |
| `ignore`, `noignore` | Set/clear ignore. | `style.c:103–106` |
| `push-default`, `pop-default`, `set-default` | Set the indicated default operation. | `style.c:107–112` |
| `nolist`, `list=on` / `focus` / `left-marker` / `right-marker` | Set the list selector. Every other `list=` value errors. | `style.c:113–125` |
| `norange` | Reset range type, argument and string. | `style.c:126–130` |
| `range=<kind>` or `range=<kind>\|<arg>` | Require nonempty content after `range=`. Split at first pipe and reject an explicitly empty suffix. `left`/`right` require no suffix. `control` requires `strtonum` 0–9. `pane` requires `%` and 0–`UINT_MAX`. `window` requires 0–`UINT_MAX`. `session` requires `$` and 0–`UINT_MAX`. `user` requires a nonempty string, stored up to 15 bytes. Unrecognized kinds, including an empty kind before a pipe, succeed with no effect once the empty-suffix check passes. | `style.c:56–61`, `style.c:131–197`, `tmux.h:1017` |
| `noalign`, `align=left` / `centre` / `right` / `absolute-centre` | Set the alignment or restore the default. Other values error. | `style.c:197–209` |
| `fill=<colour>` | Require a nonempty accepted colour and store it, including numeric 8 for `default`. | `style.c:210–213` |
| `dim=<n>`, `dim=<n>%` | Strip a final percent if present, then require `strtonum` 0–100. | `style.c:214–220` |
| `fg=<colour>`, `bg=<colour>`, `us=<colour>` | Require a nonempty accepted colour. Value 8 restores the corresponding base field. The `?g=` match with a first byte other than `f/F/b/B` errors. | `style.c:221–242` |
| `none`, `noattr`, `nolink`, `no<attributes>` | `none` clears attributes. Suffixes `attr` and `link` are case-sensitive after the case-insensitive `no`, and respectively set `GRID_ATTR_NOATTR` and clear link. Other suffixes use attribute parsing and clear the given bits. | `style.c:243–255` |
| `width=<n>`, `width=<n>%`, `pad=<n>` | Plain width and pad require `strtonum` 0–`UINT_MAX` and are stored as `int`. Percent width requires 0–100 and sets a percentage bit. A bare `%` fails. | `style.c:256–275` |
| `link=<uri>` | Empty suffix clears link. A nonempty suffix is the whole URI token, stored via the hyperlink set as both URI and internal ID. The returned ID (possibly 0) does not determine acceptance. | `style.c:276–284`, `hyperlinks.c:140–189` |
| `<attributes>` | Parse the token as attributes and OR the bits. Any remaining token rejected by attribute parsing makes the style invalid. | `style.c:285–288` |

`attributes_fromstring` accepts single case-insensitive `none` or `default` as zero. Otherwise it combines named bits, with runs of space, comma and pipe as separators, and rejects an empty string or a leading/trailing separator. Within one style token, pipe is the remaining separator. The names and bits are `acs` 0x80, `bright`/`bold` 0x1, `dim` 0x2, `underscore` 0x4, `blink` 0x8, `reverse` 0x10, `hidden` 0x20, `italics` 0x40, `strikethrough` 0x100, `double-underscore` 0x200, `curly-underscore` 0x400, `dotted-underscore` 0x800, `dashed-underscore` 0x1000 and `overline` 0x2000. The zero words only stand alone in this subparser. `attributes.c:56–109`, `tmux.h:777–791`.

### Command-valued options

- Parse scalar `default-client-command`, command-array items and command defaults with `cmd_parse_from_string(s,NULL)`. A command block positional reaches this as `args_string`, which prints its command list with flags 0, then the setter passes that text through the same parser. A supplied empty string is a valid empty command list for the scalar and when setting an explicit item. Whole-array assignment of the empty string adds no item. `options-table.c:370–374`, `options.c:336–350`, `options.c:576–598`, `options.c:645–660`, `options.c:1343–1352`, `arguments.c:119–130`, `cmd-parse.y:1045–1051`.
- Null parse input is zero-initialized, with `CMD_PARSE_ONEGROUP` (0x10) added by `cmd_parse_from_string` before calling `cmd_parse_from_buffer` with byte length `strlen(s)`. There is no initial NOALIAS, PARSEONLY, QUIET, or VERBOSE, and no filename, client or command-queue item in this input. Default alias expansion consults the current server's `command-alias` array in key order, finds exact name before its first `=` and uses the first matching suffix. Expansion is guarded from recursive custom-alias expansion. The parser can see global environment and active conditional assignments can write it. Errors are forwarded as parser text without a filename prefix from this parse call. `tmux.h:2021–2034`, `cmd-parse.y:241–266`, `cmd-parse.y:600–610`, `cmd-parse.y:767–819`, `cmd-parse.y:861–865`, `cmd-parse.y:879–937`, `cmd-parse.y:967–983`, `cmd-parse.y:1034–1062`, `cmd.c:429–458`.
- `cmd_list_print(list,0)` prints canonical command names and printed argument lists. It joins same-group neighbours with ` ; ` and different-group neighbours with ` ;; `, with no escaped delimiters or suppression of group distinctions. Nested command arguments print as `{ <list> }` and string arguments use `args_escape`. The option formatter does not add argument quotes to an entire printed command. Reuse `Tmuxspec.Parse.parseString`, `printList` and `escape`, with the current option-derived alias provider in the parse context and the parser's resulting environment threaded into state. The unescaped list printer is the relevant entry point. `cmd.c:578–590`, `cmd.c:683–720`, `arguments.c:522–543`, `options.c:188–194`, `cmd-show-options.c:30–37`, `Tmuxspec/Parse/Parser.lean:20–32`, `Tmuxspec/Parse/Print.lean:71–87`, `Tmuxspec/Parse/Print.lean:105–130`.

## 6. First-model boundary and differential coverage

| Model decision | What the differential harness can check or loses |
| --- | --- |
| Model tree state, name/scope rules, error precedence, whole-entry inheritance, keyed arrays, partial mutations, defaults, scalar strings, `NUMBER`, `FLAG`, `CHOICE`, and `COLOUR` in full. Generate option metadata and the X11 table from the pin. Reuse parser argument escaping. `options.c:188–222`, `options.c:547–679`, `options.c:1014–1137`, `options.c:1214–1355`, `colour.c:226–291`, `colour.c:387–462`, `colour.c:566–1172` | Compare deterministic stdout/stderr and ensuing local/effective state after each command, including failed operations, raw colour-validated strings, named RGB, and canonical numeric colours. Distinguish no output from an empty line. |
| Reuse `Tmuxspec/Parse` for `COMMAND` including built-in hook storage. Model the `IS_STYLE` acceptance predicate fully using the grammar above, and validate `IS_COLOUR` with the full colour converter. Treat hyperlink IDs and application of styles to cells as external effects. `options.c:576–598`, `options.c:1199–1211`, `options.c:1343–1352`, `style.c:68–299`, `Tmuxspec/Parse/Parser.lean:24–32` | Compare parser errors, command normalization, style rejections and rollback. The option harness cannot establish rendered style or hyperlink behavior. It can test storage of commands independently of firing them. |
| Initially take key conversion in both directions as given functions. Import a finite input/output corpus including literals, named aliases, modifiers, C0, numeric and Unicode examples. A later full port can generate the key table and model encoded UTF-8 and width state. `key-string.c:31–485`, `utf8.c:440–525`, `utf8.c:556–609` | The harness can still catch scope, unset and print dispatch defects for keys in its independent fixture, but cannot prove conversion agreement outside the fixture. Feeding tmux answers to the model during a comparison would also hide converter discrepancies for those inputs. |
| Parameterize host prerequisites and format evaluation (target/client context, shell predicate, profile constants, template expansion). Implement option-specific format bindings and default rendering explicitly. Test simple deterministic formats against the fixture, export push and hook/monitor actions and keep their rendering, event execution and clock effects external at first. `tmux.c:80–123`, `tmux.c:524–554`, `format.c:6940–6977`, `cmd-show-options.c:30–39`, `cmd-show-options.c:228–258`, `options.c:1358–1475`, `hooks.c:105–197` | Identical injected inputs isolate option behavior. This does not test general formats, machine-dependent shell checks, visible redraws, asynchronous monitor events, recursive hook execution or timestamps. Add integration scenarios where those effects enter the comparison. Exclude source-undefined paths described in section 3 from deterministic comparisons. |

## 7. Derived command cases

Each group starts with fresh table defaults and the startup overrides above, ordinary forked startup, no config changes, and empty local option trees. Session `s` has windows `@0` (index 0, active) and `@1` (index 1). Pane IDs are `%0` and `%1` in window `@0` (active pane `%0`) and `%2` in `@1`. Unspecified targets resolve to the current `s:@0.%0` state. There are no external events or monitor ticks between the commands in a group. Read each group from top to bottom, carrying its mutations forward even after error. Each row is a separate command invocation by a UTF-8 command-line client. Quotes group a single literal argument, and braces denote a parsed command block in the one row using them. `∅` means no output, `ε` one blank output line, and `␠` a final literal space. Each `<br>` in a result separates output lines, and `Error` identifies stderr text without adding a prefix to it. `cmd-find.c:988–1012`, `cmd-find.c:1097–1116`, `cmd-queue.c:820–879`, `server-client.c:3218–3256`.

### A. Names, flags, scope, and scalar values

| Case | Invocation | Exact output or error | Source |
| --- | --- | --- | --- |
| DERIVED A01 | `show-options -s -t %999 escape-time` | `escape-time 10` | `options.c:1036–1040`, `options-table.c:391–399` |
| DERIVED A02 | `show-options -t %999` | Error `no such session: %999` | `cmd-find.c:518–529`, `options.c:1122–1135` |
| DERIVED A03 | `show-options -w -t %999` | Error `no such window: %999` | `cmd-find.c:518–529`, `options.c:1108–1121` |
| DERIVED A04 | `show-options -gp -t %999 cursor-style` | Error `no such pane: %999` | `options.c:1054–1064` |
| DERIVED A05 | `set-option -q -t %999 status off` | ∅ | `options.c:1041–1052`, `cmd-set-option.c:281–290` |
| DERIVED A06 | `set-option st 1` | Error `ambiguous option: st` | `options.c:839–855`, `options-table.c:1006–1023`, `cmd-set-option.c:262–270` |
| DERIVED A07 | `show-options CLOCK-MODE-COLOUR` | Error `invalid option: CLOCK-MODE-COLOUR` | `options.c:836–863`, `cmd-show-options.c:125–132` |
| DERIVED A08 | `show-options -g display-panes-colo` | `display-panes-colour themeblue` | `options-table.c:1346–1361`, `options.c:836–863`, `options.c:1066–1070` |
| DERIVED A09 | `show-options -q 'base-index[]'` | ∅ | `options.c:770–774`, `cmd-show-options.c:125–132` |
| DERIVED A10 | `set-window-option -t @1 base-ind ' +08'` | ∅ | `options.c:839–863`, `options.c:1041–1052`, `options.c:1316–1323`, `compat/strtonum.c:49–58` |
| DERIVED A11 | `show-options -sp -t %0 'base-index[0003]'` | `base-index[3] 8` | `options.c:62–76`, `options.c:755`, `options.c:1041–1052`, `cmd-show-options.c:30–37` |
| DERIVED A12 | `set-option -q 'base-index[0003]' 5` | Error `not an array: base-index[0003]` | `cmd-set-option.c:294–298` |
| DERIVED A13 | `set-option -q base-index -1` | Error `value is too small: -1` | `options-table.c:773–779`, `options.c:1316–1321` |
| DERIVED A14 | `set-option base-index '1 '` | Error `value is invalid: 1␠` | `compat/strtonum.c:49–58`, `options.c:1316–1321` |
| DERIVED A15 | `set-option buffer-limit 999999999999999999999` | Error `value is too large: 999999999999999999999` | `options-table.c:302–307`, `compat/strtonum.c:49–58`, `options.c:1316–1321` |
| DERIVED A16 | `set-option base-index` | Error `empty value` | `options.c:1287–1293` |
| DERIVED A17 | `set-option -o base-index 4` | Error `already set: base-index` | `cmd-set-option.c:300–318` |
| DERIVED A18 | `set-option -oq base-index 4` | ∅ (keeps 8) | `cmd-set-option.c:300–318` |
| DERIVED A19 | `set-option -ou base-index` | ∅ (removes the local entry) | `cmd-set-option.c:300–341`, `options.c:1479–1493` |
| DERIVED A20 | `show-window-options -t @1 base-index` | ∅ | `options.c:1041–1052`, `cmd-show-options.c:144–168` |
| DERIVED A21 | `show-options -A base-index` | `base-index* 0` | `options-table.c:773–779`, `cmd-show-options.c:30–37`, `cmd-show-options.c:144–161` |
| DERIVED A22 | `set-option -g status 3` | ∅ | `options-table.c:41–43`, `options.c:1041–1044`, `options.c:1239–1273` |
| DERIVED A23 | `set-option -o status` | ∅ (creates local index 3) | `cmd-set-option.c:300–318`, `options.c:1262–1273` |
| DERIVED A24 | `show-options status` | `status 3` | `options-table.c:41–43`, `options.c:212–214` |
| DERIVED A25 | `set-option status ON` | Error `unknown value: ON` | `options-table.c:41–43`, `options.c:1239–1254` |
| DERIVED A26 | `set-option status ''` | Error `unknown value:␠` | `options.c:1239–1271` |
| DERIVED A27 | `set-option -gu status` | ∅ | `options.c:1479–1493` |
| DERIVED A28 | `show-options -g status` | `status on` | `options-table.c:41–43`, `options-table.c:1006–1012` |
| DERIVED A29 | `set-option renumber-windows ''` | ∅ | `options-table.c:965–971`, `options.c:1215–1235` |
| DERIVED A30 | `show-options renumber-windows` | `renumber-windows on` | `options.c:206–211`, `options.c:1220–1235` |
| DERIVED A31 | `set-option renumber-windows TRUE` | Error `bad value: TRUE` | `options.c:1215–1235` |
| DERIVED A32 | `set-option default-size '1junkx2tail'` | ∅ | `options-table.c:805–810`, `options.c:1195–1198` |
| DERIVED A33 | `show-options default-size` | `default-size 1junkx2tail` | `options.c:220–222`, `cmd-show-options.c:30–37` |
| DERIVED A34 | `set-option default-shell relative` | Error `not a suitable shell: relative` | `tmux.c:97–107`, `options.c:1189–1194` |
| DERIVED A35 | `set-option default-command` | Error `empty value` | `options.c:1287–1293` |
| DERIVED A36 | `set-option default-command ''` | ∅ | `options.c:1287–1315` |
| DERIVED A37 | `show-options -v default-command` | ε | `cmd-show-options.c:30–37`, `server-client.c:3230–3256` |

### B. User entries and pane unsets

| Case | Invocation | Exact output or error | Source |
| --- | --- | --- | --- |
| DERIVED B01 | `set-option -g @parent outer` | ∅ | `options.c:1122–1125`, `cmd-set-option.c:342–349` |
| DERIVED B02 | `show-options -A @parent` | `@parent* outer` | `cmd-show-options.c:30–37`, `cmd-show-options.c:144–161` |
| DERIVED B03 | `show-options @parent` | Error `invalid option: @parent` | `cmd-show-options.c:144–167` |
| DERIVED B04 | `show-options -q @parent` | ∅ | `cmd-show-options.c:163–167` |
| DERIVED B05 | `set-option -a @parent inner` | ∅ (starts a local string) | `options.c:941–954` |
| DERIVED B06 | `show-options '@parent[004]'` | `@parent[4] inner` | `options.c:62–76`, `options.c:755`, `cmd-show-options.c:30–37` |
| DERIVED B07 | `set-option -q '@parent[004]' new` | Error `not an array: @parent[004]` | `cmd-set-option.c:294–298` |
| DERIVED B08 | `set-option -F -t %1 '@#{session_name}' '#{pane_id}'` | ∅ | `cmd-set-option.c:251–279`, `format.c:2445–2452`, `format.c:3032–3039` |
| DERIVED B09 | `show-options @s` | `@s "%1"` | `cmd-show-options.c:30–37`, `arguments.c:604–648` |
| DERIVED B10 | `show-options -v @s` | `%1` | `cmd-show-options.c:30–37` |
| DERIVED B11 | `set-option -spgw -t %999 @place root` | ∅ | `options.c:1093–1096`, `cmd-set-option.c:342–349` |
| DERIVED B12 | `show-options -s @place` | `@place root` | `options.c:1093–1096`, `cmd-show-options.c:30–37` |
| DERIVED B13 | `set-window-option -t @1 @place window` | ∅ | `cmd-set-option.c:241`, `options.c:1108–1121` |
| DERIVED B14 | `show-window-options -t @1 @place` | `@place window` | `cmd-show-options.c:100`, `options.c:1108–1121` |
| DERIVED B15 | `set-option -t @0 allow-rename on` | ∅ | `options-table.c:1283–1289`, `options.c:1054–1078`, `options.c:1215–1235` |
| DERIVED B16 | `set-option -p -t %0 allow-rename off` | ∅ | `options.c:1054–1064`, `options.c:1215–1235` |
| DERIVED B17 | `set-option -gp -t %1 allow-rename off` | ∅ | `options.c:1054–1064`, `options.c:1215–1235` |
| DERIVED B18 | `set-option -p -t %2 allow-rename on` | ∅ | `options.c:1054–1064`, `options.c:1215–1235` |
| DERIVED B19 | `set-option -oU -t @0 allow-rename` | Error `already set: allow-rename` | `cmd-set-option.c:300–333` |
| DERIVED B20 | `show-options -p -t %0 allow-rename` | `allow-rename off` | `cmd-set-option.c:300–333`, `options.c:206–211` |
| DERIVED B21 | `set-option -gU -t @0 allow-rename` | ∅ | `cmd-set-option.c:320–341`, `options.c:1479–1493` |
| DERIVED B22 | `show-options -pA -t %0 allow-rename` | `allow-rename* on` | `cmd-show-options.c:30–37`, `cmd-show-options.c:144–161` |
| DERIVED B23 | `show-options -pA -t %1 allow-rename` | `allow-rename* on` | `cmd-show-options.c:30–37`, `cmd-show-options.c:144–161` |
| DERIVED B24 | `show-options -pA -t %2 allow-rename` | `allow-rename on` | `cmd-set-option.c:320–333`, `cmd-show-options.c:144–161` |
| DERIVED B25 | `set-option -U -t @0 allow-rename` | ∅ | `cmd-set-option.c:320–341`, `options.c:1479–1493` |
| DERIVED B26 | `show-options -pA -t %1 allow-rename` | `allow-rename* off` | `options-table.c:1283–1289`, `cmd-show-options.c:144–161` |

### C. Keyed arrays and conversion after partial failure

| Case | Invocation | Exact output or error | Source |
| --- | --- | --- | --- |
| DERIVED C01 | `set-option -t @0 pane-colours 'red,BLUE'` | ∅ | `options-table.c:1629–1635`, `options.c:615–628`, `options.c:638–679` |
| DERIVED C02 | `show-options -pA -t %1 pane-colors` | `pane-colours[0]* red`<br>`pane-colours[1]* blue` | `options-table.c:288`, `cmd-show-options.c:30–37`, `cmd-show-options.c:144–161`, `cmd-show-options.c:200–211` |
| DERIVED C03 | `set-option -op -t %1 'pane-colors[zz]' color+08` | ∅ | `cmd-set-option.c:300–318`, `cmd-set-option.c:359–379`, `colour.c:412–417` |
| DERIVED C04 | `show-options -pA -t %1 'pane-colours[000]'` | `pane-colours[0]␠` | `options.c:62–76`, `options.c:746–755`, `cmd-show-options.c:30–37`, `cmd-show-options.c:144–161` |
| DERIVED C05 | `set-option -p -t %1 'pane-colours[0002]' '#AA00BB'` | ∅ | `options.c:62–76`, `colour.c:395–404` |
| DERIVED C06 | `set-option -p -t %1 'pane-colours[-1]' AliceBlue` | ∅ | `options.c:40–76`, `colour.c:572`, `colour.c:1167–1170` |
| DERIVED C07 | `show-options -p -t %1 pane-colours` | `pane-colours[2] #aa00bb`<br>`pane-colours[-1] #f0f8ff`<br>`pane-colours[zz] colour8` | `options.c:79–98`, `colour.c:241–249`, `cmd-show-options.c:200–211` |
| DERIVED C08 | `set-option -ap -t %1 'pane-colours[02]' gray100` | ∅ | `options.c:615–628`, `colour.c:1155–1165` |
| DERIVED C09 | `show-options -p -t %1 'pane-colours[2]'` | `pane-colours[2] #ffffff` | `colour.c:241–245`, `colour.c:1155–1165` |
| DERIVED C10 | `set-option -p -t %1 pane-colours 'red,bogus,cyan'` | Error `bad colour: bogus` | `cmd-set-option.c:359–373`, `options.c:615–628`, `options.c:659–675` |
| DERIVED C11 | `show-options -pA -t %1 pane-colours` | `pane-colours[0] red` | `options.c:659–675`, `cmd-show-options.c:144–161`, `cmd-show-options.c:200–211` |
| DERIVED C12 | `set-option -pu -t %1 'pane-colours[0]'` | ∅ | `options.c:568–574`, `options.c:1479–1493` |
| DERIVED C13 | `show-options -pA -t %1 pane-colours` | `pane-colours` | `cmd-show-options.c:144–161`, `cmd-show-options.c:202–218` |
| DERIVED C14 | `show-options -pv -t %1 pane-colours` | ∅ | `cmd-show-options.c:202–215` |
| DERIVED C15 | `show-options -pv -t %1 'pane-colours[0]'` | ε | `options.c:746–755`, `cmd-show-options.c:30–37`, `cmd-show-options.c:200–201`, `server-client.c:3230–3256` |
| DERIVED C16 | `set-option -pu -t %1 pane-colours` | ∅ | `options.c:1479–1493` |
| DERIVED C17 | `show-options -pA -t %1 'pane-colours[01]'` | `pane-colours[1]* blue` | `options.c:62–76`, `cmd-show-options.c:30–37`, `cmd-show-options.c:144–161` |
| DERIVED C18 | `show-options -pA -t %2 pane-colours` | `pane-colours` | `options-table.c:1629–1635`, `cmd-show-options.c:144–161`, `cmd-show-options.c:202–218` |
| DERIVED C19 | `set-option -a update-environment 'a,b a'` | ∅ | `options-table.c:1210–1219`, `cmd-set-option.c:359–373`, `options.c:638–679` |
| DERIVED C20 | `set-option -a 'update-environment[01]' ' + c'` | ∅ | `options.c:62–76`, `options.c:600–612` |
| DERIVED C21 | `show-options update-environment` | `update-environment[0] a`<br>`update-environment[1] "b + c"`<br>`update-environment[2] a` | `options.c:600–612`, `cmd-show-options.c:30–37`, `cmd-show-options.c:200–211`, `arguments.c:608–640` |
| DERIVED C22 | `show-options 'update-environment[99]'` | `update-environment[99] ''` | `options.c:746–753`, `cmd-show-options.c:30–37`, `arguments.c:613–616` |
| DERIVED C23 | `set-option -q 'update-environment[4294967296]' x` | ∅ on a 32-bit `u_int` profile | `options.c:40–59`, `options.c:775–781`, `cmd-set-option.c:262–270` |
| DERIVED C24 | `set-option -a user-keys 'a b,,c'` | ∅ | `options-table.c:734–743`, `options.c:659–675` |
| DERIVED C25 | `show-options user-keys` | `user-keys[0] "a b"`<br>`user-keys[1] c` | `options.c:659–675`, `cmd-show-options.c:30–37`, `cmd-show-options.c:200–211` |

### D. Style, colour, key, and command scalars

| Case | Invocation | Exact output or error | Source |
| --- | --- | --- | --- |
| DERIVED D01 | `set-option -q status-left-style no-such-attribute` | Error `invalid style: no-such-attribute` | `options.c:1199–1203`, `options.c:1303–1315`, `style.c:245–255` |
| DERIVED D02 | `show-options -A status-left-style` | `status-left-style default` (now local) | `options-table.c:1084–1091`, `options.c:952–963`, `options.c:1303–1315`, `cmd-show-options.c:144–161` |
| DERIVED D03 | `set-option status-style fg=red` | ∅ | `style.c:221–235` |
| DERIVED D04 | `set-option -a status-style bold` | ∅ | `options-table.c:1129–1136`, `options.c:941–949` |
| DERIVED D05 | `show-options status-style` | `status-style fg=red,bold` | `options.c:941–949`, `arguments.c:608–648` |
| DERIVED D06 | `set-option status-style 'range=unknown\|stuff'` | ∅ | `style.c:131–197` |
| DERIVED D07 | `set-option status-style 'range=unknown\|'` | Error `invalid style: range=unknown\|` | `style.c:131–137`, `options.c:1199–1203` |
| DERIVED D08 | `set-option -a status-style dim=101%` | Error `invalid style: range=unknown\|stuff,dim=101%` | `options.c:941–949`, `options.c:1199–1203`, `style.c:214–220` |
| DERIVED D09 | `set-option status-style 'garbage#{'` | ∅ | `options.c:1199–1203` |
| DERIVED D10 | `show-options status-style` | `status-style "garbage#{"` | `options.c:220–222`, `arguments.c:608–648` |
| DERIVED D11 | `set-window-option -t @0 clock-mode-color '#AA00BB'` | ∅ | `options-table.c:284`, `options-table.c:1322–1327`, `options.c:1205–1209` |
| DERIVED D12 | `show-window-options -t @0 clock-mode-colour` | `clock-mode-colour "#AA00BB"` | `options.c:220–222`, `arguments.c:608–648` |
| DERIVED D13 | `set-option status-bg '#AA00BB'` | ∅ | `options-table.c:1014–1020`, `options.c:1332–1338` |
| DERIVED D14 | `show-options status-bg` | `status-bg #aa00bb` | `options.c:203–205`, `colour.c:241–245` |
| DERIVED D15 | `set-option status-bg 8` | Error `bad colour: 8` | `colour.c:419–461`, `options.c:1332–1336` |
| DERIVED D16 | `set-option status-bg terminal` | ∅ | `colour.c:419–422` |
| DERIVED D17 | `show-options status-bg` | `status-bg terminal` | `colour.c:269–272` |
| DERIVED D18 | `set-option clock-mode-color none` | Error `invalid colour: none` | `options.c:1205–1209`, `colour.c:387–462` |
| DERIVED D19 | `set-option clock-mode-color ''` | ∅ | `style.c:477–495` |
| DERIVED D20 | `show-options clock-mode-color` | `clock-mode-colour ''` | `options-table.c:284`, `arguments.c:613–616` |
| DERIVED D21 | `set-option prefix 's-M-c-PageDown'` | ∅ | `key-string.c:54–56`, `key-string.c:213–239`, `key-string.c:314–323` |
| DERIVED D22 | `show-options prefix` | `prefix C-M-S-NPage` | `key-string.c:54–56`, `key-string.c:345–352`, `key-string.c:427–435` |
| DERIVED D23 | `set-option prefix User1000tail` | ∅ | `key-string.c:194–209`, `tmux.h:164` |
| DERIVED D24 | `show-options prefix` | `prefix User1000` | `key-string.c:421–425` |
| DERIVED D25 | `set-option prefix2 M-Any` | Error `bad key: M-Any` | `key-string.c:253–257`, `key-string.c:290–320`, `options.c:1324–1329` |
| DERIVED D26 | `set-option default-client-command 'display -p "foo bar"'` | ∅ | `options.c:1343–1351`, `cmd-display-message.c:38–44`, `cmd.c:469–475` |
| DERIVED D27 | `show-options default-client-command` | `default-client-command display-message -p "foo bar"` | `cmd.c:578–590`, `options.c:188–194`, `cmd-show-options.c:30–37` |
| DERIVED D28 | `set-option default-client-command has-invalid-command` | Error `unknown command: has-invalid-command` | `cmd.c:486–492`, `cmd-parse.y:600–610`, `options.c:1343–1348` |
| DERIVED D29 | `set-option default-client-command ''` | ∅ | `cmd-parse.y:1045–1051`, `options.c:1343–1351` |
| DERIVED D30 | `show-options default-client-command` | `default-client-command␠` | `cmd.c:685–720`, `cmd-show-options.c:30–37` |
| DERIVED D31 | `set-option -u default-client-command` | ∅ | `options.c:336–350`, `options.c:1479–1493` |
| DERIVED D32 | `show-options default-client-command` | `default-client-command new-session` | `options-table.c:370–374`, `options.c:188–194`, `cmd-show-options.c:30–37` |

### E. Hook arrays, order, formats, and monitors

| Case | Invocation | Exact output or error | Source |
| --- | --- | --- | --- |
| DERIVED E01 | `set-option -w -t @0 @z ordinary` | ∅ | `options.c:1108–1121`, `cmd-set-option.c:342–349` |
| DERIVED E02 | `set-hook -w -t @0 @ev 'display-message U'` | ∅ | `cmd-set-option.c:342–349`, `hooks.c:251–279` |
| DERIVED E03 | `set-option -w -t @0 @a first` | ∅ | `options.c:1108–1121`, `cmd-set-option.c:342–349` |
| DERIVED E04 | `set-option -t @0 aggressive-resize on` | ∅ | `options-table.c:1262–1270`, `options.c:1215–1235` |
| DERIVED E05 | `set-option -t @0 pane-status-style bold` | ∅ | `options-table.c:1147–1155`, `attributes.c:67–81` |
| DERIVED E06 | `set-hook -t @0 'window-created[001]' 'display-message old'` | ∅ | `options-table.c:2052–2053`, `options.c:62–76`, `options.c:576–598` |
| DERIVED E07 | `set-hook -a -t @0 'window-created[1]' { display-message A ; display-message B }` | ∅ | `cmd-set-option.c:79–88`, `arguments.c:119–130`, `options.c:576–598` |
| DERIVED E08 | `set-hook -a -t @0 window-created 'display-message hi,there'` | ∅ (fills key 0, keeps key 1) | `options-table.c:266–273`, `options.c:645–657` |
| DERIVED E09 | `show-options -t @0 window-created` | `window-created[0] display-message hi,there`<br>`window-created[1] display-message A ; display-message B` | `cmd-show-options.c:150–161`, `cmd-show-options.c:200–211`, `cmd.c:685–720` |
| DERIVED E10 | `show-options -w -t @0` | `@a first`<br>`@z ordinary`<br>`pane-status-style bold`<br>`aggressive-resize on` | `cmd-show-options.c:349–393`, `options-table.c:1147`, `options-table.c:1262` |
| DERIVED E11 | `show-options -wH -t @0` | `@a first`<br>`@ev "display-message U"`<br>`@z ordinary`<br>`pane-status-style bold`<br>`aggressive-resize on`<br>`window-created[0] display-message hi,there`<br>`window-created[1] display-message A ; display-message B` | `cmd-show-options.c:30–37`, `cmd-show-options.c:200–211`, `cmd-show-options.c:349–393` |
| DERIVED E12 | `show-hooks -w -t @0 -F '#{option_is_hook}:#{option_is_user}:#{option_name}'` | `0:1:@ev`<br>`1:0:window-created`<br>`1:0:window-created` | `cmd-show-options.c:200–211`, `cmd-show-options.c:220–237`, `cmd-show-options.c:349–393` |
| DERIVED E13 | `show-hooks -t @0 aggressive-resize` | `aggressive-resize on` | `cmd-show-options.c:135–162`, `options.c:1066–1078` |
| DERIVED E14 | `set-hook -E nope` | Error `event name must start with @` | `cmd-set-option.c:108–113` |
| DERIVED E15 | `set-hook -E @ev unused` | Error `too many arguments` | `cmd-set-option.c:99–106` |
| DERIVED E16 | `set-hook` | Error `missing argument` | `cmd-set-option.c:246–249` |
| DERIVED E17 | `set-window-option -U @z` | Error `command set-window-option: unknown flag -U` | `cmd-set-option.c:52–63`, `arguments.c:238–241`, `cmd.c:533–537` |
| DERIVED E18 | `set-hook -R missing-hook-name` | ∅ | `cmd-set-option.c:254–259`, `hooks.c:124–145` |
| DERIVED E19 | `set-hook -B '@watch:%x:foo'` | Error `invalid subscription: @watch:%x:foo` | `cmd-set-option.c:153–164`, `monitor.c:609–620` |
| DERIVED E20 | `set-hook -B 'watch::foo'` | Error `monitor hook name must start with @` | `cmd-set-option.c:160–169`, `monitor.c:617–625` |
| DERIVED E21 | `set-hook -B '@watch:%1junk:#{pane_id}:tail'` | ∅ | `monitor.c:599–625`, `hooks.c:421–443` |
| DERIVED E22 | `show-hooks -B '@watch[somekey]'` | `@watch:%1:#{pane_id}:tail` | `cmd-show-options.c:38–39`, `cmd-show-options.c:150–161`, `cmd-show-options.c:277–319` |
| DERIVED E23 | `show-hooks -B -F '#{hook_monitor_target}/#{hook_monitor_format}/#{option_is_hook}'` | `%1/#{pane_id}:tail/1` | `cmd-show-options.c:112–120`, `cmd-show-options.c:277–333` |
| DERIVED E24 | `show-options @watch` | `@watch ''` | `hooks.c:428–432`, `cmd-show-options.c:30–37`, `arguments.c:613–616` |
| DERIVED E25 | `set-hook -u -B @watch` | ∅ | `cmd-set-option.c:153–183`, `hooks.c:338–352` |
| DERIVED E26 | `show-hooks -B @watch` | ∅ (entry exists, monitor absent) | `hooks.c:447–455`, `cmd-show-options.c:277–279` |
| DERIVED E27 | `show-options @watch` | `@watch ''` | `hooks.c:338–352`, `cmd-show-options.c:30–37` |

### F. Empty inherited arrays and the all-option formatter

| Case | Invocation | Exact output or error | Source |
| --- | --- | --- | --- |
| DERIVED F01 | `set-window-option -g @windowParent outside` | ∅ | `options.c:1108–1112`, `cmd-set-option.c:342–349` |
| DERIVED F02 | `show-options -pA -t %2 @windowParent` | `@windowParent* outside` | `options.c:1098–1107`, `options.c:284–296`, `cmd-show-options.c:144–161` |
| DERIVED F03 | `show-options -pA -t %2 -F '#{option_name}:#{option_is_parent}:#{option_has_value}' pane-colours` | `pane-colours:0:0` | `cmd-show-options.c:144–161`, `cmd-show-options.c:211–237` |
| DERIVED F04 | `show-options -pA -t %2 -F '#{option_name}:#{option_is_parent}:#{option_has_value}'` | The 22 lines below | `cmd-show-options.c:211–237`, `cmd-show-options.c:349–393`, `options-table.c:354–367`, `options-table.c:1272–1838` |

```text
cursor-colour:1:1
cursor-style:1:1
allow-passthrough:1:1
allow-rename:1:1
allow-set-title:1:1
alternate-screen:1:1
copy-mode-position-format:1:1
pane-active-border-style:1:1
pane-border-format:1:1
pane-border-lines:1:1
pane-border-status:1:1
pane-border-style:1:1
pane-colours:1:0
pane-scrollbars-style:1:1
remain-on-exit:1:1
remain-on-exit-format:1:1
scroll-on-clear:1:1
switch-mode-match-style:1:1
synchronize-panes:1:1
tree-mode-preview-format:1:1
window-active-style:1:1
window-style:1:1
```

## Appendix. X11 colour names

Each cell is one case-insensitive name and its six-digit RGB payload. Read across each row, then down, in source order. Spaces within names are literal. The prefix and built-in rules in section 5 run before this table. `colour.c:572–1149`.

```text
AliceBlue=f0f8ff	AntiqueWhite=faebd7	AntiqueWhite1=ffefdb	AntiqueWhite2=eedfcc
AntiqueWhite3=cdc0b0	AntiqueWhite4=8b8378	BlanchedAlmond=ffebcd	BlueViolet=8a2be2
CadetBlue=5f9ea0	CadetBlue1=98f5ff	CadetBlue2=8ee5ee	CadetBlue3=7ac5cd
CadetBlue4=53868b	CornflowerBlue=6495ed	DarkBlue=00008b	DarkCyan=008b8b
DarkGoldenrod=b8860b	DarkGoldenrod1=ffb90f	DarkGoldenrod2=eead0e	DarkGoldenrod3=cd950c
DarkGoldenrod4=8b6508	DarkGray=a9a9a9	DarkGreen=006400	DarkGrey=a9a9a9
DarkKhaki=bdb76b	DarkMagenta=8b008b	DarkOliveGreen=556b2f	DarkOliveGreen1=caff70
DarkOliveGreen2=bcee68	DarkOliveGreen3=a2cd5a	DarkOliveGreen4=6e8b3d	DarkOrange=ff8c00
DarkOrange1=ff7f00	DarkOrange2=ee7600	DarkOrange3=cd6600	DarkOrange4=8b4500
DarkOrchid=9932cc	DarkOrchid1=bf3eff	DarkOrchid2=b23aee	DarkOrchid3=9a32cd
DarkOrchid4=68228b	DarkRed=8b0000	DarkSalmon=e9967a	DarkSeaGreen=8fbc8f
DarkSeaGreen1=c1ffc1	DarkSeaGreen2=b4eeb4	DarkSeaGreen3=9bcd9b	DarkSeaGreen4=698b69
DarkSlateBlue=483d8b	DarkSlateGray=2f4f4f	DarkSlateGray1=97ffff	DarkSlateGray2=8deeee
DarkSlateGray3=79cdcd	DarkSlateGray4=528b8b	DarkSlateGrey=2f4f4f	DarkTurquoise=00ced1
DarkViolet=9400d3	DeepPink=ff1493	DeepPink1=ff1493	DeepPink2=ee1289
DeepPink3=cd1076	DeepPink4=8b0a50	DeepSkyBlue=00bfff	DeepSkyBlue1=00bfff
DeepSkyBlue2=00b2ee	DeepSkyBlue3=009acd	DeepSkyBlue4=00688b	DimGray=696969
DimGrey=696969	DodgerBlue=1e90ff	DodgerBlue1=1e90ff	DodgerBlue2=1c86ee
DodgerBlue3=1874cd	DodgerBlue4=104e8b	FloralWhite=fffaf0	ForestGreen=228b22
GhostWhite=f8f8ff	GreenYellow=adff2f	HotPink=ff69b4	HotPink1=ff6eb4
HotPink2=ee6aa7	HotPink3=cd6090	HotPink4=8b3a62	IndianRed=cd5c5c
IndianRed1=ff6a6a	IndianRed2=ee6363	IndianRed3=cd5555	IndianRed4=8b3a3a
LavenderBlush=fff0f5	LavenderBlush1=fff0f5	LavenderBlush2=eee0e5	LavenderBlush3=cdc1c5
LavenderBlush4=8b8386	LawnGreen=7cfc00	LemonChiffon=fffacd	LemonChiffon1=fffacd
LemonChiffon2=eee9bf	LemonChiffon3=cdc9a5	LemonChiffon4=8b8970	LightBlue=add8e6
LightBlue1=bfefff	LightBlue2=b2dfee	LightBlue3=9ac0cd	LightBlue4=68838b
LightCoral=f08080	LightCyan=e0ffff	LightCyan1=e0ffff	LightCyan2=d1eeee
LightCyan3=b4cdcd	LightCyan4=7a8b8b	LightGoldenrod=eedd82	LightGoldenrod1=ffec8b
LightGoldenrod2=eedc82	LightGoldenrod3=cdbe70	LightGoldenrod4=8b814c	LightGoldenrodYellow=fafad2
LightGray=d3d3d3	LightGreen=90ee90	LightGrey=d3d3d3	LightPink=ffb6c1
LightPink1=ffaeb9	LightPink2=eea2ad	LightPink3=cd8c95	LightPink4=8b5f65
LightSalmon=ffa07a	LightSalmon1=ffa07a	LightSalmon2=ee9572	LightSalmon3=cd8162
LightSalmon4=8b5742	LightSeaGreen=20b2aa	LightSkyBlue=87cefa	LightSkyBlue1=b0e2ff
LightSkyBlue2=a4d3ee	LightSkyBlue3=8db6cd	LightSkyBlue4=607b8b	LightSlateBlue=8470ff
LightSlateGray=778899	LightSlateGrey=778899	LightSteelBlue=b0c4de	LightSteelBlue1=cae1ff
LightSteelBlue2=bcd2ee	LightSteelBlue3=a2b5cd	LightSteelBlue4=6e7b8b	LightYellow=ffffe0
LightYellow1=ffffe0	LightYellow2=eeeed1	LightYellow3=cdcdb4	LightYellow4=8b8b7a
LimeGreen=32cd32	MediumAquamarine=66cdaa	MediumBlue=0000cd	MediumOrchid=ba55d3
MediumOrchid1=e066ff	MediumOrchid2=d15fee	MediumOrchid3=b452cd	MediumOrchid4=7a378b
MediumPurple=9370db	MediumPurple1=ab82ff	MediumPurple2=9f79ee	MediumPurple3=8968cd
MediumPurple4=5d478b	MediumSeaGreen=3cb371	MediumSlateBlue=7b68ee	MediumSpringGreen=00fa9a
MediumTurquoise=48d1cc	MediumVioletRed=c71585	MidnightBlue=191970	MintCream=f5fffa
MistyRose=ffe4e1	MistyRose1=ffe4e1	MistyRose2=eed5d2	MistyRose3=cdb7b5
MistyRose4=8b7d7b	NavajoWhite=ffdead	NavajoWhite1=ffdead	NavajoWhite2=eecfa1
NavajoWhite3=cdb38b	NavajoWhite4=8b795e	NavyBlue=000080	OldLace=fdf5e6
OliveDrab=6b8e23	OliveDrab1=c0ff3e	OliveDrab2=b3ee3a	OliveDrab3=9acd32
OliveDrab4=698b22	OrangeRed=ff4500	OrangeRed1=ff4500	OrangeRed2=ee4000
OrangeRed3=cd3700	OrangeRed4=8b2500	PaleGoldenrod=eee8aa	PaleGreen=98fb98
PaleGreen1=9aff9a	PaleGreen2=90ee90	PaleGreen3=7ccd7c	PaleGreen4=548b54
PaleTurquoise=afeeee	PaleTurquoise1=bbffff	PaleTurquoise2=aeeeee	PaleTurquoise3=96cdcd
PaleTurquoise4=668b8b	PaleVioletRed=db7093	PaleVioletRed1=ff82ab	PaleVioletRed2=ee799f
PaleVioletRed3=cd6889	PaleVioletRed4=8b475d	PapayaWhip=ffefd5	PeachPuff=ffdab9
PeachPuff1=ffdab9	PeachPuff2=eecbad	PeachPuff3=cdaf95	PeachPuff4=8b7765
PowderBlue=b0e0e6	RebeccaPurple=663399	RosyBrown=bc8f8f	RosyBrown1=ffc1c1
RosyBrown2=eeb4b4	RosyBrown3=cd9b9b	RosyBrown4=8b6969	RoyalBlue=4169e1
RoyalBlue1=4876ff	RoyalBlue2=436eee	RoyalBlue3=3a5fcd	RoyalBlue4=27408b
SaddleBrown=8b4513	SandyBrown=f4a460	SeaGreen=2e8b57	SeaGreen1=54ff9f
SeaGreen2=4eee94	SeaGreen3=43cd80	SeaGreen4=2e8b57	SkyBlue=87ceeb
SkyBlue1=87ceff	SkyBlue2=7ec0ee	SkyBlue3=6ca6cd	SkyBlue4=4a708b
SlateBlue=6a5acd	SlateBlue1=836fff	SlateBlue2=7a67ee	SlateBlue3=6959cd
SlateBlue4=473c8b	SlateGray=708090	SlateGray1=c6e2ff	SlateGray2=b9d3ee
SlateGray3=9fb6cd	SlateGray4=6c7b8b	SlateGrey=708090	SpringGreen=00ff7f
SpringGreen1=00ff7f	SpringGreen2=00ee76	SpringGreen3=00cd66	SpringGreen4=008b45
SteelBlue=4682b4	SteelBlue1=63b8ff	SteelBlue2=5cacee	SteelBlue3=4f94cd
SteelBlue4=36648b	VioletRed=d02090	VioletRed1=ff3e96	VioletRed2=ee3a8c
VioletRed3=cd3278	VioletRed4=8b2252	WebGray=808080	WebGreen=008000
WebGrey=808080	WebMaroon=800000	WebPurple=800080	WhiteSmoke=f5f5f5
X11Gray=bebebe	X11Green=00ff00	X11Grey=bebebe	X11Maroon=b03060
X11Purple=a020f0	YellowGreen=9acd32	alice blue=f0f8ff	antique white=faebd7
aqua=00ffff	aquamarine=7fffd4	aquamarine1=7fffd4	aquamarine2=76eec6
aquamarine3=66cdaa	aquamarine4=458b74	azure=f0ffff	azure1=f0ffff
azure2=e0eeee	azure3=c1cdcd	azure4=838b8b	beige=f5f5dc
bisque=ffe4c4	bisque1=ffe4c4	bisque2=eed5b7	bisque3=cdb79e
bisque4=8b7d6b	black=000000	blanched almond=ffebcd	blue violet=8a2be2
blue=0000ff	blue1=0000ff	blue2=0000ee	blue3=0000cd
blue4=00008b	brown=a52a2a	brown1=ff4040	brown2=ee3b3b
brown3=cd3333	brown4=8b2323	burlywood=deb887	burlywood1=ffd39b
burlywood2=eec591	burlywood3=cdaa7d	burlywood4=8b7355	cadet blue=5f9ea0
chartreuse=7fff00	chartreuse1=7fff00	chartreuse2=76ee00	chartreuse3=66cd00
chartreuse4=458b00	chocolate=d2691e	chocolate1=ff7f24	chocolate2=ee7621
chocolate3=cd661d	chocolate4=8b4513	coral=ff7f50	coral1=ff7256
coral2=ee6a50	coral3=cd5b45	coral4=8b3e2f	cornflower blue=6495ed
cornsilk=fff8dc	cornsilk1=fff8dc	cornsilk2=eee8cd	cornsilk3=cdc8b1
cornsilk4=8b8878	crimson=dc143c	cyan=00ffff	cyan1=00ffff
cyan2=00eeee	cyan3=00cdcd	cyan4=008b8b	dark blue=00008b
dark cyan=008b8b	dark goldenrod=b8860b	dark gray=a9a9a9	dark green=006400
dark grey=a9a9a9	dark khaki=bdb76b	dark magenta=8b008b	dark olive green=556b2f
dark orange=ff8c00	dark orchid=9932cc	dark red=8b0000	dark salmon=e9967a
dark sea green=8fbc8f	dark slate blue=483d8b	dark slate gray=2f4f4f	dark slate grey=2f4f4f
dark turquoise=00ced1	dark violet=9400d3	deep pink=ff1493	deep sky blue=00bfff
dim gray=696969	dim grey=696969	dodger blue=1e90ff	firebrick=b22222
firebrick1=ff3030	firebrick2=ee2c2c	firebrick3=cd2626	firebrick4=8b1a1a
floral white=fffaf0	forest green=228b22	fuchsia=ff00ff	gainsboro=dcdcdc
ghost white=f8f8ff	gold=ffd700	gold1=ffd700	gold2=eec900
gold3=cdad00	gold4=8b7500	goldenrod=daa520	goldenrod1=ffc125
goldenrod2=eeb422	goldenrod3=cd9b1d	goldenrod4=8b6914	green yellow=adff2f
green=00ff00	green1=00ff00	green2=00ee00	green3=00cd00
green4=008b00	honeydew=f0fff0	honeydew1=f0fff0	honeydew2=e0eee0
honeydew3=c1cdc1	honeydew4=838b83	hot pink=ff69b4	indian red=cd5c5c
indigo=4b0082	ivory=fffff0	ivory1=fffff0	ivory2=eeeee0
ivory3=cdcdc1	ivory4=8b8b83	khaki=f0e68c	khaki1=fff68f
khaki2=eee685	khaki3=cdc673	khaki4=8b864e	lavender blush=fff0f5
lavender=e6e6fa	lawn green=7cfc00	lemon chiffon=fffacd	light blue=add8e6
light coral=f08080	light cyan=e0ffff	light goldenrod yellow=fafad2	light goldenrod=eedd82
light gray=d3d3d3	light green=90ee90	light grey=d3d3d3	light pink=ffb6c1
light salmon=ffa07a	light sea green=20b2aa	light sky blue=87cefa	light slate blue=8470ff
light slate gray=778899	light slate grey=778899	light steel blue=b0c4de	light yellow=ffffe0
lime green=32cd32	lime=00ff00	linen=faf0e6	magenta=ff00ff
magenta1=ff00ff	magenta2=ee00ee	magenta3=cd00cd	magenta4=8b008b
maroon=b03060	maroon1=ff34b3	maroon2=ee30a7	maroon3=cd2990
maroon4=8b1c62	medium aquamarine=66cdaa	medium blue=0000cd	medium orchid=ba55d3
medium purple=9370db	medium sea green=3cb371	medium slate blue=7b68ee	medium spring green=00fa9a
medium turquoise=48d1cc	medium violet red=c71585	midnight blue=191970	mint cream=f5fffa
misty rose=ffe4e1	moccasin=ffe4b5	navajo white=ffdead	navy blue=000080
navy=000080	old lace=fdf5e6	olive drab=6b8e23	olive=808000
orange red=ff4500	orange=ffa500	orange1=ffa500	orange2=ee9a00
orange3=cd8500	orange4=8b5a00	orchid=da70d6	orchid1=ff83fa
orchid2=ee7ae9	orchid3=cd69c9	orchid4=8b4789	pale goldenrod=eee8aa
pale green=98fb98	pale turquoise=afeeee	pale violet red=db7093	papaya whip=ffefd5
peach puff=ffdab9	peru=cd853f	pink=ffc0cb	pink1=ffb5c5
pink2=eea9b8	pink3=cd919e	pink4=8b636c	plum=dda0dd
plum1=ffbbff	plum2=eeaeee	plum3=cd96cd	plum4=8b668b
powder blue=b0e0e6	purple=a020f0	purple1=9b30ff	purple2=912cee
purple3=7d26cd	purple4=551a8b	rebecca purple=663399	red=ff0000
red1=ff0000	red2=ee0000	red3=cd0000	red4=8b0000
rosy brown=bc8f8f	royal blue=4169e1	saddle brown=8b4513	salmon=fa8072
salmon1=ff8c69	salmon2=ee8262	salmon3=cd7054	salmon4=8b4c39
sandy brown=f4a460	sea green=2e8b57	seashell=fff5ee	seashell1=fff5ee
seashell2=eee5de	seashell3=cdc5bf	seashell4=8b8682	sienna=a0522d
sienna1=ff8247	sienna2=ee7942	sienna3=cd6839	sienna4=8b4726
silver=c0c0c0	sky blue=87ceeb	slate blue=6a5acd	slate gray=708090
slate grey=708090	snow=fffafa	snow1=fffafa	snow2=eee9e9
snow3=cdc9c9	snow4=8b8989	spring green=00ff7f	steel blue=4682b4
tan=d2b48c	tan1=ffa54f	tan2=ee9a49	tan3=cd853f
tan4=8b5a2b	teal=008080	thistle=d8bfd8	thistle1=ffe1ff
thistle2=eed2ee	thistle3=cdb5cd	thistle4=8b7b8b	tomato=ff6347
tomato1=ff6347	tomato2=ee5c42	tomato3=cd4f39	tomato4=8b3626
turquoise=40e0d0	turquoise1=00f5ff	turquoise2=00e5ee	turquoise3=00c5cd
turquoise4=00868b	violet red=d02090	violet=ee82ee	web gray=808080
web green=008000	web grey=808080	web maroon=800000	web purple=800080
wheat=f5deb3	wheat1=ffe7ba	wheat2=eed8ae	wheat3=cdba96
wheat4=8b7e66	white smoke=f5f5f5	white=ffffff	x11 gray=bebebe
x11 green=00ff00	x11 grey=bebebe	x11 maroon=b03060	x11 purple=a020f0
yellow green=9acd32	yellow=ffff00	yellow1=ffff00	yellow2=eeee00
yellow3=cdcd00	yellow4=8b8b00
```
