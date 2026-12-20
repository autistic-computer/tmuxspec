# tmux 3.8 options.c specification

Source is the upstream source at commit `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53` (`NOTICE.md:7`), cited as `file:line`. Text means C-string bytes through the first NUL. In examples, `NULL` means an absent pointer, `""` means present empty text, and `%s` in an error template means substitution of the corresponding bytes. Examples were derived from source. In this memo a **local entry** means an entry in the selected node, including when that node is global. (`options.c:148–162`, `options.c:271–295`, `options.c:759–784`)

## Representation and lifecycle

- `struct options` holds a red-black tree of entries and one nullable parent pointer. `options_cmp` orders entries by case-sensitive, bytewise `strcmp` on the stored name. `struct options_entry` holds its owner node, stored name, nullable table-entry pointer, value union, style cache flag and style slot, monitor-data pointer, unsigned fire count, fire time and tree links. The value union has `char *string`, signed `long long number`, `struct style style`, an array tree head and `struct cmd_list *cmdlist`. Style lookup uses the entry's separate style slot. (`options.c:101–121`, `options.c:144–151`, `tmux.h:2446–2454`, `options.c:1150–1180`)
- Built-ins carry the shared table-entry pointer. A user option starts with `@` and is stored as a scalar string with a null table pointer. `options_add` also transiently produces a null table pointer for a new built-in until `options_empty` attaches the table row. The string predicate accepts null table pointers and table type STRING. The number predicate accepts NUMBER, KEY, COLOUR, FLAG and CHOICE. The command predicate accepts COMMAND. The array predicate requires a table pointer and `OPTIONS_TABLE_IS_ARRAY`. Array-ness is independent of the base type. `options_is_array` and `options_is_string` expose the corresponding predicates. (`options.c:126–142`, `options.c:299–309`, `options.c:390–403`, `options.c:708–716`, `options.c:941–965`)
- `struct options_array_item` holds a string key, a value union for one element and its array-tree links. `options_array_key_to_number` returns `-1` for empty input, `0` as soon as any byte fails `isdigit((u_char)byte)`, then for an all-digit key calls `strtonum(key, 0, UINT_MAX, &errstr)`. It returns `-1` on that error and `1` on success, writing the unsigned index only if the index pointer is non-null. Thus an overflowing run of digits with a nondigit anywhere is a textual key. Signs, whitespace and punctuation can be textual key bytes. (`options.c:34–59`)
- `options_array_correct_key` returns null for `-1`, a fresh unsigned decimal `%u` string for `1`, and an unchanged copy for `0`. Valid all-digit keys run from zero through `UINT_MAX` inclusive (4,294,967,295 for a 32-bit `unsigned int`). Leading zeroes are removed, including when the entire key denotes zero. Direct array operations accept any nonempty nondigit-containing C string. The bracketed name syntax imposes additional restrictions on `]`. (`options.c:41–76`, `options.c:518–527`, `options.c:555–566`, `options.c:759–784`)
- `options_array_cmp` compares two numeric keys by their unsigned values, with equal values comparing equal. Numeric keys precede all textual keys, which compare by case-sensitive `strcmp`. The C tests the return values for truthiness, so an invalid key (`-1`) would enter the numeric branches with an unwritten index. Corrected-key callers keep invalid keys out of the comparator's domain. (`options.c:41–99`, `options.c:472–488`, `options.c:518–527`, `options.c:561–595`, `options.c:746–753`)
- `options_create(parent)` allocates a zeroed node, initializes an empty tree and attaches the supplied parent. `options_get_parent` returns that pointer. `options_set_parent` overwrites it directly. `options_free` removes each local entry using safe iteration and frees the node. Parent ownership remains external. (`options.c:225–255`)
- `options_add` uses local lookup, including its rename fallback, and removes any found entry. It allocates a zeroed entry, sets the owner, duplicates the supplied name verbatim, inserts under that name and returns it. Removal followed by addition resets style, monitor and fire fields. `options_empty` adds under the canonical table name, attaches the table row and initializes an empty array for the array flag. Scalar payload starts zeroed and is filled by the caller. (`options.c:271–280`, `options.c:298–310`, `options.c:389–419`)
- `options_value_free` frees string payload or releases a nonnull command list according to the entry's base type. `options_remove` clears an array or frees its scalar payload, frees nonnull monitor data with `hooks_monitor_free`, unlinks from the owner tree, and frees the name and entry. (`options.c:178–185`, `options.c:406–420`)
- `options_name`, `options_owner`, `options_table_entry`, `options_get_monitor_data`, `options_get_fire_count` and `options_get_fire_time` return the respective fields. `options_set_monitor_data` directly assigns the pointer. `options_hook_fired` increments the count with unsigned wraparound and sets fire time to the server's `current_time` even on wraparound. (`options.c:422–469`, `server.c:56`, `server.c:273`)

## Lookup and name syntax

- `options_map_name` scans `options_other_names` up to its null `from` sentinel. It returns the first exact, case-sensitive mapping or the original name. The pin maps `display-panes-color` → `display-panes-colour`, `display-panes-active-color` → `display-panes-active-colour`, `clock-mode-color` → `clock-mode-colour`, `cursor-color` → `cursor-colour`, `prompt-cursor-color` → `prompt-cursor-colour`, `prompt-command-cursor-color` → `prompt-command-cursor-colour`, and `pane-colors` → `pane-colours`. There is one mapping pass. (`options.c:153–163`, `options-table.c:280–290`)
- `options_get_only(node,name)` finds the literal in that node first. On miss it maps the name and tries the resulting literal in the same node, then returns the entry or null. `options_get` tries this at the starting node and each parent in turn until the first hit or the null parent. Each level gets the original requested name. A child canonical entry therefore wins over a parent literal alias, while a local literal alias wins over a local canonical entry when the request uses the alias. Any hit, including an empty array, shadows the entire entry. This lookup is exact apart from the rename fallback. (`options.c:270–296`)
- `options_parent_table_entry(node,name)` starts lookup at the immediate parent and uses the full inherited lookup from there. It fatals with `no parent options for %s` if the start node has no parent, and `%s not in parent options` if the chain misses. Otherwise it returns the found entry's table pointer as-is. Callers creating built-ins require that pointer to exist. (`options.c:165–176`, `options.c:953–957`, `options.c:976–980`, `options.c:998–1002`)
- `options_first(node)` gives the local tree minimum or null. `options_next(entry)` gives the successor in the same tree or null at the end. The `&oo->tree` macro argument in `options_next` is discarded by `RB_NEXT`. Neither iterator walks the parent. (`options.c:258–268`, `compat/tree.h:659–682`, `compat/tree.h:723`)
- `options_parse(s,&key)` returns null for the empty input before writing `key`. For any other input it first sets `key` to null. With no `[` it returns the entire copied input, including any standalone `]`. Otherwise it splits at the first `[` and looks for the first subsequent `]`. That closing bracket must exist, end the input, and enclose at least one byte. Correct the enclosed key, returning null on correction failure. On success return the bytes before `[` and write the corrected key. The base may be empty at this stage. An opening bracket inside the key is just a byte, and the first closing bracket ends the key. No escaping, trimming or allow-list is applied. (`options.c:758–785`)
- `options_parse_get` stops on parse failure with the output state from `options_parse`. Otherwise it does `options_get_only` when `only` is true, else `options_get`. It frees the parsed name and clears the key on lookup miss. It returns the entry or null. It does not check array-ness or key presence in the array. `options_search` simply scans the table through its null-name sentinel for exact equality, returning the first matching row or null. It performs neither parsing nor renaming. (`options.c:787–818`)
- `options_match` parses first. Parse failure returns null and leaves `ambiguous` untouched. A parsed base beginning with `@`, including bare `@`, returns immediately with `ambiguous=0`, even with a key and without any existing entry. For other names, map the exact rename first and scan the table once **in declaration order**. At each row, an exact match immediately wins. Otherwise a first prefix match is saved, and a second prefix match immediately returns null with `ambiguous=1` and clears the key. This early exit precedes any exact match that might appear later in a different table order. On completion without a match return null, clear the key, and set `ambiguous=0`. On built-in success return a copy of the canonical table name with the parsed key and leave `ambiguous` untouched. Prefixes are case-sensitive. A zero-length parsed base matches every row as a prefix. (`options.c:820–864`)
- `options_match_get` propagates a matching failure, including its output writes or omissions. On matching success it sets `ambiguous=0`, looks up the canonical/user name locally when `only` is true or with inheritance otherwise, and clears the key on entry miss. It returns the entry or null, independent of whether a supplied key selects an existing array item. (`options.c:866–887`)

## Installing defaults and removing entries

- `options_default(node,row)` first replaces/creates the entry via `options_empty`. For a scalar STRING, copy `default_str`. For scalar COMMAND call `cmd_parse_from_string(default_str,NULL)`; success stores its command list, failure frees the error and leaves the new pointer null. Scalar NUMBER, KEY, COLOUR, FLAG and CHOICE copy `default_num` literally. Defaults use these branches without scalar text validation. (`options.c:313–356`)
- For any array, a present `default_arr` takes precedence. For each string through the null sentinel, use its zero-based position as unsigned decimal key, with `options_array_set`, append false and null cause. Empty strings in this list are passed to the item setter. A failed item does not stop the loop or renumber later keys. If `default_arr` is null, call `options_array_assign` with `default_str` and null cause. In both paths the caller discards the return code. The assignment path inherits the separator and partial-failure rules below. The colour setter's unguarded error-output pointer is a precondition on valid colour defaults. (`options.c:321–334`, `options.c:547–635`, `options.c:638–679`)
- `options_default_to_string(row)` uses the base type even for arrays. STRING and COMMAND duplicate `default_str` literally. NUMBER prints signed decimal `%lld`. KEY calls `key_string_lookup_key(default_num,0)`; COLOUR calls `colour_tostring(default_num)`. FLAG is `on` for nonzero and `off` for zero. CHOICE duplicates `choices[default_num]`. The fallback fatals with `unknown option type`. It consults neither `default_arr` nor `unit`; a row without a usable `default_str` (such as `status-format`) is outside the string/command branch's valid inputs. (`options.c:358–387`, `options-table.c:1030–1039`, `xmalloc.c:86–94`)
- `options_remove_or_default(entry,key,cause)` uses the entry's **owner identity**. With a null key, a table-backed entry owned by any of the three global nodes is recreated from its table default. Any other whole entry is deleted, including a user option in a global node. The inherited value of a deleted local entry can become visible. With a key, call `options_array_set(entry,key,NULL,0,cause)`. This deletes the matching item if present, preserving the containing entry and all other items, even at global scope. It succeeds when a valid key is absent, and returns `-1` when the item setter fails. All other paths return `0`. A caller with no local entry must decide what to do before invoking this function. (`options.c:284–295`, `options.c:568–574`, `options.c:1478–1495`, `cmd-set-option.c:334–341`)

## Arrays

- `options_array_item` is a direct tree find for a valid comparison key, without correction or an array type guard. `options_array_new` allocates a zeroed item, duplicates the supplied key and inserts it. Its caller has checked absence. `options_array_free` frees the typed value, removes the item and frees the key and item. `options_array_clear` is a no-op on a nonarray and otherwise safely iterates through and frees every item. (`options.c:471–510`, `options.c:590–594`, `options.c:600–609`, `options.c:621–625`)
- `options_array_get` returns null for a nonarray, bad key or missing item. For a valid key it corrects the key, searches and returns the address of the found item value. It only sees this entry's items. `options_array_getv` formats the key via `xvasprintf`, calls `options_array_get`, frees the formatted key and returns its result. `options_array_first` returns null for a nonarray or empty array, else the comparator minimum. `options_array_next` returns the next item in the same array or null. `options_array_item_key` returns the stored canonical key, and `options_array_item_value` returns the value address. (`options.c:512–544`, `options.c:681–705`, `compat/tree.h:723`)
- `options_array_set` checks array-ness first (`not an array`, `-1`), then corrects the key (`bad array key: %s` with the supplied key, `-1`). With a null value, it deletes an existing item if present, returns `0` even for an absent item, and ignores append and base type. For a present value, dispatch as follows. (`options.c:546–574`)

| Element type | Present value, including empty bytes | Source |
|---|---|---|
| COMMAND | Call the command parser with null parse input. On failure return `-1` without changing the item, and transfer the parser's error to `cause` or free it if no output slot. On success insert/replace the command list, releasing the old one if present. Append is ignored. | `options.c:576–598` |
| STRING | If the corrected key already exists and append is true, concatenate old and supplied bytes directly. Otherwise copy the supplied value. Insert/replace, free the old string if any, and return `0`. No separator or scalar validation is applied. | `options.c:600–613` |
| COLOUR | Call `colour_fromstring`. Sentinel `-1` produces `bad colour: %s` with the supplied value and returns `-1` without changing the item. Otherwise insert/replace the numeric colour and return `0`. Append is ignored. | `options.c:615–629` |
| Other base type | Return `-1` with `wrong array type`. | `options.c:631–635` |

The structural errors and the command-parser error permit a null `cause`. The colour failure calls `xasprintf(cause,...)` unconditionally, so that failing branch requires a nonnull cause pointer. Success leaves cause untouched. Temporary corrected keys are freed in each applicable branch. (`options.c:555–635`, `xmalloc.c:118–138`)

- `options_array_assign(entry,s,cause)` assumes a table-backed array and nonnull text. It uses the table separator or the two-byte default `" ,"` when the field is null. Empty input succeeds immediately. When the separator itself is empty, treat nonempty input as one unsplit item. With a nonempty separator, `strsep` splits on **any byte** in the separator; skip every empty part, with no trimming or quote processing. (`options.c:637–664`)
- For each item, search from numeric key zero for the first gap strictly below `UINT_MAX`, starting over for every item. Text keys do not occupy these slots. Use decimal `%u` at the gap and set the item with append false. With an empty separator and no gap below `UINT_MAX`, set key `UINT_MAX` anyway, replacing it if filled. With a nonempty separator, exhaustion silently stops processing at that part and returns success while leaving key `UINT_MAX` alone. A setter error stops immediately and returns `-1`; items successfully installed earlier remain. The function never clears the array. The command caller can clear it before assignment, and that clear also survives a later error. (`options.c:648–679`, `cmd-set-option.c:364–373`)

## Converting values to text

`options_value_to_string(entry,value,numeric)` uses the entry to interpret the supplied union. It returns newly owned text. (`options.c:187–223`)

| Base type | Result bytes | Source |
|---|---|---|
| STRING, including user option | Copy the string verbatim, without quoting, escaping or format expansion. | `options.c:126–128`, `options.c:220–222` |
| NUMBER | Signed decimal `%lld`, with no unit suffix even when the table provides a unit. | `options.c:197–199`, `options-table.c:848–854` |
| KEY | Copy `key_string_lookup_key(number,0)`, with the numeric field converted to `key_code`. | `options.c:200–202`, `tmux.h:303` |
| COLOUR | Copy `colour_tostring(number)`, whose parameter type is `int`. | `options.c:203–205`, `colour.c:226` |
| FLAG | If `numeric` is nonzero, signed decimal `%lld` of the stored number. Otherwise `on` for any nonzero stored number, `off` for zero. | `options.c:206–211` |
| CHOICE | Copy the table string `choices[number]`, including when `numeric` is nonzero. The index must refer to a valid choice. | `options.c:212–214` |
| COMMAND | Return `cmd_list_print(cmdlist,0)`. This path passes the list pointer directly, so a printable command requires a valid list. | `options.c:193–194`, `cmd.c:685–700` |

`numeric` affects only flags. The numeric switch's defensive default fatals with `not a number option type`. A type satisfying none of the command, number and string predicates gives `""`. (`options.c:126–138`, `options.c:193–223`)

`options_to_string(entry,key,numeric)` prints the scalar via the above function even when a key is supplied. For an array and a nonnull key, correct it and return `""` for an invalid key or missing item. Otherwise print the item with the same base type and `numeric`. With a null key, traverse the array in comparator order and join just the item strings with exactly one ASCII space between successive items. Keys and the table separator are absent from this output. Empty items still participate in the join, and an empty array gives `""`. This helper differs from the caller that prints one line per array item. (`options.c:719–756`, `cmd-show-options.c:200–218`)

## Converting text to values

### Scalar storage setters

- `options_set_string(node,name,append,fmt,...)` first formats the supplied bytes with `xvasprintf`. If a local entry is a string and append is true, compose `old + separator + supplied` even when either side is empty. For a name starting with `@`, use `""` for the separator. For other names, use the local row's separator or `""` if it is null. With no local string to append to, take just the supplied bytes. On local miss create an `@` entry with `options_add`, or for a built-in call `options_default` with the parent-chain table row. In that built-in case the computed replacement still consists only of the supplied bytes. The code returns null if default creation returns null. It then fatals on wrong type with `option %s is not a string`; otherwise frees the current payload, stores the new string, clears `cached`, and returns the entry. This setter applies no text validation. (`options.c:928–966`)
- `options_set_number` and `options_set_command` first fatal on an `@` name with `user option %s must be a string`. Look up locally. On miss create the table default from the parent-chain table row, with an explicit null-result return if default creation returned null. Enforce the respective type predicate (`option %s is not a number` or `option %s is not a command`, fatal). The numeric setter stores its signed value directly with no bounds, index or domain validation. The command setter releases any old command list and stores the supplied pointer, which can be null at this layer. Both return the entry. No setter clears style cache except the string setter. Parent-row lookup can also trigger its fatal errors above. (`options.c:165–176`, `options.c:960–1011`)
- Raw scalar getters/setters test the base type. They lack a separate check for array shape before accessing the union's scalar member. Use the scalar shape when modelling calls to them. (`options.c:126–142`, `options.c:889–1011`)

### Scalar parsing and validation

`options_from_string(node,row,name,value,append,cause)` returns `0` on success and `-1` on ordinary failure. With a table row, null `value` is rejected as `empty value` before dispatch except for FLAG and CHOICE. With null row, a name whose first byte is anything other than `@` is rejected with `bad option name`. The remaining null-row case uses STRING. This function dispatches by base type. Callers route arrays separately and the ordinary command path sets user strings directly, rejecting a null argument first. (`options.c:1276–1306`, `cmd-set-option.c:342–379`)

| Base type | Accepted input and mutation | Ordinary error text | Source |
|---|---|---|---|
| STRING | Save the current **effective** string using inherited lookup, run the string setter with append, and validate the resulting effective string. On validation failure use the same setter with append false to write back the saved bytes and return `-1`. A failed first local write can thus create an override equal to the old inherited value, and a restored entry has a cleared cache flag. With a null table row the validation always succeeds. | Validation errors below, plus `empty value` with row present and value null. | `options.c:941–965`, `options.c:1184–1212`, `options.c:1287–1315` |
| NUMBER | Pass the complete input and row's inclusive minimum and maximum to `strtonum`, then store its result on success. Append is ignored. | `value is %s: %s`, with the converter's diagnostic (`invalid`, `too small` or `too large`) and original input. | `options.c:1316–1323`, `compat/strtonum.c:37–58` |
| KEY | Accept precisely inputs for which `key_string_lookup_string` returns a value other than `KEYC_UNKNOWN`. Store that key in the numeric field. Append and row min/max are ignored. | `bad key: %s` | `options.c:1324–1331` |
| COLOUR | Accept precisely inputs for which `colour_fromstring` returns other than `-1`. Store the returned number. Append and row min/max are ignored. | `bad colour: %s` | `options.c:1332–1338` |
| FLAG | `options_from_string_flag` accepts literal `1` or case-insensitive `on` or `yes` as one, literal `0` or case-insensitive `off` or `no` as zero. Null **or** empty input stores logical negation of the effective number (zero becomes one, any nonzero becomes zero). No whitespace normalization. Append is ignored. | `bad value: %s` | `options.c:1214–1236`, `options.c:1339–1340` |
| CHOICE | `options_find_choice` scans all choices in order through the null sentinel. Exact case-sensitive equality wins, and the last equal choice supplies the zero-based index if there are repeats. `options_from_string_choice` uses that index for every present input, including empty input. With a null input it reads the effective number into a C `int`, logically negates it if less than two, and otherwise stores that index unchanged, including writing a new local override if absent. Append is ignored. | `unknown value: %s` from `options_find_choice` on no exact match. | `options.c:1238–1274`, `options.c:1341–1342` |
| COMMAND | Call `cmd_parse_from_string(value,NULL)`. On success replace with the parsed command list. Append is ignored. | Exact parser error bytes, transferred as-is. | `options.c:1343–1353` |

A missing effective string in the STRING branch, including a fresh user option sent directly through this function, fatals with `missing option %s` before the write. When a user row is absent but the old string exists, a null value reaches a `%s` vararg unchecked, outside the portable C formatting contract. Flag and choice toggles also require an effective value and use the numeric getter's fatal path on missing/wrong type. The dispatcher ends with `-1` and no cause write if no recognized branch returns. The scalar ordinary errors assign through `cause`; callers supply a writable output slot. (`options.c:889–913`, `options.c:1220–1221`, `options.c:1263–1267`, `options.c:1287–1356`, `xmalloc.c:118–138`)

`options_from_string_check(row,value,cause)` returns `0` immediately if row is null. For a row, perform these tests in order, returning `-1` with the first failing error. `value` is the final stored string, including any appended separator and prefix. These checks are specific to scalar parsing. (`options.c:1183–1212`, `options.c:1304–1315`)

1. For row name exactly `default-shell`, require `checkshell(value)`. It requires an absolute path, rejects a last path component equal to the program name after removing a leading `-` from that name, and requires success from `access(value,X_OK)`. Failure is `not a suitable shell: %s`. (`options.c:1191–1194`, `tmux.c:97–124`)
2. If pattern is set, require `fnmatch(pattern,value,0)==0`. Failure is `value is invalid: %s`. (`options.c:1195–1198`)
3. If `OPTIONS_TABLE_IS_STYLE` is set and the bytes lack the literal substring `#{`, require `style_parse(&sy,&grid_default_cell,value)==0`. Failure is `invalid style: %s`. The code uses a temporary style slot with no `style_set` call in this checker. (`options.c:1187`, `options.c:1199–1204`)
4. If `OPTIONS_TABLE_IS_COLOUR` is set and the bytes lack `#{`, require `style_parse_colour(&sy,&grid_default_cell,value)==0`. Failure is `invalid colour: %s`. This flag validates a string as a colour style. The COLOUR base type instead uses its own converter and error message. (`options.c:1205–1212`, `options.c:1332–1338`)

## Scopes, parent chains and typed queries

### Roots and resolved targets

The three globals are distinct roots, each made with null parent. Startup visits the table in declaration order, setting defaults in every global whose SERVER, SESSION or WINDOW bit is present. The window parent chain is pane → its window → global window. The session chain is session → global session. The server chain contains only global server. Moving a pane changes its options parent to its new window node. Session and winlink pointers in scope selection are resolved target information and do not create inheritance edges. (`tmux.c:524–534`, `cmd-new-session.c:272–289`, `window.c:438`, `window.c:1444`, `cmd-break-pane.c:161`, `cmd-join-pane.c:506`, `cmd-swap-pane.c:151–154`)

The returned scope is SERVER, SESSION, WINDOW, PANE or NONE (values 1, 2, 4, 8, 0). Success also writes the chosen node to `*oo`. For a required missing resolved target, choose the appropriate exact error below and return NONE without writing `*oo`. `target` is the optional argument text from `-t`; even present empty text selects the `no such` branch. A valid resolved target is sufficient even when `-t` text is present. (`tmux.h:2467–2471`, `options.c:1018–1081`, `options.c:1088–1136`)

| Required pointer | Error if target absent | Error if target present |
|---|---|---|
| `fs->s` | `no current session` | `no such session: %s` |
| `fs->wl` | `no current window` | `no such window: %s` |
| `fs->wp` | `no current pane` | `no such pane: %s` |

Window selection uses `fs->wl->window->options`. It tests presence of the winlink, without consulting `fs->w`. (`options.c:1067–1078`, `options.c:1108–1121`)

### Scope selection functions

- `options_scope_from_flags(args,window,fs,oo,cause)` uses this precedence. First `-s` selects global server. Next `-p` selects the resolved pane, regardless of `-g`; missing pane is an error. Next the window-command boolean or `-w` selects global window with `-g`, else the resolved window. The final branch selects global session with `-g`, else the resolved session. A global branch needs no resolved target. (`options.c:1084–1137`)
- `options_scope_from_name` delegates to the flag function for any name starting with `@`. Otherwise it exact-matches the supplied name in the table, without parsing, mapping or looking at stored entries. On miss it writes `unknown option: %s` and returns NONE. For a found row it switches on the exact scope mask below, irrespective of `-s`, `-w` and the window-command boolean. An unhandled scope mask returns NONE with no assignment to the node or cause. (`options.c:1013–1082`)

| Exact table scope | Selected node | Source |
|---|---|---|
| SERVER | Global server, regardless of flags or target. | `options.c:1036–1040` |
| SESSION | Global session with `-g`, else resolved session or missing-session error. `-p` does not affect it. | `options.c:1041–1053` |
| WINDOW plus PANE | With `-p`, use the resolved pane or missing-pane error even if `-g` is present. Otherwise use the WINDOW branch. | `options.c:1054–1067` |
| WINDOW | Global window with `-g`, else resolved window or missing-window error. `-p` does not affect a window-only row. | `options.c:1067–1079` |

### Typed lookup and style caching

- `options_get_string`, `options_get_number` and `options_get_command` use inherited exact/rename lookup. Every miss fatals with `missing option %s`. A wrong predicate fatals with `option %s is not a string`, `option %s is not a number`, or `option %s is not a command`, respectively. Success returns the corresponding stored union member directly. Use the matching shape as well as the matching base type, since these getters do not test the array flag. (`options.c:126–142`, `options.c:889–926`)
- `options_string_to_style(node,name,ft)` looks up the effective string entry, returning null if absent or wrong type. It returns the entry's style slot immediately when cached. On a cache miss it initializes the slot from the default cell with `style_set` and sets the flag based solely on absence of literal `#{` in the stored string. If `ft` is present and this flag is false, use `format_expand(ft,s)` and free the expanded text after parsing; otherwise parse the raw string. Use `style_parse_colour` if there is a table row with `IS_COLOUR`; use `style_parse` for every other case, including user strings. A nonzero parse result returns null. Success returns the address of that entry's style slot. (`options.c:1139–1181`)
- The cache is on the entry actually found, so children inheriting a value see the same style slot. Cache validity is set **before** parsing. A first failed static parse returns null and still marks the slot cached, so the next lookup returns that slot immediately. Dynamic text leaves the flag clear, even if expanded text has no format marker. A string write clears the flag. (`options.c:960–965`, `options.c:1150–1180`)

## Change notifications

`options_push_changes(name)` takes the supplied name literally. These independent branches can all run where their tests overlap. The following effects are for the harness. (`options.c:1358–1476`)

| Option name or prefix | Effect in addition to the common tail | Source |
|---|---|---|
| `theme` | Update theme colours for every client, invalidate each open tty and redraw every client. | `options.c:1368–1377` |
| `dark-theme-*` | Same theme update for any name with this literal prefix, including the prefix itself. | `options.c:1368–1377` |
| `light-theme-*` | Same theme update for any name with this literal prefix, including the prefix itself. | `options.c:1368–1377` |
| `automatic-rename` | For each window with an active pane and effective option enabled, set that pane's `PANE_CHANGED`. | `options.c:1379–1386` |
| `cursor-colour` | Reset the default cursor of every pane. | `options.c:1387–1390` |
| `cursor-style` | Reset the default cursor of every pane. | `options.c:1391–1394` |
| `fill-character` | Recompute fill cells for every window. | `options.c:1395–1398` |
| `key-table` | Call `server_client_set_key_table(client,NULL)` for every client. | `options.c:1399–1402` |
| `user-keys` | Rebuild tty keys for every client with an open tty. | `options.c:1403–1408` |
| `status` | Start all status timers and invalidate all redraw scenes. | `options.c:1409–1421` |
| `status-interval` | Start all status timers. | `options.c:1409–1411` |
| `status-position` | Invalidate all redraw scenes. | `options.c:1412–1421` |
| `pane-border-indicators` | Invalidate all redraw scenes. | `options.c:1412–1421` |
| `pane-border-lines` | Invalidate all redraw scenes. | `options.c:1412–1421` |
| `pane-border-status` | Invalidate all redraw scenes, refresh every window's scrollbar settings and fix every window's pane layout. | `options.c:1412–1421`, `options.c:1437–1447` |
| `pane-scrollbars` | Invalidate all redraw scenes, refresh every window's scrollbar settings, fix every window's pane layout and hide every pane's scrollbar. | `options.c:1412–1421`, `options.c:1437–1451` |
| `pane-scrollbars-timeout` | Invalidate all redraw scenes. | `options.c:1412–1421` |
| `pane-scrollbars-position` | Invalidate all redraw scenes, refresh every window's scrollbar settings and fix every window's pane layout. | `options.c:1412–1421`, `options.c:1437–1447` |
| `pane-scrollbars-style` | Invalidate all redraw scenes, refresh each pane's scrollbar style from its options and fix every window's pane layout. | `options.c:1412–1421`, `options.c:1452–1459` |
| `monitor-silence` | Reset all alerts. | `options.c:1422–1423` |
| `window-style` | Set `PANE_STYLECHANGED` and `PANE_THEMECHANGED` on every pane. | `options.c:1424–1428` |
| `window-active-style` | Set `PANE_STYLECHANGED` and `PANE_THEMECHANGED` on every pane. | `options.c:1424–1428` |
| Any name starting with `@` | Set `PANE_STYLECHANGED` on every pane. | `options.c:1429–1432` |
| `pane-colours` | Reload every pane's colour palette from its options. | `options.c:1433–1436` |
| `codepoint-widths` | Refresh the UTF-8 width cache. | `options.c:1460–1461` |
| `input-buffer-size` | Set the input buffer size from the effective server option. | `options.c:1462–1463` |
| `history-limit` | Update history limits for every session. | `options.c:1464–1467` |

Refreshing window scrollbar settings reads `pane-scrollbars` into `w->sb` and `pane-scrollbars-position` into `w->sb_pos`; the layout fix is `layout_fix_panes(w,NULL)`. The common tail updates every session's status cache, recalculates sizes, and redraws every client with a session, regardless of name. Every call also logs the name. (`options.c:1366`, `options.c:1437–1459`, `options.c:1468–1476`)

## Inputs for a pure model

- **Fixed table and rename map.** Carry table order, exact rename pairs, type, scope bits, flags, choices in order, numeric bounds, default representation, separators and patterns. Scope selection uses an exact scope mask, while startup population tests bits. Table metadata also has alternative name, text and unit. These fields are not consulted by the functions in this file. Preserve the width of `u_int` for numeric array keys/fire counts and the ABI types at the scalar conversion boundaries. (`tmux.h:2448–2503`, `options.c:41–76`, `options.c:154–163`, `options.c:821–864`, `options.c:1025–1081`, `options.c:1316–1338`, `tmux.c:524–534`)
- **Runtime nodes and inputs from the caller.** Carry the local entries, each node's parent or its already resolved chain, the three global node identities, resolved target nodes, scope flags, window-command boolean and optional `-t` text. If providing arguments directly, use flags' presence and the last stored string for a valued flag. Seed either with a snapshot of the actual globals or from the table in order plus startup overrides. For the latter, supply effective `getshell()` and the selected `VISUAL` or `EDITOR` value and account for compile-time constants in defaults. A table reset restores the table default even when startup overrode it. (`options.c:166–175`, `options.c:284–295`, `options.c:1013–1137`, `options.c:1479–1495`, `arguments.c:653–660`, `arguments.c:687–696`, `tmux.c:80–95`, `tmux.c:524–554`, `options-table.c:377–388`, `options-table.c:942–946`)
- **Runtime conversion context.** Include the C locale and libc behavior for byte classification, case comparisons, numeric parsing, pattern matching and locale-dependent delegates. For `default-shell`, supply the executable-access result and process program name, or a precomputed shell-validation predicate. For formatting, supply the optional format tree and its deterministic expansion context. Style uses fixed style/cell defaults and per-entry cache state. If modelling the style delegate itself, thread its hyperlink state. Key conversion can depend on UTF-8 width and interning state; capture that at the conversion boundary or use a representation that carries the same information. (`options.c:41–59`, `options.c:1140–1236`, `tmux.c:97–124`, `tmux.c:403–410`, `grid.c:42–44`, `style.c:276–283`, `style.c:500–504`, `key-string.c:259–311`, `utf8.c:410–435`, `utf8.c:438–524`)
- **Command parse state.** Supply the parser's context, including live global command aliases, environment, home directory lookups and conditional-format context. Thread parser state across every call, even table default parsing and item-by-item assignment. A command option does not execute commands at assignment, but the parser can mutate the environment during parsing, including before a later error. Command list printing needs the parsed command list with its grouping. A rejected mutation may therefore have a state result as well as an error result. (`options.c:321–349`, `options.c:576–598`, `options.c:638–679`, `options.c:990–1010`, `options.c:1343–1353`, `cmd.c:431–458`, `cmd.c:685–719`, `cmd-parse.y:197–218`, `cmd-parse.y:224–265`, `cmd-parse.y:967–983`, `cmd-parse.y:1584–1627`)
- **Instrumentation and excluded effects.** The fire metadata update takes `current_time` as input and the monitor pointer is per-entry state. Notify/push effects use the live client, window, pane and session collections, open ttys, active panes, attached sessions and effective option values. Their downstream state changes are excluded from the option-tree model. Preserve the distinction between return values and untouched out-parameters for C-level comparisons. For a malformed name the caller may read an untouched `ambiguous`; the memo assigns no deterministic value to an uninitialized caller slot. (`options.c:434–463`, `options.c:759–771`, `options.c:821–887`, `options.c:1358–1476`, `cmd-set-option.c:238`, `cmd-set-option.c:262–270`, `cmd-show-options.c:95–98`, `cmd-show-options.c:125–133`)

Conversion boundaries, by function and defining file on the pin:

| Function | File |
|---|---|
| `colour_fromstring` | `colour.c:387` |
| `colour_tostring` | `colour.c:226` |
| `key_string_lookup_string` | `key-string.c:243` |
| `key_string_lookup_key` | `key-string.c:327` |
| `style_parse` | `style.c:69` |
| `style_parse_colour` | `style.c:477` |
| `style_set` | `style.c:500` |
| `cmd_parse_from_string` | `cmd-parse.y:967` |
| `cmd_list_print` | `cmd.c:685` |
| `strtonum` | `compat/strtonum.c:31` (fallback when the system lacks it, `configure.ac:197–206`) |
| `fnmatch` | System `<fnmatch.h>`, included at `options.c:22` |
| `format_expand` | `format.c:6905` |

## Derived cases

Cases are independent unless a row gives a sequence. `match`, `parse` and `search` are the `options_*` helpers. Scalar writes below use `options_from_string` for built-ins and the direct string setter for user options unless specified. Array tests call the helper on an already selected entry. Integer examples assume 32-bit C `int` and `unsigned int`. Command examples use the table's default aliases and no user command aliases. Error text is shown before any command UI decoration. (`options.c:546–679`, `options.c:758–887`, `options.c:1276–1356`, `options-table.c:322–335`, `cmd-set-option.c:342–379`)

| Mark | Input or setup | Result | Derivation |
|---|---|---|---|
| DERIVED | Match `status` | `status`, no key. The exact row is encountered first, and the ambiguity output is untouched. | `options.c:839–863`, `options-table.c:1006–1031` |
| DERIVED | Match `buf` | `buffer-limit`, no key. | `options.c:836–863`, `options-table.c:302` |
| DERIVED | Match `window-status-f` | `window-status-format`, no key. | `options.c:836–863`, `options-table.c:1842–1907` |
| DERIVED | Match `statu[x]` | Null name, cleared key, ambiguity 1. | `options.c:839–854`, `options-table.c:1006–1019` |
| DERIVED | Match `zzzz-option[x]` | Null name, cleared key, ambiguity 0. | `options.c:839–863`, `options-table.c:293` |
| DERIVED | Match `Status` | Null name, no key, ambiguity 0. | `options.c:836–863`, `options-table.c:1006` |
| DERIVED | Match `cursor-color` | Canonical `cursor-colour`. | `options.c:154–162`, `options.c:836–863`, `options-table.c:285`, `options-table.c:354` |
| DERIVED | Match `pane-colors[0002]` | `pane-colours`, key `2`. | `options.c:62–76`, `options.c:759–784`, `options.c:836–863`, `options-table.c:288`, `options-table.c:1629` |
| DERIVED | Match the shortened alias `pane-color` | Null name and ambiguity 0. | `options.c:154–162`, `options.c:836–863`, `options-table.c:288`, `options-table.c:1629` |
| DERIVED | Search `cursor-color` | Null row. Search tests only canonical names. | `options.c:809–818`, `options-table.c:285`, `options-table.c:354` |
| DERIVED | Parse-get `buf` in initialized server options | Null entry, no key. Matching that same spelling first would find the built-in. | `options.c:271–280`, `options.c:788–805`, `options.c:821–864`, `options-table.c:302` |
| DERIVED | Match `@NotYetSet` | `@NotYetSet`, no key, ambiguity 0. | `options.c:828–834` |
| DERIVED | Match `@[000]` | Base `@`, key `0`, ambiguity 0. | `options.c:62–76`, `options.c:759–784`, `options.c:828–834` |
| DERIVED | Match-get `@absent[9]` with no such entry in chain | Null entry, cleared key, ambiguity 0. | `options.c:828–834`, `options.c:867–887` |
| DERIVED | Match-get `status[nope]` with an effective status entry | The scalar status entry, key `nope`, ambiguity 0. | `options.c:759–784`, `options.c:867–887`, `options-table.c:1006–1011` |
| DERIVED | Parse `""` with a preset key output | Null name and untouched key. | `options.c:763–765` |
| DERIVED | Match `user-keys[]` with preset outputs | Null name, key cleared, ambiguity untouched. | `options.c:765–773`, `options.c:828–830` |
| DERIVED | Parse `user-keys[1` | Null name, null key. | `options.c:765–773` |
| DERIVED | Parse `user-keys[1]x` or `user-keys[1][2]` | Null name, null key in either case. | `options.c:765–773` |
| DERIVED | Parse `x[a[b]` | Base `x`, key `a[b`. | `options.c:46–51`, `options.c:765–784` |
| DERIVED | Parse `x]` | Base `x]`, no key. | `options.c:765–769` |
| DERIVED | Match `[a]` | Parsed base is empty. Match returns null, clears key and sets ambiguity 1. | `options.c:775–784`, `options.c:836–854`, `options-table.c:295–307` |
| DERIVED | Parse `x[4294967295]` | Key `4294967295`. | `options.c:41–76`, `options.c:775–784` |
| DERIVED | Parse `x[4294967296]` | Null name, null key. | `options.c:41–76`, `options.c:775–784` |
| DERIVED | Parse `x[4294967296a]`, `x[-1]` or `x[ 2]` | Respective textual keys unchanged. | `options.c:46–58`, `options.c:68–75`, `options.c:775–784` |
| DERIVED | Direct array setter and getter for key `a]b` | Keys match and the item can be read. Parsing `x[a]b]` fails instead. | `options.c:46–75`, `options.c:518–527`, `options.c:555–566`, `options.c:770–774` |
| DERIVED | Child holds canonical `cursor-colour`, parent holds literal `cursor-color`, lookup `cursor-color` from child | Child canonical entry. If both spellings are in the same node, the literal alias wins there. | `options.c:271–295`, `options-table.c:285` |
| DERIVED | `buffer-limit` ← `1`, then `2147483647` with append | Both succeed at the bounds; final number is 2147483647. | `options-table.c:302–307`, `options.c:1316–1323` |
| DERIVED | `buffer-limit` ← `0` | `value is too small: 0`. | `options-table.c:302–307`, `options.c:1316–1323`, `compat/strtonum.c:42–58` |
| DERIVED | `buffer-limit` ← `2147483648` | `value is too large: 2147483648`. | `options-table.c:302–307`, `options.c:1316–1323`, `compat/strtonum.c:42–58` |
| DERIVED | `buffer-limit` ← `" +1"` | Success, number one. | `options-table.c:302–307`, `options.c:1316–1323`, `compat/strtonum.c:52–58` |
| DERIVED | `buffer-limit` ← `"1 "` | `value is invalid: 1 ` with its trailing space. | `options.c:1316–1323`, `compat/strtonum.c:42–58` |
| DERIVED | `buffer-limit` ← `""` | `value is invalid: ` with its trailing space. | `options.c:1287–1294`, `options.c:1316–1323`, `compat/strtonum.c:42–58` |
| DERIVED | `buffer-limit` ← NULL | `empty value`. | `options.c:1287–1294`, `options-table.c:302–307` |
| DERIVED | Print numeric `history-limit` with stored number 2000 and unit lines | `2000`; same result with either numeric flag and for its default print. | `options-table.c:848–854`, `options.c:197–199`, `options.c:363–370` |
| DERIVED | Assign `prefix` the one-byte string hex `20` with append | Numeric key 32 replaces the old key. | `options-table.c:951–955`, `options.c:1324–1331`, `key-string.c:295–322` |
| DERIVED | Assign `prefix` the one-byte string hex `1f` | `bad key: ` followed by byte `1f`. | `options.c:1324–1331`, `key-string.c:295–300` |
| DERIVED | Assign `prefix` the text `0x1f` | Numeric key 31. | `options.c:1324–1331`, `key-string.c:259–264` |
| DERIVED | `prefix` ← `""` | `bad key: ` with its trailing space. | `options.c:1324–1331`, `key-string.c:290–293` |
| DERIVED | `status-bg` ← `colour0`, then `color255` with append | Both succeed. Final numeric value is `COLOUR_FLAG_256` combined with 255; prints `colour255` regardless of numeric mode. | `options-table.c:1014–1017`, `options.c:203–205`, `options.c:1332–1338`, `colour.c:247–249`, `colour.c:406–417` |
| DERIVED | `status-bg` ← `colour-1` or `colour256` | `bad colour: colour-1` or `bad colour: colour256`, respectively. | `options.c:1332–1338`, `colour.c:406–410` |
| DERIVED | `mouse` ← `YeS` with append, then `0` | Writes one, then zero. Text is respectively `on` and `off`, numeric output `1` and `0`. | `options-table.c:942–946`, `options.c:206–211`, `options.c:1215–1235` |
| DERIVED | `mouse` ← `2` or `" on"` | `bad value: 2` or `bad value:  on` with two spaces after the colon. | `options.c:1220–1232` |
| DERIVED | `mouse` locally missing, inherited one, assign NULL | Creates local zero. | `options.c:903–912`, `options.c:969–985`, `options.c:1220–1235` |
| DERIVED | `mouse` ← `""` when current zero | Writes one. | `options.c:1220–1235` |
| DERIVED | Raw numeric setter writes `-7` to `mouse` | Raw number is -7, printed `on` or `-7` under numeric mode. | `options.c:206–211`, `options.c:969–986` |
| DERIVED | `status` ← `off`, then `5` with append | Stores index 0, then 5. Even numeric printing uses `off` for index zero. | `options-table.c:41–43`, `options.c:212–214`, `options.c:1239–1274` |
| DERIVED | `status` ← `6`, `ON` or `o` | `unknown value: 6`, `unknown value: ON` or `unknown value: o`, respectively. | `options-table.c:41–43`, `options.c:1239–1255` |
| DERIVED | `status` ← `""` | `unknown value: ` with its trailing space. | `options-table.c:41–43`, `options.c:1239–1274` |
| DERIVED | `status` ← NULL with local index 1 | Index 0. | `options.c:1257–1274` |
| DERIVED | `status` ← NULL with inherited index 3 and no local entry | A new local override containing index 3. | `options.c:903–912`, `options.c:969–985`, `options.c:1257–1274` |
| DERIVED | Local `@a` is `ab`, append `cd` | `abcd`. With only inherited `ab`, the same append creates local `cd`. | `options.c:929–966` |
| DERIVED | Newly set user string is `#{bogus}` | Stored and printed verbatim by the option helpers. | `options.c:220–222`, `options.c:929–966`, `cmd-set-option.c:342–347` |
| DERIVED | Direct scalar parser gets table row NULL for fresh `@a`, text `x` | Fatal `missing option @a` before setting. The normal user write path uses the raw string setter. | `options.c:890–899`, `options.c:1295–1306`, `cmd-set-option.c:342–347` |
| DERIVED | `default-size` ← `x24` on a fresh session inheriting `80x24` | `value is invalid: x24`, and a local override `80x24` now exists. | `options-table.c:805–810`, `options.c:941–965`, `options.c:1195–1198`, `options.c:1304–1315` |
| DERIVED | `default-size` ← `1abcx2tail` | Accepted by the table's `fnmatch` pattern. | `options-table.c:805–810`, `options.c:1195–1198` |
| DERIVED | `default-shell` ← `sh` | `not a suitable shell: sh` regardless of executable search path. | `options.c:1191–1194`, `tmux.c:97–106` |
| DERIVED | Local `window-style=default`, append `fg=red` | `default,fg=red`. If `default` was only inherited, a new override contains just `fg=red`. | `options-table.c:1833–1839`, `options.c:941–965`, `options.c:1199–1204`, `style.c:69–106`, `style.c:221–228`, `colour.c:431–432` |
| DERIVED | `window-style` ← `fg=colour256` | `invalid style: fg=colour256`. | `options.c:1199–1204`, `style.c:221–223`, `style.c:296–298`, `colour.c:406–410` |
| DERIVED | `window-style` ← `fg=#{x}` | Stored unchanged, style validation skipped. | `options.c:1199–1204`, `options.c:1304–1315` |
| DERIVED | `cursor-colour` ← `colour256` | `invalid colour: colour256` because it is a colour-validated string. | `options-table.c:354–360`, `options.c:1205–1209`, `style.c:477–490`, `colour.c:406–410` |
| DERIVED | `cursor-colour` ← `""` | Accepted as empty string. | `options-table.c:354–360`, `options.c:1205–1211`, `style.c:477–487` |
| DERIVED | User string `@a` is `fg=colour256`; ask for its style twice | First call gives null. The second returns the cached style slot. | `options.c:1150–1180`, `style.c:221–223`, `style.c:296–298`, `colour.c:406–410` |
| DERIVED | `default-client-command` ← `list-sessions` with append, old command `new-session` | Only the new command remains; prints `list-sessions`. | `options-table.c:370–374`, `options.c:193–194`, `options.c:990–1010`, `options.c:1343–1353`, `cmd-list-sessions.c:41–43` |
| DERIVED | `default-client-command` ← `""` | A parsed empty command list; prints `""`. | `options.c:193–194`, `options.c:1343–1353`, `cmd-parse.y:887–894`, `cmd.c:696–719` |
| DERIVED | `default-client-command` ← `zzzz-no-command` | `unknown command: zzzz-no-command`. | `options.c:1343–1353`, `cmd.c:462–489`, `cmd-parse.y:601–609`, `cmd-parse.y:861–866` |
| DERIVED | Array string item `user-keys[07]` is `a`, append `,b` to key `7` | Key stored as `7`, value `a,b`. Item setting does no splitting. | `options.c:62–76`, `options.c:600–613`, `options-table.c:734–739` |
| DERIVED | Set separate array keys `20`, `02`, `10`, `A`, `a`, `-1` | Traversal keys are `2`, `10`, `20`, `-1`, `A`, `a` in that order. | `options.c:41–99`, `options.c:600–609`, `options.c:681–698` |
| DERIVED | Set a string array item to `""` | The item exists with zero-length value. A subsequent NULL value deletes it. | `options.c:568–574`, `options.c:600–613` |
| DERIVED | Set absent valid array key `9` to NULL | Success with no item created. | `options.c:568–574` |
| DERIVED | Set `user-keys` with direct key `4294967296`, even with value NULL | `bad array key: 4294967296`. | `options.c:41–76`, `options.c:555–574` |
| DERIVED | Set key `""` on scalar `copy-command` | `not an array`, before key validation. | `options-table.c:346–351`, `options.c:555–566` |
| DERIVED | Present item value for a synthetic NUMBER array | `wrong array type`. A NULL value still uses the delete branch. | `options.c:568–635` |
| DERIVED | Assign `",,a,, b ,,"` to empty `user-keys` | Key 0 is `a`, key 1 is `" b "`. | `options-table.c:734–739`, `options.c:645–678` |
| DERIVED | Assign `"red,  blue,,green "` to empty `pane-colours` | Keys 0, 1, 2 contain red, blue and green. | `options-table.c:1629–1635`, `options.c:615–628`, `options.c:645–679`, `colour.c:429–438` |
| DERIVED | Assign `"b,c"` to `user-keys` holding numeric 0 and 2 and textual `x` | The new parts occupy 1 and 3. Prior keys stay as they were. | `options-table.c:734–739`, `options.c:661–678` |
| DERIVED | Assign `""` or `",,,"` to nonempty `user-keys` | Success with no changes at the helper layer. | `options-table.c:734–739`, `options.c:645–678` |
| DERIVED | Assign `"red,colour256,blue"` to empty `pane-colours` | `bad colour: colour256`; key 0 survives as red and blue is never inserted. | `options.c:615–628`, `options.c:662–678`, `colour.c:406–410`, `colour.c:429–432` |
| DERIVED | Append `blue` to red `pane-colours[0]` | Replaces red with blue. An invalid colour argument would leave red in place. | `options.c:615–629`, `colour.c:431–438` |
| DERIVED | Append `list-windows` to command item `after-new-window[2]` holding `list-sessions` | Key 2 now holds only `list-windows`. | `options-table.c:246–254`, `options-table.c:1942`, `options.c:576–598`, `cmd-list-windows.c:44–46` |
| DERIVED | Assign `"list-sessions ; list-windows"` to an empty `after-new-window` | One item, key 0, containing the two parsed commands. | `options-table.c:246–254`, `options-table.c:1942`, `options.c:576–598`, `options.c:648–657`, `cmd-parse.y:967–983` |
| DERIVED | Keys 0 through 4294967294 are all occupied, key 4294967295 already exists, assign nonempty valid text | Empty separator uses and replaces key 4294967295. Nonempty separator returns success without inserting or replacing any item. | `options.c:648–678` |
| DERIVED | Print string array with items `0:""`, `2:"a"`, `t:""` | Whole text is `" a "`. Missing key, invalid key and the present empty item each print `""`. | `options.c:719–756` |
| DERIVED | `options_to_string` on scalar `@a` holding `z`, with key `123` | `z`. | `options.c:220–222`, `options.c:728–756` |
| DERIVED | Pane inherits a populated `pane-colours` and an empty local entry is created | Effective array is empty, and any inherited item lookup through that entry misses. | `options.c:271–309`, `options.c:513–527` |
| DERIVED | Default-install `status-format` | Keys 0, 1, 2 receive their table strings individually, including embedded separators. | `options-table.c:238–243`, `options-table.c:1030–1039`, `options.c:321–334` |
| DERIVED | Named scope for `history-limit` with `-s -w -p -g` | Global session from the table scope and `-g`. | `options-table.c:848–854`, `options.c:1025–1053` |
| DERIVED | Named scope for `mode-keys` with `-p`, resolved winlink present | Resolved window. With no winlink and no target text, `no current window`. | `options-table.c:1497–1502`, `options.c:1054–1079` |
| DERIVED | Named scope for `cursor-colour` with `-pg`, pane absent, `-t x` | `no such pane: x`. | `options-table.c:354–359`, `options.c:1054–1065` |
| DERIVED | Named scope for `buffer-limit` with no targets and `-p` | Global server. | `options-table.c:302–307`, `options.c:1036–1040` |
| DERIVED | Flag scope for `@a` with `-s -p`, pane missing | Global server by flag precedence. | `options.c:1025–1026`, `options.c:1093–1108` |
| DERIVED | Flag scope for `@a` with `-wg` and no resolved window | Global window. With just `-w` and no target text, `no current window`. | `options.c:1108–1121` |
| DERIVED | Flag scope for `@a` with no flags, no session, present empty target text | `no such session: ` with its trailing space. | `options.c:1122–1136` |
| DERIVED | Direct named scope for `cursor-color` without matching first | `unknown option: cursor-color`. | `options.c:1025–1035`, `options-table.c:285`, `options-table.c:354` |
| DERIVED | Whole unset server `buffer-limit` | Recreated as 50. | `options-table.c:302–307`, `options.c:1479–1495` |
| DERIVED | Whole unset global session `history-limit` | Recreated as 2000. | `options-table.c:848–854`, `options.c:1479–1495` |
| DERIVED | Whole unset local session `history-limit` with global override 999 | Local deletion exposes 999. | `options.c:284–295`, `options.c:1479–1495` |
| DERIVED | Whole unset global window `window-style` | Recreated as `default`. | `options-table.c:1833–1839`, `options.c:1479–1495` |
| DERIVED | Whole unset local window `window-style` | Local deletion exposes the global window value. | `window.c:438`, `options.c:284–295`, `options.c:1479–1495` |
| DERIVED | Whole unset pane-local `window-style` | Local deletion exposes the window chain value. | `window.c:1444`, `options.c:284–295`, `options.c:1479–1495` |
| DERIVED | Whole unset a user option at any of the three global roots | Deleted, with no default recreated. | `options.c:952–953`, `options.c:1479–1495` |
| DERIVED | Unset key `00` of global server `terminal-overrides` with table default item at 0 | The item is deleted and stays deleted. A later unset of the entire entry reinstalls item 0 as `linux*:AX@`. | `options-table.c:544–550`, `options.c:321–334`, `options.c:561–574`, `options.c:1479–1495` |
| DERIVED | Unset last item of local array while parent has items | The local array stays present and empty, still shadowing the parent's full array. | `options.c:284–295`, `options.c:568–574`, `options.c:1479–1495` |
| DERIVED | Command unsets a named option with no local entry | Success without changing the inherited entry. | `cmd-set-option.c:291–292`, `cmd-set-option.c:334–341` |
| DERIVED | Whole array command write to inherited `pane-colours` using append | Creates an empty local array before assignment, then fills it using local gaps. Parent items are not copied. | `cmd-set-option.c:291–292`, `cmd-set-option.c:359–379`, `options.c:299–309`, `options.c:648–679` |

## Proposed Lean 4 shape

Use Core plus the project's `Bytes := List UInt8` (`Tmuxspec/Parse/Types.lean:1–5`). Represent scalar values by base type and array keys by either their canonical numeric value or exact textual bytes. Maintain ordered unique entries and ordered unique items with the comparators above. Store a reference into the ordered table for built-ins, and the actual stored name separately. Use the same base scalar type for all elements of any given array. In these declarations `DirectedScope.other` retains any unmatched C mask. `Int` for numeric payloads models signed values in the C range, including raw setter inputs outside semantic table bounds. (`options.c:34–151`, `options.c:299–309`, `options.c:969–986`, `options.c:1036–1081`, `tmux.h:2448–2498`)

```lean
abbrev Bytes := List UInt8
abbrev NodeId := Nat
abbrev TableId := Nat

inductive ArrayKey where
  | index (n : UInt32)
  | text (bytes : Bytes)

inductive BaseType where
  | string
  | number
  | key
  | colour
  | flag
  | choice
  | command

inductive DirectedScope where
  | server
  | session
  | window
  | windowPane
  | other (bits : UInt32)

inductive Scalar (CommandList : Type) where
  | string (bytes : Option Bytes)
  | number (n : Int)
  | key (code : UInt64)
  | colour (n : Int)
  | flag (n : Int)
  | choice (index : Int)
  | command (commands : Option CommandList)

inductive Value (CommandList : Type) where
  | scalar (val : Scalar CommandList)
  | array (items : List (ArrayKey × Scalar CommandList))

structure TableEntry where
  name : Bytes
  base : BaseType
  scope : DirectedScope
  isArray : Bool
  isHook : Bool
  isStyle : Bool
  isColourStyle : Bool
  minimum : UInt32
  maximum : UInt32
  choices : List Bytes
  defaultString : Option Bytes
  defaultNumber : Int
  defaultArray : Option (List Bytes)
  separator : Option Bytes
  pattern : Option Bytes
  unit : Option Bytes

structure Catalog where
  rows : List TableEntry
  renames : List (Bytes × Bytes)

structure Entry (CommandList Style Monitor : Type) where
  name : Bytes
  table : Option TableId
  value : Value CommandList
  cached : Bool
  styleSlot : Option Style
  monitor : Option Monitor
  fireCount : UInt32
  fireTime : Int

structure Node (CommandList Style Monitor : Type) where
  parent : Option NodeId
  entries : List (Entry CommandList Style Monitor)

structure Roots where
  server : NodeId
  globalSession : NodeId
  globalWindow : NodeId

structure World (CommandList Style Monitor ConversionState : Type) where
  roots : Roots
  nodes : List (NodeId × Node CommandList Style Monitor)
  runtime : ConversionState

structure ResolvedTarget where
  session : Option NodeId
  windowViaLink : Option NodeId
  pane : Option NodeId

inductive OutWrite (α : Type) where
  | unchanged
  | write (value : α)

structure NameResult where
  name : Option Bytes
  key : OutWrite (Option ArrayKey)
  ambiguous : OutWrite Bool

inductive OptionError where
  | cause (text : Option Bytes)
  | fatal (text : Bytes)
  | invalidCall
```

Use node IDs for shared roots and reparenting. The owner of an entry is the ID of the node containing it and is included in lookup results. Build the chains pane → window → global window, window → global window, session → global session, and server alone, using the targets only to select the starting node. Implement traversal by recursion over a resolved list of nodes, or with a visited bound from the finite world. On well-formed worlds both give the C parent walk. Handle invalid node IDs and cycles as model precondition failures. `DirectedScope` describes table masks, while resolved scope results use a separate enum including `pane` and `none`. Use `Option Bytes` for supplied value or target text and `OutWrite` where C leaves caller storage untouched. (`options.c:101–121`, `options.c:247–255`, `options.c:284–295`, `options.c:758–887`, `options.c:1013–1137`, `options.c:1479–1495`, `tmux.c:524–534`, `window.c:438`, `window.c:1444`, `cmd-new-session.c:273`)

Signatures below describe total functions. `ConversionState` and `Conversions` stand for the pure delegate state and supplied operations described above. The state is returned even on an error, preserving parser effects, array assignment's completed prefix, and the string checker's restored local write. `resolveName` represents the C table match plus out-parameter writes. `parseValue` models the scalar text setter, taking the resolved optional row. Keyed array writes and whole-array assignment have separate operations. `printValue` returns the value text corresponding to `options_to_string`; a raw optional key lets it handle invalid keys as that helper does. On C inputs with invalid shape, null required pointers or out-of-range choice indexes, return `.invalidCall` rather than reading an invalid union member or array index. (`options.c:193–214`, `options.c:271–295`, `options.c:546–679`, `options.c:719–756`, `options.c:820–887`, `options.c:1276–1356`)

```lean
structure Operations
    (CommandList Style Monitor ConversionState Conversions : Type) where
  lookup :
    Catalog → World CommandList Style Monitor ConversionState →
    NodeId → Bytes → (only : Bool) →
    Except OptionError (Option (NodeId × Entry CommandList Style Monitor))
  resolveName :
    Conversions → Catalog → Bytes → NameResult
  parseValue :
    Conversions → Catalog → World CommandList Style Monitor ConversionState →
    NodeId → Option TableId → Bytes → Option Bytes → (append : Bool) →
    World CommandList Style Monitor ConversionState × Except OptionError Unit
  printValue :
    Conversions → Catalog → ConversionState → Entry CommandList Style Monitor →
    Option Bytes → (numeric : Bool) → ConversionState × Except OptionError Bytes
```
