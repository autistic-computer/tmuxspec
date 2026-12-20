# Target resolution helpers and server state

## External symbols used by `cmd-find.c`

Source pin `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53`. All C citations refer to the pinned checkout.

| Direct dependency | Symbols and source |
| --- | --- |
| Sessions | `sessions`, `session_alive`, `session_find`, `session_find_by_id_str`, `session_has`. session.c:29, session.c:59, session.c:72, session.c:82, session.c:367 |
| Windows and winlinks | `window_find_by_id_str`, `winlink_find_by_index`, `winlink_next_by_number`, `winlink_previous_by_number`, `window_has_pane`, `window_find_string`. window.c:379, window.c:227, window.c:337, window.c:348, window.c:638, window.c:930 |
| Panes | `all_window_panes`, `window_pane_find_by_id_str`, `window_pane_at_index`, `window_pane_next_by_number`, `window_pane_previous_by_number`, `window_pane_find_up`, `window_pane_find_down`, `window_pane_find_left`, `window_pane_find_right`. window.c:60, window.c:1412, window.c:1238, window.c:1253, window.c:1264, window.c:2220, window.c:2281, window.c:2342, window.c:2394 |
| Clients and marking | `clients`, `marked_pane`, `server_check_marked`, `environ_find`. server.c:42, server.c:51, server.c:100, environ.c:102 |
| Queue and mouse | `cmdq_get_client`, `cmdq_get_current`, `cmdq_get_event`, `cmdq_error`, `cmd_mouse_window`, `cmd_mouse_pane`. cmd-queue.c:159, cmd-queue.c:201, cmd-queue.c:194, cmd-queue.c:839, cmd.c:795, cmd.c:819 |
| Containers and other macros | `RB_FOREACH`, `RB_MIN`, `RB_MAX` with generated `sessions`, `winlinks`, `window_pane_tree` accessors. `TAILQ_FOREACH`, `TAILQ_FIRST`, `timercmp`, `_PATH_DEV`. System headers supply `NULL` and `INT_MAX`. The C predefined identifier `__func__` supplies the enclosing function name in debug messages. compat/tree.h:723, session.c:45, window.c:79, compat/queue.h:425, compat/queue.h:436, compat.h:238, compat.h:102, compat.h:121, cmd-find.c:19, cmd-find.c:98, cmd-find.c:392 |
| Find types and flags | `CMD_FIND_PANE` = 0, `CMD_FIND_WINDOW` = 1, `CMD_FIND_SESSION` = 2. `CMD_FIND_PREFER_UNATTACHED` = 0x01, `CMD_FIND_QUIET` = 0x02, `CMD_FIND_WINDOW_INDEX` = 0x04, `CMD_FIND_DEFAULT_MARKED` = 0x08, `CMD_FIND_EXACT_SESSION` = 0x10, `CMD_FIND_EXACT_WINDOW` = 0x20, `CMD_FIND_CANFAIL` = 0x40. tmux.h:1971, tmux.h:1987 |
| Text, allocation and diagnostics | `strcmp`, `strncmp`, `strlen`, `strchr`, `memset`, `free` from the system headers. `fnmatch` from the host, `strtonum` and `strlcat` from the host or compat. `xstrdup`, `xreallocarray`, `log_debug`, `fatalx`. cmd-find.c:19, cmd-find.c:204, cmd-find.c:212, cmd-find.c:298, cmd-find.c:312, cmd-find.c:666, cmd-find.c:968, cmd-find.c:1008, cmd-find.c:1070, configure.ac:171, configure.ac:197, xmalloc.c:61, xmalloc.c:87, log.c:126, log.c:157 |

The called helpers also reach `session_find_by_id`, the global `windows` tree and `window_find_by_id`, `window_pane_find_by_id`, `winlink_find_by_window`, `window_get_active_at`, `window_pane_contains`, `window_get_pane_status`, `window_pane_is_visible`, `window_pane_is_floating`, `window_pane_get_pane_lines`, `window_pane_full_size_offset`, `window_pane_scrollbar_reserve`, `window_pane_show_scrollbar`, `window_pane_mode`, `window_pane_choose_best`, `options_get_number` and its lookup helpers, `strcasecmp`, and the generated RB and tail-queue accessors described below. The one-step `winlink_next` and `winlink_previous` are used by session navigation. Their numbered counterparts call the RB macros directly. session.c:93, session.c:412, session.c:443, cmd.c:803, cmd.c:830, window.c:337, window.c:849, window.c:944, window.c:1243, window.c:2194, window.c:2274, window.c:2602, window.c:2906, options.c:903

## Server objects and iteration

`RB_FOREACH` starts at the minimum and takes the successor through the maximum. `RB_MIN` and `RB_MAX` return null for an empty tree. `RB_FIND` returns the comparator-equal node or null. `RB_NEXT` and `RB_PREV` take a node and return null at the appropriate end. The nominal head argument of those last two macros is discarded. `TAILQ_FIRST` returns the head or null. `TAILQ_FOREACH` follows the indicated entry field from head to tail. `TAILQ_NEXT` and `TAILQ_PREV` return null at their ends, and `TAILQ_LAST` returns null on an empty queue. compat/tree.h:618, compat/tree.h:657, compat/tree.h:701, compat/tree.h:719, compat/queue.h:425

| Container | Type and order |
| --- | --- |
| Global `sessions` | `struct sessions` RB tree, `session.entry`, ascending `strcmp` on stored name. Compare NUL-terminated byte strings lexicographically as unsigned bytes, with the shorter equal prefix first. Case and bytes matter. session.c:29, session.c:41, tmux.h:1649 |
| `s->windows` | `struct winlinks` RB tree, `winlink.entry`, ascending stored integer `idx` (`a.idx - b.idx`, on nonnegative indices). Same window can have several distinct links. tmux.h:1510, tmux.h:1629, window.c:79, window.c:198, server-fn.c:303 |
| `s->lastw` | `struct winlink_stack` TAILQ over `sentry`. Push removes an existing visit and inserts at the head, i.e. newest history first. The head is what window `!` uses. tmux.h:1524, tmux.h:1630, window.c:359, cmd-find.c:423 |
| Global `windows`, global `all_window_panes` | `struct windows` RB tree over `window.entry`, and `struct window_pane_tree` RB tree over `window_pane.tree_entry`. Each orders by ascending unsigned ID in its own namespace. The pane tree supplies the order for the first TTY match. window.c:56, window.c:79, window.c:93, window.c:204, tmux.h:1428, tmux.h:1505, cmd-find.c:88 |
| `w->panes` | `struct window_panes` TAILQ over `entry`, in the current pane-list order. Creation inserts the first at head, an ordinary split before/after the given pane (default active), a full-size “before” split at head, and a full-size or floating “after” split at tail. Other operations can reorder it. This is the order for numbering and direction tie-breaks. tmux.h:1425, tmux.h:1455, window.c:1148, window.c:1238, window.c:2253, cmd-swap-pane.c:123, cmd-rotate-window.c:56 |
| `w->last_panes` | `struct window_panes` TAILQ over `sentry`. Remove before pushing at head, newest history first. Pane `!` uses the head, even if hidden. tmux.h:1426, tmux.h:1453, window.c:769, window.c:2446, cmd-find.c:602 |
| `w->z_index` | `struct window_panes` TAILQ traversed through `zentry`, front first. New tiled panes are appended, new floats go after the modal pane if there is one or to the head otherwise. A floating pane selected for redraw can be raised to the head. Zoom/unzoom and pane moves can reorder this list. Point lookup uses this order. tmux.h:1427, tmux.h:1454, window.c:834, window.c:867, window.c:1008, window.c:1054, window.c:1173, cmd-join-pane.c:499 |
| `w->winlinks` | TAILQ over `wentry`, in order of insertion into this reverse membership list. Relinking detaches from the old window and appends to the new one. `session_has` only tests existence. tmux.h:1503, tmux.h:1523, window.c:299, session.c:367 |
| Global `clients` | `struct clients` TAILQ over `entry`. Add at tail, remove upon client loss. Thus iterate in creation order amongst those still on the queue. Client name/TTY lookup breaks at the first match. tmux.h:2377, server.c:42, server-client.c:320, server-client.c:502, cmd-find.c:1325 |

| Object | Fields relevant to lookup |
| --- | --- |
| `session` | Unsigned `id`, C string `name`, `activity_time` timeval, unsigned `attached`, current winlink pointer `curw`, `windows`, `lastw`. Session options supply `base-index` when assigning indices. A zero cached `attached` count is the unattached test. Recalculation counts clients with this session except those with `CLIENT_DEAD`, `CLIENT_SUSPENDED` or `CLIENT_EXIT`. tmux.h:1616, tmux.h:2318, resize.c:432, cmd-find.c:117, cmd-find.c:138, spawn.c:185 |
| `winlink` | Signed `idx` holding a nonnegative stored index, `session` owner, `window` reference, and its own pointer identity. History maintenance uses `WINLINK_VISITED`. tmux.h:1510, cmd-find.c:694, window.c:280, window.c:359 |
| `window` | Unsigned `id`, C string `name`, unsigned `sx,sy`, pane pointers `active,modal`, `panes,last_panes,z_index,winlinks`, `options`, cached `sb,sb_pos`, and the `WINDOW_ZOOMED` bit. Activity comparisons here use session/client times. tmux.h:1435, tmux.h:1483, tmux.h:1500, cmd-find.c:104, cmd-find.c:134, window.c:2109, window.c:2602 |
| `window_pane` | Unsigned `id,active_point`, owner `window`, signed `xoff,yoff`, unsigned `sx,sy`, `fd` (only `!= -1` for TTY search), C string `tty`, current `layout_cell` presence and its `LAYOUT_CELL_FLOATING` bit, `options`, `scrollbar_style.width,pad`, whether `base.saved_grid` exists, and the head of `modes` as needed for scrollbar reservation. History maintenance uses `PANE_VISITED`. tmux.h:1304, tmux.h:1361, tmux.h:1374, tmux.h:1399, tmux.h:1421, tmux.h:1558, tmux.h:1579, tmux.h:1019, cmd-find.c:88, window.c:2446, window.c:2590, window.c:2955 |
| `client` | `session` pointer (null when unattached), C strings `name,ttyname`, timeval `activity_time`, and `environ`. Client flags and `retval` also matter for error delivery and the attached count. The usual client sends an empty TTY name if stdin has none. Identification copies the TTY name and sets `name` to the nonempty TTY name or `client-<pid>`. tmux.h:2211, tmux.h:2224, tmux.h:2245, tmux.h:2329, tmux.h:2351, client.c:305, server-client.c:2961, server-client.c:3016, cmd-queue.c:868 |
| Queue, environment and mouse | `cmdq_item.client,cmd,state`, with `state.current` a `cmd_find_state` and `state.event.m` a mouse event. A find state holds optional references `s,wl,w,wp,current`, plus `idx,flags`. Mouse helpers read `valid,s,w,wp` only. The environment is a name-keyed RB tree using `strcmp`, with a nullable value per entry. cmd-queue.c:41, cmd-queue.c:78, tmux.h:1976, tmux.h:1686, tmux.h:1715, environ.c:32, tmux.h:1597 |

## Lookup, navigation and numeric inputs

- `session_find(name)` returns the exact name match from the global tree or null. `session_alive(s)` walks the same tree and tests object identity without reading the supplied object's fields. A null pointer, or a retained object removed from the tree, gives false. `session_find_by_id(id)` scans the name-ordered tree for the first equal unsigned ID and returns null on a miss. session.c:41, session.c:59, session.c:72, session.c:98
- `window_find_by_id(id)` and `window_pane_find_by_id(id)` return the comparator-equal entry from their respective global trees or null. They use unsigned IDs and apply no link, visibility, active, modal or open-PTY checks. window.c:93, window.c:204, window.c:394, window.c:1427
- `session_find_by_id_str(s)`, `window_find_by_id_str(s)` and `window_pane_find_by_id_str(s)` require byte zero to be respectively `$`, `@` or `%`. Call `strtonum(s+1,0,UINT_MAX,&errstr)`. A wrong prefix, parse error or absent numeric ID returns null. A C null string pointer is outside all three helpers' input domain. session.c:82, window.c:379, window.c:1412
- `strtonum(text,min,max,&errstr)` uses the host's decimal `strtoll` on the complete C string. The ordinary decimal grammar is optional leading whitespace (space, tab, LF, CR, FF, VT in the C grammar), an optional single ASCII `+` or `-`, and at least one decimal digit. Leading zeros, `+0` and `-0` are accepted when the value is in range. Leading whitespace may precede the sign, while whitespace after it or after the digits gives an error. Decimal parsing consumes the entire suffix, so `0x10`, `0b10`, sign alone and empty strings fail. `$ +001` can name ID 1, `%-0` can name ID 0, and `@1 ` fails. C strings stop at the first NUL. The fallback rejects inverted bounds, no conversion or a leftover byte as `invalid` (EINVAL), then detects signed-long-long underflow or below-min as `too small`, overflow or above-max as `too large` (both ERANGE). Errors return zero and set a nonnull error string when that output pointer is supplied. Success returns the value, clears the error string and restores the caller's errno. A platform with working native `strtonum` supplies its own implementation. On a 32-bit `int` build, IDs use 0–4294967295, while explicit target index parsing uses 0–2147483647 and numeric offset counts use 1–2147483647. The window index parser skips the literal numeric test if byte zero is `+` or `-`, even in exact mode. A leading space can leave a sign for `strtonum` to process. compat/strtonum.c:31, configure.ac:197, session.c:90, window.c:387, window.c:1420, cmd-find.c:389, cmd-find.c:447, cmd-find.c:629
- `winlink_find_by_index(tree,idx)` calls `fatalx("bad index")` if the signed `idx` is negative. Otherwise it returns the exact key match or null. `winlink_find_by_window(tree,w)` walks in ascending index order, returning the first link whose window pointer is `w` or null. Its mouse use can therefore choose a lower-index alias while the resolver's own best-winlink routine prefers a matching current alias. `session_has(s,w)` scans the window's reverse-link queue and returns true on a link with `wl->session == s`. Return false on no such link. `window_has_pane(w,wp)` scans `w->panes` for the exact pane pointer, returns true if found, false otherwise. Membership includes hidden and floating panes. window.c:214, window.c:227, cmd.c:810, cmd-find.c:231, session.c:367, window.c:638
- `winlink_next(wl)` and `winlink_previous(wl)` take the tree successor/predecessor, without wrap. They require an actual node. `winlink_next_by_number(wl,s,n)` and `winlink_previous_by_number(wl,s,n)` repeat the step `n` times while `n > 0`, respectively wrapping from the maximum to the minimum or the minimum to the maximum of `s->windows` on each step. Zero/negative `n` returns the original pointer without a step. A singleton wraps to itself. These steps count existing winlinks, ignoring index gaps. For positive `n` the start is a real node of a nonempty session tree at the target call site. In window-index mode the caller computes current index plus/minus `n` subject to signed bounds, without calling the numbered helpers. window.c:324, window.c:337, window.c:348, compat/tree.h:657, cmd-find.c:397
- `base-index` (session option, default 0, range 0–INT_MAX) is used when assigning or renumbering window indices. Ordinary automatic spawn, link and break encode the start as `-1-base-index`. `winlink_add(tree,idx)` decodes a negative input as `-idx-1` and searches inclusively for the first free index, walking upward and wrapping INT_MAX to 0. It returns null if the scan returns to the start with every index in use. For nonnegative input, it rejects an occupied index or inserts exactly there. Renumbering starts from `base-index`, packs links in old ascending order, and leaves them alone if they do not all fit before INT_MAX. Lookup, first/last, index arithmetic and cycling use stored indices directly. An existing index can be below `base-index`. The C expression `-idx-1` has an overflowing intermediate at `idx == INT_MIN` on a 32-bit signed-int build. The intended decode is the mathematical `-(idx+1)`. options-table.c:773, spawn.c:185, server-fn.c:329, cmd-break-pane.c:177, window.c:250, window.c:280, session.c:745, cmd-find.c:398, cmd-find.c:430, cmd-find.c:447
- `window_pane_at_index(w,idx)` starts an unsigned counter at effective window `pane-base-index` (default 0, range 0–USHRT_MAX). Walk `w->panes` from head, returning the first pane where the current counter equals the unsigned input. Increment after every miss, with unsigned arithmetic. Return null at the end. Each pane counts once, including floating and hidden. Pane ordering is independent of the base, which changes the numeric label of the first pane. window.c:1238, options-table.c:1567
- `window_pane_next_by_number(w,wp,n)` and `window_pane_previous_by_number(w,wp,n)` repeat a next/previous step on `w->panes` `n` times. On a missing successor use the first pane, on a missing predecessor use the last. `n` is unsigned, zero returns the initial pointer, one pane wraps to itself, and hidden/floating panes count. Positive `n` requires a real starting pane at these call sites. The step follows the node's own `entry` links, and only the wrap consults the supplied window queue. Neither routine reads the index option. window.c:1253, window.c:1264, cmd-find.c:629

## Option, environment, queue and host helpers

- `environ_find(env,name)` does exact name lookup in that environment's RB tree. Return a whole entry or null, with no parent/global lookup or hidden flag test. `environ_clear` stores a null value while leaving or inserting the entry. The inside-pane caller looks in the client's environment for `TMUX_PANE` only after failing to match an open pane TTY. It checks the entry pointer and passes the value directly to the ID helper. A present null value would violate its C string precondition. The client identification path uses `environ_put` for strings with `=` and flags 0, so its values at that call site are strings, including possibly the empty string. Spawn writes a decimal `%<id>` environment value for the pane process. environ.c:32, environ.c:102, environ.c:112, environ.c:134, environ.c:151, cmd-find.c:85, server-client.c:2990, spawn.c:411
- `options_get_number(oo,name)` calls `options_get`. At each level, `options_get_only` searches the exact key, and only on a miss searches the mapped alias (`options_map_name` returns the first `from` match's `to` or the original key). Continue to parents until an entry is found or the chain ends. On no entry, `fatalx("missing option %s",name)`. On a first-found entry without a table entry or whose type is outside NUMBER, KEY, COLOUR, FLAG and CHOICE, `fatalx("option %s is not a number",name)`. Otherwise return the stored signed long-long `value.number`. The aliases do not rename the resolver's option keys. Defaults are installed in the global tables and local options inherit from the relevant global table (pane inherits from window). Snapshots can carry the effective numeric values and cached scrollbar parameters. options-table.c:281, options.c:129, options.c:148, options.c:154, options.c:271, options.c:284, options.c:351, options.c:903, tmux.c:524, cmd-new-session.c:272, window.c:438, window.c:1444, options.c:1437
- `cmdq_get_client(item)` returns `item->client`, possibly null. `cmdq_get_current(item)` and `cmdq_get_event(item)` return addresses of the stored `item->state->current` and `item->state->event`. The state constructor zeroes the fields, copies a supplied key event, otherwise sets only its key to `KEYC_NONE` (mouse `valid` stays zero). It copies the supplied current target fields only if given and valid, otherwise clears it. Callers still recheck current validity later. The accessors require a nonnull item, and the last two require its state. cmd-queue.c:159, cmd-queue.c:194, cmd-queue.c:201, cmd-queue.c:215, cmd-find.c:995
- `cmdq_error(item,fmt,...)` formats and debug-logs the message. With no client it gets the command's source and either accumulates a config cause before config completion or writes a server message afterward, adding file and line when supplied. With an unattached or control client it adds a server message with the client name, replaces the outbound text with `utf8_sanitize` if `CLIENT_UTF8` is clear, writes to the control channel or error output, and sets `retval=1`. For an attached noncontrol client it uppercases the first byte via `toupper` and sets a status message. It frees the formatted text and returns void. A pure resolution model can emit the formatted diagnostic or fatal result and leave transport to the harness. cmd-queue.c:839, utf8.c:854
- `timercmp(a,b,>)` compares seconds first and microseconds only when seconds are equal. This is strict, so ties preserve the first candidate. Client TTY shortening strips `_PATH_DEV` only when the TTY starts with that exact prefix. The system `paths.h` can supply it, and the fallback is `/dev/`. `strcmp`, `strncmp`, `strlen` and `strchr` work on C strings: exact unsigned-byte lexical comparison, comparison of at most the given number of bytes (zero compares equal), byte count before NUL, and first occurrence of a byte (or null on miss), respectively. `strcasecmp` does host locale case-insensitive comparison. The recognized position words use ASCII spelling and case-insensitive comparison, and get no whitespace trimming. compat.h:102, compat.h:121, compat.h:237, cmd-find.c:104, cmd-find.c:134, cmd-find.c:298, cmd-find.c:1070, cmd-find.c:1320, window.c:944
- `fnmatch(pattern,name,0)` receives the entire stored name and the target component as a pattern. Zero means match. Every other return is a miss. The standard flags-zero behavior is case-sensitive shell pattern matching over the whole string: `*` consumes zero or more characters, `?` one, bracket expressions match a member/range/class (leading `!` negates), and backslash quotes a following character. Slash and leading dot have no special protection. No case-folding, leading-directory, pathname, period, no-escape or extended-operator flags are passed. Name-prefix matching elsewhere uses byte comparison, and is a separate lookup stage. This checkout includes the system header and calls libc, so it does not fix libc-dependent behavior such as malformed patterns, range/class and multibyte handling. tmux selects `LC_CTYPE` by trying `en_US.UTF-8`, then `C.UTF-8`, then the environment with a UTF-8 codeset check. Preserve a host matching profile in the model for exact host behavior, including edge cases. A bytewise wildcard matcher would, for example, mishandle a one-character match on a multibyte name when the host matches by character. cmd-find.c:21, cmd-find.c:295, cmd-find.c:309, cmd-find.c:483, cmd-find.c:498, tmux.c:403, tmux.1:779, tmux.1:828
- `xstrdup` copies the C string and dies on allocation failure. `xreallocarray` grows the temporary array preserving existing elements, dies on zero dimension or reallocarray failure, and is used to append candidates in scan order. `free` releases those temporaries, including null as a no-op. `memset` with zero clears a find state before flags and sentinel index are assigned. `strlcat` appends into the buffer, writes at most through size minus one and returns source length plus the smaller of size and original destination length. If the destination has no NUL in the first size bytes, it writes nothing. Only the debug flags buffer uses it here. `log_debug` returns immediately without a log file, otherwise writes formatted, escaped, timestamped debug output when formatting and escaping succeed. `fatalx` attempts a prefixed log and exits 1. These functions do not select a candidate. xmalloc.c:61, xmalloc.c:87, compat/strlcat.c:24, cmd-find.c:200, cmd-find.c:664, cmd-find.c:966, log.c:100, log.c:126, log.c:157

## Geometry shared by point and direction lookup

- `window_get_pane_status(w)` reads effective window `pane-border-status`. Turn 3 (top-floating) and 4 (bottom-floating) into 0 (off). Return 0, 1 (top), 2 (bottom) or any other result unchanged. The declared default is off. The geometry helpers here use this window normalization where they consult status. Pane-specific status can already have influenced actual pane geometry during layout. window.c:2918, window.c:2930, tmux.h:1535, options-table.c:72, options-table.c:1612, layout.c:420
- `window_pane_is_visible(p)` is true if the owner window is unzoomed, or if it is zoomed and `p->layout_cell != NULL`. It never tests fd, occlusion, list order or the geometry. `window_pane_is_floating(p)` tests the current cell's presence and its `LAYOUT_CELL_FLOATING` flag. In particular, a zoom-hidden floating pane with a saved cell and no current cell gives false to this helper. `window_pane_get_pane_lines(p)` reads `pane-border-lines` from the pane options if floating and from the owner window options otherwise. For hit testing only equality to `PANE_LINES_NONE` matters (enum value 6, default is single). window.c:2109, window.c:2906, window.c:2955, tmux.h:1147, options-table.c:1603
- `window_pane_mode(p)` inspects the head of `p->modes`: return COPY or VIEW for the respective exact mode pointer, otherwise NO_MODE. `window_pane_show_scrollbar(p)` returns false if `p->base.saved_grid != NULL`. It also returns false if the window is zoomed, has an active pane and that active pane's first mode has `WINDOW_MODE_HIDE_SCROLLBARS`. Otherwise return true for ALWAYS or AUTOHIDE, or for MODAL with COPY or VIEW mode. Otherwise false. `window_pane_scrollbar_reserve(p)` returns true exactly when that show test succeeds and cached `w->sb == PANE_SCROLLBARS_ALWAYS` (option spelling `on`). Overlay/auto-hide visibility does not expand the footprint. window.c:2590, window.c:2602, window.c:2625, tmux.h:1202, tmux.h:1542, tmux.h:1558, options-table.c:66
- Define the **raw** rectangle of a pane to be its recorded `(xoff,yoff,sx,sy)`. `window_pane_full_size_offset(p,&x,&y,&sx,&sy)` sets `b = scrollbar_style.width + scrollbar_style.pad` if the reserve test succeeds and `b = 0` otherwise. It gives the **full** rectangle `(raw.x-b,raw.y,raw.sx+b,raw.sy)` if `w->sb_pos == PANE_SCROLLBARS_LEFT`, otherwise `(raw.x,raw.y,raw.sx+b,raw.sy)`. This includes reserved scrollbar space, before adding any borders. It uses cached position and style, with no clamp at this point. Style setup provides width at least 1 and pad at least 0, falling back to 1 and 0 respectively. Layout writes raw offsets and sizes from current cells with status/scrollbar adjustments, including a minimum-width branch. A pane with no current cell is skipped and can retain old raw geometry. The full rectangle need not equal the originating layout-cell rectangle. window.c:2194, window.c:1465, style.c:515, style.c:540, layout.c:420, window.c:1721
- The point inputs and full widths/heights are C unsigned ints, and offsets are signed ints. In the point tests below, a lower bound explicitly compares signed `(int)x` or `(int)y`. An inclusive upper bound `xoff+sx` or `yoff+sy` adds and compares as unsigned. Borderless-floating upper bounds use signed addition and strict `(int)x < xoff+(int)sx` and `(int)y < yoff+(int)sy`. Full-width addition and the left-scrollbar offset subtraction use unsigned arithmetic before destination conversion. For normal ranges the interval notation below is equivalent. For a signed offset plus width that is negative, or a point beyond signed range, preserve the conversions in the source. Direction tests explicitly cast dimensions to `int` and use signed edge arithmetic. window.c:650, window.c:849, window.c:2194, window.c:2220, window.c:2281, window.c:2342, window.c:2394

## Position words and point lookup

`window_find_string(w,text)` starts at `cx = w->sx / 2`, `cy = w->sy / 2` with integer truncation, and sets `r = w->sx-1`, `t = 0` and `b = w->sy-1`. When window-normalized status is top, increment `t`. When bottom, decrement `b`. Midpoints are unchanged by status, and all these variables and subtractions are unsigned. The exact case-insensitive words and points are as follows. Every other word gives null. Each recognized word returns `window_get_active_at` of that point, including a possible null. window.c:930

| Word | Point | Source |
| --- | --- | --- |
| `top`, `bottom` | `(cx,t)`, `(cx,b)` | window.c:944 |
| `left`, `right` | `(0,cy)`, `(r,cy)` | window.c:948 |
| `top-left`, `top-right` | `(0,t)`, `(r,t)` | window.c:952 |
| `bottom-left`, `bottom-right` | `(0,b)`, `(r,b)` | window.c:958 |

`window_pane_contains(p,x,y)` starts by rejecting an invisible pane, then uses its full rectangle `(X,Y,W,H)`. For tiled panes it tests inclusive `[X,X+W] × [Y,Y+H]`. For floats with no border lines, use half-open `[X,X+W) × [Y,Y+H)`. For bordered floats, use inclusive `[X-1,X+W] × [Y-1,Y+H]`. Return true only after both coordinates pass. This helper has no border-status adjustment. window.c:650

`window_get_active_at(w,x,y)` performs these steps, in order. Its result is a pane pointer or null. It uses the supplied point directly with no explicit window-bounds check or coordinate clamp. window.c:849

1. Read normalized window border status. If `w->modal` exists, return that pane if `window_pane_contains` succeeds on it, otherwise null. This ends the search even if another pane would hit. window.c:855
2. Walk `w->z_index` and return the first currently floating pane for which `window_pane_contains` succeeds. A floating border can therefore win over a tiled border or status line. window.c:863
3. If normalized status is top, walk the same queue again. Skip invisible and floating panes. For a tiled pane's full rectangle, return the first one with `X ≤ x ≤ X+W` and `y == Y-1`. This gives first priority among tiled panes to top status lines, including on a shared boundary. window.c:873
4. Walk the same queue a final time, skipping invisible panes. A tiled pane uses inclusive `[X,X+W]` in x and `[Y-1,Y+H]` in y for top status, `[Y,Y+H]` in y otherwise. The comparison includes the bottom edge `Y+H` despite the nearby C comment. For float entries the code uses the same borderless/with-border rectangles as `window_pane_contains`. Return the first hit or null after the scan. There is no fallback to `w->active`. window.c:892

## Direction lookup

All four `window_pane_find_*` take a reference **pane**, returning null on a null input. Derive the window from that pane. Scan every entry of `w->panes` from head to tail, skip the source itself, and append each candidate that passes both the edge equality and the cross-axis predicate. In the table, `(X,Y,W,H)` denotes the full scrollbar-adjusted rectangle of the source, `(x,y,sx,sy)` its raw rectangle, and `(Xc,Yc,Wc,Hc)` the full rectangle of a candidate. `Ws,Hs` are the window's `sx,sy`. Top and bottom refer to normalized window status. window.c:2220, window.c:2281, window.c:2342, window.c:2394

| Direction | Source edge and wrap | Required candidate edge | Source cross bounds `L,R` | Candidate cross endpoints `A,B` |
| --- | --- | --- | --- | --- |
| Up | `E=Y`. At top status, if `E==1` set `E=Hs+1`. At bottom status, if `E==0` set `E=Hs`. Otherwise (off), if `E==0` set `E=Hs+1`. | `Yc+Hc+1 == E` | `X, X+W` | `Xc, Xc+Wc-1`. window.c:2236 |
| Down | `E=Y+H+1`. At top status, if `E>=Hs` set `E=1`. At bottom status, if `E>=Hs-1` set `E=0`. Otherwise (off), if `E>=Hs` set `E=0`. | `Yc == E` | **Raw** `x, x+sx` | `Xc, Xc+Wc-1`. window.c:2297 |
| Left | `E=X`. If `E==0` set `E=Ws+1`. | `Xc+Wc+1 == E` | `Y, Y+H` | `Yc, Yc+Hc-1`. window.c:2357 |
| Right | `E=X+W+1`. If `E>=Ws` set `E=0`. | `Xc == E` | **Raw** `y, y+sy` (equal to full y bounds in this pin) | `Yc, Yc+Hc-1`. window.c:2409 |

For each direction the cross-axis test is exactly `(A < L && B > R) || (L <= A && A <= R) || (L <= B && B <= R)`. Note the source's far bound is offset plus size, whereas the candidate's far endpoint is offset plus size minus one. Equality with the source's far bound qualifies. The wrap test is made once on the source edge before scanning. A miss at an interior edge gives no second pass. Left/right do not query pane border status or adjust for the presence or absence of a float's border. window.c:2238, window.c:2253, window.c:2299, window.c:2314, window.c:2359, window.c:2366, window.c:2411, window.c:2418

`window_pane_choose_best(list,size)` returns null for zero candidates. Otherwise start with the first candidate and replace it only on a strictly greater unsigned `active_point`. Equal points preserve pane-list order. There is no visibility, floating, modal, distance, overlap-length, open-PTY, or z-order filter in the direction scans or in this choice. Hidden panes with retained geometry and floating panes can therefore win. Direction helpers read the source pointer/owner, use `w->panes` and the relevant window dimension and (up/down only) window border status. Their pane geometry reads are the recorded `xoff,yoff,sx,sy` and the scrollbar inputs above, plus `active_point` for selection. The scrollbar helper alone can inspect zoom, active pane's mode and a pane's alternate-screen state. The `cmd-find.c` direction targets supply the window's active pane as the reference. window.c:2172, window.c:2194, window.c:2228, window.c:2253, window.c:2314, window.c:2366, window.c:2418, window.c:2602, layout.c:428, cmd-find.c:607

## Marked pane

`marked_pane` is one server-wide `struct cmd_find_state`, initially zero-initialized. `server_set_marked(s,wl,wp)` clears it, then stores those exact pointers and stores `wl->window` if `wl` is nonnull. `server_clear_marked()` zeroes the pointer fields, sets flags to zero and sets `idx=-1` through `cmd_find_clear_state`. Marking leaves that index sentinel in place even when the winlink has an index. `server_is_marked(s,wl,wp)` requires all three arguments to be nonnull, each of the three pointers to equal the stored one, and the stored find state to pass the check below. Ordinary marking via select-pane `-m` ignores an invisible target, toggles off a matching valid mark, and otherwise sets it. `-M` clears. server.c:51, server.c:68, server.c:80, server.c:87, cmd-find.c:664, cmd-select-pane.c:84

`server_check_marked()` revalidates the stored tuple each time by calling `cmd_find_valid_state`. It returns false unless all four object pointers exist, the session is still in the global sessions tree by identity, that session contains **the same winlink object** with the stored window, the link still points at that window, and the stored pane pointer belongs to that window's pane queue. It ignores `idx`, visibility, focus, the pane's fd, whether the link is current, and whether the pane is active. It does not clear the tuple on failure. Losing the marked pane through `window_lost_pane` clears the mark. Entire-window/session teardown can invalidate a stored tuple through membership changes. Renumber updates the marked winlink pointer by new index, and linking can redirect the stored winlink without updating the stored session. A new link at the same numeric index, even to the same window, does not stand in for a different winlink object. server.c:100, cmd-find.c:684, session.c:59, session.c:197, session.c:774, session.c:795, window.c:638, window.c:1185, server-fn.c:335

The default-marked flag only uses a valid mark for the current target. A bare `~` or `{marked}` selects the validated mark and otherwise gives “no marked target” unless quiet. Copying a mark copies the object references and `idx`, leaving the destination flags alone. cmd-find.c:709, cmd-find.c:991, cmd-find.c:1058

## Mouse helpers

**`cmd_mouse_window(m,sp)`.** With `m->valid == 0`, session field `-1`, or a session ID absent from the live tree, return null without writing `*sp`. The caller passes a pointer to a real event object. Absence is represented by a zero validity field, as with a queue state that lacks an event. For a live session, window field `-1` chooses `s->curw`. Otherwise look up the global window by ID. If it is missing, return null without writing `*sp`. If it exists, find its first link in that session by index. In both the current and explicit-found-window cases, write `s` to `*sp` if supplied, even if the result winlink is null (current absent or the window is unlinked in that session). Return the winlink. Mouse fields are signed int and `-1` is special before conversion to unsigned ID for lookup. No coordinate or visibility test occurs. cmd.c:795, window.c:214, tmux.h:1686, cmd-queue.c:215

**`cmd_mouse_pane(m,sp,wlp)`.** First call `cmd_mouse_window(m,sp)` and return null if its winlink is null, keeping any session output it already wrote. If pane field is `-1`, take the selected window's active pane (possibly null). Otherwise look up the unsigned pane ID and return null if it does not exist or if the pane pointer is absent from the chosen window's pane list. If a modal pane exists and this pane differs, return null. On reaching the end, write the winlink to `*wlp` if supplied, even if the active pointer was null with no modal pane. Return the pane pointer. Earlier rejections never write `*wlp`. An absent/invalid event gives null with neither output written. Bare mouse target resolution may fall through to the window helper and then use the resolved session's current link and the window's active pane as shown in the caller. With the model's absent mouse both helper calls fail and the explicit target gives “no mouse target” unless quiet. The separate `cmd_find_from_mouse` call rejects an invalid event directly, and rejects a null pane result without the window fallback. cmd.c:819, cmd-find.c:857, cmd-find.c:1028

## Invariants and their maintenance

These are invariants for coherent, successfully established snapshots available to resolution. Construction, teardown and error branches can expose incomplete states. Keep nullable inputs and the validation branches: the C explicitly checks for incomplete sessions and stale targets. A newly allocated session goes into the tree before spawning its first window, a newly allocated window goes into its tree before its first pane, and a pane is registered before queue insertion. For a concrete failure path, replacement spawn can clear `curw`, install the new link, and remove it on pane spawn failure without resetting `curw` in that branch. The new-window error path just frees its arguments and reports failure. Claim the following for a coherent snapshot, not for all transitions of the C server. cmd-find.c:150, cmd-find.c:682, session.c:116, session.c:148, cmd-new-session.c:289, window.c:419, window.c:445, window.c:1156, window.c:1448, spawn.c:161, spawn.c:199, spawn.c:208, cmd-new-window.c:161, cmd-new-window.c:190

- **Tree keys and object lifetime.** A live session's name is unique by `strcmp`, enforced by the new-session check (or reuse under `-A`), collision retry for generated names, and rename collision check plus RB removal/reinsertion. RB insertion leaves an existing comparator-equal element in place. IDs come from three distinct unsigned counters, initially zero and postincremented on allocation. Auto-naming can consume several session IDs. Window and pane tree keys are unsigned IDs, with an exact-key comparator. Session-tree uniqueness is by name, so session ID uniqueness relies on those assignments not rolling over to a still-live ID. The unsigned counters have no wrap collision check. Hold IDs unique within their own namespace for coherent snapshots, without requiring distinct numeric values across namespaces or contiguous allocation. Session deletion unlinks from the tree before dropping references. Window refs from winlinks are released on unlink and zero refs destroy the window and remove it from the tree. Pane destruction removes from the global pane tree before dropping the pane reference. Target validity does not use reference counts as a substitute for membership. cmd-new-session.c:112, cmd-new-session.c:122, cmd-new-session.c:137, cmd-rename-session.c:64, cmd-rename-session.c:81, session.c:29, session.c:135, session.c:197, window.c:60, window.c:93, window.c:204, window.c:299, window.c:445, window.c:471, window.c:526, window.c:1448, window.c:1568, compat/tree.h:587
- **Winlinks and current window.** A coherent live session has a nonempty indexed tree, its current link is in that tree, each link's owner is the session and each points to a live window. The window reverse links are the same link objects. `winlink_add` inserts unique indices, `winlink_set_window` maintains the reverse queue and refs, and spawn/attach assign the owner. `winlink_shuffle_up` rekeys the same objects by removing and reinserting. First spawn assigns the current link if missing. `session_select` resolves a real index and `session_set_current` takes a chosen link, returning -1 for null, 1 for the existing current link and 0 after a switch. Detach changes current first (try history, then previous, then next) and asks the caller to destroy the session/group instead of detaching its only window. Group sync reconstructs links and resolves current by old index, target's current index when there was no current, or minimum if the choice is missing. Renumber similarly remaps current. A window may appear at distinct indices even inside one session and may also be shared between sessions. Window names need not be unique. window.c:280, window.c:299, window.c:2482, spawn.c:199, session.c:323, session.c:344, session.c:456, session.c:504, session.c:684, session.c:767, session.c:795, server-fn.c:289, server-fn.c:345, cmd-move-window.c:45, cmd-new-window.c:94
- **Window history.** Entries in an intact `lastw` are winlinks of that session. Ordinary switching removes the new current link from history and pushes the former current at the head, removing it first if already visited. Detach removes the unlinked entry and destruction drains the history. Group sync rebuilds it in old stack order by matching old indices still in the new tree. Renumber rebuilds by first link for the old window object, not by old link identity. With alias links this can remap a history entry onto the new current link. The renumber loop can even attempt to append the same intrusive node twice when two old history links point to one window. A coherent-list model need not represent a corrupted queue. Avoid stating that current exclusion, or prescribed history for alias renumbering, holds throughout all server mutations. At lookup `!` reads the head as it is. window.c:359, session.c:197, session.c:344, session.c:504, session.c:722, session.c:783, compat/queue.h:478, cmd-find.c:423
- **Pane membership, active pane and history.** In a coherent linked window, the pane list is nonempty, the active pane belongs to it, the z-index queue has the same pane objects in its own order, and each pane points back to the owner. A modal pane, when set, is a member and active in a coherent window. Creation sets the back pointer and appends to both lists using their own rules. Successful spawn sets the first active pane even when detached and sets a new modal pane active. Active changes refuse a different pane while modal, remove the new pane from history and push the old active. An actual switch assigns the new active a server-wide unsigned `next_active_point++`. Initial points are zero from allocation, and loss fallback or break-pane's direct assignments do not re-stamp them. Losing an active pane restores a still-member previous modal active when available, otherwise uses the history head, then previous/next list neighbor. It removes the chosen active from history and clears a lost modal. Pane removal drains the lost pane from history and removes it from both queues. Last-pane kill removes the window, and moving away the last pane in join-pane kills the now-empty source window. Break, join and swap reset back pointers and update the queues, and cross-window swap removes outgoing history entries. Respawn saves one pane, destroys the others and resets the active pane. None of these rules gives a layout-tree traversal order to pane numbering. window.c:63, window.c:755, window.c:1148, window.c:1185, window.c:1228, window.c:1341, window.c:1436, window.c:2446, spawn.c:143, spawn.c:275, spawn.c:594, server-fn.c:221, server-fn.c:426, cmd-break-pane.c:153, cmd-join-pane.c:497, cmd-join-pane.c:531, cmd-swap-pane.c:123, cmd-swap-pane.c:164
- **Visibility and geometry.** A zoomed window can still own hidden panes and have those panes in history and in both queues. Zoom moves cells to `saved_layout_cell`, clears current cells, installs the zoom target's cell and can restore selected floating overlays. Unzoom restores saved cells and adjusts z-order. Consequently, require valid ownership and consistent observations of rectangle/cell presence in a snapshot, without requiring that all pane rectangles be visible, disjoint, inside the window, or derived from visible tiling. The layout update skips absent cells. window.c:978, window.c:990, window.c:1044, window.c:2109, layout.c:420
- **Client pointers and recency.** An attached client names a live session in a coherent snapshot. Setting the client's session updates its pointer and attaching refreshes session activity. Session destruction detaches or reassigns clients before removing the session. The fields used for comparison come from creation time initially, then from updates such as input copying the client's refreshed time into the session. The times can tie, and the resolver compares them strictly with no extra tie key. Preserve the cached count, or derive it only for a snapshot taken after recount. Client names and TTY names are not lookup keys with a uniqueness guarantee. The exact client name lookup and TTY search resolve collisions by scan order. server-client.c:283, server-client.c:451, server-client.c:1464, server-client.c:3016, server-fn.c:439, server-fn.c:513, session.c:152, session.c:249, resize.c:432, cmd-find.c:88, cmd-find.c:104, cmd-find.c:134, cmd-find.c:1325
- **Name bytes at this pin.** Session creation/rename uses `check_name` and `clean_name(name,0)`. There is no `session_check_name` implementation in this pin. `check_name` is precisely `utf8_isvalid`. It accepts the empty C string, ASCII 0x20–0x7e, and complete multibyte sequences accepted by the pin's UTF-8 decoder/width check. It rejects other standalone bytes including ASCII controls and DEL. At the multibyte level the first byte is C2–DF, E0–EF or F0–F4 for lengths 2, 3 or 4, continuations have high bits `10`, and the completed character must pass `utf8_width` with normal width checking enabled. This uses utf8proc or the host UTF-8 conversion and the width rules/cache in the pin. A C string ends at the first NUL. The check accepts spaces, periods, colons, glob punctuation, leading sigils and backslashes, without substitution of punctuation. Eligibility as a stored name is independent of the target grammar's treatment of its bytes. Auto-generated names use decimal ID or group prefix plus hyphen plus decimal ID and collision retry. New group prefixes are checked/cleaned or derived from an existing group/session. Group creation can store the original requested group name, so a generated name built from an existing group need not have passed a new vis-escaping step. tmux.c:303, tmux.c:320, utf8.c:558, utf8.c:592, utf8.c:711, utf8.c:728, utf8.c:827, cmd-new-session.c:112, cmd-new-session.c:142, cmd-new-session.c:316, cmd-rename-session.c:56, session.c:135, session.c:556, cmd-find.c:1069
- **Cleaning and window names.** `clean_name(name,untrusted)` returns null if invalid. Otherwise copy and, for untrusted input only, replace every ASCII `#` immediately followed by `(` with `_`. Then apply `utf8_stravis` with OCTAL, CSTYLE, TAB and NL. Complete accepted multibyte sequences pass through as bytes. The bundled vis leaves spaces and graphical ASCII including `:`, `.`, `*`, `?`, `[`, `"` and `$` as-is and doubles backslashes. The validator already excluded newline, tab and other ASCII controls. The build can instead use system vis. `window_set_name(w,new_name,untrusted)` does nothing on a null cleaning result, otherwise replaces the stored name and fires the rename event. Explicit rename supplies trusted input, automatic rename and terminal-driven name changes supply untrusted input. Initial explicit window names are cleaned by the command and copied by spawn. Default naming uses the command/shell-derived name and cleans it, falling back to empty. Break-pane also uses those naming paths. The structural name invariant is validity at creation plus no embedded NUL bytes in the stored string, allowing the punctuation above and empty names for both kinds. Sanitization of `#(` is conditional on the naming path, and escape doubling depends on the vis implementation. Resolve against the stored names exactly. tmux.c:303, utf8.c:761, utf8.c:799, compat/vis.c:40, compat/vis.c:57, configure.ac:787, window.c:558, cmd-rename-window.c:53, names.c:95, names.c:108, names.c:142, input.c:2848, cmd-new-window.c:83, cmd-new-session.c:102, spawn.c:216, cmd-break-pane.c:168

## Lean 4 snapshot and helper interfaces

Use ordered lists of plain records and arithmetic over `Nat` and `Int`. Use `abbrev Bytes := List UInt8`, as in the parser. Give each object an opaque-in-purpose `Nat` reference token for C pointer equality and keep separately the lookup ID for sessions, windows and panes. The separation is essential for winlinks, which can be replaced, duplicated for the same window, or rekeyed in place. It also lets a stale mark or queue target retain a reference without turning it into a name or index lookup. The snapshot reader should assign tokens according to the pointer equality observed in that snapshot. In an abstract transition system, fresh non-reused tokens give the intended object identity on the subset without allocator-address reuse. cmd-find.c:684, window.c:280, window.c:2482, session.c:684, Tmuxspec/Parse/Types.lean:3

```lean
abbrev Bytes := List UInt8
abbrev SessionRef := Nat
abbrev WindowRef := Nat
abbrev PaneRef := Nat
abbrev LinkRef := Nat
abbrev ClientRef := Nat

structure Stamp where
  sec : Int
  usec : Int

structure PaneRect where
  x : Int
  y : Int
  sx : Nat
  sy : Nat

inductive PaneCellKind where
  | tiled
  | floating

inductive PaneModeKind where
  | copy
  | view
  | other

structure PaneModeHead where
  kind : PaneModeKind
  hidesScrollbars : Bool
  hidesPaneStatus : Bool

structure Winlink where
  ref : LinkRef
  session : SessionRef
  window : WindowRef
  index : Nat

structure Session where
  ref : SessionRef
  id : Nat
  name : Bytes
  activity : Stamp
  attached : Nat
  current : Option LinkRef
  links : List LinkRef
  lastWindows : List LinkRef

structure Window where
  ref : WindowRef
  id : Nat
  name : Bytes
  sx : Nat
  sy : Nat
  active : Option PaneRef
  modal : Option PaneRef
  panes : List PaneRef
  lastPanes : List PaneRef
  zIndex : List PaneRef
  reverseLinks : List LinkRef
  zoomed : Bool
  paneBaseIndex : Nat
  borderStatus : Int
  borderLines : Int
  scrollbarMode : Int
  scrollbarPosition : Int

structure Pane where
  ref : PaneRef
  id : Nat
  window : WindowRef
  tty : Bytes
  hasPty : Bool
  activePoint : Nat
  raw : PaneRect
  cell : Option PaneCellKind
  scrollbarWidth : Nat
  scrollbarPad : Nat
  alternateScreen : Bool
  modeHead : Option PaneModeHead
  borderLines : Int
  borderStatus : Int
  zoomed : Bool

structure EnvEntry where
  name : Bytes
  value : Option Bytes

structure Client where
  ref : ClientRef
  session : Option SessionRef
  name : Bytes
  ttyname : Bytes
  activity : Stamp
  environ : List EnvEntry

structure FindState where
  session : Option SessionRef
  link : Option LinkRef
  window : Option WindowRef
  pane : Option PaneRef
  index : Option Nat
  flags : Nat

structure MouseEvent where
  valid : Bool
  sessionId : Option Nat
  windowId : Option Nat
  paneId : Option Nat

structure QueueContext where
  client : Option ClientRef
  current : FindState
  mouse : Option MouseEvent

structure ServerState where
  sessions : List Session
  windows : List Window
  panesById : List Pane
  clients : List Client
  links : List Winlink
  marked : FindState
```

The snapshot keeps effective window/pane options and the cached scrollbar state. The three optional pane fields for pane status, zoom and mode hide-status are only needed if computing pane-specific status for layout projection. A resolver using recorded geometry can omit `Pane.borderStatus`, `Pane.zoomed` and `PaneModeHead.hidesPaneStatus`. A session base index is only needed by an optional creation/renumber companion model. Use an explicit optional index for the `-1` sentinel, with the stored mark's initial zero as `some 0` if modeling raw pre-clear state. The current-target scratch pointer is internal to a resolver call. Optional mouse IDs encode the already-converted value when the original signed int differs from `-1`. Absent mouse is `none`, semantically identical to a zero-validity event. tmux.h:1976, server.c:51, server.c:68, cmd-find.c:664, cmd-find.c:989, cmd-find.c:1245, cmd.c:795, window.c:2194, window.c:2918, session.c:745

Define `WellFormed (st : ServerState) : Prop` as the conjunction below. `lookupRef` denotes lookup by the record's reference token, and “resolves” means that lookup returns `some`. Use list membership, `List.Nodup` and `List.Pairwise`. Interpret it at the coherent snapshot boundary described above.

1. The session list is pairwise strictly increasing under unsigned byte lexical name comparison, and the global window and pane lists are pairwise strictly increasing by unsigned ID. All three ID projections are individually `Nodup` and within `UINT_MAX`. Reference projections are `Nodup` for each object kind. Every stored session/window name passes the stored-name byte condition above for the selected host profile. Empty stored names are allowed. session.c:41, session.c:135, window.c:93, window.c:204, window.c:558, cmd-rename-session.c:56
2. For every session, its links resolve and are pairwise strictly increasing by stored index in `[0,INT_MAX]`. Each resolved link names this session and resolves to a window. The session's current is `some l` with `l ∈ links`. Its `lastWindows` is a duplicate-free list of members of `links`. Do not exclude the current token from this stack as a universal condition after alias renumbering. Across the snapshot, each link occurs in exactly its owner's indexed list and its window's reverse list, whose references are also duplicate-free. Distinct link records may have the same window reference. window.c:198, window.c:280, window.c:299, session.c:344, session.c:504, session.c:714, session.c:783, spawn.c:199
3. For every window, `panes` is nonempty and duplicate-free. Each member resolves to a global pane whose owner is this window, and each global pane occurs in its owner's pane list. `active = some p` for a member `p`. `modal = some m` implies `m = p`. The z-index list is a duplicate-free permutation of the pane list. The history is a duplicate-free list of members, excluding the active pane. Keep each order as captured. Rectangles may overlap, and layout presence need not be true for all pane members. window.c:755, window.c:1148, window.c:1185, window.c:1228, window.c:1436, window.c:2446, window.c:2955, spawn.c:594, cmd-join-pane.c:497, cmd-swap-pane.c:123
4. Present client session references resolve. Client environment keys are unique, and a present `TMUX_PANE` entry for a client used in inside-pane search has a string value. Strings consumed as C strings contain no NUL in their stored byte lists. Timestamps preserve the original ordered pair. Cached `attached` fits unsigned int and is the counted client field after a server recount, with the exclusions above. For general lookup snapshots treat the count as input. Do not require client names to be unique. environ.c:32, environ.c:112, cmd-find.c:85, cmd-find.c:1325, server-client.c:451, server-client.c:2990, server-fn.c:513, resize.c:432
5. Snapshot integer bounds match the respective C types, including unsigned `activePoint`, unsigned pane/window extents, signed offsets and nonnegative scrollbar style dimensions with width at least 1. Effective option ranges and enum domains follow their table entries. Use machine-width conversions for point lookup and `pane-base-index` increment. Direction geometry can use mathematical `Int` where every signed C intermediate is representable. Arithmetic undefined by C can be outside the correspondence theorem rather than being given a new tmux meaning. `WellFormed` does not require the marked tuple or a saved queue target to pass validation. tmux.h:1304, tmux.h:1462, options-table.c:1567, options-table.c:1603, options-table.c:1637, style.c:540, window.c:650, window.c:1238, window.c:2194, window.c:2220, cmd-find.c:684, server.c:100

Direction lookup can operate over a plain list of rectangles **in pane order**, pairing each pane reference and activity point with its raw and full rectangles. For the direction kernel, supply the source, that list, window dimensions and normalized border status. All branches above are edge and endpoint tests on these inputs. Plain geometry also serves point lookup, with z-order, modal selection, visibility and borderless-float status supplied separately. `Cell.panes` from the existing layout model supplies tiled rectangles in layout traversal order, with natural offsets and half-open `Rect.has`. Use it upstream when producing a tiled snapshot if appropriate. It cannot substitute for the pane queue or the hit predicate. The C layout may offset/shrink a raw rectangle for status and scrollbars, and hidden panes retain raw geometry. Keeping signed offsets, full and raw views and the actual list order avoids forcing a tree into lookup. window.c:849, window.c:2194, window.c:2220, window.c:2281, window.c:2342, window.c:2394, layout.c:420, Tmuxspec/Layout/Geometry.lean:7, Tmuxspec/Layout/Geometry.lean:14, Tmuxspec/Layout/Geometry.lean:33

### Total signatures

The following are interface signatures, with names matched to C. Use `none` for C null results, `Except` for the stated fatal/error results, finite lists for scans, and explicit context for platform behavior. In these interfaces `FindFault` carries a fatal diagnostic, `NumError` has `invalid`, `tooSmall`, `tooLarge`, and `HostText` supplies the build's `fnmatch`, `strcasecmp` and decimal `strtoll` behavior as total pure inputs. A decimal scan can record no conversion, byte remainder, successful numeric value or signed-long-long range error. The wrapper decides the `strtonum` error in the stated order. On builds with 32-bit C `int`, use `Int` and `Nat` with the unsigned conversions modulo 2^32 and signed reinterpretation used in the C branches. Set a known behavior for missing references off the snapshot domain, normally `none` or false, and use `Except` for named `fatalx` branches. The C helper contract applies to its defined inputs. compat/strtonum.c:31, cmd-find.c:21, cmd-find.c:312, tmux.c:403, window.c:227, window.c:944, window.c:2194, options.c:903

```text
session_find             : ServerState → Bytes → Option SessionRef
session_find_by_id        : ServerState → Nat → Option SessionRef
session_find_by_id_str    : HostText → ServerState → Bytes → Option SessionRef
session_alive            : ServerState → Option SessionRef → Bool
window_find_by_id         : ServerState → Nat → Option WindowRef
window_find_by_id_str     : HostText → ServerState → Bytes → Option WindowRef
window_pane_find_by_id    : ServerState → Nat → Option PaneRef
window_pane_find_by_id_str : HostText → ServerState → Bytes → Option PaneRef

winlink_find_by_index    : List Winlink → Int → Except FindFault (Option LinkRef)
winlink_find_by_window   : List Winlink → WindowRef → Option LinkRef
winlink_next             : List Winlink → LinkRef → Option LinkRef
winlink_previous         : List Winlink → LinkRef → Option LinkRef
winlink_next_by_number   : List Winlink → Option LinkRef → Int → Option LinkRef
winlink_previous_by_number : List Winlink → Option LinkRef → Int → Option LinkRef
session_has              : ServerState → SessionRef → WindowRef → Bool
window_has_pane          : Window → Option PaneRef → Bool
winlink_next_index       : List Winlink → Nat → Option Nat
winlink_add              : List Winlink → Int → Option Nat

window_pane_at_index           : Window → Nat → Option PaneRef
window_pane_next_by_number     : Window → Option PaneRef → Nat → Option PaneRef
window_pane_previous_by_number : Window → Option PaneRef → Nat → Option PaneRef

window_get_pane_status       : Window → Int
window_pane_is_visible       : Window → Pane → Bool
window_pane_is_floating      : Pane → Bool
window_pane_get_pane_lines   : Window → Pane → Int
window_pane_get_pane_status  : Window → Pane → Int
window_pane_mode             : Pane → PaneModeKind
window_pane_show_scrollbar   : ServerState → Window → Pane → Bool
window_pane_scrollbar_reserve : ServerState → Window → Pane → Bool
window_pane_full_size_offset : ServerState → Window → Pane → PaneRect
window_pane_contains        : ServerState → Pane → Nat → Nat → Bool
window_get_active_at        : ServerState → Window → Nat → Nat → Option PaneRef
window_find_string          : HostText → ServerState → Window → Bytes → Option PaneRef
window_pane_choose_best     : List (PaneRef × Nat) → Option PaneRef
window_pane_find_up          : ServerState → Option PaneRef → Option PaneRef
window_pane_find_down        : ServerState → Option PaneRef → Option PaneRef
window_pane_find_left        : ServerState → Option PaneRef → Option PaneRef
window_pane_find_right       : ServerState → Option PaneRef → Option PaneRef

cmd_find_valid_state : ServerState → FindState → Bool
server_set_marked    : ServerState → Option SessionRef → Option LinkRef →
                       Option PaneRef → ServerState
server_clear_marked  : ServerState → ServerState
server_check_marked  : ServerState → Bool
server_is_marked     : ServerState → Option SessionRef → Option LinkRef →
                       Option PaneRef → Bool
cmd_mouse_window     : ServerState → Option MouseEvent → MouseWindowResult
cmd_mouse_pane       : ServerState → Option MouseEvent → MousePaneResult
cmdq_get_client      : QueueContext → Option ClientRef
cmdq_get_current     : QueueContext → FindState
cmdq_get_event       : QueueContext → Option MouseEvent

environ_find       : List EnvEntry → Bytes → Option EnvEntry
options_map_name   : Bytes → Bytes
options_get_only   : OptionsLevel → Bytes → Option OptionEntry
options_get        : List OptionsLevel → Bytes → Option OptionEntry
options_get_number : List OptionsLevel → Bytes → Except FindFault Int
strtonum           : HostText → Bytes → Int → Int → Except NumError Int
fnmatch            : HostText → Bytes → Bytes → Bool
timercmp           : Stamp → Stamp → Ordering
strcmp             : Bytes → Bytes → Ordering
strncmp            : Bytes → Bytes → Nat → Ordering
strlen             : Bytes → Nat
strchr             : Bytes → UInt8 → Option Nat
strcasecmp         : HostText → Bytes → Bytes → Ordering
check_name         : HostName → Bytes → Bool
clean_name         : HostName → Bytes → Bool → Option Bytes
window_set_name    : HostName → Window → Bytes → Bool → Window
```

`winlink_add` above returns the chosen index as its pure allocation projection. A server mutator would additionally insert a fresh link object. For numeric option lookup, an `OptionsLevel` is a list of named entries. Supply the local level first in the chain. An entry distinguishes the five numeric table types from all other types and stores the numeric value where applicable. The lookup comparator is byte ordering. The exact aliases are `display-panes-color`, `display-panes-active-color`, `clock-mode-color`, `cursor-color`, `prompt-cursor-color`, `prompt-command-cursor-color` and `pane-colors`, each with its `color` spelling replaced by `colour`. Every other key maps to itself. `HostName` supplies the selected character decoder/width and vis behavior, using the byte algorithms above. `window_set_name`'s return is its state effect. Emit the rename event separately on successful cleaning if modeling events. window.c:280, window.c:558, options.c:129, options.c:148, options.c:271, options.c:903, options-table.c:281, tmux.c:303, utf8.c:558

`PaneModeKind.other` represents C NO_MODE for scrollbar lookup, including an absent head or a head other than copy/view. The optional layout-only `window_pane_get_pane_status` first returns off if the pane's first mode has `WINDOW_MODE_HIDE_PANE_STATUS` and the pane's `PANE_ZOOMED` bit is set. A nonfloat uses the normalized window status. A float with no border lines returns off. Otherwise read the pane's effective value, translate top-floating/bottom-floating to top/bottom and pass all other values through. window.c:2590, window.c:2918, window.c:2930

`MouseWindowResult` has `link : Option LinkRef` and `sessionWrite : Option SessionRef`. `MousePaneResult` has `pane : Option PaneRef`, `sessionWrite : Option SessionRef` and `linkWrite : Option LinkRef`. In the write fields, `none` means the corresponding output location is untouched. Discard a write if the caller omitted that location. Ordinary return values and partial writes stay independent. cmd.c:795, cmd.c:819

The generic container interfaces use sorted `List α` for RB trees, and stored `List α` for queues. Use `List α → List α` for each forward traversal, `List α → Option α` for RB min/max and queue first/last, and `List α → α → Option α` for successor/predecessor using node identity. Tree find is `List α → (α → Ordering) → Option α` using search-key versus node comparison. Session/name ties and queue membership use the defined order and identity. For diagnostics, use `cmdq_error : QueueContext → Bytes → Diagnostic` on preformatted text and a separate delivery context if needed. `fatalx` can construct the error of an `Except FindFault α`. The pure lookup erases `log_debug : Bytes → Unit` and `free : α → Unit`, uses `xstrdup : Bytes → Bytes` as a value copy and replaces the realloc-and-append sequence with ordered list construction. A generic allocation model can use `xreallocarray : List UInt8 → Nat → Nat → Except FindFault (List (Option UInt8))` with two size arguments, preserving the prefix up to the new size and representing new uninitialized bytes as `none`. If exposed, `strlcat : Bytes → Bytes → Nat → Bytes × Nat` gives the result bytes and length return, and the used zeroing operation of `memset` is covered by `cmd_find_clear_state : Nat → FindState`. Model the successful allocation path for these value operations. The source behaviors on allocation failure, logging and delivery are above. compat/tree.h:618, compat/tree.h:657, compat/tree.h:701, compat/tree.h:728, compat/queue.h:425, cmd-queue.c:839, log.c:126, log.c:157, xmalloc.c:61, xmalloc.c:87, compat/strlcat.c:24, cmd-find.c:200, cmd-find.c:664
