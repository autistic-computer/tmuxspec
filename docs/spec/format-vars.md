# Format variables in tmux 3.8

This contract uses tmux commit `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53`, the pin in `NOTICE.md:7`. In the prose and tables, a bare C filename is a file of the upstream source at that commit. The JSON uses the full worktree-relative path for each source. Examples are derived from the source.

## 1. Construction and context

A format tree is a mutable context plus a bytewise-keyed red-black tree of extra entries. Its object slots are the **format client** `c`, session `s`, winlink `wl`, window `w`, pane `wp`, and paste buffer `pb`. It also holds a type, a command queue item, a separate **creation client** `client`, flags, tag and a copied mouse event. Entry variants use a string, a time in seconds or a lazy callback. A winlink is identified by the session and the link index, independently of window identity. `format.c:153`, `format.c:172`, `format.c:215`, `tmux.h:1510`.

| Function | Effect |
| --- | --- |
| `format_create(creator,item,tag,flags)` | Zero-initialize all six object slots and type (UNKNOWN). Initialize empty extra tree, store/ref creator in `client`, store item/tag/flags. With an item, insert its canonical command name if it carries a command, then merge the queue-state formats, and copy the item's mouse event. The creator alone supplies no object defaults. It controls job ownership and legacy layout serialization. NOJOBS disables job expansion, STATUS marks status-related jobs, FORCE requests restart, VERBOSE enables command diagnostics, and tag namespaces jobs (NONE or WINDOW/PANE bit plus id are common). `format.c:394`, `format.c:859`, `format.c:4271`, `format.c:4282`, `cmd-queue.c:294`, `tmux.h:2679`, `format.c:6776`, `format.c:281`. |
| `format_create_defaults(item,c,s,wl,wp)` | Create with creator = queue item client, or null without an item. Tag NONE and flags 0, then run defaults on the supplied four arguments. `format.c:6949`. |
| `format_create_from_state(item,c,fs)` | Defaults with `c,fs.s,fs.wl,fs.wp`. `fs.w` and `fs.idx` are ignored. `format.c:6964`. |
| `format_create_from_target(item)` | From-state with item target client and item target find state. The two clients and the find state can differ. Queue dispatch substitutes a client when the item client is null, finds the target client with command-specific `-c` or `-t` flags or the default client search, and resolves targets before exec. A command without an explicit target flag takes its find state from the target client. `format.c:6972`, `cmd-queue.c:159`, `cmd-queue.c:514`, `cmd-queue.c:597`. |
| `format_defaults(ft,c,s,wl,wp)` | Set type using the **original arguments**, testing supplied pane, then link, then session, else UNKNOWN. Fill missing session from `c.session`, missing link from that session's current link, missing pane from that link window's active pane. Apply client, session, link, pane setters in that order for nonnull arguments. Get most recent **automatic** buffer by descending paste order and set it if present. A client/session mismatch is logged and preserved. No backfilling from pane to session or link, or from a link to session. `format.c:6981`, `paste.c:62`, `paste.c:119`. |
| `format_defaults_client / _session` | Client setter sets `c` and supplies its session only if the tree's session slot is empty. Session setter assigns `s`. Neither walks links. `format.c:7038`, `format.c:7045`. |
| `format_defaults_window / _winlink` | Window setter assigns `w` only. Link setter assigns `wl` and supplies `wl.window` only if the tree's `w` is empty. `format.c:7054`, `format.c:7061`. |
| `format_defaults_pane` | Sets `wp`, supplies `wp.window` only if `w` is empty, invokes the format-registration method of the pane mode at the head of the queue if available. Direct invocation changes no type. `format.c:7070`. |
| `format_defaults_paste_buffer` | Only assigns `pb`. `format.c:7085`. |
| `format_single / _from_state / _from_target` | Build corresponding default tree, run plain `format_expand`, free tree. The state and target variants select the same arguments as the create variants. `format.c:6918`, `format.c:6932`, `format.c:6940`. |

Repeated defaults recompute the type from their arguments. Slots for which no setter runs survive, and an already populated window survives link/pane setters. In particular, setting a pane alone via defaults can make pane/window fields available with no session, link or client. An explicit link and explicit pane from different windows remain different: use `wp.window` for pane callbacks that dereference it, `wl.window` for link callbacks that do, and `ft.w` where specified. `format.c:7003`, `format.c:7022`, `format.c:7061`, `format.c:7070`.

### Command call sites

`D(c,s,wl,wp)` means call defaults on the displayed arguments. A dash passes null and still allows the usual fill. Unless indicated otherwise, the creator is the item client `Q`, tag NONE, flags 0, with item extras and mouse event. `T` is target client, and `target` means the resolved item find state. Table entries use plain expansion except where marked. `format.c:4271`, `format.c:6949`.

| Caller | Context |
| --- | --- |
| `display-message` | Explicit target `s,wl,wp`. Use `T` as `c` if nonnull and its session equals target session (including null equality). Otherwise, with a target session choose most recently active attached client of it, or most recently active attached client server-wide if that session's stored attached count is zero. Ties keep first in client queue. With no target session and no matching client, use null. `-v` sets VERBOSE. `-I` without `-j` takes pane input path. `-a` without `-j` enumerates via `format_each`. `-l` uses literal template, otherwise expand with time pass. `-p` affects output, and `-j` parses/reprints expanded JSON. `cmd-display-message.c:61`, `cmd-display-message.c:116`, `cmd-find.c:104`, `cmd-find.c:113`. |
| `list-sessions` | Sorted session rows: `D(Q,row,-,-)`, type SESSION. Filter and template same tree. `cmd-list-sessions.c:65`, `cmd-list-sessions.c:76`. |
| `list-windows` | Per sorted link in target session, or all links with `-a`: `D(Q,link.session,link,-)`, type WINDOW. Shared windows can appear once per link. Filter and template same tree. `cmd-list-windows.c:73`, `cmd-list-windows.c:83`. |
| `list-panes` | Per sorted pane of target link's window, each link of target session with `-s`, or each session and link with `-a`. `D(Q,link.session,link,rowPane)`, type PANE. Outer scans are session tree and link tree order. Filter and template same tree. `cmd-list-panes.c:66`, `cmd-list-panes.c:77`, `cmd-list-panes.c:143`. |
| `list-clients` | Sorted clients with CLIENT_ATTACHED and without CLIENT_UNATTACHEDFLAGS. Skip clients with no session and, with explicit `-t`, clients of other sessions. `D(rowClient,-,-,-)`, type UNKNOWN even with a derived pane. Filter and template same tree. `cmd-list-clients.c:67`, `cmd-list-clients.c:83`, `sort.c:452`. |
| `list-buffers` | Fresh tree for each sorted row, then **only** buffer setter with that row, including named buffers. Other slots empty and type UNKNOWN. Filter and template same tree. `cmd-list-buffers.c:58`, `cmd-list-buffers.c:69`. |
| `list-commands` | One tree `D(-,-,-,-)` with possible default automatic buffer. Reuse it across commands, overwriting three command-catalog fields. Optional argument selects a single resolved command. `cmd-list-commands.c:49`, `cmd-list-commands.c:74`. |
| `list-keys` | One tree `D(T,-,-,-)`, reused across selected bindings. `-P` sets key prefix text, and is unrelated to the printer flag below. `cmd-list-keys.c:56`, `cmd-list-keys.c:206`, `cmd-list-keys.c:234`. |
| `show-options`, `show-window-options`, `show-hooks` | The supplied option/hook name is expanded from target before matching. Each print row uses `format_create_from_target` plus row extras, even for options in a global or ancestor tree. `show-hooks -B` monitor rows do the same with monitor extras. `cmd-show-options.c:90`, `cmd-show-options.c:123`, `cmd-show-options.c:228`, `cmd-show-options.c:305`. |
| `set-option`, `set-window-option`, ordinary `set-hook` | Always expand argument 0 from target before matching its name/key or handling `set-hook -R`. Expand a present value there too if `-F` before scope selection and assignment. Hook `-E` expands its sole event name the same way. Hook `-B` uses its dedicated monitor path. On that path, `-F` expands the supplied hook body from target. `cmd-set-option.c:108`, `cmd-set-option.c:141`, `cmd-set-option.c:185`, `cmd-set-option.c:241`. |
| `if-shell` | First positional string is expanded from target in both modes. `-F` chooses then if the expanded first byte is neither NUL nor ASCII 0, else the else branch if supplied. The chosen branch passes expand=0 to argument preparation. String branches still parse with the saved target and target client. `cmd-if-shell.c:86`, `arguments.c:759`, `arguments.c:771`. |
| `run-shell` | Shell form expands positional 0 from target with numeric extras for subsequent arguments. `-C` prepares command argument with expand=1. It reuses an existing command block or expands a string from target without those numeric extras. The timer invokes the prepared command builder with zero substitution arguments. Expand `-c` cwd in a separate target tree without numeric extras. `cmd-run-shell.c:135`, `cmd-run-shell.c:166`, `cmd-run-shell.c:193`, `arguments.c:771`, `arguments.c:819`. |
| `new-session -P [-F]` | `D(Q,newSession,newSession.curw,-)`, type WINDOW, pane defaults to new current window's active pane. Early attach/existing-session paths may bypass the printer. `cmd-new-session.c:71`, `cmd-new-session.c:122`, `cmd-new-session.c:348`. |
| `new-window -P [-F]` | `D(T,destinationSession,newLink,newLink.window.active)`, usually PANE. The new link may be inactive. The `-S` path that finds an existing window returns before printing. `cmd-new-window.c:55`, `cmd-new-window.c:116`, `cmd-new-window.c:172`. |
| `new-pane -P [-F]` / `split-window -P [-F]` | `D(T,targetSession,targetLink,newPane)`, type PANE even if pane stays inactive. The separate `-T` title expands from the item target. `cmd-split-window.c:39`, `cmd-split-window.c:58`, `cmd-split-window.c:78`, `cmd-split-window.c:264`, `cmd-split-window.c:306`. |
| `break-pane -P [-F]` | `D(T,destinationSession,resultLink,movedPane)`. Single-pane move looks up the destination link after linking/unlinking. Floating-in-place `-W` returns by another path. `cmd-break-pane.c:90`, `cmd-break-pane.c:130`, `cmd-break-pane.c:179`, `cmd-break-pane.c:200`. |
| Parser `%if`, `%elif` and inline forms | Creator and `c` are parse input client. Use its saved find state if valid, else run `cmd_find_from_client` (with null client it uses from-nothing). Pass its `s,wl,wp` to defaults. Pass parse input item, if any, and NOJOBS. Branches apply `format_true` to the result. `cmd-parse.y:197`, `cmd-parse.y:268`, `cmd-parse.y:294`, `cmd-find.c:879`. |
| `choose-tree` / `find-window` | Mode line display/filter contexts are clientless, per session, window link, or pane. Use `D(-,s,-,-)`, `D(-,s,wl,-)`, or `D(-,s,wl,wp)` respectively, with per-object tags for window and pane displays. Key selection uses the same object slots with `line`. `cmd-choose-tree.c:45`, `window-tree.c:291`, `window-tree.c:314`, `window-tree.c:344`, `window-tree.c:402`, `window-tree.c:988`. |
| `choose-buffer`, `choose-client`, `customize-mode` | Buffer rows set the mode's session/link/pane defaults then explicit row buffer. The buffer key tree runs defaults once on all nulls first. Client rows use the selected row client, implicit session/link/pane. Customize rows use the saved valid mode state or recover from its pane, with no client. `window-buffer.c:176`, `window-buffer.c:318`, `window-client.c:250`, `window-client.c:381`, `window-customize.c:1080`. |
| `show-messages` / `wait-for -E -F` | Message log uses one target tree with three rewritten row fields. Event wait uses creator Q, item, NOJOBS and the **bare** event payload copies, with no object defaults. The filter is `-F`. `cmd-show-messages.c:94`, `cmd-wait-for.c:226`. |


| Other explicit command reads | Context |
| --- | --- |
| `attach-session -c` | `D(Q,resolvedSession,resolvedLink,resolvedPane)` after selecting the window/pane, before replacing cwd and attaching. `cmd-attach-session.c:80`, `cmd-attach-session.c:103`. |
| `new-session -n/-s/-c`, `new-window -n` | New-session expands these strings with `D(Q,-,-,-)` before creation. New-window uses `D(Q,destSession,-,-)`. The `-S` search by cleaned name expands that name again. Spawn expands a supplied start-directory with `D(spawnClient,spawnTargetSession,-,-)` when it has an item. `cmd-new-session.c:102`, `cmd-new-session.c:112`, `cmd-new-session.c:177`, `cmd-new-window.c:83`, `spawn.c:290`. |
| `kill-session / kill-window / kill-pane -a -f` | Filter candidate uses `D(-,candidateSession,-,-)`, `D(-,candidateSession,candidateLink,-)`, or `D(-,candidateSession,candidateLink,candidatePane)`, respectively. Creator stays Q. `cmd-kill-session.c:104`, `cmd-kill-window.c:138`, `cmd-kill-pane.c:96`. |
| `pipe-pane` | Shell command uses `D(T,target.s,target.wl,target.wp)` and the time pass, after clearing any existing pipe. `cmd-pipe-pane.c:76`, `cmd-pipe-pane.c:118`. |
| `server-access` | Username argument uses `D(Q,-,-,-)`. `cmd-server-access.c:60`, `cmd-server-access.c:81`. |
| `load-buffer`, `save-buffer`, `source-file -F` | Path uses from-target. Saving a named buffer still gives the usual automatic buffer to the path tree. `cmd-load-buffer.c:108`, `cmd-save-buffer.c:84`, `cmd-save-buffer.c:110`, `cmd-source-file.c:221`. |
| `select-pane -T`, `rename-session`, `rename-window`, `set-environment -F` | Title/name, or the supplied environment value for -F, expands from target. `cmd-select-pane.c:258`, `cmd-rename-session.c:56`, `cmd-rename-window.c:53`, `cmd-set-environment.c:66`. |
| `display-menu`, `display-popup` | Title and popup cwd each expand from target in their own tree. Position helpers use a separate target tree with placement extras. Menu item names/commands use the menu's saved state and client when present, or client defaults. `cmd-display-menu.c:123`, `cmd-display-menu.c:314`, `cmd-display-menu.c:503`, `cmd-display-menu.c:630`, `cmd-display-menu.c:671`, `menu.c:90`, `menu.c:134`. |
| `switch-mode` | Its display format is expanded for each session/window item in clientless corresponding session or link context. `cmd-choose-tree.c:87`, `window-switch.c:131`, `window-switch.c:152`. |

`format_true` for list filters and parser conditionals rejects empty and exactly `0`. `if-shell -F` tests the first byte and also rejects `01`. `format.c:4893`, `cmd-if-shell.c:86`.

`format_each` visits the table first in declaration order, invokes the callbacks directly and skips NULL callback results. It prints even a returned time with epoch second zero. Then it visits extras in key order, evaluating and caching lazy entries. This is the `display-message -a` path: it can show duplicate keys, skips normal option/environment lookup, and has different absence rules from a plain read. `format.c:4342`, `cmd-display-message.c:53`, `cmd-display-message.c:135`.

## 2. Built-in table

Classes are **A** server graph/state and format bookkeeping derived from it, **B** server host, process or build, **C** pane terminal, mode, or program observation, **D** individual client or terminal observation, **E** event/UI/command metadata or fixed mode templates. Attachment aggregates use the server attachment graph (A), while `session_active` reads the context client's own attachment (D). Spawn argv/directory are stored configuration (A). Current process information, exit state and terminal data are observations (C). Layout presentation uses a supplied creator capability and a few pane decoration inputs (see §7). Each row names the exact callback and its definition.

Types name the logical content of the emitted bytes. `bool` gives ASCII 0/1, `int`/`uint` decimal, `id` prefixed decimal, `time` epoch seconds subject to §4, `colour` the canonical colour string, `layout` the wire string, and `bytes` a C string. The C table itself has just STRING and TIME. For each listed requirement, a missing object gives **absent** (NULL) unless the rule explicitly describes optional input. `client` in the needs column is the format client `ft.c`. `screen` is `ft.wp`'s current screen, and `startedTTY` means TTY_STARTED. `hitPane` comes from event resolution. Extra prerequisites and present-empty results are in the rule column. Plain expansion writes zero bytes for absent, but absence and a present empty value stay distinct in lookup. `format.c:3569`, `format.c:4610`, `format.c:6526`, `format.c:6590`.

| Name | Class | Type | Needs | Callback, result and source |
| --- | --- | --- | --- | --- |
| `active_window_index` | A | uint | session | `format_cb_active_window_index`. Index of s.curw, printed unsigned. `format.c:3086`. |
| `alternate_on` | C | bool | pane | `format_cb_alternate_on`. Whether base.saved_grid is present. `format.c:1453`. |
| `alternate_saved_x` | C | uint | pane | `format_cb_alternate_saved_x`. Base screen's saved cursor column, even when no alternate grid is saved. `format.c:1465`. |
| `alternate_saved_y` | C | uint | pane | `format_cb_alternate_saved_y`. Base screen's saved cursor row, even when no alternate grid is saved. `format.c:1474`. |
| `bracket_paste_flag` | C | bool | pane,screen | `format_cb_bracket_paste_flag`. Current pane screen's MODE_BRACKETPASTE bit. `format.c:1483`. |
| `buffer_created` | A | time | pasteBuffer | `format_cb_buffer_created`. pb.created, in epoch seconds. `format.c:3454`. |
| `buffer_full` | A | bytes | pasteBuffer | `format_cb_buffer_full`. First min(pb.size, first NUL position) bytes of pb.data. Absent if data pointer is null. `format.c:1513`. |
| `buffer_mode_format` | E | bytes | — | `format_cb_buffer_mode_format`. Literal template `#{t/p:buffer_created}: #{buffer_sample}` (`window-buffer.c:43`). `format.c:3529`. |
| `buffer_name` | A | bytes | pasteBuffer | `format_cb_buffer_name`. pb.name. `format.c:1495`. |
| `buffer_sample` | A | bytes | pasteBuffer | `format_cb_buffer_sample`. Escape first min(pb.size,200) bytes with utf8_strvis and VIS_OCTAL/VIS_CSTYLE/VIS_TAB/VIS_NL. If size or escaped length exceeds 200, write three dots and NUL at byte offset 200. See paste sample rule below. `format.c:1504`. |
| `buffer_size` | A | uint | pasteBuffer | `format_cb_buffer_size`. pb.size in bytes, including any embedded NULs. `format.c:1528`. |
| `client_activity` | D | time | client | `format_cb_client_activity`. c.activity_time. `format.c:3468`. |
| `client_cell_height` | D | uint | client,startedTTY | `format_cb_client_cell_height`. c.tty.ypixel. `format.c:1541`. |
| `client_cell_width` | D | uint | client,startedTTY | `format_cb_client_cell_width`. c.tty.xpixel. `format.c:1550`. |
| `client_colours` | D | uint | client,startedTTY | `format_cb_client_colours`. 16777216 for TERM_RGBCOLOURS, else 256 for TERM_256COLOURS, else 2/8/16 for terminfo COLORS <8/<16/otherwise. `format.c:1559`. |
| `client_control_mode` | D | bool | client | `format_cb_client_control_mode`. CLIENT_CONTROL bit. `format.c:1586`. |
| `client_created` | D | time | client | `format_cb_client_created`. c.creation_time. `format.c:3477`. |
| `client_discarded` | D | uint | client | `format_cb_client_discarded`. c.discarded byte counter. `format.c:1598`. |
| `client_flags` | D | bytes | client | `format_cb_client_flags`. Comma-joined names in order attached, focused, control-mode, ignore-size, no-detach-on-destroy, no-output, wait-exit, new-layouts, pause-after=N (pause_age/1000), read-only, suspended, UTF-8 for their set bits. `server-client.c:3163`. `format.c:1607`. |
| `client_height` | D | uint | client,startedTTY | `format_cb_client_height`. c.tty.sy. `format.c:1616`. |
| `client_key_table` | D | bytes | client | `format_cb_client_key_table`. Name of c.keytable. `format.c:1625`. |
| `client_last_session` | D | bytes | client,liveLastSession | `format_cb_client_last_session`. Name of c.last_session if still alive. `format.c:1634`. |
| `client_mode_format` | E | bytes | — | `format_cb_client_mode_format`. Literal template `#[fg=themelightgrey]#{t/p:client_activity}: session #[default]#{session_name}` (`window-client.c:41`). `format.c:3536`. |
| `client_name` | D | bytes | client,clientName | `format_cb_client_name`. c.name if nonnull. `format.c:1645`. |
| `client_pid` | D | int | client | `format_cb_client_pid`. c.pid printed as long. `format.c:1654`. |
| `client_prefix` | D | bool | client | `format_cb_client_prefix`. c.keytable.name differs from server_client_get_key_table(c), the session key-table option if nonempty, otherwise root. `format.c:1663`. |
| `client_readonly` | D | bool | client | `format_cb_client_readonly`. CLIENT_READONLY bit. `format.c:1678`. |
| `client_session` | D | bytes | client,clientSession | `format_cb_client_session`. Name of c.session. `format.c:1690`. |
| `client_termfeatures` | D | bytes | client | `format_cb_client_termfeatures`. Comma-joined tty feature names for c.term_features in tty-features table order. `format.c:1699`. |
| `client_termname` | D | bytes | client,terminalName | `format_cb_client_termname`. c.term_name if nonnull. `format.c:1708`. |
| `client_termtype` | D | bytes | client | `format_cb_client_termtype`. c.term_type or present empty bytes. `format.c:1717`. |
| `client_theme` | D | bytes | client | `format_cb_client_theme`. dark or light for the corresponding enum, absent for unknown. `format.c:1801`. |
| `client_tty` | D | bytes | client,clientTTYName | `format_cb_client_tty`. c.ttyname if nonnull. `format.c:1729`. |
| `client_uid` | D | int | client,peerUID | `format_cb_client_uid`. Peer UID printed as long, absent if proc_get_peer_uid returns (uid_t)-1. `format.c:1738`. |
| `client_user` | D | bytes | client | `format_cb_client_user`. Cached c.user or cache and return the passwd name of the peer UID. Absent for invalid UID or failed lookup. `format.c:1752`. |
| `client_utf8` | D | bool | client | `format_cb_client_utf8`. CLIENT_UTF8 bit. `format.c:1771`. |
| `client_width` | D | uint | client | `format_cb_client_width`. c.tty.sx even with tty unstarted. `format.c:1783`. |
| `client_written` | D | uint | client | `format_cb_client_written`. c.written byte counter. `format.c:1792`. |
| `config_files` | E | bytes | — | `format_cb_config_files`. Comma-joined startup config path array cfg_files in order (default expanded paths, or explicit -f paths after first -f clears defaults), empty if none. `tmux.c:423`, `tmux.c:442`. `format.c:1818`. |
| `cursor_blinking` | C | bool | pane,screen | `format_cb_cursor_blinking`. Current screen MODE_CURSOR_BLINKING. `format.c:1899`. |
| `cursor_character` | C | bytes | pane | `format_cb_cursor_character`. Bytes of the cell at base cursor in the base grid, absent for padding. `format.c:1279`. |
| `cursor_colour` | C | bytes | pane,screen | `format_cb_cursor_colour`. colour_tostring(current screen ccolour unless -1, else current screen default_ccolour). `format.c:1296`. |
| `cursor_flag` | C | bool | pane | `format_cb_cursor_flag`. Base screen MODE_CURSOR. `format.c:1838`. |
| `cursor_shape` | C | bytes | pane,screen | `format_cb_cursor_shape`. Current screen cstyle as block, underline, bar, or default. `format.c:1850`. |
| `cursor_very_visible` | C | bool | pane,screen | `format_cb_cursor_very_visible`. Current screen MODE_CURSOR_VERY_VISIBLE. `format.c:1869`. |
| `cursor_x` | C | uint | pane | `format_cb_cursor_x`. base.cx. `format.c:1881`. |
| `cursor_y` | C | uint | pane | `format_cb_cursor_y`. base.cy. `format.c:1890`. |
| `history_added` | C | uint | pane | `format_cb_history_added`. Base grid scroll_added. `format.c:1911`. |
| `history_all_bytes` | C | bytes | pane | `format_cb_history_all_bytes`. Comma-separated counts and allocation bytes for lines, cells and extended cells across history plus visible grid. `format.c:1024`. |
| `history_bytes` | C | uint | pane | `format_cb_history_bytes`. Sum of allocated line, cell and extended cell bytes across history plus visible base grid. `format.c:998`. |
| `history_collected` | C | uint | pane | `format_cb_history_collected`. Base grid scroll_collected. `format.c:1920`. |
| `history_generation` | C | uint | pane | `format_cb_history_generation`. Base grid scroll_generation. `format.c:1931`. |
| `history_limit` | C | uint | pane | `format_cb_history_limit`. Base grid hlimit. `format.c:1942`. |
| `history_size` | C | uint | pane | `format_cb_history_size`. Base grid hsize. `format.c:1951`. |
| `host` | B | bytes | — | `format_cb_host`. gethostname() or empty on error. `format.c:537`. |
| `host_short` | B | bytes | — | `format_cb_host_short`. gethostname() before first dot, or empty on error. `format.c:548`. |
| `insert_flag` | C | bool | pane | `format_cb_insert_flag`. Base MODE_INSERT. `format.c:1960`. |
| `keypad_cursor_flag` | C | bool | pane | `format_cb_keypad_cursor_flag`. Base MODE_KCURSOR. `format.c:1972`. |
| `keypad_flag` | C | bool | pane | `format_cb_keypad_flag`. Base MODE_KKEYPAD. `format.c:1984`. |
| `last_window_index` | A | uint | session | `format_cb_last_window_index`. Maximum index among s's winlinks. `format.c:3095`. |
| `mouse_all_flag` | C | bool | pane | `format_cb_mouse_all_flag`. Base MODE_MOUSE_ALL. `format.c:1996`. |
| `mouse_any_flag` | C | bool | pane | `format_cb_mouse_any_flag`. Any base ALL_MOUSE_MODES bit. `format.c:2008`. |
| `mouse_button_flag` | C | bool | pane | `format_cb_mouse_button_flag`. Base MODE_MOUSE_BUTTON. `format.c:2020`. |
| `mouse_hyperlink` | C | bytes | mouseEvent,hitPane | `format_cb_mouse_hyperlink`. Valid event with pane-relative coordinates: copy/view-mode hyperlink if supported mode, otherwise base-grid hyperlink URI with history offset when mode queue empty. Absent on failure. `format.c:1335`. |
| `mouse_line` | C | bytes | mouseEvent,hitPane | `format_cb_mouse_line`. Valid event with pane-relative coordinates: copy/view-mode line if supported mode, otherwise base-grid line at hsize+y when mode queue empty. Absent on failure. `format.c:1360`. |
| `mouse_pane` | E | id | mouseEvent,hitPane | `format_cb_mouse_pane`. % plus id of the pane resolved from a valid event, absent if unresolved. `format.c:2032`. |
| `mouse_sgr_flag` | C | bool | pane | `format_cb_mouse_sgr_flag`. Base MODE_MOUSE_SGR. `format.c:2047`. |
| `mouse_standard_flag` | C | bool | pane | `format_cb_mouse_standard_flag`. Base MODE_MOUSE_STANDARD. `format.c:2059`. |
| `mouse_status_line` | D | uint | mouseEvent,client,startedTTY | `format_cb_mouse_status_line`. Valid event on status: m.y for top (m.y < statuslines) or m.y-statusat for positive bottom offset (m.y >= statusat). Otherwise absent. `format.c:1385`. |
| `mouse_status_range` | D | bytes | mouseEvent,client,startedTTY | `format_cb_mouse_status_range`. Range drawn at event status coordinates: left/right/pane/window/session/control or user range string. Absent off status, for no range or NONE. `format.c:1408`. |
| `mouse_utf8_flag` | C | bool | pane | `format_cb_mouse_utf8_flag`. Base MODE_MOUSE_UTF8. `format.c:2071`. |
| `mouse_word` | C | bytes | mouseEvent,hitPane | `format_cb_mouse_word`. Valid event with pane-relative coordinates: copy/view-mode word if supported mode, otherwise base-grid word at x,hsize+y when mode queue empty. Absent on failure. `format.c:1310`. |
| `mouse_x` | E | uint | mouseEvent | `format_cb_mouse_x`. Valid event: pane-relative x if resolvable, else event x on status with a started format client tty, otherwise absent. `format.c:2083`. |
| `mouse_y` | E | uint | mouseEvent | `format_cb_mouse_y`. Valid event: pane-relative y if resolvable, else status-relative y with a started format client tty, otherwise absent. `format.c:2104`. |
| `next_session_id` | A | id | server | `format_cb_next_session_id`. Dollar sign followed by the server's next_session_id counter, even when there are no sessions. `format.c:2125`. |
| `origin_flag` | C | bool | pane | `format_cb_origin_flag`. Base MODE_ORIGIN. `format.c:2132`. |
| `pane_active` | A | bool | pane | `format_cb_pane_active`. wp is the active pane of wp.window. `format.c:2210`. |
| `pane_at_bottom` | A | bool | pane | `format_cb_pane_at_bottom`. wp.yoff + wp.sy equals wp.window.sy minus 1 for effective bottom pane status, otherwise wp.window.sy. `format.c:1257`. |
| `pane_at_left` | A | bool | pane | `format_cb_pane_at_left`. wp.xoff equals zero. `format.c:2222`. |
| `pane_at_right` | A | bool | pane | `format_cb_pane_at_right`. wp.xoff + wp.sx equals wp.window.sx. `format.c:2234`. |
| `pane_at_top` | A | bool | pane | `format_cb_pane_at_top`. wp.yoff equals 1 for effective top pane status, otherwise zero. `format.c:1237`. |
| `pane_bg` | C | colour | pane | `format_cb_pane_bg`. Canonical background from cached active style if pane active and active bg differs from 8, else cached normal style bg. Styles refresh on PANE_STYLECHANGED from palette and window styles. `tty.c:3140`, `tty.c:3164`. `format.c:1132`. |
| `pane_bottom` | A | int | pane | `format_cb_pane_bottom`. wp.yoff + wp.sy - 1, signed inclusive edge. `format.c:2246`. |
| `pane_command_duration` | C | uint | pane | `format_cb_pane_command_duration`. Absent if start is zero, else max(start, running ? time(NULL) : end) minus start, seconds. `format.c:2400`. |
| `pane_command_end_time` | C | time | pane | `format_cb_pane_command_end_time`. Nonzero wp.cmd_end_time. `format.c:2374`. |
| `pane_command_running` | C | bool | pane | `format_cb_pane_command_running`. PANE_CMDRUNNING bit. `format.c:2389`. |
| `pane_command_start_time` | C | time | pane | `format_cb_pane_command_start_time`. Nonzero wp.cmd_start_time. `format.c:2359`. |
| `pane_command_status` | C | int | pane | `format_cb_pane_command_status`. wp.cmd_status, absent for -1. `format.c:2418`. |
| `pane_current_command` | C | bytes | pane,configuredShell | `format_cb_current_command`. First nonempty of OS foreground name, escaped spawn argv, pane shell (a null shell skips lookup). Apply window-name parsing and cleaning, including leading quote/exec/space/dash removal, first-quote/space cut and absolute-path basename. `names.c:142`. `format.c:958`. |
| `pane_current_path` | C | bytes | pane | `format_cb_current_path`. osdep_get_cwd(wp.fd), absent on failure. `format.c:982`. |
| `pane_dead` | C | bool | pane | `format_cb_pane_dead`. wp.fd == -1 and PANE_STATUSREADY. `format.c:2257`. |
| `pane_dead_signal` | C | bytes | pane | `format_cb_pane_dead_signal`. For PANE_STATUSREADY and WIFSIGNALED, WTERMSIG as sys_signame when available/in range, decimal otherwise. Absent without both predicates. `tmux.c:328`. `format.c:2271`. |
| `pane_dead_status` | C | int | pane | `format_cb_pane_dead_status`. WEXITSTATUS if PANE_STATUSREADY and WIFEXITED, otherwise absent. `format.c:2288`. |
| `pane_dead_time` | C | time | pane | `format_cb_pane_dead_time`. wp.dead_time only when PANE_STATUSDRAWN. `format.c:2302`. |
| `pane_fg` | C | colour | pane | `format_cb_pane_fg`. Canonical foreground from cached active style if pane active and active fg differs from 8, else cached normal style fg. Styles refresh on PANE_STYLECHANGED from palette and window styles. `tty.c:3140`, `tty.c:3164`. `format.c:1081`. |
| `pane_flags` | A | bytes | pane | `format_cb_pane_flags`. Concatenate in order * if active, - if head of last_panes, Z if PANE_ZOOMED, F if currently floating, A if PANE_FLOATOVERZOOM, O if modal. `format.c:1095`. |
| `pane_floating_flag` | A | bool | pane | `format_cb_pane_floating_flag`. wp has a live layout_cell and its LAYOUT_CELL_FLOATING bit is set. `format.c:1104`. |
| `pane_format` | A | bool | formatType | `format_cb_pane_format`. Original format_defaults type equals PANE. `format.c:2429`. |
| `pane_height` | A | uint | pane | `format_cb_pane_height`. wp.sy, live post-decoration content height. `format.c:2438`. |
| `pane_id` | A | id | pane | `format_cb_pane_id`. Percent sign followed by wp.id. `format.c:2447`. |
| `pane_in_mode` | C | uint | pane | `format_cb_pane_in_mode`. Count all entries in pane mode queue. `format.c:1219`. |
| `pane_index` | A | uint | pane | `format_cb_pane_index`. Effective pane-base-index of wp.window plus zero-based position of wp in its window's pane queue, including floats. Absent if not in queue. `format.c:2456`. |
| `pane_input_off` | A | bool | pane | `format_cb_pane_input_off`. PANE_INPUTOFF bit of wp.flags. `format.c:2467`. |
| `pane_key_mode` | C | bytes | pane,screen | `format_cb_pane_key_mode`. Current screen EXTENDED_KEY_MODES mask gives Ext 1 for MODE_KEYS_EXTENDED, Ext 2 for MODE_KEYS_EXTENDED_2, VT10x otherwise. `format.c:2491`. |
| `pane_last` | A | bool | pane | `format_cb_pane_last`. wp is head of wp.window.last_panes. `format.c:2508`. |
| `pane_last_output_time` | C | time | pane | `format_cb_pane_last_output_time`. Nonzero wp.last_output_time. `format.c:2316`. |
| `pane_last_prompt_time` | C | time | pane | `format_cb_pane_last_prompt_time`. Nonzero wp.last_prompt_time. `format.c:2344`. |
| `pane_left` | A | int | pane | `format_cb_pane_left`. wp.xoff. `format.c:2520`. |
| `pane_marked` | A | bool | pane,server | `format_cb_pane_marked`. Marked target is valid and its pane is wp. `format.c:2529`. |
| `pane_marked_set` | A | bool | pane,server | `format_cb_pane_marked_set`. Marked target is valid, regardless of whether wp is marked. `format.c:2541`. |
| `pane_modal_flag` | A | bool | pane | `format_cb_pane_modal_flag`. wp is wp.window.modal. `format.c:1118`. |
| `pane_mode` | C | bytes | pane | `format_cb_pane_mode`. Mode name at head of wp.modes, absent for empty queue. `format.c:2553`. |
| `pane_output_generation` | C | uint | pane | `format_cb_pane_output_generation`. wp.output_generation. `format.c:2331`. |
| `pane_path` | C | bytes | pane | `format_cb_pane_path`. base.path or present empty bytes if null. `format.c:2568`. |
| `pane_pb_progress` | C | int | pane | `format_cb_pane_pb_progress`. base.progress_bar.progress. `format.c:2612`. |
| `pane_pb_state` | C | bytes | pane | `format_cb_pane_pb_state`. base progress bar state: hidden, normal, error, indeterminate, paused (absent for no matching enum). `format.c:2623`. |
| `pane_pid` | C | int | pane | `format_cb_pane_pid`. wp.pid if wp.fd != -1, otherwise absent. `format.c:2580`. |
| `pane_pipe` | A | bool | pane | `format_cb_pane_pipe`. wp.pipe_fd != -1, i.e. tmux has an open pipe for wp. `format.c:2589`. |
| `pane_pipe_pid` | C | int | pane | `format_cb_pane_pipe_pid`. wp.pipe_pid if wp.pipe_fd != -1, otherwise absent. `format.c:2601`. |
| `pane_private_modes` | C | bytes | pane | `format_cb_pane_private_modes`. Comma-joined base mode numbers in table order 1,6,7,12,25,1000,1002,1003,1004,1005,1006,2004,2026,2031, with 12 requiring both blinking and explicitly set bits. `format.c:2156`. |
| `pane_right` | A | int | pane | `format_cb_pane_right`. wp.xoff + wp.sx - 1, signed inclusive edge. `format.c:2644`. |
| `pane_search_string` | C | bytes | pane | `format_cb_pane_search_string`. wp.searchstr or present empty bytes if null. `format.c:2655`. |
| `pane_start_command` | A | bytes | pane | `format_cb_start_command`. Map command parser args_escape over stored spawn argv and join with one ASCII space. Empty for no arguments. `format.c:901`. |
| `pane_start_command_list` | A | bytes | pane | `format_cb_start_command_list`. Single-quote each stored argv element, encoding an embedded single quote as the four bytes quote, backslash, quote, quote. Join with ASCII space. Empty for no arguments. `format.c:913`. |
| `pane_start_path` | A | bytes | pane | `format_cb_start_path`. wp.cwd, the stored spawn directory, or present empty bytes if null. `format.c:944`. |
| `pane_synchronized` | A | bool | pane | `format_cb_pane_synchronized`. Effective synchronize-panes number from wp.options is nonzero. `format.c:2667`. |
| `pane_tabs` | C | bytes | pane | `format_cb_pane_tabs`. Comma-joined set tab-stop indices in [0,base.grid.sx), absent when none. `format.c:1051`. |
| `pane_title` | C | bytes | pane | `format_cb_pane_title`. base.title. `format.c:2679`. |
| `pane_top` | A | int | pane | `format_cb_pane_top`. wp.yoff. `format.c:2688`. |
| `pane_tty` | C | bytes | pane | `format_cb_pane_tty`. wp.tty stored PTY name. `format.c:2697`. |
| `pane_unseen_changes` | C | bool | pane | `format_cb_pane_unseen_changes`. PANE_UNSEENCHANGES bit. `format.c:2479`. |
| `pane_unzoomed_height` | A | uint | pane,layoutCell | `format_cb_pane_unzoomed_height`. Select saved cell else live and saved root else live. Start with cell.sy. Subtract 1 only for a nonfloating cell, root present, horizontal border predicate true and cell.sy > 1. Use window status for saved nonfloating cell, effective pane status otherwise. `format.c:2706`. |
| `pane_unzoomed_width` | A | uint | pane,layoutCell | `format_cb_pane_unzoomed_width`. Select saved cell else live. Start with cell.sx. For saved cell reserve iff base isn't alternate and window scrollbar state is ALWAYS. For live cell use live reserve predicate. If reserving, max(1, cell.sx - max(1,style.width) - max(0,style.pad)). `format.c:2744`. |
| `pane_width` | A | uint | pane | `format_cb_pane_width`. wp.sx, live post-decoration content width. `format.c:2782`. |
| `pane_x` | A | int | pane | `format_cb_pane_x`. wp.xoff. `format.c:2791`. |
| `pane_y` | A | int | pane | `format_cb_pane_y`. wp.yoff. `format.c:2800`. |
| `pane_z` | A | uint | pane | `format_cb_pane_z`. Number of currently floating entries before wp in wp.window.z_index plus 1 if wp is currently nonfloating. Absent if wp missing from z-index queue. `format.c:2809`. |
| `pane_zoomed_flag` | A | bool | pane | `format_cb_pane_zoomed_flag`. PANE_ZOOMED bit, distinct from window zoom bit. `format.c:2820`. |
| `pid` | B | int | — | `format_cb_pid`. Server process getpid() printed as long. `format.c:561`. |
| `scroll_region_lower` | C | uint | pane | `format_cb_scroll_region_lower`. base.rlower. `format.c:2834`. |
| `scroll_region_upper` | C | uint | pane | `format_cb_scroll_region_upper`. base.rupper. `format.c:2843`. |
| `server_sessions` | A | uint | server | `format_cb_server_sessions`. Number of entries in server sessions tree. `format.c:2852`. |
| `session_active` | D | bool | session,client | `format_cb_session_active`. c.session == s, with detached client producing 0. `format.c:2864`. |
| `session_activity` | A | time | session | `format_cb_session_activity`. s.activity_time.tv_sec. `format.c:3486`. |
| `session_activity_flag` | A | bool | session | `format_cb_session_activity_flag`. Any winlink in s has WINLINK_ACTIVITY. `format.c:2876`. |
| `session_alert` | A | bytes | session | `format_cb_session_alert`. Visit s's links in ascending index. Per link visit activity #, bell !, silence ~ in that order. Append each symbol once, on its first occurrence across all visited links. `format.c:602`. |
| `session_alerts` | A | bytes | session | `format_cb_session_alerts`. For each ascending-index link with any alert, append unsigned index followed by its # ! ~ bits in that order without spaces. Join with commas, truncate to 1023 bytes. `format.c:634`. |
| `session_attached` | A | uint | session | `format_cb_session_attached`. s.attached stored count. `format.c:2924`. |
| `session_attached_list` | A | bytes | session,server | `format_cb_session_attached_list`. Names of clients whose session is s, in server client queue order, joined with commas. Absent if generated byte length is zero. `format.c:571`. |
| `session_bell_flag` | A | bool | session | `format_cb_session_bell_flag`. Any winlink in s has WINLINK_BELL. `format.c:2892`. |
| `session_created` | A | time | session | `format_cb_session_created`. s.creation_time.tv_sec. `format.c:3495`. |
| `session_format` | A | bool | formatType | `format_cb_session_format`. Original format_defaults type equals SESSION. `format.c:2933`. |
| `session_group` | A | bytes | session,server | `format_cb_session_group`. Name of group containing s, absent if ungrouped. `format.c:2942`. |
| `session_group_attached` | A | uint | session,server | `format_cb_session_group_attached`. Sum of attached counts in s's group, absent if ungrouped. `format.c:2953`. |
| `session_group_attached_list` | A | bytes | session,server | `format_cb_session_group_attached_list`. Client names in server client queue order whose session is a member of s's group. Join by commas, absent if ungrouped or generated length zero. `format.c:1179`. |
| `session_group_list` | A | bytes | session,server | `format_cb_session_group_list`. Group member names in the group's queue order, joined by commas. Absent if ungrouped or generated length zero. `format.c:1146`. |
| `session_group_many_attached` | A | bool | session,server | `format_cb_session_group_many_attached`. Sum of group members' attached counts > 1, absent if ungrouped. `format.c:2964`. |
| `session_group_size` | A | uint | session,server | `format_cb_session_group_size`. Count of member queue of s's group, absent if ungrouped. `format.c:2978`. |
| `session_grouped` | A | bool | session,server | `format_cb_session_grouped`. A group containing s exists. `format.c:2989`. |
| `session_id` | A | id | session | `format_cb_session_id`. Dollar sign followed by s.id. `format.c:3001`. |
| `session_last_attached` | A | time | session | `format_cb_session_last_attached`. s.last_attached_time.tv_sec. `format.c:3504`. |
| `session_many_attached` | A | bool | session | `format_cb_session_many_attached`. s.attached > 1. `format.c:3010`. |
| `session_marked` | A | bool | session,server | `format_cb_session_marked`. Marked target is valid and its session is s. `format.c:3022`. |
| `session_name` | A | bytes | session | `format_cb_session_name`. s.name. `format.c:3034`. |
| `session_path` | A | bytes | session | `format_cb_session_path`. s.cwd. `format.c:3043`. |
| `session_silence_flag` | A | bool | session | `format_cb_session_silence_flag`. Any winlink in s has WINLINK_SILENCE. `format.c:2908`. |
| `session_stack` | A | bytes | session | `format_cb_session_stack`. Unsigned curw index followed by each unsigned index in s.lastw queue order, comma separated, truncated to 1023 bytes. `format.c:664`. |
| `session_windows` | A | uint | session | `format_cb_session_windows`. Count of s's link entries. `format.c:3052`. |
| `sixel_support` | B | bool | — | `format_cb_sixel_support`. 1 if compiled with ENABLE_SIXEL, else 0. `format.c:3075`. |
| `socket_path` | B | bytes | — | `format_cb_socket_path`. Server global socket_path. `format.c:3061`. |
| `start_time` | B | time | — | `format_cb_start_time`. Server global start_time.tv_sec. `format.c:3513`. |
| `synchronized_output_flag` | C | bool | pane | `format_cb_synchronized_output_flag`. Base MODE_SYNC. `format.c:2144`. |
| `tree_mode_format` | E | bytes | — | `format_cb_tree_mode_format`. Literal template `#{?pane_format,#{?pane_marked,#[fg=thememagenta],}#{?pane_floating_flag,#[underscore],}#{pane_current_command}#[fg=themelightgrey]#{pane_flags}#{?#{&&:#{pane_title},#{!=:#{pane_title},#{host_short}}},: "#{pane_title}",},window_format,#{?window_marked_flag,#[fg=thememagenta],}#{window_name}#[fg=themelightgrey]#{window_flags}#{?#{&&:#{==:#{window_panes},1},#{&&:#{pane_title},#{!=:#{pane_title},#{host_short}}}},: "#{pane_title}",},#[fg=themelightgrey]#{session_windows} windows#{?session_grouped, (group #{session_group}: #{session_group_list}),}#{?session_attached, (attached),}}` (`window-tree.c:40`). `format.c:3543`. |
| `uid` | B | int | — | `format_cb_uid`. Server process getuid() printed as long. `format.c:3550`. |
| `user` | B | bytes | — | `format_cb_user`. Cached getpwuid(getuid()).pw_name, absent on failed lookup, which can be retried. `format.c:3557`. |
| `version` | B | bytes | — | `format_cb_version`. The build’s TMUX_VERSION string. `tmux.c:387`. `format.c:3068`. |
| `window_active` | A | bool | winlink | `format_cb_window_active`. wl is wl.session.curw. `format.c:3108`. |
| `window_active_clients` | A | uint | winlink,server | `format_cb_window_active_clients`. Count clients with a session whose current link's window equals wl.window. `format.c:795`. |
| `window_active_clients_list` | A | bytes | winlink,server | `format_cb_window_active_clients_list`. Names of clients with a session whose current link's window equals wl.window, in client queue order, commas. Absent if generated length zero. `format.c:822`. |
| `window_active_sessions` | A | uint | winlink | `format_cb_window_active_sessions`. Count links in wl.window.winlinks for which link.session.curw equals that link. `format.c:741`. |
| `window_active_sessions_list` | A | bytes | winlink | `format_cb_window_active_sessions_list`. Session names from links in wl.window.winlinks that are current in their own session, in window reverse-link queue order, commas. Absent if generated length zero. `format.c:763`. |
| `window_activity` | A | time | window | `format_cb_window_activity`. w.activity_time.tv_sec. `format.c:3520`. |
| `window_activity_flag` | A | bool | winlink | `format_cb_window_activity_flag`. WINLINK_ACTIVITY bit of wl.flags. `format.c:3120`. |
| `window_bell_flag` | A | bool | winlink | `format_cb_window_bell_flag`. WINLINK_BELL bit of wl.flags. `format.c:3132`. |
| `window_bigger` | D | bool | client | `format_cb_window_bigger`. tty_window_offset(c.tty) returned true, using client's displayed window. `format.c:3144`. |
| `window_cell_height` | A | uint | window | `format_cb_window_cell_height`. w.ypixel, stored cell height in pixels. `format.c:3158`. |
| `window_cell_width` | A | uint | window | `format_cb_window_cell_width`. w.xpixel, stored cell width in pixels. `format.c:3167`. |
| `window_end_flag` | A | bool | winlink | `format_cb_window_end_flag`. wl is maximum-index link of wl.session. `format.c:3176`. |
| `window_flags` | A | bytes | winlink,server | `format_cb_window_flags`. Concatenate ## for activity, ! for bell, ~ for silence, * for current link, - for head of last-window queue, M for valid marked link, O for modal pane, Z for window zoom, in that order. `format.c:3188`. |
| `window_format` | A | bool | formatType | `format_cb_window_format`. Original format_defaults type equals WINDOW. `format.c:3197`. |
| `window_height` | A | uint | window | `format_cb_window_height`. w.sy. `format.c:3206`. |
| `window_id` | A | id | window | `format_cb_window_id`. At sign followed by w.id. `format.c:3228`. |
| `window_index` | A | int | winlink | `format_cb_window_index`. wl.idx. `format.c:3237`. |
| `window_last_flag` | A | bool | winlink | `format_cb_window_last_flag`. wl is head of wl.session.lastw. `format.c:3246`. |
| `window_layout` | A | layout | window | `format_cb_window_layout`. Serialize saved layout root if present, otherwise live root. Use legacy V1 only for a creation client in control mode without CLIENT_CONTROL_NEWLAYOUTS, otherwise compact V2 JSON. See layout rule. `format.c:859`. |
| `window_linked` | A | bool | winlink,server | `format_cb_window_linked`. At least two links anywhere refer to wl.window, including multiple links in the same session. `format.c:3258`. |
| `window_linked_sessions` | A | uint | winlink,server | `format_cb_window_linked_sessions`. Count one per group whose first member has a link to wl.window, plus one per ungrouped session with such a link. `format.c:3281`. |
| `window_linked_sessions_list` | A | bytes | winlink | `format_cb_window_linked_sessions_list`. Session names of all wl.window.winlinks in reverse-link queue order, commas, duplicates kept. Absent if generated length zero. `format.c:711`. |
| `window_manual_height` | A | uint | window | `format_cb_window_manual_height`. w.manual_sy if effective window-size is manual, otherwise present empty bytes. `format.c:3215`. |
| `window_manual_width` | A | uint | window | `format_cb_window_manual_width`. w.manual_sx if effective window-size is manual, otherwise present empty bytes. `format.c:3417`. |
| `window_marked_flag` | A | bool | winlink,server | `format_cb_window_marked_flag`. Marked target is valid and its winlink is wl. `format.c:3308`. |
| `window_modal_pane` | A | id | window,modalPane | `format_cb_window_modal_pane`. Percent sign followed by w.modal.id. `format.c:3320`. |
| `window_name` | A | bytes | window | `format_cb_window_name`. w.name. `format.c:3329`. |
| `window_offset_x` | D | uint | client | `format_cb_window_offset_x`. tty_window_offset(c.tty).ox if helper true, otherwise absent. `format.c:3338`. |
| `window_offset_y` | D | uint | client | `format_cb_window_offset_y`. tty_window_offset(c.tty).oy if helper true, otherwise absent. `format.c:3352`. |
| `window_panes` | A | uint | window | `format_cb_window_panes`. Number of panes in w.panes, including floats and hidden panes. `format.c:3366`. |
| `window_raw_flags` | A | bytes | winlink,server | `format_cb_window_raw_flags`. Same as window_flags with exactly one # for activity. `format.c:3375`. |
| `window_silence_flag` | A | bool | winlink | `format_cb_window_silence_flag`. WINLINK_SILENCE bit of wl.flags. `format.c:3384`. |
| `window_stack_index` | A | uint | winlink | `format_cb_window_stack_index`. One-based position of wl in wl.session.lastw, else 0. `format.c:686`. |
| `window_start_flag` | A | bool | winlink | `format_cb_window_start_flag`. wl is minimum-index link of wl.session. `format.c:3396`. |
| `window_visible_layout` | A | layout | window | `format_cb_window_visible_layout`. Serialize only live layout root. Use legacy V1 only for a creation client in control mode without CLIENT_CONTROL_NEWLAYOUTS, otherwise compact V2 JSON. See layout rule. `format.c:883`. |
| `window_width` | A | uint | window | `format_cb_window_width`. w.sx. `format.c:3408`. |
| `window_zoomed_flag` | A | bool | window | `format_cb_window_zoomed_flag`. WINDOW_ZOOMED bit of w.flags. `format.c:3430`. |
| `wrap_flag` | C | bool | pane | `format_cb_wrap_flag`. Base MODE_WRAP. `format.c:3442`. |

### Helper rules for the table

- **Valid server assumptions.** `active_window_index` and `session_stack` dereference a present session's current link, and `last_window_index` dereferences the maximum link. The active-client window counts/lists dereference the current link of an attached client's session. `window_linked_sessions` dereferences the first member of each group. The C has no null guard in these cases. Preserve the corresponding server invariants or mark such malformed snapshots outside. `format.c:664`, `format.c:795`, `format.c:822`, `format.c:3086`, `format.c:3095`, `format.c:3281`.
- **Marked validity.** All four references (session, link, window, pane) must exist. The session survives in the session registry, the exact link occurs in its link tree and refers to the stated window, and that window's pane queue contains the exact pane. Index equality alone is insufficient. `server.c:100`, `cmd-find.c:684`, `session.c:59`.
- **Order and strings.** Session link enumeration is increasing index, group members and clients use their TAILQs, and window session lists use the window's separate `winlinks` TAILQ. In evbuffer name lists the comma is emitted only if the output byte length so far is nonzero. A finally zero-length list is absent. Group search scans group tree then member queue for identity. Link existence uses window identity. `window.c:198`, `window.c:214`, `window.c:298`, `format.c:571`, `format.c:711`, `format.c:763`, `format.c:822`, `format.c:1146`, `format.c:1179`, `session.c:530`.
- **Decoration.** Effective pane status is OFF if pane is PANE_ZOOMED and head mode hides pane status. Otherwise for a nonfloating pane use the owning window's effective `pane-border-status` with floating-only top/bottom mapped to OFF. For floating, OFF when effective floating pane border lines are NONE. Otherwise use pane option status with floating-only top/bottom mapped to ordinary TOP/BOTTOM. A nonfloating cell is on the corresponding layout edge if, walking up to the chosen root, it is the first/last child with tiled content at every top-bottom parent. Failure to reach the root fails the predicate. A tiled leaf is a nonfloating pane leaf. Live scrollbar reserve is ALWAYS window scrollbar state, base screen outside alternate screen, and no zoomed window with an active pane whose head mode hides scrollbars. The saved-cell width test omits the last condition. The live pane rectangle fields already include the adjustments from layout fixing, so read them as stored even for hidden or stale geometries. `window.c:2601`, `window.c:2625`, `window.c:2904`, `window.c:2918`, `window.c:2930`, `layout.c:237`, `layout.c:262`, `layout.c:351`, `layout.c:369`, `layout.c:408`, `layout.c:420`, `tmux.h:111`, `tmux.h:1558`.
- **Paste sample.** Escape bytes with tmux's UTF-8 scanner: complete valid multibyte characters copy through, incomplete/invalid sequences fall back to per-byte `vis` with one-byte lookahead in the sampled prefix. Under the bundled `vis`, graph bytes and ASCII space pass through except backslash is doubled. Newline, CR, BS, BEL, VT, TAB, FF use backslash + n/r/b/a/v/t/f, NUL uses backslash + 0 (000 before an octal digit), remaining bytes use backslash + three octal digits. Truncate to 200 **bytes**, including possible partial UTF-8/escape, then add ellipsis when required. Use the platform's vis/ctype behavior when the build uses a system implementation. `paste.c:342`, `utf8.c:761`, `compat/vis.c:43`, `compat/vis.c:57`.
- **Layout wire format.** Absent window gives absent before serialization. V2 failure (null root, unknown type, an internal cell with no children, unassigned pane leaf, pane not in its window's pane queue) gives absent. V2 is compact JSON with exact order `{"V":2,"L":cell}`. Each cell starts with `{"t":"h|v|p","w":width,"h":height,"x":xoff,"y":yoff` in that order, with dimensions unsigned and offsets signed. Internal cell adds `"c":[...]` with children in cell-queue order including floats. Leaf adds `"a":true` if the pane is active, else `"l":n` for its zero-based last-pane stack position if present, then `"i":n` for pane index including base option, then `"z":n` if the **serialized cell** is floating, then `"I":"%id"`. Floating z counts preceding floats in the current window z-queue, testing either all saved or all live cells according to whether the leaf is that pane's saved cell. In a saved layout with a zoomed active pane whose saved cell floats, its own z is 0. Every other leaf starts its count at 1 before the ordinary scan (which can encounter the active pane). If the pane is absent from z-queue the scan counts the entire queue. `layout-custom.c:284`, `layout-custom.c:312`, `layout-custom.c:343`, `window.c:1276`, `window.c:1313`.
- **Legacy layout wire format.** V1 removes floating leaves, drops emptied internal nodes, collapses single-child nodes without recomputing dimensions/positions, and zeros the resulting root offset when that root is a tiled leaf. No tile/null root gives the present string `0000,`. Dump each cell as `widthxheight,x,y` (decimal), append `,paneId` if it has a pane, then for internal cells append comma-joined child dumps in braces (left/right) or brackets (top/bottom). Prefix lowercase four-digit hex checksum and comma. Checksum starts at zero and for each body byte rotates the 16-bit sum right one, then adds the byte modulo 65536. Creator's CONTROL bit with CONTROL_NEWLAYOUTS clear selects V1 independently of the format client's capabilities. `layout-custom.c:270`, `layout-custom.c:284`, `layout-custom.c:404`, `layout-custom.c:446`, `layout-custom.c:495`, `layout-custom.c:538`, `format.c:859`, `format.c:883`.
- **Event coordinates.** A valid mouse event finds an alive session by event session id. Window id -1 means that session's current link, otherwise use its link to the event window. Pane id -1 means active pane, otherwise require the id to exist in that window. A modal pane excludes hits on other panes. For in-pane coordinates add event viewport offsets, subtract top status height when at/after it, test the signed content rectangle, then subtract pane offsets. Event coords and status-relative coordinates can differ from target pane geometry. Terminal text helpers use padding-aware grid reads. `cmd.c:764`, `cmd.c:795`, `cmd.c:819`, `format.c:1385`, `format.c:7091`, `format.c:7102`, `format.c:7171`, `format.c:7200`.
- **Client viewport.** The three window viewport variables read the tty's cached `oflag/oox/ooy` through the helper, even with a different target window. Client flags and features are named by the client flags and tty-features tables. `tty.c:963`, `server-client.c:3163`, `tty-features.c:468`.

## 3. Lookup outside the built-in table

### Option and environment names

For a direct lookup of key K, try options first, in this order: **server global → pane options → window options → global window → session options → global session**. Skip missing pane/window/session slots. Each probe is inherited, so the pane's own owning-window chain can win before the separate tree window is consulted. Each tree level checks exact name first, then the canonical name for an exact legacy rename, then walks its parent. Parent links are pane → own window → global window and session → global session. The three global trees have no parents. User names beginning with `@` participate at the same positions. Unlike command-side `options_match`, this lookup accepts no abbreviations. `format.c:4624`, `options.c:154`, `options.c:271`, `options.c:284`, `options.c:788`, `options.c:821`, `tmux.c:524`, `window.c:438`, `window.c:1444`, `cmd-new-session.c:273`.

Option parsing splits at the first `[`, with the first following `]` required to end the key and with a nonempty selector. Canonicalize all-digit indices as unsigned decimal in [0,UINT_MAX], accepting leading zeros but rejecting overflow. Preserve other selectors byte-for-byte. Missing/invalid options fall through to subsequent probes and then lookup of the **original** K. Once an entry is found it wins even if the selected array item is absent or the array is empty. A syntactically valid selector on a scalar is ignored by conversion. An unindexed array joins every converted item with one space in tree order, numeric keys first sorted numerically, then other keys in bytewise order. An indexed array returns that converted element or empty. There is no per-element inheritance. `options.c:41`, `options.c:62`, `options.c:79`, `options.c:720`, `options.c:759`, `options.c:788`, `format.c:4635`.

| Option value | Direct read, numeric=1 |
| --- | --- |
| User string, built-in string including style | Stored bytes. Contents need explicit re-expansion, e.g. the argument of `E` or `T`. |
| Number | Signed decimal. |
| Flag | Stored signed decimal, usually `0` or `1`. Numeric=0 prints `on` for nonzero and `off` for zero. |
| Choice | Catalog choice string at stored index, in both modes. |
| Key | Canonical `key_string_lookup_key(value,0)` text. |
| Colour | Canonical `colour_tostring(value)` text. |
| Command | `cmd_list_print(value,0)`, empty for null list. |
| Arrays (any supported base type) | Convert base value as above then select or space-join as described. |

All conversions use `options.c:125`, `options.c:188`, `options.c:720`, `format.c:4636`, `format.c:6601`, `cmd.c:685`, `key-string.c:327`, `colour.c:226`. The generated option catalog and existing printer/conversion port are reusable (`Tmuxspec/Options/Table.lean:1`, `Tmuxspec/Options/Types.lean:17`, `Tmuxspec/Options/Types.lean:99`, `docs/options.md:7`).

After options, find K by exact `strcmp` in the built-in table, then by exact K in the extra tree. **Presence of a built-in table key stops lookup even when its callback returns NULL.** Extra writes overwrite prior entries of the same key, reset other variants and store owned text. Lazy callbacks cache their first evaluation and cache a present empty string on NULL. Merge traverses the source extra tree and copies only entries with nonnull cached/stored strings, giving them ordinary string representation. It does not copy uncomputed callbacks or typed times. `format.c:215`, `format.c:4234`, `format.c:4252`, `format.c:4384`, `format.c:4411`, `format.c:4434`, `format.c:4641`.

If all these miss, try session environment, then global environment **only if there is no session entry**. A session removal marker (entry exists, value null) masks global. Hidden entries are readable, empty entries return empty, and the client/process environment is not an ambient fallback. The `t` lookup path skips this final environment search. The separate `I` lookup modifier can read client capabilities (c), features (f), or exact environment entry (e), in that evaluation order if combined. All require the format client, a tty term and none of CLIENT_UNATTACHEDFLAGS. Caps/features yield 1/0 and client env gives value or empty (including removal). Client env/feature/capability namespaces do not pass through regular lookup. `environ.c:37`, `environ.c:102`, `format.c:4666`, `format.c:6139`, `format.c:6296`.

In unbraced template text, the shorthand names are `#D` pane_id, `#F` window_flags, `#H` host, `#I` window_index, `#P` pane_index, `#S` session_name, `#T` pane_title, `#W` window_name, `#h` host_short. These are syntactic expansions through the normal resolver outside the style region tracked by the expander. They do not introduce the braced keys `D`, `F` etc. No other short aliases. `format.c:222`, `format.c:252`, `format.c:6856`.

### Command-local extra registrations

Each non-built-in registration below is usable when its producer runs in that tree, subject to lookup precedence. With an item, the default `command` extra is set before the queue's string extras. Config loaders place `current_file` into the state **after** parsing, so it names the file for queued executions and does not automatically name the file for its own parse-time `%if`. `cmd-queue.c:267`, `cmd-queue.c:294`, `cfg.c:123`, `cfg.c:139`, `cfg.c:176`, `cfg.c:191`.

- `list-buffers` registers no row-specific extras. Its `buffer_*` callbacks read the selected buffer. `list-commands` and `list-keys` reuse one tree, including the latter's selected-list-wide metadata. The list-key vector comes from the requested table, prefix then root for notes mode without a table, or all tables otherwise. It is filtered by key with key/modifier bits masked and by nonnull note for `-N` without `-a`, then reduced to one for `-1`. `key_has_repeat` and widths use this final vector. `notes_only` and `option_value_only` are occurrence counts. `cmd-list-buffers.c:69`, `cmd-list-commands.c:86`, `cmd-list-keys.c:70`, `cmd-list-keys.c:96`, `cmd-list-keys.c:122`, `cmd-list-keys.c:213`, `key-bindings.c:788`, `arguments.c:653`.
- `show-options -F` uses the row fields in the inventory. Unkeyed nonempty array emits one row per item in array order. An unkeyed empty array emits one absent-value row (except default template with `-v`). For an explicit key, `option_has_value` stays 1 even if the key's lookup is empty. For a named unkeyed empty array `option_is_parent` is forced to 0. A full show enumerates local user entries and eligible catalog entries, with built-in parent entries via `-A`. Hook flags in normal rows come from catalog metadata, so a user hook still has `option_is_user=1` and `option_is_hook=0`. Monitor rows serialize `name:target:format` and use monitor counters rather than option counters. `cmd-show-options.c:144`, `cmd-show-options.c:184`, `cmd-show-options.c:223`, `cmd-show-options.c:264`, `cmd-show-options.c:340`, `hooks.c:447`.
- Customize mode uses `is_option / is_key / is_environment` row flags and per-type variables. For option array parents `option_value` is not reset, so a reused tree can expose the previous value to a filter. Children override name and value. For key rows a missing note does not reset the last note in that key table's tree. Environment rows cover the selected local or global environment in exact-name order, including hidden and removed entries. `window-customize.c:254`, `window-customize.c:623`, `window-customize.c:719`, `window-customize.c:744`, `window-customize.c:908`, `window-customize.c:921`, `window-customize.c:1005`, `window-customize.c:1085`.
- The chooser key format gets `line` in choose-tree, choose-client and choose-buffer. It is the zero-based mode-tree line supplied by the caller, independently of the list commands. Internal prefix drawing in mode-tree uses the host mode pane's context with `mode_tree_*` row values. `mode-tree.c:858`, `mode-tree.c:889`, `window-tree.c:977`, `window-client.c:383`, `window-buffer.c:322`.
- The two modes with `window_copy_formats` (copy-mode and view-mode) publish the copy/selection/search fields when that mode is at the head of the pane's mode queue. For lazy word/line reads, backing-grid row is `hsize + cy - oy`. The hyperlink uses the displayed screen's grid at `hsize + cy`. `search_match` uses the current match-at-cursor result. Position uses the absolute calculation for ABSOLUTE, RELATIVE or HYBRID numbering and the scroll offset calculation for OFF or DEFAULT. Numbering is off unless the mode enables it. Explicit mode toggle 2 with configured OFF yields DEFAULT, otherwise use window copy-mode-line-numbers. `window-copy.c:5248`, `window-copy.c:5264`, `window-copy.c:5279`. `format.c:7078`, `window-copy.c:188`, `window-copy.c:201`, `window-copy.c:1063`, `window-copy.c:1106`, `window-copy.c:5264`.
- Prompt tree uses saved valid state with no client, otherwise all-null defaults. Prompt flags are comma-separated enabled names in order SINGLE, NUMERIC, INCREMENTAL, NOFORMAT, KEY, ACCEPT, QUOTENEXT, BSPACE_EXIT, NOFREEZE, COMMANDMODE, ISPANE, ISMODE, EDITARROWS. Type words are command/search/invalid/unknown. The prompt's expanded text is added as `message` before expanding its message-format. A normal status message uses the status client defaults and doubles each hash when ignore-styles is set. Client preview uses its viewed client and `clipboard_invalid`. A window border fill-cell tree uses its active pane and `is_inside / is_outside`. `prompt.c:93`, `prompt.c:401`, `prompt.c:425`, `prompt.c:1725`, `status.c:318`, `status.c:490`, `window-client.c:278`, `window-border.c:41`.
- Popup/menu placement variables belong to the separate `-x/-y` tree. See placement table below. `cmd-display-menu.c:123`, `cmd-display-menu.c:235`, `cmd-display-menu.c:314`, `cmd-display-menu.c:415`, `cmd-display-menu.c:503`, `cmd-display-menu.c:630`, `cmd-display-menu.c:671`.

### Loop bindings

Each iteration builds a **fresh** tree, carrying flags and the item (whose extras and mouse event are reimported). Outer ad hoc extras, including an outer loop index, are not merged into the child. Default paste buffer is recomputed. Child expansions are concatenated with no separator. Both environment and option loops pass original pane/link/session/client as explicit defaults arguments, which can make their child type differ from the parent's type. `format.c:4269`, `format.c:5266`, `format.c:5389`, `format.c:5468`, `format.c:5508`, `format.c:5559`, `format.c:5719`, `format.c:5783`.

| Modifier | Enumeration, child, extra fields |
| --- | --- |
| `S` | Sorted sessions, with inherited creator and `D(parent.c,rowSession,-,-)`. Alternative active template for the format client's attached session. `loop_index`, `loop_last_flag`. `format.c:5232`. |
| `W` | Sorted links of parent session, absent without it. Creator inherited, window tag, and `D(parent.c,parent.s,rowLink,-)`. Alternate template for current link. Both loop fields. `window_after_active`/`window_before_active` compare immediate sorted neighbors with the current link. Each present neighbor additionally contributes `prev_/next_window_index`, `prev_/next_window_active` and `prev_@name`/`next_@name` for every local user option on that neighbor's window, using numeric=1 conversion. Missing neighbors add no keys. `format.c:5319`, `format.c:5350`. |
| `P` | Sorted panes in parent window, absent without it. Creator inherited, pane tag, and `D(parent.c,parent.s,parent.wl,rowPane)`. Alternate template for the parent window's active pane. Both loop fields. `format.c:5432`. |
| `L` | Sorted clients with CLIENT_ATTACHED and without CLIENT_UNATTACHEDFLAGS, creator **and** format client = row client, `D(rowClient,parent.s,parent.wl,parent.wp)`. An explicitly retained session overrides row client's session. A missing one can default to it. Both loop fields. `format.c:5762`, `sort.c:452`. |
| `O` | One selected option tree, visit only its own entries in name order. Flags: empty defaults to s, v takes server global, otherwise w before s before p, g selects global counterpart (p+g invalid), and g without w/s/p picks global session. Missing scope gives empty. Zero-based flat index, one row per scalar/empty array, otherwise per item. Both loop fields plus `option_name`, `option_value` (numeric=0), `option_is_array`, `option_array_key`, `option_array_index`, `option_array_first`, `option_array_last`, `option_array_count`, `option_is_hook`, `option_is_user`. Array keys/index empty without an item. First/last are both 1 for empty array, 0 for scalar. Last when no next option and no next item in this array. `format.c:5497`, `format.c:5546`, `format.c:5603`. |
| `V` | Session env for empty or exact s, global for exact g, creation client's env for exact c. Others and missing scope give empty. Walk selected dictionary in name order including removed and hidden. Both loop fields and `environ_name`, `environ_value`, `environ_hidden`, `environ_removed`. Format client unchanged even for c. `format.c:5686`, `environ.c:37`. |

Sorted loops use their full sorted vector for zero-based index and the last bit. S defaults to index and accepts i, n or t for index, name or activity. W defaults to link order and accepts i, n or t for link order, name or activity. P defaults to creation and accepts i or z for pane index or z order. L defaults to client queue order and accepts i, n or t for queue order, name or activity. r reverses. In combinations, precedence is order of the choices just listed (default P creation only when neither i nor z). Index/id/creation and z comparisons are ascending, names compare bytewise, and activity uses full timevals newest first. Non-order ties compare names (current screen titles for panes). SORT_ORDER keeps input traversal, reversing that vector if requested. SORT_END leaves it untouched. The vectors are static within each sort_get helper. Re-entering one from a row expansion may reorder or overwrite the outer vector or invalidate an old pointer if reallocated. Sort comparators and collection rules live in `sort.c:39`, `sort.c:106`, `sort.c:153`, `sort.c:206`, `sort.c:252`, `sort.c:452`, `sort.c:479`, `sort.c:562`, `sort.c:612` and binding selection in `format.c:6190`, `format.c:6210`, `format.c:6230`, `format.c:6258`.

### Event and hook names

Every event receives the `event` key. For a hook, add each public payload key prefixed with `hook_`, add synthetic `_name` companions for typed sessions/windows under the same prefix, and additionally set `hook` to the hook name. For `wait-for -E -F` use these payload keys and companions with empty prefix. Private keys beginning with underscore (queue item, monitor and find target) never become extras. Payload serialization is raw strings, signed/unsigned decimal, time as plain signed decimal, client name, session $id, window @id, pane %id. A bare extra can be hidden by a built-in of the same name even with no object slots. In particular, wait-for cannot override `session_name`, `window_name`, `window_index` or `pane_current_path` this way. `events.c:94`, `events-payload.c:415`, `events-payload.c:485`, `hooks.c:201`, `cmd-wait-for.c:226`, `format.c:4641`.

The event's target snapshot saves session/window/pane references and the link index (or -1). A link can supply missing session/window references at capture. On retrieval, re-find the index in the saved live session and require that it still links the saved window. Try the assembled state, then the recovered link with its saved pane if still a member, then from-pane, then from-link, then from-session/window, then from-session, and finally from-nothing. Each branch before from-nothing checks state validity. Failure leaves a cleared state. Hook insertion validates the resulting find state again, uses from-nothing if empty/invalid, then builds a no-hooks queue state and preserves the source item's event when available. `events-payload.c:181`, `events-payload.c:208`, `hooks.c:118`, `hooks.c:148`.

For a hook with an originating item, its canonical command and queue extras were imported into the event's format tree before adding payload keys. String merge into the hook's new queue state can therefore supply an inherited `command` value that replaces the hook command's canonical name at its next tree creation. `hooks.c:201`, `hooks.c:148`, `format.c:4271`, `cmd-queue.c:294`. Event payload entries merged into that state remain text. The event target is held separately from the explicitly emitted payload keys. If a hook body is expanded before parsing (the monitor path), that expansion uses the payload client plus chosen target defaults with no queue item, followed by string merge from the payload format. Direct `set-hook -R` supplies `hook` only, alongside the copied item target and queue client for the hook machinery. The later queued command generally creates its own format context in its normal entry point. `hooks.c:82`, `hooks.c:105`, `hooks.c:148`, `hooks.c:201`, `hooks.c:307`, `hooks.c:348`, `cmd-set-option.c:254`.

Producer groups below show payload keys before prefixing and synthesis. Omitted fields are absent from that payload and still subject to ordinary lookup. The complete key/field crosswalk is in the inventory table.

| Producer | Public fields besides event |
| --- | --- |
| Generic client event helper | client, session/window/pane if present, window_index from link or known find index. Used for attach/detach, focus, active, created/closed and terminal theme notifications. `events.c:118`, `cmd-attach-session.c:166`, `server-client.c:510`, `server-client.c:1388`, `server-client.c:3043`, `server-client.c:3294`, `tty-keys.c:1034`. |
| Generic session, window, pane and winlink helper | The session helper sends session, the window helper sends window, the pane helper sends pane and window, and the winlink helper sends session/window/window_index. The last helper serves link/unlink and link-local alerts. `events.c:142`, `events.c:158`, `events.c:172`, `events.c:187`, `alerts.c:208`, `alerts.c:244`, `alerts.c:280`, `session.c:333`, `session.c:356`. |
| Command after/error | arguments, argument_n, flag_c and flag_c_n. Follow `args_print` and argument accessors. Individual values for a flag are zero-based in its recorded value queue, while bare flag value uses the last value or literal 1. `cmd-queue.c:360`, `cmd-queue.c:638`, `cmd-queue.c:651`, `arguments.c:687`, `arguments.c:743`, `arguments.c:892`. |
| Explicit event via `set-hook -E` | client from queue when set, available session/window/pane from target and link index or known find index. Event name must begin @. `cmd-set-option.c:91`, `cmd-set-option.c:108`. |
| Client session change / resize | Client session change adds new_session (same object as session) and old_session when present, plus window/pane/index as available. Resize adds current/previous tty width and height to common client fields. `server-client.c:396`, `server-client.c:422`. |
| Session selection/group/rename | Selection sends session/window/new_window/window_index/new_window_index plus old_window/index if any. Group change sends session/group/group_size. Rename sends session/old_name/new_name. `session.c:489`, `session.c:573`, `cmd-rename-session.c:76`. |
| Window name and active pane, pane move and mark | Rename sends window/old_name/new_name. Active change sends window/pane/new_pane and old_pane when present. Move sends pane/window/old_window/new_window, old_window_index if known and window_index/new_window_index if known. Mark change sends marked, pane and window from new mark, else former mark, else target pane when present. Include new_pane only for new mark and old_pane when former mark exists. `window.c:103`, `window.c:118`, `window.c:136`, `cmd-select-pane.c:112`. |
| Resize | Pane resize sends pane/window and new plus old width/height. Window resize sends window and new plus old width/height. `window.c:1733`, `resize.c:33`. |
| Pane spawn, title, mode and prompt | Spawn sends session/window/window_index/pane, optional pane_command and pane_current_path, created_empty and created_respawn. Title sends pane/window/new_title. Mode sends pane/window and optional current_mode/previous_mode, mode_entered. Prompt sends pane/window/prompt_type. `spawn.c:75`, `cmd-select-pane.c:262`, `cmd-split-window.c:269`, `input.c:804`, `window.c:159`, `window.c:181`. |
| Pane process/command | Process exit sends pane/window and either exit_status or exit_signal when applicable, plus exit_success. Command tracking sends window/pane, available session/link index, optional command_status/start_time/end_time/duration as in inventory. `server-fn.c:47`, `input.c:3233`. |
| Paste and monitor | Paste event sends paste_buffer name. The monitor change sends value/last, and relevant client/session/window/window_index/pane when supplied or derived from changed link/pane. `paste.c:47`, `hooks.c:375`. |

### Popup/menu placement coordinates

Both helpers receive popup size `W,H` and add placement fields in a target tree. Here `Sx,Sy` are tty dimensions in the terminal popup helper, target window dimensions in the in-pane menu helper. `ox,oy,sy` are cached viewport offsets and height. `L` is number of status lines, `j` the first row with a STYLE_RANGE_WINDOW matching target link index, `start` its range start. `T` is L for top status and 0 otherwise in the terminal helper. Let `fallbackY` be tty height minus H for popup and max(window height minus H,0) for menu. Arithmetic below follows C signed/unsigned conversions of the cited expressions. `cmd-display-menu.c:95`, `cmd-display-menu.c:292`, `tty.c:963`.

| `popup_` suffix | Terminal popup | In-pane menu |
| --- | --- | --- |
| mouse_x, mouse_y | Event x,y, only if valid. | x=m.x+ox. With top status, y=oy+max(m.y-L_event,0). With the event in bottom status, y=oy+sy-1. Otherwise y=m.y+oy. Only if valid. `cmd-display-menu.c:124`, `cmd-display-menu.c:315`. |
| last_x, last_y | menu_last_px, menu_last_py+H | Same, target window state. `cmd-display-menu.c:130`, `cmd-display-menu.c:331`. |
| window_status_line_x, window_status_line_y | start, then j+1+H at top or Sy-L+j at bottom. | start+ox, then H at top or Sy at bottom. Both require found range. `cmd-display-menu.c:137`, `cmd-display-menu.c:334`. |
| status_line_y | L+H at top, Sy-L at bottom, with status present. | H at top, Sy at bottom, with nonzero status height and present status. `cmd-display-menu.c:170`, `cmd-display-menu.c:336`. |
| width, height | W,H | W,H. `cmd-display-menu.c:180`, `cmd-display-menu.c:365`. |
| centre_x, centre_y | max(0,(Sx-1)/2-W/2). Let n=(Sy-1)/2+H/2, use fallbackY if n>=Sy, else n. | Same formula in window coordinates. Divisions integer. `cmd-display-menu.c:184`, `cmd-display-menu.c:368`. |
| mouse_centre_x, mouse_centre_y | With valid event, max(0,mouse_x-W/2). Let n=mouse_y-H/2, use fallbackY if n+H>=Sy, else n. | Same formula using projected mouse coordinates. `cmd-display-menu.c:196`, `cmd-display-menu.c:379`. |
| mouse_top, mouse_bottom | With valid event, min(mouse_y+H,Sy-1). Let n=mouse_y-H, if n<0 use 0, else n. Terminal helper computes both y subtractions in unsigned arithmetic before assigning to long. | Same formulas on projected signed mouse coordinates, bottom clipped to 0. `cmd-display-menu.c:202`, `cmd-display-menu.c:385`. |
| pane_top, pane_bottom | n=T+wp.yoff-oy+H, use fallbackY if n>=Sy, else n. Set bottom=T+wp.yoff+wp.sy-oy. | n=wp.yoff+H, same conditional fallback. Set bottom=wp.yoff+wp.sy. `cmd-display-menu.c:220`, `cmd-display-menu.c:402`. |
| pane_left, pane_right | Left is wp.xoff-ox as unsigned. Right is max(0,wp.xoff+wp.sx-ox-W) with signed long x calculation for right. | Left is wp.xoff as unsigned. Right is max(0,wp.xoff+wp.sx-W). `cmd-display-menu.c:228`, `cmd-display-menu.c:408`. |

### Extra key inventory

The JSON and the tables count the union of the built-in keys and extra registrations, including the known concrete products of the event and neighbor name builders. A row ending in a placeholder represents an open name family. For example, `next_@<option>` is a next-window user option with its leading @ retained. Arbitrary option and environment keys are governed by the lookup rules and do not have a finite enumeration. Raw event copies that collide with existing names share their inventory object, and their event definitions remain in the event table. The separate fuzz fixture adds only existing built-in names, blocked by the built-in tier. `format.c:4641`, `format.c:5319`, `events-payload.c:485`, `fuzz/format-fuzzer.c:50`.

The built-in table has **214** entries (A 100, B 9, C 66, D 32, E 7). The extra registrations cover **233** distinct concrete names or name families (224 concrete names and 9 families). Of these, 229 have no built-in row. There are 123 literal production registration names, 7 neighbor and run-shell names/families, and 104 event names/families before overlaps. Event registration overlaps are `pane_current_path`, `prompt_type`, `session_name`, `window_index`, `window_name`. The resulting JSON has **443** unique records (A 138, B 9, C 90, D 38, E 168).

| Name | Class | Type | Needs | Registration and result |
| --- | --- | --- | --- | --- |
| `command` | E | bytes | queueItem | Canonical command table name for the queue item when it has a command. `cmd-queue.c:300`. |
| `current_file` | E | bytes | queueItem,configFile | Path recorded by a file or buffer config loader in the queued commands' state. `cfg.c:139`, `cfg.c:191`. |
| `line` | E | uint | listRow | Use the zero-based sorted-array index in list-clients/list-sessions, total sorted row count in list-windows/list-panes (per pane window), and supplied row number in chooser key formats. `cmd-list-clients.c:89`, `cmd-list-panes.c:150`, `cmd-list-sessions.c:79`, `cmd-list-windows.c:97`, `window-buffer.c:322`, `window-client.c:383`, `window-tree.c:996`. |
| `command_list_name` | E | bytes | commandEntry | Canonical entry name. `cmd-list-commands.c:55`. |
| `command_list_alias` | E | bytes | commandEntry | Entry alias or empty when null. `cmd-list-commands.c:60`. |
| `command_list_usage` | E | bytes | commandEntry | Entry usage (as stored, excluding the command name) or empty when null. `cmd-list-commands.c:65`. |
| `key_repeat` | E | bool | keyBinding | KEY_BINDING_REPEAT bit of current binding. `cmd-list-keys.c:146`, `cmd-list-keys.c:148`. |
| `key_note` | E | bytes | keyBinding | Binding note or empty in list-keys. Customize mode only sets nonnull notes, so a missing note can reuse the previous note for the same table. `cmd-list-keys.c:151`, `cmd-list-keys.c:153`, `window-customize.c:923`. |
| `key_prefix` | E | bytes | listKeys | Supplied -P verbatim, else global session prefix rendered via key_string_lookup_key with flags 0, or empty if KEYC_NONE. `cmd-list-keys.c:155`. |
| `key_table` | E | bytes | keyBinding | Binding's table name. `cmd-list-keys.c:156`. |
| `key_string` | E | bytes | keyBinding | Canonical key_string_lookup_key(key,0). `cmd-list-keys.c:158`. |
| `key_command` | E | bytes | keyBinding | Binding command list printed with ESCAPED and NO_GROUPS flags. `cmd-list-keys.c:162`. |
| `notes_only` | E | uint | listKeys | Occurrence count of -N from args_has. `cmd-list-keys.c:236`. |
| `key_has_repeat` | E | bool | listKeys | Any selected binding repeats. `cmd-list-keys.c:237`. |
| `key_string_width` | E | uint | listKeys | Maximum UTF-8 display width of the selected binding keys' canonical text, zero for no bindings. `cmd-list-keys.c:238`. |
| `key_table_width` | E | uint | listKeys | Maximum UTF-8 display width of the selected bindings' table names, zero for no bindings. `cmd-list-keys.c:239`. |
| `option_name` | A | bytes | optionRow | Stored entry name. The customize array child appends [key]. `cmd-show-options.c:229`, `cmd-show-options.c:306`, `format.c:5510`, `format.c:5561`, `window-customize.c:646`, `window-customize.c:719`. |
| `option_value` | A | bytes | optionRow | Entry or item via options_to_string with numeric=0. Empty show row for no array items. Monitor row uses monitor serialization. Customize array parent does not assign it. `cmd-show-options.c:230`, `cmd-show-options.c:307`, `format.c:5512`, `format.c:5563`, `window-customize.c:648`, `window-customize.c:746`. |
| `option_value_only` | A | uint | optionRow | Occurrence count of -v in the show command, zero for hook monitor row. `cmd-show-options.c:231`, `cmd-show-options.c:308`. |
| `option_is_parent` | A | bool | optionRow | Show row found via ancestor fallback rather than local lookup, with named unkeyed empty-array and monitor rows forced to 0. `cmd-show-options.c:232`, `cmd-show-options.c:309`. |
| `option_is_array` | A | bool | optionRow | Entry is an array (also true for array item rows), zero for monitor show row. `cmd-show-options.c:233`, `cmd-show-options.c:310`, `format.c:5515`, `format.c:5566`, `window-customize.c:721`. |
| `option_is_string` | A | bool | optionRow | Option entry has no table row or its base type is STRING. The monitor row forces 1. `cmd-show-options.c:234`, `cmd-show-options.c:311`. |
| `option_is_hook` | A | bool | optionRow | Catalog hook flag, or 0 if no row. Hook monitor show row forces 1. `cmd-show-options.c:235`, `cmd-show-options.c:312`, `format.c:5523`, `format.c:5525`, `format.c:5580`, `format.c:5582`, `window-customize.c:722`. |
| `option_is_user` | A | bool | optionRow | No catalog row for option. The hook monitor show row forces 1. `cmd-show-options.c:236`, `cmd-show-options.c:313`, `format.c:5526`, `format.c:5583`. |
| `option_has_value` | A | bool | optionRow | Show row has value unless it represents an empty array with no explicit selector. Missing explicit array key still yields 1. `cmd-show-options.c:237`, `cmd-show-options.c:314`. |
| `option_array_key` | A | bytes | optionRow | Array item key as stored or supplied canonicalized key, or empty if no key. `cmd-show-options.c:249`, `cmd-show-options.c:252`, `cmd-show-options.c:315`, `format.c:5516`, `format.c:5567`. |
| `option_has_array_key` | A | bool | optionRow | Show row has nonnull array selector. Zero for monitor row. `cmd-show-options.c:250`, `cmd-show-options.c:253`, `cmd-show-options.c:316`. |
| `hook_fire_count` | E | uint | hookRow | Entry's fire count for show-hooks, monitor's count for show-hooks -B, including zero. `cmd-show-options.c:240`, `cmd-show-options.c:322`. |
| `hook_fire_time` | E | time | hookRow | Nonzero entry's last fire epoch second, or monitor's last fire epoch second for -B, as a typed extra. `cmd-show-options.c:245`, `cmd-show-options.c:327`. |
| `hook_monitor_target` | E | bytes | monitorRow | Empty for session monitor, %id for pane, %* for all panes, @id for window, @* for all windows. `cmd-show-options.c:318`. |
| `hook_monitor_format` | E | bytes | monitorRow | Stored monitor format. `cmd-show-options.c:319`. |
| `message_number` | E | uint | messageRow | Server message sequence number. `cmd-show-messages.c:97`. |
| `message_text` | E | bytes | messageRow | Server message log entry text. `cmd-show-messages.c:96`. |
| `message_time` | E | time | messageRow | Log entry timestamp as typed extra. `cmd-show-messages.c:98`. |
| `hook` | E | bytes | hookEvent | Hook/event name. Direct hooks_run sets this without event payload. `hooks.c:214`, `hooks.c:317`. |
| `loop_index` | A | uint | loopRow | Zero-based visit index in sorted session/window/pane/client traversal, option traversal flattened by array item, or selected environment traversal. `format.c:5268`, `format.c:5391`, `format.c:5470`, `format.c:5532`, `format.c:5589`, `format.c:5737`, `format.c:5785`. |
| `loop_last_flag` | A | bool | loopRow | True for i == n-1 in sorted loops, for no next entry in environment loops, and in option loops if both the next option and the next array item are absent. `format.c:5269`, `format.c:5392`, `format.c:5471`, `format.c:5529`, `format.c:5531`, `format.c:5586`, `format.c:5588`, `format.c:5734`, `format.c:5736`, `format.c:5786`. |
| `window_after_active` | A | bool | windowLoopRow | There is a previous sorted link and it is the session's current link. `format.c:5396`, `format.c:5398`. |
| `window_before_active` | A | bool | windowLoopRow | There is a next sorted link and it is the session's current link. `format.c:5400`, `format.c:5402`. |
| `option_array_index` | A | bytes | optionLoopRow | Same as option_array_key, including textual indices. Empty without an item. `format.c:5517`, `format.c:5568`. |
| `option_array_first` | A | bool | optionLoopRow | True at first array item and for the single empty-array row, false on scalars. `format.c:5518`, `format.c:5570`, `format.c:5572`. |
| `option_array_last` | A | bool | optionLoopRow | True at last array item and for the single empty-array row, false on scalars. `format.c:5519`, `format.c:5574`, `format.c:5576`. |
| `option_array_count` | A | uint | optionLoopRow | Number of entries in the array, or zero for a scalar or empty array. `format.c:5520`, `format.c:5577`. |
| `environ_name` | A | bytes | environLoopRow | Name of entry in selected environment. `format.c:5721`. |
| `environ_value` | A | bytes | environLoopRow | Value of entry, or empty for removal marker. `format.c:5723`, `format.c:5725`. |
| `environ_hidden` | A | bool | environLoopRow | Entry's ENVIRON_HIDDEN bit. `format.c:5728`, `format.c:5730`. |
| `environ_removed` | A | bool | environLoopRow | Entry has null value (removal marker). `format.c:5731`. |
| `prompt_input` | D | bytes | prompt | Prompt buffer converted to a C string (raw input). `prompt.c:411`. |
| `prompt_flags` | D | bytes | prompt | Text produced by prompt_flags_to_string. `prompt.c:414`. |
| `prompt_type` | D | bytes | prompt | Prompt type name from prompt_type_string. `prompt.c:415`. |
| `command_prompt` | D | bool | promptOrStatusMessage | True only in prompt redraw with PROMPT_COMMANDMODE set. Always zero for simple status messages. `prompt.c:417`, `prompt.c:419`, `status.c:504`. |
| `message` | D | bytes | promptOrStatusMessage | Expanded prompt string for the prompt's message-format. The status message expansion gets message_string, with its hash escapes when message_ignore_styles is set. `prompt.c:430`, `status.c:500`, `status.c:503`. |
| `clipboard_invalid` | D | bool | client,clientPreview | Whether viewed client's tty term has TERM_INVALIDMS. `window-client.c:280`, `window-client.c:282`. |
| `mode_tree_key` | E | bytes | modeTreeLine | Item key string, empty for KEYC_NONE. `mode-tree.c:890`, `mode-tree.c:892`. |
| `mode_tree_key_width` | E | uint | modeTreeLine | Maximum key length plus 3 over keyed items of the entire mode tree line list, zero if none. `mode-tree.c:893`. |
| `mode_tree_selected` | E | bool | modeTreeLine | Visible line index equals current mode tree index. `mode-tree.c:894`. |
| `mode_tree_repeat` | E | uint | modeTreeLine | Max(depth-1,0). `mode-tree.c:896`, `mode-tree.c:900`. |
| `mode_tree_branch` | E | bool | modeTreeLine | Depth is nonzero. `mode-tree.c:897`, `mode-tree.c:902`. |
| `mode_tree_parent_last` | E | bool | modeTreeLine | Nonroot line, parent present, and parent's line has last flag. `mode-tree.c:898`, `mode-tree.c:905`, `mode-tree.c:907`. |
| `mode_tree_has_children` | E | bool | modeTreeLine | Item children queue is nonempty. `mode-tree.c:910`, `mode-tree.c:912`. |
| `mode_tree_last` | E | bool | modeTreeLine | Line last flag. `mode-tree.c:913`. |
| `mode_tree_expanded` | E | bool | modeTreeLine | Item expanded flag. `mode-tree.c:914`. |
| `mode_tree_flat` | E | bool | modeTreeLine | Line flat flag. `mode-tree.c:915`. |
| `is_inside` | E | bool | borderDraw | Caller's inside argument to window border fill-cell expansion. `window-border.c:43`. |
| `is_outside` | E | bool | borderDraw | Logical negation of border draw inside. `window-border.c:44`. |
| `is_option` | E | bool | customizeRow | True for customize option/hook row, false for keys and environment. `window-customize.c:909`, `window-customize.c:1006`, `window-customize.c:1086`. |
| `is_key` | E | bool | customizeRow | True for customize key row, false for options and environment. `window-customize.c:910`, `window-customize.c:1007`, `window-customize.c:1087`. |
| `is_environment` | E | bool | customizeRow | True for customize environment row, false for options and keys. `window-customize.c:911`, `window-customize.c:1008`, `window-customize.c:1088`, `window-customize.c:1131`. |
| `key` | E | bytes | customizeRow,keyBinding | Binding key_string_lookup_key(key,0). `window-customize.c:921`. |
| `option_is_global` | A | bool | optionRow,customizeRow | Owner scope is server, global session or global window. `window-customize.c:720`. |
| `option_is_monitor` | E | bool | optionRow,customizeRow | Option has monitor_data. `window-customize.c:723`. |
| `option_scope` | A | bytes | optionRow,customizeRow | pane <pane-index>, session <session-name>, or window <link-index> for those local scopes, otherwise empty. `window-customize.c:726`. |
| `option_unit` | A | bytes | optionRow,customizeRow | Option table unit or empty when missing. `window-customize.c:730`, `window-customize.c:732`. |
| `option_monitor` | E | bytes | optionRow,customizeRow | hooks_monitor_to_string(o) if monitor and serialization succeeds, otherwise empty. `window-customize.c:737`, `window-customize.c:740`, `window-customize.c:742`. |
| `environment_is_global` | A | bool | environmentRow,customizeRow | Scope is global environment. `window-customize.c:1009`. |
| `environment_scope` | A | bytes | environmentRow,customizeRow | session <session-name> for session environment, empty for global. `window-customize.c:1012`. |
| `environment_name` | A | bytes | environmentRow,customizeRow | Name of selected environment entry. `window-customize.c:1017`. |
| `environment_hidden` | A | bool | environmentRow,customizeRow | ENVIRON_HIDDEN bit. `window-customize.c:1018`. |
| `environment_removed` | A | bool | environmentRow,customizeRow | Value is null. `window-customize.c:1020`. |
| `environment_value` | A | bytes | environmentRow,customizeRow | Value or empty if null. `window-customize.c:1026`. |
| `top_line_time` | C | uint | copyMode | grid_line_time at backing row hsize-oy cast to unsigned long long and added as ordinary decimal text. `window-copy.c:1116`. |
| `scroll_position` | C | int | copyMode | Scroll offset data.oy. `window-copy.c:1118`. |
| `copy_position` | C | uint | copyMode | hsize-oy+1 for absolute line numbering, or oy otherwise. `window-copy.c:1126`. |
| `copy_position_limit` | C | uint | copyMode | hsize+backing screen height for absolute line numbering, or hsize otherwise. `window-copy.c:1127`. |
| `copy_line_numbers` | C | bool | copyMode | window_copy_line_numbers_active for mode entry. `window-copy.c:1128`. |
| `refresh_active` | C | bool | copyMode | data.refresh_active. `window-copy.c:1130`. |
| `rectangle_toggle` | C | bool | copyMode | data.rectflag. `window-copy.c:1131`. |
| `copy_cursor_x` | C | int | copyMode | data.cx. `window-copy.c:1133`. |
| `copy_cursor_y` | C | int | copyMode | data.cy. `window-copy.c:1134`. |
| `selection_start_x` | C | int | copyMode,selection | data.selx if screen.sel exists. `window-copy.c:1137`. |
| `selection_start_y` | C | int | copyMode,selection | data.sely if screen.sel exists. `window-copy.c:1138`. |
| `selection_end_x` | C | int | copyMode,selection | data.endselx if screen.sel exists. `window-copy.c:1139`. |
| `selection_end_y` | C | int | copyMode,selection | data.endsely if screen.sel exists. `window-copy.c:1140`. |
| `selection_active` | C | bool | copyMode | screen.sel exists and cursordrag is not NONE. `window-copy.c:1143`, `window-copy.c:1145`, `window-copy.c:1151`. |
| `selection_present` | C | bool | copyMode | screen.sel exists and start and end coordinates differ. `window-copy.c:1147`, `window-copy.c:1149`, `window-copy.c:1152`. |
| `selection_mode` | C | bytes | copyMode | char, word, line according to selflag. Absent outside those cases. `window-copy.c:1157`, `window-copy.c:1160`, `window-copy.c:1163`. |
| `search_present` | C | bool | copyMode | Searchmark exists. `window-copy.c:1167`. |
| `search_timed_out` | C | bool | copyMode | data.timeout. `window-copy.c:1168`. |
| `search_count` | C | int | copyMode | data.searchcount when it is not -1. `window-copy.c:1170`. |
| `search_count_partial` | C | bool | copyMode | data.searchmore when searchcount is not -1. `window-copy.c:1171`. |
| `search_match` | C | bytes | copyMode | Lazy matched text at copy cursor (or one position past it). Emits tab for tab cells, skips padding, otherwise copies grid cell bytes. Present empty when no match or no bytes. `window-copy.c:5080`. `window-copy.c:1173`. |
| `copy_cursor_word` | C | bytes | copyMode | Lazy grid word at copy cursor, present empty when callback returns NULL. `window-copy.c:1175`. |
| `copy_cursor_line` | C | bytes | copyMode | Lazy grid line at copy cursor, present empty when callback returns NULL. `window-copy.c:1176`. |
| `copy_cursor_hyperlink` | C | bytes | copyMode | Lazy displayed-screen hyperlink URI at copy cursor, present empty when callback returns NULL. `window-copy.c:1177`. |
| `popup_mouse_x` | E | uint | popupPlacement,mouseEvent | Raw event x for terminal popup, projected x for in-pane menu. `cmd-display-menu.c:125`, `cmd-display-menu.c:327`. |
| `popup_mouse_y` | E | uint | popupPlacement,mouseEvent | Raw event y for terminal popup, projected y for in-pane menu. `cmd-display-menu.c:126`, `cmd-display-menu.c:328`. |
| `popup_last_x` | E | uint | popupPlacement,window | Target window's previous menu x. `cmd-display-menu.c:130`, `cmd-display-menu.c:331`. |
| `popup_last_y` | E | uint | popupPlacement,window | Target window's previous menu y plus current popup height. `cmd-display-menu.c:131`, `cmd-display-menu.c:332`. |
| `popup_window_status_line_x` | E | uint | popupPlacement,statusRange | Matching WINDOW status range's start plus viewport x only for in-pane menu. `cmd-display-menu.c:159`, `cmd-display-menu.c:349`. |
| `popup_window_status_line_y` | E | uint | popupPlacement,statusRange | Matching status row y transformed for popup coordinates. `cmd-display-menu.c:162`, `cmd-display-menu.c:165`, `cmd-display-menu.c:352`, `cmd-display-menu.c:355`. |
| `popup_status_line_y` | E | uint | popupPlacement,statusLine | Status-line placement y transformed for popup coordinates. `cmd-display-menu.c:171`, `cmd-display-menu.c:173`, `cmd-display-menu.c:360`, `cmd-display-menu.c:362`. |
| `popup_width` | E | uint | popupPlacement | Popup width. `cmd-display-menu.c:180`, `cmd-display-menu.c:365`. |
| `popup_height` | E | uint | popupPlacement | Popup height. `cmd-display-menu.c:181`, `cmd-display-menu.c:366`. |
| `popup_centre_x` | E | int | popupPlacement | Centred x clipped to zero. `cmd-display-menu.c:186`, `cmd-display-menu.c:188`, `cmd-display-menu.c:370`, `cmd-display-menu.c:372`. |
| `popup_centre_y` | E | int | popupPlacement | Centred bottom y, with overrun fallback specified in placement table. `cmd-display-menu.c:191`, `cmd-display-menu.c:193`, `cmd-display-menu.c:375`, `cmd-display-menu.c:377`. |
| `popup_mouse_centre_x` | E | int | popupPlacement,mouseEvent | Mouse-centered x clipped to zero. `cmd-display-menu.c:199`, `cmd-display-menu.c:201`, `cmd-display-menu.c:382`, `cmd-display-menu.c:384`. |
| `popup_mouse_centre_y` | E | int | popupPlacement,mouseEvent | Mouse-centered bottom y, with overrun fallback specified in placement table. `cmd-display-menu.c:204`, `cmd-display-menu.c:207`, `cmd-display-menu.c:387`, `cmd-display-menu.c:389`. |
| `popup_mouse_top` | E | int | popupPlacement,mouseEvent | Mouse y plus popup height, clipped at last row. `cmd-display-menu.c:210`, `cmd-display-menu.c:212`, `cmd-display-menu.c:392`, `cmd-display-menu.c:394`. |
| `popup_mouse_bottom` | E | int | popupPlacement,mouseEvent | Mouse y minus popup height, clipped at zero (see unsigned overlay expression). `cmd-display-menu.c:215`, `cmd-display-menu.c:217`, `cmd-display-menu.c:397`, `cmd-display-menu.c:399`. |
| `popup_pane_top` | E | int | popupPlacement,pane | Pane top plus popup height, projected in overlay case, with overrun fallback. `cmd-display-menu.c:224`, `cmd-display-menu.c:226`, `cmd-display-menu.c:404`, `cmd-display-menu.c:406`. |
| `popup_pane_bottom` | E | uint | popupPlacement,pane | Pane bottom-exclusive coordinate, projected in overlay case. `cmd-display-menu.c:227`, `cmd-display-menu.c:407`. |
| `popup_pane_left` | E | uint | popupPlacement,pane | Pane's left edge projected into placement coordinate system. `cmd-display-menu.c:228`, `cmd-display-menu.c:408`. |
| `popup_pane_right` | E | int | popupPlacement,pane | Pane right-exclusive edge minus popup width, projected in overlay case and clipped to zero. `cmd-display-menu.c:231`, `cmd-display-menu.c:233`, `cmd-display-menu.c:411`, `cmd-display-menu.c:413`. |
| `next_window_index` | A | uint | windowLoopRow,nextWinlink | Unsigned index of next sorted winlink. `format.c:5327`, `format.c:5404`. |
| `next_window_active` | A | bool | windowLoopRow,nextWinlink | Next sorted winlink is the session current link. `format.c:5331`, `format.c:5404`. |
| `prev_window_index` | A | uint | windowLoopRow,previousWinlink | Unsigned index of previous sorted winlink. `format.c:5327`, `format.c:5406`. |
| `prev_window_active` | A | bool | windowLoopRow,previousWinlink | Previous sorted winlink is the session current link. `format.c:5331`, `format.c:5406`. |
| `next_@<option>` | A | bytes | windowLoopRow,nextWinlink,option | Numeric-mode rendering of next sorted window's locally stored user option. `format.c:5340`, `format.c:5404`. |
| `prev_@<option>` | A | bytes | windowLoopRow,previousWinlink,option | Numeric-mode rendering of previous sorted window's locally stored user option. `format.c:5340`, `format.c:5406`. |
| `<decimal-arg-index>` | E | bytes | runShellArgument | Shell run-shell positional argument at one-based index i (positional 0 is the template). `cmd-run-shell.c:142`. |

Payload keys are class E entries sourced from the event snapshot. The type column is the logical type before serialization, and the two names read the same text when their registration wins.

| Bare name | Hook name | Type | Payload value and producer |
| --- | --- | --- | --- |
| `event` | `hook_event` | bytes | Event name, inserted by dispatch even when the producer supplies no other public fields. `events.c:99`. |
| `client` | `hook_client` | bytes | Client object's name. `cmd-set-option.c:119`, `events.c:126`, `hooks.c:401`, `server-client.c:403`, `server-client.c:431`. |
| `session` | `hook_session` | id | Session object's $-prefixed id. `cmd-rename-session.c:77`, `cmd-set-option.c:121`, `events.c:128`, `events.c:152`, `events.c:195`, `hooks.c:403`, `hooks.c:406`, `input.c:3237`, `server-client.c:405`, `server-client.c:433`, `session.c:490`, `session.c:584`, `spawn.c:85`. |
| `session_name` | `hook_session_name` | bytes | Session object's name, synthesized from session field. `cmd-rename-session.c:77`, `cmd-set-option.c:121`, `events.c:128`, `events.c:152`, `events.c:195`, `hooks.c:403`, `hooks.c:406`, `input.c:3237`, `server-client.c:405`, `server-client.c:433`, `session.c:490`, `session.c:584`, `spawn.c:85`. |
| `window` | `hook_window` | id | Window object's @-prefixed id. `cmd-select-pane.c:116`, `cmd-select-pane.c:119`, `cmd-select-pane.c:122`, `cmd-select-pane.c:264`, `cmd-set-option.c:123`, `cmd-split-window.c:271`, `events.c:130`, `events.c:166`, `events.c:181`, `events.c:196`, `hooks.c:407`, `hooks.c:413`, `input.c:806`, `input.c:3240`, `resize.c:34`, `server-client.c:411`, `server-client.c:435`, `server-fn.c:49`, `session.c:491`, `spawn.c:86`, `window.c:111`, `window.c:127`, `window.c:146`, `window.c:169`, `window.c:192`, `window.c:1735`. |
| `window_name` | `hook_window_name` | bytes | Window object's name, synthesized from window field. `cmd-select-pane.c:116`, `cmd-select-pane.c:119`, `cmd-select-pane.c:122`, `cmd-select-pane.c:264`, `cmd-set-option.c:123`, `cmd-split-window.c:271`, `events.c:130`, `events.c:166`, `events.c:181`, `events.c:196`, `hooks.c:407`, `hooks.c:413`, `input.c:806`, `input.c:3240`, `resize.c:34`, `server-client.c:411`, `server-client.c:435`, `server-fn.c:49`, `session.c:491`, `spawn.c:86`, `window.c:111`, `window.c:127`, `window.c:146`, `window.c:169`, `window.c:192`, `window.c:1735`. |
| `pane` | `hook_pane` | id | Pane object's %-prefixed id. `cmd-select-pane.c:114`, `cmd-select-pane.c:118`, `cmd-select-pane.c:121`, `cmd-select-pane.c:263`, `cmd-set-option.c:129`, `cmd-split-window.c:270`, `events.c:136`, `events.c:180`, `hooks.c:411`, `input.c:805`, `input.c:3241`, `server-client.c:417`, `server-client.c:441`, `server-fn.c:48`, `spawn.c:88`, `window.c:128`, `window.c:145`, `window.c:168`, `window.c:191`, `window.c:1734`. |
| `window_index` | `hook_window_index` | int | Link index, or explicit fallback find index where producer tests it is not -1. `cmd-set-option.c:125`, `cmd-set-option.c:127`, `events.c:132`, `events.c:134`, `events.c:197`, `hooks.c:408`, `input.c:3239`, `server-client.c:413`, `server-client.c:415`, `server-client.c:437`, `server-client.c:439`, `session.c:493`, `spawn.c:87`, `window.c:152`. |
| `old_session` | `hook_old_session` | id | Previous session's $-prefixed id when supplied. `server-client.c:409`. |
| `old_session_name` | `hook_old_session_name` | bytes | Previous session's name, synthesized. `server-client.c:409`. |
| `new_session` | `hook_new_session` | id | New session's $-prefixed id when supplied. `server-client.c:406`. |
| `new_session_name` | `hook_new_session_name` | bytes | New session's name, synthesized. `server-client.c:406`. |
| `old_window` | `hook_old_window` | id | Previous window's @-prefixed id. `session.c:496`, `window.c:147`. |
| `old_window_name` | `hook_old_window_name` | bytes | Previous window's name, synthesized. `session.c:496`, `window.c:147`. |
| `new_window` | `hook_new_window` | id | New window's @-prefixed id. `session.c:492`, `window.c:148`. |
| `new_window_name` | `hook_new_window_name` | bytes | New window's name, synthesized. `session.c:492`, `window.c:148`. |
| `old_window_index` | `hook_old_window_index` | int | Previous link index if known. `session.c:497`, `window.c:150`. |
| `new_window_index` | `hook_new_window_index` | int | New link index if known. `session.c:494`, `window.c:153`. |
| `new_pane` | `hook_new_pane` | id | New active or marked pane's %-prefixed id where supplied. `cmd-select-pane.c:115`, `window.c:129`. |
| `old_pane` | `hook_old_pane` | id | Former active or marked pane's %-prefixed id where supplied. `cmd-select-pane.c:125`, `window.c:131`. |
| `old_name` | `hook_old_name` | bytes | Prior window or session name. `cmd-rename-session.c:78`, `window.c:112`. |
| `new_name` | `hook_new_name` | bytes | New window or session name. `cmd-rename-session.c:79`, `window.c:113`. |
| `new_title` | `hook_new_title` | bytes | New pane title. `cmd-select-pane.c:265`, `cmd-split-window.c:272`, `input.c:807`. |
| `current_mode` | `hook_current_mode` | bytes | Current mode name if provided. `window.c:172`. |
| `previous_mode` | `hook_previous_mode` | bytes | Previous mode name if provided. `window.c:174`. |
| `mode_entered` | `hook_mode_entered` | bool | Whether mode was entered. `window.c:175`. |
| `prompt_type` | `hook_prompt_type` | bytes | Prompt type word. `window.c:193`. |
| `marked` | `hook_marked` | bool | New marked pane pointer is nonnull. `cmd-select-pane.c:126`. |
| `width` | `hook_width` | uint | New width at pane/window/client resize. `resize.c:35`, `server-client.c:442`, `window.c:1736`. |
| `height` | `hook_height` | uint | New height at pane/window/client resize. `resize.c:36`, `server-client.c:443`, `window.c:1737`. |
| `old_width` | `hook_old_width` | uint | Old width at pane/window/client resize. `resize.c:37`, `server-client.c:444`, `window.c:1738`. |
| `old_height` | `hook_old_height` | uint | Old height at pane/window/client resize. `resize.c:38`, `server-client.c:445`, `window.c:1739`. |
| `group` | `hook_group` | bytes | Session group name. `session.c:585`. |
| `group_size` | `hook_group_size` | uint | Session group member count at the event. `session.c:586`. |
| `pane_command` | `hook_pane_command` | bytes | Stored spawn argv escaped and joined if nonempty, else shell if present. `spawn.c:93`, `spawn.c:95`. |
| `pane_current_path` | `hook_pane_current_path` | bytes | Stored spawn cwd on pane-created, if nonnull. `spawn.c:99`. |
| `created_empty` | `hook_created_empty` | bool | SPAWN_EMPTY bit. `spawn.c:102`, `spawn.c:104`. |
| `created_respawn` | `hook_created_respawn` | bool | SPAWN_RESPAWN bit. `spawn.c:106`, `spawn.c:108`. |
| `command_status` | `hook_command_status` | int | Pane command status if not -1. `input.c:3244`. |
| `command_start_time` | `hook_command_start_time` | epoch-text | Nonzero pane command start timestamp, printed to ordinary bytes. `input.c:3246`. |
| `command_end_time` | `hook_command_end_time` | epoch-text | Nonzero pane command end timestamp, printed to ordinary bytes. `input.c:3248`. |
| `command_duration` | `hook_command_duration` | uint | If start nonzero, max(start, now if running else end) minus start, converted to unsigned int. `input.c:3258`. |
| `exit_status` | `hook_exit_status` | int | WEXITSTATUS for normal exit. `server-fn.c:51`. |
| `exit_signal` | `hook_exit_signal` | bytes | Signal name for signal exit. `server-fn.c:53`. |
| `exit_success` | `hook_exit_success` | bool | Raw wait status equals zero. `server-fn.c:54`. |
| `paste_buffer` | `hook_paste_buffer` | bytes | Name of affected paste buffer. `paste.c:52`. |
| `value` | `hook_value` | bytes | New monitor value or empty if null. `hooks.c:392`, `hooks.c:394`. |
| `last` | `hook_last` | bytes | Previous monitor value or empty if null. `hooks.c:396`, `hooks.c:398`. |
| `arguments` | `hook_arguments` | bytes | Whole args_print result for after-command or command-error event. `cmd-queue.c:386`. |
| `argument_<n>` | `hook_argument_<n>` | bytes | String of zero-based positional n, for n < args count. `cmd-queue.c:391`. |
| `flag_<c>` | `hook_flag_<c>` | bytes | For present flag c, last args_get value, or 1 if null. `cmd-queue.c:398`. |
| `flag_<c>_<n>` | `hook_flag_<c>_<n>` | bytes | Zero-based nth stored value for present flag c in value queue order. `cmd-queue.c:406`. |

## 4. Time values

The table has 13 typed times: `buffer_created`, `client_activity`, `client_created`, `pane_command_end_time`, `pane_command_start_time`, `pane_dead_time`, `pane_last_output_time`, `pane_last_prompt_time`, `session_activity`, `session_created`, `session_last_attached`, `start_time`, `window_activity`. Typed extras are `hook_fire_time` (added only when nonzero) and `message_time`. Ignore microseconds. Direct lookup prints nonzero epoch seconds in signed decimal. Zero is absent in direct lookup, even when callback returns a real timeval. Enumeration prints zero from a returned table timeval. The zero time extra is an invalid regular lookup state because `format_add_tv` stores NULL text, no callback and zero time. The direct extra path would attempt to duplicate NULL. Treat this as outside if encountered. Actual clock reads for durations and rendering are external inputs. `format.c:4342`, `format.c:4411`, `format.c:4641`, `format.c:4680`, `format.c:4711`, `cmd-show-options.c:242`, `cmd-show-messages.c:98`.

The `t` modifier asks lookup for nonzero time. It uses the typed time if available, otherwise parses the found text with bounded `strtonum` over [0,INT64_MAX]. Reject parse errors and zero. Typed times avoid that text parser. Plain string fields can thus be used when numeric, except that session/global environment fallback is disabled under t. `format.c:4666`, `format.c:4680`, `compat/strtonum.c:42`.

By default t uses local `ctime_r` with the newline removed. Explicit f flag with format argument uses localtime and `strftime` in a 512-byte buffer. The return from `strftime` is unchecked in this branch. Flags p/r/d take precedence over f during flag parsing (p before r before d for an individual modifier). When combined through multiple modifiers the formatter checks relative, difference, pretty in that order. Relative uses current time, returns absent for future and `0s` for now, otherwise strings in d/h/m/s with largest nonzero unit and the next lower nonzero unit only if adjacent (days can append hours, hours minutes, minutes seconds). Difference is signed decimal `now-t`. Pretty clamps now to at least t, then uses local `%H:%M` for age <24h, `%a%d` in same month/year or age <28d, `%d%b` for earlier months this year or later months last year, and `%h%y` otherwise. `format.c:4515`, `format.c:4559`, `format.c:4599`, `format.c:4690`, `format.c:6149`.

`top_line_time` and event payload command start/end times are ordinary decimal text, so their t behavior goes through numeric text conversion. `pane_command_duration` and event `command_duration` are elapsed seconds, not timestamps. There is no built-in `current_time` key. The separate time-expanding entry point and T re-expansion run strftime on the template with current local time, when it contains a percent byte. That pass precedes hash expansion and can consume percent spellings in literal templates. `window-copy.c:1114`, `events-payload.c:421`, `input.c:3246`, `format.c:2400`, `format.c:3587`, `format.c:6607`, `format.c:6728`, `format.c:6892`.

## 5. Machine-readable inventory

`format-vars.json` is a list with a unique entry per inventory name. `source` points to the callback definition, registration, or payload producer. `needs` lists required inputs for that origin. The prose gives optional and internal dependencies, absence and origin-specific variants. `formula` is present on class A rows. The dynamic rows use angle-bracket placeholders as described in §3. A concrete identifier matching an open family is instantiated only if the specific registration runs. For a duplicated concrete spelling use the built-in record if present, otherwise the primary registration displayed in the extra table. The payload table records every event variant, including these collisions.

## 6. Derived example

`D(CA,alpha,alpha:2,%22)` with a normal creation client, no mouse event and item command `display-message`. All times below are epoch seconds, and all values are derived by substituting into §2 or §3. Double quotes in the value column delimit a JSON rendering of the literal output bytes (e.g. `"\\n"` means a backslash and an n). For layout values the single surrounding code span contains the raw JSON wire bytes.

- Sessions `alpha=$0` and `beta=$1` are the two members of group `team`, in that member queue order, next session id 2. Both link index 2 to `@7:work` and index 6 to `@9:notes`. `@7`'s reverse-link queue is `[alpha:2,beta:2]`. Alpha current 2, last-window queue [6]. Beta current 6, last-window queue [2]. Alpha link 6 has silence, beta link 2 has activity+bell, all other link alert bits zero. This respects links being separate records and alerts being set per link. `window.c:298`, `session.c:592`, `alerts.c:183`, `alerts.c:221`, `alerts.c:259`.
- One client attached to each, queue order CA then CB, named `/dev/pts/3`, `/dev/pts/4`. Both attached counts 1. Alpha directory `/srv/alpha`, created at 1700000000, active at 1700000040 and last attached at 1700000020. Marked find state is `(alpha,alpha:2,@7,%22)`. `format.c:571`, `format.c:3477`, `format.c:3486`, `format.c:3504`, `server.c:100`.
- Window `@7` is 80x24, cell pixels 9x18, activity 1700000042, window-size manual with request 80x24, pane-base-index 4. No zoom/saved root and no modal pane, border status off, no scrollbar reservation. Its live root is left-right with tiled `%21` rect (0,0,39,24), tiled `%22` rect (40,0,40,24) and floating `%23` rect (5,3,14,6), child order as listed. Each displayed pane rectangle matches its cell. Pane order [21,22,23], last-pane queue [21,23], z queue [23,22,21], active 22. `@9` has one tiled pane, %24. For %22 stored argv [sleep,1000], spawn cwd `/srv/alpha`, effective synchronize-panes 1, input enabled and no pipe. `window.c:1276`, `window.c:1293`, `layout.c:298`, `layout.c:420`, `layout-custom.c:343`, `format.c:3215`, `format.c:3417`.
- Automatic buffer `buffer0` contains the 7 bytes of `line<TAB>A<LF>` with creation time 1700000030. A newer named buffer `notes` is also stored. Pane-local `@tone=brown`, window-local `@tone=blue`, session-local `@tone=red`. The server global tree has no corresponding option. Alpha hides but retains `HIDDEN=secret`, and a removal marker masks global `GONE=some value`. `paste.c:119`, `paste.c:166`, `format.c:4624`, `format.c:4666`.

| Name | Output | Status | Rule source |
| --- | --- | --- | --- |
| `active_window_index` | `"2"` | DERIVED | `format.c:3086` |
| `last_window_index` | `"6"` | DERIVED | `format.c:3095` |
| `next_session_id` | `"$2"` | DERIVED | `format.c:2125` |
| `server_sessions` | `"2"` | DERIVED | `format.c:2852` |
| `session_active` | `"1"` | DERIVED | `format.c:2864` |
| `session_activity` | `"1700000040"` | DERIVED | `format.c:3486` |
| `session_activity_flag` | `"0"` | DERIVED | `format.c:2876` |
| `session_alert` | `"~"` | DERIVED | `format.c:602` |
| `session_alerts` | `"6~"` | DERIVED | `format.c:634` |
| `session_attached` | `"1"` | DERIVED | `format.c:2924` |
| `session_attached_list` | `"/dev/pts/3"` | DERIVED | `format.c:571` |
| `session_bell_flag` | `"0"` | DERIVED | `format.c:2892` |
| `session_created` | `"1700000000"` | DERIVED | `format.c:3495` |
| `session_format` | `"0"` | DERIVED | `format.c:2933` |
| `session_group` | `"team"` | DERIVED | `format.c:2942` |
| `session_group_attached` | `"2"` | DERIVED | `format.c:2953` |
| `session_group_attached_list` | `"/dev/pts/3,/dev/pts/4"` | DERIVED | `format.c:1179` |
| `session_group_list` | `"alpha,beta"` | DERIVED | `format.c:1146` |
| `session_group_many_attached` | `"1"` | DERIVED | `format.c:2964` |
| `session_group_size` | `"2"` | DERIVED | `format.c:2978` |
| `session_grouped` | `"1"` | DERIVED | `format.c:2989` |
| `session_id` | `"$0"` | DERIVED | `format.c:3001` |
| `session_last_attached` | `"1700000020"` | DERIVED | `format.c:3504` |
| `session_many_attached` | `"0"` | DERIVED | `format.c:3010` |
| `session_marked` | `"1"` | DERIVED | `format.c:3022` |
| `session_name` | `"alpha"` | DERIVED | `format.c:3034` |
| `session_path` | `"/srv/alpha"` | DERIVED | `format.c:3043` |
| `session_silence_flag` | `"1"` | DERIVED | `format.c:2908` |
| `session_stack` | `"2,6"` | DERIVED | `format.c:664` |
| `session_windows` | `"2"` | DERIVED | `format.c:3052` |
| `window_active` | `"1"` | DERIVED | `format.c:3108` |
| `window_active_clients` | `"1"` | DERIVED | `format.c:795` |
| `window_active_clients_list` | `"/dev/pts/3"` | DERIVED | `format.c:822` |
| `window_active_sessions` | `"1"` | DERIVED | `format.c:741` |
| `window_active_sessions_list` | `"alpha"` | DERIVED | `format.c:763` |
| `window_activity` | `"1700000042"` | DERIVED | `format.c:3520` |
| `window_activity_flag` | `"0"` | DERIVED | `format.c:3120` |
| `window_bell_flag` | `"0"` | DERIVED | `format.c:3132` |
| `window_cell_height` | `"18"` | DERIVED | `format.c:3158` |
| `window_cell_width` | `"9"` | DERIVED | `format.c:3167` |
| `window_end_flag` | `"0"` | DERIVED | `format.c:3176` |
| `window_flags` | `"*M"` | DERIVED | `format.c:3188` |
| `window_format` | `"0"` | DERIVED | `format.c:3197` |
| `window_height` | `"24"` | DERIVED | `format.c:3206` |
| `window_id` | `"@7"` | DERIVED | `format.c:3228` |
| `window_index` | `"2"` | DERIVED | `format.c:3237` |
| `window_last_flag` | `"0"` | DERIVED | `format.c:3246` |
| `window_layout` | `{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":39,"h":24,"x":0,"y":0,"l":0,"i":4,"I":"%21"},{"t":"p","w":40,"h":24,"x":40,"y":0,"a":true,"i":5,"I":"%22"},{"t":"p","w":14,"h":6,"x":5,"y":3,"l":1,"i":6,"z":0,"I":"%23"}]}}` | DERIVED | `format.c:859`, `layout-custom.c:343` |
| `window_visible_layout` | `{"V":2,"L":{"t":"h","w":80,"h":24,"x":0,"y":0,"c":[{"t":"p","w":39,"h":24,"x":0,"y":0,"l":0,"i":4,"I":"%21"},{"t":"p","w":40,"h":24,"x":40,"y":0,"a":true,"i":5,"I":"%22"},{"t":"p","w":14,"h":6,"x":5,"y":3,"l":1,"i":6,"z":0,"I":"%23"}]}}` | DERIVED | `format.c:883`, `layout-custom.c:343` |
| `window_linked` | `"1"` | DERIVED | `format.c:3258` |
| `window_linked_sessions` | `"1"` | DERIVED | `format.c:3281` |
| `window_linked_sessions_list` | `"alpha,beta"` | DERIVED | `format.c:711` |
| `window_manual_height` | `"24"` | DERIVED | `format.c:3215` |
| `window_manual_width` | `"80"` | DERIVED | `format.c:3417` |
| `window_marked_flag` | `"1"` | DERIVED | `format.c:3308` |
| `window_modal_pane` | `""` | DERIVED | `format.c:3320` |
| `window_name` | `"work"` | DERIVED | `format.c:3329` |
| `window_panes` | `"3"` | DERIVED | `format.c:3366` |
| `window_raw_flags` | `"*M"` | DERIVED | `format.c:3375` |
| `window_silence_flag` | `"0"` | DERIVED | `format.c:3384` |
| `window_stack_index` | `"0"` | DERIVED | `format.c:686` |
| `window_start_flag` | `"1"` | DERIVED | `format.c:3396` |
| `window_width` | `"80"` | DERIVED | `format.c:3408` |
| `window_zoomed_flag` | `"0"` | DERIVED | `format.c:3430` |
| `pane_active` | `"1"` | DERIVED | `format.c:2210` |
| `pane_at_bottom` | `"1"` | DERIVED | `format.c:1257` |
| `pane_at_left` | `"0"` | DERIVED | `format.c:2222` |
| `pane_at_right` | `"1"` | DERIVED | `format.c:2234` |
| `pane_at_top` | `"1"` | DERIVED | `format.c:1237` |
| `pane_bottom` | `"23"` | DERIVED | `format.c:2246` |
| `pane_flags` | `"*"` | DERIVED | `format.c:1095` |
| `pane_floating_flag` | `"0"` | DERIVED | `format.c:1104` |
| `pane_format` | `"1"` | DERIVED | `format.c:2429` |
| `pane_height` | `"24"` | DERIVED | `format.c:2438` |
| `pane_id` | `"%22"` | DERIVED | `format.c:2447` |
| `pane_index` | `"5"` | DERIVED | `format.c:2456` |
| `pane_input_off` | `"0"` | DERIVED | `format.c:2467` |
| `pane_last` | `"0"` | DERIVED | `format.c:2508` |
| `pane_left` | `"40"` | DERIVED | `format.c:2520` |
| `pane_marked` | `"1"` | DERIVED | `format.c:2529` |
| `pane_marked_set` | `"1"` | DERIVED | `format.c:2541` |
| `pane_modal_flag` | `"0"` | DERIVED | `format.c:1118` |
| `pane_pipe` | `"0"` | DERIVED | `format.c:2589` |
| `pane_right` | `"79"` | DERIVED | `format.c:2644` |
| `pane_start_command` | `"sleep 1000"` | DERIVED | `format.c:901` |
| `pane_start_command_list` | `"'sleep' '1000'"` | DERIVED | `format.c:913` |
| `pane_start_path` | `"/srv/alpha"` | DERIVED | `format.c:944` |
| `pane_synchronized` | `"1"` | DERIVED | `format.c:2667` |
| `pane_top` | `"0"` | DERIVED | `format.c:2688` |
| `pane_unzoomed_height` | `"24"` | DERIVED | `format.c:2706` |
| `pane_unzoomed_width` | `"40"` | DERIVED | `format.c:2744` |
| `pane_width` | `"40"` | DERIVED | `format.c:2782` |
| `pane_x` | `"40"` | DERIVED | `format.c:2791` |
| `pane_y` | `"0"` | DERIVED | `format.c:2800` |
| `pane_z` | `"2"` | DERIVED | `format.c:2809` |
| `pane_zoomed_flag` | `"0"` | DERIVED | `format.c:2820` |
| `buffer_created` | `"1700000030"` | DERIVED | `format.c:3454` |
| `buffer_full` | `"line\tA\n"` | DERIVED | `format.c:1513` |
| `buffer_name` | `"buffer0"` | DERIVED | `format.c:1495` |
| `buffer_sample` | `"line\\tA\\n"` | DERIVED | `format.c:1504` |
| `buffer_size` | `"7"` | DERIVED | `format.c:1528` |
| `command` | `"display-message"` | DERIVED | `cmd-queue.c:300` |
| `@tone` | `"brown"` | DERIVED | `format.c:4624` |
| `synchronize-panes` | `"1"` | DERIVED | `format.c:4635` |
| `window-size` | `"manual"` | DERIVED | `options.c:212` |
| `HIDDEN` | `"secret"` | DERIVED | `format.c:4666` |
| `GONE` | `""` | DERIVED | `format.c:4669` |
| `mouse_pane` | `""` | DERIVED | `format.c:2032` |

### Same window under beta's link

In `D(CB,beta,beta:2,%22)`, `window_id=@7`, `pane_id=%22`, `pane_marked=1` and `window_active_sessions_list=alpha` still hold. The link reads change to `window_active=0`, `window_last_flag=1`, `window_marked_flag=0`, `window_stack_index=1`, `window_flags=##!-`, `window_raw_flags=#!-`. Beta gives `session_alert=#!`, `session_alerts=2#!`, `session_stack=6,2`. All **DERIVED**. `format.c:602`, `format.c:634`, `format.c:664`, `format.c:686`, `format.c:763`, `format.c:2529`, `format.c:3108`, `format.c:3246`, `format.c:3308`, `window.c:1359`.

## 7. Lean state proposal

Use the target model's identities and preserve ordered collections as state. The format layer needs a view joining the find snapshot, layout cells and option trees by stable ids. Represent byte strings with the parser's byte type, type tags by an enum, and lookup results by a sum distinguishing absence, present bytes including empty, and native time prior to final rendering. An extra map supports replacement, string-only merge and a lazy resolver on non-A observations. Represent C width/narrowing when doing geometry or rendering counters. `Tmuxspec/Find/Types.lean:5`, `Tmuxspec/Find/Types.lean:74`, `format.c:153`, `format.c:4252`, `format.c:4384`, `format.c:4610`.

| Model piece | Reuse | Add for this proposal |
| --- | --- | --- |
| Server, session and links | Find has session/window/client registries and marked state, session id/name/stamp/attached count, current and last links, and links keyed by index. `Tmuxspec/Find/Types.lean:50`, `Tmuxspec/Find/Types.lean:56`, `Tmuxspec/Find/Types.lean:87`. | Add the next session allocation counter, session creation and last-attached stamps and cwd, group name plus ordered membership, per-link bell/activity/silence and the window's reverse-link **insertion order**. Keep both stored attached count and ordered client projection (name/session, already modeled) for the different attachment queries. Retain exact marked link identity, and distinguish a re-created link at the same index if stale marks are represented. `session.c:137`, `session.c:530`, `session.c:592`, `tmux.h:1510`, `window.c:298`, `format.c:602`, `format.c:711`, `format.c:3495`, `format.c:3504`, `cmd-find.c:684`. |
| Window and pane geometry | Find has signed rect offsets, pane order, active/last/z lists, modal, visibility/floating, window dimensions and index/status configuration. Layout has an ordered tiled tree, local pane allocation, manual size, pane order and preset state. V1 checksum/emission pieces are present. `Tmuxspec/Find/Types.lean:12`, `Tmuxspec/Find/Types.lean:24`, `Tmuxspec/Find/Types.lean:36`, `Tmuxspec/Layout/Run.lean:12`, `Tmuxspec/Layout/Run.lean:53`, `Tmuxspec/Layout/Str.lean:38`. | Global window/pane identity across multiple layout roots. Store live and saved roots and pane-to-cell associations with signed stored offsets, cell flags and floating leaves. The pane order still includes panes hidden from the live root. Keep live post-decoration pane rect and explicitly relate to Find raw/full via its conventions. Add window pixel cell size, activity, manual dimensions as stored and effective window-size option, window zoom bit and pane zoom/float-over-zoom bits. Add effective scrollbar mode and per-pane style width/pad plus three decoration observations (base alternate, head mode hides pane status, active head mode hides scrollbars). Those booleans suffice without storing terminal contents. V2 exact writer plus legacy projection of mixed layouts required. `window.c:438`, `window.c:445`, `window.c:1000`, `window.c:1048`, `window.c:1395`, `window.c:1448`, `window.c:2602`, `window.c:2930`, `layout.c:420`, `layout-custom.c:284`, `layout-custom.c:312`, `layout-custom.c:343`, `layout-custom.c:446`, `format.c:2706`, `format.c:2744`, `format.c:3215`, `format.c:3417`. |
| Pane command configuration | Find already carries a PTY presence projection, separate from the actual child process. `Tmuxspec/Find/Types.lean:24`. | Stored spawn argv and optional spawn cwd, input-disabled and pipe-open bits. Read option inheritance from the pane/window option tree instead of flattening independent local and effective option stores. `format.c:901`, `format.c:913`, `format.c:944`, `format.c:2467`, `format.c:2589`, `format.c:2667`. |
| Options, environment and paste | Options has catalog/renames, six scope kinds, scalar/array and canonical indexed/text keys, conversion interfaces, and preprinted command scalar. Parser already models byte-based command printing and escaping. `Tmuxspec/Options/Types.lean:17`, `Tmuxspec/Options/Types.lean:44`, `Tmuxspec/Options/Types.lean:75`, `Tmuxspec/Options/Types.lean:99`, `docs/parse.md:16`. | Add format-specific inherited probe order and rendering mode, ordered local option/array projections, option-display row metadata including origin and selected array key, and a monitor descriptor for its serialized row value. Add global/session environments with optional value and hidden bit, plus a supplied creation-client env when that loop is used. Model paste name, length/raw bytes, creation time, automatic bit and order. Use the same UTF-8/vis support as parser escaping with the paste flags. Hook fire stats and dynamic event bodies may be supplied. `format.c:4624`, `format.c:4666`, `format.c:5603`, `format.c:5686`, `cmd-show-options.c:184`, `hooks.c:447`, `paste.c:62`, `paste.c:119`, `paste.c:342`. |
| Format input | A find state and option target can supply refs. `Tmuxspec/Find/Types.lean:79`, `Tmuxspec/Options/Types.lean:93`. | Independent creator and format client refs, explicit session/link/pane arguments, separate resolved window/paste ref and original type, item/event snapshot, flags/tag, and row-producer state (option rows, loop enumeration and positions, local inherited-scope distinctions). Include legacy layout capability of creator as a supplied bit. Preserve byte-order traversal and required ordering information for loop sort vectors, including client list eligibility bits and current-screen titles as supplied sort inputs where needed. `format.c:172`, `format.c:859`, `format.c:4271`, `format.c:5232`, `format.c:5603`, `format.c:6981`. |

Implement pure A queries first. For B give a host/build snapshot (pid, uid/name, hostname, socket path, version/SIXEL, start time) and clock/local-time formatting for time modifiers. For C use a supplied per-pane observation, including distinct base/current screen and optional copy-mode/event read outputs, or explicit outside for a needed observation. D uses supplied per-client fields/state (tty and peer data, event and viewport data) where the graph projection alone is insufficient. E can inject named extras from real command/event/UI entry points as typed row input or mark unsupported producers outside. The compile-time mode template strings are deterministic E constants. A missing context object is ordinary absent per the callback rule. An unmodeled observation on a present object is outside unless given. Under this decomposition A callbacks are functions of the modeled snapshot plus the explicit format context, without reads of a live OS or a terminal grid. `format.c:537`, `format.c:958`, `format.c:1279`, `format.c:1541`, `format.c:1818`, `format.c:859`, `format.c:3513`, `format.c:3529`, `format.c:4515`, `format.c:4610`, `format.c:7070`.
