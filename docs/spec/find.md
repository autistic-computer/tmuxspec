# tmux 3.8 target resolution

Contract for the upstream source at commit `7f2a35ad3321f9ba57a1062ca73b1f3ff26aca53`, cited as `file:line` (pin recorded in `NOTICE.md:7`). Input is the byte string delivered to the resolver after command argument parsing. The separator scan, comparisons and diagnostic substitutions operate on NUL-terminated strings. Target type controls bare-token interpretation and mouse handling. A successful session, window or pane lookup can return all four object references, regardless of that type. `cmd-queue.c:512–529`, `cmd-find.c:1028–1055`, `cmd-find.c:1069–1117`, `cmd-find.c:1163–1242`.

## State and constructors

| Field | Meaning |
| --- | --- |
| `flags` | Find bitmask. It initially has the supplied bits, with `QUIET` added by target resolution for `CANFAIL`. Splitting can add exact-match bits. |
| `current` | Temporary reference to the chosen default find state while resolving. Cleared on either normal exit from `cmd_find_target`. |
| `s` | Session reference, possibly null. |
| `wl` | Winlink reference, possibly null. A winlink is a particular link within a session, with its own index. Multiple links can name the same window. |
| `w` | Window reference, possibly null. |
| `wp` | Pane reference, possibly null. |
| `idx` | Independent signed integer, initially `-1` after clear. It can hold a destination slot, the index of a particular winlink, or a value copied from the default. |

`tmux.h:1970–1994`, `window.c:198–221`, `cmd-find.c:664–671`, `cmd-find.c:953–955`, `cmd-find.c:1119–1127`, `cmd-find.c:1237–1258`.

The flag abbreviations below omit `CMD_FIND_`.

| Flag | Value | Effect |
| --- | --- | --- |
| `PREFER_UNATTACHED` | `0x01` | Session ranking prefers zero attached clients. `cmd-find.c:134–147` |
| `QUIET` | `0x02` | Suppresses the guarded lookup diagnostics listed below. `cmd-find.c:1002–1005`, `cmd-find.c:1050–1064`, `cmd-find.c:1156–1161`, `cmd-find.c:1260–1273` |
| `WINDOW_INDEX` | `0x04` | Enables destination index semantics and rejects a parsed pane. `cmd-find.c:398–408`, `cmd-find.c:447–460`, `cmd-find.c:1156–1160`, `cmd-find.c:1237–1242` |
| `DEFAULT_MARKED` | `0x08` | Puts a valid mark first in default selection. `cmd-find.c:991–1001` |
| `EXACT_SESSION` | `0x10` | Ends session lookup before prefix and pattern. `cmd-find.c:271–296` |
| `EXACT_WINDOW` | `0x20` | Skips window offsets, special characters, prefix and pattern. `cmd-find.c:372–422`, `cmd-find.c:447–484` |
| `CANFAIL` | `0x40` | Adds `QUIET` and returns 0 from the recoverable error path. `cmd-find.c:953–955`, `cmd-find.c:1244–1251` |

Bit values and enum order `PANE = 0`, `WINDOW = 1`, `SESSION = 2` come from `tmux.h:1970–1994`.

- `cmd_find_clear_state(fs, flags)` zeroes everything, then assigns the flags and sets `idx = -1`. `cmd_find_copy_state(dst, src)` overwrites just `s, wl, idx, w, wp`. `cmd_find_empty_state` is true exactly when the four object references are null. The index, flags and current pointer play no part in emptiness. `cmd-find.c:662–680`, `cmd-find.c:707–716`.
- `cmd_find_valid_state` first requires all four references. Then the session must be alive. A scan of that session's winlinks must encounter the very same `wl` with `wl->window == w`. The code explicitly checks `wl->window == w` again and requires `window_has_pane(w, wp)`, which is identity membership in the window's pane list. `idx`, flags, current pointer, actual session current window, pane activity, visibility and membership in the global pane tree play no part. A stale winlink can fail even when a new link has the same index and window. `cmd-find.c:682–705`, `session.c:54–68`, `window.c:637–647`.

All constructors start from a clear with the supplied flags, directly or by delegation. Below, `active` means the selected window's active pane and `curw` the selected session's current winlink. The void constructors and the attached-client branch assume the object and any link they dereference exist. They do not validate their result. `cmd-find.c:741–936`.

| `cmd_find_from_…` | Assignments and outcome after clear |
| --- | --- |
| `session(s)` | `s, wl = s.curw, w = wl.window, wp = active`, `idx = -1`. Void. `cmd-find.c:741–753` |
| `winlink(wl)` | `s = wl.session, wl, w = wl.window, wp = active`, `idx = -1`. Void. `cmd-find.c:755–767` |
| `session_window(s,w)` | Sets `s,w`, then best winlink in that session sets `wl,idx`. On success sets `wp = active` and returns 0. If no link, clears again and returns −1. `cmd-find.c:769–786` |
| `window(w)` | Sets `w`, runs best session with window (which already finds a link), then best winlink a second time. On success sets `wp = active` and returns 0. Failure of either call clears again and returns −1. `cmd-find.c:788–807` |
| `winlink_pane(wl,wp)` | `s = wl.session, wl, idx = wl.idx, w = wl.window, wp` as supplied. Void, with no membership check. `cmd-find.c:809–823` |
| `pane(wp)` | Calls `from_window(wp.window)`. Propagates its cleared −1 result or replaces `wp` with the supplied pane and returns 0. `cmd-find.c:825–835` |
| `nothing` | Best valid session over all sessions using the supplied flags. If none, clears again and returns −1. Otherwise sets `s, wl = curw, idx = wl.idx, w = wl.window, wp = active` and returns 0. `cmd-find.c:837–855` |
| `mouse(m)` | Invalid event returns −1 after the initial clear. Otherwise `cmd_mouse_pane` supplies `wp,s,wl`. If `wp` is null, clears again and returns −1. On success sets `w = wl.window`, leaves `idx = -1` and returns 0. The active-pane retry in explicit mouse target resolution is a separate path. `cmd-find.c:857–875`, `cmd-find.c:1028–1055` |
| `client(c)`, null | Delegates to `from_nothing`, including its failure behavior. `cmd-find.c:883–885` |
| `client(c)`, `c.session` present | Clears and reads the active pane of the client's session current window. If null, calls `from_session` and still returns 0. Otherwise sets `s = c.session, wl = curw, w = wl.window, wp = active` and returns 0. Both paths leave `idx = -1`. `cmd-find.c:887–902` |
| `client(c)`, no attached session | Clears, looks for the containing pane, then tries best session with that pane's window. With no pane or on failure delegates to `from_nothing`. On success replaces `wl,w,wp` with the selected session's current winlink, its window and its active pane. Retains `s` and the `idx` assigned for the **containing** window by the earlier best-winlink routine. Returns 0. `cmd-find.c:225–246`, `cmd-find.c:903–936` |

`cmd_find_log_state` is debugging output. With the caller's prefix it reports session ID/name or none, link index plus a window-equality bit and window ID/name when the link exists or `wl=none`, pane ID or none, and `idx` or none for `-1`. The target entry also logs type, original target (null rendered as `none`), item pointer and its incoming effective flags, then logs nonempty parsed pieces, current's origin and the final state or error. These calls supply no input to resolution. `cmd-find.c:718–739`, `cmd-find.c:953–986`, `cmd-find.c:991–1001`, `cmd-find.c:1145–1154`, `cmd-find.c:1244–1258`.

## Selection of sessions, winlinks and clients

- `cmd_find_inside_pane(c)` returns null for a null client. Scan the global pane tree by ascending pane ID and stop at the first pane with `fd != -1` and byte-exact `pane.tty == c.ttyname`. If none, look up `TMUX_PANE` in this client's environment and pass a present entry's value to the pane-ID string helper. The environment route imposes no FD, TTY, visibility or membership filter of its own. A reference-held pane can still appear in the global tree after its window loses all session links. A present environment entry is assumed to have a readable value when passed to the ID helper. `cmd-find.c:78–100`, `cmd-find.c:917–924`, `window.c:204–210`, `window.c:1411–1433`, `environ.c:100–108`, `compat/tree.h:728`.
- `cmd_find_session_valid(s)` requires `session_alive(s)`, a current link, its window and the window's non-null active pane. `session_alive` is session object identity membership in the global sessions tree. This predicate is used by the best-session scan, while explicit session lookup uses its own rules. `cmd-find.c:150–187`, `cmd-find.c:264–324`, `session.c:54–68`.
- `cmd_find_session_better(s, than, flags)` always accepts a candidate when the incumbent is missing. Under `PREFER_UNATTACHED`, compare the zero/nonzero attached count first, with zero winning. Otherwise or within the same attachment class, the strictly later `activity_time` wins (timeval, seconds then microseconds). Equal times in the same class keep the incumbent. `cmd_find_best_session` skips invalid sessions and keeps the first on a tie. A supplied non-null list is scanned in array order for exactly its supplied length. A null list means scan the entire global tree in bytewise `strcmp` name order. No valid candidate yields null. `cmd-find.c:132–188`, `session.c:40–45`, `compat/tree.h:728`.
- With `w` set, `cmd_find_best_session_with_window(fs)` gathers sessions for which `session_has(s,w)` holds, in the same global name order. Here `session_has` is existence of a backlink from that window to the session. If the list is empty return −1 without assigning `s`. Otherwise set `s` to the best valid candidate with `fs.flags`, fail if null, then return best-winlink's result. The queue's current session, the client's attachment identity and which candidate has that window as its current window do not affect this ranking. `cmd-find.c:190–218`, `session.c:365–376`.
- With `s,w` set, `cmd_find_best_winlink_with_window(fs)` prefers the session's current link if it points to `w`. Otherwise take the first matching winlink in index order. On success set `wl` and `idx = wl.idx` and return 0. If no link, return −1 without assigning either. `cmd-find.c:220–247`, `window.c:197–201`, `compat/tree.h:728`.
- `cmd_find_client_better(c, than)` accepts a candidate when the incumbent is missing or its activity time is strictly later than the incumbent's. `cmd_find_best_client(s)` takes a non-null session. With `s.attached != 0` it restricts candidates to that session. With zero it considers all clients with a session. It always skips clients with no session and scans in global client queue order, keeping the first on equal times. No candidate yields null. There is no dead-client or session-validity filter in this scan. `cmd-find.c:102–130`, `compat/queue.h:436`.

## Target decision procedure

### Default and whole-string forms

1. If `CANFAIL` is set, add `QUIET`. Clear the result using these effective flags. Choose a default even for a fully qualified target. First use the global marked state if `server_check_marked()` is true and `DEFAULT_MARKED` is set. Otherwise use the queue item's `state.current` if valid. Otherwise use `from_client` with the **item's client** and effective flags. If it fails, take the `no current target` error path. If this selected default fails `cmd_find_valid_state`, call `fatalx("invalid current find state")`. The mark is itself checked by `cmd_find_valid_state`. `server_set_marked` clears with flags 0 and assigns the supplied session, link and pane, and the link's window if present, leaving `idx = -1`. `server_clear_marked` clears with flags 0. `cmd-find.c:953–955`, `cmd-find.c:988–1008`, `cmd-queue.c:157–162`, `cmd-queue.c:199–204`, `server.c:66–103`.
2. Null target or zero-length target takes the current branch. Copy the selected default's five result fields. With `WINDOW_INDEX` force `idx = -1`. This can return a default's nonactive pane or an index distinct from its link's index. `cmd-find.c:1010–1012`, `cmd-find.c:1237–1242`.
3. Exact whole string `@`, `{active}` or `{current}` requires an item client with a session. If missing, emit `no current client` unconditionally and take the error exit. Otherwise take that client's session's current link, its window and that window's active pane. The code sets `wl,wp,w` only, leaving **`s = NULL, idx = -1`**. This is return 0 despite failing the validity predicate. Same branch for all three requested types. `cmd-find.c:989–990`, `cmd-find.c:1014–1026`, `cmd-find.c:688–689`.
4. Exact whole string `=` or `{mouse}` uses the queue item's event. For type pane first call `cmd_mouse_pane(m,&s,&wl)`. On success set `w = wl.window` and finish that branch. On failure run the window/session branch. For window or session go directly to `cmd_mouse_window(m,&s)`. If the returned `wl` is null but `s` was supplied, use `s.curw`. For a non-null link set `w = wl.window, wp = w.active`. All three types require a non-null `wp` for success. Otherwise take the `no mouse target` error path. Successful mouse resolution leaves `idx = -1`. `cmd-find.c:989–990`, `cmd-find.c:1028–1056`, `cmd-queue.c:192–197`.
5. Exact whole string `~` or `{marked}` copies the mark's five result fields if `server_check_marked()` succeeds. Otherwise take the `no marked target` error path. This branch precedes split processing, so it can return a pane under `WINDOW_INDEX` and preserves the mark's index. The mouse aliases bypass the parsed-pane check too. `cmd-find.c:1028–1067`, `cmd-find.c:1156–1160`, `server.c:98–103`.

Mouse helper contract. `cmd_mouse_window` first checks event validity and that `m.s` is different from `-1` and names an existing session. With `m.w = -1` take its current link. Otherwise look up `m.w` globally. A missing global window returns null **before** assigning the session output. An existing window uses the first link to it in index order in the mouse session. The routine writes the session output even if this link search returns null. Thus a globally existing but unlinked window allows the fallback to current, while an unknown global window prevents it. `cmd_mouse_pane` first calls this helper. With a link and `m.wp = -1` take its active pane. Otherwise require a global pane ID and membership in the linked window. A non-null modal pane requires that candidate to equal the modal pane. It assigns the link output only after the pane checks. With an active-pane candidate of null and no modal pane it can write the link and return null. The window/session retry in `cmd_find_target` uses the active pane directly. `cmd.c:793–841`, `window.c:213–224`, `cmd-find.c:1031–1054`.

### Split, exact flags and aliases

Copy the original string. Split at its **first colon** if it has one. Find the **first period after that colon**, or the first period in the whole string when there is no colon. Split at that period too. A period before a colon stays in the session part. Extra separators stay in the substrings. There is no escape or whitespace trim in this scan. Both `only` booleans start at 0. Assign as follows before stripping or discarding any pieces. `cmd-find.c:949–951`, `cmd-find.c:1069–1117`.

| Separators | Raw pieces | `window_only,pane_only` |
| --- | --- | --- |
| Colon and following period | `session:window.pane` | 1, 1 |
| Colon only (including period only before it) | `session:window` | 1, 0 |
| Period, no colon | `window.pane` | 0, 1 |
| Neither, first byte `$` | Whole string is session | 0, 0 |
| Neither, first byte `@` | Whole string is window | 0, 0 |
| Neither, first byte `%` | Whole string is pane | 0, 0 |
| Neither, any other first byte | Whole string goes to the requested type (session, window or pane) | 0, 0 |

Strip one leading `=` from a present session part and OR `EXACT_SESSION` into `fs.flags`. Independently do the same with a window part and `EXACT_WINDOW`. There is no pane exact flag and no reclassification based on the byte exposed by stripping. Then convert all empty pieces to absent. The exact flags and the two `only` values survive elimination of a piece. Next map each present piece with its own table. `cmd_find_map_table` uses the first whole-string `strcmp` hit or returns the original piece. Mapping runs with exact mode enabled too. Fallback lookups reuse the already processed piece, with no resplit, remap or new exact prefix removal. `cmd-find.c:249–260`, `cmd-find.c:1119–1143`, `cmd-find.c:340–354`, `cmd-find.c:531–545`.

| Table | All entries |
| --- | --- |
| Session | Empty. `cmd-find.c:48–50` |
| Window | `{start}` → `^`, `{last}` → `!`, `{end}` → `$`, `{next}` → `+`, `{previous}` → `-`. `cmd-find.c:51–58` |
| Pane | `{last}` → `!`, `{next}` → `+`, `{previous}` → `-`. `{top}`, `{bottom}`, `{left}`, `{right}`, `{top-left}`, `{top-right}`, `{bottom-left}`, `{bottom-right}` lose braces. `{up-of}`, `{down-of}`, `{left-of}`, `{right-of}` map to themselves. `cmd-find.c:59–76` |

### Dispatch after parsing

If a pane part remains and `WINDOW_INDEX` is set, take the `can't specify pane here` error path before any lookup. Otherwise use this table in order. Here S/W/P indicate a present piece. Each named lookup below stands for the `cmd_find_get_…` function. If a session piece is present, always resolve it first, reporting the session error on failure. Every subsequent failed lookup reports the error for the **piece being dispatched**, even when the helper tried other kinds internally. `cmd-find.c:1156–1235`, `cmd-find.c:1260–1273`.

| S | W | P | Calls and completion after the pane check |
| --- | --- | --- | --- |
| Yes | No | No | `session(S)` then session current link/window and active pane. Set `idx = -1`. `cmd-find.c:1163–1176` |
| Yes | Yes | No | `session(S)`, then `window_with_session(W)`. If `wl` exists, set `wp` to its window's active pane. `cmd-find.c:1163–1167`, `cmd-find.c:1178–1186` |
| Yes | No | Yes | `session(S)`, then `pane_with_session(P)`. `cmd-find.c:1163–1167`, `cmd-find.c:1188–1194` |
| Yes | Yes | Yes | `session(S)`, `window_with_session(W)`, then `pane_with_window(P)`. `cmd-find.c:1163–1167`, `cmd-find.c:1196–1205` |
| No | Yes | Yes | `window(W, window_only)`, then `pane_with_window(P)`. `window_only = 1` with a colon, 0 without. `cmd-find.c:1083–1096`, `cmd-find.c:1208–1217` |
| No | Yes | No | `window(W, window_only)` (1 with colon, 0 without), then set `wp` to the link's window's active pane if `wl` exists. `cmd-find.c:1083–1117`, `cmd-find.c:1219–1227` |
| No | No | Yes | `pane(P, pane_only)` (1 with a period separator, 0 for bare input). `cmd-find.c:1083–1117`, `cmd-find.c:1229–1235` |
| No | No | No | Current branch, identical result-field copying and index reset to the null or empty target. `cmd-find.c:1237–1242` |

In the ordinary cases a session-only target supplies its current link, window and active pane with index −1. A resolved window supplies its link, window and active pane, usually with the resolved link index. A resolved pane supplies the pane and its window, link and session, with the chosen or inherited index. The exact branch matters. For example, a bare session name that succeeds through a window fallback has its current link's index with index mode off. A current-state copy retains the independently stored index with index mode off. Final success clears `current`, logs and returns 0 without a new validity check. `cmd-find.c:347–354`, `cmd-find.c:523–545`, `cmd-find.c:559–574`, `cmd-find.c:1163–1258`.

### Errors and retained state

| Exact message passed to reporting | Trigger and substitution |
| --- | --- |
| `no current target` | No valid marked/queue default was selected and the client constructor failed. Guarded by `QUIET`. `cmd-find.c:991–1005` |
| `invalid current find state` | Chosen default failed validation. Fatal even with `QUIET` or `CANFAIL`. `fatalx` logs with prefix `fatal: ` and exits 1. `cmd-find.c:1007–1008`, `log.c:155–165` |
| `no current client` | Whole-string active/current alias with no item client or no attached session. Always reported. Also used by current-client lookup with an item and `quiet = 0` if no client was found. `cmd-find.c:1014–1020`, `cmd-find.c:1278–1304` |
| `no mouse target` | Mouse alias branch finishes with null pane. Guarded by `QUIET`. `cmd-find.c:1050–1054` |
| `no marked target` | Explicit mark alias and mark fails current validity test. Guarded by `QUIET`. `cmd-find.c:1058–1064` |
| `can't specify pane here` | Nonempty parsed pane and `WINDOW_INDEX`. Guarded by `QUIET`. `cmd-find.c:1156–1161` |
| `can't find session: %s` | Session lookup for the session piece failed. `%s` is that piece after exact-prefix removal and table mapping. Guarded by `QUIET`. `cmd-find.c:1119–1143`, `cmd-find.c:1163–1167`, `cmd-find.c:1260–1263` |
| `can't find window: %s` | Dispatched window lookup failed. Substitute the processed window piece, including any table replacement such as `!`. Guarded by `QUIET`. `cmd-find.c:1119–1143`, `cmd-find.c:1178–1227`, `cmd-find.c:1265–1268` |
| `can't find pane: %s` | Dispatched pane lookup failed. Substitute the processed pane piece, including any table replacement such as `top-left`. This preserves the leading `=` of a pane. Guarded by `QUIET`. `cmd-find.c:1129–1143`, `cmd-find.c:1188–1235`, `cmd-find.c:1270–1273` |
| `can't find client: %s` | Explicit `cmd_find_client` search failed with `quiet = 0`. Substitute the client string with at most one trailing colon removed. `cmd-find.c:1307–1348` |

At the common error exit, clear only `current`, free the split copy and return −1, or 0 under `CANFAIL`. A return from this exit keeps all other fields as last written. In particular a failed helper can leave a known session, a current window, the first of several ambiguous links, or a pane from the wrong window. Quiet normally affects diagnostics alone. `CANFAIL` adds quiet and changes the status. The active/current aliases' unconditional diagnostic survives both flags. A queue caller clears the entire output with flags 0 only on a nonzero target resolver return. `cmd-find.c:388–395`, `cmd-find.c:464–475`, `cmd-find.c:591–598`, `cmd-find.c:953–955`, `cmd-find.c:1014–1020`, `cmd-find.c:1244–1273`, `cmd-queue.c:524–529`.

The message strings above are the resolver's exact `cmdq_error` payloads. Queue delivery logs the payload. With no item client it adds a config cause before config finishes, otherwise a server message, with a source filename/line when present. With an unattached or control client it logs a named server message, sanitizes for a non-UTF-8 client, sends via control output or file error and sets the client's return value to 1. For an attached non-control client it uppercases the first byte for the status message. `cmd-queue.c:837–886`.

## Lookup routines in trial order

All routines in this section report status 0 or −1 to their caller. Their fields are updated in place, including intermediate assignments before failure. For the rules below, `strtonum` means a base-ten conversion of the entire NUL-terminated input after optional leading whitespace and optional sign, with at least one digit, no trailing bytes (including whitespace), and inclusive range checking. Leading zeroes do not imply octal. The bundled function calls `strtoll(...,10)`, rejects a remainder and checks overflow and the requested bounds. The build can use a working system `strtonum`. Number error strings from that helper are tested for presence and never reported by the resolver. Ranges use the C `INT_MAX` and `UINT_MAX` (2,147,483,647 and 4,294,967,295 for 32-bit `int`). The three ID-string helpers require their sigil then apply this conversion with bounds 0 to `UINT_MAX` and look up that ID. They return null for a bad suffix or missing ID. A sign among the suffix bytes is allowed if conversion and bounds accept it. `compat/strtonum.c:30–67`, `configure.ac:197–205`, `session.c:80–107`, `window.c:378–399`, `window.c:1411–1433`, `cmd-find.c:389–395`, `cmd-find.c:447–460`, `cmd-find.c:629–652`.

### Session

`cmd_find_get_session(fs, piece)` fills `s`. `cmd-find.c:262–324`.

1. First byte `$` commits to ID lookup. Assign the helper's result to `s`, then return success iff it exists. `cmd-find.c:271–277`.
2. Assign the exact-name lookup to `s`. A hit succeeds immediately. Otherwise look for a client by passing the same piece to `cmd_find_client(NULL,piece,1)`. If an attached client matches, use its session. Neither search is gated on `EXACT_SESSION`. `cmd-find.c:279–293`, `session.c:40–45`, `session.c:70–78`.
3. If `EXACT_SESSION`, fail. Otherwise scan the sessions in name order for bytewise name prefix. The second hit fails immediately. A unique hit succeeds. Only with zero prefix hits, scan again for `fnmatch(piece, name, 0) == 0`. The second pattern hit fails immediately, a unique hit succeeds, and no hit fails. These tests do not use session ranking or `cmd_find_session_valid`. `cmd-find.c:291–324`, `session.c:40–45`.

### Window

`cmd_find_get_window(fs, piece, only)` handles a window piece with no explicit session. `cmd-find.c:326–357`.

1. First byte `@` commits to global lookup, sets `w`, fails if missing and otherwise returns best-session-with-window's status. That helper fills `s,wl,idx` on success. `cmd-find.c:332–338`, `cmd-find.c:190–247`.
2. Otherwise set `s = current.s` and try `cmd_find_get_window_with_session`. This uses that session's live `curw`, which can differ from `current.wl`. Return on success. `cmd-find.c:340–345`, `cmd-find.c:374–379`.
3. On **any** failure of that inner lookup, if `only = 0` then try `cmd_find_get_session` on the same piece. On its success set `wl = s.curw, w = wl.window`, and set `idx = wl.idx` only with `WINDOW_INDEX` off. Index mode leaves the existing `idx` (−1 on this dispatch path). Otherwise fail. An inner duplicate, malformed offset or unavailable special window is eligible for this fallback. `EXACT_WINDOW` only constrains the inner window lookup, while the session fallback uses the effective `EXACT_SESSION` bit. `cmd-find.c:347–357`, `cmd-find.c:291–296`, `cmd-find.c:389–445`, `cmd-find.c:464–480`, `cmd-find.c:989–990`.

`cmd_find_get_window_with_session(fs, piece)` takes `s` as given. It begins by setting `wl = s.curw, w = wl.window` and leaves `idx` as it was. The successful link-selection cases below set `wl,w,idx` to the link, its window and its index (with the ID case setting `w` before selecting the link). `cmd-find.c:359–387`, `cmd-find.c:389–514`.

1. First byte `@` commits to global ID lookup. Assign `w`, require it to exist and `session_has(s,w)`, then return best winlink in this session. Runs in exact and index modes. Failure of the ID or membership test returns immediately. `cmd-find.c:381–387`.
2. With exact mode off, first byte `+` or `-` enters offset lookup. A sign alone means 1. Otherwise parse the suffix with bounds 1 to `INT_MAX`. The suffix is parsed independently of the first sign, so `++2` and `-+2` are valid offsets. Bad suffix returns −1 immediately. With `WINDOW_INDEX` calculate `s.curw.idx ± n` as a numeric slot and keep initial `wl,w`. Fail immediately if adding would exceed `INT_MAX` or subtracting would go below zero. An existing link at the computed slot plays no part. Without index mode, call the next/previous-by-number helper on `s.curw`. These step across actual links by ascending/descending index and wrap to min/max at the end. A returned link succeeds and provides its own index. If the helper returns null, the routine continues. `cmd-find.c:389–419`, `window.c:324–356`.
3. With exact mode off, recognize whole `!`, `^`, `$` in that order. Take respectively the head of `s.lastw`, the min-index winlink, the max-index winlink. A null link fails immediately. Otherwise return that link, including its index in index mode. A bare `$` is routed to the session part by the splitter. A window part such as `:$` reaches this rule. `cmd-find.c:421–445`, `cmd-find.c:1083–1103`.
4. If the first byte is neither `+` nor `-`, try an index in 0 to `INT_MAX` even in exact mode. Successful conversion assigns `wl` from the lookup at that index. A hit sets `w,idx` and succeeds. A miss with `WINDOW_INDEX` stores the parsed index and succeeds with **`wl = NULL, w = s.curw.window, wp = NULL`** as seen through target dispatch. A miss without index mode, or invalid conversion, continues to names. `cmd-find.c:374–379`, `cmd-find.c:447–462`, `cmd-find.c:1178–1186`, `cmd-find.c:1219–1227`.
5. Reset `wl` to null and scan links in index order for exact bytewise window name. A second matching **link** fails immediately even when it names the same window. A unique hit sets `w,idx` from that link and succeeds. With no hit and `EXACT_WINDOW` set, fail. Thus exact mode permits ID and numeric-index syntax and treats tokens such as `+0` as candidate exact names. `cmd-find.c:372–398`, `cmd-find.c:447–481`.
6. Repeat the same reset/unique-link scan for bytewise name prefix. Only if no prefix hit, repeat for `fnmatch(piece, wl.window.name, 0) == 0`. First ambiguous stage fails here. A unique result sets `w,idx` and succeeds, and exhaustion fails. No recency ranking resolves these ambiguities. `cmd-find.c:483–514`.

### Pane

`cmd_find_get_pane(fs, piece, only)` handles a pane piece with no session or window piece. `cmd-find.c:516–548`.

1. First byte `%` commits to global pane ID lookup. Assign `wp` and fail if missing. With a pane, set `w = wp.window` and return best-session-with-window's status, filling `s,wl,idx` on success. This branch imposes no pane membership test beyond finding the global ID and its containing window's link. `cmd-find.c:522–529`.
2. Otherwise copy `s,wl,idx,w` from the temporary default. Try `cmd_find_get_pane_with_window` in that window and return on success. Any offsets and neighbors use the **window's active pane**, even if the default stores a different pane. `cmd-find.c:531–539`, `cmd-find.c:601–643`.
3. If that failed and `only = 0`, try `cmd_find_get_window(fs,piece,0)` on the same processed string, including its session fallback. On success use that window's active pane, otherwise fail. This can make a bare numeric token a window name or index after it misses as a pane index. `cmd-find.c:541–548`, `cmd-find.c:326–357`.

`cmd_find_get_pane_with_session(fs, piece)` takes `s` as given. First byte `%` commits to global pane ID lookup, assigns `wp`, fails if missing, then sets `w = wp.window` and returns best-winlink-in-this-session's result. Thus this spelling can find a pane in a noncurrent window of the given session. Otherwise set `wl = s.curw, idx = wl.idx, w = wl.window` and return `cmd_find_get_pane_with_window`'s result. There is no fallback to interpreting the pane text as a window or session here. `cmd-find.c:550–575`.

`cmd_find_get_pane_with_window(fs, piece)` takes `w` as given and writes `wp`. It has no exact-mode switch. `cmd-find.c:577–660`.

1. First byte `%` commits to global pane ID lookup. Assign `wp`, fail if missing or `wp.window != w`, otherwise succeed. This checks the pane's owning window pointer. `cmd-find.c:591–599`.
2. Whole `!` assigns the first element of `w.last_panes`. Whole `{up-of}`, `{down-of}`, `{left-of}`, `{right-of}` call the corresponding `window_pane_find_*` helper on `w.active` and assign its answer. Each of these five exact spellings returns immediately, succeeding iff the resulting pane is non-null. The directional helper owns geometry, edge wrapping, candidate choice and tie behavior. Its contract here is to return the selected neighbor or null. `cmd-find.c:601–627`, `window.c:2170–2187`, `window.c:2215–2442`.
3. First byte `+` or `-` tries a pane offset. The same default of 1 and suffix range 1 to `INT_MAX` apply. Bad suffix returns −1 immediately. Call next/previous-by-number with `w.active`. These helpers step through the pane list in its queue order, wrapping to head/tail. Assign the answer and succeed if non-null. Otherwise continue. `cmd-find.c:629–644`, `window.c:1252–1273`.
4. Try the entire string as a pane index via `strtonum(piece, 0, INT_MAX)`. On valid conversion assign the answer from `window_pane_at_index` and succeed if found. The helper numbers the pane list in its queue order from the window option `pane-base-index`. If no pane was found or conversion failed, continue. `cmd-find.c:646–652`, `window.c:1237–1250`.
5. Assign the result of `window_find_string(w,piece)` and return success iff non-null. It recognizes the eight unbraced position names in the pane table, case-insensitively, and returns the pane hit for that location or null. Position meaning, geometry and hit selection belong to that helper. The pane routine does no pane-name or title matching, prefix, pattern or ambiguous-candidate scan of its own. `^` and `$` have no pane-local meaning. A miss can still use a permitted outer fallback. `cmd-find.c:529–548`, `cmd-find.c:601–660`, `window.c:929–968`.

Pattern matching in the session and window routines is the platform `fnmatch` full-name predicate with flags **0**. `cmd-find.c` interprets only the zero result as a match. It does not change case, supply flags or distinguish mismatch from pattern errors. Prefix matching uses `strncmp` with the input's byte length independently of pattern metacharacters. `cmd-find.c:295–322`, `cmd-find.c:483–511`.

## Explicit and current client lookup

- `cmd_find_client(item,NULL,quiet)` calls `cmd_find_current_client(item,quiet)`. With a non-null target, duplicate it and remove **one** final colon if present. Empty string is an explicit query. In clients' queue order skip clients without a session. For each remaining client, first compare the resulting string byte-for-byte to its `name`. If that misses and its TTY name is nonempty, compare with the full TTY name and then with that TTY name minus a leading `_PATH_DEV` if present (`/dev/` on the usual build). The first match across this per-client ordering wins. A later client's name does not outrank an earlier client's TTY. There is no trimming of an input `/dev/`, expansion, prefix or glob lookup, activity comparison or dead-client filter. On a miss return null and, when `quiet = 0`, report `can't find client: %s` using the post-trim copy. A caller with a null item must use quiet on this explicit failure path, as the session lookup does. `cmd-find.c:279–289`, `cmd-find.c:1307–1349`, `compat.h:121–123`, `cmd-queue.c:837–842`.
- `cmd_find_current_client` first takes the item client if the item exists. If the client has a session return it immediately. Otherwise, if an item client exists and `inside_pane` finds a pane, use that pane's window and `QUIET` alone to find a best session with that window and then that session's best client. With a containing pane, failure of either step is final. If there is no client or no containing pane, use the best valid session over all with `QUIET` alone, then that session's best client if the session was found. An unattached winning session makes the best-client scan global as above. Return null on failure and report `no current client` only with a real item and `quiet = 0`. The marked state, queue default and event are not consulted. `cmd-find.c:111–130`, `cmd-find.c:1276–1305`.

## Command queue

Commands in a queue can share the same `cmdq_state`, including the event and default find state. `cmdq_new_state` copies a supplied event or leaves the zero-initialized event with key `KEYC_NONE`. It copies only the result fields from a supplied valid current state, otherwise clears current with flags 0. `cmdq_copy_state` supplies an explicit override when present, otherwise the original current. It reuses the old event and queue-state flags and repeats the validity check. Queue items have separate result slots for source and target. Allocation zeroes them before resolution. Appending/inserting assigns the queue client. Commands can update the shared current, for example a successful attach that selects a winlink. When a key binding supplies a default, the key-event path tries `from_mouse` for a mouse key, otherwise or on failure uses `from_client`, then binding dispatch passes that state and the event into `cmdq_new_state`. This is how a mouse-selected pane can become the queue default for an omitted target. `cmd-queue.c:40–86`, `cmd-queue.c:199–251`, `cmd-queue.c:306–350`, `cmd-queue.c:465–496`, `cmd-attach-session.c:93–101`, `server-client.c:1470–1497`, `server-client.c:1638`, `key-bindings.c:758–783`.

1. `cmdq_fire_command` immediately rejects an existing item client flagged `CLIENT_DEAD`. Once the command starts, save the original item client. If null, temporarily install `cmd_find_client(item,NULL,1)`, which may also yield null. `cmd-queue.c:570–599`.
2. Choose `target_client` independently. `CMD_CLIENT_CANFAIL` sets client-lookup quiet. If `CMD_CLIENT_CFLAG`, look up the value of `-c`. Else if `CMD_CLIENT_TFLAG`, look up `-t`. In either explicit-flag branch a null client result aborts with `CMD_RETURN_ERROR` unless client quiet is set. With neither flag use `cmd_find_client(item,NULL,1)` and accept null. Store the result in `item.target_client`. These `CMD_CLIENT_*` bits belong to the command entry and are independent of `CMD_FIND_*` in a source/target triple. `tmux.h:2045–2072`, `cmd-queue.c:600–616`.
3. Run `cmdq_find_flag` for **source first**, then target. Each triple is `(flag letter, find type, find flags)`. A zero flag calls `cmd_find_from_client(fs,item.target_client,0)`, ignores its return and reports `CMD_RETURN_NORMAL`. With a nonzero flag, get its value using `args_get` and call `cmd_find_target(fs,item,value,type,flags)` even for a null value. `args_get` takes the last stored value for that flag, or null with no stored value. Target resolution uses the item client and shared queue current as described above. It receives neither the chosen target client nor the source result as a default. On nonzero return clear that slot with flags 0 and abort with `CMD_RETURN_ERROR`. On return 0, retain the state and continue, including a partial state from `CANFAIL`. The command exec callback runs only after both steps report normal. `arguments.c:663–696`, `cmd-queue.c:512–530`, `cmd-queue.c:618–627`, `cmd-find.c:991–1005`.
4. After a non-error exec with `CMD_AFTERHOOK`, choose the hook context from valid target, else valid shared current, else successful `from_client` for the current item client. If all fail skip the hook. At the common exit restore the saved item client. For `CMD_RETURN_ERROR`, select the `command-error` hook context in the same order using the **restored** client for the last attempt. It can fire with no target context. Hook insertion checks `CMDQ_STATE_NOHOOKS`. A queued command returning error removes all later items in the same nonzero command group. The initial dead-client return occurs before the common exit. `cmd-queue.c:373–383`, `cmd-queue.c:441–455`, `cmd-queue.c:583–584`, `cmd-queue.c:625–657`, `cmd-queue.c:744–758`.

### Additional calls from command bodies

- `attach-session` handles its own `-t` through `cmd_attach_session`. A non-null argument containing `:` or `.` requests pane type with flags 0. Otherwise request session type with `PREFER_UNATTACHED`. Earlier exits are error `no sessions` for an empty sessions tree, normal return with no item client, or error `sessions should be nested with care, unset $TMUX to force` for a nested client. Nesting requires a nonempty client environment `TMUX` value and a TTY match in the global pane tree. That check has no pane FD filter. Nonzero resolver status aborts the command. `new-session -A` also invokes this routine with the existing session's name when its `-s` lookup or already-resolved target produced a session. `cmd-attach-session.c:36–48`, `cmd-attach-session.c:50–101`, `cmd-attach-session.c:176–184`, `cmd-new-session.c:112–135`, `server-client.c:210–226`.
- `switch-client` takes its client from queue-level `-c`. Its own `-t` selects pane type with flags 0 if non-null and containing `:`, `.` or `%`, or exactly `=`. Otherwise it selects session type with `PREFER_UNATTACHED`. Nonzero resolver status aborts, including with `-n`, `-p`, `-l` or `-T` present. After lookup, a successful key-table change with `-T` returns before session selection. Otherwise `-n`, `-p`, `-l`, in that priority, override the resolved session. The first two call the next/previous-session helpers using the target client's attached session and the chosen sort criteria from `-O` and `-r`. The last reads the target client's `last_session` and requires it to be alive. Failure reports respectively `can't find next session`, `can't find previous session` or `can't find last session`. An explicitly supplied unrecognized sort order reports `invalid sort order` before those branches. `cmd-switch-client.c:34–80`, `cmd-switch-client.c:96–156`.
- Both `move-window` and `link-window` use the same exec and its separately resolved `-t`. With `-r` (accepted by `move-window`) use session type and `QUIET` for the session to renumber. Otherwise use window type and `WINDOW_INDEX`. Either nonzero resolver return aborts. `cmd-move-window.c:31–87`.

### Every command entry

In table order, with one row for each canonical entry in `cmd.c:123–217`. Each triple is `(flag, type, find flags)`. `P`, `W`, `S` abbreviate `CMD_FIND_PANE`, `CMD_FIND_WINDOW`, `CMD_FIND_SESSION`. **Z** is the omitted initializer `(0, P, 0)` (pane is the enum's zero value). Queue dispatch uses the zero-letter branch for Z. The Client column records the separate entry flags that affect target-client lookup. There, `c` means `CMD_CLIENT_CFLAG`, `t` means `CMD_CLIENT_TFLAG`, and `?` means `CMD_CLIENT_CANFAIL`. A dash means none of those three bits is set. The entry citation locates its full initializer and the membership citation locates the table entry. `tmux.h:1970–1975`, `tmux.h:2045–2072`, `cmd-queue.c:512–530`, `cmd-queue.c:597–623`.

| Command | Source | Target | Client | Entry and table citations |
| --- | --- | --- | --- | --- |
| `attach-session` | **Z** | **Z** | — | `cmd-attach-session.c:36`, `cmd.c:124` |
| `bind-key` | **Z** | **Z** | — | `cmd-bind-key.c:35`, `cmd.c:125` |
| `break-pane` | `(s, P, 0)` | `(t, W, WINDOW_INDEX)` | — | `cmd-break-pane.c:33`, `cmd.c:126` |
| `capture-pane` | **Z** | `(t, P, 0)` | — | `cmd-capture-pane.c:41`, `cmd.c:127` |
| `choose-buffer` | **Z** | `(t, P, 0)` | — | `cmd-choose-tree.c:60`, `cmd.c:128` |
| `choose-client` | **Z** | `(t, P, 0)` | — | `cmd-choose-tree.c:46`, `cmd.c:129` |
| `choose-tree` | **Z** | `(t, P, 0)` | — | `cmd-choose-tree.c:32`, `cmd.c:130` |
| `clear-history` | **Z** | `(t, P, 0)` | — | `cmd-capture-pane.c:55`, `cmd.c:131` |
| `clear-prompt-history` | **Z** | **Z** | — | `cmd-show-prompt-history.c:41`, `cmd.c:132` |
| `clock-mode` | **Z** | `(t, P, 0)` | — | `cmd-copy-mode.c:43`, `cmd.c:133` |
| `command-prompt` | **Z** | **Z** | t | `cmd-command-prompt.c:41`, `cmd.c:134` |
| `confirm-before` | **Z** | **Z** | t | `cmd-confirm-before.c:40`, `cmd.c:135` |
| `copy-mode` | `(s, P, 0)` | `(t, P, 0)` | — | `cmd-copy-mode.c:29`, `cmd.c:136` |
| `customize-mode` | **Z** | `(t, P, 0)` | — | `cmd-choose-tree.c:74`, `cmd.c:137` |
| `delete-buffer` | **Z** | **Z** | — | `cmd-set-buffer.c:44`, `cmd.c:138` |
| `detach-client` | `(s, S, CANFAIL)` | **Z** | t | `cmd-detach-client.c:32`, `cmd.c:139` |
| `display-menu` | **Z** | `(t, P, 0)` | c | `cmd-display-menu.c:37`, `cmd.c:140` |
| `display-message` | **Z** | `(t, P, CANFAIL)` | c? | `cmd-display-message.c:38`, `cmd.c:141` |
| `display-popup` | **Z** | `(t, P, 0)` | c | `cmd-display-menu.c:53`, `cmd.c:142` |
| `display-panes` | `(s, W, 0)` | `(t, P, 0)` | — | `cmd-choose-tree.c:100`, `cmd.c:143` |
| `find-window` | **Z** | `(t, P, 0)` | — | `cmd-find-window.c:31`, `cmd.c:144` |
| `has-session` | **Z** | `(t, S, 0)` | — | `cmd-new-session.c:54`, `cmd.c:145` |
| `if-shell` | **Z** | `(t, P, CANFAIL)` | — | `cmd-if-shell.c:41`, `cmd.c:146` |
| `join-pane` | `(s, P, DEFAULT_MARKED)` | `(t, P, 0)` | — | `cmd-join-pane.c:37`, `cmd.c:147` |
| `kill-pane` | **Z** | `(t, P, 0)` | — | `cmd-kill-pane.c:35`, `cmd.c:148` |
| `kill-server` | **Z** | **Z** | — | `cmd-kill-server.c:32`, `cmd.c:149` |
| `kill-session` | **Z** | `(t, S, 0)` | — | `cmd-kill-session.c:37`, `cmd.c:150` |
| `kill-window` | **Z** | `(t, W, 0)` | — | `cmd-kill-window.c:34`, `cmd.c:151` |
| `last-pane` | **Z** | `(t, W, 0)` | — | `cmd-select-pane.c:45`, `cmd.c:152` |
| `last-window` | **Z** | `(t, S, 0)` | — | `cmd-select-window.c:71`, `cmd.c:153` |
| `link-window` | `(s, W, 0)` | **Z** | — | `cmd-move-window.c:45`, `cmd.c:154` |
| `list-buffers` | **Z** | **Z** | — | `cmd-list-buffers.c:35`, `cmd.c:155` |
| `list-clients` | **Z** | `(t, S, 0)` | — | `cmd-list-clients.c:40`, `cmd.c:156` |
| `list-commands` | **Z** | **Z** | — | `cmd-list-commands.c:37`, `cmd.c:157` |
| `list-keys` | **Z** | **Z** | — | `cmd-list-keys.c:43`, `cmd.c:158` |
| `list-panes` | **Z** | `(t, W, 0)` | — | `cmd-list-panes.c:37`, `cmd.c:159` |
| `list-sessions` | **Z** | **Z** | — | `cmd-list-sessions.c:41`, `cmd.c:160` |
| `list-windows` | **Z** | `(t, S, 0)` | — | `cmd-list-windows.c:44`, `cmd.c:161` |
| `load-buffer` | **Z** | **Z** | t? | `cmd-load-buffer.c:36`, `cmd.c:162` |
| `lock-client` | **Z** | **Z** | t | `cmd-lock-server.c:53`, `cmd.c:163` |
| `lock-server` | **Z** | **Z** | — | `cmd-lock-server.c:29`, `cmd.c:164` |
| `lock-session` | **Z** | `(t, S, 0)` | — | `cmd-lock-server.c:40`, `cmd.c:165` |
| `move-pane` | `(s, P, DEFAULT_MARKED)` | `(t, P, 0)` | — | `cmd-join-pane.c:51`, `cmd.c:166` |
| `move-window` | `(s, W, 0)` | **Z** | — | `cmd-move-window.c:31`, `cmd.c:167` |
| `new-pane` | **Z** | `(t, P, 0)` | — | `cmd-split-window.c:39`, `cmd.c:168` |
| `new-session` | **Z** | `(t, S, CANFAIL)` | — | `cmd-new-session.c:38`, `cmd.c:169` |
| `new-window` | **Z** | `(t, W, WINDOW_INDEX)` | — | `cmd-new-window.c:37`, `cmd.c:170` |
| `next-layout` | **Z** | `(t, W, 0)` | — | `cmd-select-layout.c:45`, `cmd.c:171` |
| `next-window` | **Z** | `(t, S, 0)` | — | `cmd-select-window.c:45`, `cmd.c:172` |
| `paste-buffer` | **Z** | `(t, P, 0)` | — | `cmd-paste-buffer.c:32`, `cmd.c:173` |
| `pipe-pane` | **Z** | `(t, P, 0)` | — | `cmd-pipe-pane.c:42`, `cmd.c:174` |
| `previous-layout` | **Z** | `(t, W, 0)` | — | `cmd-select-layout.c:58`, `cmd.c:175` |
| `previous-window` | **Z** | `(t, S, 0)` | — | `cmd-select-window.c:58`, `cmd.c:176` |
| `refresh-client` | **Z** | **Z** | t | `cmd-refresh-client.c:33`, `cmd.c:177` |
| `rename-session` | **Z** | `(t, S, 0)` | — | `cmd-rename-session.c:33`, `cmd.c:178` |
| `rename-window` | **Z** | `(t, W, 0)` | — | `cmd-rename-window.c:32`, `cmd.c:179` |
| `resize-pane` | **Z** | `(t, P, 0)` | — | `cmd-resize-pane.c:40`, `cmd.c:180` |
| `resize-window` | **Z** | `(t, W, 0)` | — | `cmd-resize-window.c:32`, `cmd.c:181` |
| `respawn-pane` | **Z** | `(t, P, 0)` | — | `cmd-respawn-pane.c:33`, `cmd.c:182` |
| `respawn-window` | **Z** | `(t, W, 0)` | — | `cmd-respawn-window.c:33`, `cmd.c:183` |
| `rotate-window` | **Z** | `(t, W, 0)` | — | `cmd-rotate-window.c:30`, `cmd.c:184` |
| `run-shell` | **Z** | `(t, P, CANFAIL)` | — | `cmd-run-shell.c:43`, `cmd.c:185` |
| `save-buffer` | **Z** | **Z** | — | `cmd-save-buffer.c:36`, `cmd.c:186` |
| `select-layout` | **Z** | `(t, P, 0)` | — | `cmd-select-layout.c:32`, `cmd.c:187` |
| `select-pane` | **Z** | `(t, P, 0)` | — | `cmd-select-pane.c:32`, `cmd.c:188` |
| `select-window` | **Z** | `(t, W, 0)` | — | `cmd-select-window.c:32`, `cmd.c:189` |
| `send-keys` | **Z** | `(t, P, 0)` | c? | `cmd-send-keys.c:32`, `cmd.c:190` |
| `send-prefix` | **Z** | `(t, P, 0)` | — | `cmd-send-keys.c:47`, `cmd.c:191` |
| `server-access` | **Z** | **Z** | ? | `cmd-server-access.c:37`, `cmd.c:192` |
| `set-buffer` | **Z** | **Z** | t? | `cmd-set-buffer.c:32`, `cmd.c:193` |
| `set-environment` | **Z** | `(t, S, CANFAIL)` | — | `cmd-set-environment.c:33`, `cmd.c:194` |
| `set-hook` | **Z** | `(t, P, CANFAIL)` | — | `cmd-set-option.c:65`, `cmd.c:195` |
| `set-option` | **Z** | `(t, P, CANFAIL)` | — | `cmd-set-option.c:39`, `cmd.c:196` |
| `set-window-option` | **Z** | `(t, W, CANFAIL)` | — | `cmd-set-option.c:52`, `cmd.c:197` |
| `show-buffer` | **Z** | **Z** | — | `cmd-save-buffer.c:47`, `cmd.c:198` |
| `show-environment` | **Z** | `(t, S, CANFAIL)` | — | `cmd-show-environment.c:37`, `cmd.c:199` |
| `show-hooks` | **Z** | `(t, P, CANFAIL)` | — | `cmd-show-options.c:76`, `cmd.c:200` |
| `show-messages` | **Z** | **Z** | t? | `cmd-show-messages.c:37`, `cmd.c:201` |
| `show-options` | **Z** | `(t, P, CANFAIL)` | — | `cmd-show-options.c:50`, `cmd.c:202` |
| `show-prompt-history` | **Z** | **Z** | — | `cmd-show-prompt-history.c:30`, `cmd.c:203` |
| `show-window-options` | **Z** | `(t, W, CANFAIL)` | — | `cmd-show-options.c:63`, `cmd.c:204` |
| `source-file` | **Z** | `(t, P, CANFAIL)` | — | `cmd-source-file.c:38`, `cmd.c:205` |
| `split-window` | **Z** | `(t, P, 0)` | — | `cmd-split-window.c:58`, `cmd.c:206` |
| `start-server` | **Z** | **Z** | — | `cmd-kill-server.c:43`, `cmd.c:207` |
| `suspend-client` | **Z** | **Z** | t | `cmd-detach-client.c:46`, `cmd.c:208` |
| `swap-pane` | `(s, P, DEFAULT_MARKED)` | `(t, P, 0)` | — | `cmd-swap-pane.c:31`, `cmd.c:209` |
| `swap-window` | `(s, W, DEFAULT_MARKED)` | `(t, W, 0)` | — | `cmd-swap-window.c:31`, `cmd.c:210` |
| `switch-client` | **Z** | **Z** | c | `cmd-switch-client.c:34`, `cmd.c:211` |
| `switch-mode` | **Z** | `(t, P, 0)` | — | `cmd-choose-tree.c:87`, `cmd.c:212` |
| `unbind-key` | **Z** | **Z** | — | `cmd-unbind-key.c:31`, `cmd.c:213` |
| `unlink-window` | **Z** | `(t, W, 0)` | — | `cmd-kill-window.c:47`, `cmd.c:214` |
| `wait-for` | **Z** | **Z** | — | `cmd-wait-for.c:33`, `cmd.c:215` |

## Inputs to a pure model

| Input | Information the resolver reads |
| --- | --- |
| Session registry | Stable object identity, presence in global name tree, external numeric ID, byte name, attached count, and activity timeval. Each session's winlinks in index order, its current link and last-window stack. Preserve each link's identity, owner, numeric index and window identity. `session_has` consults window backlinks, so derive them from consistent links or supply a corresponding backlink list. `cmd-find.c:132–247`, `cmd-find.c:264–324`, `cmd-find.c:374–460`, `cmd-find.c:682–705`, `session.c:40–107`, `session.c:365–376` |
| Windows and panes | Global ID registries, stable identities, byte window names, linked-window identity, pane owning-window identity, actual pane membership and pane-list order, active pane and last-pane stack head. Keep global reachability distinct from membership, including reference-held panes. `cmd-find.c:88–96`, `cmd-find.c:464–529`, `cmd-find.c:559–657`, `cmd-find.c:688–704`, `cmd-find.c:917–929`, `window.c:1411–1433` |
| Geometry and options behind pane helpers | `pane-base-index` for pane numbering. If modeling the geometry helpers from raw state, supply window dimensions, pane rectangles, z-order, modal pane, visibility/zoom and layout-cell state, floating state, pane activity points, effective `pane-border-status` and `pane-border-lines`, plus effective full pane rectangles including reserved scrollbar width, padding and side. The latter can be computed from cached `pane-scrollbars`, `pane-scrollbars-position`, `pane-scrollbars-style` and the reserve predicate, or passed directly. Use the companion helpers for hit selection and neighbors. The session `base-index` option can affect existing winlink indices through creation/renumbering. The resolver takes those indices as they stand. `window.c:438–440`, `window.c:649–675`, `window.c:848–968`, `window.c:1237–1250`, `window.c:1465–1466`, `window.c:2108–2114`, `window.c:2170–2442`, `window.c:2601–2630`, `window.c:2905–2927`, `style.c:515–544`, `session.c:754`, `spawn.c:187` |
| Clients and environment | Global client queue order, each client's identity, optional session, name, TTY, activity timeval, and client environment's `TMUX_PANE` entry. For inside-pane inference supply pane TTY names and the pane FD test `fd != -1`. Queue entry also checks whether the original item client is dead. Client attachment used for direct lookup is `c.session != NULL`. Session ranking uses the session's recorded attached count. `cmd-find.c:78–147`, `cmd-find.c:877–936`, `cmd-find.c:1276–1349`, `cmd-queue.c:577–616` |
| Invocation context | Item client (or null), queue current state and its exact stored index, global marked state, event validity and the event's session/window/pane ID fields or `-1` sentinels, and modal pane for mouse selection. The resolver consumes precomputed mouse IDs. Mouse coordinates and the `mouse` option belong to event production/dispatch before the resolver. Supply command-entry triples and client flags and the parsed arguments when modeling queue preparation. `cmd-find.c:943–1067`, `cmd.c:793–841`, `cmd-queue.c:192–204`, `cmd-queue.c:512–529`, `cmd-queue.c:570–625`, `server-client.c:1471–1501`, `tmux.h:1685–1719` |
| Special command bodies | For attachment's precheck, also supply the item client's `TMUX` value. For the post-lookup switch selectors, supply its target client's last session and the session sort inputs used by those helpers. These are outside the common resolver. `cmd-attach-session.c:66–87`, `server-client.c:210–226`, `cmd-switch-client.c:109–136`, `session.c:275–318` |
| String and reporting environment | The host's `fnmatch(...,0)`, effective character locale where libc match, case or number rules depend on it, C integer bounds and `_PATH_DEV`. The only environment lookup inside `cmd-find.c` is the client's `TMUX_PANE`. If modeling displayed messages as well as exact payload bytes, supply client mode/UTF-8 and server configuration state with the command's source location. `cmd-find.c:93–95`, `cmd-find.c:310–316`, `cmd-find.c:498–505`, `cmd-find.c:1332–1339`, `compat.h:121–123`, `compat/strtonum.c:47–62`, `tmux.c:403–410`, `window.c:944–967`, `cmd-queue.c:837–886` |

## Derived fixture

The three live sessions below are in name order. Numbers before arrows are winlink indices. Each link is distinct, including both links to `@20` in B. A uses `@20` as a noncurrent window. B uses its higher-index link to the same window as current. Times are `(seconds,0)`. These are chosen inputs to the name-ordered session scan and index-ordered winlink scans. `cmd-find.c:132–247`, `session.c:40–45`, `session.c:321–337`, `window.c:197–224`.

| Session | ID, name | Attached count, time | Winlinks | Current index, last stack |
| --- | --- | --- | --- | --- |
| A | `$10`, `alpha` | 2, 90 | `1→@10, 3→@20, 7→@30, 9→@40, 11→@41, 13→@50, 17→@61, 19→@62` | 1, [7, 3] |
| B | `$20`, `alphabet` | 0, 90 | `2→@20, 6→@21, 10→@20` | 10, [] |
| C | `$30`, `beta` | 2, 80 | `0→@70` | 0, [] |

| Window | Name | Pane sequence | Active, last stack | Pane base |
| --- | --- | --- | --- | --- |
| `@10` | `shell` | `%1 %2 %3` | `%2`, [%3] | 1 |
| `@20` | `shell-log` | `%4 %5 %6` | `%5`, [%4] | 4 |
| `@21` | `docs` | `%13` | `%13`, [] | 0 |
| `@30` | `g*lob` | `%7 %8` | `%7`, [] | 0 |
| `@40` | `dup` | `%9` | `%9`, [] | 0 |
| `@41` | `dup` | `%10` | `%10`, [] | 0 |
| `@50` | `8` | `%11` | `%11`, [] | 0 |
| `@61` | `+0` | `%16` | `%16`, [] | 0 |
| `@62` | `glob` | `%17` | `%17`, [] | 0 |
| `@70` | `main` | `%14 %15` | `%14`, [%15] | 0 |

All listed windows and panes are in their global lookup trees. All windows have no modal pane by default. For `@10`, use width 14 and height 6, with visible tiled panes of width 4 and height 6 at `(0,0), (5,0), (10,0)` in pane order. Border status is off and no scrollbar is reserved. Thus center column selects `%2`, left/right edges select `%1/%3`, left/right neighbors of active select `%1/%3`, and up/down from active have no overlapping adjacent pane, including after wrap. `window.c:848–968`, `window.c:2215–2442`.

Clients in queue order are `ca` (A, `/dev/pts/10`, time 100), `beta-client` (C, `/dev/pts/11`, time 110), `aa` (A, `/dev/pts/12`, time 100), `dup` (C, `/dev/pts/13`, time 110), then unattached clients U and V. U has the TTY of pane `%4` (open). V has the TTY of pane `%3` (`fd = -1`). Both have `TMUX_PANE=%14`. Pane TTYs are distinct. The dual inputs distinguish a TTY hit from the environment fallback. `cmd-find.c:78–130`, `cmd-find.c:1276–1340`.

Each row calls `cmd_find_target` directly unless specified otherwise. Use item client `ca`, empty queue current, invalid mouse event and valid mark `(B,6,@21,%13,-1)` by default. The tuple is `(s, wl.idx, w, wp, idx)`, with `∅` for a null reference. A tuple is status 0 with no diagnostic unless the row says otherwise. An error string alone means status −1 with that exact payload. The result's `current` is null on all returns. Effective flags are the requested flags plus the automatic bits described above. Flags use their names without the `CMD_FIND_` prefix. Context **Q** supplies valid queue current `(A,3,@20,%6,30)` and item client `beta-client`. Context **N** gives a null item client. Contexts **U** and **V** give the respective unattached item client. **m1** gives a valid event `($20,@20,%4)`. **m2** gives `($10,@21,%13)`. **m3** gives `($10,@999,-1)`. **m4** gives `($20,-1,-1)`. **m5** gives `($20,@20,%1)`. **m6** uses m1 and sets `@20.modal = %5`. `cmd-find.c:988–1067`, `cmd-find.c:1237–1273`, `cmd.c:793–841`, `server.c:66–103`.

| Status | Type / flags / context | Target | Derived result | Branch citations |
| --- | --- | --- | --- | --- |
| DERIVED | S | NULL | `(A,1,@10,%2,-1)` | `cmd-find.c:887–902`, `cmd-find.c:1010–1012`, `cmd-find.c:1237–1242` |
| DERIVED | P / Q | empty string | `(A,3,@20,%6,30)` | `cmd-find.c:995–1012`, `cmd-find.c:1237–1242` |
| DERIVED | S / N | `:` | `(A,1,@10,%2,1)` | `cmd-find.c:162–187`, `cmd-find.c:837–855`, `cmd-find.c:1089–1092`, `cmd-find.c:1129–1135`, `cmd-find.c:1237–1242` |
| DERIVED | P / PREFER_UNATTACHED / N | `:.` | `(B,10,@20,%5,10)` | `cmd-find.c:134–147`, `cmd-find.c:837–855`, `cmd-find.c:1129–1135`, `cmd-find.c:1237–1242` |
| DERIVED | W / WINDOW_INDEX / U | `.` | `(A,1,@10,%2,-1)` | `cmd-find.c:909–929`, `cmd-find.c:1093–1096`, `cmd-find.c:1129–1135`, `cmd-find.c:1237–1242` |
| DERIVED | P / U | NULL | `(A,1,@10,%2,3)` | `cmd-find.c:88–96`, `cmd-find.c:903–931`, `cmd-find.c:1237–1242` |
| DERIVED | P / V | NULL | `(C,0,@70,%14,0)` | `cmd-find.c:88–96`, `cmd-find.c:903–931`, `cmd-find.c:1237–1242` |
| DERIVED | P / DEFAULT_MARKED / Q | NULL | `(B,6,@21,%13,-1)` | `cmd-find.c:991–1012`, `cmd-find.c:1237–1242` |
| DERIVED | P / DEFAULT_MARKED | `.` | `(B,6,@21,%13,-1)` | `cmd-find.c:991–994`, `cmd-find.c:1129–1135`, `cmd-find.c:1237–1242` |
| DERIVED | P / DEFAULT_MARKED | `0.` | `can't find window: 0` | `cmd-find.c:340–357`, `cmd-find.c:447–514`, `cmd-find.c:1219–1227`, `cmd-find.c:1265–1268` |
| DERIVED | P / DEFAULT_MARKED | `.0` | `(B,6,@21,%13,-1)` | `cmd-find.c:531–539`, `cmd-find.c:646–652` |
| DERIVED | S / Q | `{current}` | `(∅,0,@70,%14,-1)` | `cmd-find.c:988–1026` |
| DERIVED | W | `@` | `(∅,1,@10,%2,-1)` | `cmd-find.c:988–1026` |
| DERIVED | P / QUIET / U | `{active}` | `no current client` | `cmd-find.c:998–1020` |
| DERIVED | P / CANFAIL / U | `@` | `(∅,∅,∅,∅,-1)`, emits `no current client` | `cmd-find.c:953–955`, `cmd-find.c:1014–1020`, `cmd-find.c:1244–1251` |
| DERIVED | W / WINDOW_INDEX | `~` | `(B,6,@21,%13,-1)` | `cmd-find.c:1058–1067`, `cmd-find.c:1156–1161` |
| DERIVED | P / cleared mark | `{marked}` | `no marked target` | `server.c:78–103`, `cmd-find.c:1058–1067` |
| DERIVED | P | `=` | `no mouse target` | `cmd.c:801–814`, `cmd-find.c:1028–1055` |
| DERIVED | P / m1 | `{mouse}` | `(B,2,@20,%4,-1)` | `cmd.c:795–841`, `window.c:213–224`, `cmd-find.c:1031–1055` |
| DERIVED | S / m1 | `=` | `(B,2,@20,%5,-1)` | `cmd.c:795–815`, `cmd-find.c:1039–1055` |
| DERIVED | W / WINDOW_INDEX / m2 | `=` | `(A,1,@10,%2,-1)` | `cmd.c:803–814`, `cmd-find.c:1041–1055` |
| DERIVED | P / m3 | `=` | `no mouse target` | `cmd.c:803–814`, `cmd-find.c:1031–1055` |
| DERIVED | P / m4 | `=` | `(B,10,@20,%5,-1)` | `cmd.c:803–840`, `cmd-find.c:1031–1037` |
| DERIVED | P / m5 | `=` | `(B,2,@20,%5,-1)` | `cmd.c:825–834`, `cmd-find.c:1031–1055` |
| DERIVED | P / m6 | `=` | `(B,2,@20,%5,-1)` | `cmd.c:825–840`, `cmd-find.c:1031–1055` |
| DERIVED | S | `alpha` | `(A,1,@10,%2,-1)` | `cmd-find.c:279–282`, `cmd-find.c:1163–1176` |
| DERIVED | S | `alph` | `can't find session: alph` | `cmd-find.c:295–307`, `cmd-find.c:1260–1263` |
| DERIVED | W | `=alpha:` | `(A,1,@10,%2,-1)` | `cmd-find.c:1089–1092`, `cmd-find.c:1119–1135`, `cmd-find.c:1163–1176` |
| DERIVED | S | `=alph:` | `can't find session: alph` | `cmd-find.c:279–293`, `cmd-find.c:1119–1123`, `cmd-find.c:1260–1263` |
| DERIVED | S | `==alpha:` | `can't find session: =alpha` | `cmd-find.c:1119–1123`, `cmd-find.c:1260–1263` |
| DERIVED | S | `a*` | `can't find session: a*` | `cmd-find.c:295–324`, `cmd-find.c:1260–1263` |
| DERIVED | S | `alph[ab]` | `(A,1,@10,%2,-1)` | `cmd-find.c:295–324`, `cmd-find.c:1163–1176` |
| DERIVED | P | `=$20:` | `(B,10,@20,%5,-1)` | `cmd-find.c:271–277`, `cmd-find.c:1119–1123`, `cmd-find.c:1163–1176` |
| DERIVED | P | `$+010` | `(A,1,@10,%2,-1)` | `session.c:80–94`, `cmd-find.c:1098–1099`, `cmd-find.c:1163–1176` |
| DERIVED | S | `=pts/11:` | `(C,0,@70,%14,-1)` | `cmd-find.c:279–293`, `cmd-find.c:1325–1340`, `cmd-find.c:1163–1176` |
| DERIVED | S | `{last}` | `can't find session: {last}` | `cmd-find.c:48–50`, `cmd-find.c:1105–1108`, `cmd-find.c:1260–1263` |
| DERIVED | W / Q | `@20` | `(A,3,@20,%5,3)` | `cmd-find.c:190–247`, `cmd-find.c:332–338`, `cmd-find.c:1219–1227` |
| DERIVED | S / PREFER_UNATTACHED | `@20` | `(B,10,@20,%5,10)` | `cmd-find.c:134–147`, `cmd-find.c:190–247`, `cmd-find.c:1098–1103` |
| DERIVED | W | `:20` | `can't find window: 20` | `cmd-find.c:340–357`, `cmd-find.c:447–514`, `cmd-find.c:1089–1092`, `cmd-find.c:1265–1268` |
| DERIVED | W | `=@20` | `(A,3,@20,%5,3)` | `cmd-find.c:332–338`, `cmd-find.c:1119–1127`, `cmd-find.c:1219–1227` |
| DERIVED | P | `=@20` | `can't find pane: =@20` | `cmd-find.c:531–548`, `cmd-find.c:1120–1127`, `cmd-find.c:1270–1273` |
| DERIVED | W | `alphabet:@20` | `(B,10,@20,%5,10)` | `cmd-find.c:225–246`, `cmd-find.c:381–387`, `cmd-find.c:1178–1186` |
| DERIVED | W | `alphabet:shell-log` | `can't find window: shell-log` | `cmd-find.c:464–475`, `cmd-find.c:1178–1186`, `cmd-find.c:1265–1268` |
| DERIVED | W | `beta:@20` | `can't find window: @20` | `cmd-find.c:381–387`, `cmd-find.c:1265–1268` |
| DERIVED | W | `dup` | `(C,0,@70,%14,0)` | `cmd-find.c:284–289`, `cmd-find.c:340–354`, `cmd-find.c:464–475` |
| DERIVED | W | `:dup` | `can't find window: dup` | `cmd-find.c:340–357`, `cmd-find.c:464–475`, `cmd-find.c:1089–1092`, `cmd-find.c:1265–1268` |
| DERIVED | W / CANFAIL | `alpha:dup` | `(A,9,@10,∅,-1)`, no diagnostic | `cmd-find.c:374–379`, `cmd-find.c:464–475`, `cmd-find.c:1244–1251`, `cmd-find.c:1265–1268` |
| DERIVED | W | `shell` | `(A,1,@10,%2,1)` | `cmd-find.c:464–477`, `cmd-find.c:1219–1227` |
| DERIVED | W | `shel` | `can't find window: shel` | `cmd-find.c:483–496`, `cmd-find.c:1265–1268` |
| DERIVED | W | `=shell-l` | `can't find window: shell-l` | `cmd-find.c:464–489`, `cmd-find.c:1119–1127`, `cmd-find.c:1265–1268` |
| DERIVED | W | `g*lob` | `(A,7,@30,%7,7)` | `cmd-find.c:464–477`, `cmd-find.c:1219–1227` |
| DERIVED | W | `g*` | `(A,7,@30,%7,7)` | `cmd-find.c:483–505`, `cmd-find.c:1219–1227` |
| DERIVED | W | `g[*]lob` | `(A,7,@30,%7,7)` | `cmd-find.c:483–511`, `cmd-find.c:1219–1227` |
| DERIVED | W | `g?*b` | `can't find window: g?*b` | `cmd-find.c:498–514`, `cmd-find.c:1265–1268` |
| DERIVED | W | `{start}` | `(A,1,@10,%2,1)` | `cmd-find.c:51–58`, `cmd-find.c:430–436` |
| DERIVED | W | `{last}` | `(A,7,@30,%7,7)` | `cmd-find.c:51–58`, `cmd-find.c:421–429` |
| DERIVED | W | `:{end}` | `(A,19,@62,%17,19)` | `cmd-find.c:51–58`, `cmd-find.c:437–444` |
| DERIVED | W | `$` | `can't find session: $` | `cmd-find.c:271–277`, `cmd-find.c:1098–1099`, `cmd-find.c:1260–1263` |
| DERIVED | W | `:{last}.` | `(A,7,@30,%7,7)` | `cmd-find.c:421–429`, `cmd-find.c:1083–1088`, `cmd-find.c:1129–1143` |
| DERIVED | W | `beta:{last}` | `can't find window: !` | `cmd-find.c:51–58`, `cmd-find.c:423–426`, `cmd-find.c:1265–1268` |
| DERIVED | W | `alpha:={last}` | `can't find window: !` | `cmd-find.c:421–445`, `cmd-find.c:479–481`, `cmd-find.c:1119–1143`, `cmd-find.c:1265–1268` |
| DERIVED | W | `+2` | `(A,7,@30,%7,7)` | `cmd-find.c:389–419`, `window.c:336–345` |
| DERIVED | W | `-2` | `(A,17,@61,%16,17)` | `cmd-find.c:389–419`, `window.c:347–356` |
| DERIVED | W / Q | `+` | `(A,3,@20,%5,3)` | `cmd-find.c:340–345`, `cmd-find.c:374–419` |
| DERIVED | W | `+9` | `(A,3,@20,%5,3)` | `cmd-find.c:389–419`, `window.c:336–345` |
| DERIVED | W | `++2` | `(A,7,@30,%7,7)` | `cmd-find.c:389–419`, `compat/strtonum.c:47–64` |
| DERIVED | W | `+0` | `can't find window: +0` | `cmd-find.c:389–395`, `cmd-find.c:1265–1268` |
| DERIVED | W | `=+0` | `(A,17,@61,%16,17)` | `cmd-find.c:389–395`, `cmd-find.c:447–477`, `cmd-find.c:1124–1127` |
| DERIVED | W | `8` | `(A,13,@50,%11,13)` | `cmd-find.c:447–477` |
| DERIVED | W / WINDOW_INDEX | `=8` | `(A,∅,@10,∅,8)` | `cmd-find.c:374–379`, `cmd-find.c:447–460`, `cmd-find.c:1219–1227` |
| DERIVED | W / WINDOW_INDEX | `3` | `(A,3,@20,%5,3)` | `cmd-find.c:447–460`, `cmd-find.c:1219–1227` |
| DERIVED | W / WINDOW_INDEX | `+2` | `(A,1,@10,%2,3)` | `cmd-find.c:374–379`, `cmd-find.c:398–408`, `cmd-find.c:1219–1227` |
| DERIVED | W / WINDOW_INDEX | `-2` | `can't find window: -2` | `cmd-find.c:398–408`, `cmd-find.c:1265–1268` |
| DERIVED | W / WINDOW_INDEX | `+2147483647` | `can't find window: +2147483647` | `cmd-find.c:389–408`, `cmd-find.c:1265–1268` |
| DERIVED | W / WINDOW_INDEX | `beta` | `(C,0,@70,%14,-1)` | `cmd-find.c:347–354`, `cmd-find.c:1219–1227` |
| DERIVED | W / WINDOW_INDEX | `invented:2.1` | `can't specify pane here` | `cmd-find.c:1156–1167` |
| DERIVED | W / WINDOW_INDEX | `%3` | `can't specify pane here` | `cmd-find.c:1098–1103`, `cmd-find.c:1156–1161` |
| DERIVED | W | `=bet` | `(C,0,@70,%14,0)` | `cmd-find.c:291–307`, `cmd-find.c:347–354`, `cmd-find.c:1124–1127` |
| DERIVED | W | `=bet:` | `can't find session: bet` | `cmd-find.c:291–296`, `cmd-find.c:1089–1092`, `cmd-find.c:1119–1123`, `cmd-find.c:1260–1263` |
| DERIVED | P | `alpha.ignored:3` | `can't find session: alpha.ignored` | `cmd-find.c:1069–1092`, `cmd-find.c:1260–1263` |
| DERIVED | P | `alpha:7..2` | `can't find pane: .2` | `cmd-find.c:1069–1088`, `cmd-find.c:1196–1205`, `cmd-find.c:1270–1273` |
| DERIVED | P | `alpha:3.4` | `(A,3,@20,%4,3)` | `cmd-find.c:1196–1205`, `cmd-find.c:646–652`, `window.c:1237–1250` |
| DERIVED | P | `alpha:.4` | `can't find pane: 4` | `cmd-find.c:568–575`, `cmd-find.c:1188–1194`, `cmd-find.c:1270–1273` |
| DERIVED | P | `alpha:.%4` | `(A,3,@20,%4,3)` | `cmd-find.c:225–246`, `cmd-find.c:559–566`, `cmd-find.c:1188–1194` |
| DERIVED | P | `beta:.%4` | `can't find pane: %4` | `cmd-find.c:225–246`, `cmd-find.c:559–566`, `cmd-find.c:1270–1273` |
| DERIVED | P | `alpha:1.%4` | `can't find pane: %4` | `cmd-find.c:591–598`, `cmd-find.c:1200–1205`, `cmd-find.c:1270–1273` |
| DERIVED | P / CANFAIL | `alpha:3.%1` | `(A,3,@20,%1,3)`, no diagnostic | `cmd-find.c:591–598`, `cmd-find.c:1200–1205`, `cmd-find.c:1244–1251`, `cmd-find.c:1270–1273` |
| DERIVED | S / PREFER_UNATTACHED | `%4` | `(B,10,@20,%4,10)` | `cmd-find.c:190–247`, `cmd-find.c:522–529`, `cmd-find.c:1098–1103` |
| DERIVED | P | `3` | `(A,1,@10,%3,-1)` | `cmd-find.c:531–539`, `cmd-find.c:646–652`, `window.c:1237–1250` |
| DERIVED | P | `3.` | `(A,3,@20,%5,3)` | `cmd-find.c:447–456`, `cmd-find.c:1093–1096`, `cmd-find.c:1129–1135`, `cmd-find.c:1219–1227` |
| DERIVED | P | `8` | `(A,13,@50,%11,13)` | `cmd-find.c:447–477`, `cmd-find.c:531–545`, `cmd-find.c:646–657` |
| DERIVED | P | `.8` | `can't find pane: 8` | `cmd-find.c:531–548`, `cmd-find.c:1093–1096`, `cmd-find.c:1270–1273` |
| DERIVED | P | `beta.1` | `(C,0,@70,%15,0)` | `cmd-find.c:347–354`, `cmd-find.c:646–652`, `cmd-find.c:1208–1217` |
| DERIVED | P | `:beta.1` | `can't find window: beta` | `cmd-find.c:340–357`, `cmd-find.c:1083–1088`, `cmd-find.c:1208–1217`, `cmd-find.c:1265–1268` |
| DERIVED | P | `{last}` | `(A,1,@10,%3,-1)` | `cmd-find.c:59–76`, `cmd-find.c:531–539`, `cmd-find.c:601–606` |
| DERIVED | W | `.{last}` | `(A,1,@10,%3,-1)` | `cmd-find.c:601–606`, `cmd-find.c:1093–1096`, `cmd-find.c:1229–1235` |
| DERIVED | P | `7.{last}` | `can't find pane: !` | `cmd-find.c:59–76`, `cmd-find.c:601–606`, `cmd-find.c:1270–1273` |
| DERIVED | P | `7.=2` | `can't find pane: =2` | `cmd-find.c:1119–1127`, `cmd-find.c:1208–1217`, `cmd-find.c:1270–1273` |
| DERIVED | P | `.{start}` | `can't find pane: {start}` | `cmd-find.c:59–76`, `cmd-find.c:531–548`, `cmd-find.c:1270–1273` |
| DERIVED | P | `^` | `(A,1,@10,%2,1)` | `cmd-find.c:430–436`, `cmd-find.c:541–545`, `cmd-find.c:646–660` |
| DERIVED | P | `.{top-right}` | `(A,1,@10,%3,-1)` | `cmd-find.c:59–76`, `cmd-find.c:654–657`, `window.c:929–968` |
| DERIVED | P | `.LEFT` | `(A,1,@10,%1,-1)` | `cmd-find.c:654–657`, `window.c:944–968` |
| DERIVED | P | `.{LEFT}` | `can't find pane: {LEFT}` | `cmd-find.c:249–260`, `window.c:944–968`, `cmd-find.c:1270–1273` |
| DERIVED | P | `.{left-of}` | `(A,1,@10,%1,-1)` | `cmd-find.c:617–621`, `window.c:2340–2391` |
| DERIVED | P | `.{up-of}` | `can't find pane: {up-of}` | `cmd-find.c:607–611`, `window.c:2215–2277`, `cmd-find.c:1270–1273` |
| DERIVED | P | `.+2` | `(A,1,@10,%1,-1)` | `cmd-find.c:629–644`, `window.c:1252–1261` |
| DERIVED | P | `.-2` | `(A,1,@10,%3,-1)` | `cmd-find.c:629–644`, `window.c:1263–1273` |
| DERIVED | P | `.+0` | `can't find pane: +0` | `cmd-find.c:629–635`, `cmd-find.c:1270–1273` |
| DERIVED | P / Q | `+` | `(A,3,@20,%6,30)` | `cmd-find.c:531–539`, `cmd-find.c:629–644` |
| DERIVED | P / Q | `.4` | `(A,3,@20,%4,30)` | `cmd-find.c:531–539`, `cmd-find.c:646–652` |
| DERIVED | P / QUIET | `.8` | Status −1, no diagnostic | `cmd-find.c:1244–1251`, `cmd-find.c:1270–1273` |
| DERIVED | S / empty server, null client | `$10` | `no current target` | `cmd-find.c:837–847`, `cmd-find.c:991–1005` |
| DERIVED | Client lookup / Q | NULL | `beta-client` | `cmd-find.c:1285–1288`, `cmd-find.c:1315–1317` |
| DERIVED | Client lookup / N | NULL | `ca` (session and client ties keep first) | `cmd-find.c:102–188`, `cmd-find.c:1296–1303` |
| DERIVED | Client lookup / U | NULL | `ca` | `cmd-find.c:78–130`, `cmd-find.c:1285–1303` |
| DERIVED | Client lookup / V | NULL | `beta-client` | `cmd-find.c:78–130`, `cmd-find.c:1285–1303` |
| DERIVED | Client lookup | `pts/11:` | `beta-client` | `cmd-find.c:1320–1340` |
| DERIVED | Client lookup | `pts/11::` | Null with `can't find client: pts/11:` | `cmd-find.c:1320–1348` |
| DERIVED | Client lookup | empty string | Null with `can't find client: ` (final space) | `cmd-find.c:1315–1348` |

## Lean 4 model shape

Use `Tmuxspec.Parse.Bytes` (`List UInt8`) for target text, names, environment values and messages. Keep stable reference identity separate from numeric IDs and winlink indices. Especially for queue current and marked state, using only the index as identity would validate a reference to a removed link after the index has been reused. The output stores all object references and `idx` independently. Put the temporary `current` pointer in the evaluator's arguments, since every ordinary result clears it. `Tmuxspec/Parse/Types.lean:3`, `tmux.h:1970–1994`, `cmd-find.c:682–716`, `cmd-find.c:1244–1258`.

```lean
namespace Tmuxspec.Find

abbrev Bytes := Tmuxspec.Parse.Bytes

inductive Kind where
  | session | winlink | window | pane | client

structure Ref (kind : Kind) where
  key : Nat
deriving DecidableEq, Repr

inductive FindType where
  | pane | window | session

abbrev FindFlags := UInt32

structure FindState where
  flags : FindFlags := 0
  s : Option (Ref .session) := none
  wl : Option (Ref .winlink) := none
  w : Option (Ref .window) := none
  wp : Option (Ref .pane) := none
  idx : Int := -1

structure Timeval where
  seconds : Int
  micros : Nat

structure Winlink where
  ref : Ref .winlink
  session : Ref .session
  index : Nat
  window : Ref .window

structure Session where
  ref : Ref .session
  id : UInt32
  name : Bytes
  attached : Nat
  activity : Timeval
  links : List Winlink
  current : Option (Ref .winlink)
  lastWindows : List (Ref .winlink)

structure Window where
  ref : Ref .window
  id : UInt32
  name : Bytes
  panes : List (Ref .pane)
  active : Option (Ref .pane)
  lastPanes : List (Ref .pane)
  modal : Option (Ref .pane)
  paneBaseIndex : UInt32

structure Pane where
  ref : Ref .pane
  id : UInt32
  window : Ref .window
  tty : Bytes
  fd : Int

structure Client where
  ref : Ref .client
  session : Option (Ref .session)
  name : Bytes
  tty : Bytes
  activity : Timeval
  environ : List (Bytes × Option Bytes)
  dead : Bool

inductive Position where
  | top | bottom | left | right
  | topLeft | topRight | bottomLeft | bottomRight

inductive Direction where
  | up | down | left | right

structure PaneQueries where
  atPosition : Ref .window → Position → Option (Ref .pane)
  neighbor : Ref .pane → Direction → Option (Ref .pane)

structure Platform where
  intMax : Int
  uintMax : Int
  devPrefix : Bytes
  strtonum : Bytes → Int → Int → Option Int
  fnmatch0 : Bytes → Bytes → Bool
  caselessEq : Bytes → Bytes → Bool

structure Server where
  sessions : List Session
  windows : List Window
  panes : List Pane
  clients : List Client
  marked : FindState
  paneQueries : PaneQueries
  platform : Platform

structure Mouse where
  valid : Bool
  session : Option UInt32
  window : Option UInt32
  pane : Option UInt32

structure Context where
  itemClient : Option (Ref .client)
  queueCurrent : FindState
  mouse : Mouse

structure EntryFlag where
  letter : Option UInt8
  type : FindType
  flags : FindFlags

structure FindFailure where
  message : Bytes
  state : FindState
  reported : Bool
  fatal : Bool

structure FindSuccess where
  state : FindState
  toleratedFailure : Option FindFailure

abbrev ResolveResult := Except FindFailure FindSuccess

abbrev Resolve :=
  Server → Context → Option Bytes → FindType → FindFlags → ResolveResult

end Tmuxspec.Find
```

- Keep `sessions` in `strcmp` name order, session links in ascending index order, global panes in ID order, window pane lists in their native queue order and clients in the global client queue order. Keep backlinks consistent with the links. A finite geometry snapshot can provide `PaneQueries` as lookups on derived lists of positions and neighbors. Those tables can also be computed by the companion helpers. Decode mouse `-1` sentinels to none and interpret any other stored `int` ID as the C lookup's unsigned ID. `cmd-find.c:78–96`, `cmd-find.c:111–247`, `cmd-find.c:601–657`, `cmd.c:795–840`, `session.c:40–45`, `session.c:365–376`, `window.c:197–210`, `window.c:1237–1273`, `tmux.h:1706–1708`.
- Use bounded byte scans for splitting and numeric parsing and finite scans with explicit accumulators for first, best and unique. Match or delegate `fnmatch0` and case-insensitive position comparisons under the supplied platform semantics. For valid nonempty cyclic lists, offset stepping reduces to the signed displacement modulo the list's length, after parsing and validating the C bound. Use checked integer arithmetic for numeric slot offsets. These operations, optional lookup and the finite dispatch make a total Lean function with Std. `cmd-find.c:295–324`, `cmd-find.c:389–419`, `cmd-find.c:483–514`, `cmd-find.c:629–657`, `cmd-find.c:1069–1242`, `window.c:336–356`, `window.c:944–967`, `window.c:1252–1273`.
- Construct exact diagnostic bytes at the outer branch from the processed piece. Keep the message even for a quiet failure, with `reported = false` when C suppresses it. For recoverable failure and `CANFAIL`, produce a success with the retained state and `toleratedFailure = some failure` so preparation can continue. A fatal current-state result stays an error. `reported` indicates the emission of the exact payload, and `fatal` distinguishes the fatal reporter from `cmdq_error`. A queue adapter clears the affected slot on ordinary failure, retaining any emitted payload separately. `cmd-find.c:953–955`, `cmd-find.c:1002–1008`, `cmd-find.c:1014–1020`, `cmd-find.c:1244–1273`, `cmd-queue.c:512–529`, `log.c:155–165`.
- State the C-defined domain at the snapshot boundary. Live links and referenced windows must exist where C dereferences them, the item and client strings used in lookups must be readable, and an environment entry passed as an ID string must contain a readable value. Absent matches, stale saved identities, a missing current pane and a null client are representable, with the checks and fatal-default branch applied where C tests them. For completeness on arbitrary raw snapshots, use a separate snapshot-validation error before evaluation, or refine the input with a domain proof. Keep the actual `invalid current find state` branch reachable when the C code reaches its validity check and fails. `cmd-find.c:80–96`, `cmd-find.c:374–379`, `cmd-find.c:682–705`, `cmd-find.c:743–764`, `cmd-find.c:879–902`, `cmd-find.c:991–1008`, `cmd-find.c:1169–1175`, `cmd-find.c:1325–1339`.
