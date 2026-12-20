# Server model

The server model executes commands over session, window, pane and client
records. The interpreter joins these records to the option, environment and
paste buffer stores. The command queue adds command lists, shared targets,
hooks, waits and control output. Commands return output and state changes,
a command error, or an `outside` reason.

## What is modelled

### State and target resolution

`State` holds the session and window registries, an ordered client list, an
optional marked pane, three allocation counters, a pane activity counter,
a logical clock and the option trees. A session stores its id, name, links
from indices to window ids, current link index, history of link indices,
group fields, client count, times, directory and environment bindings.
`Session.linkAlerts` supplies alert bits by link index.
`Session.windowActivity` stores activity timestamps by window id for
activity ordering. `Session.dormantMark` remembers a link reference and
the window and pane ids of a mark that can become valid again after a
link change.
Several links can refer to the same window. A window owns a layout, pane
records and active and last-pane focus. Pane records include title, saved
start command and path, tty, pid, active point, input-disabled and dead
flags. Clients are addressed by list index and store session and last-session
ids, flags, control settings, sizes, environment and other client fields.
`Client.focused` supplies the focus flag for client formats.
A mark stores a session id, link index and pane id. The initial state
has empty registries, no mark, zero counters and the startup option roots.

`Server.WellFormed` has the following clauses.

- Session ids and window ids are each unique. Pane ids are unique across
  all windows. Sessions are strictly ordered by bytewise name and windows
  by increasing id. Every session, window and pane id is strictly below
  its respective next-id counter.
- Each session's link indices strictly increase. Its current index names
  an existing link. Its last-window indices are distinct and each names
  an existing link. The same window can occur under several indices,
  including indices in the same history.
- Each window's layout root has at least one occupied pane cell. The pane
  record ids equal the layout's pane list in order. That list is a
  permutation of the root's occupied pane ids. The active pane belongs to
  the window. Last-pane ids are distinct, belong to the window and differ
  from its active pane.
- Each link points to a live window and each live window has at least one
  link. Every present client session id refers to a live session. A
  present mark names a live session, a link of that session and a pane
  belonging to the window reached through that link.
- The session and window option trees have exactly the corresponding
  live ids, up to permutation. The pane trees likewise match the pairs
  of pane ids and owning window ids.

These clauses concern registries and references. Layout geometry has a
separate predicate `WF` and `WellFormed` permits a layout that fails it.
`ClientsWF` separately requires exact attached counts and live
last-session references. Group consistency is outside `WellFormed`.
`Ungrouped` states that every session has no group. A stale mark like
the one tmux can retain after a cross-window pane swap is kept apart as
`displacedMark`: `WellFormed` allows it, and target resolution hides it
while its original link is gone.

`toFind` projects the records and current and last selections for the
target model. It includes the effective pane base index and pane rectangles
with the model's border adjustments, and derives PTY presence from pid and
dead status. The mark is projected only when its session, link, window and
pane can all be found. An invocation supplies a client index if present
and a saved target. `Invocation.callerDirectory` and `Invocation.callerHome`
supply the working-directory observation and home fallback.
`Invocation.formatLocals` supplies invocation-local format names and
values, such as a listing's `line`. `Exec.Full` adds the environment and
paste buffer stores. `Exec.WellFormed` requires the server invariant,
exactly one environment map per live session and distinct buffer names
and live orders.

### Sessions and windows

- `new-session` covers detached creation, creation without a client,
  and creation that attaches the registered control caller. Attachment
  saves the old session and resets the client's key table.
  The first window of the new session uses the caller's dimensions in
  `latest` mode when the caller is eligible for sizing. `largest`,
  `smallest` and `manual` start at the session's `default-size`, as does
  `latest` with an ineligible caller. The first dimensions also set the
  manual-size baseline. `-P` prints before deferred resizing.
  Fresh attachment answers `outside` when the caller's previous session
  qualifies for the `destroy-unattached` sweep after the handover.
  `-s` and `-n` supply names, `-x` and `-y` supply initial
  dimensions on admitted inputs, and `-P` with optional `-F` prints the
  new target. The interpreter prepares the session environment using
  `update-environment`, `-E` to suppress client copies and `-e` for
  explicit assignments. On an existing session, `-A` uses the client
  attachment path. `-D` and `-X` detach destination peers, `-c` sets the
  session directory, `-E` suppresses the environment update and `-f`
  sets client flags. The attachment bypasses creation-only options such
  as `-e`, `-d` and `-P`. A caller without a terminal gets
  `open terminal failed: not a terminal`. A terminal peer that needs a
  parent signal under `-X` takes the command outside. A `-x -` or `-y -`
  dimension on creation can take the registered caller's size.
- `new-window` resolves `-t` as a window index request. It covers
  `-n`, `-d`, `-a` or `-b` to make an index available next to an
  anchor, `-S` to reuse a matching link, `-k` to replace an occupied
  index, `-E` for an empty pane and `-P` with `-F`. Grouped
  creation, `-c` and `-e` are outside. Spawn takes supplied pid
  and tty values and records start command and path. The initial size
  uses eligible attached client sizes according to `window-size`, with
  `default-size` as the fallback when no client size applies.
- `has-session` tests resolution. `rename-session` and
  `rename-window` take `-t` and expand and clean the name. A
  session name must be unique. Window rename disables automatic rename
  in the local options. Names whose expansions contain bytes outside
  printable ASCII and names with unavailable expansions are outside.
- `select-window` resolves `-t`, uses `-n`, `-p` or `-l` for
  navigation and uses `-T` to toggle from the selected window to the last
  one. `next-window`, `previous-window` and `last-window` resolve a
  session and use index order or last-window history. With `-a`,
  next and previous search for a link with bell, activity or silence
  flags. The search wraps in index order and reports the usual error
  if it finds no alert or returns to the current link.
- `link-window` and `move-window` take `-s` and `-t`, with
  `-a` and `-b` for index insertion, `-k` for replacement and
  `-d` for detached selection. `move-window -r` renumbers the
  target session after resolving the source. The relocation path can
  also renumber automatically when `-s` is absent. `swap-window`
  exchanges the source and target bindings and handles the `-d`
  selection path. `unlink-window -k` permits removal of the last
  link to a window. The model releases unlinked windows and their pane
  option trees, and removes sessions that lose their final link.
- `kill-window` removes the window and all its links. `-a` takes the
  other-window path and evaluates the `-f` format against each candidate
  winlink as the kill proceeds. The
  interpreter routes `kill-session` through the client model. It handles
  selection by `-t`, the other-session `-a` path and its `-f`
  filter in the candidate session's scope, and the `-C` no-op for alerts. The client code also has a
  grouped `-g` selection path for supplied group state. Window commands
  retire clients from a session that loses its last link. Group relocation and
  renumbering have input guards. Each client handover can sweep eligible
  unattached sessions before the outer disposition resumes. The outer
  disposition destroys its victim only if that session is still live.
  A window held by the outer kill stays live through the sweep until the
  kill releases it.
- `list-sessions` and `list-windows` enumerate sessions or winlinks.
  `list-windows -a` lists across sessions, otherwise it uses the
  session target. Both use `-O` and `-r` for sort and direction,
  `-f` to filter and `-F` to render. With fixed UTC formatting, the default
  session listing renders each session's recorded creation time. With the
  wall-clock default it answers `outside` if a session passes the filter.

Without `-c`, `new-session`, `new-window` and `split-window` use the
caller's working directory when supplied for an unattached caller.
The directory choice can fall back to a session directory or the caller's
home. If a pane is created and no usable directory observation is supplied,
the executable answers `outside caller directory unavailable`.

Creating a window records pending activity even when `monitor-activity`
is off. If monitoring is already on, the alert callback can mark an
inactive link after the creation command. Enabling monitoring later
leaves the activity pending. `attach-session` checks the pending flags
of every window linked to the destination session and can mark an
inactive link even when its pane has produced no output. The `client`
protocol request with a session id seeds an already-attached client.
To replay an attachment, register the client with `-` as its session and
run `attach-session` from that client. `created_window_activity_on_attach`
checks the link flags for a window with monitoring enabled
after creation.

Pane output and bell input enter the model as `alert-activity <pane-id>`
and `alert-bell <pane-id>`. `alert-tick <seconds>` advances the silence
timers. Alert formats read the resulting flags from the session's links.

### Panes and layouts

- `split-window` adds a pane of the target's layout class, with horizontal or
  vertical split (`-h` or `-v`), before (`-b`), full span
  (`-f`), size (`-l` or percentage `-p`), detached selection (`-d`) and empty pane
  (`-E` or an empty command). It handles `-P` and `-F` output,
  `-T` title, the `-s`, `-S`, `-R`, `-B` style and border
  settings, and the `-k` and `-m` remain-on-exit settings.
  `-c` expands against the target session's current window.
  A relative result is joined to the spawning client's base directory.
  `-e` applies assignments in order to the child environment and leaves
  session and global environment entries unchanged. Floating `new-pane`
  also supports a literal `-c` and `-e` assignments. A floating creation
  with `-Z` zooms the window on the pane that ends up active, except with
  `-A` or `-O` in a window that was not zoomed.
  A full-size tiled split in a mixed window reserves space at the root.
  Its size check counts every child along the split axis. Refitting
  resizes the tiled children and keeps the floating rectangles. The new
  pane goes at the head of the pane list with `-b` and at the tail otherwise.
  When a mixed window is zoomed with an active overlay, splitting a hidden
  float restores the saved layout before the split. Without `-Z` the result
  stays unzoomed.
  `-I` needs pane input. A `-W` split outside a command queue answers
  `outside`. Removing the new pane can end a queued wait. A queued wait
  that the pane's own process would end never observes that exit, since
  process exits are outside the model.
- `kill-pane` can kill one pane or keep it and kill the others with
  `-a` and optional `-f`. Killing the only pane goes through
  window destruction. Bulk kill unzooms before expanding the filter, even
  when every candidate is rejected. `select-pane` and `last-pane` handle
  focus and history, directional neighbours with `-L`, `-R`,
  `-U` and `-D`, marking and clearing with `-m` and `-M`,
  input enable and disable with `-e` and `-d`, style set and get
  with `-P` and `-g`, and title update with `-T`. `-l`
  selects from history. Selecting a hidden pane restores the layout using
  the old focus and then raises the selected pane if it is floating.
  Directional selection in a mixed zoomed window unzooms to find the
  neighbour and restores zoom before applying the selection. The unzoom
  copies edited overlay cells into the saved layout even if focus stays put.
  Command titles come from argument expansion.
- `swap-pane` takes source and target, with `-D` or `-U` for
  an adjacent pane and `-d` for detached selection. It exchanges
  pane slots, including across windows, and reparents option trees.
  Directional swaps visit tiled slots. `-Z` restores zoom.
  `rotate-window` rotates pane slots and focus with `-D` or `-U`.
  In a mixed window, it copies each pane's displayed rectangle with its
  cell. A float created with `new-pane -ZA` in a window that is not zoomed
  can still carry its initial full-window rectangle into the rotation.
- `break-pane` takes `-s`, `-t`, `-d`, `-a` or `-b`,
  optional name `-n` and `-P`/`-F` output. It relinks an
  existing one-pane window or creates a window for the removed pane.
  A mixed source stays unzoomed when the destination index is occupied.
  `-W` is outside. `join-pane` and `move-pane` use source and
  target panes, `-h` or `-v`, `-b`, `-f`, `-l` and `-d` for tiled
  placement, size and selection. `join-pane` also accepts `-p` for
  percentage size. They remove the source slot and reparent the pane.
  Mixed transfers with `-f` reserve the destination cell at the root and
  insert the transferred pane beside the target in the pane list and
  z-order. They unzoom both windows. A non-detached transfer selects the
  destination link. If another pane there is modal, it keeps focus.
  Otherwise the transferred pane takes focus.
  Moving a floating pane to new coordinates refits the displayed geometry
  of every pane with a live cell. This applies a floating sibling's cell
  dimensions when a preceding `new-pane -ZA` left its displayed pane
  at the dimensions used to spawn it.
  `move-pane -M` answers outside.
- `resize-pane` applies absolute `-x` or `-y` sizes and directional
  adjustments. History trimming with `-T` takes precedence over zoom
  and resizing. It leaves the model's geometry, focus and zoom state
  intact. Resizing a floating pane over a zoomed window changes its live
  cell and keeps the zoom. Unzooming copies that geometry into the saved
  layout. An invalid argument leaves earlier cell edits in place and returns
  its diagnostic. The command handles width, height, then up, down, left and
  right in that order. The visible layout shows the cell edits immediately.
  Pane geometry keeps the last applied rectangle until the next operation
  that applies the layout to the panes. The model omits the terminal grid and
  scrollback. Mouse resize answers outside.
  `resize-window` uses dimensions or directional
  adjustments and sets manual window size. `-A` takes the componentwise
  maximum across eligible clients in all linked sessions. `-a` takes
  the componentwise minimum. If both flags are supplied, `-A` wins.
  Per-window client caps apply before the request is stored. With no
  eligible clients, the target session's `default-size` supplies the
  request. Manual recalculation applies the layout minimum to the
  visible size.
  `select-layout`, `next-layout` and `previous-layout` use tiled
  presets, classic layout strings, previous layout with `-o`, preset
  navigation with `-n` or `-p`, and spreading with `-E`.
  The interpreter also admits the supported JSON layout application
  through the layout model. Undefined layouts and unavailable size,
  title, filter or print expansions return outside.
- `list-panes` enumerates panes in the target window, in a session with
  `-s` or across sessions with `-a`, with `-O`, `-r`, `-f`
  and `-F`. `display-message` takes a pane target and an argument or `-F`,
  with literal `-l` and delay validation. The selected `-c` supplies format
  fields when it belongs to the target session. `-j` parses and normalizes
  JSON with the layout parser. `-v` prints the trace for plain text and
  ordinary braced lookups. `-I` reports an error for a nonempty pane
  and succeeds without input when no pane is selected. Without `-p`,
  a control client receives a `%message` line and a missing delivery client
  takes no action. Delivery to the issuing control client is inside its
  reply block. Delivery to another control client is reported as a notice,
  including with notes off. Terminal status-line output, format enumeration
  and live pane input require additional observations.

`clear-history` clears the selected pane's recorded scrollback size and scroll
offset. It preserves the stored limit and collected count. The `-H` flag needs
the screen's hyperlinks.

`respawn-pane` retains the pane ID, layout and focus. `respawn-window` keeps the
first pane in pane-list order, fills the window with it, clears its focus history
and selects the target link on success. It rebuilds the peer links in a
session group. A live pane prevents respawn without
`-k`, before the layout check. In an unzoomed, nonmodal window the retained
pane becomes a tile at full window size, including when it was floating.
The model uses the supplied process ID and tty and supports empty
respawns with `-E`. Omitted command and directory arguments keep their previous
values. The spawn request expands `-c` and carries `-e` environment assignments.
Unavailable directory formats answer outside. Program execution and screen
contents remain open.

### Clients

- `attach-session` attaches a control client. It can select the
  destination pane and window, expand `-c`, apply `-f` and `-r`,
  suppress environment update with `-E` and detach destination peers
  with `-d`. The server interpreter leaves `-x` parent signaling
  outside. Terminal attachment needs terminal state.
- `switch-client` selects the client with `-c`, changes sessions
  by `-t` or navigates with `-n`, `-p` or `-l`, uses
  `-O` to select ordering, and handles `-E`, `-r` and `-T`.
  The latter tests a fixed set of key table names and names currently
  used by clients. The model records last session, activity, flags,
  attached counts and environment changes. Terminal clients can take the
  command outside.
- `detach-client` selects with `-t`, detaches other attached
  clients with `-a`, or detaches clients of the session named by
  `-s`. It marks the selected control and terminal clients to exit.
  An empty `-E` command leaves the selected clients in place. A
  nonempty `-E` needs a shell process. `-P` detaches control clients
  like a plain detach and answers `outside` with
  `detach terminal parent signal` when a selected victim is a terminal
  client. A client already marked to exit, by
  `server-access`, `kill-session` or an earlier `detach-client`, is left
  as it is, since `server_client_detach` returns for a client with
  `CLIENT_EXIT` set (`detachSelects_exiting`), and a `detach-client` that
  marks no client schedules no resize for the settlement
  (`Exec.sizeSchedule`).
- Attachment, switching and detachment scan sessions in name order after
  updating client counts. `destroy-unattached on` removes an unattached
  session. `keep-last` removes it when another group member remains,
  and `keep-group` also removes ungrouped sessions. The scan reevaluates
  group membership after each removal. Losing a client runs the same
  scan, once, where tmux's `server_client_lost` does. A command-line client
  is lost in the queue round where its own items run out; `settleQueue`
  scans after that round's size recalculation (`Exec.exitSweep`), so an
  unattached session given the option closes when the command that set it
  ends, and its notices and hooks follow the exit's resize notices. A
  disconnected control client is lost at the disconnect, and the scan runs
  before its detach and close hooks (`Exec.lossSweep`). `server_client_lost`
  calls `recalculate_sizes` before the scan. That call recounts
  attachments, which the model does when it drops the client, and only
  flags new window sizes: `server_client_loop` applies them after the
  queued hooks, which is where the model's settlement applies them. A
  `manual` window is resized at once, but losing a client cannot change its
  size. The notices written at the loss, `%client-detached`, the scan's, and
  any hook or waiter output drained from the loss (`Exec.rekeyResult`), go out
  before the layout notices of that resize (`Exec.withNotices`;
  `cli-exit-sweep/disconnect-shared-window`,
  `cli-exit-sweep/disconnect-shared-window-hook`,
  `cli-exit-sweep/disconnect-shared-window-waiter`,
  `cli-exit-sweep/detach-queued-shared-window`). Clients that `server-access`
  removes, and control clients that `detach-client` or `kill-session` sends
  away, are lost when the queue settles with no work left, and that
  settlement runs the scan after the recount (`Exec.exitLost`; the access
  loss sweep in `tmuxspec-replay-access`). An attached client removed by
  `server-access` emits `%client-detached` (`Exec.retiringClientDetaches`) and
  fires `client-active`, `client-detached` and `client-closed` hooks: an
  attached control client exits on `MSG_EXIT` without `MSG_EXITING`
  (`client.c:client_dispatch_wait`), keeping its session until
  `server_client_lost`, so its hooks read its pre-sweep snapshot, its single
  unattached scan always runs after `%client-detached` regardless of later
  recounts (`Exec.accessControlLoss`, `Exec.exitScanHeld`), and the
  shared-window resize runs after the hooks (`Exec.postAccessPlan`), while an
  attached non-control client sends `MSG_EXITING` (`client_dispatch_attached`),
  resizes first, resolves hooks against the surviving sessions, and follows
  the same recount rule as `detach-client` (`Exec.detachMarks`,
  `Exec.exitStaleState`); an unattached control client fires only
  `client-closed`. Between `server-access` and `detach-client` in one
  command list, the first mark decides how the client leaves. After
  `server-access -d`, `detach-client` on the same client does nothing, and
  the client leaves with `access not allowed`. After
  `detach-client`, the recheck of `server_acl_update` only sets
  `exit_message`, which `server_client_check_exit` ignores for the
  `CLIENT_EXIT_DETACH` type it sends as `MSG_DETACH`, so the recheck keeps
  the detach mark (`Clients.detachExit`, `recheck_keeps_detach`) and the
  client leaves as a detach: `%exit` with no message on a control client,
  and the detach order of notices and hooks (`detach_order` in
  `tmuxspec-replay-access`). The client keeps its exit type apart from its
  message (`Client.exitDetach`, set by `Clients.exitingClient` for
  `detach-client`). A session kill, by `kill-session` or by the session's
  last window going away, goes through `server_destroy_session`, which
  clears the session and sets `CLIENT_EXIT` but keeps `exit_type` and
  `exit_message`, so the first mark still decides the exit line: an access
  message survives a later kill (`sessionExit_keeps_access`,
  `exitingClient_keeps_access`), and a detached client stays a detach
  through the kill and a later `server-access -d`
  (`exitingClient_keeps_detach`, `recheck_after_session_loss`). Whatever
  its message, a client that lost its session while attached leaves as
  `kill-session` sends it away, with the same notices and hooks
  (`Clients.pendingSessionExit`), and a `detach-client` after the kill
  fails with `can't find client`, since `cmd_find_client` skips clients
  without a session. `detach_order` replays every order of two or three of
  `server-access -d`, `detach-client` and `kill-session`, `kill-session`
  alone, five orders with `unlink-window` of the session's last window,
  and `detach-client` then `rename-session`, for a control and a terminal
  client. A terminal client answers `MSG_DETACH` with `MSG_EXITING` as a
  control client does (`client_dispatch_attached`, `client_dispatch_wait`),
  so `detach-client` marks it the same way and the settlement loses it with
  the same scan, notices and hooks. `server_client_detach` copies the
  session's name into `exit_session` at the mark and
  `server_client_check_exit` sends that name with `MSG_DETACH`, so the
  client prints `[detached (from session b)]` with the name the session had
  at the detach (`Client.exitSession`, `Clients.exitLine`,
  `exitingClient_detach_line`), through a later kill and
  `server-access -d` (`exitLine_after_session_loss`) or rename. For a
  control client, `-P` sends `MSG_DETACHKILL`, which `client_dispatch_wait`
  (`client.c`) answers with `MSG_EXITING` just like `MSG_DETACH`, printing
  bare `%exit` with no `SIGHUP` (`control_detachp*` in
  `tmuxspec-replay-access` and `detach-p/*` in the corpus). `-P` stays
  outside (`detach terminal parent signal`) only when a selected
  non-exiting victim is a terminal client, after which `client_main` sends
  `SIGHUP` to its parent process; a terminal client already marked to exit
  returns early in `server_client_detach` (`pty_access_detachp`,
  `pty_detach_detachp`).
  Once `detach-client`, `kill-session`, or `server-access`
  marks a control client to exit (`accessExit.isSome`), `noteLines` suppresses
  subsequent control notifications to it while preserving `result.controlOutput`
  (such as `display-message` `%message` lines; `CONTROL_SHOULD_NOTIFY_CLIENT`
  vs `server_client_print`). With sizes deferred,
  `detach-client` runs no scan of its own (`detach_counts`): the client
  keeps its session until that settlement, as `server_client_detach` only
  marks it, so when nothing recounted after the mark the scan and its
  hooks come after `%client-detached` and the `client-detached` and
  `client-closed` hooks, as in `server_client_lost` (`wait-loss/sweep-detach`,
  `wait-loss/sweep-detach-waiting`, `wait-loss/sweep-quiet-*`; the other
  order is below). A
  session a later round, hook or job gives the option stays until the next
  loss (`cli-exit-sweep/*`). Those cases check that tmux is still running by
  its process id, because the harness's usual check is a command-line client
  whose exit would be such a loss. The executable answers `outside` with
  `exit sweep disposes a locked or exiting client` when the scan would
  close the session of a locked or exiting client, and with
  `exit sweep and pending job order` when a background job finishes after
  the command-line client is lost while a session is eligible, since tmux
  orders that job and the client's exit by event delivery
  (`ExecExitSweepLocked`, `ExecExitSweepJob`, `ExecExitSweepDisconnect`).
  tmux's `MSG_EXITING` handler calls `server_client_set_session` with no
  session, which scans with the attached counts of the last
  `recalculate_sizes_now` (`resize.c`), and that recount skips clients
  marked to exit; the loss then scans once more. `detach-client` only
  marks the client (`server_client_detach`), so for a client it sent away
  the first scan still counts it unless something recounted after the
  mark. In the pinned source these commands recount when they succeed:
  `select-window`, `next-window`, `previous-window`, `last-window`,
  `next-layout`, `previous-layout`, `link-window`, `move-window`,
  `unlink-window` and the lock commands always; `kill-window` and
  `kill-pane` when a window goes (`server_kill_window`); `kill-session`
  and `break-pane` when a session goes (`server_destroy_session`);
  `attach-session`, `switch-client` and `new-session` when they set a
  client's session (`server_client_set_session`); `new-window -S` when it
  selects an existing window without `-d`; `swap-window` of two
  different windows; `refresh-client -C`; `join-pane` and `move-pane`
  when they move a pane; `select-layout` when it changes the layout; and
  `set-option`, `set-window-option` and `set-hook` when they reach
  `options_push_changes` (`options.c`). No other command recounts,
  `display-message` and a plain `new-window` included. After a mark the
  queue records per command whether it recounted (`Exec.commandRecount`
  into `QueueData.exitRecount`). With no recount the scan reads the
  leaving clients still counted (`Exec.exitStaleState`) and the detach
  notices come before the sweep's (`Exec.quietDetach`;
  `wait-loss/sweep-quiet-*`). After a recount the scan at `MSG_EXITING`
  closes the sessions, so their notices come before `%client-detached`
  (`wait-loss/sweep-recount-*`, `ExecExitSweepRecount`). It answers
  `exit sweep and client exit order` in four cases. With no recount, when
  a session is eligible before the leaving clients go: tmux closes it at
  `MSG_EXITING` and the rest at the loss. The model answers so for any
  such session, recount or not, when a leaving client was not sent away
  by `detach-client` keeping its session. After a recount, when a hook or
  an event wait would see the events of that scan: tmux runs them
  between the scan and the loss, so a `session-closed` hook's command
  comes before `%client-detached` (`cli-exit-sweep/recount-hook`). When the
  model cannot tell whether a command recounted and a session closes:
  `set-option`, `set-window-option` or `set-hook` with `-q`, `-u` or `-U`
  that leave the options as they were, `select-layout` without `-n`,
  `-p`, `-E` or a layout, `join-pane` or `move-pane` that move no pane,
  `set-hook -B`, and any settlement with a hook monitor. And when the
  settlement loses more than one client and the scan closes a session,
  since each loss scans once, in the order the events arrive
  (`ExecExitSweepOrder`).
  The scan is a plain `RB_FOREACH` over the session tree, and
  `session_destroy` takes the current session out of the tree before the
  walk steps on through its stale links. When that session had two
  children, the step skips its successor. When it was a right child
  without a right subtree, the walk goes back to its parent and passes
  sessions again; those were not eligible and cannot become so, since a
  removal only lowers group counts. The model does not keep the tree. It
  answers `outside` with `unattached sweep walk skips a session` when its
  name-order scan closes a session that has an earlier session still
  present and then closes the session right after it: only then can a
  skip change the result. With three sessions the middle one always has
  two children, so there the check is exact. A skipped session stays until
  the next `server_client_set_session` or `server_client_lost`, which only
  another command or client loss brings, and in every mode a command run
  before that lists it. The check runs in `Clients.settle` (attachment,
  switching, detachment and `new-session -A`) and in the scans for lost
  clients (`Exec.lossHold`; `cli-exit-sweep/walk-skip`, `walk-three`,
  `switch-walk`, `switch-walk-skip`, `case_exit_sweep_walk_skip`), and in
  the scans inside a disposition visit (see the window commands below). A client still assigned to a
  collected session follows `detach-on-destroy`. It moves to the
  selected live session with an empty last-session reference, or exits.
  Other clients keep their current session and lose a last-session
  reference to a collected session. Surviving sessions keep their links
  and get recounted, and destination activity is updated on a move.
  Each removal reports the session closure before draining its winlink
  tree. For a session with windows at indices `0`, `1` and `2`, dropping
  index `2` with `renumber-windows` on rebuilds the tree from `0`, then
  `1`. Automatic removal then reports the window at `0` before the
  window at `1`.
  The queue keeps removal outside when pending work or hooks would
  observe it. Explicit kills that
  trigger a second removal scan are outside. The scan proof covers the
  client transition and leaves one-shot client loss and reentrant scans
  open.
- `list-clients` has session targeting, `-O` and `-r` for ordering
  and `-f` and `-F` for filtering and formatting each client's row.
  A terminal row can use an explicit format that needs only recorded
  fields. The default printed terminal row requires terminal observations.
  `list-commands` lists all
  parser rows or the row resolved from a supplied name, with `-F` for
  a custom format. `refresh-client` records flags with `-f` or
  `-F`, control pane output settings with `-A`, and dimensions with
  `-C`. It can emit pause and continue notices. A removal with `-B`
  succeeds without a subscription notice. Adding or replacing a
  subscription reports `outside` because notifications run on a timer.
  Terminal offsets, redraw, clipboard and colour reports are outside. Sizing depends on the admitted client observations and
  window size mode.
- Attachment, switching, refresh, locks and session removal use a resize
  plan for the affected windows. The size calculation handles all four
  window-size modes. An unrecognized numeric value supplied by a custom
  option catalog uses the componentwise minimum and still applies per-client
  caps. The shipped catalog only accepts the four named values. When
  `new-session -A` attaches to an existing session, it updates that
  window's latest client. The lock timer update follows the attaching
  client's identity across removals from the roster.
- The client-side `kill-session` can move or detach clients as it removes
  sessions. `kill-server` clears the live records and produces control
  exits. For `detach-client` and `kill-session`, exiting control
  clients keep their queue indices until settlement. Commands that run
  after the mark send such a client no notifications, as
  `CONTROL_SHOULD_NOTIFY_CLIENT` (`control-notify.c`) skips clients marked
  `CLIENT_EXIT`; its own replies still arrive (`Exec.noteLines`;
  `wait-loss/sweep-quiet-window`). Surviving control
  clients receive `%client-detached` at retirement, after the queued
  replies. For every client that exits through `detach-client` or a
  destroyed session, `client-detached` and `client-closed` fire at
  retirement, after the notice, and resolve the hook target using the
  surviving sessions (`wait-loss/middle-hook-detach`). When nothing
  recounted after the detach mark, or a control client lost access, those
  hooks are queued before the scan, so
  their `hook_session` fields come from the sessions before it while the
  target still resolves among the survivors
  (`Exec.retiredSessionClientPayloads`; the `_sweep` cases of
  `detach_order`). When a settlement
  retires a client while two or more hook-emitting clients (`retiringHookClient`,
  including `server-access` removals) are exiting and either hook
  is registered, the queue returns `outside client retirement order`.
  `server_client_check_exit` sends every exiting client its exit message
  in the same pass, whatever its queue holds, and the losses then follow
  the closing client sockets. The model retires every exiting client at
  that settlement (below), so the count takes every exiting client. A
  single retirement and batches without
  either hook are modelled.
- An exiting client waits for no queue's wait, its own included. In the
  pinned source the order is:
  1. A command marks the client exiting: `server_client_detach`
     (`server-client.c`) for `detach-client`, `server_destroy_session`
     (`server-fn.c`) for a client left without a session,
     `server_client_command_done` for a command-line client whose list has
     run.
  2. `server_loop` (`server.c`) calls `cmdq_next` on the global queue and
     on each client's own queue (`cmdq_get`, `cmd-queue.c`) until no queue
     fires an item: each is empty or waits at its head. Only then does
     `server_client_loop` call `server_client_check_exit` for every client.
  3. `server_client_check_exit` (`server-client.c`) reads no queue. A
     control client waits until its pending output is written
     (`control_all_done`), any client until its files are flushed; then it
     sends the exit message.
  4. The client answers `MSG_EXITING`, which clears its session and
     recalculates sizes, and closes. `server_client_lost` removes it from
     the client list, continues its channel and event waits
     (`cmd_wait_for_client_lost`, `cmd-wait-for.c`), runs its own queue
     once (`cmdq_next(c)`), then fires `client-detached`, whose control
     sink writes `%client-detached` to every control client at once
     (`control_client_detached_cb`, `control-notify.c`) and whose hooks are
     queued, then `client-closed`, recalculates sizes and runs
     `server_check_unattached`.

  No queue holds the loss back, the exiting client's own included:
  `server_client_check_exit` reads none. The model's settlement is that
  point. `settleQueue` retires every exiting client (`retiringIndex`),
  whatever any queue holds, and renumbers the queues of the clients after
  it (`settledQueue`). Once the queues stop, an exiting client's own queue
  is empty or waits at its head: on a channel or an event, which its loss
  releases, or on the pane a `split-window -W` created, which it does not.
  `server_client_lost` sets `CLIENT_DEAD` before it releases those waits
  and runs the queue, and `cmdq_fire_command` (`cmd-queue.c`) returns an
  error for every command of a dead client, so the rest of its list never
  runs (`wait-loss/dead-*`, which set an option after the wait). That one
  `cmdq_next(c)` still walks the queue up to the first item that waits: a
  continued item is removed, a fresh command fails and takes the rest of
  its group, and a fresh callback runs, each fired item numbered as usual.
  The callbacks write only to the client that is gone, so what they leave
  is shared state: `cmd_source_file_complete_cb` (`cmd-source-file.c`)
  clears the stored configuration causes, and a later `source-file` from
  another client does not print them (`wait-loss/source-*`,
  `wait-loss/if-shell-source`, `wait-loss/run-shell-source`;
  `wait-loss/run-shell-empty` holds the empty `-C` callback). The model
  releases the waits for every exit reason (`pendingSessionWaits`,
  `ownWaitReleased`), retires the client, makes the same walk without
  running anything (`failDeadQueue`: `deadFired` lists the items the walk
  fires, the counter moves by that many and a source completion among them
  clears the causes) and drops its queue with its other records
  (`purgeDeadClient`). On disconnect `drainDeadClient` runs the items and
  keeps the replies and notices from before each one (`silenced`), since
  all they write goes to the client that is gone
  (`wait-loss/source-disconnect`). A pane wait stays in the dead queue:
  when the pane goes, `window_pane_wait_finish` (`window.c`) sets the dead
  client's return code and continues its item, but `server_loop` runs only
  the queues of clients still in the list, so the rest of its list never
  runs. The walk fires nothing at that head and `purgeDeadClient` drops the
  pane's registration with the queue, so a later kill of the pane continues
  nothing (`wait-loss/pane-detach`, `wait-loss/pane-kill-session`). A pane
  the exiting command itself destroys continues the item at once, and the
  rest of the list runs before the loss (`wait-loss/pane-own-session`).
  Any retirement sets `exitLost`, so the
  client goes through that settlement's loss scan after the recount, the
  last steps of `server_client_lost`. A settlement that leaves no queued
  item and no job ends the step as done, not blocked. `kill-session`'s deferred exit goes
  through the same settlement.

  Jobs complete in the model's drain, before the settlement. In tmux a
  job's completion and the loss are separate events. The loss waits for
  the client to read the exit message, which `server_client_check_exit`
  sends at the end of the pass that stopped the queues at the earliest,
  and to answer `MSG_EXITING`, which the server reads in a later pass of
  the event loop. `run-shell -C` with no delay or `-d 0`, and `run-shell
  -d 0` with no command, make their timer due at once (`event_active` or a
  zero `evtimer_add` in `cmd_run_shell_exec`), so `cmd_run_shell_timer`
  runs in the next pass, before that answer can arrive: the commands it
  queues run with the exiting client still in the list, those it appends to
  that client's own queue included (`wait-loss/job-own-queue`,
  `wait-loss/job-target-client`, `wait-loss/job-other-client`). The model
  completes such a job before the settlement as it completes any job
  (`timerJob`, `ExecLossJobCases`). A background job with no commands does
  nothing when it completes, so its order does not show
  (`inertJob`, `wait-loss/job-inert`). Two cases answer `outside`. Any
  other job that would complete while a client is exiting answers
  `client loss and pending job order` (`lossJobHeld`): a timer with a
  positive delay, a shell process (`run-shell` without `-C`, `if-shell`),
  a `source-file` read, and a second job completing while the same exit is
  pending (`exitJobRan`), whose pass can follow the client's answer. tmux
  orders those against the loss by time. One that completes after the loss
  runs its callback with the client it holds (`cdata->client`):
  `cmd_run_shell_timer`, `cmd_run_shell_callback` and
  `cmd_if_shell_callback` put the commands for a dead client in its queue
  (`cmdq_append`) or after its waiting item, which they continue, and that
  queue never runs again. The reference they hold, which
  `cmd_run_shell_free` and `cmd_if_shell_free` drop through
  `server_client_unref`, only keeps the dead client's memory
  (`ExecLossOrderCases`). The other is a client lost,
  at a settlement or on disconnect, while a source completion or a pending
  `source-file` read credited to it waits in another queue (`lost client's
  source completion in another queue`, `sourceElsewhere`). A global hook's
  `source-file` runs in the global queue, where tmux has no client for it
  (`cmdq_get_client`), but the model credits it to the current client; tmux
  still finishes that read and runs that completion after the loss, the
  model would drop both with the client (`purgeDeadClient`, `purgeBody`).
  Every command that can make a client exit at a settlement reaches it:
  `detach-client`, `kill-session`, `kill-window`, `kill-pane`,
  `unlink-window`, `break-pane`, `join-pane`, `move-pane`, `move-window` and
  `server-access -d`. `attach-session -d`, `new-session -A -D` and
  `kill-server` remove clients at once and answer `not yet modelled` while
  other work is queued, which such a completion always is
  ([witnesses](../Tmuxspec/Server/ExecCoverageExclusions5.lean)). Only
  `run-shell`, `if-shell` and `source-file` start jobs, so their rows list
  `client loss and pending job order` and `exit sweep and pending job
  order`, each with a witness where a job of that command answers it
  ([job witnesses](../Tmuxspec/Server/ExecCoverageJobOrder.lean)). The `wait-loss/*`
  cases check the order with a control client waiting on `wait-for`.
  Everything written after a retirement in the same step uses the shifted
  indices: the rename notices recorded at the settlement, the `wait-for -E
  -v` lines queued when it fires `client-detached`, and what the following
  drain writes. `rekeyAfter` moves all of them back to the step's client
  list, matching clients by `created`, and leaves what was written before
  the settlement as it is. `rekeyAfter_replies_own_index` and
  `rekeyAfter_notices_own_index` prove that, under `ClientIdentityWF` for
  the step's list, the replies and notices written for a surviving client
  land at that client's own index in the same order, and nothing else lands
  there (`wait-loss/middle-*`, where the middle of three clients retires and
  the third resumes or prints in the same step).
  `start-server` succeeds on the running model. `show-messages`
  covers the empty `-T` result for an all-control client list without
  `-J`. The `-J` form needs live job records. The form with neither
  flag needs the timestamped message log. A populated `-T` listing
  needs terminal information.

`clear-prompt-history` removes server-wide entries of one type or both types. The
`show-prompt-history` command prints numbered `command` and `search` histories,
including the headings for empty histories. Both report an error for unknown
types. `Params.initialPromptHistory` supplies the initial entries. Interactive
prompt input and automatic history file I/O remain open, as does printing into
an attached terminal pane's view mode.

`suspend-client` resolves its client target and handles inactive clients and
target errors. Suspending a live client requires terminal and process effects.

### Options, environment and paste buffers

The interpreter resolves the option target and calls the option model
for `set-option`, `set-window-option`, `set-hook`,
`show-options`, `show-window-options` and `show-hooks`. It uses the
model's scope, inheritance, array, quoting and conversion rules, and handles
supported format expansions in names, set values under `-F` and show rows
under `-F`. The commands use `-t` for targeting, `-s`, `-g`, `-w` and `-p`
for scope where admitted, `-a` to append, `-o` to protect a local value,
`-u` or `-U` to unset and `-q` to suppress the handled errors.
`show-options` supports inherited reads with `-A` and includes hooks with
`-H`. The option shows that accept `-v` can print values alone. See
[Options model](options.md).

The interpreter returns outside for unavailable conversions or scope,
parser-environment changes inside option values, and writes that need host
effects such as rebuilding terminal key decoding after a `user-keys` push.
`set-hook -B/-E/-R/-T` and `show-hooks -B` are outside. The interpreter
can store hook values and the queue can execute admitted stored after-hooks.

A successful `automatic-rename` push marks active panes in all enabled windows.
At the client-loop pass after the queue drains, the server reads each marked window's
effective `automatic-rename-format` with window and active pane context and emits
`window-renamed` on a rename. A listing in the same command list sees the old name.
Later pane activations trigger another check for windows the naming pass has seen.
A repeat check that would change the name answers `outside` because it needs the
500 ms rename timer. Expansion that needs the pane's running program also answers
`outside`.
`markRename_wellFormed` and `finishRenames_wellFormed` preserve the server invariant.

A `pane-border-status` push emits `pane-resized` for each visible pane whose width or
height changes. The event carries the dimensions before and after the option write.
The queue runs any matching hook. Reapplying the same status with unchanged dimensions
emits no resize. `optionPaneResizes_wellFormed` proves that the event snapshots preserve
the server invariant.

`pane-scrollbars`, `pane-scrollbars-position` and `pane-scrollbars-style` change the
content rectangle used by pane formats and resize hooks. Width and padding consume
space within the existing layout rectangle. Each pane records the style's width
and padding when it is made, and every pane records them again on a style push;
formats, target lookup, resize hooks, zooms and the horizontal scrollbar
minimums under `pane-scrollbars on` read that record. The record can
outlive a pane option removed by an unset sweep. A zoom cache stores each fitted
pane's rectangle after the reservation in force at the zoom, in a tiled window
and in a window with floating panes alike; a pane split under the zoom without a
fit keeps the full window rectangle. Formats read a hidden pane from that cache
without reserving again. `State.keptRects` holds the rectangle of each pane that
a command placed without a fit: a floating pane made with `-Z` keeps the full
window rectangle, and `rotate-window` gives each pane the content rectangle of
the pane whose place it takes. Formats, target lookup, `pane-resized` and the
next zoom read a kept rectangle in place of the derived one. An entry is dropped
wherever tmux refits its window's panes, whether or not the result differs:

- `options_push_changes` (options.c:1445, options.c:1458) for
  `pane-border-status`, `pane-scrollbars`, `pane-scrollbars-position` and
  `pane-scrollbars-style`, on every window: `OptionEffects.applyLiveGeometry`,
  which also refits each unzoomed floating layout's `actual`.
- `resize_window` (resize.c:64, layout.c:836, layout.c:869), reached from
  resize.c:413 and server-client.c:1969: `Sizes.resizeOne`.
- `select-layout`, `next-layout` and `previous-layout` (cmd-select-layout.c:102,
  104, 126, 132 into layout-set.c:196, 307, 406, 505, 605, 728 and
  layout-custom.c:713): the target window. `-E` (cmd-select-layout.c:109,
  layout.c:1632) only when a cell changes, and nothing when no layout is chosen.
- `resize-pane` (cmd-resize-pane.c:186): the target window, except `-T`, `-M`
  and `-Z` (cmd-resize-pane.c:70, 81, 84).
- `swap-pane` (cmd-swap-pane.c:183, 187): both windows, except a pane swapped
  with itself (cmd-swap-pane.c:117).
- `join-pane` and `move-pane` (cmd-join-pane.c:195, 267, 411, 497, 515): both
  windows.
- `break-pane` (cmd-break-pane.c:82, 157, 181): the source window and the new
  one, unless the pane was alone (cmd-break-pane.c:129).
- `kill-pane` (cmd-kill-pane.c:88, server-fn.c:231, layout.c:1546): the target
  window.
- `split-window` and `new-pane` (spawn.c:357, 359, layout.c:1111, 1113): the
  target window.
- `resize-window` (cmd-resize-window.c:112): the target window.
- `window_zoom` (window.c:996, layout.c:761) and `window_unzoom` (window.c:1070):
  an entry of a zoomed window moves into the zoom cache and leaves
  `State.keptRects`.

The command rows live in `Exec.refitWindows`, which `Exec.settle` applies after
the command. The pane commands reach their executors through the plain, grouped,
floating and zoom-toggle paths and the zoom plan, and `settle` is the one point
all of them pass. The model reaches no other caller: pane modes (window.c:1786,
window.c:1829), the alternate screen (screen-write.c:3162, 3191), mouse drags
(cmd-split-window.c:421, cmd-join-pane.c:334), the choose modes' zoom and the
editor (spawn.c:750) all answer outside. Target lookup, for pane
commands and the option commands alike, widens a hidden pane's cached rectangle
by the current reservation and reads the zoomed pane's content after its own. In
an unzoomed window it reads every pane's content after the reservation and widens
it the same way. A directional `select-pane` resolves `-t` on the window as it
is, zoomed or not, and looks for the neighbour on the unzoomed window. The style
record of a new pane exists before the command expands its `-P` or `-T` format.
A style that needs a value the model cannot observe when a pane is made leaves
the pane without a record: formats that project its size answer outside, and a
zoom and `pane-resized` use its layout cell.
Expansions requiring unavailable host observations answer outside. Rendering and
timer effects are open.

On a `history-limit` push, each session visits its linked panes and applies
that session's limit to the pane's base history summary. Shared panes receive
each visit in session name order. `history_limit`, `history_size` and
`history_collected` read the resulting summary. The model assumes empty
history for panes without a summary and derives their starting limit from
the first linked session. Reconstructing scrollback from program output remains open.

On a `key-table` push, the model resets every client's current table to its
session's effective name or `root` and creates missing tables. Existing bindings
survive the reset. `client_key_table` reads the current table. Table timestamps
and timeout effects remain open. `applyState_wellFormed` and
`runOptions_fullInvariant` cover the history and key-table updates.

The store models supply `set-environment` (`-g`, `-h`,
`-u`, `-r`, `-F`, `-t`) and `show-environment` (`-g`,
`-h`, `-s`, `-t`). The interpreter resolves the session, supports
admitted value expansion under `-F` and reconciles the environment maps
with live sessions. It also supplies the buffer limit and logical time to
`set-buffer`, `delete-buffer`, `list-buffers`, `show-buffer`,
`load-buffer`, `save-buffer` and `paste-buffer`. The buffer commands
handle `-b` for named selection, `-a` for append, `-n` for rename,
`-F`, `-f`, `-O` and `-r` for listing and `-d`, `-p`, `-r`, `-S`,
`-s` and `-t` for paste. List templates and filters can use buffer
fields. Clipboard requests (`-w`), unavailable file results
or path formats, missing paste screen state, unsupported show sinks and
buffer store faults lead to outside results. Pane writes are returned as
bytes with the pane id. Queued `send-keys` and `send-prefix` writes can
run when the relevant alert hooks have no configured commands and the
write cannot affect an enabled alert. Event waiters and hook monitors
keep the stricter alert check. The reachability witnesses install a hook
monitor. A separate guard check uses a configured `pane-activity` array.
For `send-keys -K -c`, callbacks use the selected client's current table and
active pane. The sending command's queue supplies the callback order and
receives any binding replies. A callback whose target client is still attached
when it runs obtains a key plan, updates client and session activity
and rearms the session lock timer when locking is enabled; one whose target
has left or detached returns without an edit. `applyClientKey_activity` and
`applyClientKey_session_activity` state those updates over the unchecked edit.
See [Environment and paste buffer models](stores.md).

### The interpreter, queue and events

`dispatch` prepares a single parsed command with the live command aliases,
routes it by canonical name and checks the result. Direct preparation
leaves command lists, nested raw arguments and aliases that change the
parser environment to the queue. Execution uses the target model, the
[format model](formats.md) and the current option and store values. Read-only
commands keep the original full state. The checked interpreter decides
`Server.WellFormed` before publishing a step and reports
`rejected publication` if final validation fails. The mutating family
path checks before reconciling the stores and reports `rejected family`
on failure. JSON layout application
has an earlier check that reports `outside not yet modelled` on an invalid
result. An outside result carries a reason and no successor state.

`Queue` keeps a global queue and queues by client, item ids and phases,
shared current-target contexts, jobs, channels, source depth, parser
environment, output and notices. Text and argv submissions build command
lists. The scheduler scans global then client queues, fires ready heads and
resumes continuations. It revalidates saved targets and writes back a
command's new current target to the shared context. An error prunes later
items in its nonzero group. Hook lists can be spliced after an anchor
with hook argument formats. Their context suppresses further automatic
anchored hooks. An explicit `set-hook -R` can still insert a hook.
When ready queue work is exhausted, the scheduler uses a supplied job
completion choice if one is needed. The server executable uses the default
choice, which admits a single pending job at that point. The queue can
finish, block, return outside or exhaust fuel.

A waiting item holds the head of its queue, leaving other queues eligible
to run. A channel signal or unlock, a matching event, a foreground job
completion, or destruction of the pane created by `split-window -W` can
continue it. The split emits its reply guards when it creates the pane.
When the event waiters are notified without error, pane removal clears the
registration and continues the existing item (`splitPaneWait_live_or_resumed`).
`respawn-pane -k` preserves the pane and its wait. `respawn-window -k`
preserves the first pane and destroys the others. Process-exit observations
are outside the model. [Pinned pane destruction](https://github.com/tmux/tmux/blob/f07aba2f99e150d262f28844c2ccd6a8a34fb809/window.c#L1567-L1575), [pinned child exit](https://github.com/tmux/tmux/blob/f07aba2f99e150d262f28844c2ccd6a8a34fb809/server.c#L491-L509).

On disconnect, the queue discards any remaining pane wait for that
client. The executable returns `outside CLI caller waits` if a synchronous
CLI request would remain blocked: a command-line item still waits on a
channel, a lock, a pane or an event when the run settles
(`Queue.hasCliChannelWait`, `Queue.hasCliEventWait`).

A command-line `wait-for -E` waits as tmux does. `cmd_wait_for_event`
(`cmd-wait-for.c`) refuses with `not able to wait` only an item with no
client, and a command-line request's items have the command-line client,
so it adds an event sink and returns `CMD_RETURN_WAIT`, which holds that
client's queue. `cmd_wait_for_event_cb` continues the item when the event
fires and its `-F` filter is true, after printing the `-v` payload to that
client; `-w` with the client's name and the client's loss
(`cmd_wait_for_client_lost`) also continue it. The model's
`Queue.waitForEvent` registers the waiter for an item with no client when
its context carries the command-line mark, as `Queue.waitFor` does for
channels. An event fired later in the same run continues it and the
request's remaining commands run, for example a background `run-shell -b -C`
whose commands run on an attached control client's queue; a waiter still
registered when the run settles answers `CLI caller waits`. That includes a
wait that a hook on the global queue would wake: tmux runs that hook while
the command-line item waits on its own queue, and the model's one queue
keeps it behind the wait.

A command-line client's name is its non-empty `ttyname` or `client-<pid>`
(`server_client_handle_identify`, `server-client.c`), which is always
non-empty and not known to the model. `cmd_wait_for_list`,
`cmd_wait_for_event_list`, `cmd_wait_for_wake` and
`cmd_wait_for_event_wake` (`cmd-wait-for.c`) read `c->name` through
`cmd_wait_for_item_client_name`. In the model, `Queue.waiterMatches` never
matches a command-line waiter (`Queue.isCliWaiter`), so `-w ""` and
`-E -w ""` leave command-line waiters untouched just as tmux does
(`Queue.waiterMatches_cli`). Before firing `wait-for`,
`Exec.stageClientKeys` checks `Exec.waitNeedsCliName` and answers
`command-line waiter name unavailable` when `-l` or `-E -l` lists a
channel or valid event with a command-line waiter or locker, or when a
non-empty `-w` or `-E -w` reaches a command-line waiter before any
matching registered waiter (`Exec.wakeHitsCliWaiter`). An empty `-w` or a
matching registered waiter ahead of a command-line waiter does not need
that name (`Exec.wakeHitsCliWaiter_empty`,
`Exec.wakeHitsCliWaiter_registered_first`).

For `-F`, `cmd_wait_for_event_cb` builds its format tree with
`format_create(cmdq_get_client(wei->item), wei->item, FORMAT_NONE,
FORMAT_NOJOBS)` and `event_payload_add_formats`, without calling
`format_defaults`. Thus `ft->c` and all object slots are null, so
`#{client_name}`, `#{client_pid}` and other `#{client_*}` variables expand
to empty for both control and command-line waiters (in the model,
modelled `#{client_*}` names like `#{client_name}`, `#{client_flags}` and
`#{client_control_mode}` expand to empty while unmodelled client builtins
like `#{client_pid}` still answer `wait-for event filter expansion`). The
only `ft->client` use under `FORMAT_NOJOBS` that differs between a
command-line client and null is `#{V/c:...}` (`format_loop_environ`,
`format.c`), which reads `ft->client->environ`. `Exec.queueEventFilter`
supplies a non-control creator scope when the waiter has no registered
client, so modelled `#{client_*}` stays empty, `#{S:#{window_layout}}`
stays JSON, and `#{V/c:...}` answers `wait-for event filter expansion`,
matching control waiters.

The command-line client's items share the global queue (key `none`) with
unanchored lifecycle hooks. In tmux they are apart:
`server_client_dispatch_command` (`server-client.c`) appends the client's
commands and its `server_client_command_done` callback to the client's own
queue, while `hooks_event_cb` (`hooks.c`), for an event that no running item
anchors, appends the hook to the global queue with no client, and
`cmdq_fire_command` (`cmd-queue.c`) gives it the best attached client as it
runs. After-hooks and `command-error` go after their item in the item's own
queue (`cmdq_insert_hook`). `server_loop` runs the global queue and then each
client's queue until each is empty or waits at its head, so a hook that waits
holds only the global queue, and a command-line item waiting on a job holds
only the client's queue. One list gives the same order while nothing waits: a
hook that one of the client's commands fires lands after the client's
remaining items and `commandDone`, which tmux also runs before it returns to
the global queue. Two orders it cannot give answer `outside`. A run that
settles with a waiting hook item at the head of the global queue and
command-line items behind it answers `command-line commands behind a waiting
hook` (`Exec.hookHoldsCommandLine`, checked in `Exec.exitHold`); tmux runs
those items. The client's own command that fires the hook finishes first, so
the next command-line request is the first to reach it, in the harness the
dump after that command. A foreground job whose item is a command-line item
at the head of the global queue, with a hook item behind it, answers `hook
behind a command-line job` before it completes (`Exec.jobHoldsHook`, checked
in `Exec.stageClientKeys`); tmux runs the hook while the job waits.

A hook that a command-line command fires keeps that client in tmux:
`cmdq_insert_hook` (`cmd-queue.c`) and `hooks_run` (`hooks.c`, for
`set-hook -R`) pass the running item to `hooks_insert`, and
`hooks_insert_one` places each list after it with `cmdq_insert_after`, which
gives every item it places `after->client`. A hook with no running item goes
to the global queue through `cmdq_append(NULL, ...)` with no client. When an
item starts with `item->client == NULL` (global hooks, `run-shell -b -C` or
`if-shell -b` started with no attached client, or a `source-file` run from
one), `cmdq_fire_command` (`cmd-queue.c`) saves `NULL`, skips the `"begin"`
guard, and sets `item->client = cmd_find_client(item, NULL, 1)` (the best
attached client via `cmd_find_best_client`, or `NULL`) for `entry->exec` and
`CMD_AFTERHOOK`. Thus `after-*` hooks, `set-hook -R` and `if-shell -F` get the
found client on the global queue and run guarded when it is a control client;
`out:` restores `item->client = NULL` before `command-error`, so
`command-error` hooks get `NULL` on the global queue, run unguarded, and
re-resolve the best attached client when each command fires. In the model,
`Queue.invocationFor` resolves `Find.Resolution.currentClient` for every
clientless non-command-line item; `Queue.applyHooks` passes `prep.client` for
after-hooks and `parent.client` for `command-error`; `Queue.eventHooksSuppressed`
suppresses lifecycle hooks for no-hooks non-command-line items on the global
queue; `Exec.routeQueueReplies` (`Exec.routesGlobalReply`) drops command-line
replies from global-queue non-command-line items and routes unguarded caller
replies to notices while keeping guarded control replies; and `Queue.submitArgv`
appends a `.noop` callback for an unattached control client's initial command
list (`server_client_command_done` in `server-client.c`).

The model's anchored hook insertions (`Queue.insertHook`, and `Queue.enqueueHook`
with an anchor) copy the anchor context's command-line mark into the hook's
context, as the source-file and run-shell insertions do, and an unanchored
hook gets none, so a `wait-for` in the after-hook, `command-error` or
`set-hook -R` items of a command-line command waits, locks or waits for an
event for the command-line client, as the request's own commands do. A
non-command-line item on the global queue with no attached client runs with
no client, and
`cmd_source_file_exec` resolves a relative path against
`server_client_get_cwd(NULL, NULL)`, the server's home directory, which the
model does not have; that `source-file` answers `relative source-file in a
hook with no client` (`Exec.hookSourceNeedsHome`), checked in
`Exec.stageClientKeys` before the item fires, and a waiting non-command-line
item on the global queue answers `command-line commands behind a waiting
hook` (`Exec.globalHookWaits`). The `hook-queue/*` corpus cases
cover those reasons, compare a woken wait, a lock and a wait that a
`run-shell -b -C` of the same request signals in a command-line command's
after-hook, compare a command-line `wait-for -E` on a user event and on a
hook event that a background `run-shell -b -C` wakes, and test command-line
waiter `-l`, `-w ""`, non-empty `-w`, and `-E -F` filters (`#{client_*}`,
`#{S:#{window_layout}}` and `#{V/c:...}`).
They also cover global
hooks with attached control clients (direct unguarded output,
`display-message`, errors, `switch-client`, `set-hook -R`, `if-shell -F`),
clientless `run-shell -b -C` and `source-file` after-hooks and
`command-error` hooks with and without an attached control client, and
command-line after-hooks keeping the command-line client. An event wait in the
after-hook, and command-line event waits that a global hook wakes, answer
`CLI caller waits` while tmux prints the commands after the wait.

In tmux, `cmdq_continue` clears
`CMDQ_WAITING` and leaves `CMDQ_FIRED` set. The next pass removes that
head without executing it again. The model uses `.fresh`, `.waiting`
and `.continued` for these phases. [Pinned `cmd-queue.c`](https://github.com/tmux/tmux/blob/f07aba2f99e150d262f28844c2ccd6a8a34fb809/cmd-queue.c#L743-L822), [`cmdq_continue`](https://github.com/tmux/tmux/blob/f07aba2f99e150d262f28844c2ccd6a8a34fb809/cmd-queue.c#L422-L426).

Work inserted at the running head goes ahead of the remaining hook items
and the old tail. Each child can in turn insert at its own position.
A foreground command job can insert there before continuing the head.
Background jobs that produce commands append to the destination queue.
Unanchored lifecycle hooks append to the global queue. [Pinned `cmdq_insert_after`](https://github.com/tmux/tmux/blob/f07aba2f99e150d262f28844c2ccd6a8a34fb809/cmd-queue.c#L334-L359), [`cmd-run-shell.c`](https://github.com/tmux/tmux/blob/f07aba2f99e150d262f28844c2ccd6a8a34fb809/cmd-run-shell.c#L208-L227).

When a run drains its ready queue, it applies eligible deferred window
sizes and pending manual layout refits. With notices enabled, changes
to window dimensions at settlement emit layout-change notifications.
When `kill-session` immediately resizes surviving windows, the queue
emits their layout notifications before the session lifecycle notices.
The unzoom layout uses the old dimensions and the updated client
attachments, so a moved client can see the unzoom and the resized layout
before its `%session-changed` line.

| Queue command | Forms and limits |
| --- | --- |
| `if-shell` | `-F` selects a branch immediately by the first expanded byte (empty, NUL and ASCII `0` select the false branch). Otherwise it uses a supplied shell outcome. `-b` makes the shell job background and `-t` supplies a target. The branch may be a command block or parsed text. An unavailable format or shell result is outside. A branch parse failure is reported through the queue's error or status path. |
| `run-shell` | `-C` takes a tmux command block or expanded command text. Otherwise shell completion status and output are supplied. `-b` chooses background work, `-c` expands the working directory argument, `-t` supplies a pane target and `-d` checks the admitted delay syntax. Unsupported timer forms and unavailable shell outcomes or expansions can return outside. Pane-directed shell output is a queue output stream. |
| `source-file` | Loads supplied contents for paths, with `-F` expansion, `-q` for quiet missing files, `-n` for parse only and `-v` for verbose non-control output. It handles source depth, command insertion and completion. The parser decides `%if` and `%elif` by expanding the condition with the caller's format scope and queue locals. Empty bytes and `0` are false. An unavailable condition expansion supplies empty bytes. Globs use the supplied directory snapshot. Locale-dependent character classes need a classifier. A missing required cwd or read observation and unsupported path formats return outside. |
| `wait-for` | Ordinary wait, `-S` signal, `-L` lock and `-U` unlock use named channels with a latched signal bit and FIFO waiter and locker lists. A CLI caller can consume a pending signal or acquire a free lock. The executable reports `outside` for CLI channel, pane and event waits that remain blocked, and for `-l` or non-empty `-w` that reaches a CLI waiter before a matching registered waiter. `-l` lists waiters then lockers and `-w` wakes a named client (empty `-w` never matches a CLI waiter). `-E` waits for a user or built-in hook event, with optional `-F` filtering and `-v` payload output. The filter sees the matching event's fields, the waiting item's context and creator client without object defaults (`#{V/c:...}` answers outside). |

The queue delegates the other commands to the server interpreter and
reconciles the parser environment and stores. It checks buffer names and
live orders at a done or blocked result, reporting `invalid buffer store`
if either has duplicates. The event model computes ordered
occurrences with snapshots from the state before and after a command,
reconstructing intermediate occurrences on supported paths. It covers
session, link, window and pane lifecycle and selection events, client
changes and buffer notices. The control renderer chooses recipients and
classic or JSON layout bytes. It places an issuer's command output and
diagnostic inside the guard and deferred notifications after it. Queue
control framing and the separate event transcript have their own entry
points.

### Executable requests

`ServerMain.lean` is the line protocol of `tmuxspec-server`. It starts
in the default state. Byte fields use hex, with `-` for empty bytes.
Indices are decimal with `-` for an absent client or session.

| Request | Result |
| --- | --- |
| `reset SHELL EDITOR` | Restarts the model and clears queue inputs. The shell is a byte field and `none` denotes an absent editor. Replies `ok`. |
| `client NAME SESSION` | Adds a UTF-8 control client, optionally attached to an existing session, and returns `ok ID`. |
| `client-bytes NAME SESSION` | Adds a control client with the UTF-8 flag off, using the same arguments and reply. |
| `caller CLIENT DIRECTORY HOME` | Sets caller directory and home observations, with `-` for either missing path. A client of `-` selects the unregistered command-line caller. Replies `ok`. |
| `caller-env CLIENT ASSIGNMENT...` | Replaces that caller's environment. Each assignment is a hex byte field split at the first `=`. Fields without `=` are ignored and a later assignment to the same name wins. Replies `ok`. |
| `run CLIENT ARG...` | Submits argv to the queue. The argument list may be empty. |
| `text CLIENT INPUT` | Parses and submits text to the queue. Both command requests accept an absent client or the index of a registered client. |
| `file PATH CONTENTS` | Supplies contents for the queue's source-file input. Replies `ok`. |
| `shell COMMAND STATUS OUTPUT...` | Supplies a shell command's decimal exit status and zero or more output byte records. Replies `ok`. |
| `notes on`, `notes off` | Enables or disables collection of lifecycle notices in command replies. Delivery of `%message` to another client is always reported. Replies `ok`. |
| `state` | Prints the server state representation, global and session environments, and buffer counters and records. Ends with a line containing `.`. |
| `coverage` | Prints one row per command, with its alias or `-`, class and any detail. |

A command reply is `ok N` or `error N TEXT` with hex diagnostic text,
followed by `N` hex output records, any `sent ID BYTES` pane writes and
`note ID BYTES` notices, then `.`. The reply selects records for the
requested caller and uses its first error, with empty diagnostic bytes
for a silent error. A done or blocked run saves the new
queue and uses this same reply format. An outside run replies
`outside REASON` and keeps the previous executable state. The reason is
UTF-8 text when decodable and `hex HEXBYTES` otherwise. Exhaustion replies
`outside command queue exhausted`. An invalid request replies `bad`.

The I/O loop parses protocol lines into `Request` values and renders
`Reply` values. `Exec.step` is the pure transition from an `Exe` and a
request to the next `Exe` and its reply. The executable state contains
the interpreter parameters, the persistent queue and the supplied queue
inputs. Both `run` and `text` check the caller and use that queue. [ExecExe.lean](../Tmuxspec/Server/ExecExe.lean)

### Command coverage

The table lists 10 modelled commands, 67 partly modelled and 15 outside. `python3 compat/coverage_table.py` regenerates it, and the two tables in `docs/verification.md`, from the executable.
In a partly modelled row the detail lists forms outside the recorded
coverage. `coverage_complete` proves
that the names equal tmux's parser table in order and each occurs once.
The executable prints the same table with its `coverage` request,
with the parser aliases as an extra column. [Coverage.lean](../Tmuxspec/Server/Coverage.lean)

| Command | Class | Detail |
| --- | --- | --- |
| `attach-session` | partly | -x parent signal, terminal clients, unsupported formats, unattached sweep walk skips a session |
| `bind-key` | partly | four-byte key spellings |
| `break-pane` | partly | unsupported formats, client retirement order, lost client's source completion in another queue, unattached sweep reentry, unattached sweep closed destination, unattached sweep walk skips a session |
| `capture-pane` | outside | needs a pane's process or screen |
| `choose-buffer` | outside | interactive mode |
| `choose-client` | outside | interactive mode |
| `choose-tree` | outside | interactive mode |
| `clear-history` | partly | -H screen hyperlinks |
| `clear-prompt-history` | modelled |  |
| `clock-mode` | outside | needs the clock |
| `command-prompt` | outside | needs a person at a client |
| `confirm-before` | outside | needs a person at a client |
| `copy-mode` | outside | interactive mode |
| `customize-mode` | outside | interactive mode |
| `delete-buffer` | modelled |  |
| `detach-client` | partly | -E needs a shell process, -P terminal parent signal, client retirement order, lost client's source completion in another queue, unattached sweep walk skips a session |
| `display-menu` | outside | interactive mode |
| `display-message` | partly | terminal status message, -a process and terminal format enumeration, -I stdin to an empty pane, -v hash expansion trace, wall-clock format, unavailable format observations or evaluator limits |
| `display-popup` | outside | interactive mode |
| `display-panes` | outside | interactive mode |
| `find-window` | outside | interactive mode |
| `has-session` | modelled |  |
| `if-shell` | partly | unavailable shell outcome, unavailable format expansion, client loss and pending job order, exit sweep and pending job order |
| `join-pane` | partly | unsupported size formats, layout result undefined in the model, or grouped renumber collision, unavailable scrollbar style dimensions, client retirement order, lost client's source completion in another queue, unattached sweep reentry, unattached sweep closed destination, unattached sweep closed saved next session, unattached sweep walk skips a session |
| `kill-pane` | partly | unavailable pane filter observations or grouped renumber collision, client retirement order, lost client's source completion in another queue, unattached sweep reentry, unattached sweep closed saved next session, unattached sweep walk skips a session |
| `kill-server` | partly | server restart and pending client work |
| `kill-session` | partly | unavailable session filter observations, client retirement order, lost client's source completion in another queue |
| `kill-window` | partly | unavailable window filter observations, client retirement order, lost client's source completion in another queue, unattached sweep reentry, unattached sweep closed saved next session, unattached sweep walk skips a session |
| `last-pane` | modelled |  |
| `last-window` | partly | active target without a session |
| `link-window` | partly | active target without a session |
| `list-buffers` | partly | unavailable listing observations |
| `list-clients` | partly | unavailable listing observations |
| `list-commands` | partly | unavailable format observations or evaluator limits |
| `list-keys` | partly | missing notes tables, -1 terminal status |
| `list-panes` | partly | unavailable listing observations |
| `list-sessions` | partly | unavailable listing observations, including wall-clock default |
| `list-windows` | partly | unavailable listing observations |
| `load-buffer` | partly | unsupported path formats, unavailable CLI stdin, -w clipboard |
| `lock-client` | modelled |  |
| `lock-server` | modelled |  |
| `lock-session` | partly | terminal lock without session |
| `move-pane` | partly | -M, unsupported size formats, layout result undefined in the model, or grouped renumber collision, unavailable scrollbar style dimensions, client retirement order, lost client's source completion in another queue, unattached sweep reentry, unattached sweep closed destination, unattached sweep closed saved next session, unattached sweep walk skips a session |
| `move-window` | partly | client retirement order, lost client's source completion in another queue, unattached sweep reentry, unattached sweep walk skips a session |
| `new-pane` | partly | unavailable caller directory, unsupported formats or layout result undefined in the model |
| `new-session` | partly | terminal attachment, destroy-unattached sweep on fresh attachment, unavailable caller directory, unsupported formats, unattached sweep walk skips a session |
| `new-window` | partly | unavailable caller directory, unsupported formats |
| `next-layout` | partly | layout selection undefined in the model, unavailable scrollbar style dimensions |
| `next-window` | partly | active target without a session |
| `paste-buffer` | partly | unavailable screen for -p, unavailable pane input |
| `pipe-pane` | outside | needs the shell |
| `previous-layout` | partly | layout selection undefined in the model, unavailable scrollbar style dimensions |
| `previous-window` | partly | active target without a session |
| `refresh-client` | partly | terminal clients, terminal clipboard |
| `rename-session` | partly | unavailable format observations or evaluator limits |
| `rename-window` | partly | unavailable format observations or evaluator limits |
| `resize-pane` | partly | -M, unavailable scrollbar style dimensions |
| `resize-window` | partly | unavailable scrollbar style dimensions |
| `respawn-pane` | partly | unsupported directory format |
| `respawn-window` | partly | unsupported directory format, zoomed or floating layout with modal pane |
| `rotate-window` | modelled |  |
| `run-shell` | partly | unavailable shell outcome, unavailable format expansion, delay outside the supported decimal range, delayed -C without a command, client loss and pending job order, exit sweep and pending job order |
| `save-buffer` | partly | unavailable file output, unsupported path formats |
| `select-layout` | partly | layout selection undefined in the model, saved floating JSON on a tiled window, floating JSON with a target found only by the tiled resolver, unavailable scrollbar style dimensions |
| `select-pane` | partly | unavailable format observations or evaluator limits |
| `select-window` | partly | active target without a session |
| `send-keys` | partly | -K timed or terminal client input, -M, -R screen reset, -X in an interactive mode, repeat formats, four-byte key spellings, interactive pane input, pane key encoding or screen mode, oversized repeated writes, queued pane writes |
| `send-prefix` | partly | interactive pane input, pane key encoding or screen mode, queued pane writes |
| `server-access` | partly | unavailable format observations or evaluator limits, lost client's source completion in another queue, client retirement order |
| `set-buffer` | partly | -w clipboard, buffer index exhaustion |
| `set-environment` | partly | -F needs unavailable observations or exceeds evaluator limits |
| `set-hook` | partly | unavailable format observations, evaluator limits or command values changing parser environment, terminal/screen/mode/process/focus hooks |
| `set-option` | partly | unavailable format observations or evaluator limits, option runtime effects, four-byte or locale-sensitive key spellings |
| `set-window-option` | partly | unavailable format observations or evaluator limits, option runtime effects, four-byte or locale-sensitive key spellings |
| `show-buffer` | partly | missing registered client, attached non-control output, unavailable character widths |
| `show-environment` | modelled |  |
| `show-hooks` | partly | hook fire wall-clock time, unavailable format observations or evaluator limits |
| `show-messages` | partly | -J, without -T, non-control terminals |
| `show-options` | partly | unavailable format observations or evaluator limits |
| `show-prompt-history` | partly | attached non-control output |
| `show-window-options` | partly | unavailable format observations or evaluator limits |
| `source-file` | partly | locale-dependent character classes, unavailable relative cwd or formats, hook behind a command-line job, relative source-file in a hook with no client, client loss and pending job order, exit sweep and pending job order |
| `split-window` | partly | -I, -W outside a command queue, unavailable caller directory, unsupported formats or layout result undefined in the model, unavailable scrollbar style dimensions |
| `start-server` | modelled |  |
| `suspend-client` | partly | live client signal |
| `swap-pane` | modelled |  |
| `swap-window` | partly | active target without a session |
| `switch-client` | partly | terminal clients, unattached sweep walk skips a session |
| `switch-mode` | outside | interactive mode |
| `unbind-key` | partly | four-byte key spellings |
| `unlink-window` | partly | client retirement order, lost client's source completion in another queue, unattached sweep reentry, unattached sweep walk skips a session |
| `wait-for` | partly | unavailable event filter observations, command-line commands behind a waiting hook, command-line waiter name unavailable |

For the five listing rows, the form follows the listing handler through
row selection, filtering and rendering. `listing_exclusion_outside_iff`
equates the form with a format-related `outside` reply from a prepared
listing. Target resolver faults have their own diagnostics.

## The memos behind it

[spec/sessions-windows.md](spec/sessions-windows.md) reads session creation
and destruction, winlink ownership, selection and history, window moves
and group synchronization in `session.c`, `window.c`, `spawn.c` and the
command files. [spec/panes-queue.md](spec/panes-queue.md) follows pane
geometry and lifetime, the command queue and commands that schedule work.
[spec/events-control.md](spec/events-control.md) traces event call sites,
hook and control sinks, recipient selection and guard ordering.
[spec/server-observe.md](spec/server-observe.md) describes what a tmux
client can observe and how to obtain stable command and state output.

## What is proved

### The server and store invariant

- `Server.initial_wellFormed` gives the base invariant for any supplied
  observations and startup options. `Exec.initial_wellFormed` gives the
  full invariant for any interpreter parameters. `freshSession_wellFormed`,
  `freshWindow_wellFormed` and `freshPane_wellFormed` preserve the base
  invariant from a well-formed state when the respective counter advances.
  `replaceWindow_samePanes_wellFormed` assumes a well-formed input,
  a valid replacement window and a permutation of pane ids for every
  recorded window with the replacement's id.
- In `ExecThm.lean`, `runOptions_wellFormed`, `runEnvironment_wellFormed`
  and `runBuffer_wellFormed` each assume a well-formed full input and give
  `ValidOutcome` for their runner before the interpreter's final check.
  Here `ValidOutcome` requires the full invariant on a step and is true
  on an outside result. The options wrapper retains the option registry
  keys and owners, the environment wrapper reconciles the session maps,
  and the buffer proof uses preservation of distinct names and orders.
  `addClient_wellFormed` assumes `WellFormed full` and
  `addClient full name session utf8 = some (next, i)`. It gives the
  full invariant on `next` for either UTF-8 flag value.

- `Maintenance.run_effect` proves that the unchecked maintenance transitions
  preserve server well-formedness, group consistency and synchronization under
  their input invariants. The transitions preserve client records and can only
  advance the activity clock. `runMaintenance_fullInvariant` and
  `runMaintenance_clientIdentityWF` carry these results through direct dispatch.
  [MaintenanceThm.lean](../Tmuxspec/Server/MaintenanceThm.lean) ·
  [ExecMaintenanceThm.lean](../Tmuxspec/Server/ExecMaintenanceThm.lean)

### The interpreter's run-time checks

`executableStep` uses the shared queue advance, drain and settling
definitions with the proved checks omitted. The command route skips the
family checks for read-only family commands and for `new-session -t`.
It publishes JSON and floating-pane results directly, along with all
seven routed window and pane dispositions. At the end of a request
it publishes the settled queue without the buffer check.

`drainCommands_omit_proved` compares the shared drain under the two
settings. It carries server well-formedness and group validity across
continuing steps. The proof works on desynchronized groups, including
the reproduced `new-session -t` name collision. The settled result
also carries the buffer invariant from queue submission to publication.
`step_without_proved_checks` equates the complete executable state
and reply to the checked reference for every request from an
`Exe.Reachable` state. [ExecRuntimeThm.lean](../Tmuxspec/Server/ExecRuntimeThm.lean)

The remaining family routes apply their checked boundaries. The
synchronization exceptions include genuine rejections and accepted quirks.
A rejected command carries its tag through the queue to the executable
reply, which renders as `rejected <tag>`.

- `dispatch_steps_have_valid_server` assumes only that `dispatch` returned
  a step. The final `validate` check gives `Server.WellFormed` for that
  step. `dispatch_wellFormed_by_check` assumes `Exec.WellFormed` on the
  input and gives `ValidOutcome` for `dispatch`. Its proof uses
  `dispatch_eq_candidate`, which under the same hypothesis removes the
  final check because `dispatchCandidate_wellFormed` already gives
  `ValidOutcome` for the checked candidate. That proof uses the earlier
  checks in the mutating family and JSON paths, along with the store and
  routing proofs. [ExecThm.lean](../Tmuxspec/Server/ExecThm.lean)
- `runText_intermediate_wellFormed` propagates server well-formedness
  through one queue advance. The delegate publishes the dispatch candidate
  directly. `queuedCommand_eq_without_validate`
  proves equality to checked dispatch on well-formed server input.
  `drainCommands_bufferOK` preserves distinct buffer names and live
  orders through queue actions and delegated commands.
  `finishQueue_preserves_stores` extends this to settling, proves that
  `checkQueueStores` returns the same result, and gives the full
  invariant for done and blocked results.
- `dispatch_readonly` assumes `prepare full argv = .ok cmd` and
  `isReadOnly cmd = true`. Any returned step keeps the input `Full`.
  `unchecked_command_readonly` proves the same property of `executeCommand`
  for either value of its `check` flag, from the classification alone.
  The proof follows each route and shows that its result already keeps
  the state, so `preserveFull_redundant` makes the wrapper an identity
  on that outcome for the routes that have a raw frame: the session, pane,
  environment and buffer listings, and not yet the option listings. `dispatchUnchecked_readonly` has the same hypotheses
  as `dispatch_readonly` and applies to `dispatchUnchecked`.
  `familyStep_raw_readonly` assumes a read-only family classification and
  a returned `familyStep`, and gives equality of the raw server state
  with the input server state. `client_detailed_raw_frame` gives the same
  equality for the change from a returned `Clients.runDetailed` result
  with a read-only client command name.
  `dispatch_parse_error_readonly` assumes `prepare full argv = .error error`
  and gives the same full-state equality on a returned `dispatch` step.
  [ExecReadOnlyThm.lean](../Tmuxspec/Server/ExecReadOnlyThm.lean) ·
  [ExecReadOnlyDispatch.lean](../Tmuxspec/Server/ExecReadOnlyDispatch.lean)

`dispatchUnchecked` skips the final `validate`, the mutating family
well-formedness check, the floating and JSON `runJson` well-formedness
check, and the server and group invariant check on window-triggered
disposition. `net_redundant_closed` and `net_redundant_full`
prove both `ValidOutcome (dispatchUnchecked params full inv argv)` and
`dispatch params full inv argv = dispatchUnchecked params full inv argv`.
The proofs establish redundancy under input-only hypotheses. The server
and group invariants suffice for the disposition proof. Attachment counts
and last-session references have a separate proof.
[ExecNetThm.lean](../Tmuxspec/Server/ExecNetThm.lean) ·
[ExecCheckedPaneThm.lean](../Tmuxspec/Server/ExecCheckedPaneThm.lean)

`dispatchUnchecked` retains these guards and operations.

- `floatingUnsafeReason` in [Exec.lean](../Tmuxspec/Server/Exec.lean)
  checks the targets and renumbering conditions for specific floating
  commands. `checkedPaneStep_wellFormed` proves the floating and JSON
  steps preserve `WellFormed` without calling `decideState` in `publishJson`;
- a read-only command's state is still overwritten with the input state
  (`preserveFull`); the raw frames in
  [ExecReadOnlyThm.lean](../Tmuxspec/Server/ExecReadOnlyThm.lean) show
  the overwrite changes nothing for the session, pane, environment and
  buffer listings;
- window-triggered disposition retains the group shuffle and relocation
  guards and checks for collisions at each renumbering visit;
- buffer commands still report buffer-store faults, and the key store
  still clamps keys.

Automatic renumbering on a disposition route rejects a visit if an affected
session's last-window history would map two entries to the same winlink, or
if the affected group peers disagree on `base-index`. The ordered trace
for a single-window removal records the state after each host's link
removals and before its rekey. It carries the resulting state forward
to the next host. Over checked `dispatch`, `dispatch_mixedTransfer_renumber_iff` and
`dispatch_zoomedTransfer_renumber_iff` give the zero-based position,
session and state of the first blocked rekey in that trace, with every
earlier visit clear. The `_of_input` forms derive transfer placement
from resolved targets, flags, and the destination split; the mixed form
covers a successful ordinary split of a tiled destination without `-f`. Both use
`LastPaneRemovalReady`, which checks the input pane's option record
and the survival of the destination and release of the source in the
ordered link-removal replay. The equivalences still require selection
by the disposition router and a one-pane source.
`dispatch_killWindowAll_renumber_iff`, also over checked `dispatch`, gives the
first blocked position in the remaining-session scan. Each entry uses
the same state after all link removals and before the rekey fold.
`dispositionInputGuard` excludes a single-pane break that shuffles links
within a group and uses the grouped relocation conditions for `move-window`.

`disposeSessionClients_contract` specifies the ordered client edits and
movement count of a disposition that edits the whole roster at once.
`windowSessionDispose_contract` relates the swept result of a window
disposition visit to its input, including the held window and live client
references. The frame filters the session roster in place and preserves
surviving sessions' group membership and links. `destroyGroup_disposition`
composes visits in group order. Each visit clears last-session references to
sessions the sweep removed. A visit clears references to its own session
when it starts; tmux keeps them and tests the session at each read
(`session_alive` in `format.c` and `cmd-switch-client.c`). Nothing reads
them during the visit: hooks run after the command and control notices
carry no last session (`disposition-unattached/hook-moves`).
`killWindowId_disposition` composes the visits
through the window's links and renumbering. The roster results look each
original client up by creation stamp and name in the visit's result and hold
when the input's creation stamps are distinct, which `ClientIdentityWF` gives.
No roster is stated from the input alone. Each client's destination is read
when its visit starts, but the sweep after a turn can start the inner visit
of another session, whose destinations come from the state at that point, and
reaching the visited session again recomputes the destinations of the clients
after the current one, so such a roster would restate the visit.
`pendingSweepDetach_steps` checks the roster on one reachable state.
`windowVisit_order` splits the events of one visit frame, for any inner
disposition, into one round per client still on the session, in client order.
A round starts with the client's slot: `client-session-changed` when it moved,
the reentry marker when its destination had closed, nothing when it left. For
each session its sweep reaches, in the scan's order, the inner disposition's
events follow, which the theorem does not open, then the close events, which
hold no `client-session-changed` hook. `visitAt` passes the nested visit as the
inner disposition, so the split holds again inside it, and a visit whose events
carry the marker answers `outside` (`runWindowDisposition_marked`).
`killSelected_disposition` specifies the surviving client records,
lifecycle events and indexed `%exit` lines for `kill-session`'s list of
removals, and `killSession_disposition` carries the result through size
recalculation. Both commands specify the exact visit list from the input.
Each snapshot follows the preceding removal and any intervening link
edits. `originalClientDisposition` records the keep, move, or exit
decision at each visit for an original index. The checked group example
moves a client to a peer and then exits it when that peer is removed.

From an input satisfying `ClientsWF`, `windowDispositionStep_rawClientsWF` proves live
last-session references and exact attachment counts on the raw state of each routed command:
`kill-window`, `unlink-window`, `move-window`, `kill-pane`, `break-pane`,
`join-pane`, and `move-pane`. It includes bulk kills, index shuffling,
and mixed layouts. With `FullInvariant` and `ClientsWF` on the input,
`windowDispositionStep_unchecked_invariants` proves equality of both
publication modes. Either published result retains the raw state and
satisfies `FullInvariant` and `ClientsWF`.

`Clients.killSession_finishDisposition` proves raw client well-formedness
and cleanup identity for the client command. At removal, the model
clears last-session references to the removed session and recomputes
attachment counts. `ClientIdentityWF` requires distinct creation times
bounded by the server clock. `initial_clientIdentityWF` establishes it at
startup. Client registration, the session disposition callback,
disposition cleanup, direct client and store commands, read-only commands,
and JSON layout selection preserve it. The event submission steps, raw
lock events, disconnect roster removal, and `settleQueue` also preserve it.
`executeCommand_clientIdentityWF_of` reduces command preservation to the
raw family, pane, and disposition transitions. `finishRenames_clock`
proves that automatic renaming leaves the clock unchanged.
`liveQueueParams_clientIdentityWF_of` derives preservation by the live queue
delegate from command preservation. The raw family, floating-pane, and
disposition transitions keep a sublist of the original client creation
stamps and preserve or advance the clock. `reachable_clientIdentityWF`
therefore proves the invariant for every interpreter-reachable state.
`reachable_publishDisposition_indexedExits` uses reachability for client
identity. Given the raw roster from the disposition visits and successful
unchecked publication, it identifies the departing control clients' original
indices in the `%exit` output and proves the raw roster has distinct creation
stamps. A reachable scene with two clients sharing a name checks that only
the departing client's index receives `%exit`.
[Identity proofs](../Tmuxspec/Server/ExecRawIdentityThm.lean)

`renumberGroup_accepts_of_guard` and `renumberGroupFold_accepts_of_guard`
prove acceptance for guarded group rekeys and their folds from
`Server.WellFormed` and `GroupsOK`, including desynchronized inputs. The
guard blocks renumbering on a collision or when peers use different base
indices. The rekey keeps the group entries and preserves equality of
each pair of peers that had identical links.

The checked reference applies the disposition check on all seven routes. For
general raw results from a `GroupsOK` input,
`decideDispositionPublication_iff_of_groupsOK` gives its exact condition.
The result must be server well formed and group positions must be valid.
Every surviving desynchronized pair must come from a pair whose links
already differed, with both sessions retaining their IDs, group membership,
position, and ordered window IDs. With `GroupsOK` on input, well-formed
input and output, and an original entry for every output session,
`decideDispositionPublication_rekey_iff` reduces the check to preserving
equality of previously equal peer link lists. Guarded rekeys preserve
that equality, including in bulk kills. Link insertion and removal
synchronize the edited group, and pane edits preserve the links of
unaffected groups. `windowDispositionStep_accepts_of_groupsOK` proves
that the check accepts every routed `kill-window`, `unlink-window`,
`move-window`, `kill-pane`, `break-pane`, `join-pane`, and `move-pane`
step from `Server.WellFormed` and `GroupsOK`, including when peers
already have different links. `windowDispositionStep_publish_without_check`
shows that both publication modes return the same outcome on these inputs.
[Rekey proofs](../Tmuxspec/Server/ExecDispositionRekeyThm.lean) ·
[Publication proofs](../Tmuxspec/Server/ExecDispositionPublicationThm.lean)

`case_checked_rejected_disposition` runs `kill-window -t victim:0` with a
client attached to `victim` and another session still live. The fixture sets
`nextSession` to zero by hand. `case_disposition_rejection_fixture_not_wellFormed`
proves that this violates the bound requiring every live session ID to be below
`nextSession`, so the fixture is unreachable from boot. The checked
reference returns `.rejected .disposition`, whose reply line is
`rejected disposition`. The executable returns an OK command reply and
publishes the disposition. The victim is removed, and the client is
attached to the surviving session.
`case_disposition_check_after_desync` gives an OK reply on its reachable
desynchronized input. `case_bulk_disposition_rekeys_reachable` extends a
reachable group-name collision with a linked victim and enables automatic
renumbering. The input satisfies both client invariants. The bulk kill
closes the victim and rekeys every surviving session from index 5.
[Executable cases](../Tmuxspec/Server/ExecRuntimeThm.lean) ·
[Bulk renumber case](../Tmuxspec/Server/ExecDispositionTraceCases.lean)

On that input all seven tmux commands below exit 0 with empty stdout and
stderr. The window column records the ordered `list-windows -a` rows by
session as `index=@window`. The session column records `list-sessions`
as window counts in session order. Every listed session is unattached,
and `g`, `s1`, and `s3` still belong to group `g`.

| Command | Windows | Sessions and counts |
| --- | --- | --- |
| `kill-window -a -t anchor:0` | `anchor 5=@4`, `g 5=@2`, `s1 5=@0 6=@1`, `s3 5=@0 6=@1` | `anchor 1`, `g 1`, `s1 2`, `s3 2` |
| `unlink-window -t victim:0` | `anchor 0=@4 1=@5`, `g 0=@2`, `s1 0=@0 1=@1`, `s3 0=@0 1=@1` | `anchor 2`, `g 1`, `s1 2`, `s3 2` |
| `move-window -d -s victim:0 -t s1:6` and `break-pane -d -s victim:0.0 -t s1:6` | `anchor 0=@4 1=@5`, `g 0=@0 1=@1 6=@5`, `s1 0=@0 1=@1 6=@5`, `s3 0=@0 1=@1 6=@5` | `anchor 2`, `g 3`, `s1 3`, `s3 3` |
| `kill-pane -t victim:0.0` | `anchor 5=@4`, `g 0=@2`, `s1 0=@0 1=@1`, `s3 0=@0 1=@1` | `anchor 1`, `g 1`, `s1 2`, `s3 2` |
| `join-pane -d -s victim:0.0 -t s1:0.0` and `move-pane -d -s victim:0.0 -t s1:0.0` | Same window links as `kill-pane`, with two panes in `@0` | `anchor 1`, `g 1`, `s1 2`, `s3 2` |

The server corpus runs each command from a fresh copy of this setup with
a control client attached to `victim` and compares the reply and both
listings. An early outside result fails the comparison.
[Server corpus](../compat/servertest.py)

`InputSafe` in the older ungrouped `Sessions.Exceptional` path still
reruns pieces of `move-window`, `link-window` and `kill-window`;
`net_redundant_closed` uses input-only `Groups.GroupedInputException`
and `Panes.GroupedExceptional`; `net_redundant_full` also excludes
`Panes.FloatingBreakSameGroup`. The `Plain` conditions of
`net_redundant_closed_plain` also look only at the input state and flags.

- `Exec.WellFormed full` requires the full state invariant.
- `Groups.GroupsOK full.state` and `Groups.Synchronized full.state`
  characterize grouped session rosters and link synchronization.
- `Panes.PaneCountsFit full.state` requires fewer than 2³² panes in
  every window.
- `net_redundant_closed` requires no grouped input exception
  (`Groups.GroupedInputException`, `Panes.GroupedExceptional`) on any
  prepared command; `net_redundant_full` also requires no
  `Panes.FloatingBreakSameGroup`.

The checked path (`dispatch`) routes floating and JSON `select-layout`
steps through `runJson` (which still decides `WellFormed`), while
`dispatchUnchecked` routes them through `publishJson` (no `decideState`).
In `Exec.lean`, `floatingUnsafeReason` returns `outside` for
grouped floating single-pane `kill-pane` or `join-pane`/`move-pane` when
automatic renumbering could collide (`"grouped floating kill with renumber collision"`,
`"grouped floating transfer with renumber collision"`), and floating
`break-pane -W`, `join-pane`/`move-pane`, `kill-pane -a`, or `resize-pane -Z`
targeting a pane outside its window (`"floating target pane outside window"`).
[Exec.lean](../Tmuxspec/Server/Exec.lean) ·
[ExecCheckedPaneThm.lean](../Tmuxspec/Server/ExecCheckedPaneThm.lean) ·
[ExecJsonThm.lean](../Tmuxspec/Server/ExecJsonThm.lean)

For a parsed JSON tree with well-formed geometry, `jsonLayoutWindow_applies_iff`
characterizes success of the tiled window step by the input's pane count,
absence of floating ranks, and availability of the required rightmost removals.
`jsonLayoutWindow_focus` gives the focus of the window that step stores. A
surviving active mark selects its bound pane, with the old active pane as the
fallback. History lists the live pane ids in effective last-rank order, with
distinct ids. The active pane can appear in that history, and `last-pane`
selects its head even when that is the active pane.
[ExecJsonThm.lean](../Tmuxspec/Server/ExecJsonThm.lean)

- `net_redundant_closed_plain` keeps the state hypotheses and
  gives the same conclusions when every successfully prepared `cmd`
  meets `Sessions.Plain g full.state cmd`. This includes cross-window
  swaps involving a marked pane.
- `dispatchParsed_net_redundant_closed` takes the same state hypotheses
  and requires absence of the command exception for the supplied parsed
  command. It gives `ValidOutcome` for `execute params full inv cmd false`
  and equality with `dispatchParsed`.
- `queuedCommand_candidate_without_net` gives the corresponding
  equivalence for a prepared queue command with caller inputs and queue
  stores. It requires the full invariant, `PaneCountsFit`, and absence
  of `QueuedSyncException` for that command.
- `exe_fold_net_redundant_closed` applies `net_redundant_closed` to
  direct dispatch at any prefix of the executable's request fold from
  `boot params`, with no external `GroupsOK` or `Synchronized`
  hypotheses: `exe_fold_groupsOK` supplies `GroupsOK` unconditionally
  and `exe_fold_synchronized` supplies `Synchronized` under the
  input-only trace hypothesis `¬ TraceSyncException (boot params) requests`.
  `exe_fold_net_redundant_or_exception` discharges even that hypothesis
  as a disjunction: either `TraceSyncException` fired on an earlier
  request or `dispatchUnchecked` is valid and agrees with `dispatch`.
  It still assumes `PaneCountsFit` and `InputSafe` for the final command.
  `exe_fold_net_redundant_of_registry_bound` accepts a pane registry
  of length less than 2³² at that prefix as a sufficient bound for
  `PaneCountsFit`. [ExecGroupsOKThm.lean](../Tmuxspec/Server/ExecGroupsOKThm.lean) ·
  [ExecGroupsSyncThm.lean](../Tmuxspec/Server/ExecGroupsSyncThm.lean)
- `command_without_net` and `execute_without_net` take
  `Exec.PanesPreserve exception full.state` and the full input invariant,
  and require `¬ ExceptionalCommand` for the
  supplied parsed command. Each equates its runner with the
  `check = false` version and proves `ValidOutcome` for that version.
  `dispatch_wellFormed_proved` takes exactly the premises of
  `net_redundant` and gives `ValidOutcome` for ordinary `dispatch` by
  way of its equality with unchecked dispatch.
- `family_without_net` takes a well-formed full input, agreement between
  the typed family route and raw steps, and server well-formedness of those
  steps. It equates the two runners and gives `ValidOutcome` for the raw
  one. `familyStep_sound` proves this agreement and raw server and group
  preservation from `Exec.PanesPreserve exception`, the full input
  invariant and `¬ ExceptionalCommand`.
- `runJson_fullInvariant` obtains the server and group facts from the raw
  pane transition on a fully invariant input satisfying the pane
  exceptions' safety conditions. It equates `runJson` with `publishJson`.
  `publishDisposition_fullInvariant` proves the same agreement and full
  preservation for a routed disposition step from a fully invariant
  input. `publishDisposition_invariants` also gives client well-formedness.
- `net_redundant_plain` keeps the pane preservation, full well-formedness
  and ungrouped premises. For every successfully prepared command it
  requires `Sessions.Plain g full.state (sessionInput cmd)` and
  `¬ exception g full.state inv cmd`. Its conclusions are those of
  `net_redundant`.
- `dispatchUnchecked_ne_invariant` has no state or input hypotheses and
  rules out every `.rejected check` for unchecked dispatch.
  `invariant_net_unused` takes pane preservation, the full input invariant
  and a typed rejection from checked dispatch. It produces a
  `cmd` with `prepare full argv = .ok cmd` and
  `ExceptionalCommand exception params full inv cmd`.
  `invariant_net_unused_plain` uses an ungrouped server and `Sessions.Plain`
  on every successfully prepared command. It proves either that the
  prepared command satisfies the pane exception or that checked dispatch
  cannot reject. The individual checks have trigger equivalences in
  [ExecRejectionThm.lean](../Tmuxspec/Server/ExecRejectionThm.lean).

### Session and window preservation

`Exceptional` marks two ways the supported session and window paths can
leave the invariant.

1. A `new-window -k` replacement removes the current link and then
   fails to fork its new pane. The predicate follows resolution, name
   processing, reuse and slot choice, requires an occupied current slot
   and pid zero for the next pane, and excludes empty-pane forms and the
   grouped and omitted spawn paths. In the checked example in
   `SessionsWfThm.lean`, session `a` has windows at 0, 2 and 5, with
   2 current. `new-window -k -t a:2 -n N` with the fork failure at
   pane 3 removes link 2 and leaves current at 2.
2. Renumbering can rebuild history from repeated references to the
   same window. The collision test requires that the links fit from
   the effective base index through 2147483647 and that the old
   history, mapped from link indices to window ids, has a duplicate.
   It covers explicit `move-window -r` after successful source and
   destination resolution, implicit renumbering after the relocation
   body of `move-window` without `-r` or `link-window` when `-s`
   is absent, and the renumbering paths of `kill-window`. Automatic
   paths test the affected state after link edits and require an
   effective nonzero `renumber-windows`. In the
   checked example, `a:0` and `a:3` link to the same window. After
   selecting 3 and creating a current window at 5, `move-window -r -t a`
   leaves renumbered links 0, 1 and 2 with history `[0, 0]`. Both
   examples start well formed and the raw state fails `WellFormed`.

`Plain` is a sufficient condition phrased on the input. For
`new-window -k` it requires nonzero pid at the next pane id. For
`move-window -r` it requires every session's links to have distinct
window ids within that session. For `move-window` without `-r` or
`link-window`, when `-s` is absent, it requires effective
`renumber-windows` to be zero at every session option id. For
`kill-window` it requires either that same automatic-renumbering
condition or distinct window ids within every session.

- `raw_wellFormed` proves preservation from a well-formed input
  outside `Exceptional` for the raw family executor, independently
  of the check. With those same hypotheses and a returned
  `Sessions.run` step, `run_never_faults` says it equals the
  raw step and has `boundaryFault = false`. With just a well-formed
  input and a returned family step, `run_wellFormed_or_exceptional`
  gives either a well-formed result or both `Exceptional` and
  `boundaryFault = true`. It also gives raw well-formedness and equality
  with the checked step, or an exceptional input. The server interpreter
  checks the returned state.
- `not_exceptional_of` gives absence of the exception from
  `WellFormed` and `Plain`. `raw_wellFormed_of_plain` and
  `run_never_faults_of_plain` give the corresponding raw
  preservation and returned-step no-fault results under the readable
  condition. The latter again assumes a returned family step.
  `Sessions.run_wellFormed` from `SessionsThm.lean` uses the
  checked family runner. It assumes a well-formed input,
  a returned step and `boundaryFault step = false`.
  `error_state_eq` assumes a returned error with
  `errorChangesState = false` and recovers the input state.
- `selectWindow_pushes_old_current` assumes the selected index
  differs from the current one. The link list is unchanged, the new
  index becomes current and the old current goes at the head after
  removing both indices from history. `selectIndex_valid` assumes a
  valid session and a link at the selected index, and preserves
  session validity. `linkWindow_then_unlink_detached` assumes a
  valid session, that any recorded session with the supplied id equals it,
  a vacant link index, no mark and an already linked window. A
  detached non-forcing insertion followed by detaching that link
  restores the state. `swapWindow_twice` assumes each link at either
  specified session and index has the specified original window id.
  Swapping the bindings and then swapping with the exchanged ids
  restores the state.

### Pane preservation and geometry

These theorems cover every `some r` returned by `Panes.run g st inv cmd`,
including error and outside steps. They use the effects of each pane
command independently of the interpreter's run-time check. `Ungrouped st`
requires every session to have no group. `PaneCountsFit st` requires fewer
than 2³² pane records in each live window. [PanesWfThm.lean](../Tmuxspec/Server/PanesWfThm.lean)

| Theorem | Hypotheses in addition to the returned step | Conclusion |
| --- | --- | --- |
| `run_wellFormed_all`, `Panes.panesPreserve` | `WellFormed st`, `Ungrouped st`, `PaneCountsFit st`, `¬ Exceptional g st inv cmd` | `WellFormed r.state` |
| `Panes.run_wellFormed_or_exceptional` | `WellFormed st`, `Ungrouped st`, `PaneCountsFit st` | `WellFormed r.state` or `Exceptional g st inv cmd` |
| `run_panes_changed` | `WellFormed st` | `PaneRegistryDelta st r.state cmd` and exact target and filter behavior for `kill-pane -a` |
| `run_tiles_all` | `WellFormed st`, `PaneStepSafe g st inv cmd` | `TilingOrigins` for every output window |
| `run_surviving_tiles` | `WellFormed st`, `PaneStepSafe g st inv cmd` | `SurvivingTiling st r.state` |
| `run_ungrouped`, `panesPreserveUngrouped` | `Ungrouped st` | `Ungrouped r.state` |

`run_wellFormed_all_raw` gives `WellFormed r.state` for any step returned
by `runPlain` from a `WellFormed`, `Ungrouped` state with `PaneCountsFit`.

`PaneRegistryDelta` allows a permutation of the original pane ids, a split
that adds `st.nextPane`, and the deletions of a kill command. For
`kill-pane -a`, the headline theorem also identifies the kept pane by target
resolution. It accounts for every other pane in the target window, applying
the filter in pane order to the state after any earlier removals.
`SurvivingTiling` carries `WF` from an input root to the output root with
the same window id. `TilingOrigins` also carries `WF` to a new window
created by `break-pane` from its source window's previous root. The registry
and tiling theorems apply to marked swaps. `run_panes_changed_or_exceptional`
and `run_tiles_or_exceptional` give the registry delta and surviving tiling,
respectively, with `Exceptional` as an alternative conclusion.

`PaneStepSafe` requires `split-window`, `join-pane` and `move-pane` to
omit `-f`, via `TransferSplitSafe`. For `select-layout`, `next-layout`
and `previous-layout`, it requires `ArrangementSafe` for the corresponding
mode. If the target resolves, its window is found and an arrangement is
chosen, the border must fit that arrangement (`BorderArrangementFits`),
even when the layout operation returns `.noop`, since the server still
balances the border then. If the operation returns `.done`, it must also
satisfy `Layout.StepSafe` on the prepared layout. This uses preset fit,
spread safety or the ordinary layout guard according to the operation.
`classicArrangementInputSafe_iff` relates the classic shape condition to
step safety on successful classic selections. Presets and spread use the
conditional step safety premise directly.
[PanesWfArrange.lean](../Tmuxspec/Server/PanesWfArrange.lean)

`orderTiledPanes_val` projects the list supplied to the constructor.
`swapLayout_order`, `crossSwapLayout_order` and `transferCommandLayout_order`
describe the order computed by the corresponding pane edits.
[PanesFloatingCreateThm.lean](../Tmuxspec/Server/PanesFloatingCreateThm.lean)

`moveFloating_keeps_rects` and `runFloating_move_keeps_rects` preserve
the layout rectangles for other panes. They preserve a sibling's
displayed rectangle when it has no unapplied cell edit during zoom,
or with the cell and border status when unzoomed. A stale displayed rectangle
can change during the refit. `resizeOverZoomFloating_partial_frame` gives
the error diagnostic and edited live cell and preserves all displayed pane
rectangles on a partial resize.
[PanesFloatingRectThm.lean](../Tmuxspec/Server/PanesFloatingRectThm.lean)

`resizeOverZoomFloating_effect`, `resizeOverZoomFloating_invariants` and
`resizeOverZoomFloating_sessions` cover the resize-over-zoom branch: a live,
zoomed window in a `WellFormed` state satisfying `FloatingOKState` and
`ZoomOKState`. On that branch they preserve server validity, floating and
zoom invariants, the tiled projection and session records on the unchecked
resize, including partial adjustments followed by an error.
[PanesFloatingThm.lean](../Tmuxspec/Server/PanesFloatingThm.lean)
[PanesFloatingGroupsThm.lean](../Tmuxspec/Server/PanesFloatingGroupsThm.lean)

`Panes.Exceptional` is empty for the tiled pane runner.
`swapPane_wellFormed` covers cross-window swaps involving a marked pane,
including `swap-pane -Z`. Source resolution can default to the mark.
Tmux leaves the mark's session,
winlink, window and pane references intact when the pane moves. Lookup
hides the mark until the pane returns to the referenced window.

`Panes.Plain st cmd` holds for any command other than `swap-pane`, for
an unmarked input state, or when `-D` or `-U` is present (and excludes
`-Z`, which does not prevent a cross-window marked swap).
`Panes.not_exceptional_of` needs only `Plain` to exclude `Exceptional`.
`run_wellFormed_of_plain` uses it in place of `¬ Exceptional` in
`run_wellFormed_all`. `run_panes_changed_of_plain` and `run_tiles_of_plain`
add `Plain` to the corresponding theorem's hypotheses and keep its
conclusion. The tiling corollary still requires `PaneStepSafe`.
`resizeBorderStep` drops the run-time `preserveGeometry` (`wfb`) rollback
from `resizePane` and `resizeWindow`; `resizeBorderStep_from` proves
preservation directly from the input layout via `BorderWF` for any scrollbar
reserve `extra`
([BorderWf.lean](../Tmuxspec/Layout/BorderWf.lean),
[MinWidthSizeThm.lean](../Tmuxspec/Layout/MinWidthSizeThm.lean),
[PanesWfLocal.lean](../Tmuxspec/Server/PanesWfLocal.lean)), including the
height-1 `pane-border-status top` case (`borderWF_heightOne_top_resize`).
`balanceBorder_from` uses the same border invariant for spread and the
vertical presets, with `BorderArrangementFits` excluding a spread that asks
a nested split for more cells than its panes can give, and even-vertical at
minimum height when the old panes are initialized higher than one row. Both
cases can produce a layout with panes outside the window in tmux.

`splitFullMixed_classes` proves that a successful mixed full-size
reservation adds one tiled cell and preserves the old cell owners and
their floating flags. The mixed creation and transfer theorems for
`FloatingOKState` require `-f` to be absent. `runFloating_newPane_unzoomed`
also requires `-Z` to be absent: it concludes that the windows stay unzoomed,
and a floating `-Z` creation zooms its window. `splitFullMixed_zero_height`
exhibits a successful reservation that leaves a tiled cell at height zero.
`hiddenFloatingSplit_zooms_on_request` shows that a mixed floating split
of a hidden pane zooms only when `-Z` asks for it. `raiseSelectedFloat_stack`
shows that raising a pane already in the stack permutes the stack and
preserves the layout root.
The full-size check follows the split axis. A horizontal split can pass its
width check even though refitting a nested vertical split leaves its last
child with zero rows.

On a fresh server, prepare a 20-by-5 window with four tiled panes and a float.

```bash
new-session -ds z -x 20 -y 5 cat -
split-window -d -v -f -l 1 -t %0 cat -
split-window -d -h -t %0 cat -
split-window -d -v -t %0 cat -
new-pane -dE -x 6 -y 3 -X 0 -Y 0 -t %0
```

From this setup, both tmux and the model accept `split-window -dhf -t %0 cat -`.
Starting again from the same setup, both also accept `new-window -d -n source cat -`
followed by `join-pane -dhf -s %5 -t %0`. In each run, `list-panes -t z:0 -F
'#{pane_id} #{pane_left},#{pane_top} #{pane_width}x#{pane_height} #{pane_floating_flag}'`
reports `%3 0,2 5x0 0`, down from `%3 0,2 10x1 0`. The float stays at
`%4 1,1 4x1 1`, and the reserved tile is `%5 11,0 9x5 0`. The split appends
`%5` to the pane list, and the join inserts `%5` after `%0`.

The source checks these boundaries.

- A detached split and break put two panes in different windows. Marking
  one and swapping them preserves `WellFormed`. Lookup hides the mark
  while the pane is away from its original window. `markedSwap_restores`
  checks that the same stored mark becomes visible when the pane returns.
  ([PanesThm.lean](../Tmuxspec/Server/PanesThm.lean))
- `inconsistentGroup_wellFormed` and `inconsistentBreak_orphans_window`
  check that a well-formed but inconsistently grouped state can yield an
  `.ok` `break-pane` step that leaves window 1 unlinked.
  `inconsistentBreak_not_exceptional` excludes the pane exception for
  every `Given` on that input. `run_wellFormed_all_false` uses the example
  to refute the unrestricted claim with just `WellFormed`, a returned
  step and absence of an exception for every `Given`.
- `tiled_count_wrap_early_return` proves that 2³² wraps to at most 1
  and that a layout with exactly 2³² pane ids can select `tiled` with
  fewer occupied ids in its new root. From a well-formed state,
  `layoutSelection_wellFormed` gives a well-formed result exactly when
  `TiledOverflow` is absent. `paneCountsFit_no_tiledOverflow` excludes
  that overflow under `WellFormed` and `PaneCountsFit`.
  The count bound also
  need not carry over a split. `paneCountsFit_lost_at_boundary` assumes
  a window with 2³² − 1 panes, a live output window and pane count
  growth by one, then gives `¬ PaneCountsFit` for the output.
  `run_paneCountsFit_of_registry_room` supplies `PaneCountsFit` on a
  returned pane step from a `WellFormed` state whose total
  old registry length plus one is strictly below 2³².
  [PanesPreserve.lean](../Tmuxspec/Server/PanesPreserve.lean)
- From a 20-by-5 layout, the checked splits in `beforeFullTilingLoss`
  give a `WellFormed` state with a `WF` root at window 0. The next
  `split-window -fhd -t %0` is outside `TransferSplitSafe` and returns
  `.ok` with window 0 failing `WF`, as checked by
  `full_split_not_stepSafe` and `full_split_loses_tiling`. Adding `-Z`
  preserves that zero-height pane in the saved layout, as checked by
  `full_split_Z_keeps_zero_rows`.

The wrap proof uses the pane count symbolically. The finite cases check
specific failures and do not give a counterexample for every hypothesis
in the theorem signatures.

Other checked examples cover a `kill-pane -a` error with an empty
layout cell and a supplied neighbour outside the window, and a join
that removes a one-pane source window with an empty cell. Both finish
well formed. Relinking a marked one-pane window within the session
moves the mark to the new index. The checked cross-session relink
clears the mark when the source session closes. The `plainScene`
examples also check successful sequences through split and kill, break
and join, and rotation and layout selection.

- `Panes.run_outside_unchanged` assumes a returned outside step and
  gives the input state. `Panes.run_error_unchanged` gives the same
  result on a returned error if `errorMayChangeState` is false.
  `Panes.run_wellFormed` assumes a well-formed input and a returned
  step. It also assumes the step preserves the input state or only
  replaces a window by a valid window whose pane ids are a permutation
  of those in every old window with that id.
- `selectId_wellFormed` assumes a well-formed input, a recorded window
  and a selected pane id in that window. It preserves the invariant.
  `selectId_leaves_other_windows` preserves lookup at any different
  window id. `selectId_preserves_layout` assumes lookup finds the
  supplied window and gives a selected window with the same layout and
  pane ids in order.
- `split_preserves_addition` assumes a completed layout split under
  any scrollbar `extra` and gives the refitted pane ids as a
  permutation of the old ids plus the layout's next id. `split_install` further assumes a well-formed
  server, a recorded window, a pane with both the server's and the
  layout's next pane id, and agreement between the original layout
  pane list and the window pane ids. It gives freshness in the old
  registry, lookup of the replacement, the pane-id permutation and
  unchanged lookup at other window ids.
- `removeTiledPane_ids` assumes the original pane list agrees with
  the layout and removal returns a window. It gives the old ids
  with the removed id filtered out. `join_preserves_pane_set`
  assumes source membership in the source list and gives membership
  equivalence for the concatenated lists after removing and reinserting
  that id. `killed_only_window_removes_session` assumes unique
  session ids, a recorded session and its one link to the window.
  Destroying the window makes session lookup fail.
- `geometry_step_tiles` assumes a layout root satisfying `WF`
  and a layout command with `mayBreakTiling = false`. The result
  tiles. `run_tiles` assumes a returned pane step and membership of
  a window in it, plus an explicit certificate that its root comes
  from positive initial dimensions and a list of layout commands
  with `mayBreakTiling = false`. It gives `Tiles` for that root.

### Reachability and target resolution

- `Reachable` has bases for `Exec.initial` and its executable queue
  projection, with fixed parameters. It closes under successful client
  addition, including addition to a queue state, and returned
  `dispatchCandidate` steps. `Reachable.step` admits a returned checked
  `dispatch` step by equality. From a queue with a reachable `noteState`, a text or argv run
  with any supplied queue inputs can reach the `noteState` of a done or
  blocked result. The command rules require a registered client when an
  index is supplied.
  `reachable_wellFormed` gives the full invariant by induction using
  command, queue and client preservation. The candidate still runs the
  mutating family and floating/JSON checks.
  `reachable_ids_fresh` gives the strict bounds on all live session,
  window and pane ids. `reachable_groupsOK` gives `Groups.GroupsOK`
  unconditionally for every reachable state
  ([ExecGroupsOKThm.lean](../Tmuxspec/Server/ExecGroupsOKThm.lean)).
- `toFind_wellFormed` takes the server invariant and `FindBounds`
  and `FindStrings`. These add the target model's bounds on
  counters, indices, attached counts, dimensions, base index,
  activity points and rectangles, and NUL-free session and window
  names, pane ttys and client names, ttys and supplied pane strings.
  The projection then satisfies `Find.WellFormed`.
  `resolveTarget_valid` adds a sound finder, a found result,
  `windowIndex = false` and an input outside client-target syntax.
  It gives a consistent existing session, link, window and pane
  for that target.
- `reachable_resolve_total` assumes reachability only. For any
  invocation, optional target text, find type and flags, resolution
  cannot return `fatal`. An ordinary lookup failure remains possible.
- `exe_step_reachable` assumes `Exe.Reachable` on the input executable
  state and preserves it for any request. `exe_fold_reachable` extends
  this to any list of requests from a reachable executable state.
  `exe_reachable` starts at `boot params` and gives `Exe.Reachable` for
  the `foldl` of the checked `step` over any request list.
  `exe_reachable_without_proved_checks` gives the same result for
  `executableStep` by equality at every reachable step. The server
  boots with `Format.referenceWidths`, carries those widths through resets
  and applies `executableStep` directly for each decoded request.
  Here `Exe.Reachable` means
  that the state's `Full` projection is `Exec.Reachable` for its current
  parameters, including after a reset. Given `Exe.Reachable`,
  `Exe.Reachable.wellFormed` gives the full invariant and
  `Exe.Reachable.groupsOK` / `exe_fold_groupsOK` give `Groups.GroupsOK`
  unconditionally. `exe_fold_synchronized` and
  `exe_fold_synchronized_or_exception` prove that every executable
  request fold from `boot params` keeps `Groups.Synchronized` unless
  the input-only predicate `TraceSyncException` holds on some step
  (`exe_fold_group_collision_desync` checks a reachable `new-session -t`
  collision trace where synchronization fails and `TraceSyncException`
  holds, while `exe_fold_grouped_new_session_sync` checks a normal
  grouped `new-session -t` trace keeping `GroupsOK` and `Synchronized`).
  [ExecGroupsOKThm.lean](../Tmuxspec/Server/ExecGroupsOKThm.lean) ·
  [ExecGroupsSyncThm.lean](../Tmuxspec/Server/ExecGroupsSyncThm.lean)
  The result applies to every prefix by taking that prefix as the
  request list.
- `outside_keeps_state` assumes `(step exe req).2 = .outside reason`
  and gives `(step exe req).1 = exe` for the entire executable state.
  Queue exhaustion also takes this path, with the reason
  `command queue exhausted`. [ExecExeThm.lean](../Tmuxspec/Server/ExecExeThm.lean)
- `checkFamily_eq_publish` says the two family publishers agree exactly
  when the raw status is `.outside` or the raw server state is well formed.
- `pending_removal_outside` follows the delegate's candidate under its
  supplied check settings. If the candidate returns a step with fewer
  clients and another queue item or job is pending, the delegate returns
  `.outside` with the original server state and queue data.

### Coverage

- The table theorem `coverage_complete` checks order and uniqueness
  of names against the generated parser table. `dispatch_outside`
  assumes successful preparation of a command and an outside row for
  its canonical name. It gives that row's reason.
  `dispatch_outside_lookup` also gives that reason before flag
  parsing when argv splits into one command with a text name, there
  is no configured alias for it, lookup and indexing succeed and
  the row is outside.
- `checked_scene` takes a row in `coverage` with `row.2.supports = true`
  and finds a scene in the fixture list with that command name, a
  `Reachable` start under the fixture parameters, and
  `scene.witnesses = true`. `scene_names` gives the supported names in
  table order and `scenes_checked` checks each witness. For `modelled`
  rows only, `coverage_modelled_witness` gives successful preparation
  to the named command and a `dispatch` step. For `partly` rows only,
  `coverage_partly_witness` gives the same direct witness when
  `isQueueCoverage` is false. When it is true, the theorem gives a
  done or blocked argv run from the scene's queued start, using the
  fixture queue inputs. `checked_queue_scene` also proves that the
  caller exists at the start and that the run returns an OK reply
  and shows an effect. `if-shell -F`, `run-shell -C` and `source-file`
  each run a command that prints a line. `wait-for ready` records the
  caller's waiting queue head on the channel. A direct `.step` can
  carry a command error. [ExecCoverageCases.lean](../Tmuxspec/Server/ExecCoverageCases.lean) ·
  [ExecCoverageThm.lean](../Tmuxspec/Server/ExecCoverageThm.lean)
- `coverage_supported_nonvacuous` proves non-vacuity for every
  `.modelled` or `.partly` row in `coverage`: there is a reachable state
  and prepared input of that command that executes to a `.step` (or a
  `.done`/`.blocked` queued run for the four queue-only commands).
  `coverage_partly_exclusions_outside` proves that for every `.partly`
  row and every exclusion listed in its `forms`, there is a reachable
  state and prepared invocation that satisfy `exclusionForm` and yield
  `.outside (exclusionReason name form)`. For `set-buffer` the witness uses
  symbolic induction for automatic-name exhaustion over 2³² named buffers.
  `coverage_rejections_witnessed` gives the exact rejection constructor for
  each separately listed invariant rejection and checks its form predicate.
  `coverage_table_sound` combines the supported-row witnesses with the
  outside exclusions as the headline soundness theorem for the coverage
  table; the rejection witnesses are the separate
  `coverage_rejections_witnessed`.
  [ExecCoverageThm.lean](../Tmuxspec/Server/ExecCoverageThm.lean) ·
  [ExecCoverageExclusionsBase.lean](../Tmuxspec/Server/ExecCoverageExclusionsBase.lean) ·
  [ExecCoverageExclusions4.lean](../Tmuxspec/Server/ExecCoverageExclusions4.lean)
- `parsed_step_coverage`, `coverage_outside_iff_witness` and
  `coverage_outside_iff` are retained as structural helper lemmas
  reflecting that `executeCommand` switches on `coverageFor`. The name
  lookup uses `bytes_eq_iff` and `bytes_beq`, which equate equality and
  Boolean equality, respectively, of `Parse.bytes` encodings with the
  same comparisons on the original strings.
  [ExecByteThm.lean](../Tmuxspec/Server/ExecByteThm.lean)
- `coverage_modelled_total` assumes a reachable `Full`, successful
  preparation and a `modelled` row for the canonical name. It guarantees a
  `dispatch` step for `delete-buffer`, `has-session`, `show-environment` and
  `start-server`. `has_session_dispatch` applies to any well-formed server
  state after preparation. A missing target can produce a command error
  within the step.
  [ExecCoverageTotalThm.lean](../Tmuxspec/Server/ExecCoverageTotalThm.lean)
- `last_window_active_outside` checks that `last-window -t @` in the
  attached-client fixture returns `outside` with reason
  `resolved target lacks required fields`, consistent with its `partly`
  classification. [ExecCoverageThm.lean](../Tmuxspec/Server/ExecCoverageThm.lean)

### Queue

- `Queue.run_preserves` assumes a predicate on server state holds
  initially and is preserved by each selected delegate result. It
  gives the predicate for the states of done and blocked text runs.
  `run_preserves_all`, `runText_preserves_all` and
  `runArgv_preserves_all` make separate preservation assumptions
  on both the plain delegate and any installed queue-aware delegate
  and apply to a drain, submitted text and submitted argv respectively.
  These are predicates on the server state.
- `runText_single` assumes a text submission to client 0 with one
  client, one ordinary item in its queue, no jobs, a `ClientOutputStep`
  and fuel of the form `n + 2`. It holds for either value of
  `literalCaller` (including the interpreter's `queueParams`) and covers
  both detached non-control clients and control clients
  (`c.control = true ∨ c.session = none`). It ends done with the
  delegate's state and `stepOutputFor` appended, including `%begin` and
  `%end`/`%error` control-mode guard lines when the client is in control
  mode (`endGuardControl`). `runText_sequence` uses two ordinary queued
  items, no jobs and fuel `n + 3`. Its first step must succeed, both
  steps must satisfy `ClientOutputStep`, and the second must be the
  ordinary step in the intermediate state. If the items share a context
  and the first writes a current target valid after its step, the second
  uses it. The drain ends in the second state with both framed outputs
  appended in order. Here an ordinary step (`OrdinaryStep`) is a fresh
  item with a live or absent client, successfully prepared after
  numbering and its begin guard, with `ctxFresh`
  (`prep.parent.context ≠ q.queue.nextId`). It delegates with
  `DelegateSame` (unchanged queue structure, contexts, `nextId`,
  `cfgFinished`, output, `number` and `capture`), returns ok or error
  with no extra events beyond its automatic after-hook (`extraEvents = []`),
  emits no lifecycle or event hooks (`noLifecycle`) and
  has empty configured after-hook entries in the resulting state.
  [QueueReviewCases.lean](../Tmuxspec/Server/QueueReviewCases.lean) checks
  a control-client instance on `queueParams`.
- `runText_error_prunes_group` assumes the corresponding submission
  with one client and a head and tail in its queue, an ordinary
  head step that fails in a nonzero group, its specified ordinary
  intermediate state and fuel `n + 1`. The remaining drain uses
  that step's state and the tail with that group filtered out.
  `ordinaryNext_current` assumes shared context, `ctxFresh`, an explicit
  current written by the step and validity after it. It gives that
  current in the next invocation.
- `runText_if_format` assumes the text submission, a ready
  `if-shell -F` selected at client 0 by the scheduler, fuel `n + 1`,
  the conditional and branch arguments, a successful expansion,
  successful parsing of any selected branch and no automatic after
  hook. It gives the remaining drain after insertion of the branch
  chosen by the first byte rule. `runText_inserts_hook_before_tail` assumes
  the corresponding ready delegated head (for either value of
  `literalCaller`), a successful event-free result with `DelegateSame`,
  `ctxFresh`, `noLifecycle`, `ClientOutputStep`, after-hook metadata, a
  valid target, a configured hook, the one queue with that head, no pane
  wait started by the step (`splitWaitPane` is `none`) and no event
  waiters. With
  hooks enabled and the supplied `LoadsHooks` derivation, the drain
  resumes with the items loaded for the hook before the old tail and
  `stepOutputFor` appended (including `%begin`/`%end` guards for control
  clients). The hook context suppresses further insertion.
  `runText_insertedHook_fires_before_tail` traces each hook item through
  local completion before the old tail, given enough fuel to reach it.
  `runText_insertedHook_fires_once` gives the full post-insertion trace
  when the tail also completes locally, the item IDs are distinct and
  the single queue has no jobs.
- `waitingHead_not_selected` excludes firing on a queue with a waiting
  head during any scan. `waitingHead_action` gives the scheduler action
  for a single waiting queue, even if a job can complete.
  `waitingHead_completes_job` follows the sole chosen job to the
  scheduler's next scan without a visit to the waiting head.
  `waitingHook_fires_then_blocks` follows a fresh command whose plan
  returns wait. With its head and suffix still present after hook
  insertion, distinct head identity and no pending jobs, the drain
  blocks with that suffix intact. `continueItems_hook_head` changes just
  the head's phase. `resumedHook_fires_once` consumes a continued head
  and runs the remaining hook items and old tail in order, each once,
  under the finite single-queue conditions below. The scheduler trace
  records both the initial visit and the continued removal.
  `executionIds` counts fresh dispatches. An error during dispatch can
  prevent the command body from running.
- `insertAfter_hook_head` puts the new IDs immediately behind the head,
  in allocation order. `finish_splicedHook_items` removes the head
  after a normal result, leaving the inserted work ahead of the suffix.
  `completeJob_commands_hook_items` gives the same placement behind a
  waiting head when a foreground job parses commands successfully, then
  changes the head to continued. `appendHook_items` gives the order for
  an append to the destination queue.
- `runText_insertedHook_splices_once` and `SplicedRun.trace` give the
  execution order and fuel bound for a finite sequence of successful
  fresh visits in one queue. Each visit consumes its head and can
  prepend newly allocated items. Running such a prefix leaves its
  protected suffix in place. For a full sequence the original hook
  and tail IDs form a subsequence of the trace, with no duplicate IDs.
  This requires distinct initial IDs below the allocation counter,
  fresh disjoint allocation ranges at insertions, a counter that never
  decreases, and no jobs at the end. Each visit costs one step and one
  extra step suffices for the final rescan. The checked channel and
  event examples signal from another queue, fire a nested hook, and
  run a foreground command job before the hook suffix and old tail.
- `trace_projection_eq` compares the selected queue's items in the
  combined firing trace with a drain started with just that queue
  and no jobs.
  Both `QueueExecution` witnesses use the same `QueueEffect` update
  for each selected head. Other actions leave that queue's items and
  phases intact, and both runs reach an empty queue or a waiting head.
  `fireItem_continued_or_noop_queues` supplies the pop effect for a
  continued item and the fresh `.noop` callback.
  `OrdinaryStep.firing_queues` supplies the effect for a delegated
  ordinary step, including local error pruning. Rescan leaves all
  queues alone. A job completion fits only for a queue whose list
  and phases it leaves intact. A channel signal to the selected queue,
  unanchored hook append, or a shared state change that affects a later
  list update can invalidate the hypotheses. For example, a wait can
  hold in isolation and resume in the combined drain.
  The trace compares actual items, including their IDs. If another
  queue uses the shared allocation counter, a subsequent insertion
  can produce different IDs in the two drains.
- `signal_woken_head_within` starts with an actual `wait-for -S`
  selected by the scheduler with its after-hook disabled. The
  registered head in another queue
  becomes continued. If the signal item is gone and
  `WakePredecessors` holds, the head is visited within the sum of all
  queue lengths immediately after the signal plus two scheduler steps.
  `WakePredecessors` keeps the target queue in the starting scan and
  requires every intervening foreign firing to succeed, keep the same
  head there, and decrease the sum. `continued_head_within` saves one
  step when the target queue is still in the current scan. The visit
  removes the already-dispatched head. A foreign queue can keep the
  scan busy by replacing its head with more ready work. In that case
  the initial lengths alone give no bound.
- `afterHook_splice_one` places a single successfully parsed after-hook entry
  before its client's old tail and preserves the other lists, with no
  event waiters. `afterHook_trace_other_queues` compares the resulting
  drain with a reference drain whose other queue lists start equal and
  obey the same local updates. The hook queue consumes the inserted
  items before the old tail when each step pops just its own head.
  The other queue projections are equal through local quiescence.
- `signal_step_from_heads` derives the first scheduler action from a ready
  `wait-for -S` alone in its queue, other heads empty or waiting, after-hooks
  off, and no jobs. It gives the queue contents after the signal, including
  the items changed to continued by membership in the channel's waiter list.
- `wait_for_signal_order_from_heads` follows the scheduler through that
  signal, the rest of its scan, and the next pass. It gives the actual firing
  trace through quiescence. Each woken head is removed, then that queue's
  finite list of follow-ups runs in order. Each follow-up must complete and
  consume its own head while preserving the client list, jobs and other
  queues. The fuel bound is three plus the number of woken heads and their
  follow-ups. The signaler runs first, then woken clients after the signaler,
  then those before it. The channel list decides which heads wake.
  `wait_for_scan_order_from_heads` specializes this to three clients with an empty
  server queue and client 2 signaling clients 1 and 0, which arrived in that
  order. The drain runs client 0 before client 1, with any number of those
  follow-ups behind each head.
- The firing trace gives each follow-up's successful output using
  `printStream` at the time of that firing. Control clients receive lines on
  the control stream between their guards. Detached non-control clients
  receive stdout lines. Attached non-control clients with a resolved active
  pane receive lines on its pane stream, corresponding to tmux's pane view.
  `case_wait_for_signal_between_waiters` checks that client 1 signals first,
  client 2 runs before client 0, and client 0's two lines go to pane 0.
  `case_wait_for_scan_order_from_heads` checks the hypotheses and output of the
  client-2 signaling case.
- `sourceFile_self_recursion_terminates` accepts a parse that returns one
  plain `source-file` naming the same path. It allows the parser to supply
  the file, line, group and payload. At the depth limit it records a
  startup cause or emits a server line after configuration, using the
  capped command's location. Startup leaves the recorded depth at 50.
  After configuration, completion callbacks restore the starting depth.
  `sourceFile_self_recursion_stops_at_50` covers starting from depth zero
  after configuration. `case_sourceFile_self_recursion_hypotheses` supplies
  `/nested` and the fixture parser for both phases and checks their diagnostics.
- `wait_lock_mutex` uses the scheduling, hook and fuel
  assumptions for `-U` without `-S` or `-L`, with a locked channel and a
  nonempty locker list; it wakes just the first locker and leaves the
  channel locked with the remaining list.
- `QueueStateOK st q` strengthens `QueueOK q`
  (`q.WellFormed ∧ q.cfgFinished = true`) with
  `Queue.QueueClientBound st.clients.length q` (every nonempty client
  queue, queued item client, open source owner and foreground job client
  lies within `st.clients.length`). `runText_queueStateOK`,
  `runArgv_queueStateOK`, `runAlertInput_queueStateOK`,
  `disconnectClient_queueWellFormed` and `exe_queueWellFormed` preserve
  `QueueStateOK`. On disconnect, `disconnectClient_deadClient_purged`
  shows that `drainDeadClient` and `purgeDeadClient` clear the departed
  client's queue, open sources, foreground source jobs and shifted
  indices, matching `server-client.c` and `job.c`.
  [ExecThm.lean](../Tmuxspec/Server/ExecThm.lean) ·
  [ExecExeThm.lean](../Tmuxspec/Server/ExecExeThm.lean)
- A lost client's queue gets the walk of `cmdq_next(c)`.
  `deadFired_before_waiting` says no item at or after the first waiting
  item fires, `deadFired_runs_callback` that every fresh callback before
  it does, whatever the commands before it, and `failDeadQueue_source_clears`
  that a fresh source completion before any waiting item leaves no causes.
  `failDeadQueue_structSame` keeps queues, jobs, channels, depths, waiters,
  contexts and ids, so `retireQueue_queueOK` and `retireQueue_clientBound`
  keep their statements. `drainDeadClient_silent` says the disconnect drain
  ends with the replies and notices it started with.
  [ExecLossCallbacksThm.lean](../Tmuxspec/Server/ExecLossCallbacksThm.lean)
- Settlement retires exiting clients one by one. `retiringIndex_iff` says
  a client retires exactly when it is exiting, whatever its own queue
  holds. `settleQueue_exiting_retires` takes such a client: its exit row
  is in that settlement's `retiringRequests`, and with a pending notice or
  an attached session its
  `clientDetached` occurrence is in `detachOccurrences`, which
  `settleQueue` renders into the same settlement's notices, and the
  settled client list is shorter (`settleQueue_clients_length`), whatever
  the other queues and jobs hold. `settleQueue_accessControl_defers_resize`
  shows an access-removed control client skips immediate resize and records
  `postAccessPlan` in `deferredSizes` for the post-hook pass, and
  `noteLines_suppresses_exiting` shows `noteLines` suppresses control
  notifications for any client marked to exit (`accessExit.isSome = true`)
  while preserving `result.controlOutput`
  ([ExecAccessLossThm.lean](../Tmuxspec/Server/ExecAccessLossThm.lean)).
  `excl_server_access_retirement_order` witnesses
  `outside client retirement order` for `server-access`
  ([ExecCoverageAccessRetirement.lean](../Tmuxspec/Server/ExecCoverageAccessRetirement.lean)).
  `finishAccessExits_length` counts the
  retired clients, `retireQueue_queueOK` and `retireQueue_clientBound`
  carry `QueueOK` and the client bound across the renumbering, and
  `settleQueue_queueWellFormed` and `settleQueue_queueStateOK` keep their
  statements over the new transition.
- `drain_terminates_with_outside` and `hooks_terminate_with_outside` cover
  the finished configuration phase. `drain_startup_terminates_with_outside`
  and `hooks_startup_terminate_with_outside` cover startup. Their
  `TermInputsWithOutside` requires the delegate to preserve its structural
  and state contracts on `.ok` and `.error` steps. The delegate may decline,
  and the job chooser may give no usable choice. Only continuing steps
  reduce the rank. The proofs use a completion of the delegate and chooser
  to reuse the queue rank on those steps. The actual drain returns its own
  outside reason.

  The queue inputs still require an acyclic hook graph, a finite
  ASCII or classified source tree, typed hooks, block-form branches for
  `if-shell` and `run-shell -C`, and total source, target, expansion, cwd,
  shell and event-filter observations. The termination contracts require
  delegated commands to complete without starting a pane wait.
  The original `TermInputs` results
  give the `.done` and `.blocked` alternatives under total inputs. Those
  results preserve the phase, leave no jobs and have quiescent scanned
  heads. The same facts hold when the outside-aware proofs return a queue.
  A `.done` result has no queued items, and a `.blocked` result has at least
  one. Startup preserves `StartupWellFormed`, where recorded depth covers
  live source work.

- `drainCommands_terminates_with_outside` applies to the executable's
  `drainCommands`. It uses the same well-founded argument on each actual
  continuing step with its live observations, key store and buffer files.
  `drainCommandsWithCheck_terminates` covers either value of the dispatch
  check flag and either value of `omitProved`. The executable runs with
  both flags set to `true`. The inputs supply a `LiveDrainDomain` for the
  selected flags. Its admitted states have a well-formed server and queue
  and a valid scan.
  Each continuing step stays in the domain and decreases the phase's rank.
  Returning `.outside` requires no continuation proof. The executable's
  well-formedness theorems alone do not establish the live rank obligations.
  The fuel bound is existential. `runSubmitted` supplies `p.fuel`,
  whose sufficiency needs a separate bound for the input.

  `case_executable_mixed_startup_terminates` checks such a domain with
  `omitProved := false` and either dispatch check setting, on a server queue
  with a waiting foreground shell job,
  a `set-hook -R`, an ordinary command, `source-file /outer` and a
  `commandDone` callback. The observed contents of `/outer` source
  `/inner`. The fixture checks the well-formedness and scan conditions and
  the old rank on every continuing step. Its final state records the hook
  and both ordinary command effects, no jobs, and source depth 2. These
  checks are Lean proofs over the actual steps.

  The executable's `capture-pane` delegate can decline. Its singleton
  chooser declines two pending jobs with “asynchronous completion order
  unavailable.” An empty observation snapshot lacks a cwd, a shell result
  and stdin data. The user-event examples lack a hook client format and an
  event-filter client value. A snapshot containing `/é` has no character
  classifier and fails the ASCII premise. A current window with its active
  pane missing can give fatal resolution. A `Find.WellFormed` projection
  gives nonfatal resolution. An `after-new-window` option containing an
  unknown command fails the hook-typing premise. The examples are checked in
  [ExecTerminationCases.lean](../Tmuxspec/Server/ExecTerminationCases.lean).

  Startup uses two additional components before the existing queue
  multiset and scan progress flag. The first sums each server and client
  queue owner's remaining depth budget after subtracting its queued
  source-completion callbacks from recorded depth. Firing a
  source-completion callback decreases both counts and leaves this budget
  unchanged. Admitting
  a `source-file` command spends a unit even when it matches no files or
  creates a batch with several files. The second component sums one
  plus the remaining file count for each pending source job. Completing
  a source job step reduces this component even when the last read
  exposes fresh queued commands. All other steps use the existing
  multiset and scan measure, with the topological hook rank from
  `acyclic_rank`. Recursive includes require no acyclicity assumption
  on the source tree. `drain_startup_sources_terminate_with_outside`
  gives the source-only result without a delegate or chooser contract.
  It requires source reads to keep producing source-only work and allows
  missing observations to end outside. A returned queue preserves the
  server state and covers its live source work.
  `drainCommands_startup_sources_terminate_with_outside` applies that
  argument to the executable with either dispatch setting. It derives
  rank descent from source-only queue items and jobs, the absence of
  error hooks and source-only parses of files observed at reachable
  steps. The relative-source witness takes the outside exit when the
  snapshot supplies no working directory.
  `case_startup_source_callback_budget_rises` exercises the increase in the raw
  remaining-depth budget when a source-completion callback fires.
  `setHookR_cycle_exhausts` starts with no clients or jobs and one fresh
  clientless server-queue `set-hook -R`. Each name expands to itself,
  resolves to a hook with one body at index zero, and that body yields
  just the next `set-hook -R` in a closed cycle. After-hooks are off,
  and every fuel bound is exhausted. A caller can establish acyclicity
  by collecting the possible expanded `set-hook -R` calls and giving a
  topological order in which every edge decreases. The graph must cover
  hook definitions and source bodies that can be reached during the drain,
  including any hook changes made by queued commands.
  [HooksTerm.lean](../Tmuxspec/Server/HooksTerm.lean) ·
  [HooksTermStep.lean](../Tmuxspec/Server/HooksTermStep.lean) ·
  [HooksTermStartup.lean](../Tmuxspec/Server/HooksTermStartup.lean) ·
  [HooksTermOutside.lean](../Tmuxspec/Server/HooksTermOutside.lean) ·
  [ExecTermination.lean](../Tmuxspec/Server/ExecTermination.lean) ·
  [HooksThm.lean](../Tmuxspec/Server/HooksThm.lean)
- `advance_ordinary_wellFormed` assumes well-formed queue data,
  a single queue of command items, no channels or jobs and an
  ordinary head step, which already excludes event waiters.
  Advancing that head returns well-formed queue data. This predicate
  requires distinct item ids, a context for
  every queued command, waiting items for channel waiters, lockers,
  foreground jobs and pane waits, and source depth equal to the
  count of pending source jobs and completion callbacks per owner.
  `run_source_completion` assumes one client at 0, its sole fresh
  source-completion callback with live or absent issuer, no jobs and
  fuel `n + 2`. It ends done with the owner's source depth
  decremented. `run_after_clientLost` assumes no clients or jobs,
  one queue with the departed client's sole item and one channel
  with that single waiter. Running after explicit cleanup blocks
  with the continued item, its id appended to the wake trace and
  the channel removed.
- `text_run_agree` relates the server's text and argv queue entry
  points. It assumes a non-control or absent caller and that parsing
  the C-string text in the specified one-group, line-zero context
  gives the same raw split as argv, the unchanged parser environment
  and no parse error. The two runs are equal under those hypotheses.

### Events and control output

- `eventsOf_snapshot` assumes a returned event trace and decomposes
  it into reconstructed lifecycle occurrences followed by closing
  occurrences. `eventsOf_outside_iff` characterizes an absent trace
  by an outside step, failed observation check, missing lifecycle
  trace, or a reconstructed trace including closing events for
  which a hook may run. `eventsOf_error_defined` assumes a returned
  command error other than the fork error, supported observations
  and no hook that may run for any snapshot and event. It gives
  an event trace.
- `queueNotifications` assumes a nonzero guard depth and appends
  all notifications to the deferred list in order. `framed_guarded`
  gives begin, command output, end or error and notifications.
  `transcript_guarded` assumes that the transcript returned and
  contains the client's output row. The issuer gets that frame with
  a possible startup `%exit` after it, and the other recipients
  get notifications alone. `metadata_silent` assumes all occurrences
  are after-command or command-error metadata and gives empty
  notifications. `readonly_silent` gives empty notifications when
  the trace exists for a returned `has-session`, `list-sessions`,
  `list-windows`, `list-panes` or `display-message -p` step,
  with the pane path also requiring no session-family result.
- `layout_wire` gives a rendered layout-change line exactly for
  a root-change occurrence and an eligible recipient whose session,
  first link to the window and window can be found at that snapshot.
  The line is the layout rendering for that link in the selected
  layout mode. `layout_change_iff` assumes a returned trace and
  relates the presence of that rendered line to the corresponding
  lifecycle occurrence and the same snapshot conditions.
- `rotate_layout_schedule` gives no layout-change occurrence when
  the pane trace for `rotate-window` exists. For
  `resizeWindow_layout_schedule`, the old window must resolve and its
  successor must be found in the step. With a returned pane trace
  the result has no layout-change entry on error and one for the
  new window id otherwise. `split_layout_schedule` gives the same
  count for a returned split trace, with a resolved old window,
  session and link, a resulting window containing the next pane id,
  and either an empty-pane form or nonzero spawned pid.
  `killPane_last_layout_schedule` gives no layout-change entry
  when `kill-pane` without `-a` resolves a pane in a one-pane
  window, succeeds and has a returned pane trace.
- A directional `swap-pane -Z` that wraps to its starting pane can
  unzoom and rezoom the window without a swap or a focus change.
  For a mixed-window `break-pane`, the close trace compares fitted
  dimensions before firing `pane-resized`. For `switch-client -Z`, the
  rezoom notice uses the destination's current link and client
  attachments from before the switch.
- A `split-window -Z` spawn skips the new pane's fit, so the birth reports
  no `pane-resized` for that pane, and the rezoom reports one only when it
  zooms that pane, from the window size it was made at. This holds with or
  without floats; the other panes' fit is against the unzoomed split. In a window
  with floats, `rotate-window -Z` reports its resizes before the focus change.
  `swap-pane`, with or without `-Z`, directional or across two windows, follows
  upstream's order whenever either window is zoomed or has floats: unzooms
  target first, the two copied sizes, focus, fixes, `pane-moved` across windows,
  layout changes, rezooms source first
  ([layout.md](layout.md#resize-events-of--z-commands)). The layout change sent
  between the swap and the rezoom carries the stacking order the swap left: the
  order from before it with the two panes exchanged (the `swap-zoomed-into-back-float`
  case). These orders are
  checked by the `float-*-z-*` and `swap-z-*` corpus cases and, with two control
  clients attached, the `swap-zoom-notes/*` cases in `servertest.py`, not proved. A directional
  `select-pane` in a zoomed window reports the rezoom against the window
  refitted with the current scrollbar reservation.
- `killSession_noteLines_resize_first` gives the queue's rendered notices
  for a `kill-session` result. Each control client's immediate resize
  lines precede its session lifecycle lines. The theorem covers the order
  of the model's immediate resize batch. The sizes replay checks the
  concrete notification bytes for a moved control client and the size
  choice under `-a`, `-A` and `-aA`.
- The `resizeSame` example proves that a resize without size
  or direction flags leaves the fixture's state equal to its input.
  Its proof uses the empty resize argument list.

### Clients

- Window commands choose a new session for affected clients before each
  session is destroyed. A window kill visits sessions in name order and
  retires group members in join order. Clients without a destination exit
  when the command queue settles, so their client slots are available while
  the command finishes. Their `%client-detached` reaches the other control
  clients then, after the rest of the command list, where tmux sends it
  from `server_client_lost` (`disposition-exit/notice-after-list`). When
  the list waits, the notice comes while it waits, before the resumed
  commands (`wait-loss/same-list`).
  The `destroy-unattached` sweep runs inside the client visit. In the pinned
  source the order is:
  1. `server_destroy_session_group` (`server-fn.c`) calls
     `server_destroy_session` and then `session_destroy` for the session, or
     for each group member in join order.
  2. `server_destroy_session` (`server-fn.c`) reads `detach-on-destroy` once
     and fixes the destination and the fallback for clients with
     `no-detach-on-destroy` before it looks at any client. It walks the client
     list in order. For each client still on the session it clears the
     client's session and last session, calls `server_client_set_session`,
     and marks the client exiting when it had no destination. After the last
     client it calls `recalculate_sizes`.
  3. `server_client_set_session` (`server-client.c`) with a destination
     recounts the attachments of every session (`recalculate_sizes`),
     updates the destination's activity and fires `client-session-changed`:
     `%session-changed` to the moved client, `%client-session-changed` to
     every other control client that is attached and not exiting, and the
     hook queued. Without a destination it skips the recount, so the counts
     are those of the last recount. Either way it ends with
     `server_check_unattached`.
  4. `server_check_unattached` (`server-fn.c`) walks the sessions in name
     order. Each session with no counted attachment whose
     `destroy-unattached` value applies gets `server_destroy_session`, which
     is the inner disposition and runs steps 2 to 4 for that session's
     clients, nested, and then `session_destroy`. The walk is a plain
     `RB_FOREACH`: after `session_destroy` takes the current session out of
     the tree, the next step follows that session's stale tree links, which
     can return to an earlier session or, after rebalancing, reorder or end
     the walk ([destroy-spawn](spec/destroy-spawn.md)).
  5. `session_destroy` (`session.c`) returns at once for a session already
     closed. Otherwise it fires `session-closed` (`%sessions-changed` to
     every control client not exiting), `session-removed-from-group` for a
     grouped session, then `window-unlinked` for each link (`%window-close`
     to control clients whose current session still links the window,
     `%unlinked-window-close` to the others) and `window-closed` when the
     window loses its last reference.

  So one client turn emits the client's `client-session-changed` when it
  moved, then, for each session its sweep closes in name order, that
  session's own client turns followed by its close events. The sweep can
  reach the session whose visit is running. tmux then calls
  `server_destroy_session` on it again: the new call computes fresh
  destinations, visits the clients still on the session from the head of
  the list and closes the session inside the sweep, and the outer loops
  find no client left on it.
  The model follows this order. A visit edits one client at a time,
  recounting after a move and not after an exit, and runs the sweep after
  each client. A client without a destination leaves the session before
  that sweep and is marked exiting after it, so a control client receives
  `%sessions-changed` for a session the sweep closes during its own turn
  (`disposition-unattached/exit-turn-sweep`). The sweep runs the inner
  disposition of a session that no
  enclosing visit is disposing. Reaching the visit's own session, it
  disposes the clients after the current one with fresh destinations and
  closes the session. The model answers `outside` with
  `unattached sweep reentry` in three cases: the sweep reaches a session
  that an enclosing visit other than the current one is disposing while a
  client still names it, a client's destination was closed by an earlier
  sweep of the same visit, or an inner disposition moved a client into the
  visited session at a position the visit has passed. In the first case
  tmux re-enters the enclosing visit, which can recurse without end when
  a client moves back and forth between two sessions. In the other two
  tmux sets a client's session to a closed session.
  A pane move whose destination session the sweep closes answers `outside`
  with `unattached sweep closed destination`: `break-pane` then reads the
  closed session's window list, and `join-pane` and `move-pane` fire a
  layout change on the destination window after its last reference went
  with the session. `move-window` reads neither after the unlink and is
  modelled (`disposition-unattached/swept-destination`).
  A window kill skips a host that an earlier host's sweep closed
  (`disposition-unattached/swept-host`).
  The model's sweep walks the ids present when it starts, once each in name
  order, and skips closed ones. It does not represent the tree, so it agrees
  with tmux's walk when each session the stale links lead back to is still
  not eligible and no later session is skipped. With `main` attached,
  `solo` and `spare` unattached and `twin` grouped with `spare`, a
  command-line `set-option -g destroy-unattached keep-group` makes tmux
  close `solo` and `twin` and keep `spare`, where a name-order walk closes
  `solo` and `spare`. The scans of attachment, switching, detachment and
  client loss answer `outside` there (see the client commands above), and
  so does a scan inside a disposition visit: each close in a visit's scan
  (`Events.groupsSweep`) checks the sessions present just before that
  session leaves the tree, after its own inner disposition, and marks the
  step when the closed session has an earlier session present and the
  session right after it is one the scan closes next
  (`Events.walkSkipped`). `runWindowDisposition` answers `outside` with
  `unattached sweep walk skips a session` for the marker, after the
  reentry, renumber and saved-next markers. The visit's own session is
  still in the tree during its scans, so it counts as a neighbour. Upstream
  reaches the scan from `server_destroy_session` through
  `server_client_set_session`, with or without a destination, for
  `kill-window`, `unlink-window`, `move-window`, `kill-pane`, `break-pane`,
  `join-pane` and `move-pane` when they empty the last window of a session
  with clients. With four sessions created in name order the second one
  has two children, and tmux keeps the third one there: with `alpha`
  attached and `bravo` and `charlie` given the option, emptying `zulu`
  closes `bravo` and keeps `charlie` (`disposition-walk/<command>`,
  `excl_unattached_sweep_visit_walk_skip`).
  The check is wider than needed when the closed session has one child,
  since the walk then still reaches the next session: with `main`,
  `other`, `spare` and `zed` created in that order, `spare` has only `zed`
  below it and tmux closes both inside `other`'s visit, where the model
  answers `outside` (`disposition-walk/nested-move`).
  `disposition-unattached/nested-move` runs the same nested move with the
  closed sessions first in name order, where no earlier session is
  present, and is compared. With three sessions the check is exact; with
  `alpha` attached and `bravo` closed inside `zulu`'s visit, the model is
  compared (`disposition-walk/three`).
  `server_kill_window` (`server-fn.c`) walks the sessions with
  `RB_FOREACH_SAFE`, which saves the session after the current host before
  visiting it. When the host's sweep closes that saved session, tmux
  continues from the closed session's stale tree links. If a later session
  still links the window, which hosts tmux visits next depends on the
  tree's shape, and the model answers `outside` with
  `unattached sweep closed saved next session`. The check is wider than
  needed for both kinds of host: it answers `outside` whenever the saved
  next session was closed and a later session links the window, even where
  the stale links would still reach that later session. For an ungrouped
  host the saved next session is the one right after it in name order. For
  a grouped host the model does not keep which member the walk reached, so
  any session its members' sweeps close counts, another member included,
  when a later session outside the group links the window
  (`excl_unattached_sweep_saved_next_grouped`). The walk runs for
  `kill-window`, `kill-pane` on a window's last pane, and `join-pane` and
  `move-pane` when they empty the source window. The corpus does not run
  this case, since tmux then reads a closed session. When no later session
  links the window, the stale links can only reach sessions that no longer
  link it, and the model's step stands
  (`disposition-unattached/exit-turn-sweep`).
  In `disposition-unattached/pending-detach`, one control command list
  detaches the client on `spare`, enables that session's sweep option, and
  kills another session's last window. The ensuing recount excludes the
  detaching client. tmux closes `spare` within the command list and sends
  its window-close notice. On the matching model state, `pendingSweepDetach_steps`
  gives the same result for all seven commands: `main` alone remains with two
  counted clients, the departing client awaits exit, and the mover's
  `client-session-changed` is followed at once by `spare`'s close and the
  close of its window.
  The `kill-session` trace captures clients in visit order. A control client
  awaiting exit can receive an earlier client’s session-change notification.
- `familyNeedsDisposition_eq_lostClientSession` characterizes session loss
  in the structural family step when the ungrouped last-pane fast path applies.
  `closeSwept_blocks` gives the sweep's marker for a reached session that a
  client still names after the sweep ran that session's inner disposition,
  or after the visit re-entered its own frame. `groupsSweep` supplies the
  `unattached sweep reentry` hook as its marker, which `runWindowDisposition`
  turns into `outside`; the trace rules supply no marker. Its close adds the
  `unattached sweep walk skips a session` hook when `Events.walkSkipped`
  holds, and the state it returns is `destroyMember`'s, so every visit
  theorem keeps its statement; `closeSwept_filters_moves` covers the new
  hook.
  `windowSessionDispose` adds the `unattached sweep closed saved next session`
  hook when `Groups.savedNextClosed` holds for a disposition inside a window
  kill's walk, and `runWindowDisposition` turns that into `outside` too.
  `windowDispositionStep_preserves` proves that the raw grouped operations
  preserve server and group invariants with the client callback installed.
  `publishDisposition_unchecked_clientsWF` proves live last-session references
  and exact attachment counts for published steps. `windowDisposition_preserves`
  combines those results for both publication modes. Both identify the
  published state with the raw state when the raw state satisfies `ClientsWF`.
- `Clients.run_wellFormed` assumes a well-formed server and a
  returned client step. It proves preservation from the proof carried
  by the client change. `run_clientsWF` adds the input client
  invariant of live last-session references and exact counts, and
  preserves it. `runClients_wellFormed` lifts server preservation
  to full `ValidOutcome` for the interpreter wrapper, assuming a
  well-formed full input.
- `run_new_session_attach_dispatch` gives the exact client-run result for
  `new-session`. It covers read-only rejection, attachment to an existing
  session and the client runner's `new-session creation` result when there
  is no attachment target.
- `sweepUnattached_succeeds` proves the unchecked scan always returns a
  result. `sweepUnattached_keeps_invariants` preserves the server and client
  invariants. `unattachedTurns` records the state before each ID in scan
  order, including skipped turns. It advances the state with the existing
  session-removal transition at each eligible turn. With the indexed
  roster aligned to the starting clients, `sweepUnattached_visits` gives
  the exact visit list by filtering those turns. `sweepUnattached_visit_iff`
  says a session is visited in that turn's state exactly when it is still
  present and `destroysUnattached` holds there. The equation fixes the
  order and multiplicity of visits even for a scan with repeated IDs.
  `sweepUnattached_disposition` also gives the surviving session IDs, and
  replaying the client actions gives the final client list, event names
  and exit output.
- On a successful settlement of a well-formed edit,
  `settle_shrinks_registry` says that the session registry is strictly
  smaller exactly when `autoDestroy` finds an eligible session.
  `settle_frame` gives the complementary equivalence for preservation of
  both the edited session list and client list. Resizing preserves both
  lists. With `ClientsWF`, `settle_disposition` filters the ordered registry
  of IDs, names, creation times and counts by the exact visit list, and
  gives the final clients and exit output by replaying those visits.
  An eligible session has zero counted attachments. Its uncounted clients
  can move or close while the surviving attachment counts stay fixed.
- `settlement_plan` characterizes readiness by automatic destruction being
  off and a successful resize plan. With automatic destruction off,
  `settle_ok_iff` gives success exactly when resizing is deferred or a
  resize plan succeeds.
- `SwitchFlags` requires a `switch-client` command with no `-c` or `-T`
  value and without `-p`, `-r` or `-E`. On a well-formed successful run
  with exact input counts, `switch_run_effect` gives the client edit,
  counts the edited client list for each surviving registry entry, and
  gives the final client list by replaying the removal visits.
  `switch_next_once` selects the next destination modulo the initial
  session order before applying that sweep. `switch_next_iterates` and
  `switch_next_wraps` assume a sort other than activity and no automatic
  session removal during the rounds. They give the initial index plus
  the number of rounds modulo the list length, and the original session
  after a full cycle.
- `switch_then_last` assumes both invariants and the `SwitchFlags`
  shape for a direct switch and a last-session switch with natural
  sorting and no `-n`. The same registered control caller begins
  attached to one of two distinct live sessions, the first target
  resolves to the other, and target resolution for the return
  succeeds in the intermediate state. It requires both edits to
  settle with automatic destruction off and resizing successful.
  Both runs succeed, the client returns to the original session
  with the other as its last session, and the two attached counts
  return to their original values.
- `attach_from_control_is_switch` assumes the same attached control
  caller for both commands, a distinct live destination, no nested
  session check failure, both resolutions yielding the same target
  at that destination and successful settlement of the switch edit.
  The attach omits directory, client flags, read-only, environment
  suppression and detach flags. The switch has `SwitchFlags`, no
  next or last flag, and natural order. Both runs succeed with equal
  states.
- `detach_counts` assumes both invariants, a `detach-client` command,
  successful client lookup and source resolution, permission under the
  read-only check, a present source when `-s` is used, no `-E`, and no
  selected terminal victim when `-P` is used. The
  selected victims leave out clients already marked to exit
  (`detachSelects_exiting`). On success it gives the
  surviving registry with the counts decremented by the selected
  victims' counted attachments. The removal visits determine the final
  client list and any additional exit lines for the issuer. When window
  sizes are deferred, as in the queue, the command runs no removal visit:
  the clients it detaches leave at settlement, where the loss sweep runs.
- In the two-session fixture, enable `destroy-unattached` on `name`
  while Ada is its sole counted attachment and Bea is on `peer`.
  Either `switch-client -t peer` or `detach-client` from Ada removes
  `name` in one command, leaving `peer` with two or one attachments
  respectively. With `detach-on-destroy` on and a suspended client on
  `name` before Ada in the client list, one `switch-client -n` from Ada
  also closes that client, so Ada moves from index 1 to index 0.
- `list_clients_readonly` assumes a returned `list-clients` step
  and gives the original server state. `list_commands_table` and
  `list_commands_named` assume a `list-commands` request without
  an `-F` value and a caller that passes the read-only check.
  With no positionals the reply is every parser row's name, alias
  if present and usage in table order. With one name, it is the
  matched usage line or the lookup error with no lines. Both keep
  the state.

[Witness.lean](../Tmuxspec/Server/Witness.lean) defines a concrete two-session
server scene with split and shared windows, an attached control client, a
marked pane, options, hooks, environment bindings and interpreter requests, and
[WitnessThm.lean](../Tmuxspec/Server/WitnessThm.lean) proves that the headline
server theorems' hypotheses hold on it (including `QueueStateOK`, client
disconnect cleanup, control-client `runText_single` guards on `queueParams`,
cyclic `wait_for_signal_order` execution, and `drain_terminates` /
`hooks_terminate` with a nonempty hook set), derives concrete post-step facts,
and exhibits same-scene violations where a hypothesis fails.

## What is not proved

- A last review of the statements, made after the interpreter's theorems
  were written, found these limits, which stand:
  The reachability relation follows the checked reference. The actual
  executable inherits its reachability invariant through
  `step_without_proved_checks`. `runFamily_swapWindow_without_check` proves
  the family check redundant from `FullInvariant`. From the same input
  invariant, `runFamily_linkWindow_rejected_iff_renumberCollision` and
  `runFamily_moveWindow_explicit_renumber_rejected_iff` characterize
  rejection in the family route. It occurs exactly when renumbering maps
  two history indices to the same new winlink. The input predicate for
  `link-window` checks the source session after successful linking and
  selection, before automatic renumbering. For `move-window -r` it checks
  the resolved target session directly. The grouped route rejects earlier
  at the grouped session check. The ungrouped route rejects at family
  publication.
  `linkWindow_implicit_source_family_counterexample` gives a reachable
  ungrouped witness. The input has one window linked at indices 0 and 1,
  current index 1 and history `[0]`. Selecting the new link adds index 1.
  Renumbering looks up both history entries by window ID and the raw
  result has history `[0, 0]`.
  [Link proofs](../Tmuxspec/Server/ExecLinkFamilyThm.lean)
  `dispatch_ne_rejected_publication` rules out the final rejection from
  `FullInvariant`. Unchecked disposition publication agrees with checked
  publication under `Server.WellFormed` and `GroupsOK`. The theorem
  asserting preservation of `FullInvariant` and `ClientsWF` uses both
  on input.
  A coverage witness is a scene in which the command is routed to its
  handler and a step comes back, which may be the command's own error;
  the scenes use a small catalog and a fixture builder; `coverage_table_sound`
  proves non-vacuity for all 77 supported rows (including the four queue-only
  rows) and reachable `outside` witnesses for all listed `.partly` exclusions.
  `coverage_modelled_total` covers all eleven rows marked `modelled`.
  For presets and spread, `PaneStepSafe` assumes step safety conditional
  on successful layout execution. The JSON acceptance equivalence covers
  the tiled step on input trees with well-formed geometry.
- There is no equivalence proof with the C server. The interpreter
  invariant alone gives no geometry validity or attached-count result
  for every reachable state. Target validity uses the extra projection
  hypotheses, and ruling out a fatal resolution still allows an ordinary
  lookup failure. An arbitrary input can return outside.
- Pane preservation is for the `Panes.run` command paths under the
  hypotheses above. It leaves grouped inputs, counts at or above the
  32-bit bound outside the full preservation
  result. The geometry theorem concerns surviving windows with initially
  valid roots and requires its separate layout safety condition. The
  raw JSON layout application is outside the pane theorem.
- Grouped session creation supports `new-session -t` and can reproduce
  a desynchronized group on a name collision. Pane titles from the
  process are outside the supported server state and command paths.
  The model takes observations in place of
  real PTY I/O, process transitions, terminal and clipboard state,
  people at clients, and wall-clock and asynchronous inputs.
  There is no general result about recovery past the dangling
  current link or duplicate history in the session exceptions. The
  memos also leave continuation after an empty-session spawn failure
  or an invalidated group link to the upstream object lifetime and
  allocator behaviour.
- Queue preservation covers scheduled steps and drains in both phases
  under `QueueSafe`. The startup result allows the recorded depth to
  exceed live source work by a surplus. In
  `case_startup_recursive_source_loses_exact_depth`, the surplus reaches
  50. Arbitrary delegates can insert duplicate item IDs, and the
  preservation theorem covers queue structure within the drain. It
  excludes client compaction and any liveness guarantee.
  The executable reports a tagged rejection. The input equivalences
  cover the prepared invocation selected by a queue step. A condition for
  the final reply of an arbitrary request would also have to account for
  subsequent steps and settling.
  The generic live termination theorem still requires a decreasing
  rank. The mixed startup theorem derives that decrease from a
  well-formed reference queue, an acyclic hook graph, source and hook
  bodies, and agreement on the selected observations. Its scope excludes
  termination with arbitrary non-source jobs and reply rerouting for
  global hooks.
  The source-only startup theorem requires the source body condition only
  for the selected file and parser context when the job can enqueue the
  parsed commands. Termination from executable well-formedness alone
  remains open. A tmux item is dispatched at most once. It can be
  pruned by an earlier error in its nonzero group or discarded with
  its queue before dispatch. It can remain pending behind a wait
  that never resumes or an unending chain of insertions. Repeated
  hook commands in such a chain have newly allocated item IDs.
  Cyclic hooks can exhaust any model fuel bound, and arbitrary
  dynamic string-parsed branches still lack a general liveness result.
  The scan-order theorem uses locally completing tails. A delegate
  contract proves this for single-line non-control commands with
  after-hooks off. The separate trace with an after-hook checks its
  insertion and firing after the follow-up.
  Any caller can unlock a held `wait-for` channel. It releases the lock
  when there are no lockers and otherwise resumes the first locker with
  the lock still held. Disconnect removes that client's queued waits
  and lock requests in order, preserving the order of the other waiters.
  A held lock persists, including when its queue becomes empty. A later
  unlock from any caller can release it.
- Events are computed from the state before and after the command.
  The command models return event names and the observer reconstructs
  the occurrence snapshots. The event proofs
  concern the reconstructed traces and their rendering, with
  observation and hook conditions where stated. They leave out
  general event-hook execution, live pane output interleaving,
  terminal effects and external event timing.

## Comparison with tmux 3.8

`compat/servertest.py` drives real tmux through a command-line client and
a control-mode client. It sends the same commands to `tmuxspec-server`
and compares each step's output,
error text and success. After each changing step it uses listing
commands with explicit formats on both sides for a byte-for-byte
comparison of the session, window and pane dump.

The first comparison ran 100 random sequences and 196 corpus sequences,
with 2,467 steps compared. It found twelve distinct differences. Ten
model results were corrected. Two renumbering inputs can corrupt tmux's
last-window stack and are rejected by the model.

| Difference | Disposition | Result in the joined tree |
| --- | --- | --- |
| List format kind | Fixed | Session and window listings report their own format kind. The old result reported the pane kind for both. |
| Command-line `new-session` environment | Fixed | Creation applies `update-environment` even for a command-line invocation with no registered client. |
| Client attachment activity | Fixed | Registering an attached client updates the destination session's activity. |
| Hook counts and events | Fixed | Requests for hook fire counts or times and attempts to set unsupported hook events answer `outside`. |
| Option target window | Fixed | Option commands read the window id from the resolved session link. The old result used a stale window from the target. |
| Quiet command-line `move-window -r` | Fixed | A missing target on the quiet command-line path produces no error line. |
| `automatic-rename on` | Fixed | A rename whose format needs the pane's running program answers `outside`. |
| `break-pane` link wrap | Fixed | When the current link is removed and no history entry survives, selection uses the previous link, wrapping to the last link. The old result wrapped to the wrong link. |
| Missing `display-message -p` target | Fixed | A missing pane target leaves the format's target fields empty. The old result used the control client's session. |
| `list-panes` `#{line}` | Fixed | The listing binds `#{line}` to the window's pane count. |
| `swap-pane` across windows with a mark | Fixed | Tmux moves the marked pane and keeps the stale mark at its old window. The model keeps it as a hidden `displacedMark` and the swap answers like tmux. |
| `move-window -r` with two history links to one window | Invariant rejection | Tmux renumbering looks up the first new winlink for each old history entry's window and can insert the same winlink twice. This is recorded as [`server.move-window-r-double-link-hang`](../compat/quirks.json). The model rejects the step before publishing the duplicate index. |
| Implicit-source `link-window` with `renumber-windows` on and two history links to one window after linking | Invariant rejection | The model stores history by winlink index. Automatic renumbering after linking invokes the same tmux routine as `move-window -r` and can insert the same winlink twice, as in [`server.move-window-r-double-link-hang`](../compat/quirks.json). The model rejects the step, as shown by `linkWindow_implicit_source_family_counterexample`. |

Final runs, after the fixes. The gate run: 100 random sequences, 1,525 steps compared, 0 mismatched, 96 ended by
an `outside` answer; the 196 corpus sequences, 947 steps compared, 0 mismatched, 38 ended by an
`outside` answer; no step tripped the invariant check and none ended the tmux server. One rule is
left in `compat/server_known.json`: the generator does not swap the marked pane across windows,
the input the interpreter answers `outside` to by design. The `outside` answers of the random run,
by reason: commands not yet modelled 12, an option's run-time effect 12, a format the model
cannot expand 10, hook events and monitors 14, `new-window -e` 6, window alerts 6, where
`kill-window` leaves a client 5, window names outside printable ASCII 5, `resize-window` against
a client's size 5, and smaller groups for floating panes, `new-session -c` and zoom.

A wider run on the same build used seeds 2 to 40, 100 sequences each: 58,480 more steps compared.
Seeds 2 to 6 (7,478 steps) had no mismatch. Seeds 7 to 40 (51,002 steps) had one, in seed 39.
Running seed 39 again compared 1,440 steps with no mismatch. The wide run kept only its totals, so
the cause is unknown; that it did not recur suggests timing, on the tmux side or in the harness.
In all, 60,952 steps have been compared on the final build, with that one unexplained difference.

A second reading of the source found 73 candidate differences.
Replay on tmux and the model confirmed 64. The confirmed differences
were fixed across the model. The interpreter now supplies the observations
and queue transitions they need. `compat/varstest.py` compares every built-in name
the model defines at each session, window and pane target in four server
states. It uses `display-message` directly and with the session, window
and pane loops. The run made 11,328 comparisons over 95 names, with 0
mismatches and 72 answers outside. [docs/audit.md](audit.md)

Both invariant failures have replay entries among the 15 server quirks.
[compat/quirks.json](../compat/quirks.json)

### Maintenance comparison

The wide seed 1 run compared 4,824 steps with zero mismatches. The standard wide
generator uses the original pane-lifecycle mix. The default surface samples the
maintenance commands.

### Recorded server replays

The corpus includes `compat/server_cases/move-floating-refit.txt`.
The `resize-layout/select-direction-saves-overlay-move` case compares the
saved and visible layouts after moving a zoom overlay and selecting left.
The notification fixtures exercise directional swap, pane break with a
resize hook, and switching to a zoomed window from another session.
Run them with the same output, state and notice comparisons as the random
surface.

```bash
python3 compat/servertest.py --replay compat/server_notification_replays.json --jobs 1 --out /tmp/tmuxspec-gate
```

`--replay FILE [--index N]` accepts JSON and JSON.gz with sequence indices
as keys. Each entry supplies `spec.recorded.prefix`, `setup`, and
`clients`. Replay uses the setup and client names embedded in the recorded
prefix when present. It substitutes the fresh scratch directory and
control-client names and requires each recorded step to be compared.
