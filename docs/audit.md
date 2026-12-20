# A second reading of the source

The harnesses compare the model with tmux on the inputs their generators reach. They cannot
show a misreading on a path those inputs miss, and three areas are barely exercised by them: lists
of commands and the queue's own commands, control-mode notifications, and the format variables for
clients. On 2026-11-29, after the last harness runs, independent readers walked the Lean beside
the C at the pinned commit, one family each in six families, looking only for places where the two differ. They
changed nothing.

What follows is what they reported, as they reported it, with paths shortened. Read it with these
limits in mind:

- The readers inferred every expected output from the source. Each finding was then replayed on
  tmux 3.8 and on the model's executable, and the line beginning `Replayed 2026-11-29:` under it
  says what both really printed. Of the readers' findings, 64 are confirmed differences, 1 is
  refuted, 7 are answered `outside` by the executable, and 2 could not be replayed because they
  need a pane's program to write output. The replays found 3 differences the readers had not
  listed, marked `New:`. Some findings appear twice in a section, once in the reader's final list
  and once as noted while reading.
- The confirmed findings were then fixed in the model, each in the part it belongs to, and every
  finding was replayed once more: the line beginning `Rechecked 2026-11-29 after the fixes:` says
  what both sides print now. Of the 64 confirmed, 58 agree with tmux, 4 now return `outside`, and
  2 have raw output differences. The executable prints `0` for guard timestamps, which the server
  harness normalizes away. The rows of one window loop still appear in a different order. The fixes
  are in the commit that follows this document's first version.
- A finding about a command the interpreter answers `outside` to concerns the part's own model
  and not what the executable returns.
- A reader's silence about a command is not a clean bill unless the last line of its section says
  the command was walked.


## Sessions and windows

Read: `Sessions.lean`, `SessionsCore.lean`, `SessionsSpawn.lean` against `session.c`, `window.c`, `server-fn.c` and the commands' own files. The first reading was cut short by the provider after the seven findings listed first; a second reader then walked every command.

- `next-window -a` and `previous-window -a` always error in `Tmuxspec/Server/Sessions.lean:47`. The pinned C searches winlinks for alert flags and selects a matching window in `session.c:392` and `session.c:423`.
  Replayed 2026-11-29: outside — with `setw -g monitor-activity on; neww -d -t 0: sh -c 'sleep 0.2; printf x; sleep 30'`, tmux `next-window -a -t 0` and `previous-window -a -t 0` both exit `0` selecting window `1` (without alert: `no next window` / `no previous window`), model answers `outside window alerts`.
  Rechecked 2026-11-29 after the fixes: **outside** — model still declines with `outside window alerts` (tmux selects window `1` with alert, errors `no next window` / `no previous window` without).
- `list-windows -O activity` sorts by window activity in `sort.c:277`. `Tmuxspec/Server/Sessions.lean:306` falls back to name order, so selecting an older window can leave the two implementations listing the same windows in opposite orders.
  Replayed 2026-11-29: confirmed — `rename-window -t 0:0 b; new-window -t 0: -n a cat -; select-window -t 0:0; list-windows -t 0 -O activity -F '#{window_name}'` -> tmux `b`, `a`; model `ok 2` `a`, `b`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `b`, `a`.
- Both list commands substitute the literal `#{line}` in `Tmuxspec/Server/Sessions.lean:327`. The C registers `line` as a format variable in `cmd-list-windows.c:97` and `cmd-list-sessions.c:79`, so conditionals such as `#{?line,Y,N}` expand differently.
  Replayed 2026-11-29: confirmed — with 2 sessions and 2 windows in `0`, `list-sessions -F '#{line}:#{?line,Y,N}'` -> tmux `0:N`, `1:Y`; model `ok 2` `0:N`, `1:N`; `list-windows -t 0 -F '#{line}:#{?line,Y,N}'` -> tmux `2:Y`, `2:Y`; model `ok 2` `2:N`, `2:N`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `0:N`, `1:Y` for `list-sessions` and `2:Y`, `2:Y` for `list-windows`.
- The integrated dispatcher returns `outside` for alert navigation at `Tmuxspec/Server/Exec.lean:26`. The unconditional error applies only to the direct session model.
  Replayed 2026-11-29: outside — `next-window -a -t 0` and `previous-window -a -t 0` select `1` (exit `0`) in tmux when alerted and return `outside window alerts` in `tmuxspec-server` (confirming the note).
  Rechecked 2026-11-29 after the fixes: **outside** — model still declines with `outside window alerts`.
- `new-window -n` expands the name in session scope in `cmd-new-window.c:85`, while `Tmuxspec/Server/SessionsSpawn.lean:220` supplies pane scope. `new-session -P` also supplies pane scope where the C supplies window scope. The `*_format` variables expose both differences.
  Replayed 2026-11-29: confirmed — `new-window -d -t 0: -n 's#{session_format}w#{window_format}p#{pane_format}' -P -F '#{window_name}' cat -` -> tmux `s1w0p0`; model `ok 1` `s0w0p1`; `new-session -d -s s2 -x 80 -y 24 -P -F 's#{session_format}w#{window_format}p#{pane_format}' cat -` -> tmux `s0w1p0`; model `ok 1` `s0w0p1`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `s1w0p0` for `new-window -n` and `s0w1p0` for `new-session -P`.
- `kill-window -a -f` evaluates filters in window scope in `cmd-kill-window.c:149`, while `Tmuxspec/Server/Sessions.lean:110` supplies pane scope. A `#{window_format}` filter therefore leaves windows alive in the model that tmux kills.
  Replayed 2026-11-29: confirmed — `new-window -d -t 0: -n w1 cat -; kill-window -a -t 0:0 -f '#{window_format}'; list-windows -t 0 -F '#{window_index}'` -> tmux `0`; model `ok 2` `0`, `1`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `0`.
- `swap-window` can restore a temporarily invalid mark when the same two links are swapped back. The C retains the raw destination mark in `cmd-swap-window.c:75`. `Tmuxspec/Server/Sessions.lean:257` clears it on the first swap.
  Replayed 2026-11-29: confirmed — `new-window -d -t 0: -n w1 cat -; select-pane -m -t 0:1; swap-window -s 0:0 -t 0:1; swap-window -s 0:0 -t 0:1; display-message -p '#{pane_marked_set}'` -> tmux `1`; model `ok 1` `0`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `0` after the first swap and `1` after the second.

A second reader then walked the whole family and reported these, which are new:

1. `new-session`/`new-window` (no `-c`) [certain]: `cmd-new-session.c:180`, `spawn.c:302`, `server-client.c:3082-3097` use caller cwd/`$HOME`. `Tmuxspec/Server/SessionsSpawn.lean:98,159` hardcodes `"/"` (no `outside`). From `/tmp`: `list-sessions -F '#{session_path}'` -> tmux: `/tmp`; model: `/`.
   Replayed 2026-11-29: confirmed — from `/tmp`, `list-sessions -F '#{session_path}'` -> tmux `/tmp`, model `ok 1` `/`; `new-window -d -P -F '#{pane_start_path}' cat -` -> tmux `/tmp`, model `ok 1` `/`.
   Rechecked 2026-11-29 after the fixes: **agrees** — with `caller - /tmp <home>`, both print `/tmp` for both `#{session_path}` and `new-window` `#{pane_start_path}`.

2. `new-window` [certain]: `cmd-new-window.c:138,161`, `spawn.c:192`, `resize.c:284-340` size from attached client. `Tmuxspec/Server/SessionsSpawn.lean:38-40,99` uses `default-size` (`80x24`), no `outside`. Control attach, `refresh-client -C 120x40`, `new-window -d -P -F '#{window_width}x#{window_height}'` -> tmux: `120x40`; model: `80x24`.
   Replayed 2026-11-29: confirmed — control attach (`-f no-output`), `refresh-client -C 120x40`, `new-window -d -P -F '#{window_width}x#{window_height}' cat -` -> tmux `120x40`; model `ok 1` `80x24`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `120x40`.

3. `link`/`move`/`swap`/`unlink`/`kill`/`select`/`next`/`previous`/`last-window`, `new-window -S` [certain]: `cmd-move-window.c:119`, `cmd-swap-window.c:93`, `cmd-kill-window.c:81`, `server-fn.c:261`, `cmd-select-window.c:147`, `cmd-new-window.c:125` run `recalculate_sizes()`. `Tmuxspec/Server/Sessions.lean:35-64,117-265` skip resize/`outside`. `new-session -d`; control attach `1`, `refresh-client -C 120x40`; `link-window -s 0:0 -t 1:1`; `list-windows -t 1 -F '#{window_width}'` -> tmux: `120,120`; model: `120,80`.
   Replayed 2026-11-29: confirmed — `list-windows -t 1 -F '#{window_width}'` -> tmux `120`, `120`; model `ok 2` `120`, `80`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `120`, `120`.

4. `new-window -P`, `rename-session`/`rename-window` (and clientless `new-session`, `list-sessions`/`list-windows`) [certain]: `cmd-queue.c:597,615`, `cmd-new-window.c:175`, `cmd-rename-session.c:56`, `cmd-rename-window.c:53` expand with `tc` (attached client). `Tmuxspec/Server/SessionsSpawn.lean:171,243`, `Tmuxspec/Server/Sessions.lean:17,31,339` use `inv.client`. Attach; unattached `new-window -d -P -F '#{client_session}'` -> tmux: `0`; model: `""`.
   Replayed 2026-11-29: confirmed — unattached `new-window -d -P -F '#{client_session}' cat -` -> tmux `0`, model `ok 1` `""`; `rename-window -t 0:0 'x#{client_session}'` -> tmux `x0`, model `x`; `rename-session -t 0 's#{client_session}'` -> tmux `s0`, model `s` (`list-sessions`/`list-windows`/`new-session -dP` gave `""` on both for `#{client_session}`).
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `0`, `x0`, `s0` (and `0/80` for `#{client_control_mode}/#{client_width}` on `list-sessions`/`list-windows`/`new-session -dP`).

5. `new-session`/`new-window` (no `-n`, UTF-8 argv) [certain]: `names.c:142-174`, `tmux.c:303-317` keep valid UTF-8. `Tmuxspec/Server/SessionsSpawn.lean:79` checks ASCII `printable`, yielding `""` (no `outside`). `new-window -d -P -F '#{window_name}' 'aéx'` -> tmux: `aéx`; model: `""`.
   Replayed 2026-11-29: confirmed — `new-window -d -P -F '#{window_name}' 'aéx'` and `new-session -d -s 1 -x 80 -y 24 -P -F '#{window_name}' 'aéx'` -> tmux `aéx`; model `ok 1` `""`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `aéx` for both `new-window` and `new-session`.

6. `kill-session -a -f` [certain]: `cmd-kill-session.c:114-115`, `format.c:7011` set session scope (`#{session_format}=1`). `Tmuxspec/Server/Sessions.lean:88` passes `{}`, `fromCurrent` (pane scope, `0`). `new-session -d`; `kill-session -a -t 0 -f '#{session_format}'`; `list-sessions -F '#{session_name}'` -> tmux: `0`; model: `0,1`.
   Replayed 2026-11-29: confirmed — `list-sessions -F '#{session_name}'` -> tmux `0`; model `ok 2` `0`, `1` (dispatched via `Clients.lean:562`, same pane-scope bug).
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `0`.

7. `new-session -d -x -`/`-y -` [certain]: `cmd-new-session.c:218-238`, `cmd-queue.c:597` read `c->tty.sx`/`sy`. `Tmuxspec/Server/SessionsSpawn.lean:11` returns `80`/`24` (no `outside`). Control attach, `refresh-client -C 120x40`; `new-session -d -s s2 -x - -y - -P -F '#{window_width}x#{window_height}'` -> tmux: `120x40`; model: `80x24`.
   Replayed 2026-11-29: outside — from control client, tmux prints `120x40` and model answers `outside new-session client dimensions` (`Exec.lean:23`, missed by reader); from unattached CLI both print `80x24`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `120x40` from the control client and `80x24` from unattached CLI.

8. `link-window`/`move-window` (cross-session mark) [certain]: `server-fn.c:335-336`, `cmd-find.c:684-705` update only `marked_pane.wl`, so linking back revalidates it. `Tmuxspec/Server/Sessions.lean:162-167,215` clears mark if `src!=dst`. `new-session -d`; `select-pane -m -t 0:0`; `link-window -s 0:0 -t 1:1`; `link-window -s 1:1 -t 0:2`; `display-message -p '#{pane_marked_set}'` -> tmux: `1`; model: `0`.
   Replayed 2026-11-29: confirmed — `display-message -p '#{pane_marked_set}'` -> tmux `1`; model `ok 1` `0`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `1`.

9. `new-session -d -t @` [certain]: `cmd-find.c:1014-1020,1249`, `cmd-new-session.c:97` emit `no current client` under `CANFAIL` plus body error. `Tmuxspec/Server/SessionsCore.lean:45-46` drops error on `canFail`. `new-session -d -t @ -n x` -> tmux: both errors; model: `command or window name given with target` only.
   Replayed 2026-11-29: confirmed — tmux exits `1` with stderr `no current client` and `command or window name given with target`; model returns `error 0` `no current client` only (drops the second error in `queueReply`, not the first as reader predicted).
   Rechecked 2026-11-29 after the fixes: **agrees** — both error with `no current client` followed by `command or window name given with target`.

10. `kill-session` (>=4 windows) [certain]: `session.c:220-224` unlinks `RB_ROOT` (`1,2,3,0` for `0..3`). `Tmuxspec/Server/SessionsCore.lean:192-195,202` only reorders 3 links, else `0..n`. `new-session -d`; `new-window -d -t 1` (x2); `link-window -d -s 0:0 -t 1:3`; `kill-session -t 1` -> tmux unlinks `1,2,3,0` (3rd has no `window-closed`); model: `0,1,2,3` (4th).
    Replayed 2026-11-29: confirmed — fixed reader's `-t 1` to `-t 1:` (plain `-t 1` targets window index 1 and fails on the 2nd call) and attached control client on `$0` (`notes on`): tmux emits `%sessions-changed`, `%unlinked-window-close @2`, `%unlinked-window-close @3`, `%window-close @0`, `%unlinked-window-close @1`; model returns `ok 0` with `%begin`/`%end` only (`EventsSessions.lean:35-39` returns `none` for link counts other than 0, 1, 3).
    Rechecked 2026-11-29 after the fixes: **agrees** — both emit `%sessions-changed`, `%unlinked-window-close @2`, `%unlinked-window-close @3`, `%window-close @0`, `%unlinked-window-close @1`.

New: `kill-session` on a session with 2 windows also drops all control-mode notifications in the model (`EventsSessions.lean:35-39` omits the 2-link arm). Replayed 2026-11-29: confirmed — `new-session -d -s 1 -x 80 -y 24 cat -; new-window -d -t 1: cat -`; control attach `$0` (`notes on`); `kill-session -t 1` -> tmux `%sessions-changed`, `%unlinked-window-close @1`, `%unlinked-window-close @2`; model `ok 0` with `%begin`/`%end` only.
  Rechecked 2026-11-29 after the fixes: **agrees** — both emit `%sessions-changed`, `%unlinked-window-close @1`, `%unlinked-window-close @2`.

Walked completely with no new findings: `has-session`.

## Panes

Read: `Panes.lean` and the layout operations it calls against `window.c`, `layout.c` and the pane commands' own files.

Outputs are inferred from source. Start each replay with the specified fresh session and prefix each command with `tmux`. Run commands separately unless noted.

- **certain** `split-window -EP`. spawn.c:302 uses the unattached caller’s directory. Tmuxspec/Server/Panes.lean:319 uses the modeled session directory `/`. From `/tmp`, `splitw -EP -F '#{pane_start_path}'` prints `/tmp` in tmux and `/` in Lean.
  Replayed 2026-11-29: confirmed — tmux `/tmp`; model `ok 1` `/`.
  Rechecked 2026-11-29 after the fixes: **agrees** — with `caller - /tmp <home>`, both print `/tmp`.
- **certain** `select-layout -o`. cmd-select-layout.c:98 saves JSON with focus and history for a CLI caller. Tmuxspec/Server/Panes.lean:604 saves classic geometry and line 677 retains current focus on undo. `splitw -E; selectl; selectp -t %0; selectl -o; display -p '#{pane_id}'` prints `%1` in tmux and `%0` in Lean.
  Replayed 2026-11-29: confirmed — tmux `%1`; model `ok 1` `%0`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `%1`.
- **certain** `break-pane -P` without `-n`. names.c:147 strips quotes and the `exec ` prefix. Tmuxspec/Server/Panes.lean:733 takes the first word verbatim. `set default-command 'exec sleep 60'; splitw -E; breakp -P -F '#{window_name}'` prints `sleep` in tmux and `"exec` in Lean.
  Replayed 2026-11-29: confirmed — tmux `sleep`; model `ok 1` `"exec`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `sleep`.
- **certain** `select-layout -E`, `next-layout`, `previous-layout`. layout.c:1569 reserves the bottom status row before balancing. Tmuxspec/Layout/Spread.lean:44 divides the full height. `setw pane-border-status bottom; splitw -E; selectl -E; lsp -F '#{pane_height}'` prints `11,11` in tmux and `12,10` in Lean, one value per line. For cycling, replace `selectl -E` with `selectl even-horizontal; nextl` or `selectl main-horizontal; prevl`.
  Replayed 2026-11-29: confirmed — all three (`selectl -E`, `nextl`, `prevl`) give tmux `11`, `11`; model `ok 2` `12`, `10`.
  Rechecked 2026-11-29 after the fixes: **agrees** — all three (`selectl -E`, `nextl`, `prevl`) print `11`, `11` on both.
- **certain** `resize-window -y`. layout.c:536 reserves a status row in the shrink minimum. Tmuxspec/Layout/Adjust.lean:9 permits a one-row cell. `setw pane-border-status bottom; resizew -y1; display -p '#{window_height}'` prints `2` in tmux and `1` in Lean.
  Replayed 2026-11-29: confirmed — tmux `2`; model `ok 1` `1`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `2`.
- **certain** `resize-pane -y`. layout.c:536 keeps two rows in the top cell. Tmuxspec/Layout/Ops.lean:113 uses the one-row minimum from Adjust.lean:9. `setw pane-border-status top; splitw -E; resizep -t %0 -y0; display -pt %1 '#{pane_top}'` prints `3` in tmux and `2` in Lean.
  Replayed 2026-11-29: confirmed — tmux `3`; model `ok 1` `2`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `3`.
- **certain** `kill-pane` after a constrained manual resize. server-fn.c:229 removes the pane without resizing the window. Tmuxspec/Server/Panes.lean:342 reapplies the manual request. `splitw -hE; resizew -x1`, then queue `killp; display -p '#{window_width}'` in one invocation. tmux prints `3`, Lean `1`.
  Replayed 2026-11-29: confirmed — chained `kill-pane ; display-message -p '#{window_width}'` -> tmux `3` (next separate query prints `1`); model `ok 1` `1`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `3` in the chain and `1` on the next query.
- **certain** `kill-pane -t` on a singly paned window with two links. server-fn.c:250 detaches links in succession. Tmuxspec/Server/Panes.lean:120 filters them together before choosing the next window. `neww -Ed -t :1; neww -Ed -t :3; linkw -s :0 -t :2; selectw -t :0; killp -t :0; display -p '#{window_index}'` prints `1` in tmux and `3` in Lean.
  Replayed 2026-11-29: confirmed — tmux `1`; model `ok 1` `3`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `1`.
- **certain** `display-message -p -t @`. cmd-find.c:1019 reports `no current client` and line 1249 lets execution continue. Tmuxspec/Server/Panes.lean:974 stops. `display -pt @ hello` emits the error and prints `hello` in tmux. Lean omits `hello`.
  Replayed 2026-11-29: confirmed — tmux exits `1` with stdout `hello` and stderr `no current client`; model `error 0` `no current client`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `hello` and error `no current client`.
- **certain** `list-panes -F`. cmd-list-panes.c:150 binds `line` as a format key. Tmuxspec/Server/Panes.lean:954 substitutes only bare `#{line}`. `lsp -F '#{n:line}'` prints `1` in tmux and `0` in Lean.
  Replayed 2026-11-29: confirmed — tmux `1`; model `ok 1` `0`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `1`.

Walked without a new discrepancy on covered paths — select-pane, last-pane, swap-pane, rotate-window, join-pane, move-pane.


## Clients and the command queue

Read: `Clients*.lean`, `Queue*.lean` and `ExecQueue.lean` against the client commands, `server-client.c`, `cmd-queue.c`, `cmd-if-shell.c`, `cmd-run-shell.c`, `cmd-source-file.c`, `cmd-wait-for.c` and `cmd-parse.y`.

Source audit of `7f2a35a`. C paths start at ``, Lean paths at `Tmuxspec/Server/`. A and B are control clients. Outputs are inferred from source.

1. **Certain · `refresh-client -C` after `attach -r`.** `control.c:718` queues input without the read-only gate at `server-client.c:2884`. `Clients.lean:632` rejects it. A runs `attach -r`, then `refresh-client -C 90x30`. C succeeds, Lean prints `client is read-only`.
   Replayed 2026-11-29: **confirmed** — tmux `ok` with `%layout-change @0 a49d,90x30,0,0,0 a49d,90x30,0,0,0 *` (window `90x30`, `client_readonly=1`); model `error 0` `client is read-only` (window stays `80x24`).
   Rechecked 2026-11-29 after the fixes: **agrees** — both succeed with `%layout-change @0 a49d,90x30,0,0,0 a49d,90x30,0,0,0 *` and `90x30|1`.
2. **Certain · `refresh-client -C`.** `resize.c:81` and `control-notify.c:80` emit a layout notice. `ExecQueue.lean:56` drops it for client commands. A alone runs `refresh-client -C 90x30` on `@0`. C sends `%layout-change @0 …` after `%end`. Lean sends only the guards.
   Replayed 2026-11-29: **confirmed** — tmux sends `%begin …`, `%end …`, `%layout-change @0 a49d,90x30,0,0,0 a49d,90x30,0,0,0 *`; model `ok 0` with notes `%begin 0 4 1`, `%end 0 4 1` only.
   Rechecked 2026-11-29 after the fixes: **agrees** — both emit `%layout-change @0 a49d,90x30,0,0,0 a49d,90x30,0,0,0 *` after `%end`.
3. **Certain · `switch-client -t`.** `server-client.c:466` and `resize.c:412` defer ordinary resizing. `Clients.lean:200` resizes before the next item. A sized 100x30 runs `switch-client -t s2; display-message -p '#{window_width}'` into an unattached 80x24 session. C prints `80`, Lean `100`.
   Replayed 2026-11-29: **confirmed** — tmux prints `80` in the chain (then emits `%layout-change @1 a87e,100x30,0,0,1 …` and a later query prints `100`); model `ok 1` `100` immediately (and omits `%layout-change`).
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `80` in the chain, then emit `%layout-change @1 a87e,100x30,0,0,1 a87e,100x30,0,0,1 *`, then print `100`.
4. **Certain · `switch-client -t` to the same session.** `server-client.c:475` fires the event unconditionally. `ExecQueue.lean:48` skips unchanged session IDs for switches. A on `s` runs `switch-client -t s`. C sends A `%session-changed $0 s` after `%end`. Lean omits it.
   Replayed 2026-11-29: **confirmed** — tmux sends `%begin …`, `%end …`, `%session-changed $0 s`; model `ok 0` with notes `%begin 0 4 1`, `%end 0 4 1` only.
   Rechecked 2026-11-29 after the fixes: **agrees** — both send `%session-changed $0 s` after `%end`.
5. **Certain · `list-clients -t @`.** `cmd-find.c:1014` leaves the target session null. `cmd-list-clients.c:85` treats null as unfiltered. `Clients.lean:373` still filters. A runs `list-clients -t @ -F '#{client_name}'` with A and B attached. C prints both names, Lean neither.
   Replayed 2026-11-29: **confirmed** — tmux prints both client names (2 lines; `-F '#{client_session}'` gives `s`, `s`); model `ok 0` (no lines).
   Rechecked 2026-11-29 after the fixes: **agrees** — both print both client names (and `s`, `s` for `#{client_session}`).
6. **Certain · Control parse errors.** `control.c:678` writes the diagnostic between guards. `Queue.lean:412` records it in the separate reply. A sends `bogus`. C writes `parse error: unknown command: bogus` inside the guard. Lean emits guards and returns the unprefixed error separately.
   Replayed 2026-11-29: **confirmed** — tmux writes `%begin …`, `parse error: unknown command: bogus`, `%error …`; model `error 0` `unknown command: bogus` with notes `%begin 0 4 1`, `%error 0 4 1` only.
   Rechecked 2026-11-29 after the fixes: **agrees** — both write `parse error: unknown command: bogus` between `%begin` and `%error` in the control transcript.
7. **Certain · `source-file` with `%if`.** `cmd-parse.y:197` expands conditions. `ExecQueue.lean:146` leaves parser expansion as identity. A sources a file whose `%if "#{==:1,2}"` selects between `display-message -p yes` and `display-message -p no`. C prints `no`, Lean `yes`.
   Replayed 2026-11-29: **confirmed** — tmux prints `no`; model `ok 1` `yes`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `no`.
8. **Certain · `source-file -n`.** `cfg.c:228` sends config causes to control clients. `Queue.lean:424` writes them only to an internal stream. A runs `source-file -n /bad` with `bogus` on line 1. C sends `%config-error /bad:1: unknown command: bogus`. The Lean executable omits it.
   Replayed 2026-11-29: **confirmed** — tmux sends `%begin …`, `%end …`, `%config-error <path>:1: unknown command: bogus`; model `ok 0` with notes `%begin 0 4 1`, `%end 0 4 1` only.
   Rechecked 2026-11-29 after the fixes: **agrees** — both emit `%config-error <path>:1: unknown command: bogus` after `%end`.
9. **Certain · `run-shell -C`.** `cmd-run-shell.c:148` expands before the timer using the `command` format from `cmd-queue.c:294`. `QueueCore.lean:422` omits it. A runs `run-shell -C 'display-message -p X#{command}X'`. C prints `Xrun-shellX`, Lean `XX`.
   Replayed 2026-11-29: **confirmed** — tmux prints `Xrun-shellX` (control and CLI); model `ok 1` `XX` (control and CLI).
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `Xrun-shellX` (control and CLI).
10. **Certain · `set-hook` and `list-commands -F`.** `cmd-queue.c:302` merges hook formats. `Clients.lean:414` drops them. A runs `set-hook -g after-list-clients 'list-commands -F X#{hook}X list-clients'; list-clients -F row`. After `row`, C prints `Xafter-list-clientsX`, Lean `XX`.
   Replayed 2026-11-29: **confirmed** — reader's unquoted `X#{hook}X` hits `syntax error` on both sides; corrected to `set-hook -g after-list-clients 'list-commands -F "X#{hook}X" list-clients' ; list-clients -F row`: tmux prints `row`, then `Xafter-list-clientsX`; model `ok 2` `row`, `XX`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `row`, then `Xafter-list-clientsX`.
11. **Certain · `switch-client -T search`.** `cmd-switch-client.c:98` requires a registered table. `Clients.lean:291` assumes `search` exists. On a stock server A gets `table search doesn't exist`. Lean succeeds.
   Replayed 2026-11-29: **confirmed** — tmux errors `table search doesn't exist`; model `ok 0`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both error `table search doesn't exist`.

No differences found in sort comparators, navigation wrap, attach/switch last-session and `-E`, `if-shell -F` truth, group pruning, or named wait/signal/lock/unlock.


Reported while reading, and not all repeated in the list above:

- Control-mode parse errors lose their text in the integrated Lean transcript. C prints `parse error: …` between `%begin` and `%error`, while `Tmuxspec/Server/Queue.lean:412` records an internal reply and emits only the guards.
  Replayed 2026-11-29: **confirmed** (same as #6) — tmux `%begin …`, `parse error: unknown command: bogus`, `%error …`; model `error 0` `unknown command: bogus`, notes `%begin 0 4 1`, `%error 0 4 1`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #6) — both write `parse error: unknown command: bogus` between `%begin` and `%error`.
- A read-only control client can submit `list-commands` and `if-shell -F` over its existing connection. C’s control input path queues the line directly, while the Lean interpreter rejects delegated commands such as `display-message` based on the client’s read-only flag.
  Replayed 2026-11-29: **refuted** — after `attach-session -r`, both tmux and model accept `list-commands list-clients`, `if-shell -F 1 'display-message -p ok'` (`ok`), `display-message -p ok` (`ok`) and `rename-window foo`; `Clients.lean:632` only rejects non-read-only client commands (`refresh-client -C` in #1, `kill-session`: tmux `ok`, model `client is read-only`).
  Rechecked 2026-11-29 after the fixes: **agrees** — both accept all five commands including `kill-session -t s1` (`%sessions-changed`, `%unlinked-window-close @1`).
- `switch-client -T search` succeeds in Lean because `Tmuxspec/Server/Clients.lean:291` hard-codes `search` as a key table. The pinned default bindings create no such table, so C reports `table search doesn't exist`.
  Replayed 2026-11-29: **confirmed** (same as #11) — tmux `table search doesn't exist`; model `ok 0`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #11) — both error `table search doesn't exist`.
- `source-file` and quoted queue commands parse `%if` with different format contexts. `cmd-parse.y:197` expands the condition against tmux state, while `Tmuxspec/Server/ExecQueue.lean:146` leaves the parser’s expander as the identity, so a false format such as `#{==:1,2}` selects the true branch in Lean.
  Replayed 2026-11-29: **confirmed** (same as #7, plus quoted queue commands) — `source-file`, `if-shell -F 1 '%if "#{==:1,2}"…'`, and `run-shell -C '%if "##{==:1,2}"…'` all print `no` in tmux and `yes` in the model.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #7) — `source-file`, `if-shell -F 1`, and `run-shell -C` all print `no` on both.
- Switching to the client’s current session still emits a session-change notification in C. `Tmuxspec/Server/ExecQueue.lean:43` filters same-session switches, so control clients miss that notification.
  Replayed 2026-11-29: **confirmed** (same as #4) — tmux sends `%session-changed $0 s`; model `ok 0` with guards only.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #4) — both send `%session-changed $0 s`.
- `refresh-client -C` can resize the window in both implementations, but only C sends `%layout-change`. The Lean client transcript in `Tmuxspec/Server/ExecQueue.lean:56` drops the layout event.
  Replayed 2026-11-29: **confirmed** (same as #2) — tmux sends `%layout-change @0 a49d,90x30,0,0,0 a49d,90x30,0,0,0 *`; model sends guards only.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #2) — both send `%layout-change @0 a49d,90x30,0,0,0 a49d,90x30,0,0,0 *`.
- A `list-commands -F` or `list-clients -F` command inside an after-hook loses `#{hook}` and the argument formats in Lean. C merges the hook’s queue formats, while `Tmuxspec/Server/Clients.lean:375` and `:414` build fresh format scopes without them.
  Replayed 2026-11-29: **confirmed** (same as #10, plus `list-clients -F`) — with quoted inner `-F "X#{hook}X"`, `after-list-clients`/`list-commands -F` gives tmux `Xafter-list-clientsX` vs model `XX`, and `after-display-message`/`list-clients -F` gives tmux `Xafter-display-messageX` vs model `XX`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #10) — both print `Xafter-list-clientsX` and `Xafter-display-messageX`.
- `run-shell -C` loses the built-in `#{command}` during its initial expansion. C adds the command name at `cmd-queue.c:294`. The Lean expander at `Tmuxspec/Server/QueueCore.lean:422` supplies only explicit and context-local formats.
  Replayed 2026-11-29: **confirmed** (same as #9) — tmux `Xrun-shellX`; model `ok 1` `XX`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #9) — both print `Xrun-shellX`.
- `list-clients -t @` lists all attached clients in C because this special target leaves the session field empty. `Tmuxspec/Server/Clients.lean:373` still applies the filter and returns zero rows.
  Replayed 2026-11-29: **confirmed** (same as #5) — tmux lists both attached clients; model `ok 0`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #5) — both list both attached clients.
- A sourced config’s parse error is absent from the executable’s control transcript. C sends `%config-error …`, while `Tmuxspec/Server/Queue.lean:424` writes it only to an internal stream that the executable does not return.
  Replayed 2026-11-29: **confirmed** (same as #8) — tmux sends `%config-error <path>:1: unknown command: bogus`; model `ok 0` with guards only.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #8) — both send `%config-error <path>:1: unknown command: bogus`.
- New: CLI `source-file -n /bad` and `source-file /bad` (with `bogus` on line 1) print `<path>:1: unknown command: bogus` on stdout on both sides, but tmux exits with status `1` (`cmd-source-file.c:107-110`) while the model returns `ok 1` (`Tmuxspec/Server/Queue.lean:424`).
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `<path>:1: unknown command: bogus` and return error status (`rc=1` / `error 1`).

## Events, the interpreter and client formats

From `Server.WellFormed` and `GroupsOK`, even with desynchronized groups,
`windowDispositionStep_accepts_of_groupsOK` proves the publication
check accepts all seven routed commands. They are `kill-window`,
`unlink-window`, `move-window`, `kill-pane`, `break-pane`, `join-pane`,
and `move-pane`. A pair that still has different links must have differed
before and retained its session IDs, memberships, positions, and ordered
window IDs. The proofs follow group updates and guarded renumbering
through the raw transitions, including tiled and mixed pane layouts.
`renumberGroup_accepts_of_guard` and `renumberGroupFold_accepts_of_guard`
cover the guarded rekeys. The reachable desynchronized bulk kill permits
the same rekeying as tmux (`case_bulk_disposition_rekeys_reachable`).
`windowDispositionStep_publish_without_check` proves both publication
modes agree. With `FullInvariant` and `ClientsWF` on input,
`windowDispositionStep_unchecked_invariants` gives the published
invariants and shows cleanup returns the raw state.
[Rekey proofs](../Tmuxspec/Server/ExecDispositionRekeyThm.lean) ·
[Publication proofs](../Tmuxspec/Server/ExecDispositionPublicationThm.lean)

The outer `validate` cannot reject from `FullInvariant`, and `swap-window`
cannot fail the family check. From `FullInvariant`, the family route for
`link-window` and `move-window -r` rejects exactly when renumbering
inserts one winlink twice into history. The grouped session check reports
`groupedSession` on the grouped route, while family publication reports
`family` on the ungrouped route. The reachable implicit-source link
witness stores history by winlink index and fails after automatic
renumbering maps two history indices to one new winlink. The same
renumbering behavior is recorded as
[`server.move-window-r-double-link-hang`](../compat/quirks.json).
[Link proofs](../Tmuxspec/Server/ExecLinkFamilyThm.lean)

`reachable_clientIdentityWF` proves distinct, clock-bounded client
creation stamps for every reachable state. Raw family, floating-pane and
disposition steps preserve identity, completing the command and event
preservation proof through the live queue. The reachable indexed exit
theorem uses reachability to discharge identity.
[Identity proofs](../Tmuxspec/Server/ExecRawIdentityThm.lean)

Read: `Events*.lean`, `Exec*.lean`, `ClientsFormats.lean` and `FormatsVariables.lean` against `events.c`, `control-notify.c`, `control.c` and `format.c`.

Static audit. A/B are control clients. C paths are relative to ``, Lean paths to `Tmuxspec/Server/`.

1. certain — Guards. `cmd-queue.c:744` uses epoch seconds and counts CLI completion callbacks (`server-client.c:2893`). `QueueCore.lean:294` uses 0 and `Queue.lean:549` omits completion. A types `ls`, CLI runs `ls`, A types `ls` again. A’s guard number advances by 3 in C, 2 in Lean.
   Replayed 2026-11-29: **confirmed** — bare `ls` hits `outside format expansion` on the model; corrected to `ls -F '#{session_name}'`: tmux guards `%begin <epoch> 322 1` then `%begin <epoch> 325 1` (+3); model `%begin 0 4 1` then `%begin 0 6 1` (+2).
   Rechecked 2026-11-29 after the fixes. **Agrees after normalization.** Both guard numbers advance by `+3` (`326` to `329` in tmux and `7` to `10` in the model). Tmux prints epoch seconds and the model executable prints `0`. The harness replaces the timestamp with `*` in `%begin`, `%end` and `%error` and compares command numbers relative to each set of notes. Bare `ls` still returns `outside format expansion`. [Guard normalization](../compat/servertest.py#L998)
2. certain — Resize notice. `cmd-refresh-client.c:103` resizes now and `resize.c:81` fires layout. `ExecQueue.lean:62` drops it. A/B on a, A runs `refresh -C 100x30`. C sends both `%layout-change @0 L L *` (L = `a87d,100x30,0,0,0`). Lean omits it. Guards go to A.
   Replayed 2026-11-29: **confirmed** — tmux sends both A and B `%layout-change @0 a87d,100x30,0,0,0 a87d,100x30,0,0,0 *`; model `ok 0` with notes `%begin 0 4 1`, `%end 0 4 1` to A only.
   Rechecked 2026-11-29 after the fixes: **agrees** — both send A and B `%layout-change @0 a87d,100x30,0,0,0 a87d,100x30,0,0,0 *` (guards to A).
3. certain — Spawn sizing. `spawn.c:192` consults client size, `SessionsSpawn.lean:99` uses default-size. A runs `refresh -C 100x30`, `neww -d`, `display -pt :1 '#{window_width}'`. C 100, Lean 80.
   Replayed 2026-11-29: **confirmed** — using `neww -d cat -`: tmux `100`; model `ok 1` `80`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `100`.
4. certain — Display client. `cmd-display-message.c:122` chooses the target session’s client, `FormatsScope.lean:49` uses the issuer. A on a, B on b. A runs `display -pt b: '#{client_session}'`. C b, Lean a.
   Replayed 2026-11-29: **confirmed** — tmux `b`; model `ok 1` `a`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `b`.
5. certain — Session destruction. `session.c:209,222` fires close/unlink, `EventsSessions.lean:34` skips attached sessions. A on a runs `kill-session -t b` with B on b. C sends A `%sessions-changed` then `%unlinked-window-close @1`. Lean omits both.
   Replayed 2026-11-29: **confirmed** — tmux sends A `%sessions-changed`, `%unlinked-window-close @1`, `%client-detached <B>` and B `%exit`; model sends A `%begin 0 5 1`, `%end 0 5 1`, `%client-detached B` and B `%exit` (omits `%sessions-changed` and `%unlinked-window-close @1`).
   Rechecked 2026-11-29 after the fixes: **agrees** — both send A `%sessions-changed`, `%unlinked-window-close @1`, `%client-detached <B>` and B `%exit`.
6. certain — Same-session switch. `server-client.c:475` fires even on reassignment, `ExecQueue.lean:48` filters equal IDs. A/B on a, A runs `switchc -t a`. C sends A `%session-changed $0 a`, B `%client-session-changed A $0 a`. Lean omits both.
   Replayed 2026-11-29: **confirmed** — tmux sends A `%session-changed $0 a` and B `%client-session-changed <A> $0 a`; model `ok 0` with notes `%begin 0 4 1`, `%end 0 4 1` to A only.
   Rechecked 2026-11-29 after the fixes: **agrees** — both send A `%session-changed $0 a` and B `%client-session-changed <A> $0 a`.
7. certain — CLI environment. `cmd-new-session.c:282` imports from the caller, `ExecState.lean:142` uses an empty CLI source. No control clients. Run `DISPLAY=:9 tmux new -ds a`, then `tmux showenv -t a DISPLAY`. C `DISPLAY=:9`, Lean `-DISPLAY`.
   Replayed 2026-11-29: **confirmed** — tmux `DISPLAY=:9`; model `ok 1` `-DISPLAY` (even with `DISPLAY=:9` in process env).
   Rechecked 2026-11-29 after the fixes: **agrees** — with `caller-env - DISPLAY=:9`, both print `DISPLAY=:9`.
8. certain — CLI attach. `cmd-attach-session.c:141` opens the caller’s terminal, `Clients.lean:53` borrows A. With A on a, run `tmux attach -t b </dev/null`. C prints `open terminal failed: not a terminal`. Lean moves A to b.
   Replayed 2026-11-29: **confirmed** — tmux `rc=1` `open terminal failed: not a terminal` (A stays on `a`); model `ok 0` and `list-clients -F '#{client_session}'` returns `b`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both error `open terminal failed: not a terminal` and leave A on `a`.
9. certain — Parse error. `control.c:679` prefixes the error inside the guards, `Queue.lean:412` keeps it separate and unprefixed. A types `no-such-command`. C inserts `parse error: unknown command: no-such-command`. Lean’s notes have only the guards.
   Replayed 2026-11-29: **confirmed** — tmux `%begin …`, `parse error: unknown command: no-such-command`, `%error …`; model `error 0` `unknown command: no-such-command` with notes `%begin 0 4 1`, `%error 0 4 1`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both emit `%begin …`, `parse error: unknown command: no-such-command`, `%error …` in the control transcript.
10. certain — JSON layout. `layout-custom.c:719` fires an extra event only for V1, `EventsPanes.lean:158` repeats it for V2. A runs `select-layout` with its current V2 dump. C one `%layout-change`, Lean two.
   Replayed 2026-11-29: **confirmed** — with `new-layouts` enabled on A and V2 layout `{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"a":true,"i":0,"I":"%0"}}`: tmux sends 1 `%layout-change @0 <L> <L> *`; model sends 2 identical `%layout-change @0 <L> <L> *`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both send 1 `%layout-change @0 <L> <L> *`.
11. certain — Detached hook. `cmd-new-window.c:181` passes the new link, `Queue.lean:372` uses the old target. A runs `set-hook -g after-new-window 'display -p "#{window_id}"'`, then `neww -d`. C @1, Lean @0.
   Replayed 2026-11-29: **confirmed** — using `neww -d cat -`: tmux prints `@1` (in hook block `%begin … 0` / `%end … 0` after `%window-add @1`); model `ok 1` `@0`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `@1`.
12. certain — Unattached flags. `server-client.c:307` sets focused at creation, `ClientsFormats.lean:25` requires a session. A starts with `tmux -u -C new -dPF '#{client_flags}'`. C `focused,control-mode,UTF-8`, Lean `control-mode,UTF-8`.
   Replayed 2026-11-29: **confirmed** — tmux `focused,control-mode,UTF-8` (in `%begin … 0` / `%end … 0`, then `%sessions-changed`, `%exit`); model (`client A -`, `run A new-session -d -P -F '#{client_flags}' cat -`) `ok 1` `control-mode,UTF-8`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `focused,control-mode,UTF-8` with `%sessions-changed`, `%exit`.
13. certain — Manual width. `format.c:3425` prints the request, `Panes.lean:591` clamps before storing. A runs `resizew -x 1 -L`, then `display -p '#{window_manual_width}'`. C 0, Lean 1.
   Replayed 2026-11-29: **confirmed** — tmux `0` (`window_width=1`); model `ok 1` `1` (`window_width=1`).
   Rechecked 2026-11-29 after the fixes: **outside** — model now declines `#{window_manual_width}` at boundary `1` with `outside display format` (tmux `0`; both print `window_width=1`).
14. certain — Alert formats. `format.c:647` and `window.c:1365` use alert bits, `FormatsVariables.lean:15,56` drops them. A runs `setw -g monitor-activity on`, then `neww -d 'echo x; sleep 30'`. After activity, `session_alerts` and window 1’s flags/raw flags give C `1#` and `##/#`, Lean empty and `/`.
   Replayed 2026-11-29: **not replayed** — needs a pane's program output (`echo x`), which `tmuxspec-server` does not execute or accept in its protocol; tmux confirmed `1#|##|#` (`session_alerts|window_flags|window_raw_flags`), while the model accepts `setw -g monitor-activity on` and `neww -d 'echo x; sleep 30'` with `ok` (not `outside`) and returns `||`.
   Rechecked 2026-12-02: **agrees**. Start session `s` with `cat -`, run `set-window-option -g monitor-activity on` and `new-window -d -t s:1 cat -`, then attach a control client to `s`. From that client select `s:1`, then `s:0`, to clear startup alerts. Send `send-keys -t %1 -l x` to tmux and wait for the echoed byte, and feed `alert-activity 1` to the model. From the control client, `display-message -p -t s:1 '#{session_alerts}|#{window_flags}|#{window_raw_flags}'` gives `|-|-` before and `1#|##-|#-` after on both.

Walked clean on covered paths — aliases/prefixes, window/pane option scopes, tiled `pane_at_*`, attached/active client lists, in-memory paste notices.


Reported while reading, and not all repeated in the list above:

- `refresh-client -C` can resize a window and send `%layout-change` to its linked control clients. `Tmuxspec/Server/ExecQueue.lean:56` drops that notification even when the model updates the window geometry.
  Replayed 2026-11-29: **confirmed** (same as #2) — tmux sends A and B `%layout-change @0 a87d,100x30,0,0,0 a87d,100x30,0,0,0 *`; model omits it.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #2) — both send A and B `%layout-change @0 a87d,100x30,0,0,0 a87d,100x30,0,0,0 *`.
- `display-message -p -t b: '#{client_session}'` from control client A on session `a` reports `b` in tmux when B is attached there. The model keeps A as the format client in `Tmuxspec/Server/FormatsScope.lean:49` and reports `a`.
  Replayed 2026-11-29: **confirmed** (same as #4) — tmux `b`; model `ok 1` `a`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #4) — both print `b`.
- The queue capture path emits `%begin` and `%error` for malformed control input but drops the `parse error: …` line that tmux writes between them. The branch is at `Tmuxspec/Server/Queue.lean:412`.
  Replayed 2026-11-29: **confirmed** (same as #9) — tmux inserts `parse error: unknown command: no-such-command`; model notes have only `%begin 0 4 1`, `%error 0 4 1`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #9) — both emit `parse error: unknown command: no-such-command` between `%begin` and `%error`.
- A same-session `switch-client -t a` still fires `client-session-changed` in tmux. `Tmuxspec/Server/ExecQueue.lean:48` drops both A’s `%session-changed` and the peer’s `%client-session-changed`.
  Replayed 2026-11-29: **confirmed** (same as #6) — tmux sends A `%session-changed $0 a` and B `%client-session-changed <A> $0 a`; model omits both.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #6) — both send A `%session-changed $0 a` and B `%client-session-changed <A> $0 a`.
- An `after-new-window` hook sees the newly created window in tmux even for `new-window -d`. The queue at `Tmuxspec/Server/Queue.lean:370` falls back to the issuer’s old window for that detached creation.
  Replayed 2026-11-29: **confirmed** (same as #11) — tmux `@1`; model `ok 1` `@0`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #11) — both print `@1`.
- A window created after a control client supplies dimensions can inherit those dimensions in tmux. `Tmuxspec/Server/SessionsSpawn.lean:99` sizes every new window from the session’s `default-size`, even after `refresh-client -C` updates the model’s client.
  Replayed 2026-11-29: **confirmed** (same as #3) — tmux `100`; model `ok 1` `80`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #3) — both print `100`.
- Reapplying a window’s JSON layout sends one `%layout-change` in tmux. `Tmuxspec/Server/EventsPanes.lean:158` applies the legacy layout’s extra notification to JSON as well.
  Replayed 2026-11-29: **confirmed** (same as #10) — tmux 1 `%layout-change`; model 2 `%layout-change`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #10) — both send 1 `%layout-change`.
- Killing a session with an attached control client leaves surviving clients without `%sessions-changed` or the window-close notices in the model. `Tmuxspec/Server/EventsSessions.lean:34` declines the lifecycle trace, and the queue still reports the command as successful.
  Replayed 2026-11-29: **confirmed** (same as #5) — tmux sends A `%sessions-changed`, `%unlinked-window-close @1`, `%client-detached <B>`; model sends A `%client-detached B` only.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #5) — both send A `%sessions-changed`, `%unlinked-window-close @1`, `%client-detached <B>` and B `%exit`.
- A non-TTY `tmux attach-session -t b` fails when tmux tries to open the new caller’s terminal. `Tmuxspec/Server/Clients.lean:53` substitutes an existing attached control client and moves that client to `b`.
  Replayed 2026-11-29: **confirmed** (same as #8) — tmux `rc=1` `open terminal failed: not a terminal`; model `ok 0` and moves A to `b`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #8) — both error `open terminal failed: not a terminal` and leave A on `a`.
- `resize-window -x 1 -L` stores a requested width of zero in tmux, which `window_manual_width` prints. `Tmuxspec/Server/Panes.lean:591` clamps before storing, so the model prints `1`.
  Replayed 2026-11-29: **confirmed** (same as #13) — tmux `0`; model `ok 1` `1`.
  Rechecked 2026-11-29 after the fixes: **outside** (same as #13) — model declines with `outside display format` (tmux `0`).
- `new-session` imports `DISPLAY` from the real command-line caller in tmux. With an absent registered caller, `Tmuxspec/Server/ExecState.lean:142` imports from an empty source and records `-DISPLAY`.
  Replayed 2026-11-29: **confirmed** (same as #7) — tmux `DISPLAY=:9`; model `ok 1` `-DISPLAY`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #7) — with `caller-env - DISPLAY=:9`, both print `DISPLAY=:9`.
- The model derives `focused` from session membership. An unattached control client printing `client_flags` during `new-session -dP` already has `focused` in tmux, but `Tmuxspec/Server/ClientsFormats.lean:25` omits it.
  Replayed 2026-11-29: **confirmed** (same as #12) — tmux `focused,control-mode,UTF-8`; model `ok 1` `control-mode,UTF-8`.
  Rechecked 2026-11-29 after the fixes: **agrees** (same as #12) — both print `focused,control-mode,UTF-8`.
- After activity in an inactive window, tmux exposes the alert in `session_alerts`, `window_flags`, and `window_raw_flags`. `Tmuxspec/Server/FormatsVariables.lean:15` and `:56` return values with those alert bits absent.
  Replayed 2026-11-29: **not replayed** (same as #14) — needs a pane's program output; tmux confirmed `1#|##|#`, model accepts commands with `ok` and returns `||`.
  Rechecked 2026-12-02: **agrees** (same as #14). Both print `|-|-` before and `1#|##-|#-` after activity in window 1.
- New: `switch-client -t s2` from a 100x30 control client into an unattached 80x24 session resizes `@1` and emits `%layout-change @1 a87e,100x30,0,0,1 a87e,100x30,0,0,1 *` in tmux, while the model resizes `@1` and emits only `%session-changed $1 s2` (omits `%layout-change`, same `ExecQueue.lean:62` client-command drop as `refresh-client -C`).
  Rechecked 2026-11-29 after the fixes: **agrees** — both emit `%session-changed $1 s2` then `%layout-change @1 a87e,100x30,0,0,1 a87e,100x30,0,0,1 *`.

## Format variables

Read: `FormatsScope.lean`, `FormatsVariables.lean`, `FormatsLoops.lean`, `FormatsBuiltins.lean` and `ClientsFormats.lean` against the callbacks of `format.c`, name by name.

Repros are source-derived. C files are in the pinned tmux source and Lean files under `Tmuxspec/Server`. Commands follow the fresh session.

- **certain — `client_control_mode/client_width/session_active`.** `cmd-list-sessions.c:56,80` binds the unattached caller. `format.c:1586,1783,2864` gives `0/80/0`. `FormatsScope.lean:49` has no caller for a shell query, giving `//`. Run `list-sessions -F '#{client_control_mode}/#{client_width}/#{session_active}' </dev/null`.
  Replayed 2026-11-29: **confirmed** — tmux `0/80/0`; model `ok 1` `//`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `0/80/0`.
- **certain — `client_session` and the S active row.** `cmd-display-message.c:122` selects the target session’s client. `format.c:1690,5259` uses it for both values. `Panes.lean:985` keeps the invocation client, absent for a shell query. Keep `tmux -C attach -t 0` open. From another shell, `display -pt 0: '#{client_session}|#{S:other,active}'` gives `0|active` vs `|other`.
  Replayed 2026-11-29: **confirmed** — tmux `0|active`; model `ok 1` `|other`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `0|active`.
- **certain — `session_path/pane_start_path`.** `format.c:3043,944` reads the stored cwd. `SessionsSpawn.lean:98,159` stores `/`. Start the fresh session from `/tmp`. `display -p '#{session_path}|#{pane_start_path}'` gives `/tmp|/tmp` vs ` /|/` without the leading space.
  Replayed 2026-11-29: **confirmed** — tmux `/tmp|/tmp`; model `ok 1` `/|/` (even with cwd `/tmp`).
  Rechecked 2026-11-29 after the fixes: **agrees** — with `caller - /tmp <home>`, both print `/tmp|/tmp`.
- **certain — `session_created/session_activity`.** `format.c:3495,3486,4645` emits epoch seconds. `FormatsVariables.lean:12,19` reads logical ticks. `display -p '#{session_created}/#{session_activity}'` gives two epoch values vs `1/1`.
  Replayed 2026-11-29: **confirmed** — tmux `<epoch>/<epoch>` (`1795935679/1795935679`); model `ok 1` `1/1`.
  Rechecked 2026-11-29 after the fixes: **outside** — model now declines with `outside display format` (tmux `<epoch>/<epoch>`).
- **certain — `pane_format/window_format`.** `cmd-new-session.c:351` supplies a link and null pane, so `format.c:7006` sets WINDOW. `SessionsSpawn.lean:196,199` passes an explicit active pane. `new -dPF '#{pane_format}/#{window_format}'` gives `0/1` vs `1/0`.
  Replayed 2026-11-29: **confirmed** — using `new-session -d -P -F '#{pane_format}/#{window_format}' cat -`: tmux `0/1`; model `ok 1` `1/0`.
  Rechecked 2026-11-29 after the fixes: **agrees** — both print `0/1`.
- **likely — alerts and window flags.** `format.c:3188,3375,634,602,3120,3132,2876,2892` emits activity and bell bits. `FormatsVariables.lean:13,56,71` omits them. Run `neww -d 'sleep 1; printf "\aX"; sleep 60'`, then `setw -t :1 monitor-activity on` and wait 2s. At `:1`, expand `window_flags`, `window_raw_flags`, `session_alerts`, `session_alert` to get `##!`, `#!`, `1#!`, `#!` vs four empties. The window and session activity and bell flags give `1` vs `0`.
  Replayed 2026-11-29: **not replayed** — needs a pane's program output (`printf "\aX"`), which `tmuxspec-server` does not execute or accept in its protocol; tmux confirmed `##!|#!|1#!|#!|1|1|1|1`, while the model accepts `neww -d …` and `setw -t :1 monitor-activity on` with `ok` (not `outside`) and returns `||||0|0|0|0`.
  Rechecked 2026-12-02: **agrees**. Start session `s` with `cat -`, run `new-window -d -t s:1 cat -` and `set-window-option -t s:1 monitor-activity on`, then attach a control client to `s`. Select `s:1`, then `s:0`, to clear startup alerts. Send `send-keys -t %1 -H 07 62 31 0a` to tmux and wait for `b1` in the pane, and feed `alert-activity 1` then `alert-bell 1` to the model. From the control client, `display-message -p -t s:1 '#{window_flags}|#{window_raw_flags}|#{session_alerts}|#{session_alert}|#{window_activity_flag}|#{window_bell_flag}|#{session_activity_flag}|#{session_bell_flag}'` gives `-|-|||0|0|0|0` before and `##!-|#!-|1#!|#!|1|1|1|1` after on both.
  Rechecked 2026-12-02, at attachment: **agrees**. On a fresh server, run `new-session -d -s s -x 80 -y 24 cat -`, `new-window -d -t s:1 cat -`, and `set-window-option -t s:1 monitor-activity on`. Query `s:1` before attachment to get `||||0|0|0|0`. After a control client runs `attach-session -E -t '$0' -f no-output`, the query gives `##|#|1#|#|1|0|1|0`. In the model, register the control client with session `-`, then run the same attachment command through it. Registering it with session `0` seeds an already-attached client and skips the attachment's alert check.
  `window_create` calls `window_update_activity` at `window.c:450`. `alerts_queue` records the window bit at `alerts.c:158` even when monitoring is off. `server_client_set_session` checks pending flags at `server-client.c:472`, and `alerts_check_activity` sets the inactive link's flag at `alerts.c:221`. Setting `monitor-activity` globally before `new-window` lets the deferred callback mark the link before attachment. A quiet `sleep` pane, an empty pane, and a 400 ms pause before the query also give the activity flag after attachment.
- **certain — `window_manual_width/window_manual_height`.** `cmd-resize-window.c:109` stores the raw request, printed by `format.c:3417,3215`. `Panes.lean:591` clamps before storing. `resizew -L 80` then `display -p '#{window_manual_width}'` gives `0` vs `1`. `resizew -U 24` gives the same difference for height.
  Replayed 2026-11-29: **confirmed** — tmux `0` for both (`-L 80` and `-U 24`); model `ok 1` `1` for both.
  Rechecked 2026-11-29 after the fixes: **outside** — model now declines both with `outside display format` (tmux `0` for both).
- **Fixed — W row order.** `format.c:5380` reuses the listing’s static array in `sort.c:612`. Run `renamew z`, `neww -dn a`, then `list-windows -O name -F '#{window_index}/#{W:#{window_index}}'`. tmux and the model both give `1/01` twice. The replay is `server.list-windows-format-overwrites-sort-array`.
  Replayed 2026-11-29: **confirmed** — tmux `1/01`, `1/01`; model `ok 2` `1/01`, `0/01`.
  Rechecked 2026-11-29 after the fixes: **still differs** — tmux `1/01`, `1/01`; model `ok 2` `1/01`, `0/01`.
- **likely — Pz row order.** `sort.c:233,244` breaks tiled z ties by screen title, initially the hostname (`window.c:1479`). `FormatsLoops.lean:71` compares titles initially empty. `splitw -EdT ' '` then `display -p '#{Pz:#{pane_id} }'` gives `%1 %0 ` vs `%0 %1 `.
  Replayed 2026-11-29: **confirmed** — tmux `%1 %0 `; model `ok 1` `%0 %1 ` (same with `split-window -dT ' ' cat -`).
  Rechecked 2026-11-29 after the fixes: **outside** — model now declines with `outside display format` (tmux `%1 %0 `).
- **certain — `client_flags`.** `format.c:1607` prints actual bits. `ExecState.lean:120` always adds UTF-8, printed by `ClientsFormats.lean:23`. Start `env -u TMUX LC_ALL=C tmux -C attach -t 0` and enter `list-clients -F '#{client_flags}'`. C gives `attached,focused,control-mode`. Lean appends `,UTF-8`.
  Replayed 2026-11-29: **confirmed** — tmux (without `-u`, `LC_ALL=C`, `LANG=C`) `attached,focused,control-mode`; model `ok 1` `attached,focused,control-mode,UTF-8` (even under `LC_ALL=C`).
  Rechecked 2026-11-29 after the fixes: **agrees** — using `client-bytes`, both print `attached,focused,control-mode`.
- **certain — `window_visible_layout`.** `format.c:859,883` dumps the saved and live roots respectively. `FormatsVariables.lean:103,109` uses one root. `splitw -h`, `resizep -Z`, then `display -p '#{window_layout}|#{window_visible_layout}'` gives split/leaf vs the formula’s split/split. The Lean resize itself returns outside.
  Replayed 2026-11-29: **outside** — tmux `resizep -Z` succeeds and prints split V2 JSON | single-pane leaf V2 JSON; model `resize-pane -Z` returns `outside resize-pane -Z`.
  Rechecked 2026-11-29 after the fixes: **outside** — model still declines `resize-pane -Z` with `outside resize-pane -Z`.

Of 97 defined names walked, 77 had no differing value on covered setups.

## Environment, paste buffers and option commands

Read: `Env.lean`, `Buffers.lean`, `Tmuxspec/Options/Model.lean` and `Commands.lean`, with the interpreter's glue in `ExecStores.lean` and `ExecState.lean`, against `environ.c`, `paste.c`, `options.c` and the commands' own files.

Source-derived replays start after `tmux new-session -d` with default options. Prefix commands with `tmux` outside control mode. C files are under ``.

1. **certain — `setenv -F`**. `format.c:6940` uses the target client. `Tmuxspec/Server/FormatsScope.lean:49` uses the issuer. Keep `tmux -C attach` open and run externally `setenv -F X '#{client_session}'; showenv X`. C prints `X=0`, Lean `X=`.
   Replayed 2026-11-29: confirmed — tmux `X=0`; model `ok 1` `X=` (standalone `tmuxspec-env` returns `outside`).
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `X=0`.
2. **certain — `new-session -d` environment import**. `cmd-new-session.c:282` copies the command client's environment. `Tmuxspec/Server/ExecState.lean:142` uses an empty source for an unregistered caller. `DISPLAY=:9 tmux new -ds n`, then `showenv -t n DISPLAY`, prints `DISPLAY=:9` in C and `-DISPLAY` in the default interpreter.
   Replayed 2026-11-29: confirmed — tmux `DISPLAY=:9`; model `ok 1` `-DISPLAY`.
   Rechecked 2026-11-29 after the fixes: **agrees** — with `caller-env - DISPLAY=:9`, both print `DISPLAY=:9`.
3. **certain — `loadb` / `saveb` formatted paths**. `cmd-queue.c:519` and `cmd-find.c:884` select the best session when no target client exists. `Tmuxspec/Server/ExecStores.lean:249` supplies an empty target and ignores `loadb -t`. With no attached client, `setb x; saveb '/tmp/#{session_name}.buf'` silently writes `/tmp/0.buf` in C. Lean requests `/tmp/.buf` from the file callback.
   Replayed 2026-11-29: outside — using `<tmpdir>/#{session_name}.buf`, tmux exits `0` writing `<tmpdir>/0.buf` and loads it back; model answers `outside buffer file write` / `outside buffer file read` (`tmuxspec-buffers` answers `outside`).
   Rechecked 2026-11-29 after the fixes: **agrees** — both save `<tmpdir>/0.buf` via `<tmpdir>/#{session_name}.buf`, reload it via both literal `<tmpdir>/0.buf` and `<tmpdir>/#{session_name}.buf`, and print `x`.
4. **certain — `set -w window-size manual`**. `options.c:1471` and `resize.c:412` restore the saved manual size immediately. `Tmuxspec/Server/ExecStores.lean:213` only writes the option tree. In a control client, send `refresh -C 100x30`, `set -w window-size manual`, then `display -p '#{window_width}'`. C prints `80`, Lean `100`.
   Replayed 2026-11-29: confirmed — tmux `80` (after `100`); model `ok 1` `100`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `80` (after `100`).
5. **certain — `lsb -F`, option formats, `setenv -F`**. `cmd-queue.c:298` binds `#{command}` to the canonical name. `Tmuxspec/Server/ExecQueue.lean:102` supplies inherited locals only. `setb x; lsb -F '#{command}'` prints `list-buffers` in C and an empty line in Lean.
   Replayed 2026-11-29: confirmed — `lsb -F '#{command}'`, `set -F @cmd '#{command}'; show -v @cmd`, `show -F '#{command}' @cmd`, `setenv -F CMDV '#{command}'; showenv CMDV` -> tmux `list-buffers`, `set-option`, `show-options`, `CMDV=set-environment`; model `""`, `""`, `""`, `CMDV=`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both print `list-buffers`, `set-option`, `show-options`, `CMDV=set-environment`.
6. **certain — `saveb -` / `loadb -` in control mode**. `file.c:304` and `file.c:378` reject control stdout and stdin. `Tmuxspec/Server/ExecStores.lean:325` delegates to client-blind file callbacks. In control mode, `setb x; saveb -` prints `Bad file descriptor: -` in C. Given a successful file callback, Lean prints `x`.
   Replayed 2026-11-29: outside — in tmux control mode, both `save-buffer -` and `load-buffer -` emit `%begin`/`%end` then unguarded `Bad file descriptor: -`; `tmuxspec-server` answers `outside buffer file write` / `outside buffer file read` (standalone `tmuxspec-buffers` has no control mode and answers `ok 1` `x` for `save-buffer -`).
   Rechecked 2026-11-29 after the fixes: **agrees** — for both `save-buffer -` and `load-buffer -` in control mode, both emit `%begin`/`%end` then `Bad file descriptor: -`.
7. **certain — `set -gq -t @`**. `cmd-find.c:1014` reports `no current client` for an unattached issuer and allows the global write. `Tmuxspec/Server/ExecStores.lean:12` aborts. `set -gq -t @ @x yes; show -gv @x` prints the diagnostic then `yes` in C. Lean's read gives `invalid option: @x`.
   Replayed 2026-11-29: confirmed — `set -gq -t @ @x yes` errors `no current client` on both, then `show -gv @x` -> tmux `yes` (exit `0`); model `error 0` `invalid option: @x`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both error `no current client` on `set` and then print `yes` on `show -gv @x`.
8. **certain — `set -wU -t`**. `cmd-find.c:378` retains the current winlink for an unlinked window ID. `cmd-set-option.c:321` clears panes on the separately resolved window. `Tmuxspec/Server/ExecStores.lean:77` uses the winlink for both. `new -ds b; set -p -t %1 @x B; set -wU -t 0:@1 @x; show -pv -t %1 @x` gives `invalid option: @x` in C and `B` in Lean.
   Replayed 2026-11-29: confirmed — `show -pv -t %1 @x` -> tmux exit `1` `invalid option: @x`; model `ok 1` `B`.
   Rechecked 2026-11-29 after the fixes: **agrees** — both error `invalid option: @x`.
9. **certain — `showb` on non-UTF-8 control**. `server-client.c:3244` sanitizes output. `Tmuxspec/Server/Buffers.lean:416` only truncates at NUL. `setb é`, then `showb` inside `env -u TMUX LC_ALL=C tmux -C attach`, prints `_` in C and `é` in Lean. Recorded in `docs/stores.md:274`.
   Replayed 2026-11-29: confirmed — tmux `_` (`5f`); model `ok 1` `é` (`c3a9`).
   Rechecked 2026-11-29 after the fixes: **agrees** — using `client-bytes`, both print `_` (`5f`).
10. **certain — `loadb` completion error**. `cmd-load-buffer.c:68` reports the error and resumes the queue. `Tmuxspec/Server/Buffers.lean:445` returns a failed step that prunes the group. `loadb /nonexistent \; display -p ok` prints `No such file or directory: /nonexistent` then `ok` in C. Given the same read error, Lean prints only the error.
    Replayed 2026-11-29: outside — tmux exits `1` with stderr `No such file or directory: /nonexistent` and stdout `ok`; `tmuxspec-server` answers `outside buffer file read` (`tmuxspec-buffers` answers `outside`).
    Rechecked 2026-11-29 after the fixes: **agrees** — both print `ok` and error `No such file or directory: /nonexistent`.

Walked completely with no differences found in admitted paths — `set-buffer`, `delete-buffer`, `paste-buffer`.
