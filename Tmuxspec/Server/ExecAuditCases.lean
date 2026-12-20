import Tmuxspec.Server.ExecServerDiffFirstCases

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def auditStart : Exe :=
  { start with inputs := { start.inputs with requireCallerDirectory := true } }

def auditCaller (exe : Exe) (client : Option Nat := none) : Exe :=
  (step exe (.caller client (some (bytes "/tmp")) (some (bytes "/home/test")))).1

def auditText (exe : Exe) (input : String) (client : Option Nat := none) : Exe × Reply :=
  step exe (.text client (bytes input))

def auditNotes : Reply → List (Nat × Bytes)
  | .command _ notes => notes
  | _ => []

example :
    outsideReason (run auditStart (session "s0" "w0")).2 =
      some (bytes "caller directory unavailable") := by decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0"]
    replyView (run exe ["list-sessions", "-F", "#{session_path}"]).2 =
      some (.ok, [bytes "/tmp"], none) := by decide +kernel

example :
    let exe := (step (auditCaller auditStart) (.callerEnv none [bytes "DISPLAY=:9"])).1
    let exe := commands exe [session "s0" "w0"]
    replyView (run exe ["show-environment", "-t", "s0", "DISPLAY"]).2 =
      some (.ok, [bytes "DISPLAY=:9"], none) := by decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0"]
    replyView (run exe ["new-session", "-d", "-t", "@", "-n", "x"]).2 =
      some (.error, [], some (bytes "no current client\ncommand or window name given with target")) := by
  decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0"]
    replyView (auditText exe "load-buffer /nonexistent; display-message -p ok").2 =
      some (.error, [bytes "ok"], some (bytes "No such file or directory: /nonexistent")) := by
  decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0"]
    replyView (run exe ["display-message", "-p", "-t", "@", "hello"]).2 =
      some (.error, [bytes "hello"], some (bytes "no current client")) := by decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0", ["set-buffer", "é"]]
    let exe := (step exe (.client (bytes "A") (some 0) false)).1
    replyView (run exe ["show-buffer"] (some 0)).2 =
      some (.ok, [bytes "_"], none) := by decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0", ["set-buffer", "x"]]
    replyView (run exe ["lsb", "-F", "#{command}"]).2 =
      some (.ok, [bytes "list-buffers"], none) := by decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0"]
    let exe := (step (step exe (.client (bytes "A") (some 0))).1 (.notes true)).1
    (auditNotes (auditText exe "switch-client -t s0" (some 0)).2).getLast? =
      some (0, bytes "%session-changed $0 s0") := by decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0"]
    let exe := (step (step exe (.client (bytes "A") (some 0))).1 (.notes true)).1
    (auditNotes (auditText exe "refresh-client -C 90x30" (some 0)).2).getLast? =
      some (0, bytes "%layout-change @0 a49d,90x30,0,0,0 a49d,90x30,0,0,0 *") := by
  decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0"]
    let exe := (step (step exe (.client (bytes "A") (some 0))).1 (.notes true)).1
    (auditNotes (auditText exe "no-such-command" (some 0)).2)[1]? =
      some (0, bytes "parse error: unknown command: no-such-command") := by decide +kernel

example :
    let exe := (step auditStart (.client (bytes "A") none)).1
    let exe := (step (auditCaller exe (some 0)) (.notes true)).1
    let reply := (run exe ["new-session", "-d", "-P", "-F", "#{client_flags}", "cat", "-"] (some 0)).2
    (replyView reply, (auditNotes reply).getLast?) =
      (some (.ok, [bytes "focused,control-mode,UTF-8"], none), some (0, bytes "%exit")) := by
  decide +kernel

def dispositionStart : Exe :=
  let rows := Options.catalog.rows.filter (·.name == bytes "detach-on-destroy")
  let params := { auditStart.params with catalog := { auditStart.params.catalog with
    rows := auditStart.params.catalog.rows ++ rows } }
  { auditStart with params, queue := queued (initial params) }

set_option maxHeartbeats 8000000 in
example :
    let exe := commands (auditCaller dispositionStart)
      [session "victim" "gone", session "older" "first", session "newest" "last",
        ["set-option", "-t", "victim", "detach-on-destroy", "off"]]
    let exe := (step (step exe (.client (bytes "A") (some 0))).1 (.notes true)).1
    let (next, reply) := run exe ["kill-window", "-t", "victim:0"]
    (next.full.state.clients.map Client.session,
      (auditNotes reply).contains (0, bytes "%session-changed $2 newest")) =
      ([some 2], true) := by decide +kernel

set_option maxHeartbeats 8000000 in
example :
    let exe := commands (auditCaller dispositionStart) [session "victim" "gone", session "other" "kept"]
    let exe := (step (step exe (.client (bytes "A") (some 0))).1 (.notes true)).1
    let (next, reply) := run exe ["kill-pane", "-t", "victim:0.0"]
    (next.full.state.clients.length, (auditNotes reply).getLast?) =
      (0, some (0, bytes "%exit")) := by decide +kernel

set_option maxHeartbeats 8000000 in
example :
    let exe := commands (auditCaller dispositionStart) [session "victim" "gone", session "other" "kept",
      ["set-option", "-t", "victim", "detach-on-destroy", "off"]]
    let exe := (step exe (.client (bytes "A") (some 0))).1
    let exe := (step exe (.client (bytes "B") (some 1))).1
    let exe := (step exe (.notes true)).1
    [["kill-window", "-t", "victim:0"], ["kill-session", "-t", "victim"]].all (fun argv =>
      let notes := auditNotes (run exe argv).2
      notes.contains (0, bytes "%session-changed $1 other") &&
        notes.contains (1, bytes "%client-session-changed A $1 other")) = true := by
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
