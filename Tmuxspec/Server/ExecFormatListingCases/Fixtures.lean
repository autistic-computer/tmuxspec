import Tmuxspec.Server.ExecExe
import Tmuxspec.Server.ExecListFormatThm
import Tmuxspec.Server.QueueThm

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

def params : Params :=
  let names := ["automatic-rename", "default-shell", "default-size",
    "detach-on-destroy", "update-environment", "window-size"].map bytes
  { catalog := { rows := Options.catalog.rows.filter (fun row => names.contains row.name), renames := [] } }

def start : Exe := { boot params with inputs := { build := Queue.Cases.fixtureBuilder } }

def run (exe : Exe) (argv : List String) (client : Option Nat := none) : Exe × Reply :=
  step exe (.run client (argv.map bytes))

def commands (exe : Exe) (cmds : List (List String)) : Exe :=
  cmds.foldl (fun exe argv => (run exe argv).1) exe

def attach (exe : Exe) (name : String) (session : Nat) : Exe :=
  (step exe (.client (bytes name) (some session))).1

def setPaneTitles (exe : Exe) (assign : Nat → Bytes) : Exe :=
  let st := exe.queue.state
  let windows := st.windows.map fun w =>
    { w with panes := w.panes.map (fun p => { p with title := assign p.id }), tiledZOrder := none, tiledOrderValid := by simp }
  { exe with queue := { exe.queue with state := { st with windows } } }

def replyView : Reply → Option (StepStatus × List Bytes × Option Bytes)
  | .command result _ => some (result.status, result.lines, result.error)
  | _ => none

def equalPanesExe : Exe :=
  commands start
    [["new-session", "-d", "-s", "s0", "-n", "w0", "-x", "80", "-y", "25", "cat", "-"],
     ["split-window", "-v", "-t", "s0:0", "cat", "-"]]

def titledEqualPanesExe : Exe :=
  setPaneTitles equalPanesExe fun id => if id == 0 then bytes "alpha" else bytes "beta"

def canFailBaseExe : Exe :=
  commands start
    [["new-session", "-d", "-s", "s0", "-n", "w0", "-x", "80", "-y", "24", "cat", "-"],
     ["new-session", "-d", "-s", "s1", "-n", "w1", "-x", "80", "-y", "24", "cat", "-"]]

def canFailClientsExe : Exe :=
  let e1 := attach (attach (attach canFailBaseExe "c0" 0) "c1" 0) "c2" 1
  let e2 := (run e1 ["refresh-client", "-C", "90x24"] (some 1)).1
  (run e2 ["refresh-client", "-C", "100x30"] (some 2)).1

def lastSessionSwitchedExe : Exe :=
  let e0 := commands start
    [["new-session", "-d", "-s", "s0", "-n", "w0", "cat", "-"],
     ["new-session", "-d", "-s", "s1", "-n", "w1", "cat", "-"]]
  let e1 := attach e0 "c0" 0
  (run e1 ["switch-client", "-t", "s1"] (some 0)).1

def lastSessionAfterKillExe : Exe :=
  commands lastSessionSwitchedExe
    [["kill-session", "-t", "s0"],
     ["new-session", "-d", "-s", "s2", "-n", "w2", "cat", "-"]]

def parsedCmd (argv : List String) : Parse.Cmd :=
  (Parse.parseCmd Parse.table 0 0 (argv.map (Parse.Value.text ∘ bytes))).toOption.getD default

end Tmuxspec.Server.Exec.FormatListingCases
