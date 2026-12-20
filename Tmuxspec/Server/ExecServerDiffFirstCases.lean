import Tmuxspec.Server.ExecServerDiffFixtureThm
import Tmuxspec.Server.ExecExe
import Tmuxspec.Server.QueueThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

def params : Params :=
  let names := ["after-new-window", "automatic-rename", "default-shell", "default-size",
    "update-environment", "window-size"].map bytes
  { catalog := { rows := Options.catalog.rows.filter (fun row => names.contains row.name), renames := [] } }

def start : Exe := { boot params with inputs := { build := Queue.Cases.fixtureBuilder } }

def run (exe : Exe) (argv : List String) (client : Option Nat := none) : Exe × Reply :=
  step exe (.run client (argv.map bytes))

def commands (exe : Exe) (cmds : List (List String)) : Exe :=
  cmds.foldl (fun exe argv => (run exe argv).1) exe

def session (name window : String) : List String :=
  ["new-session", "-d", "-s", name, "-n", window, "cat", "-"]

def replyView : Reply → Option (StepStatus × List Bytes × Option Bytes)
  | .command result _ => some (result.status, result.lines, result.error)
  | _ => none

def outsideReason : Reply → Option Bytes
  | .outside reason => some reason
  | _ => none

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem diffStart_checked : start = checkedServerDiffBoot :=
  serverDiffBoot_checked

example :
    replyView (run (commands start [session "s0" "w0"]) ["show-environment", "-t", "s0", "DISPLAY"]).2 =
      some (.ok, [bytes "-DISPLAY"], none) := by
  simp only [diffStart_checked]
  decide +kernel

example :
    let exe := commands start [session "s0" "w0", session "s1" "w1"]
    let exe := (step exe (.client (bytes "client-40001") (some 0))).1
    replyView (run exe ["display-message", "-p", "#{session_id}"]).2 =
      some (.ok, [bytes "$0"], none) := by
  simp only [diffStart_checked]
  decide +kernel

example :
    let exe := commands start [session "s0" "w0"]
    let exe := (step exe (.client (bytes "client-40001") (some 0))).1
    replyView (run exe ["list-clients", "-F", "#{client_utf8}"]).2 =
      some (.ok, [bytes "1"], none) := by
  simp only [diffStart_checked]
  decide +kernel

def armed : Exe :=
  let exe := commands start [session "s0" "w0", ["set-environment", "-g", "HOOKED", "no"]]
  let state := exe.queue.state
  let option : Options.Entry :=
    ⟨bytes "after-new-window", .array [(.index 0, .command (bytes "set-environment -g HOOKED yes"))]⟩
  let options := Options.options_replace state.options .globalSession option
  { exe with queue := { exe.queue with state := { state with options } } }

example :
    let exe := (run armed ["new-window", "-d", "-t", "s0", "-n", "w1", "cat", "-"]).1
    replyView (run exe ["show-environment", "-g", "HOOKED"]).2 =
      some (.ok, [bytes "HOOKED=yes"], none) := by
  simp only [armed, diffStart_checked]
  decide +kernel

example :
    let exe := (run armed ["new-window", "-d", "-t", "s0", "-n", "w1", "cat", "-"]).1
    replyView (run exe ["show-hooks", "-g", "-F",
      "#{option_name}:#{hook_fire_count}", "after-new-window"]).2 =
      some (.ok, [bytes "after-new-window:1"], none) := by
  simp only [armed, diffStart_checked]
  decide +kernel

example :
    let exe := (run armed ["new-window", "-d", "-t", "s0", "-n", "w1", "cat", "-"]).1
    outsideReason (run exe ["show-hooks", "-g", "-F",
      "#{option_name}:#{hook_fire_count}:#{?hook_fire_time,set,unset}", "after-new-window"]).2 =
      some (bytes "format expansion unavailable") := by
  simp only [armed, diffStart_checked]
  decide +kernel

example :
    replyView (run (commands start [session "s0" "w0"])
      ["show-options", "-w", "-t", "s0:99", "window-size"]).2 =
      some (.error, [], some (bytes "no such window: s0:99")) := by
  simp only [diffStart_checked]
  decide +kernel

def duplicateWindows : Exe :=
  commands start [session "s0" "dup", ["new-window", "-d", "-t", "$0:1", "-n", "dup", "cat", "-"],
    ["select-window", "-t", "$0:1"], ["set-window-option", "-t", "s0:dup", "window-size", "smallest"]]

end Tmuxspec.Server.Exec.ServerDiffCases
