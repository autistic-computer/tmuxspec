import Tmuxspec.Server.FixtureCatalogThm
import Tmuxspec.Server.ExecExe
import Tmuxspec.Server.QueueThm

namespace Tmuxspec.Server.Exec.PaneNotesCases

open Parse (bytes)

def notesParams : Params :=
  let names := [
    "automatic-rename", "default-shell", "default-size",
    "main-pane-height", "main-pane-width",
    "other-pane-height", "other-pane-width",
    "pane-base-index", "pane-border-lines", "pane-border-status",
    "pane-floating-border", "window-size"
  ].map bytes
  { catalog := { rows := Options.catalog.rows.filter (fun row => names.contains row.name), renames := [] } }

def notesStart : Exe :=
  let base : Exe := { boot notesParams with inputs := { build := Queue.Cases.fixtureBuilder } }
  (step base (.caller none (some (bytes "/tmp")) (some (bytes "/home/test")))).1

def notesRun (exe : Exe) (argv : List String) (client : Option Nat := none) : Exe × Reply :=
  step exe (.run client (argv.map bytes))

def notesCmds (exe : Exe) (cmds : List (List String)) : Exe :=
  cmds.foldl (fun exe argv => (notesRun exe argv).1) exe

def notesAttach (exe : Exe) : Exe :=
  (step (step exe (.client (bytes "c0") (some 0))).1 (.notes true)).1

def notesSession : List String :=
  ["new-session", "-d", "-s", "s0", "-n", "w0", "-x", "80", "-y", "24", "cat", "-"]

def notesView : Reply → Option (StepStatus × List Bytes × Option Bytes)
  | .command result _ => some (result.status, result.lines, result.error)
  | _ => none

def asyncNotes : Reply → List (Nat × Bytes)
  | .command _ notes => notes.drop 2
  | _ => []

def mixedNotesScene : Exe :=
  notesCmds notesStart [
    notesSession,
    ["split-window", "-h", "-t", "%0", "cat", "-"],
    ["new-pane", "-d", "-t", "%0", "cat", "-"]
  ]

def notesSession1 : List String :=
  ["new-session", "-d", "-s", "s1", "-n", "u0", "-x", "80", "-y", "24", "cat", "-"]

def notesWindow1 : List String := ["new-window", "-d", "-t", "s0", "-n", "w1", "cat", "-"]

def notesSizedClients (exe : Exe) : Exe :=
  let exe := notesAttach exe
  let exe := (step exe (.client (bytes "c1") (some 1))).1
  let exe := (notesRun exe ["refresh-client", "-C", "110x32"] (some 0)).1
  (notesRun exe ["refresh-client", "-C", "70x22"] (some 1)).1

def noticesFor (reply : Reply) (client : Nat) : List Bytes :=
  (asyncNotes reply).filterMap fun (i, line) => if i == client then some line else none

def fullMixedScene : Exe :=
  notesCmds notesStart [
    notesSession,
    ["split-window", "-hE", "-t", "%0"],
    ["new-pane", "-dE", "-x", "20", "-y", "6", "-X", "5", "-Y", "4", "-t", "%1"]
  ]

def fullMixedSplitArgs : List String := ["split-window", "-bhfE", "-l", "25%", "-t", "%1"]

def fullMixedPaneView (exe : Exe) : Option (StepStatus × List Bytes × Option Bytes) :=
  notesView (notesRun exe ["list-panes", "-t", "s0:0", "-F",
    "#{pane_id}:#{pane_index}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{pane_last}"]).2

theorem notesParams_checked :
    notesParams = { catalog := { rows := paneNotesRows, renames := [] } } :=
  congrArg (fun rows => ({ catalog := { rows, renames := [] } } : Params)) paneNotesRows_checked

end Tmuxspec.Server.Exec.PaneNotesCases
