import Tmuxspec.Server.Exec

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sceneCatalog : Options.Catalog :=
  let rows : List (String × Nat) :=
    [("automatic-rename", 114), ("base-index", 55), ("buffer-limit", 1), ("command-alias", 3), ("default-command", 57), ("default-shell", 58), ("default-size", 59), ("editor", 10), ("exit-empty", 12), ("main-pane-height", 134), ("main-pane-width", 135), ("pane-base-index", 144), ("pane-border-lines", 147), ("pane-border-status", 148), ("pane-scrollbars", 151), ("renumber-windows", 76), ("remain-on-exit", 158), ("status", 81), ("update-environment", 104), ("window-size", 171), ("window-style", 172)]
  let selected := rows.filterMap fun (name, index) =>
    Options.catalog.rows[index]?.filter (fun row => row.name == bytes name)
  { Options.catalog with rows := selected.toArray }

def sceneParams : Params := { catalog := sceneCatalog }

def sceneState (params : Params) : Full → List (List String) → Option Full
  | full, [] => some full
  | full, command :: rest =>
    match dispatch params full {} (command.map bytes) with
    | .step result =>
      if result.status == .ok then sceneState params result.full rest else none
    | .outside _ | .rejected _ => none

def observeScene (setup : List (List String)) (command : List String)
    (params : Params := sceneParams) (inv : Invocation := {}) :
    Option (StepStatus × List Bytes × Option Bytes) := do
  let full ← sceneState params (initial params) setup
  match dispatch params full inv (command.map bytes) with
  | .step result => some (result.status, result.lines, result.error)
  | .outside _ | .rejected _ => none

def sees (setup : List (List String)) (command : List String) (expected : List String)
    (params : Params := sceneParams) : Prop :=
  observeScene setup command params = some (.ok, expected.map bytes, none)

instance (setup : List (List String)) (command : List String) (expected : List String)
    (params : Params) : Decidable (sees setup command expected params) :=
  inferInstanceAs (Decidable (_ = _))

def errors (setup : List (List String)) (command : List String) (expected : Option String) : Prop :=
  observeScene setup command = some (.error, [], expected.map bytes)

instance (setup : List (List String)) (command : List String) (expected : Option String) :
    Decidable (errors setup command expected) :=
  inferInstanceAs (Decidable (_ = _))

def a : List (List String) := [["new", "-d", "-s", "a", "-n", "A0"]]
def ab : List (List String) := a ++ [["new", "-d", "-s", "b", "-n", "B0"]]
def h : List (List String) := a ++ [["neww", "-d", "-t", "a:2", "-n", "A2"],
  ["neww", "-t", "a:5", "-n", "A5"], ["selectw", "-t", "a:2"]]
def j : List (List String) := h ++ [["new", "-d", "-s", "b", "-n", "B0"]]
def d : List (List String) := a ++ [["linkw", "-d", "-s", "a:0", "-t", "a:3"],
  ["selectw", "-t", "a:3"], ["neww", "-t", "a:5", "-n", "A5"]]
def panes : List (List String) := a ++ [["splitw", "-hd"], ["splitw", "-vd", "-t", "%1"]]
def alpha : List (List String) := [["new", "-d", "-s", "alpha", "-n", "main", "cat", "-"]]
def alphaBeta : List (List String) := alpha ++
  [["new", "-d", "-s", "beta", "-x", "100", "-y", "30", "-n", "work", "cat", "-"]]

def windows (session : String := "a") : List String :=
  ["lsw", "-t", session, "-F", "#{window_index}:#{window_name}:#{window_active}"]

def layout (session : String := "a") : List String :=
  ["lsw", "-t", session, "-F", "#{window_index}:#{window_name}:#{window_layout}"]

def showPane (format : String) (pane : String := "a:0") : List String :=
  ["display", "-p", "-t", pane, format]

def paneRows : List String := ["lsp", "-a", "-F", "#{pane_id}"]
def bufferRows : List String := ["lsb", "-F", "#{buffer_name}=#{buffer_full}"]

def outsideScene (setup : List (List String)) (argv : List String) : Option Bytes := do
  let full ← sceneState sceneParams (initial sceneParams) setup
  match dispatch sceneParams full {} (argv.map bytes) with
  | .outside reason => some reason
  | .rejected check => some check.message
  | .step _ => none

def clientProbe : Option (List Bytes × List (Nat × Bytes) × List Bytes) := do
  let params : Params := { sceneParams with bracketedPaste := fun _ => some true }
  let full ← sceneState params (initial params)
    (a ++ [["setb", "-b", "n", "first\nsecond"]])
  let (full, client) ← addClient full (bytes "control") (some 0)
  let inv : Invocation := { client := some client }
  let .step shown := dispatch params full inv (["showb", "-b", "n"].map bytes) | none
  let .step pasted := dispatch params full inv (["pasteb", "-p", "-d", "-b", "n"].map bytes) | none
  let .step remaining := dispatch params pasted.full inv (bufferRows.map bytes) | none
  if shown.status != .ok || pasted.status != .ok || remaining.status != .ok then none
  else some (shown.lines, pasted.sent, remaining.lines)

end Tmuxspec.Server.Exec
