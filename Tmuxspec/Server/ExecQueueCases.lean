import Tmuxspec.Server.ExecQueue
import Tmuxspec.Server.QueueThm
import Tmuxspec.Options.Table

namespace Tmuxspec.Server.Exec.QueueCases

open Parse (bytes)

def params : Params :=
  let rows := Options.catalog.rows.filter fun row =>
    (["after-rename-session", "default-shell", "default-size", "key-table"].map bytes).contains row.name
  { catalog := { rows, renames := [] } }

def inputs : QueueInputs := { build := Queue.Cases.fixtureBuilder }

def seed (rows : List (List String)) : Full :=
  rows.foldl (fun full args => match dispatch params full {} (args.map bytes) with
    | .step result => result.full
    | .outside _ | .rejected _ => full) (initial params)

def main : Full := seed [["new", "-d", "-s", "main", "-n", "base"]]

def pair : Full := seed [["new", "-d", "-s", "main", "-n", "base"],
  ["new", "-d", "-s", "other", "-n", "peer"]]

def attach (full : Full) (name : String) (sid : Option Nat) : Full :=
  (addClient full (bytes name) sid).map Prod.fst |>.getD full

def control : Full := attach main "client-40001" (some 0)

def armed : Full :=
  let options := Options.options_replace control.state.options .globalSession
    ⟨bytes "after-rename-session", .array [(.index 0, .command (bytes "display-message -p hooked"))]⟩
  { control with state := { control.state with options } }

def peers : Full := attach (attach pair "client-40001" (some 0)) "client-40002" (some 1)

def fromResult : QueueResult → Option QueueState
  | .done q | .blocked q => some q
  | .outside _ | .rejected _ | .exhausted => none

def inspect (full : Full) (client : Option Nat) (text : String) (inputs : QueueInputs := inputs) :
    Option (StepStatus × List Bytes × Option Bytes) := do
  let q ← fromResult (runText params inputs (queued full) client (bytes text))
  let output := queueReply q client
  return (output.status, output.lines, output.error)

def sees (full : Full) (command : String) (expected : List String)
    (client : Option Nat := none) (inputs : QueueInputs := inputs) : Prop :=
  inspect full client command inputs = some (.ok, expected.map bytes, none)

instance (full : Full) (command : String) (expected : List String) (client : Option Nat)
    (inputs : QueueInputs) : Decidable (sees full command expected client inputs) :=
  inferInstanceAs (Decidable (_ = _))

def notes (command : String) (full : Full := control) : Option (List (Nat × Bytes)) := do
  let q ← fromResult (runText params { inputs with notes := true } (queued full) (some 0) (bytes command))
  return q.queue.notices

def guarded (rest : List String) (kind : String := "end") : List (Nat × Bytes) :=
  (["%begin 0 1 1", s!"%{kind} 0 1 1"] ++ rest).map (fun line => (0, bytes line))

def fixtureFiles : QueueInputs := { inputs with
  files := [(bytes "/fixture", bytes "set-environment -g NAME from-file\ndisplay-message -p '#{NAME}'")] }

def fixtureShells : QueueInputs := { inputs with
  shells := [(bytes "ok-job", (0, [bytes "one", bytes "two"])), (bytes "bad-job", (3, []))] }

end Tmuxspec.Server.Exec.QueueCases
