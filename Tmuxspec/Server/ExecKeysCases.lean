import Tmuxspec.Server.Exec

namespace Tmuxspec.Server.Exec.KeysCases

open Parse (bytes)

def params : Params :=
  let names := ["default-shell", "default-size", "key-table", "prefix", "prefix2",
    "backspace", "extended-keys", "synchronize-panes"].map bytes
  { catalog := { rows := Options.catalog.rows.filter (fun row => names.contains row.name), renames := [] }
    keyDefaults := {} }

def command (full : Full) (argv : List String) (client : Option Nat := none) : Outcome :=
  dispatch params full { client } (argv.map bytes)

def next (full : Full) (argv : List String) (client : Option Nat := none) : Full :=
  match command full argv client with
  | .step result => result.full
  | .outside _ | .rejected _ => full

def observe : Outcome → Option (StepStatus × List Bytes × Option Bytes)
  | .step result => some (result.status, result.lines, result.error)
  | .outside _ | .rejected _ => none

def writes : Outcome → Option (List (Nat × Bytes))
  | .step result => if result.status == .ok then some result.sent else none
  | .outside _ | .rejected _ => none

def mainSession : Full :=
  next (initial params) ["new-session", "-ds", "main", "cat", "-"]

def bindOne : List String :=
  ["bind-key", "-T", "one", "-r", "-N", "Alpha", "x", "display-message", "-p", "hi"]

def bindTwo : List String :=
  ["bind-key", "-T", "two", "y", "display-message", "-p", "bye"]

def bound : Full := next (next mainSession bindOne) bindTwo

def control : Full :=
  (addClient bound (bytes "control") (some 0)).elim bound Prod.fst

def switched : Full := next control ["switch-client", "-T", "one"] (some 0)

def unbound : Full := next switched ["unbind-key", "-a", "-T", "one"] (some 0)

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

example : observe (command mainSession bindOne) = some (.ok, [], none) := by decide +kernel

example : observe (command (next mainSession bindOne) bindTwo) = some (.ok, [], none) := by
  decide +kernel

example : observe (command bound ["list-keys", "-T", "one"]) =
    some (.ok, [bytes "bind-key -r -T one x display-message -p hi"], none) := by decide +kernel

example : observe (command bound ["list-keys", "-T", "two", "-F",
    "#{key_table}:#{key_string}:#{key_command}"]) =
    some (.ok, [bytes "two:y:display-message -p bye"], none) := by decide +kernel

example : observe (command bound ["list-keys", "-N", "-T", "one", "-P", "prefix"]) =
    some (.ok, [bytes "prefix x Alpha"], none) := by decide +kernel

example : observe (command bound ["list-keys", "-1", "-T", "one", "-F", "#{key_table}:#{key_string}"]) =
    some (.ok, [bytes "one:x"], none) := by decide +kernel

example : observe (command control ["switch-client", "-T", "one"] (some 0)) =
    some (.ok, [], none) := by decide +kernel

example : observe (command switched ["display-message", "-p", "#{client_key_table}"] (some 0)) =
    some (.ok, [bytes "one"], none) := by decide +kernel

example : observe (command switched ["list-keys", "-1", "-T", "one", "-F",
    "#{client_key_table}:#{key_repeat}:#{key_note}"] (some 0)) =
    some (.ok, [bytes "one:1:Alpha"], none) := by decide +kernel

example : observe (command switched ["switch-client", "-T", "missing"] (some 0)) =
    some (.error, [], some (bytes "table missing doesn't exist")) := by decide +kernel

example : observe (command unbound ["display-message", "-p", "#{client_key_table}"] (some 0)) =
    some (.ok, [bytes "root"], none) := by decide +kernel

example : observe (command unbound ["list-keys", "-T", "one"]) =
    some (.error, [], some (bytes "table one doesn't exist")) := by decide +kernel

example : observe (command (next unbound ["unbind-key", "-T", "two", "y"])
    ["list-keys", "-T", "two", "y"]) =
    some (.error, [], some (bytes "table two doesn't exist")) := by decide +kernel

end Tmuxspec.Server.Exec.KeysCases
