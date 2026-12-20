import Tmuxspec.Server.Locks
import Tmuxspec.Server.BaseExample
import Tmuxspec.Parse.Parser

namespace Tmuxspec.Server.Locks.Examples

open Parse (bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

abbrev Reply := Bool × List String

def ok (lines : List String := []) : Reply := (true, lines)

def error (message : String) : Reply := (false, [message])

def text (raw : Bytes) : String := String.ofList (raw.map fun b => Char.ofNat b.toNat)

def observed (step : Step) : Reply :=
  match step.status with
  | .ok => ok (step.lines.map text)
  | .error => (false, step.error.toList.map text)
  | .outside why => error ("outside " ++ text why)

structure Input where
  argv : List String
  commands : Option (List String) := none
deriving DecidableEq, Repr

def plain (argv : List String) : Input := ⟨argv, none⟩

def Input.source (input : Input) : String :=
  let quote := fun word => "'" ++ word ++ "'"
  let argv := String.intercalate " " (input.argv.map quote)
  input.commands.elim argv (fun nested =>
    argv ++ " { " ++ String.intercalate " " (nested.map quote) ++ " }")

def parse (input : Input) : Except Reply Parse.Cmd := do
  let argv := input.argv.map (Parse.Value.text ∘ bytes)
  let build := fun words => Parse.parseCmd Parse.table 0 0 words |>.mapError
    (fun cause => error ("parse error: " ++ text cause))
  match input.commands with
  | none => build argv
  | some nested =>
    let cmd ← build (nested.map (Parse.Value.text ∘ bytes))
    build (argv ++ [.block [cmd]])

def given : Given :=
  let option : Options.Row := {(default : Options.Row) with session := true }
  { workedGiven with catalog := ⟨#[
      { option with name := bytes "lock-command", type := .string, defaultStr := some (bytes "lock -np") },
      { option with name := bytes "lock-after-time", type := .number, defaultNum := 0 },
      { option with name := bytes "window-size", type := .number, session := false, window := true, defaultNum := 3 }], []⟩ }

def window (id : Nat) : Window :=
  let layout := { Layout.init 80 24 with root := .pane id 80 24 }
  { id, name := bytes "cat", layout, focus := Focus.init layout, panes := [paneWithProcess given id] }

def a : Client := { name := bytes "CONTROL_A", session := some 0 }

def b : Client := { name := bytes "CONTROL_B", session := some 1 }

def terminal : Client :=
  { name := bytes "/dev/pts/42", tty := bytes "/dev/pts/42", session := some 1, control := false }

def scene (clients : List Client := [a, b]) : State :=
  Clients.recount { workedState with
    clients, sessions := [workedSession 0 "a" 0 0 1, workedSession 1 "b" 0 1 2,
      workedSession 2 "empty" 0 2 3]
    windows := [window 0, window 1, window 2]
    marked := none, clock := 3 }

def invoke (st : State) (issuer : Option Nat) (input : Input) : Reply :=
  match parse input with
  | .error err => err
  | .ok cmd =>
    let inv : Invocation := { client := issuer }
    ((run given st inv cmd).map fun out => observed (out.step inv)).getD (error "unhandled")

def controlCases : List (Input × Reply) :=
  [ (plain ["lock-server"], ok [])
  , (plain ["lock"], ok [])
  , (plain ["lock-session"], ok [])
  , (plain ["lock-session", "-t", "a"], ok [])
  , (plain ["locks", "-t", "b"], ok [])
  , (plain ["lock-session", "-t", "empty"], ok [])
  , (plain ["lock-session", "-t", "$1"], ok [])
  , (plain ["lock-session", "-t", "@"], ok [])
  , (plain ["lock-session", "-t", "@1"], ok [])
  , (plain ["lock-session", "-t", "%1"], ok [])
  , (plain ["lock-session", "-t", "b:0.0"], ok [])
  , (plain ["lock-session", "-t", "=missing"], error "can't find session: missing")
  , (plain ["lock-session", "-t", "@999999"], error "can't find window: @999999")
  , (plain ["lock-session", "-t", "%999999"], error "can't find pane: %999999")
  , (⟨["lock-session", "-t"], some ["marked"]⟩, error "parse error: unknown command: marked")
  , (plain ["lock-session", "-t", "{marked}"], error "no marked target")
  , (plain ["lock-client"], ok [])
  , (plain ["lockc", "-t", "CONTROL_B:"], ok [])
  , (plain ["lock-client", "-t", ":"], error "can't find client: ")
  , (plain ["lock-client", "-t", "missing:"], error "can't find client: missing")
  , (plain ["lock-client", "-t", "missing::"], error "can't find client: missing:")
  , (plain ["lock-client", "-t"], error "parse error: command lock-client: -t expects an argument")
  , (plain ["lock-server", "arg"], error "parse error: command lock-server: too many arguments (need at most 0)") ]

example : controlCases.all (fun (cmd, want) => invoke (scene [a, b]) (some 0) cmd == want) =
    true := by decide +kernel

def cliCases : List (List String × Reply) :=
  [ (["lock-client"], error "no current client")
  , (["lock-session"], ok [])
  , (["lock-session", "-t", "@"], error "no current client")
  , (["lock-server"], ok [])
  , (["lock-client", "-t", "not-attached:"], error "can't find client: not-attached") ]

example : (cliCases.map (fun (args, _) => invoke (scene []) none (plain args))) =
    cliCases.map Prod.snd := by decide +kernel

def terminalScene (command : Bytes) : State :=
  Sessions.putOption (scene [a, b, terminal]) (.session 1) "lock-command" (.string command)

def lockTerminal (st : State) (input : Input) : Option (Result st) :=
  (parse input).toOption.bind (run given st { client := some 0 })

def counts (st : State) : List Nat := st.sessions.map Session.attached

def terminalCounts (st : State) (input : Input) : Option (Reply × List Nat × List Nat) := do
  let out ← lockTerminal st input
  let locked := out.reply.change.state
  let woke := unlock given locked 2 12 true
  return (observed (out.step {}), counts locked, counts woke.reply.change.state)

example : (lockTerminal (scene [a, b]) (plain ["lock-session", "-t", "b"])).any
    (fun out => out.reply.status == .ok && out.reply.current.isNone) = true := by decide +kernel

example : terminalCounts (terminalScene (bytes "sleep 3")) (plain ["lock-session", "-t", "b"]) =
    some (ok [], [1, 1, 0], [1, 2, 0]) := by decide +kernel

example : terminalCounts (terminalScene (bytes "sleep 3")) (plain ["lockc", "-t", "pts/42:"]) =
    some (ok [], [1, 1, 0], [1, 2, 0]) := by decide +kernel

example : terminalCounts (terminalScene []) (plain ["lock-client", "-t", "/dev/pts/42"]) =
    some (ok [], [1, 2, 0], [1, 2, 0]) := by decide +kernel

example : ((lockTerminal (terminalScene (bytes "sleep 3")) (plain ["lock-server"])).map
    (·.terminal)) = some [(2, .stop), (2, .smcup), (2, .clear), (2, .e3),
      (2, .lock (bytes "sleep 3" ++ [0]))] := by decide +kernel

example : (lockOne terminal (List.replicate capacity 120)).lockRequest = none := by
  decide +kernel

example : (lockOne terminal (List.replicate (capacity - 1) 120)).lockRequest.map List.length =
    some capacity := by decide +kernel

example :
    let st := Sessions.putOption (terminalScene (bytes "sleep 3")) (.session 1)
      "lock-after-time" (.number 1)
    let armed := (activity given st 1 10).state
    let locked := (expire given armed 1 11).reply.change.state
    (sessionById armed 1).bind Session.lockDeadline = some 11 ∧
      counts locked = [1, 1, 0] ∧
      counts (unlock given locked 2 12 true).reply.change.state = [1, 2, 0] := by decide +kernel

end Tmuxspec.Server.Locks.Examples
