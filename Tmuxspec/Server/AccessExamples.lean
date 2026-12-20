import Tmuxspec.Server.Access
import Tmuxspec.Server.LocksExamples

namespace Tmuxspec.Server.Access.Examples

open Parse (bytes)
open Locks.Examples (Input plain Reply ok error parse observed scene a b)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def owner : String := "dev"

def users : List (Nat × Bytes) :=
  [(0, bytes "root"), (2, bytes "daemon"), (1000, bytes owner), (65534, bytes "nobody")]

def groups : List (Nat × Bytes) :=
  [(0, bytes "root"), (1000, bytes owner), (65534, bytes "nobody")]

def byName (names : List (Nat × Bytes)) (name : Bytes) : Option (Nat × Bytes) :=
  names.find? (·.2 == name)

def given : Given :=
  { Locks.Examples.given with
    aclUserByName := byName users
    aclGroupByName := byName groups
    aclUserById := fun id => users.lookup id
    aclGroupById := fun id => groups.lookup id }

def start : State :=
  initializeAcl (scene [{ a with uid := 1000, peerGid := some 1000 },
    { b with uid := 1000, peerGid := some 1000, flags := [bytes "read-only", bytes "ignore-size"] }]) 1000

inductive Action where
  | command (input : Input)
  | readOnly

def Action.source : Action → String
  | .command input => input.source
  | .readOnly => "display-message -p '#{client_readonly}'"

def invoke (st : State) (i : Nat) (input : Input) : State × Reply :=
  match parse input with
  | .error err => (st, err)
  | .ok cmd =>
    let inv : Invocation := { client := some i }
    match run given st inv cmd with
    | none => (st, error "unhandled")
    | some result =>
      let step := result.step inv
      (step.state, observed step)

def observe (st : State) (i : Nat) : Action → State × Reply
  | .command input => invoke st i input
  | .readOnly =>
    (st, ok [if (st.clients[i]?).any (fun c => Clients.clientHas c "read-only") then "1" else "0"])

def accessCases : List (Nat × Action × Reply) :=
  let listing := "dev (U,W)"
  [ (0, .command (plain ["server-access"]), error "missing user or group argument")
  , (0, .command (plain ["server-access", "-adgrw"]), error "missing user or group argument")
  , (0, .command (plain ["server-access", "-l"]), ok [listing])
  , (0, .command (plain ["server-access", "-adglrw", "ignored"]), ok [listing])
  , (0, .command (plain ["server-access", "-adrw", "dev"]), error "dev owns the server, can't change access")
  , (0, .command (plain ["server-access", "-d", "root"]), error "root owns the server, can't change access")
  , (0, .command (plain ["server-access", "-a", "#{l:missing}"]), error "unknown user: missing")
  , (0, .command (plain ["server-access", "-ag", "missing"]), error "unknown group: missing")
  , (0, .command (plain ["server-access", "-a", "2"]), error "unknown user: 2")
  , (0, .command (plain ["server-access", "-adgrw", "dev"]), error "-a and -d cannot be used together")
  , (0, .command (plain ["server-access", "-grw", "dev"]), error "-r and -w cannot be used together")
  , (0, .command (plain ["server-access", "-dg", "dev"]), error "group dev not found")
  , (0, .command (plain ["server-access", "-g", "dev"]), ok [])
  , (1, .command (plain ["server-access", "-l"]), ok [listing])
  , (0, .command (plain ["server-access", "-ag", "dev"]), ok [])
  , (1, .readOnly, ok ["1"])
  , (0, .command (plain ["server-access", "-l"]), ok [listing, "dev (G,W)"])
  , (0, .command (plain ["server-access", "-gr", "dev"]), ok [])
  , (1, .readOnly, ok ["0"])
  , (0, .command (plain ["server-access", "-l"]), ok [listing, "dev (G,R)"])
  , (0, .command (plain ["server-access", "-agw", "dev"]), error "group dev is already added")
  , (0, .command (plain ["server-access", "-gw", "dev"]), ok [])
  , (0, .command (plain ["server-access", "-l"]), ok [listing, "dev (G,W)"])
  , (0, .command (plain ["server-access", "-dgw", "dev"]), ok [])
  , (0, .command (plain ["server-access", "-l"]), ok [listing])
  , (0, .command (plain ["server-access", "-gr", "dev"]), ok [])
  , (0, .command (plain ["server-access", "-ar", "daemon"]), ok [])
  , (0, .command (plain ["server-access", "-aw", "nobody"]), ok [])
  , (0, .command (plain ["server-access", "-ag", "root"]), ok [])
  , (0, .command (plain ["server-access", "-l"]), ok ["daemon (U,R)", listing, "nobody (U,W)", "root (G,W)", "dev (G,R)"])
  , (0, .command (plain ["server-access", "-dw", "daemon"]), ok [])
  , (0, .command (plain ["server-access", "-d", "nobody"]), ok [])
  , (0, .command (plain ["server-access", "-dg", "root"]), ok [])
  , (0, .command (plain ["server-access", "-dg", "dev"]), ok [])
  , (0, .command (plain ["server-access", "-l"]), ok [listing])
  , (0, .command (plain ["server-access", "-t", "a"]), error "parse error: command server-access: unknown flag -t")
  , (0, .command (plain ["server-access", "a", "b"]), error "parse error: command server-access: too many arguments (need at most 1)")
  , (0, .command ⟨["server-access", "-a"], some ["list-sessions"]⟩, error "parse error: command server-access: argument 1 must be \"string\"") ]

def replies (st : State) (cases : List (Nat × Action × Reply)) : List Reply :=
  match cases with
  | [] => []
  | (i, cmd, _) :: rest =>
    let (next, reply) := observe st i cmd
    reply :: replies next rest

example : (invoke start 0 (plain ["server-access"])).2 =
    error "missing user or group argument" := by decide +kernel

example : (invoke start 0 (plain ["server-access", "-adrw", "dev"])).2 =
    error "dev owns the server, can't change access" := by decide +kernel

example : (invoke start 0 (plain ["server-access", "-ag", "missing"])).2 =
    error "unknown group: missing" := by decide +kernel

example : (invoke start 0 (plain ["server-access", "-a", "#{l:missing}"])).2 =
    error "unknown user: missing" := by decide +kernel

example : (invoke start 0 (plain ["server-access", "-adgrw", "dev"])).2 =
    error "-a and -d cannot be used together" := by decide +kernel

def matched : State :=
  let st := start
  { st with accessList := put st.accessList (group 1000) true }

def foreignClient : Client :=
  { name := bytes "foreign", session := some 0, uid := 2, peerGid := some 1000 }

example :
    let rejected := admit matched { foreignClient with uid := 4294967295 }
    rejected.accessExit = some denial ∧ rejected.returnCode = 1 ∧
      Clients.clientHas (admit matched foreignClient) "read-only" = true ∧
      Clients.clientHas (admit matched { foreignClient with uid := 1000, peerGid := none })
        "read-only" = false := by decide +kernel

example :
    let guest := admit matched foreignClient
    let st := Clients.recount { matched with clients := [guest] }
    let after := (invoke st 0 (plain ["server-access", "-dg", "dev"])).1
    (after.clients[0]?).bind Client.accessExit = some denial ∧
      (after.clients[0]?).map Client.returnCode = some 0 ∧
      exits after = [(0, bytes "%exit access not allowed")] ∧
      (finishExits after).state.clients = [] := by decide +kernel

example :
    let c := { a with flags := [bytes "read-only"] }
    let cmd := (parse (plain ["server-access", "-l"])).toOption.getD default
    authorize c false [cmd] = .error (bytes "client is read-only") ∧
      authorize c true [cmd] = .ok () := by decide +kernel

def reviewClients : List Client :=
  [{ a with uid := 1000, peerGid := some 1000 },
   { foreignClient with session := some 1, flags := [bytes "read-only", bytes "ignore-size"] }]

def reviewRoundTrip (groupReadonly : Bool) : Bool × Bool × Option Bytes :=
  let st := { start with
    clients := reviewClients
    accessList := put start.accessList (group 1000) groupReadonly }
  let flag := fun (state : State) => (state.clients[1]?).any (fun c => Clients.clientHas c "read-only")
  let first := (invoke st 0 (plain ["server-access", "-a", "daemon"])).1
  let last := (invoke first 0 (plain ["server-access", "-d", "daemon"])).1
  (flag first, flag last, last.clients[1]?.bind Client.accessExit)

example : reviewRoundTrip false = (true, false, none) := by decide +kernel
example : reviewRoundTrip true = (true, true, none) := by decide +kernel

def reviewLockCounts : Option (Nat × Nat × Bool × Bool × Bool) := do
  let st := { start with
    clients := reviewClients
    accessList := put start.accessList (user 2) false }
  let removed := (invoke st 0 (plain ["server-access", "-d", "daemon"])).1
  let locked ← Locks.Examples.lockTerminal removed (plain ["lock-server"])
  let resized := Locks.withResize locked (Locks.resize Locks.Examples.given)
  let count := fun (state : State) => ((sessionById state 1).map Session.attached).getD 0
  return (count removed, count resized.reply.change.state, locked.recalculate,
    (removed.clients[1]?).any Client.countedExit,
    (resized.reply.change.state.clients[1]?).any Client.countedExit)

example : reviewLockCounts = some (1, 0, true, false, true) := by decide +kernel

end Tmuxspec.Server.Access.Examples
