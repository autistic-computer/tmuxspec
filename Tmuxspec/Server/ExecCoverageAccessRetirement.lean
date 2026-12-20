import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def accessRetirementParams : Params :=
  { retirementParams with
    serverUid := 1000
    aclUserByName := fun name => if name == bytes "guest" then some (1001, bytes "guest") else none
    aclUserById := fun id => if id == 1001 then some (bytes "guest") else none }

def qAddGuestClient (q : QueueState) (name : String) (session : Option Nat) : QueueState :=
  match addClient (noteState q) (bytes name) session true { uid := some 1001 } with
  | some (next, _) => { q with state := next.state, keys := next.keys }
  | none => q

theorem qAddGuestClient_reachable {params : Params} {q : QueueState} (name : String)
    (session : Option Nat) (h : Reachable params (noteState q)) :
    Reachable params (noteState (qAddGuestClient q name session)) := by
  unfold qAddGuestClient
  cases hAdd : addClient (noteState q) (bytes name) session true { uid := some 1001 } with
  | none => exact h
  | some pair => exact Reachable.queueClient h hAdd

def qAccessRetiringPair : QueueState :=
  let start := queued (initial accessRetirementParams)
  let main := qStep accessRetirementParams baseQInputs start none ["new-session", "-d", "-s", "main"]
  let allowed := qStep accessRetirementParams baseQInputs main none ["server-access", "-a", "guest"]
  let first := qAddGuestClient allowed "guest-1" (some 0)
  qAddGuestClient first "guest-2" (some 0)

theorem qAccessRetiringPair_reach :
    Reachable accessRetirementParams (noteState qAccessRetiringPair) :=
  qAddGuestClient_reachable "guest-2" (some 0)
    (qAddGuestClient_reachable "guest-1" (some 0)
      (qStep_reachable (qStep_reachable Reachable.boot rfl) rfl))

theorem excl_server_access_retirement_order :
    ExclusionWitness "server-access" "client retirement order" :=
  queued_of_check qAccessRetiringPair_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["server-access", "-d", "guest"].map bytes)
    (by decide +kernel)

end Tmuxspec.Server.Exec
