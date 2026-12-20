import Tmuxspec.Server.ExecSyncFixtureThm

namespace Tmuxspec.Server.Exec.DispositionRejectionCase

open Parse (bytes)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def fixture : Exe :=
  let requests : List Request := [
    .caller none (some (bytes "/tmp")) (some (bytes "/tmp")),
    .run none (["new-session", "-d", "-s", "survivor"].map bytes),
    .run none (["new-session", "-d", "-s", "victim"].map bytes),
    .client (bytes "/dev/pts/9") (some 1)]
  let exe := requests.foldl (fun exe req => (step exe req).1) syncFixtureBoot
  { exe with queue := { exe.queue with state := { exe.queue.state with nextSession := 0 } } }

def request : Request :=
  .run none (["kill-window", "-t", "victim:0"].map bytes)

def checkedReply : Reply := (step fixture request).2

def fixtureFrom (boot : Exe) : Exe :=
  let requests : List Request := [
    .caller none (some (bytes "/tmp")) (some (bytes "/tmp")),
    .run none (["new-session", "-d", "-s", "survivor"].map bytes),
    .run none (["new-session", "-d", "-s", "victim"].map bytes),
    .client (bytes "/dev/pts/9") (some 1)]
  let exe := requests.foldl (fun exe req => (step exe req).1) boot
  { exe with queue := { exe.queue with state := { exe.queue.state with nextSession := 0 } } }

def replyFrom (boot : Exe) : Reply := (step (fixtureFrom boot) request).2

theorem fixture_rows : fixture = fixtureFrom syncFixtureRowsBoot :=
  (rfl : fixture = fixtureFrom syncFixtureBoot).trans (congrArg fixtureFrom syncFixtureBoot_eq)

theorem checkedReply_rows : checkedReply = replyFrom syncFixtureRowsBoot :=
  (rfl : checkedReply = replyFrom syncFixtureBoot).trans (congrArg replyFrom syncFixtureBoot_eq)

theorem checked : checkedReply = .rejected .disposition := by
  have hit : (match checkedReply with
    | .rejected .disposition => true
    | _ => false) = true := by
    rw [checkedReply_rows]
    decide +kernel
  generalize checkedReply = reply at hit ⊢
  cases reply <;> try contradiction
  case rejected check => cases check <;> first | rfl | contradiction

theorem published :
    (let (next, reply) := executableStep fixture request
      match reply with
      | .command result _ => result.status == .ok &&
          (next.full.state.sessions.map Session.id == [0]) &&
          (next.full.state.clients.map (fun c => (c.name, c.session)) == [(bytes "/dev/pts/9", some 0)])
      | _ => false) = true := by
  rw [fixture_rows]
  decide +kernel

end Tmuxspec.Server.Exec.DispositionRejectionCase
