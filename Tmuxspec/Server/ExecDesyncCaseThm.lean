import Tmuxspec.Server.ExecSyncFixtureRows
import Tmuxspec.Server.GroupsCounterexamples

namespace Tmuxspec.Server.Exec.DesyncCase

open Parse (bytes)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

def trace : List Request := [
  .caller none (some (bytes "/tmp")) (some (bytes "/tmp")),
  .run none (["new-session", "-d", "-s", "s1", "-t", "g"].map bytes),
  .run none (["new-window", "-t", "s1"].map bytes),
  .run none (["new-session", "-d", "-s", "g"].map bytes),
  .run none (["new-session", "-d", "-t", "g", "-s", "s3"].map bytes),
  .run none (["new-session", "-d", "-s", "victim"].map bytes),
  .client (bytes "/dev/pts/9") (some 3)]

def exe : Exe := trace.foldl (fun exe req => (step exe req).1) syncFixtureRowsBoot

def ok (candidate : Outcome) (stepped : Exe × Reply) : Prop :=
  (match candidate with
    | .step result => result.status == .ok &&
        (sessionById result.full.state 3).isNone &&
        !Groups.isSynchronized result.full.state
    | _ => false) = true ∧
  (let (next, reply) := stepped
    match reply with
    | .command result _ => result.status == .ok &&
        (sessionById next.full.state 3).isNone && !Groups.isSynchronized next.full.state
    | _ => false) = true

theorem checks :
    let argv := ["kill-window", "-t", "victim:0"].map bytes
    ok (dispatchCandidate exe.params exe.full {} argv) (executableStep exe (.run none argv)) := by
  dsimp only
  unfold ok
  decide +kernel

end Tmuxspec.Server.Exec.DesyncCase
