import Tmuxspec.Server.ExecSyncFixtureRows
import Tmuxspec.Server.GroupsCounterexamples

namespace Tmuxspec.Server.Exec

open Parse (bytes)

def groupCollisionTrace : List Request := [
  .caller none (some (bytes "/tmp")) (some (bytes "/tmp")),
  .run none (["new-session", "-d", "-s", "s1", "-t", "g"].map bytes),
  .run none (["new-window", "-t", "s1"].map bytes),
  .run none (["new-session", "-d", "-s", "g"].map bytes),
  .run none (["new-session", "-d", "-t", "g", "-s", "s3"].map bytes)]

def groupedNewSessionTrace : List Request := [
  .caller none (some (bytes "/tmp")) (some (bytes "/tmp")),
  .run none (["new-session", "-d", "-s", "a"].map bytes),
  .run none (["new-session", "-d", "-t", "a", "-s", "b"].map bytes)]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem groupCollisionTrace_rows_not_synchronized :
    Groups.isSynchronized
      (groupCollisionTrace.foldl (fun exe req => (step exe req).1) syncFixtureRowsBoot).full.state = false := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem groupedNewSessionTrace_rows_checks :
    let st := (groupedNewSessionTrace.foldl (fun exe req => (step exe req).1) syncFixtureRowsBoot).full.state
    (st.sessions.any (·.group.isSome) && Groups.isSynchronized st) = true := by
  decide +kernel

end Tmuxspec.Server.Exec
