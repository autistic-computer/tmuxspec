import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open CoverageScenes
open Parse (bytes)

def isOutsideReply (reason : Bytes) : Reply → Bool
  | .outside actual => actual == reason
  | _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem detach_client_keeps_queued_reply :
    let exe : Exe := ⟨params, queued clients, queueInputs⟩
    let (next, reply) := step exe (.text (some 0) (bytes "detach-client; display-message -p later"))
    (match reply with
    | .command result _ => result.status == .ok && result.lines == [bytes "later"]
    | _ => false) &&
      (next.queue.state.clients.map Client.name == (exe.queue.state.clients.drop 1).map Client.name) := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem kill_session_notifies_detach_after_queued_reply :
    let start := ExclusionFixtures.exclClients
    let full := ((addClient start (bytes "client-40002") (some 1)).map Prod.fst).getD start
    let exe : Exe := ⟨ExclusionFixtures.exclParams, queued full, { queueInputs with notes := true }⟩
    let reply := (step exe (.text (some 1) (bytes "kill-session -t main; display-message -p later"))).2
    (match reply with
    | .command result notes =>
      let lines := notes.filterMap fun (client, line) => if client == 1 then some line else none
      let detached := bytes "%client-detached client-40001"
      result.lines == [bytes "later"] && lines.contains detached &&
        (lines.takeWhile (· != detached)).countP (fun line => (bytes "%end ").isPrefixOf line) == 2
    | _ => false) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
example :
    let exe : Exe := ⟨{ params with paneHasMode := fun _ => true }, queued single, queueInputs⟩
    let (next, reply) := step exe
      (.text none (bytes "set-environment -g REVIEW_PREFIX recorded; send-keys -X cancel"))
    isOutsideReply (bytes "mode command") reply &&
      (next.queue.queue.env.vars == exe.queue.queue.env.vars) := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
example :
    let before := CoverageScenes.split
    let updated := setup before ["set-environment", "-gF", "-t", "%0", "R", "#{pane_id}"]
    let reply := dispatch params updated {} (["show-environment", "-g", "R"].map bytes)
    (before.state.windows.head?.map (·.focus.active)) = some 1 ∧
    (match reply with
    | .step result => result.lines
    | _ => []) = [bytes "R=%0"] := by decide +kernel

end Tmuxspec.Server.Exec
