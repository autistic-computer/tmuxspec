import Tmuxspec.Server.ExecExitSweepFixtureThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384

def lossNotes : Reply → List (Nat × Bytes)
  | .command _ notices => notices
  | _ => []

set_option maxHeartbeats 8000000 in
theorem case_loss_while_other_waits :
    let exe := (step (step (step sweepPair (.notes true)).1 (.client (bytes "A") (some 0))).1
      (.client (bytes "B") (some 1))).1
    let waiting := step exe (.text (some 0) (bytes "kill-window -t spare:0 ; wait-for x ; display-message -p after"))
    waiting.1.full.state.clients.map Client.name = [bytes "A"] ∧
      (0, bytes "%client-detached B") ∈ lossNotes waiting.2 := by
  rw [sweepPair_checked]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem case_loss_pending_job :
    let exe := (step sweepPair (.client (bytes "A") (some 1))).1
    let armed := run exe ["kill-session", "-t", "spare", ";",
      "run-shell", "-b", "-d", "1", "-t", "main", "-C", "set-option -g @x 1"]
    outsideReason armed.2 = some (bytes lossJobFailure) := by
  rw [sweepPair_checked]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem case_loss_pane_wait :
    let exe := (step sweepPair (.client (bytes "A") (some 1))).1
    let waiting := step exe (.text (some 0) (bytes "split-window -W -d -t main cat -"))
    let killed := run waiting.1 ["kill-session", "-t", "spare"]
    outsideReason killed.2 = none ∧ killed.1.full.state.clients.map Client.name = [] ∧
      killed.1.queue.queue.eventWaiters.isEmpty = true ∧ killed.1.queue.queue.queues.all (·.2.isEmpty) = true := by
  rw [sweepPair_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
