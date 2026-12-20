import Tmuxspec.Server.ExecExitSweepFixtureThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384

set_option maxHeartbeats 8000000 in
theorem case_loss_timer_job :
    let exe := (step sweepPair (.client (bytes "A") (some 1))).1
    let armed := run exe ["kill-session", "-t", "spare", ";",
      "run-shell", "-b", "-t", "main", "-C", "set-option -g @x 1"]
    let shown := run armed.1 ["show-options", "-gv", "@x"]
    outsideReason armed.2 = none ∧ armed.1.full.state.clients.map Client.name = [] ∧
      replyView shown.2 = some (.ok, [bytes "1"], none) := by
  rw [sweepPair_checked]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem case_loss_second_job :
    let exe := (step sweepPair (.client (bytes "A") (some 1))).1
    let armed := run exe ["kill-session", "-t", "spare", ";",
      "run-shell", "-t", "main", "-C", "run-shell -C 'set-option -g @x 1'"]
    outsideReason armed.2 = some (bytes lossJobFailure) := by
  rw [sweepPair_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
