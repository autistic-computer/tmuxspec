import Tmuxspec.Server.ExecExitSweepFixtureThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384

set_option maxHeartbeats 8000000 in
theorem case_exit_sweep_locked_client :
    let exe := (step sweepPair (.client (bytes "T") (some 1) true { control := false })).1
    let locked := run exe ["lock-session", "-t", "spare"]
    let armed := run locked.1 ["set-option", "-t", "spare", "destroy-unattached", "on"]
    replyView locked.2 = some (.ok, [], none) ∧
    outsideReason armed.2 = some (bytes exitClientFailure) := by
  rw [sweepPair_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
