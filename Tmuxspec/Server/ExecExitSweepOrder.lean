import Tmuxspec.Server.ExecExitSweepFixtureThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384

set_option maxHeartbeats 8000000 in
theorem case_exit_sweep_exit_order :
    let exe := (step sweepPair (.client (bytes "A") (some 0))).1
    let exe := (step exe (.client (bytes "B") (some 1))).1
    let armed := run exe ["detach-client", "-t", "B", ";",
      "set-option", "-t", "spare", "destroy-unattached", "on"]
    outsideReason armed.2 = some (bytes exitOrderFailure) := by
  rw [sweepPair_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
