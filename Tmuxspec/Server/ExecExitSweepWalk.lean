import Tmuxspec.Server.ExecExitSweepFixtureThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384

set_option maxHeartbeats 8000000 in
theorem case_exit_sweep_walk_skip :
    let exe := commands sweepPair [session "solo" "w2", ["new-session", "-d", "-s", "twin", "-t", "spare"]]
    let exe := (step exe (.client (bytes "A") (some 0))).1
    let armed := run exe ["set-option", "-g", "destroy-unattached", "keep-group"]
    outsideReason armed.2 = some (bytes Clients.walkSkipFailure) := by
  rw [sweepPair_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
