import Tmuxspec.Server.ExecExitSweepFixtureThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384

set_option maxHeartbeats 8000000 in
theorem case_exit_sweep_disconnect :
    let exe := (step sweepPair (.client (bytes "A") (some 1))).1
    let armed := run exe ["set-option", "-t", "spare", "destroy-unattached", "on"]
    let gone := (step armed.1 (.disconnect 0)).1
    armed.1.full.state.sessions.map Session.name = [bytes "main", bytes "spare"] ∧
    gone.full.state.sessions.map Session.name = [bytes "main"] := by
  rw [sweepPair_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
