import Tmuxspec.Server.ExecExitSweepFixtureThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384

set_option maxHeartbeats 8000000 in
theorem case_exit_sweep_pending_job :
    let armed := run sweepPair ["set-option", "-t", "spare", "destroy-unattached", "on", ";",
      "run-shell", "-b", "-d", "1", "-t", "main", "-C", "set-option -g @x 1"]
    let plain := run sweepPair ["set-option", "-t", "spare", "destroy-unattached", "on"]
    outsideReason armed.2 = some (bytes exitJobFailure) ∧
    (plain.1.full.state.sessions.map Session.name, replyView plain.2) =
      ([bytes "main"], some (.ok, [], none)) := by
  rw [sweepPair_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
