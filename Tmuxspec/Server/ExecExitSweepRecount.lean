import Tmuxspec.Server.ExecExitSweepFixtureThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384

set_option maxHeartbeats 8000000 in
theorem case_exit_sweep_recounted_order :
    let exe := (step sweepPair (.client (bytes "A") (some 0))).1
    let exe := (step exe (.client (bytes "B") (some 1))).1
    let exe := (step exe (.notes true)).1
    let (next, reply) := run exe ["detach-client", "-t", "B", ";",
      "set-option", "-t", "spare", "destroy-unattached", "on"] (some 0)
    (next.full.state.sessions.map Session.name, auditNotes reply) =
      ([bytes "main"],
        [(0, bytes "%begin 0 5 0"), (0, bytes "%end 0 5 0"), (0, bytes "%begin 0 6 0"),
          (0, bytes "%end 0 6 0"), (0, bytes "%sessions-changed"), (0, bytes "%unlinked-window-close @1"),
          (0, bytes "%client-detached B"), (1, bytes "%exit")]) := by
  rw [sweepPair_checked]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem case_exit_sweep_quiet_order :
    let exe := (step sweepPair (.client (bytes "A") (some 0))).1
    let exe := (step exe (.client (bytes "B") (some 1))).1
    let exe := (step exe (.notes true)).1
    let armed := run exe ["set-option", "-t", "spare", "destroy-unattached", "on"] (some 0)
    let (next, reply) := run armed.1 ["detach-client", "-t", "B", ";", "display-message", "-p", "x"] (some 0)
    (next.full.state.sessions.map Session.name, auditNotes reply) =
      ([bytes "main"],
        [(0, bytes "%begin 0 6 0"), (0, bytes "%end 0 6 0"), (0, bytes "%begin 0 7 0"),
          (0, bytes "%end 0 7 0"), (0, bytes "%client-detached B"), (0, bytes "%sessions-changed"),
          (0, bytes "%unlinked-window-close @1"), (1, bytes "%exit")]) := by
  rw [sweepPair_checked]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem case_exit_sweep_stale_eligible :
    let exe := (step sweepPair (.client (bytes "A") (some 0))).1
    let exe := (step exe (.client (bytes "B") (some 1))).1
    let exe := commands exe [session "other" "w2"]
    let armed := run exe ["set-option", "-t", "other", "destroy-unattached", "on"] (some 0)
    let quiet := run armed.1 ["detach-client", "-t", "B", ";", "display-message", "-p", "x"] (some 0)
    outsideReason armed.2 = none ∧ outsideReason quiet.2 = some (bytes exitOrderFailure) := by
  rw [sweepPair_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
