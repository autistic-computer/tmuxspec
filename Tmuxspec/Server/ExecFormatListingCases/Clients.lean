import Tmuxspec.Server.ExecFormatListingCases.Fixtures

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem lastSession_cleared_after_kill_case :
    replyView (run lastSessionSwitchedExe ["list-clients", "-F", "#{client_session}:#{client_last_session}"]).2 =
      some (.ok, [bytes "s1:s0"], none) ∧
    replyView (run lastSessionAfterKillExe ["list-clients", "-F", "#{client_session}:#{client_last_session}"]).2 =
      some (.ok, [bytes "s1:"], none) ∧
    replyView (run lastSessionAfterKillExe ["switch-client", "-l"] (some 0)).2 =
      some (.error, [], some (bytes "can't find last session")) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem list_clients_terminal_row_case :
    let full := noteState (attach canFailBaseExe "terminal" 0).queue
    let full := { full with state := { full.state with
      clients := full.state.clients.map fun c => { c with control := false } } }
    let lines := fun
      | Outcome.step result => some result.lines
      | _ => none
    lines (dispatch params full {}
      (["list-clients", "-F", "#{client_name}:#{session_name}"].map bytes)) =
        some [bytes "terminal:s0"] ∧
    lines (dispatch params full {}
      (["list-clients", "-f", "#{client_control_mode}"].map bytes)) = some [] := by
  refine ⟨by decide +kernel, by decide +kernel⟩

end Tmuxspec.Server.Exec.FormatListingCases
