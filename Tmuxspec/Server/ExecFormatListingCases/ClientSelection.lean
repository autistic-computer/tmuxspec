import Tmuxspec.Server.ExecFormatListingCases.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem displayMessage_canFail_clientSelection_case :
    replyView (run canFailBaseExe ["display-message", "-p", "-t", "s0:99.0", "#{client_width}"]).2 =
      some (.ok, [bytes ""], none) ∧
    replyView (run canFailClientsExe
      ["display-message", "-p", "-t", "s0:99.0",
        "#{client_session}|#{client_control_mode}|#{client_width}|#{session_active}"] (some 0)).2 =
      some (.ok, [bytes "s0|1|80|1"], none) ∧
    replyView (run canFailClientsExe
      ["display-message", "-p", "-t", "s1:99.0", "#{client_width}"] (some 0)).2 =
      some (.ok, [bytes "100"], none) := by
  simp only [canFailClientsExe, canFailBaseExe, start, listingParams_checked]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

end Tmuxspec.Server.Exec.FormatListingCases
