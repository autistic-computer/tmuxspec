import Tmuxspec.Server.ExecFormatListingCases.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem listWindows_floating_size_order_case :
    let exe := commands start
      [["new-session", "-d", "-s", "s0", "-n", "w0", "-x", "80", "-y", "24", "cat", "-"],
       ["new-window", "-d", "-t", "s0", "-n", "w1", "cat", "-"],
       ["resize-window", "-t", "s0:1", "-x", "40", "-y", "10"],
       ["new-pane", "-d", "-E", "-t", "s0:1"]]
    replyView (run exe ["list-windows", "-t", "$0", "-O", "size", "-F", "#{window_name}"]).2 =
      some (.ok, [bytes "w1", bytes "w0"], none) ∧
    replyView (run exe ["list-windows", "-t", "$0", "-O", "size", "-r", "-F", "#{window_name}"]).2 =
      some (.ok, [bytes "w0", bytes "w1"], none) := by
  simp only [start, listingParams_checked]
  exact ⟨by decide +kernel, by decide +kernel⟩

end Tmuxspec.Server.Exec.FormatListingCases
