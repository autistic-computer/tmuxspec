import Tmuxspec.Server.ExecFormatListingCases.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem listWindows_all_paneFields_case :
    let exe := commands start
      [["new-session", "-d", "-s", "s0", "-n", "w0", "-x", "80", "-y", "24", "cat", "-"],
       ["split-window", "-h", "-t", "s0:0", "cat", "-"],
       ["new-session", "-d", "-s", "s1", "-n", "w1", "-x", "80", "-y", "24", "cat", "-"]]
    let exe := attach exe "c0" 0
    let exe := (run exe ["refresh-client", "-C", "90x30"] (some 0)).1
    let fmt := "#{session_name}:#{window_name}:#{window_format}:#{pane_format}:" ++
      "#{pane_id}:#{pane_active}:#{client_width}"
    replyView (run exe ["list-windows", "-a", "-F", fmt]).2 =
      some (.ok, [bytes "s0:w0:1:0:%1:1:80", bytes "s1:w1:1:0:%2:1:80"], none) ∧
    replyView (run exe ["list-windows", "-a", "-F", fmt] (some 0)).2 =
      some (.ok, [bytes "s0:w0:1:0:%1:1:90", bytes "s1:w1:1:0:%2:1:90"], none) := by
  simp only [start, listingParams_checked]
  exact ⟨by decide +kernel, by decide +kernel⟩

end Tmuxspec.Server.Exec.FormatListingCases
