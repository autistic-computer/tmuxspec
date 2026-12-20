import Tmuxspec.Server.ExecFormatListingCases.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem listSessions_grouped_lists_case :
    let exe := commands start
      [["new-session", "-d", "-s", "s0", "-n", "w0", "cat", "-"],
       ["new-session", "-d", "-s", "s1", "-t", "s0"]]
    let exe := attach (attach exe "c0" 0) "c1" 1
    let fmt := "#{session_name}|#{session_grouped}|#{session_group}|#{session_group_size}|" ++
      "#{session_group_attached}|#{session_group_attached_list}|#{session_group_list}"
    replyView (run exe ["list-sessions", "-O", "index", "-F", fmt]).2 =
      some (.ok, [bytes "s0|1|s0|2|2|c0,c1|s0,s1", bytes "s1|1|s0|2|2|c0,c1|s0,s1"], none) := by
  simp only [start, listingParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.FormatListingCases
