import Tmuxspec.Server.ExecFormatListingCases.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem listSessions_formatScratch_case :
    replyView (run canFailBaseExe ["list-sessions", "-O", "index", "-r", "-F",
      "#{session_name}:#{S:#{session_name};}"]).2 =
      some (.ok, [bytes "s1:s0;s1;", bytes "s1:s0;s1;"], none) := by
  simp only [canFailBaseExe, start, listingParams_checked]
  decide +kernel

theorem listSessions_rejectedFilterScratch_case :
    replyView (run canFailBaseExe ["list-sessions", "-O", "index", "-r", "-f",
      "#{&&:#{S:#{session_name}},#{==:#{line},1}}", "-F", "#{session_name}"]).2 =
      some (.ok, [bytes "s1"], none) := by
  simp only [canFailBaseExe, start, listingParams_checked]
  decide +kernel

theorem listSessions_line_scope_case :
    replyView (run canFailBaseExe ["list-sessions", "-f", "#{l:#{line}}", "-F",
      "#{session_name}:#{line}|#{l:#{line}}|#{?line,t,f}|#{W:[#{line}:#{loop_index}]}|#{line}"]).2 =
      some (.ok, [bytes "s0:0|#{line}|f|[:0]|0", bytes "s1:1|#{line}|t|[:0]|1"], none) := by
  simp only [canFailBaseExe, start, listingParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.FormatListingCases
