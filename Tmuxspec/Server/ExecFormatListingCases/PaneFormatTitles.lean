import Tmuxspec.Server.ExecFormatListingCases.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem paneDistinctTitlesFormat_case :
    let stT := titledEqualPanesExe.queue.state
    let fullT : Full := { state := stT }
    let cmdSize := parsedCmd ["list-panes", "-a", "-O", "size", "-r", "-F", "#{pane_id}"]
    let t0 : Find.FindState := { session := some 0, link := some ⟨0, 0⟩, window := some 0, pane := some 0 }
    (givenForCommand params fullT {} cmdSize).expand stT {} t0 (bytes "#{pane_id}") = some (bytes "%0") := by
  simp only [titledEqualPanesExe, equalPanesExe, start, listingParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.FormatListingCases
