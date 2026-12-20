import Tmuxspec.Server.ExecFormatListingCases.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem paneSizeTitleTie_case :
    let st := equalPanesExe.queue.state
    let full : Full := { state := st }
    ((windowById st 0).map fun w => paneSortHasTitleTie (Exec.given params full) st w (some .size)) = some true := by
  simp only [equalPanesExe, start, listingParams_checked]
  decide +kernel

theorem paneCreationNoTitleTie_case :
    let st := equalPanesExe.queue.state
    let full : Full := { state := st }
    ((windowById st 0).map fun w => paneSortHasTitleTie (Exec.given params full) st w (some .creation)) = some false := by
  simp only [equalPanesExe, start, listingParams_checked]
  decide +kernel

theorem paneSizeDistinctTitles_case :
    let stT := titledEqualPanesExe.queue.state
    let fullT : Full := { state := stT }
    ((windowById stT 0).map fun w => paneSortHasTitleTie (Exec.given params fullT) stT w (some .size)) = some false := by
  simp only [titledEqualPanesExe, equalPanesExe, start, listingParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.FormatListingCases
