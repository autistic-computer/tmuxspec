import Tmuxspec.Server.ExecFormatListingCases.PaneTies
import Tmuxspec.Server.ExecFormatListingCases.PaneFormatTies
import Tmuxspec.Server.ExecFormatListingCases.PaneFormatTitles

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem listPanes_size_titleTie_outside_case :
    let st := equalPanesExe.queue.state
    let stT := titledEqualPanesExe.queue.state
    let full : Full := { state := st }
    let fullT : Full := { state := stT }
    let cmdSize := parsedCmd ["list-panes", "-a", "-O", "size", "-r", "-F", "#{pane_id}"]
    let cmdCreate := parsedCmd ["list-panes", "-a", "-O", "creation", "-r", "-F", "#{pane_id}"]
    let t0 : Find.FindState := { session := some 0, link := some ⟨0, 0⟩, window := some 0, pane := some 0 }
    ((windowById st 0).map fun w => paneSortHasTitleTie (Exec.given params full) st w (some .size)) = some true ∧
    ((windowById st 0).map fun w => paneSortHasTitleTie (Exec.given params full) st w (some .creation)) = some false ∧
    ((windowById stT 0).map fun w => paneSortHasTitleTie (Exec.given params fullT) stT w (some .size)) = some false ∧
    (givenForCommand params full {} cmdSize).expand st {} t0 (bytes "#{pane_id}") = none ∧
    (givenForCommand params full {} cmdCreate).expand st {} t0 (bytes "#{pane_id}") = some (bytes "%0") ∧
    (givenForCommand params fullT {} cmdSize).expand stT {} t0 (bytes "#{pane_id}") = some (bytes "%0") :=
  ⟨paneSizeTitleTie_case, paneCreationNoTitleTie_case, paneSizeDistinctTitles_case,
    paneSizeTieFormat_case, paneCreationFormat_case, paneDistinctTitlesFormat_case⟩

end Tmuxspec.Server.Exec.FormatListingCases
