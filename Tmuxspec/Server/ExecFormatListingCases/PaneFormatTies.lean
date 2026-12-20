import Tmuxspec.Server.ExecFormatListingCases.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.FormatListingCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem paneSizeTieFormat_case :
    let st := equalPanesExe.queue.state
    let full : Full := { state := st }
    let cmdSize := parsedCmd ["list-panes", "-a", "-O", "size", "-r", "-F", "#{pane_id}"]
    let t0 : Find.FindState := { session := some 0, link := some ⟨0, 0⟩, window := some 0, pane := some 0 }
    (givenForCommand params full {} cmdSize).expand st {} t0 (bytes "#{pane_id}") = none := by
  simp only [equalPanesExe, start, listingParams_checked]
  decide +kernel

theorem paneCreationFormat_case :
    let st := equalPanesExe.queue.state
    let full : Full := { state := st }
    let cmdCreate := parsedCmd ["list-panes", "-a", "-O", "creation", "-r", "-F", "#{pane_id}"]
    let t0 : Find.FindState := { session := some 0, link := some ⟨0, 0⟩, window := some 0, pane := some 0 }
    (givenForCommand params full {} cmdCreate).expand st {} t0 (bytes "#{pane_id}") = some (bytes "%0") := by
  simp only [equalPanesExe, start, listingParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.FormatListingCases
