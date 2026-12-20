import Tmuxspec.Server.PaneNotesFixture

namespace Tmuxspec.Server.Exec.PaneNotesCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem case_mixed_full_split :
    let (exe, split) := notesRun fullMixedScene fullMixedSplitArgs
    notesView split = some (.ok, [], none) ∧
    fullMixedPaneView exe = some (.ok, ["%3:0:0,0:20x24:1:0", "%0:1:21,0:29x24:0:0",
      "%1:2:51,0:29x24:0:1", "%2:3:6,5:18x4:0:0"].map bytes, none) := by
  simp only [fullMixedScene, notesStart, notesParams_checked]
  decide +kernel

theorem case_mixed_full_transfers :
    let exe := notesCmds fullMixedScene [fullMixedSplitArgs, notesSession1]
    let joined := notesRun exe ["join-pane", "-fb", "-l", "25%", "-s", "%4", "-t", "%1"]
    let moved := notesRun joined.1 ["move-pane", "-fhd", "-l", "20", "-s", "%2", "-t", "%1"]
    notesView joined.2 = some (.ok, [], none) ∧ notesView moved.2 = some (.ok, [], none) ∧
    fullMixedPaneView joined.1 = some (.ok, ["%3:0:0,7:20x17:0:1", "%0:1:21,7:29x17:0:0",
      "%4:2:0,0:80x6:1:0", "%1:3:51,7:29x17:0:0", "%2:4:6,5:18x4:0:0"].map bytes, none) ∧
    fullMixedPaneView moved.1 = some (.ok, ["%3:0:0,7:14x17:0:1", "%0:1:15,7:21x17:0:0",
      "%4:2:0,0:59x6:1:0", "%1:3:37,7:22x17:0:0", "%2:4:60,0:20x24:0:0"].map bytes, none) := by
  simp only [fullMixedScene, notesStart, notesParams_checked]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem case_resize_pane_trim_takes_precedence :
    let exe := notesAttach (notesCmds notesStart [notesSession,
      ["split-window", "-hE", "-t", "%0"], ["resize-pane", "-Z", "-t", "%1"]])
    let dump := ["list-panes", "-t", "s0:0", "-F",
      "#{pane_id}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}"]
    let (after, reply) := notesRun exe ["resize-pane", "-TZ", "-t", "%1"] (some 0)
    notesView reply = some (.ok, [], none) ∧ asyncNotes reply = [] ∧
    notesView (notesRun after dump).2 = notesView (notesRun exe dump).2 := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.PaneNotesCases
