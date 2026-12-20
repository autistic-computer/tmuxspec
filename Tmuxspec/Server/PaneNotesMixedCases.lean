import Tmuxspec.Server.PaneNotesFixture

namespace Tmuxspec.Server.Exec.PaneNotesCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem case_move_within_mixed :
    let reply := (notesRun (notesAttach mixedNotesScene) ["move-pane", "-s", "%0", "-t", "%1"] (some 0)).2
    let final := bytes "%layout-change @0 4199,80x24,0,0[80x12,0,0,1,80x11,0,13,0] 4199,80x24,0,0[80x12,0,0,1,80x11,0,13,0] *"
    asyncNotes reply = [
      (0, bytes "%layout-change @0 04c2,80x24,0,0[80x12,0,0,1,80x11,0,13] 04c2,80x24,0,0[80x12,0,0,1,80x11,0,13] *"),
      (0, bytes "%window-pane-changed @0 %0"), (0, final), (0, final)
    ] := by
  simp only [mixedNotesScene, notesStart, notesParams_checked]
  decide +kernel

theorem case_join_closes_before_selecting :
    let exe := notesAttach (notesCmds mixedNotesScene [notesWindow1])
    let reply := (notesRun exe ["join-pane", "-h", "-s", "%1", "-t", "%3"] (some 0)).2
    asyncNotes reply = [
      (0, bytes "%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *"),
      (0, bytes "%window-pane-changed @0 %0"),
      (0, bytes "%window-pane-changed @1 %1"),
      (0, bytes "%session-window-changed $0 @1"),
      (0, bytes "%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 -"),
      (0, bytes "%layout-change @1 8211,80x24,0,0{40x24,0,0,3,39x24,41,0,1} 8211,80x24,0,0{40x24,0,0,3,39x24,41,0,1} *")
    ] := by
  simp only [mixedNotesScene, notesStart, notesParams_checked]
  decide +kernel

theorem case_break_closes_before_selecting :
    let reply := (notesRun (notesAttach mixedNotesScene) ["break-pane", "-s", "%1"] (some 0)).2
    asyncNotes reply = [
      (0, bytes "%window-pane-changed @0 %0"),
      (0, bytes "%layout-change @0 b25d,80x24,0,0,0 b25d,80x24,0,0,0 *"),
      (0, bytes "%window-add @1"),
      (0, bytes "%session-window-changed $0 @1")
    ] := by
  simp only [mixedNotesScene, notesStart, notesParams_checked]
  decide +kernel

theorem case_swap_detached_changes_active_twice :
    let reply := (notesRun (notesAttach mixedNotesScene) ["swap-pane", "-d", "-s", "%1", "-t", "%0"] (some 0)).2
    asyncNotes reply = [
      (0, bytes "%window-pane-changed @0 %0"),
      (0, bytes "%window-pane-changed @0 %1"),
      (0, bytes "%layout-change @0 0209,80x24,0,0{40x24,0,0,1,39x24,41,0,0} 0209,80x24,0,0{40x24,0,0,1,39x24,41,0,0} *")
    ] := by
  simp only [mixedNotesScene, notesStart, notesParams_checked]
  decide +kernel

theorem case_resize_mixed_rezooms_before_final_layout :
    let exe := notesAttach (notesCmds mixedNotesScene [["resize-pane", "-Z", "-t", "%1"]])
    let reply := (notesRun exe ["resize-window", "-D", "5"] (some 0)).2
    let zoomed := bytes "%layout-change @0 d719,80x29,0,0{40x29,0,0,0,39x29,41,0,1} c65e,80x29,0,0,1 *Z"
    asyncNotes reply = [
      (0, bytes "%layout-change @0 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} 8205,80x24,0,0{40x24,0,0,0,39x24,41,0,1} *"),
      (0, zoomed), (0, zoomed)
    ] := by
  simp only [mixedNotesScene, notesStart, notesParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.PaneNotesCases
