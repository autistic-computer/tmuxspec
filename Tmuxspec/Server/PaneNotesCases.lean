import Tmuxspec.Server.PaneNotesFixture

namespace Tmuxspec.Server.Exec.PaneNotesCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem case_tiled_zoom_cache_keeps_hidden_rect :
    let exe := notesCmds notesStart [
      notesSession,
      ["split-window", "-h", "-t", "%0", "cat", "-"],
      ["resize-pane", "-Z", "-t", "%1"],
      ["set-option", "-w", "-t", "s0:0", "pane-border-status", "bottom"],
      ["select-pane", "-m", "-t", "%1"]
    ]
    notesView (notesRun exe ["list-panes", "-t", "s0:0", "-F",
      "#{pane_id}:#{pane_top},#{pane_bottom}:#{pane_height}:#{pane_at_bottom}"]).2 =
      some (.ok, [bytes "%0:0,23:24:0", bytes "%1:0,22:23:1"], none) := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

theorem case_select_layout_all_float_rejected :
    let exe := notesAttach (notesCmds notesStart [
      notesSession,
      ["new-pane", "-t", "%0", "cat", "-"],
      ["kill-pane", "-t", "%0"]
    ])
    let reply := (notesRun exe ["select-layout", "-t", "s0:0", "main-h"] (some 0)).2
    notesView reply = some (.error, [], some (bytes "malformed layout header: main-h")) ∧
      asyncNotes reply = [] := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

theorem case_move_pane_manual_cap_single_layout :
    let exe := notesAttach (notesCmds notesStart [notesSession])
    let exe := (notesRun exe ["resize-window", "-t", "s0:0", "-x", "120", "-y", "30"] (some 0)).1
    let exe := (notesRun exe ["refresh-client", "-C", "@0:80x24"] (some 0)).1
    let exe := (notesRun exe ["new-window", "-d", "-t", "s0", "-n", "w1", "cat", "-"]).1
    let reply := (notesRun exe ["move-pane", "-h", "-b", "-s", "%1", "-t", "@0.0"] (some 0)).2
    notesView reply = some (.ok, [], none) ∧
      asyncNotes reply = [
        (0, bytes "%window-pane-changed @0 %1"),
        (0, bytes "%window-close @1"),
        (0, bytes "%layout-change @0 0209,80x24,0,0{40x24,0,0,1,39x24,41,0,0} 0209,80x24,0,0{40x24,0,0,1,39x24,41,0,0} *")
      ] := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

theorem case_select_pane_m_float_activates_and_notifies :
    let exe := notesAttach (notesCmds notesStart [
      notesSession,
      ["new-pane", "-d", "-t", "%0", "cat", "-"]
    ])
    let (exe1, reply) := notesRun exe ["select-pane", "-m", "-t", "%1"] (some 0)
    let dump := (notesRun exe1 ["list-panes", "-t", "s0:0", "-F",
      "#{pane_id}:#{pane_active}:#{pane_marked}:#{pane_z}"]).2
    notesView reply = some (.ok, [], none) ∧
      asyncNotes reply = [(0, bytes "%window-pane-changed @0 %1")] ∧
      notesView dump = some (.ok, [bytes "%0:0:0:2", bytes "%1:1:1:0"], none) := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

theorem case_switch_client_Z_modal_blocked :
    let exe := notesAttach (notesCmds notesStart [
      notesSession,
      ["new-pane", "-O", "-t", "%0", "cat", "-"]
    ])
    let (exe1, reply) := notesRun exe ["switch-client", "-Z", "-t", "%0"] (some 0)
    let dump := (notesRun exe1 ["display-message", "-p", "-t", "s0:0", "#{pane_id}:#{window_zoomed_flag}"]).2
    notesView reply = some (.ok, [], none) ∧
      asyncNotes reply = [(0, bytes "%session-changed $0 s0")] ∧
      notesView dump = some (.ok, [bytes "%1:0"], none) := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.PaneNotesCases
