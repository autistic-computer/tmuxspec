import Tmuxspec.Server.PanesFloatingExample
import Tmuxspec.Server.ExecServerDiffFirstCases
import Tmuxspec.Server.ExecServerDiffFixtureThm

namespace Tmuxspec.Server.Panes.WideCases

open Parse (bytes)

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem initialFixture_checked : floatingFixture = checkedPaneFixture :=
  initial_checkedPaneFixture floatingFixtureGiven rfl rfl

def session : List String :=
  ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "cat", "-"]

def command (st : State) (argv : List String) : Option (Command × Step) := do
  let cmd ← floatingFixtureCommand argv
  return (cmd, ← runWithFloating floatingFixtureGiven st {} cmd)

def snapshots (st : State) (cmd : Command) (step : Step) : List Events.Occurrence :=
  (Exec.mixedOccurrences floatingFixtureGiven st step.state {} step cmd).getD []

def layoutWindows (events : List Events.Occurrence) : List Window :=
  events.filterMap fun (snap, ev) => match ev with
    | .windowLayoutChanged id .. => windowById snap id
    | _ => none

def autoResized (setup : List (List String)) : Exec.Exe :=
  let start := Exec.ServerDiffCases.commands Exec.ServerDiffCases.start [session]
  let attached := (Exec.step start (.client (bytes "client-40001") (some 0))).1
  let sized := (Exec.ServerDiffCases.run attached ["refresh-client", "-C", "80x24"] (some 0)).1
  Exec.ServerDiffCases.commands sized (setup ++
    [["resize-window", "-t", "@0", "-x", "120", "-y", "36"],
     ["set-window-option", "-t", "@0", "window-size", "largest"]])

private theorem diffParams_checked :
    Exec.ServerDiffCases.params = { catalog := { rows := Exec.serverDiffRows, renames := [] } } :=
  congrArg (fun rows => ({ catalog := { rows, renames := [] } } : Exec.Params))
    Exec.serverDiffRows_checked

private theorem diffStart_checked : Exec.ServerDiffCases.start = Exec.checkedServerDiffBoot :=
  Exec.boot_eq_checkedServerDiff diffParams_checked

private def checkedAutoResized (setup : List (List String)) : Exec.Exe :=
  let start := Exec.ServerDiffCases.commands Exec.checkedServerDiffBoot [session]
  let attached := (Exec.step start (.client (bytes "client-40001") (some 0))).1
  let sized := (Exec.ServerDiffCases.run attached ["refresh-client", "-C", "80x24"] (some 0)).1
  Exec.ServerDiffCases.commands sized (setup ++
    [["resize-window", "-t", "@0", "-x", "120", "-y", "36"],
     ["set-window-option", "-t", "@0", "window-size", "largest"]])

private theorem autoResized_checked (setup : List (List String)) :
    autoResized setup = checkedAutoResized setup := by
  unfold autoResized checkedAutoResized
  rw [diffStart_checked]

theorem modal_swap_keeps_focus :
    (do
      let st ← floatingFixtureAfter [session, ["split-window", "-hdE", "-t", "%0"],
        ["new-pane", "-OdE", "-t", "%0"], ["new-window", "-d", "-t", "z", "cat", "-"]]
      let (_, within) ← command st ["swap-pane", "-U", "-s", "%0", "-t", "%1"]
      let (_, across) ← command st ["swap-pane", "-s", "%3", "-t", "%0"]
      let first ← windowById within.state 0
      let second ← windowById across.state 0
      let changed := bytes "window-pane-changed"
      return within.status == .ok && across.status == .ok &&
        first.panes.map Pane.id == [1, 0, 2] && first.focus.active == 2 && second.focus.active == 2 &&
        within.events.count changed == 0 && across.events.count changed == 1) = some true := by
  simp only [floatingFixtureAfter, initialFixture_checked]
  decide +kernel

theorem directional_swap_unzooms_single_tile :
    (do
      let st ← floatingFixtureAfter [session, ["new-pane", "-AdE", "-t", "%0"],
        ["resize-pane", "-Z", "-t", "%0"]]
      let before ← windowById st 0
      let (_, step) ← command st ["swap-pane", "-D", "-t", "%0"]
      let after ← windowById step.state 0
      return (before.zoom.isSome, after.zoom.isSome, step.events.contains (bytes "window-unzoomed"))) =
    some (true, false, true) := by
  simp only [floatingFixtureAfter, initialFixture_checked]
  decide +kernel

theorem failed_directional_swap_restores_float_size :
    (do
      let st ← floatingFixtureAfter [session,
        ["new-pane", "-AZE", "-x", "42", "-y", "8", "-X", "3", "-Y", "1", "-t", "%0"],
        ["resize-pane", "-Z", "-t", "%1"]]
      let before ← windowById st 0
      let zoomed ← before.floating
      let full ← zoomed.live.bind fun (_, root) => (root.lookup 1).map Prod.fst
      let (_, step) ← command st ["swap-pane", "-dD", "-t", "%1"]
      let w ← windowById step.state 0
      let layout ← w.floating
      let rect ← layout.actual.lookup 1
      return (before.zoom.isSome, full, step.status, w.zoom.isSome, layout.live.isNone, rect)) =
    some (true, ⟨0, 0, 80, 24⟩, .error, false, true, ⟨4, 2, 40, 6⟩) := by
  simp only [floatingFixtureAfter, initialFixture_checked]
  decide +kernel

theorem kill_all_layout_note_keeps_modal_until_removal :
    (do
      let st ← floatingFixtureAfter [session, ["new-pane", "-OdE", "-t", "%0"]]
      let (cmd, step) ← command st ["kill-pane", "-a", "-f", "#{pane_format}", "-t", "%0"]
      let (singleCmd, singleStep) ← command st ["kill-pane", "-t", "%1"]
      let final ← windowById step.state 0
      return ((layoutWindows (snapshots st cmd step)).map (fun w => w.floating.bind (·.modal)),
        (layoutWindows (snapshots st singleCmd singleStep)).map (fun w => w.floating.bind (·.modal)),
        final.floating.bind (·.modal))) = some ([some 1], [some 1], none) := by
  simp only [floatingFixtureAfter, initialFixture_checked]
  decide +kernel

example :
    (do
      let st ← floatingFixtureAfter [session, ["new-pane", "-dE", "-t", "%0"],
        ["select-pane", "-m", "-t", "%1"]]
      let marks ← [["kill-pane", "-t", "%1"], ["kill-pane", "-a", "-t", "%0"]].mapM fun argv => do
        let (cmd, step) ← command st argv
        let visible := (snapshots st cmd step).filterMap fun (snap, event) =>
          match event with
          | .windowLayoutChanged .. => some ((findMark snap).bind (·.pane))
          | _ => none
        return (step.status, visible, (findMark step.state).isNone)
      return marks) = some [(.ok, [some 1], true), (.ok, [some 1], true)] := by
  simp only [floatingFixtureAfter, initialFixture_checked]
  decide +kernel

theorem mixed_resize_uses_current_geometry :
    (do
      let exe := autoResized [["split-window", "-hdE", "-t", "%0"],
        ["split-window", "-vdE", "-t", "%0"], ["new-pane", "-dE", "-t", "%0"]]
      let st := exe.queue.state
      let old ← windowById st 0
      let (cmd, step) ← command st ["resize-pane", "-t", "%0", "-x", "50%", "-y", "1"]
      let w ← windowById step.state 0
      let l ← w.floating
      let tile ← l.root.tiles
      return (old.layout.manual, (tile.sx, tile.sy), (layoutWindows (snapshots st cmd step)).map Events.rootSize)) =
    some (some (120, 36), (80, 24), [(80, 24), (80, 24), (80, 24)]) := by
  rw [autoResized_checked]
  decide +kernel

theorem detached_split_prints_live_size :
    (do
      let exe := autoResized []
      let w ← windowById exe.queue.state 0
      let (_, reply) := Exec.ServerDiffCases.run exe ["split-window", "-vdEP", "-t", "%0", "-F",
        "#{pane_id}:#{pane_index}:#{pane_width}x#{pane_height}"]
      let (_, lines, _) ← Exec.ServerDiffCases.replyView reply
      return (w.layout.manual, lines)) = some (some (120, 36), [bytes "%1:1:80x11"]) := by
  rw [autoResized_checked]
  decide +kernel

theorem unresolved_resize_has_no_layout_notes :
    (do
      let st ← floatingFixtureAfter [session, ["break-pane", "-W", "-d", "-s", "%0"]]
      let (cmd, step) ← command st ["resize-pane", "-t", "z:0.{top-left}", "-x", "0", "-y", "1"]
      let events := Exec.mixedOccurrences floatingFixtureGiven st step.state {} step cmd
      return (step.status, events.map List.length)) = some (.error, some 0) := by
  simp only [floatingFixtureAfter, initialFixture_checked]
  decide +kernel

theorem overzoom_spawn_layout_note_keeps_early_stack :
    (do
      let st ← floatingFixtureAfter [session, ["new-pane", "-dE", "-t", "%0"],
        ["resize-pane", "-Z", "-t", "%1"]]
      let (cmd, step) ← command st ["new-pane", "-AE", "-t", "%1"]
      let windows := layoutWindows (snapshots st cmd step)
      return windows.filterMap fun w => w.floating.map (fun l => (w.zoom.isSome, l.zOrder))) =
    some [(false, [1, 0]), (false, [2, 1, 0]), (true, [2, 0, 1])] := by
  simp only [floatingFixtureAfter, initialFixture_checked]
  decide +kernel

def breakSnapshots (setup : List (List String)) (pane : String) :
    Option (List (Bool × Bool) × List Bool) := do
  let st ← floatingFixtureAfter (session :: setup)
  let (cmd, step) ← command st ["break-pane", "-d", "-s", pane, "-t", "z:"]
  let events := snapshots st cmd step
  let layouts := (layoutWindows events).filterMap fun w =>
    w.floating.map fun l => (w.zoom.isSome, l.root.tiles.isSome)
  let order := events.filterMap fun (_, ev) => match ev with
    | .windowLayoutChanged .. => some false
    | .windowLinked .. => some true
    | _ => none
  return (layouts, order)

theorem break_zoomed_mixed_layout_notes_precede_link :
    breakSnapshots [["split-window", "-hdE", "-t", "%0"], ["new-pane", "-dE", "-t", "%0"],
      ["resize-pane", "-Z", "-t", "%0"]] "%1" =
      some ([(false, true), (false, true)], [false, false, true]) := by
  simp only [breakSnapshots, floatingFixtureAfter, initialFixture_checked]
  decide +kernel

theorem break_last_tile_has_no_zoomed_layout_note :
    breakSnapshots [["new-pane", "-dE", "-t", "%0"], ["resize-pane", "-Z", "-t", "%0"]] "%0" =
      some ([(false, true), (false, false)], [false, false, true]) := by
  simp only [breakSnapshots, floatingFixtureAfter, initialFixture_checked]
  decide +kernel

end Tmuxspec.Server.Panes.WideCases
