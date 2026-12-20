import Tmuxspec.Server.Sizes
import Tmuxspec.Server.BaseExample

namespace Tmuxspec.Server.Sizes.Cases

open Parse (bytes)
open Tmuxspec (Cell Dir Focus Layout Rect)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def given : Given :=
  let winRow : Options.Row := { (default : Options.Row) with window := true, type := .number }
  let sessRow : Options.Row := { (default : Options.Row) with session := true, type := .number }
  let paneRow : Options.Row := { (default : Options.Row) with window := true, pane := true, type := .number }
  { workedGiven with
    catalog := ⟨#[
      { winRow with name := bytes "window-size", defaultNum := 3 },
      { winRow with name := bytes "aggressive-resize", defaultNum := 0 },
      { sessRow with name := bytes "status", defaultNum := 0 },
      { sessRow with name := bytes "default-size", type := .string, defaultStr := some (bytes "80x24") },
      { winRow with name := bytes "pane-border-status", defaultNum := 0 },
      { paneRow with name := bytes "pane-border-lines", defaultNum := 0 }
    ], []⟩
    latestWindowClient := fun id => if id == 0 then some (bytes "c1") else none }

def mkWindow (id : Nat) (root : Cell) (paneIds : List Nat) (manual : Option (Nat × Nat) := none) : Window :=
  let layout : Layout := { root, next := paneIds.length, manual }
  { id
    name := bytes "w"
    layout
    focus := Focus.init layout
    panes := paneIds.map (paneWithProcess given) }

def threePaneRoot (w h : Nat) : Cell :=
  .node .lr w h [.pane 0 ((w - 2) / 3) h, .pane 1 ((w - 2) / 3) h, .pane 2 (w - 2 - 2 * ((w - 2) / 3)) h]

def baseWindow (manual : Option (Nat × Nat) := none) : Window :=
  mkWindow 0 (threePaneRoot 80 24) [0, 1, 2] manual

def baseWindow10 (manual : Option (Nat × Nat) := none) : Window :=
  mkWindow 0 (.node .lr 10 10 [.pane 0 3 10, .pane 1 3 10, .pane 2 2 10]) [0, 1, 2] manual

def otherWindow : Window :=
  mkWindow 1 (.pane 3 80 24) [3]

def mkSession (id : Nat) (links : List Winlink) (current attached : Nat) : Session :=
  { id, name := bytes ("s" ++ toString id), links, current, attached }

def mkClient (name : String) (sid : Nat) (w h activity : Nat)
    (sizeChanged : Bool := true) (windowSizeChanged : Bool := false)
    (windowSizes : List (Nat × (Nat × Nat)) := []) : Client :=
  { name := bytes name
    session := some sid
    width := w
    height := h
    activity
    control := true
    sizeChanged
    windowSizeChanged
    windowSizes }

def mkState (windows : List Window) (sessions : List Session) (clients : List Client) : State :=
  let st := initial given workedStartup
  let opts := sessions.foldl (fun o s => Options.addSession o s.id) st.options
  let opts := windows.foldl (fun o w =>
    let o := Options.addWindow o w.id
    w.panes.foldl (fun o' p => Options.addPane o' p.id w.id) o) opts
  { st with
    windows
    sessions
    clients
    options := opts
    nextWindow := windows.length
    nextSession := sessions.length
    nextPane := 10 }

def withWinOpt (st : State) (wid : Nat) (name : String) (v : Int) : State :=
  Sessions.putOption st (.window wid) name (.number v)

structure FloatSnap where
  width : Nat
  height : Nat
  leaves : List (Nat × Rect × Bool)
  zOrder : List Nat
deriving DecidableEq

structure WindowSnap where
  id : Nat
  sx : Nat
  sy : Nat
  manual : Option (Nat × Nat)
  panes : List (Nat × Rect)
  zoom : Option (List (Nat × Rect))
  floating : Option FloatSnap
deriving DecidableEq

structure MinInfo where
  sx : Nat
  sy : Nat
  checkLr : Nat
  checkTb : Nat
  manual : Option (Nat × Nat)
deriving DecidableEq

def windowSnap (w : Window) : WindowSnap :=
  { id := w.id
    sx := w.layout.root.sx
    sy := w.layout.root.sy
    manual := w.layout.manual
    panes := w.layout.root.panes 0 0
    zoom := w.zoom
    floating := w.floating.map fun l => ⟨l.width, l.height, l.root.leaves, l.zOrder⟩ }

def stateSnaps (st : State) : List WindowSnap :=
  st.windows.map windowSnap

def resizedSize (st : State) (ids : List Nat) (wid : Nat) : Option (Nat × Nat × Option (Nat × Nat)) :=
  (resizeAll given st ids).toOption.bind fun (edit, _) =>
    (windowById edit.state wid).map fun w => (w.layout.root.sx, w.layout.root.sy, w.layout.manual)

def resizeWindowCommand (st : State) (args : List String) :
    Option (Nat × Nat × Option (Nat × Nat)) := do
  let argv := ("resize-window" :: "-t" :: "s0:0" :: args).map (Parse.Value.text ∘ bytes)
  let cmd ← (Parse.parseCmd Parse.table 0 0 argv).toOption
  let step := Panes.resizeWindow given st {} cmd
  if step.status == .ok then resizedSize step.state [0] 0 else none

def resizedMinInfo (st : State) (ids : List Nat) (wid : Nat) : Option MinInfo :=
  (resizeAll given st ids).toOption.bind fun (edit, _) =>
    (windowById edit.state wid).map fun w =>
      { sx := w.layout.root.sx
        sy := w.layout.root.sy
        checkLr := Cell.check 0 .lr w.layout.root
        checkTb := Cell.check 0 .tb w.layout.root
        manual := w.layout.manual }

def resizeTwiceSame (st : State) (ids : List Nat) : Option Bool :=
  (resizeAll given st ids).toOption.bind fun (first, _) =>
    (resizeAll given first.state ids).toOption.map fun (second, _) =>
      stateSnaps second.state == stateSnaps first.state

theorem case_manual_reachable_uncapped :
    let st := withWinOpt
      (mkState [baseWindow (some (90, 28))] [mkSession 0 [⟨0, 0⟩] 0 1] [mkClient "c1" 0 120 40 10])
      0 "window-size" 2
    sizeFor given st (baseWindow (some (90, 28))) = .ok (some (90, 28)) ∧
      resizedSize st [0] 0 = some (90, 28, some (90, 28)) := by
  decide +kernel

theorem case_manual_below_min :
    let st := withWinOpt
      (mkState [baseWindow (some (2, 1))] [mkSession 0 [⟨0, 0⟩] 0 1] [mkClient "c1" 0 120 40 10])
      0 "window-size" 2
    resizedMinInfo st [0] 0 = some ⟨5, 1, 0, 0, some (2, 1)⟩ := by
  decide +kernel

theorem case_manual_below_min_border :
    let st0 := mkState [baseWindow10 (some (2, 1))] [mkSession 0 [⟨0, 0⟩] 0 1] [mkClient "c1" 0 120 40 10]
    let st := withWinOpt (withWinOpt st0 0 "window-size" 2) 0 "pane-border-status" 1
    resizedSize st [0] 0 = some (5, 2, some (2, 1)) := by
  decide +kernel

theorem case_manual_cap10000 :
    let st := withWinOpt
      (mkState [baseWindow (some (10050, 10000))] [mkSession 0 [⟨0, 0⟩] 0 1] [mkClient "c1" 0 120 40 10])
      0 "window-size" 2
    resizedSize st [0] 0 = some (10000, 10000, some (10050, 10000)) := by
  decide +kernel

theorem case_manual_client_cap :
    let w := baseWindow (some (100, 30))
    let c := mkClient "c1" 0 120 40 10 true true [(0, (60, 20))]
    let st := withWinOpt (mkState [w] [mkSession 0 [⟨0, 0⟩] 0 1] [c]) 0 "window-size" 2
    sizeFor given st w = .ok (some (60, 20)) ∧
      resizedSize st [0] 0 = some (60, 20, some (100, 30)) := by
  decide +kernel

theorem case_largest_max :
    let w := baseWindow none
    let c1 := mkClient "c1" 0 120 20 10
    let c2 := mkClient "c2" 0 80 40 20
    let st := withWinOpt (mkState [w] [mkSession 0 [⟨0, 0⟩] 0 2] [c1, c2]) 0 "window-size" 0
    sizeFor given st w = .ok (some (120, 40)) ∧
      resizedSize st [0] 0 = some (120, 40, none) := by
  decide +kernel

theorem case_largest_client_cap :
    let w := baseWindow none
    let c1 := mkClient "c1" 0 120 20 10
    let c2 := mkClient "c2" 0 80 40 20 true true [(0, (50, 15))]
    let st := withWinOpt (mkState [w] [mkSession 0 [⟨0, 0⟩] 0 2] [c1, c2]) 0 "window-size" 0
    sizeFor given st w = .ok (some (50, 15)) ∧
      resizedSize st [0] 0 = some (50, 15, none) := by
  decide +kernel

theorem case_smallest_min :
    let w := baseWindow none
    let c1 := mkClient "c1" 0 120 20 10
    let c2 := mkClient "c2" 0 80 40 20
    let st := withWinOpt (mkState [w] [mkSession 0 [⟨0, 0⟩] 0 2] [c1, c2]) 0 "window-size" 1
    sizeFor given st w = .ok (some (80, 20)) ∧
      resizedSize st [0] 0 = some (80, 20, none) := by
  decide +kernel

theorem case_latest_normal :
    let w := baseWindow none
    let c1 := mkClient "c1" 0 110 35 20
    let c2 := mkClient "c2" 1 75 25 10
    let s0 := mkSession 0 [⟨0, 0⟩, ⟨1, 1⟩] 0 1
    let s1 := mkSession 1 [⟨0, 0⟩] 0 1
    let st := withWinOpt (mkState [w, otherWindow] [s0, s1] [c1, c2]) 0 "window-size" 3
    sizeFor given st w = .ok (some (110, 35)) := by
  decide +kernel

theorem case_latest_aggressive_absent :
    let w := baseWindow none
    let c1 := mkClient "c1" 0 110 35 20
    let c2 := mkClient "c2" 1 70 22 10
    let s0 := mkSession 0 [⟨0, 0⟩, ⟨1, 1⟩] 1 1
    let s1 := mkSession 1 [⟨0, 0⟩] 0 1
    let st0 := mkState [w, otherWindow] [s0, s1] [c1, c2]
    let st := withWinOpt (withWinOpt st0 0 "window-size" 3) 0 "aggressive-resize" 1
    sizeFor given st w = .ok none ∧ resizedSize st [0] 0 = some (80, 24, none) := by
  decide +kernel

theorem case_latest_aggressive_absent_with_cap :
    let w := baseWindow none
    let c1 := mkClient "c1" 0 110 35 20
    let c2 := mkClient "c2" 1 70 22 10 true true [(0, (60, 20))]
    let s0 := mkSession 0 [⟨0, 0⟩, ⟨1, 1⟩] 1 1
    let s1 := mkSession 1 [⟨0, 0⟩] 0 1
    let st0 := mkState [w, otherWindow] [s0, s1] [c1, c2]
    let st := withWinOpt (withWinOpt st0 0 "window-size" 3) 0 "aggressive-resize" 1
    sizeFor given st w = .ok (some (60, 20)) ∧ resizedSize st [0] 0 = some (60, 20, none) := by
  decide +kernel

theorem case_latest_capped_by_other :
    let w := baseWindow none
    let c1 := mkClient "c1" 0 110 35 20
    let c2 := mkClient "c2" 1 75 25 10 true true [(0, (60, 20))]
    let s0 := mkSession 0 [⟨0, 0⟩, ⟨1, 1⟩] 0 1
    let s1 := mkSession 1 [⟨0, 0⟩] 0 1
    let st := withWinOpt (mkState [w, otherWindow] [s0, s1] [c1, c2]) 0 "window-size" 3
    sizeFor given st w = .ok (some (60, 20)) := by
  decide +kernel

theorem case_no_clients_nonmanual :
    let w := baseWindow (some (50, 15))
    let st0 := mkState [w] [mkSession 0 [⟨0, 0⟩] 0 0] []
    sizeFor given (withWinOpt st0 0 "window-size" 0) w = .ok none ∧
    sizeFor given (withWinOpt st0 0 "window-size" 1) w = .ok none ∧
    sizeFor given (withWinOpt st0 0 "window-size" 3) w = .ok none ∧
    resizedSize (withWinOpt st0 0 "window-size" 0) [0] 0 = some (80, 24, some (50, 15)) := by
  decide +kernel

theorem case_no_clients_manual :
    let w := baseWindow (some (50, 15))
    let st := withWinOpt (mkState [w] [mkSession 0 [⟨0, 0⟩] 0 0] []) 0 "window-size" 2
    sizeFor given st w = .ok (some (50, 15)) ∧
      resizedSize st [0] 0 = some (50, 15, some (50, 15)) := by
  decide +kernel

theorem case_recalculate_detached_vs_attached :
    let w := baseWindow (some (90, 28))
    let stDet := withWinOpt (mkState [w] [mkSession 0 [⟨0, 0⟩] 0 0] []) 0 "window-size" 2
    let stAtt := withWinOpt (mkState [w] [mkSession 0 [⟨0, 0⟩] 0 1] []) 0 "window-size" 2
    let plan : ResizePlan := [(0, (90, 28))]
    let rDet := recalculate given stDet plan
    let rAtt1 := recalculate given stAtt plan
    let rAtt2 := recalculate given rAtt1.change.state plan
    (windowById rDet.change.state 0).map (fun x => (x.layout.root.sx, x.layout.root.sy)) = some (80, 24) ∧
    rDet.pending = [(0, (90, 28))] ∧
    (windowById rAtt1.change.state 0).map (fun x => (x.layout.root.sx, x.layout.root.sy)) = some (90, 28) ∧
    rAtt1.pending = [] ∧
    stateSnaps rAtt2.change.state = stateSnaps rAtt1.change.state ∧
    rAtt2.pending = rAtt1.pending ∧
    rAtt2.layouts = rAtt1.layouts := by
  decide +kernel

theorem case_recalculate_manual_min :
    let w := baseWindow (some (2, 1))
    let st := withWinOpt (mkState [w] [mkSession 0 [⟨0, 0⟩] 0 1] []) 0 "window-size" 2
    ((planResize given st [0]).toOption.bind fun plan =>
      let r := recalculate given st plan
      (windowById r.change.state 0).map fun x =>
        (⟨x.layout.root.sx, x.layout.root.sy,
          Cell.check 0 .lr x.layout.root, Cell.check 0 .tb x.layout.root, x.layout.manual⟩ : MinInfo)) =
      some ⟨5, 1, 0, 0, some (2, 1)⟩ := by
  decide +kernel

theorem case_idempotent_zoomed :
    let root : Cell := .node .lr 80 24 [.pane 0 40 24, .pane 1 39 24]
    let w0 := mkWindow 0 root [0, 1] (some (100, 30))
    let st0 := withWinOpt (mkState [w0] [mkSession 0 [⟨0, 0⟩] 0 1] []) 0 "window-size" 2
    let wZoom := Panes.zoom given st0 w0
    let st := { st0 with windows := [wZoom] }
    resizeTwiceSame st [0] = some true ∧
      ((resizeAll given st [0]).toOption.bind fun (first, _) =>
        (windowById first.state 0).map fun x => (x.layout.root.sx, x.layout.root.sy, x.zoom.isSome)) =
        some (100, 30, true) := by
  decide +kernel

theorem case_idempotent_floating :
    let root : Cell := .node .tb 80 26 [.pane 0 80 24, .pane 1 80 1]
    let ftree : Floating.Tree := .node .tb ⟨0, 0, 80, 24⟩
      [.pane 0 ⟨0, 0, 80, 24⟩ false, .pane 1 ⟨50, 10, 20, 10⟩ true]
    let fl : Floating.Layout :=
      ({ root := ftree, width := 80, height := 24, zOrder := [1, 0], actual := [] } : Floating.Layout).fix
    let w := { mkWindow 0 root [0, 1] (some (40, 12)) with floating := some fl }
    let st := withWinOpt (mkState [w] [mkSession 0 [⟨0, 0⟩] 0 1] []) 0 "window-size" 2
    resizeTwiceSame st [0] = some true ∧
      ((resizeAll given st [0]).toOption.bind fun (first, _) =>
        (windowById first.state 0).bind fun x => x.floating.map fun l => (l.width, l.height)) =
        some (40, 12) := by
  decide +kernel

end Tmuxspec.Server.Sizes.Cases
