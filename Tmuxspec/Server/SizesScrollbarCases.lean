import Tmuxspec.Server.SizesCases

namespace Tmuxspec.Server.Sizes.Cases

open Parse (bytes)
open Tmuxspec (Cell Dir Focus Layout Rect)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sbGiven : Given :=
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
      { paneRow with name := bytes "pane-border-lines", defaultNum := 0 },
      { winRow with name := bytes "pane-scrollbars", defaultNum := 0 },
      { paneRow with name := bytes "pane-scrollbars-style", type := .string, defaultStr := some (bytes "width=1,pad=0") }
    ], []⟩
    latestWindowClient := fun id => if id == 0 then some (bytes "c1") else none }

def sbMkState (windows : List Window) (sessions : List Session) (clients : List Client) : State :=
  let st := initial sbGiven workedStartup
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

def sbResizedSize (st : State) (ids : List Nat) (wid : Nat) : Option (Nat × Nat × Option (Nat × Nat)) :=
  (resizeAll sbGiven st ids).toOption.bind fun (edit, _) =>
    (windowById edit.state wid).map fun w => (w.layout.root.sx, w.layout.root.sy, w.layout.manual)

def sbMixedSize (st : State) (ids : List Nat) (wid : Nat) : Option (Nat × Nat) :=
  (resizeAll sbGiven st ids).toOption.bind fun (first, _) =>
    (windowById first.state wid).bind fun x => x.floating.map fun l => (l.width, l.height)

def sbResizeTwiceSame (st : State) (ids : List Nat) : Option Bool :=
  (resizeAll sbGiven st ids).toOption.bind fun (first, _) =>
    (resizeAll sbGiven first.state ids).toOption.map fun (second, _) =>
      stateSnaps second.state == stateSnaps first.state

def sbTiledBase : State :=
  let root : Cell := .node .lr 80 24 [.pane 0 40 24, .pane 1 39 24]
  let w := mkWindow 0 root [0, 1] (some (3, 24))
  withWinOpt (sbMkState [w] [mkSession 0 [⟨0, 0⟩] 0 1] [mkClient "c1" 0 120 40 10]) 0 "window-size" 2

def sbTiledOn : State :=
  { withWinOpt sbTiledBase 0 "pane-scrollbars" 2 with scrollbarStyles := [(0, (2, 0)), (1, (2, 0))] }

def sbTiledModal : State :=
  { withWinOpt sbTiledBase 0 "pane-scrollbars" 1 with scrollbarStyles := [(0, (2, 0)), (1, (2, 0))] }

def sbTiledPad : State :=
  { withWinOpt sbTiledBase 0 "pane-scrollbars" 2 with scrollbarStyles := [(0, (1, 1)), (1, (1, 1))] }

def sbTiledBorder : State :=
  withWinOpt sbTiledOn 0 "pane-border-status" 1

def sbMixedOn : State :=
  let root : Cell := .node .lr 80 24 [.pane 0 40 24, .pane 1 39 24]
  let ftree : Floating.Tree := .node .lr ⟨0, 0, 80, 24⟩
    [.pane 0 ⟨0, 0, 40, 24⟩ false, .pane 1 ⟨41, 0, 39, 24⟩ false, .pane 2 ⟨4, 2, 40, 6⟩ true]
  let fl : Floating.Layout :=
    ({ root := ftree, width := 80, height := 24, zOrder := [2, 0, 1], actual := [] } : Floating.Layout).fix
  let wMix := { mkWindow 0 root [0, 1, 2] (some (3, 24)) with floating := some fl }
  let st0 := withWinOpt (sbMkState [wMix] [mkSession 0 [⟨0, 0⟩] 0 1] [mkClient "c1" 0 120 40 10]) 0 "window-size" 2
  { withWinOpt st0 0 "pane-scrollbars" 2 with scrollbarStyles := [(0, (2, 0)), (1, (2, 0)), (2, (2, 0))] }

def sbVertOn : State :=
  let vRoot : Cell := .node .tb 80 24 [.pane 0 80 12, .pane 1 80 11]
  let wVert := mkWindow 0 vRoot [0, 1] (some (1, 1))
  let st0 := withWinOpt (sbMkState [wVert] [mkSession 0 [⟨0, 0⟩] 0 1] [mkClient "c1" 0 120 40 10]) 0 "window-size" 2
  { withWinOpt st0 0 "pane-scrollbars" 2 with scrollbarStyles := [(0, (2, 0)), (1, (2, 0))] }

def sbMixedVertBorder : State :=
  let vRoot : Cell := .node .tb 80 24 [.pane 0 80 12, .pane 1 80 11]
  let ftree : Floating.Tree := .node .tb ⟨0, 0, 80, 24⟩
    [.pane 0 ⟨0, 0, 80, 12⟩ false, .pane 1 ⟨0, 13, 80, 11⟩ false, .pane 2 ⟨4, 2, 40, 6⟩ true]
  let fl : Floating.Layout :=
    ({ root := ftree, width := 80, height := 24, zOrder := [2, 0, 1], actual := [] } : Floating.Layout).fix
  let wMix := { mkWindow 0 vRoot [0, 1, 2] (some (80, 1)) with floating := some fl }
  let st0 := withWinOpt (sbMkState [wMix] [mkSession 0 [⟨0, 0⟩] 0 1] [mkClient "c1" 0 120 40 10]) 0 "window-size" 2
  withWinOpt st0 0 "pane-border-status" 1

theorem case_scrollbar_min_tiled_and_modal :
    sbResizedSize sbTiledOn [0] 0 = some (7, 24, some (3, 24)) ∧
      sbResizedSize sbTiledModal [0] 0 = some (3, 24, some (3, 24)) ∧
      sbResizedSize sbTiledPad [0] 0 = some (7, 24, some (3, 24)) ∧
      sbResizedSize sbTiledBorder [0] 0 = some (7, 24, some (3, 24)) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem case_scrollbar_min_mixed_and_vertical :
    sbMixedSize sbMixedOn [0] 0 = some (7, 24) ∧
      sbResizedSize sbVertOn [0] 0 = some (3, 3, some (1, 1)) ∧
      sbResizeTwiceSame sbMixedOn [0] = some true ∧
      sbMixedSize sbMixedVertBorder [0] 0 = some (80, 4) := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Tmuxspec.Server.Sizes.Cases
