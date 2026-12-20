import Tmuxspec.Server.ClientsState
import Tmuxspec.Server.PanesWfLocal
import Tmuxspec.Server.PanesFloating

namespace Tmuxspec.Server.Sizes

open Clients (Change unchanged)

def setAssoc [BEq α] (rows : List (α × β)) (key : α) (value : Option β) : List (α × β) :=
  let rest := rows.filter (fun entry => entry.1 != key)
  match value with
  | none => rest
  | some v => rest ++ [(key, v)]

def sizeFor (g : Given) (st : State) (w : Window) : Except String (Option (Nat × Nat)) :=
  sizeForMode g st w (Sessions.optionNumber g st (.window w.id) "window-size")
    (Sessions.optionNumber g st (.window w.id) "aggressive-resize" != 0)

def boundedResize (size : Nat × Nat) : Cmd :=
  .window (max 1 (min 10000 size.1)) (max 1 (min 10000 size.2))

def resizeLayout (w : Window) (size : Nat × Nat) (context : Option (Given × State)) : Layout :=
  Panes.resizeBorderStep (context.bind fun (g, st) => Panes.paneBorder g st w) w.layout
    (boundedResize size) (context.elim 0 fun (g, st) => Panes.scrollbarExtra g st w)

def resizeFloating (g : Given) (st : State) (w : Window) (l : Floating.Layout)
    (size : Nat × Nat) : Option Floating.Layout :=
  let plain := Panes.mixedUnzoom w l
  let fitted := (Panes.fitMixed g st (plain.floating.getD l)
    (max 1 (min 10000 size.1)) (max 1 (min 10000 size.2))
    (Panes.paneBorder g st w) (Panes.scrollbarExtra g st w)).fixStatus
      (Formats.paneStatus (Panes.zoomContext g) st w)
  if w.zoom.isSome then
    (Panes.mixedZoom g st { plain with floating := some fitted } fitted (Panes.mixedZoomTarget w)).floating
  else some fitted

def sizedWindowBase (w : Window) (size : Nat × Nat) (context : Option (Given × State)) : Window :=
  let layout := resizeLayout w size context
  let floating := context.elim w.floating (fun (g, st) =>
    w.floating.bind fun l => resizeFloating g st w l size)
  { w with layout := { layout with manual := w.layout.manual }, floating }

def sizedWindow (w : Window) (size : Nat × Nat) (context : Option (Given × State) := none) : Window :=
  let next := sizedWindowBase w size context
  { next with zoom := if w.zoom.isSome then
      context.elim w.zoom (fun (g, st) => (Panes.zoom g st (Panes.unzoom next)).zoom)
    else none }

theorem resizeLayout_from (w : Window) (size : Nat × Nat) (context : Option (Given × State)) :
    Panes.ResizeFrom w.layout (resizeLayout w size context) :=
  Panes.resizeBorderStep_from _ _ _ rfl

theorem sizedWindow_zoomed (w : Window) (size : Nat × Nat) (context : Option (Given × State))
    (zoomed : (sizedWindow w size context).zoom.isSome) : w.zoom.isSome := by
  by_cases h : w.zoom.isSome
  · exact h
  · simp [sizedWindow, h] at zoomed

theorem sizedWindow_valid {w : Window} (valid : w.Valid) (size : Nat × Nat)
    (context : Option (Given × State) := none) : (sizedWindow w size context).Valid := by
  have frame := resizeLayout_from w size context
  have root : (sizedWindow w size context).layout.root.paneIds = w.layout.root.paneIds := frame.cells
  have ids : (sizedWindow w size context).layout.paneIds = w.layout.paneIds := frame.paneIds
  exact ⟨root.symm ▸ valid.layoutHasPane, ids.symm ▸ valid.paneOrder,
    ids.symm ▸ root.symm ▸ valid.paneCells, valid.activePane, valid.lastPanes⟩

def resizeOne (st : State) (w : Window) (member : w ∈ st.windows) (size : Nat × Nat)
    (g : Option Given := none) : Change st :=
  ⟨replaceWindow { st with keptRects := st.keptRects.filter fun e => !w.panes.any (·.id == e.1) }
      (sizedWindow w size (g.map (·, st))), fun wf =>
    replaceWindow_samePanes_wellFormed (Panes.wellFormed_withKept _ wf)
      (sizedWindow_valid (wf.windowsValid w member) size (g.map (·, st)))
      (fun old ho eq => by
        have same : old = w := Panes.same_of_mem_nodup_map wf.windowIds ho member eq
        subst old
        exact .refl _), fun _ cf => ⟨cf.lastSessions, cf.counts⟩, Clients.GroupsPreserved.refl st⟩

abbrev ResizePlan := List (Nat × (Nat × Nat))

def planResize (g : Given) (st : State) (ids : List Nat) : Except String ResizePlan :=
  ids.filterMapM fun id => do
    let some w := windowById st id | return none
    return (← sizeFor g st w).map (id, ·)

def manualSize (g : Given) (st : State) (id : Nat) : Bool :=
  Sessions.optionNumber g st (.window id) "window-size" == 2

def applyResizePlan (st : State) (plan : ResizePlan) (g : Option Given := none) : Change st × List String :=
  match plan with
  | [] => (unchanged st, [])
  | (id, size) :: rest =>
    match h : windowById st id with
    | none => applyResizePlan st rest g
    | some w =>
      let change := resizeOne st w (List.mem_of_find?_eq_some h) size g
      let (later, events) := applyResizePlan change.state rest g
      let resized := sizedWindow w size (g.map (·, st))
      let same := Formats.floatingWindowSize resized == Formats.floatingWindowSize w
      (change.next later, ["window-layout-changed"] ++
        (if same then [] else ["window-resized"]) ++ events)

def resizeAll (g : Given) (st : State) (ids : List Nat) :
    Except String (Change st × List String) :=
  (planResize g st ids).map (fun plan => applyResizePlan st plan (some g))

def readyDeferredSize (st : State) (id : Nat) : Bool :=
  st.sessions.any fun s =>
    s.attached != 0 && (linkAt s s.current).any (·.window == id)

def recordDeferredSizes (st : State) (pending scheduled : ResizePlan) (applied : List Nat) :
    ResizePlan :=
  let pending := pending.filter fun (id, _) => (windowById st id).isSome && !applied.contains id
  scheduled.foldl (fun requests (id, size) =>
    match windowById st id with
    | none => requests
    | some w =>
      if (requests.lookup id).getD (Formats.floatingWindowSize w) == size then requests
      else setAssoc requests id (some size)) pending

def dueSizes (st : State) (plan : ResizePlan) : ResizePlan :=
  st.windows.filterMap fun w =>
    if readyDeferredSize st w.id then (plan.lookup w.id).map (w.id, ·) else none

def applyDeferredSizes (st : State) (plan : ResizePlan) (g : Option Given := none) : Change st × List String :=
  applyResizePlan st (dueSizes st plan) g

def remainingDeferredSizes (st : State) (plan : ResizePlan) : ResizePlan :=
  plan.filter fun (id, _) => (windowById st id).isSome && !readyDeferredSize st id

structure Recalculation (st : State) where
  change : Change st
  pending : ResizePlan
  layouts : List Nat
  repeatedLayouts : List Nat := []

def recalculate (g : Given) (st : State) (plan : ResizePlan) : Recalculation st :=
  let due := dueSizes st plan
  let change := (applyResizePlan st due (some g)).1
  ⟨change, remainingDeferredSizes change.state plan, due.map Prod.fst, []⟩

def afterClientExit (g : Given) {st : State} (first : Recalculation st)
    (scheduled : ResizePlan) : Recalculation st :=
  let retries := first.layouts.filterMap fun id => do
    let _ ← scheduled.lookup id
    let w ← windowById first.change.state id
    let wanted ← (sizeFor g first.change.state w).toOption.getD none
    if wanted == Formats.floatingWindowSize w then none else some (id, wanted)
  let change := first.change.next (applyResizePlan first.change.state retries (some g)).1
  { first with change, repeatedLayouts := retries.map Prod.fst }

theorem resizeFrame (st : State) (plan : ResizePlan) (g : Option Given) :
    (applyResizePlan st plan g).1.state.sessions = st.sessions ∧
    (applyResizePlan st plan g).1.state.windows.map Window.id = st.windows.map Window.id := by
  induction plan generalizing st with
  | nil => exact ⟨rfl, rfl⟩
  | cons request rest ih =>
    obtain ⟨id, size⟩ := request
    unfold applyResizePlan
    split
    · exact ih st
    · rename_i w found
      have next := ih (resizeOne st w (List.mem_of_find?_eq_some found) size g).state
      refine ⟨next.1, next.2.trans ?_⟩
      simp only [resizeOne, replaceWindow, List.map_map]
      apply List.map_congr_left
      intro old member
      by_cases same : old.id = w.id <;> simp [Function.comp_def, same, sizedWindow, sizedWindowBase]

theorem lookup_filter_waiting (st : State) (plan : ResizePlan) (id : Nat)
    (ready : readyDeferredSize st id = true) :
    (remainingDeferredSizes st plan).lookup id = none := by
  rw [List.lookup_eq_none_iff]
  intro item member
  have waiting := (List.mem_filter.mp member).2
  cases hit : id == item.1 with
  | false => simp [bne, hit]
  | true =>
    have same : id = item.1 := beq_iff_eq.mp hit
    simp [← same, ready] at waiting

theorem recalculate_idempotent (g : Given) (st : State) (plan : ResizePlan) :
    let first := recalculate g st plan
    let second := recalculate g first.change.state first.pending
    second.change.state = first.change.state ∧ second.pending = first.pending ∧ second.layouts = [] := by
  dsimp only [recalculate]
  let next := (applyResizePlan st (dueSizes st plan) (some g)).1.state
  have empty : dueSizes next (remainingDeferredSizes next plan) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro w _
    by_cases ready : readyDeferredSize next w.id = true
    · simp [ready, lookup_filter_waiting _ _ _ ready]
    · simp [ready]
  change (applyResizePlan next (dueSizes next (remainingDeferredSizes next plan)) (some g)).1.state = next ∧
    remainingDeferredSizes (applyResizePlan next (dueSizes next (remainingDeferredSizes next plan)) (some g)).1.state
      (remainingDeferredSizes next plan) = remainingDeferredSizes next plan ∧
    (dueSizes next (remainingDeferredSizes next plan)).map Prod.fst = []
  simp only [empty, applyResizePlan, unchanged, List.map_nil, and_true, true_and]
  simp [remainingDeferredSizes, List.filter_filter]

theorem resizeFacts (st : State) (plan : ResizePlan) (g : Option Given) :
    ∀ w ∈ (applyResizePlan st plan g).1.state.windows,
      ∃ old ∈ st.windows, old.id = w.id ∧ old.layout.manual = w.layout.manual ∧
        (WF old.layout.root → WF w.layout.root) ∧ (w.zoom.isSome → old.zoom.isSome) := by
  induction plan generalizing st with
  | nil => exact fun w member => ⟨w, member, rfl, rfl, id, id⟩
  | cons request rest ih =>
    obtain ⟨key, size⟩ := request
    unfold applyResizePlan
    split
    · exact ih st
    · rename_i selected found
      have live := List.mem_of_find?_eq_some found
      intro w member
      obtain ⟨mid, inMid, key, manual, tiles, zoom⟩ := ih (resizeOne st selected live size g).state w member
      have mapped : mid ∈ st.windows.map (fun w =>
          if w.id == (sizedWindow selected size (g.map (·, st))).id
          then sizedWindow selected size (g.map (·, st)) else w) := inMid
      obtain ⟨old, inOld, same⟩ := List.mem_map.mp mapped
      change (if old.id == selected.id then sizedWindow selected size (g.map (·, st)) else old) = mid at same
      by_cases hit : old.id == selected.id
      · simp only [hit, ite_true] at same
        subst mid
        exact ⟨selected, live, key, manual,
          fun wf => tiles ((resizeLayout_from selected size (g.map (·, st))).geometry wf),
          fun h => sizedWindow_zoomed _ _ _ (zoom h)⟩
      · simp only [hit, Bool.false_eq_true, ite_false] at same
        subst mid
        exact ⟨old, inOld, key, manual, tiles, zoom⟩

theorem recalculate_wellFormed (g : Given) (st : State) (plan : ResizePlan)
    (wf : WellFormed st) :
    let next := (recalculate g st plan).change.state
    WellFormed next ∧ ((∀ w ∈ st.windows, WF w.layout.root) → ∀ w ∈ next.windows, WF w.layout.root) := by
  refine ⟨(recalculate g st plan).change.wellFormed wf, ?_⟩
  intro tiling w live
  obtain ⟨old, oldLive, _, _, tile, _⟩ := resizeFacts st (dueSizes st plan) (some g) w live
  exact tile (tiling old oldLive)

theorem recalculate_manual (g : Given) (st : State) (plan : ResizePlan)
    (w : Window) (live : w ∈ (recalculate g st plan).change.state.windows) :
    ∃ old ∈ st.windows, old.id = w.id ∧ old.layout.manual = w.layout.manual := by
  obtain ⟨old, member, key, manual, _, _⟩ := resizeFacts st (dueSizes st plan) (some g) w live
  exact ⟨old, member, key, manual⟩

end Tmuxspec.Server.Sizes
