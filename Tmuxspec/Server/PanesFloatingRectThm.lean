import Tmuxspec.Server.PanesFloatingZoomThm
import Tmuxspec.Layout.FloatingPrintThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds
open Tmuxspec.Parse (bytes)

theorem lookup_leaves_geom (t : Floating.Tree) (k : Nat) :
    (t.leaves.map (fun (id, r, _) => (id, r))).lookup k = (t.lookup k).map Prod.fst := by
  unfold Floating.Tree.lookup
  induction t.leaves with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨a, r, fl⟩
    simp only [List.map_cons, List.lookup]
    cases (k == a) with
    | true => rfl
    | false => exact ih

theorem lookup_filter_ne {α : Type} {xs : List (Nat × α)} {k id : Nat} (hne : k ≠ id) :
    (xs.filter (fun p => p.1 != id)).lookup k = xs.lookup k := by
  induction xs with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨a, v⟩
    by_cases ha : a = id
    · subst ha
      have hbk : (k == a) = false := beq_eq_false_iff_ne.mpr hne
      simp [List.filter, List.lookup, hbk, ih]
    · have hba : (a != id) = true := by simp [bne, ha]
      simp only [List.filter, hba, List.lookup]
      cases (k == a) with
      | true => rfl
      | false => exact ih

theorem lookup_editActual_other (l : Floating.Layout) (id : Nat) (r : Rect) {k : Nat} (hne : k ≠ id) :
    (editActual l id r).actual.lookup k = l.actual.lookup k := by
  unfold editActual
  have hbk : (k == id) = false := beq_eq_false_iff_ne.mpr hne
  simp only [List.lookup, hbk]
  exact lookup_filter_ne hne

theorem windowById_replaceWindow_same {st : State} {w w' : Window}
    (wf : WellFormed st) (live : w ∈ st.windows) (hid : w'.id = w.id) :
    windowById (replaceWindow st w') w.id = some w' := by
  unfold windowById replaceWindow
  have haux : ∀ ws : List Window, (ws.map Window.id).Nodup → w ∈ ws →
      (ws.map (fun x => if x.id == w'.id then w' else x)).find? (·.id == w.id) = some w' := by
    intro ws hnd hmem
    induction ws with
    | nil => cases hmem
    | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.map_cons, List.find?_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simp [hid]
      · have hne : x.id ≠ w.id := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨w, hrest, rfl⟩)
        have hb1 : (x.id == w'.id) = false := beq_eq_false_iff_ne.mpr (hid.symm ▸ hne)
        have hb2 : (x.id == w.id) = false := beq_eq_false_iff_ne.mpr hne
        simp only [hb1, Bool.false_eq_true, ite_false, hb2]
        exact ih hnd.2 hrest
  exact haux st.windows wf.windowIds live

theorem paneRectIn_frame (ctx : Formats.Context) {st st' : State} {w w' : Window}
    (root : Cell) (p : Pane) (hopt : st'.options = st.options) (hid : w'.id = w.id) :
    Formats.paneRectIn ctx st' w' root p = Formats.paneRectIn ctx st w root p := by
  unfold Formats.paneRectIn Formats.paneStatus Formats.optionNumber
  rw [hopt, hid]

theorem unzoomedPaneRect_of_same_lookup (ctx : Formats.Context) {st st' : State}
    {w w' : Window} {l l' : Floating.Layout} {p : Pane}
    (hopt : st'.options = st.options) (hid : w'.id = w.id)
    (hfl : w.floating = some l) (hfl' : w'.floating = some l')
    (hlook : l'.root.lookup p.id = l.root.lookup p.id)
    (htiles : l'.root.tiles = l.root.tiles)
    (hmem : p.id ∈ l.root.owned) :
    Formats.unzoomedPaneRect ctx st' w' p = Formats.unzoomedPaneRect ctx st w p := by
  unfold Formats.unzoomedPaneRect Formats.unzoomedPaneRectAt
  have hst : Formats.paneStatus ctx st' w' = Formats.paneStatus ctx st w := by
    simp [Formats.paneStatus, Formats.optionNumber, hopt, hid]
  simp only [hfl, hfl', Option.bind_some, hlook, htiles, hst]
  cases hlk : l.root.lookup p.id with
  | none =>
    have his := (Floating.Tree.mem_owned_iff_lookup_isSome l.root p.id).mp hmem
    simp [hlk] at his
  | some pair =>
    rcases pair with ⟨r, b⟩
    cases b with
    | true => rfl
    | false =>
      cases l.root.tiles with
      | none => rfl
      | some root =>
        simp only [Option.bind_some]
        cases Formats.paneRectInStatus (Formats.paneStatus ctx st w) root p <;> rfl

theorem updateLiveFloating_props {st : State} {w : Window} {l current : Floating.Layout}
    (wf : WellFormed st) (live : w ∈ st.windows) :
    let l' := if w.zoom.isSome then { l with
      live := some (mixedZoomTarget w, current.root)
      liveApplied := current.liveApplied
      zOrder := current.zOrder }
      else current
    let w' := floatWindowWith w l'
    windowById (updateLiveFloating st w l current) w.id = some w' ∧
      w'.floating = some l' ∧ w'.panes = w.panes ∧ w'.zoom = w.zoom ∧
      w'.id = w.id ∧ w'.layout = w.layout ∧ w'.focus = w.focus ∧
      (updateLiveFloating st w l current).options = st.options := by
  refine ⟨windowById_replaceWindow_same wf live rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem resizeOverZoomFloating_partial_frame (ctx : Formats.Context)
    {g : Given} {st : State} {cmd : Command} {w : Window} {l : Floating.Layout}
    {target id : Nat} {tree : Floating.Tree} {old changed : Rect} {error : Bytes}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (zoomed : w.zoom.isSome = true) (viewport : l.live = some (target, tree))
    (cell : tree.lookup id = some (old, true))
    (input : overZoomResizeInput g st cmd w l tree id = some (old, changed, some error))
    (edited : (changed == old) = false) :
    let out := resizeOverZoomFloating g st cmd w l id
    ∃ w', out.error = some error ∧ windowById out.state w.id = some w' ∧
      (Formats.floatingWindowRoot w' (w'.floating.getD l) true).lookup id = some (changed, true) ∧
      ∀ p, Formats.paneRect ctx out.state w' p = Formats.paneRect ctx st w p := by
  let root := tree.editFloat id (fun _ => changed)
  let applied := (id, (l.liveApplied.lookup id).getD old) :: l.liveApplied.filter (·.1 != id)
  let current := { l with root, liveApplied := applied }
  let stored := { l with live := some (mixedZoomTarget w, root), liveApplied := applied }
  let w' := floatWindowWith w stored
  let next := updateLiveFloating st w l current
  have ran : resizeOverZoomFloating g st cmd w l id = message next error := by
    simp only [resizeOverZoomFloating, Id.run, Pure.pure, viewport, input, edited,
      Bool.false_eq_true, ite_false, next, current, root, applied]
  have installed : windowById next w.id = some w' := by
    have found := (updateLiveFloating_props (l := l) (current := current) wf live).1
    simpa only [zoomed, ite_true] using found
  have newCell : root.lookup id = some (changed, true) :=
    lookup_editFloat_same tree (fun _ => changed) cell
  have newZoom : w'.zoom.isSome = true := zoomed
  have newFloating : w'.floating = some stored := rfl
  simp only [ran]
  refine ⟨w', rfl, installed, ?_, ?_⟩
  · simp only [newFloating, Option.getD_some, Formats.floatingWindowRoot, newZoom,
      Bool.and_true, ite_true, stored, Option.map_some]
    exact newCell
  · intro p
    have fallback := paneRectIn_frame ctx w.layout.root p (st := st) (st' := next)
      (w := w) (w' := w') rfl rfl
    have sameLayout : w'.layout = w.layout := rfl
    unfold Formats.paneRect
    simp only [message, data, newFloating, newZoom, zoomed, ite_true, viewport, stored,
      Option.isSome_some, Option.bind_some, sameLayout, fallback]
    by_cases same : p.id = id
    · simp [same, newCell, cell, applied, List.lookup]
    · have other : root.lookup p.id = tree.lookup p.id :=
        lookup_editFloat_other tree (fun _ => changed) same
      have cache : applied.lookup p.id = l.liveApplied.lookup p.id := by
        simp only [applied, List.lookup, beq_eq_false_iff_ne.mpr same]
        exact lookup_filter_ne same
      rw [other, cache]
      rfl

private theorem updateLiveFloating_keeps_rects_if_synced (ctx : Formats.Context) (status : Int)
    {st : State} {w : Window}
    {l current : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (hfl : w.floating = some l)
    (flOk : FloatingOK w)
    (hcurRoot : current.root = Formats.floatingWindowRoot w l true ∨
      ∃ r', current.root = (Formats.floatingWindowRoot w l true).editFloat id (fun _ => r'))
    (hcurActual : w.zoom.isSome = false →
      ∀ p ∈ w.panes, (p.id ≠ id ∨ Formats.paneIsFloating w p.id = false) →
        l.actual.lookup p.id = (l.fixStatus status).actual.lookup p.id →
        current.actual.lookup p.id = l.actual.lookup p.id)
    (hcurLiveApplied : ∀ p ∈ w.panes, l.liveApplied.lookup p.id = none →
      current.liveApplied.lookup p.id = none)
    (hliveIfZoom : w.zoom.isSome = true → l.live.isSome = true) :
    let st' := updateLiveFloating st w l current
    ∃ w' l', windowById st' w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = w.zoom ∧ st'.options = st.options ∧
      (∀ k, (Formats.floatingWindowRoot w' l' true).isFloat k =
        (Formats.floatingWindowRoot w l true).isFloat k) ∧
      (∀ p ∈ w.panes, p.id ≠ id ∨ Formats.paneIsFloating w p.id = false →
        l'.root.lookup p.id = l.root.lookup p.id ∧
        (Formats.floatingWindowRoot w' l' true).lookup p.id =
          (Formats.floatingWindowRoot w l true).lookup p.id ∧
        Formats.unzoomedPaneRect ctx st' w' p = Formats.unzoomedPaneRect ctx st w p ∧
        ((if w.zoom.isSome then l.liveApplied.lookup p.id = none
          else l.actual.lookup p.id = (l.fixStatus status).actual.lookup p.id) →
          Formats.paneRect ctx st' w' p = Formats.paneRect ctx st w p)) := by
  let l' := if w.zoom.isSome then { l with
    live := some (mixedZoomTarget w, current.root)
    liveApplied := current.liveApplied
    zOrder := current.zOrder }
    else current
  let w' := floatWindowWith w l'
  have hup := updateLiveFloating_props (l := l) (current := current) wf live
  refine ⟨w', l', hup.1, hup.2.1, hup.2.2.1, hup.2.2.2.1, hup.2.2.2.2.2.2.2, ?_, ?_⟩
  · intro k
    have hvis' : Formats.floatingWindowRoot w' l' true = current.root := by
      unfold Formats.floatingWindowRoot
      cases hz : w.zoom with
      | none => simp [w', l', hz, floatWindowWith]
      | some _ => simp [w', l', hz, floatWindowWith]
    rw [hvis']
    rcases hcurRoot with hEq | ⟨r', hEq⟩
    · rw [hEq]
    · rw [hEq]
      exact tree_isFloat_of_paneClasses (Floating.Tree.classes_editFloat _ _ _) k
  · intro p hp hcond
    have hpMemRoot : p.id ∈ l.root.owned := by
      rw [Floating.Tree.owned_eq_classes]
      exact (flOk.members l hfl).mem_iff.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hvis' : Formats.floatingWindowRoot w' l' true = current.root := by
      unfold Formats.floatingWindowRoot
      cases hz : w.zoom with
      | none => simp [w', l', hz, floatWindowWith]
      | some _ => simp [w', l', hz, floatWindowWith]
    have hcurLk : current.root.lookup p.id = (Formats.floatingWindowRoot w l true).lookup p.id := by
      rcases hcurRoot with hEq | ⟨r', hEq⟩
      · rw [hEq]
      · rw [hEq]
        rcases hcond with hne | hnotfl
        · exact lookup_editFloat_other _ _ hne
        · have hnf : (Formats.floatingWindowRoot w l true).isFloat p.id = false := by
            simpa [Formats.paneIsFloating, hfl] using hnotfl
          exact lookup_editFloat_tiled _ _ _ _ hnf
    have hvisLk : (Formats.floatingWindowRoot w' l' true).lookup p.id =
        (Formats.floatingWindowRoot w l true).lookup p.id := by
      rw [hvis', hcurLk]
    cases hz : w.zoom with
    | none =>
      have hl'Eq : l' = current := by simp [l', hz]
      have hvisEq : Formats.floatingWindowRoot w l true = l.root := by
        simp [Formats.floatingWindowRoot, hz]
      have hrootLk : l'.root.lookup p.id = l.root.lookup p.id := by
        rw [hl'Eq, hcurLk, hvisEq]
      have htilesEq : l'.root.tiles = l.root.tiles := by
        rw [hl'Eq]
        rcases hcurRoot with hEq | ⟨r', hEq⟩
        · rw [hEq, hvisEq]
        · rw [hEq, Floating.Tree.tiles_editFloat, hvisEq]
      have hunz := unzoomedPaneRect_of_same_lookup ctx hup.2.2.2.2.2.2.2 hup.2.2.2.2.1 hfl hup.2.1
        hrootLk htilesEq hpMemRoot
      refine ⟨hrootLk, hvisLk, hunz, ?_⟩
      intro hsync
      have synced : l.actual.lookup p.id = (l.fixStatus status).actual.lookup p.id := by
        simpa only [hz, Option.isSome_none, Bool.false_eq_true, ite_false] using hsync
      unfold Formats.paneRect
      have hactEq : l'.actual.lookup p.id = l.actual.lookup p.id := by
        rw [hl'Eq]
        exact hcurActual (by simp [hz]) p hp hcond synced
      have hflW' : w'.floating = some l' := rfl
      have hzmW' : w'.zoom = none := hz
      have hlayW' : w'.layout = w.layout := rfl
      have hopt' : (updateLiveFloating st w l current).options = st.options := rfl
      have hidW' : w'.id = w.id := rfl
      simp only [hfl, hflW', hz, hzmW', Option.isSome_none, Bool.false_eq_true, ite_false,
        Option.orElse]
      rw [hactEq, hlayW', paneRectIn_frame ctx w.layout.root p hopt' hidW']
    | some cache =>
      have hl'Eq : l' = { l with
        live := some (mixedZoomTarget w, current.root)
        liveApplied := current.liveApplied
        zOrder := current.zOrder } := by
        simp [l', hz]
      have hrootEq : l'.root = l.root := by rw [hl'Eq]
      have hrootLk : l'.root.lookup p.id = l.root.lookup p.id := by rw [hrootEq]
      have htilesEq : l'.root.tiles = l.root.tiles := by rw [hrootEq]
      have hunz := unzoomedPaneRect_of_same_lookup ctx hup.2.2.2.2.2.2.2 hup.2.2.2.2.1 hfl hup.2.1
        hrootLk htilesEq hpMemRoot
      refine ⟨hrootLk, hvisLk, hunz, ?_⟩
      intro hsync
      have applied : l.liveApplied.lookup p.id = none := by
        simpa only [hz, Option.isSome_some, ite_true] using hsync
      have nextApplied := hcurLiveApplied p hp applied
      have hliveSome := hliveIfZoom (by simp [hz])
      cases hlv : l.live with
      | none => simp [hlv] at hliveSome
      | some pair =>
        rcases pair with ⟨zt, tree⟩
        have hvisTree : Formats.floatingWindowRoot w l true = tree := by
          simp [Formats.floatingWindowRoot, hz, hlv]
        have hflW' : w'.floating = some l' := rfl
        have hzmW' : w'.zoom = some cache := hz
        have hlayW' : w'.layout = w.layout := rfl
        have hopt' : (updateLiveFloating st w l current).options = st.options := rfl
        have hidW' : w'.id = w.id := rfl
        unfold Formats.paneRect
        simp only [hfl, hflW', hz, hzmW', Option.isSome_some, ite_true, hlv, hl'Eq,
          Option.bind_some, applied, nextApplied, Option.getD_none]
        rw [hcurLk, hvisTree, hlayW', paneRectIn_frame ctx w.layout.root p hopt' hidW']

theorem updateLiveFloating_keeps_rects (ctx : Formats.Context) {st : State} {w : Window}
    {l current : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (hfl : w.floating = some l)
    (flOk : FloatingOK w)
    (hcurRoot : current.root = Formats.floatingWindowRoot w l true ∨
      ∃ r', current.root = (Formats.floatingWindowRoot w l true).editFloat id (fun _ => r'))
    (hcurActual : current.actual = l.actual ∨
      current.actual = current.root.leaves.map (fun (k, g, _) => (k, g)) ∨
      ∀ p ∈ w.panes, (p.id ≠ id ∨ Formats.paneIsFloating w p.id = false) →
        current.actual.lookup p.id = l.actual.lookup p.id)
    (hcurLiveApplied : ∀ p ∈ w.panes, l.liveApplied.lookup p.id = none →
      current.liveApplied.lookup p.id = none)
    (hliveIfZoom : w.zoom.isSome = true → l.live.isSome = true) :
    let st' := updateLiveFloating st w l current
    ∃ w' l', windowById st' w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = w.zoom ∧ st'.options = st.options ∧
      (∀ k, (Formats.floatingWindowRoot w' l' true).isFloat k =
        (Formats.floatingWindowRoot w l true).isFloat k) ∧
      (∀ p ∈ w.panes, p.id ≠ id ∨ Formats.paneIsFloating w p.id = false →
        l'.root.lookup p.id = l.root.lookup p.id ∧
        (Formats.floatingWindowRoot w' l' true).lookup p.id =
          (Formats.floatingWindowRoot w l true).lookup p.id ∧
        Formats.unzoomedPaneRect ctx st' w' p = Formats.unzoomedPaneRect ctx st w p ∧
        ((if w.zoom.isSome then l.liveApplied.lookup p.id = none
          else l.actual.lookup p.id = (l.root.lookup p.id).map Prod.fst) →
          Formats.paneRect ctx st' w' p = Formats.paneRect ctx st w p)) := by
  have fitted (layout : Floating.Layout) (k : Nat) :
      (layout.fixStatus 0).actual.lookup k = (layout.root.lookup k).map Prod.fst := by
    simpa [Floating.Layout.fixStatus] using lookup_leaves_geom layout.root k
  have kept : w.zoom.isSome = false →
      ∀ p ∈ w.panes, (p.id ≠ id ∨ Formats.paneIsFloating w p.id = false) →
        l.actual.lookup p.id = (l.fixStatus 0).actual.lookup p.id →
        current.actual.lookup p.id = l.actual.lookup p.id := by
    intro hz p hp hc synced
    rcases hcurActual with hA | hA | hA
    · rw [hA]
    · have hvisible : Formats.floatingWindowRoot w l true = l.root := by
        simp [Formats.floatingWindowRoot, hz]
      have hlookup : current.root.lookup p.id = l.root.lookup p.id := by
        rcases hcurRoot with hEq | ⟨r', hEq⟩
        · rw [hEq, hvisible]
        · rw [hEq, hvisible]
          rcases hc with hne | hnotfl
          · exact lookup_editFloat_other _ _ hne
          · have hnf : l.root.isFloat p.id = false := by
              simpa [Formats.paneIsFloating, hfl, hvisible] using hnotfl
            exact lookup_editFloat_tiled _ _ _ _ hnf
      rw [hA, lookup_leaves_geom, hlookup, ← fitted l p.id, ← synced]
    · exact hA p hp hc
  simpa only [fitted] using
    updateLiveFloating_keeps_rects_if_synced ctx 0 wf live hfl flOk hcurRoot kept hcurLiveApplied hliveIfZoom

theorem moveFloating_keeps_rects (ctx : Formats.Context) {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (hfl : w.floating = some l) (flOk : FloatingOK w) :
    let st' := (moveFloating g st inv cmd t w l id).state
    ∃ w' l', windowById st' w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = w.zoom ∧ st'.options = st.options ∧
      (∀ k, (Formats.floatingWindowRoot w' l' true).isFloat k =
        (Formats.floatingWindowRoot w l true).isFloat k) ∧
      (∀ p ∈ w.panes, p.id ≠ id ∨ Formats.paneIsFloating w p.id = false →
        l'.root.lookup p.id = l.root.lookup p.id ∧
        (Formats.floatingWindowRoot w' l' true).lookup p.id =
          (Formats.floatingWindowRoot w l true).lookup p.id ∧
        Formats.unzoomedPaneRect ctx st' w' p = Formats.unzoomedPaneRect ctx st w p ∧
        ((if w.zoom.isSome then l.liveApplied.lookup p.id = none
          else l.actual.lookup p.id =
            (l.fixStatus (Formats.paneStatus (zoomContext g) st w)).actual.lookup p.id) →
          Formats.paneRect ctx st' w' p = Formats.paneRect ctx st w p)) := by
  have hsame : ∃ w' l', windowById st w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = w.zoom ∧ st.options = st.options ∧
      (∀ k, (Formats.floatingWindowRoot w' l' true).isFloat k =
        (Formats.floatingWindowRoot w l true).isFloat k) ∧
      (∀ p ∈ w.panes, p.id ≠ id ∨ Formats.paneIsFloating w p.id = false →
        l'.root.lookup p.id = l.root.lookup p.id ∧
        (Formats.floatingWindowRoot w' l' true).lookup p.id =
          (Formats.floatingWindowRoot w l true).lookup p.id ∧
        Formats.unzoomedPaneRect ctx st w' p = Formats.unzoomedPaneRect ctx st w p ∧
        ((if w.zoom.isSome then l.liveApplied.lookup p.id = none
          else l.actual.lookup p.id =
            (l.fixStatus (Formats.paneStatus (zoomContext g) st w)).actual.lookup p.id) →
          Formats.paneRect ctx st w' p = Formats.paneRect ctx st w p)) :=
    ⟨w, l, windowById_of_mem wf live, hfl, rfl, rfl, rfl, fun _ => rfl,
      fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
  unfold moveFloating
  simp only [Id.run, Pure.pure]
  cases hlk : (Formats.floatingWindowRoot w l true).lookup id with
  | none => exact hsame
  | some pair =>
    rcases pair with ⟨r, b⟩
    cases b with
    | false => exact hsame
    | true =>
      have hliveZoom : w.zoom.isSome = true → l.live.isSome = true := by
        intro hz
        cases hlv : l.live with
        | some _ => rfl
        | none =>
          have hvis : Formats.floatingWindowRoot w l true =
              .pane w.focus.active ⟨0, 0, l.width, l.height⟩ false := by
            simp [Formats.floatingWindowRoot, hz, hlv]
          rw [hvis] at hlk
          simp [Floating.Tree.lookup, Floating.Tree.leaves, List.lookup] at hlk
          split at hlk <;> cases hlk
      let active := { l with root := Formats.floatingWindowRoot w l true }
      let status := Formats.paneStatus (zoomContext g) st w
      have actual (changed : Rect) (hz : w.zoom.isSome = false) (p : Pane)
          (hc : p.id ≠ id ∨ Formats.paneIsFloating w p.id = false)
          (synced : l.actual.lookup p.id = (l.fixStatus status).actual.lookup p.id) :
          (editActual (active.fixStatus status) id changed).actual.lookup p.id = l.actual.lookup p.id := by
        have different : p.id ≠ id := by
          rcases hc with h | h
          · exact h
          · intro same
            rw [same] at h
            simp [Formats.paneIsFloating, hfl, Floating.Tree.isFloat, hlk] at h
        rw [lookup_editActual_other _ _ _ different, synced]
        simp [active, Formats.floatingWindowRoot, hz]
      dsimp only
      cases hP : flag cmd 'P' with
      | some name =>
        simp only [hP]
        cases hord : l.namedOrderWith (Formats.floatingWindowRoot w l true) id (textOf name) with
        | some order =>
          simp only [hord]
          exact updateLiveFloating_keeps_rects_if_synced ctx status wf live hfl flOk (.inl rfl)
            (fun _ _ _ _ _ => rfl) (fun _ _ h => h) hliveZoom
        | none =>
          simp only [hord]
          cases hpos : Floating.namedPosition l.width l.height r (floatBorder g st id) (textOf name) with
          | none => exact hsame
          | some xy =>
            simp only [hpos]
            by_cases heq : (Floating.relocate r xy.1 xy.2 == r) = true
            · simp only [heq, ite_true]
              exact updateLiveFloating_keeps_rects_if_synced ctx status wf live hfl flOk (.inl rfl)
                (fun _ _ _ _ _ => rfl) (fun _ _ h => h) hliveZoom
            · have hne : (Floating.relocate r xy.1 xy.2 == r) = false := Bool.eq_false_iff.mpr heq
              simp only [hne, Bool.false_eq_true, ite_false]
              exact updateLiveFloating_keeps_rects_if_synced ctx status wf live hfl flOk
                (.inr ⟨Floating.relocate r xy.1 xy.2, rfl⟩)
                (fun hz p _ => actual _ hz p) (fun _ _ _ => rfl)
                hliveZoom
      | none =>
        simp only [hP]
        cases hzFlag : flag cmd 'z' with
        | some raw =>
          simp only [hzFlag]
          cases hnum : Options.strtonumCause raw 0 4294967295 with
          | error e => exact hsame
          | ok rank =>
            simp only [hnum]
            exact updateLiveFloating_keeps_rects_if_synced ctx status wf live hfl flOk (.inl rfl)
              (fun _ _ _ _ _ => rfl) (fun _ _ h => h) hliveZoom
        | none =>
          simp only [hzFlag]
          cases hoff : floatOffset g st inv cmd t l r (floatBorder g st id) with
          | none => exact hsame
          | some parsed =>
            simp only [hoff]
            cases parsed with
            | error e => exact hsame
            | ok xy =>
              by_cases heq : (Floating.relocate r xy.1 xy.2 == r) = true
              · simp only [heq, ite_true]
                exact hsame
              · have hne : (Floating.relocate r xy.1 xy.2 == r) = false := Bool.eq_false_iff.mpr heq
                simp only [hne, Bool.false_eq_true, ite_false]
                exact updateLiveFloating_keeps_rects_if_synced ctx status wf live hfl flOk
                  (.inr ⟨Floating.relocate r xy.1 xy.2, rfl⟩)
                  (fun hz p _ => actual _ hz p) (fun _ _ _ => rfl)
                  hliveZoom

theorem runFloating_move_keeps_rects (ctx : Formats.Context) {g : Given} {st : State}
    {inv : Invocation} {cmd : Command} {t : Find.FindState} {w : Window}
    {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "move-pane") (mouse : has cmd 'M' = false)
    (geometry : floatMoveFlags.any (has cmd) = true)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (hfl : w.floating = some l) (wf : WellFormed st) (flOk : FloatingOK w)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    let id := t.pane.getD w.focus.active
    ∃ w' l', windowById step.state w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = w.zoom ∧ step.state.options = st.options ∧
      (∀ k, (Formats.floatingWindowRoot w' l' true).isFloat k =
        (Formats.floatingWindowRoot w l true).isFloat k) ∧
      (∀ p ∈ w.panes, p.id ≠ id ∨ Formats.paneIsFloating w p.id = false →
        l'.root.lookup p.id = l.root.lookup p.id ∧
        (Formats.floatingWindowRoot w' l' true).lookup p.id =
          (Formats.floatingWindowRoot w l true).lookup p.id ∧
        Formats.unzoomedPaneRect ctx step.state w' p = Formats.unzoomedPaneRect ctx st w p ∧
        ((if w.zoom.isSome then l.liveApplied.lookup p.id = none
          else l.actual.lookup p.id =
            (l.fixStatus (Formats.paneStatus (zoomContext g) st w)).actual.lookup p.id) →
          Formats.paneRect ctx step.state w' p = Formats.paneRect ctx st w p)) := by
  have live := zoomTarget_mem target
  let engine := floatingTargetGiven g st cmd
  let id := t.pane.getD w.focus.active
  let handle := withTarget engine st inv cmd 's' .pane { defaultMarked := true } fun _ =>
    moveFloating engine st inv cmd t w l id
  have dispatch : floatTransition g st inv cmd = some handle := by
    simp [floatTransition, name, mouse, geometry, target, engine, hfl, handle, id]
  unfold runFloatingUnchecked at ran
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  have hsame : ∃ w' l', windowById st w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = w.zoom ∧ st.options = st.options ∧
      (∀ k, (Formats.floatingWindowRoot w' l' true).isFloat k =
        (Formats.floatingWindowRoot w l true).isFloat k) ∧
      (∀ p ∈ w.panes, p.id ≠ id ∨ Formats.paneIsFloating w p.id = false →
        l'.root.lookup p.id = l.root.lookup p.id ∧
        (Formats.floatingWindowRoot w' l' true).lookup p.id =
          (Formats.floatingWindowRoot w l true).lookup p.id ∧
        Formats.unzoomedPaneRect ctx st w' p = Formats.unzoomedPaneRect ctx st w p ∧
        ((if w.zoom.isSome then l.liveApplied.lookup p.id = none
          else l.actual.lookup p.id =
            (l.fixStatus (Formats.paneStatus (zoomContext g) st w)).actual.lookup p.id) →
          Formats.paneRect ctx st w' p = Formats.paneRect ctx st w p)) :=
    ⟨w, l, windowById_of_mem wf live, hfl, rfl, rfl, rfl, fun _ => rfl,
      fun _ _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩⟩
  apply finishFloating_property (P := fun out =>
    ∃ w' l', windowById out w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = w.zoom ∧ out.options = st.options ∧
      (∀ k, (Formats.floatingWindowRoot w' l' true).isFloat k =
        (Formats.floatingWindowRoot w l true).isFloat k) ∧
      (∀ p ∈ w.panes, p.id ≠ id ∨ Formats.paneIsFloating w p.id = false →
        l'.root.lookup p.id = l.root.lookup p.id ∧
        (Formats.floatingWindowRoot w' l' true).lookup p.id =
          (Formats.floatingWindowRoot w l true).lookup p.id ∧
        Formats.unzoomedPaneRect ctx out w' p = Formats.unzoomedPaneRect ctx st w p ∧
        ((if w.zoom.isSome then l.liveApplied.lookup p.id = none
          else l.actual.lookup p.id =
            (l.fixStatus (Formats.paneStatus (zoomContext g) st w)).actual.lookup p.id) →
          Formats.paneRect ctx out w' p = Formats.paneRect ctx st w p)))
    hsame
  unfold handle withTarget
  split
  · exact moveFloating_keeps_rects ctx wf live hfl flOk
  · rename_i _ reported _ _
    cases reported <;> exact hsame
  · exact hsame

theorem floatingPaneRank_of_float {w : Window} {l : Floating.Layout} {id : Nat}
    (hfl : w.floating = some l) (nd : l.zOrder.Nodup) (hmem : id ∈ l.zOrder)
    (his : (Formats.floatingWindowRoot w l true).isFloat id = true) :
    Formats.floatingPaneRank w id =
      (l.zOrder.filter (Formats.floatingWindowRoot w l true).isFloat).idxOf id := by
  simp only [Formats.floatingPaneRank, hfl, Option.elim_some, his, ite_true, Nat.add_zero]
  exact Floating.takeWhile_filter_length_eq_idxOf nd hmem his

theorem takeWhile_filter_eq_all_of_above {root : Floating.Tree} {xs : List Nat} {q : Nat}
    (hmem : q ∈ xs) (hnf : root.isFloat q = false) (habove : FloatsAboveTiles root xs) :
    (xs.takeWhile (· != q)).filter root.isFloat = xs.filter root.isFloat := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    have hpair := List.pairwise_cons.mp habove
    by_cases heq : x = q
    · subst heq
      have hnone : rest.filter root.isFloat = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy hfy
        have hqx := hpair.1 y hy hfy
        rw [hnf] at hqx
        cases hqx
      simp [List.takeWhile, hnf, hnone]
    · have hne : (x != q) = true := bne_iff_ne.mpr heq
      have hrest : q ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl heq
        · exact hr
      have hih := ih hrest hpair.2
      simp only [List.takeWhile, hne, List.filter_cons]
      cases root.isFloat x <;> simp [hih]

theorem floatingPaneRank_nonfloat_aboveTiles {w : Window} {l : Floating.Layout} {q : Nat}
    (hfl : w.floating = some l) (hmem : q ∈ l.zOrder)
    (hnf : (Formats.floatingWindowRoot w l true).isFloat q = false)
    (habove : FloatsAboveTiles (Formats.floatingWindowRoot w l true) l.zOrder) :
    Formats.floatingPaneRank w q =
      (l.zOrder.filter (Formats.floatingWindowRoot w l true).isFloat).length + 1 := by
  simp only [Formats.floatingPaneRank, hfl, Option.elim_some, hnf, Bool.false_eq_true, ite_false]
  rw [takeWhile_filter_eq_all_of_above hmem hnf habove]

theorem floatsAboveTiles_partition {root : Floating.Tree} {xs : List Nat}
    (h : FloatsAboveTiles root xs) :
    xs.takeWhile root.isFloat = xs.filter root.isFloat ∧
    xs.dropWhile root.isFloat = xs.filter (fun x => !root.isFloat x) := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x rest ih =>
    have hpair := List.pairwise_cons.mp h
    have hih := ih hpair.2
    cases hfx : root.isFloat x with
    | true =>
      simp only [List.takeWhile, List.dropWhile, List.filter_cons, hfx, Bool.not_true,
        Bool.false_eq_true, ite_false]
      exact ⟨congrArg (x :: ·) hih.1, hih.2⟩
    | false =>
      have hnone : rest.filter root.isFloat = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy hfy
        have hxf := hpair.1 y hy hfy
        rw [hfx] at hxf
        cases hxf
      have hall : rest.filter (fun y => !root.isFloat y) = rest := by
        apply List.filter_eq_self.mpr
        intro y hy
        cases hfy : root.isFloat y with
        | false => rfl
        | true =>
          have hxf := hpair.1 y hy hfy
          rw [hfx] at hxf
          cases hxf
      simp [List.takeWhile, List.dropWhile, hfx, hnone, hall]

theorem floatsAboveTiles_append {root : Floating.Tree} {xs ys : List Nat}
    (hx : ∀ x ∈ xs, root.isFloat x = true)
    (hy : ∀ y ∈ ys, root.isFloat y = false) :
    FloatsAboveTiles root (xs ++ ys) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => exact List.Pairwise.nil
    | cons b bs ihb =>
      refine List.pairwise_cons.mpr ⟨?_, ihb (fun z hz => hy z (List.mem_cons_of_mem _ hz))⟩
      intro z hz hfz
      have hzf := hy z (List.mem_cons_of_mem _ hz)
      rw [hzf] at hfz
      cases hfz
  | cons a as iha =>
    refine List.pairwise_cons.mpr ⟨?_, iha (fun z hz => hx z (List.mem_cons_of_mem _ hz))⟩
    intro z _ _
    exact hx a (by simp)

theorem floatsAboveTiles_erase {root : Floating.Tree} {xs : List Nat} (id : Nat)
    (h : FloatsAboveTiles root xs) : FloatsAboveTiles root (xs.erase id) :=
  h.sublist List.erase_sublist

theorem moveInOrder_floatsAboveTiles {root : Floating.Tree} {xs : List Nat} {id pos : Nat}
    (h : FloatsAboveTiles root xs) (hf : root.isFloat id = true)
    (hpos : pos ≤ ((xs.erase id).filter root.isFloat).length) :
    FloatsAboveTiles root (Floating.moveInOrder xs id pos) := by
  unfold Floating.moveInOrder
  dsimp only
  let rest := xs.erase id
  have hrest : FloatsAboveTiles root rest := floatsAboveTiles_erase id h
  obtain ⟨htw, hdw⟩ := floatsAboveTiles_partition hrest
  have hsplit : rest = rest.filter root.isFloat ++ rest.filter (fun x => !root.isFloat x) := by
    rw [← htw, ← hdw, List.takeWhile_append_dropWhile]
  let fs := rest.filter root.isFloat
  let ts := rest.filter (fun x => !root.isFloat x)
  have htake : rest.take pos = fs.take pos := by
    rw [hsplit, List.take_append_of_le_length hpos]
  have hdrop : rest.drop pos = fs.drop pos ++ ts := by
    rw [hsplit, List.drop_append_of_le_length hpos]
  change FloatsAboveTiles root (rest.take pos ++ id :: rest.drop pos)
  rw [htake, hdrop]
  have hfsAll : ∀ x ∈ fs.take pos ++ [id] ++ fs.drop pos, root.isFloat x = true := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact (List.mem_filter.mp (List.mem_of_mem_take h1a)).2
      · simp only [List.mem_singleton] at h1b; subst h1b; exact hf
    · exact (List.mem_filter.mp (List.mem_of_mem_drop h2)).2
  have htsAll : ∀ y ∈ ts, root.isFloat y = false := by
    intro y hy
    have := (List.mem_filter.mp hy).2
    cases hfy : root.isFloat y <;> simp [hfy] at this <;> rfl
  have heq : fs.take pos ++ id :: (fs.drop pos ++ ts) =
      (fs.take pos ++ [id] ++ fs.drop pos) ++ ts := by
    simp [List.append_assoc]
  rw [heq]
  exact floatsAboveTiles_append hfsAll htsAll

theorem insertRank_floatsAboveTiles {l : Floating.Layout} {id index : Nat}
    (h : FloatsAboveTiles l.root l.zOrder) (hf : l.root.isFloat id = true) :
    FloatsAboveTiles l.root (l.insertRank id index) := by
  unfold Floating.Layout.insertRank
  have hrest := floatsAboveTiles_erase id h
  have htw := (floatsAboveTiles_partition hrest).1
  apply moveInOrder_floatsAboveTiles h hf
  rw [htw, List.length_take]
  exact Nat.min_le_right _ _

theorem rankPosition_le_takeWhile (isFloat isShown : Nat → Bool) (index : Nat)
    (xs : List Nat) (n : Nat) :
    Floating.rankPosition isFloat isShown index xs n ≤ (xs.takeWhile isFloat).length := by
  induction xs generalizing n with
  | nil => simp [Floating.rankPosition]
  | cons x rest ih =>
    simp only [Floating.rankPosition, List.takeWhile]
    cases hfx : isFloat x with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.length_cons]
      cases hs : isShown x with
      | false =>
        simp only [Bool.not_false, ite_true]
        have := ih n
        omega
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        split
        · omega
        · have := ih (n + 1)
          omega

theorem rankPosition_all_shown (isFloat : Nat → Bool) (index : Nat) (xs : List Nat) (n : Nat)
    (hshown : ∀ x ∈ xs, isFloat x = true → True) :
    Floating.rankPosition isFloat (fun _ => true) index xs n =
      min (index - n) (xs.takeWhile isFloat).length := by
  induction xs generalizing n with
  | nil => simp [Floating.rankPosition]
  | cons x rest ih =>
    simp only [Floating.rankPosition, List.takeWhile, Bool.not_true, Bool.false_eq_true, ite_false]
    cases hfx : isFloat x with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false, List.length_cons]
      by_cases hge : n ≥ index
      · simp only [hge, ite_true]
        omega
      · simp only [hge, ite_false, ih (n + 1) (fun _ _ _ => trivial)]
        omega

theorem insertRankWith_eq_insertRank_unzoomed {l : Floating.Layout} {id index : Nat}
    (hall : ∀ x ∈ l.zOrder, (l.root.lookup x).isSome = true) :
    l.insertRankWith l.root id index = l.insertRank id index := by
  unfold Floating.Layout.insertRankWith Floating.Layout.insertRank
  have hpos : ∀ (xs : List Nat) (n : Nat),
      (∀ x ∈ xs, (l.root.lookup x).isSome = true) →
      Floating.rankPosition l.root.isFloat (fun x => (l.root.lookup x).isSome) index xs n =
        min (index - n) (xs.takeWhile l.root.isFloat).length := by
    intro xs
    induction xs with
    | nil => intro n _; simp [Floating.rankPosition]
    | cons x rest ih =>
      intro n hxs
      have hx : (l.root.lookup x).isSome = true := hxs x (by simp)
      simp only [Floating.rankPosition, List.takeWhile]
      cases hfx : l.root.isFloat x with
      | false => simp
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, hx, List.length_cons]
        by_cases hge : n ≥ index
        · simp only [hge, ite_true]; omega
        · simp only [hge, ite_false, ih (n + 1) (fun y hy => hxs y (List.mem_cons_of_mem _ hy))]
          omega
  have hsub : ∀ x ∈ l.zOrder.erase id, (l.root.lookup x).isSome = true :=
    fun x hx => hall x (List.mem_of_mem_erase hx)
  dsimp only
  rw [hpos (l.zOrder.erase id) 0 hsub]
  simp [List.length_take]

theorem moveInOrder_filter_eq {root : Floating.Tree} {xs : List Nat} {id pos : Nat}
    (h : FloatsAboveTiles root xs) (hf : root.isFloat id = true)
    (hpos : pos ≤ ((xs.erase id).filter root.isFloat).length) :
    (Floating.moveInOrder xs id pos).filter root.isFloat =
      let fs := (xs.erase id).filter root.isFloat
      fs.take pos ++ id :: fs.drop pos := by
  unfold Floating.moveInOrder
  dsimp only
  let rest := xs.erase id
  have hrest := floatsAboveTiles_erase id h
  obtain ⟨htw, hdw⟩ := floatsAboveTiles_partition hrest
  have hsplit : rest = rest.filter root.isFloat ++ rest.filter (fun x => !root.isFloat x) := by
    rw [← htw, ← hdw, List.takeWhile_append_dropWhile]
  let fs := rest.filter root.isFloat
  let ts := rest.filter (fun x => !root.isFloat x)
  have htake : rest.take pos = fs.take pos := by
    rw [hsplit, List.take_append_of_le_length hpos]
  have hdrop : rest.drop pos = fs.drop pos ++ ts := by
    rw [hsplit, List.drop_append_of_le_length hpos]
  have hfsTake : (fs.take pos).filter root.isFloat = fs.take pos :=
    List.filter_eq_self.mpr (fun x hx => (List.mem_filter.mp (List.mem_of_mem_take hx)).2)
  have hfsDrop : (fs.drop pos).filter root.isFloat = fs.drop pos :=
    List.filter_eq_self.mpr (fun x hx => (List.mem_filter.mp (List.mem_of_mem_drop hx)).2)
  have htsNil : ts.filter root.isFloat = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy hfy
    have := (List.mem_filter.mp hy).2
    simp [hfy] at this
  change (rest.take pos ++ id :: rest.drop pos).filter root.isFloat = fs.take pos ++ id :: fs.drop pos
  simp only [htake, hdrop, List.filter_append, List.filter_cons, hf, ite_true,
    hfsTake, hfsDrop, htsNil, List.append_nil]

theorem insertRank_rank {l : Floating.Layout} {id index : Nat}
    (nd : l.zOrder.Nodup) (hmem : id ∈ l.zOrder) (hf : l.root.isFloat id = true)
    (habove : FloatsAboveTiles l.root l.zOrder) :
    ((l.insertRank id index).filter l.root.isFloat).idxOf id =
      min index ((l.zOrder.filter l.root.isFloat).length - 1) := by
  unfold Floating.Layout.insertRank
  have hrest := floatsAboveTiles_erase id habove
  have htw := (floatsAboveTiles_partition hrest).1
  let fs := (l.zOrder.erase id).filter l.root.isFloat
  have hpos : (((l.zOrder.erase id).takeWhile l.root.isFloat).take index).length ≤ fs.length := by
    rw [htw, List.length_take]; exact Nat.min_le_right _ _
  rw [moveInOrder_filter_eq habove hf hpos]
  have hnotmem : id ∉ fs := fun hm => nd.not_mem_erase (List.mem_filter.mp hm).1
  have hnotTake : id ∉ fs.take (((l.zOrder.erase id).takeWhile l.root.isFloat).take index).length :=
    fun hm => hnotmem (List.mem_of_mem_take hm)
  have hidxOf_append : ∀ (as bs : List Nat) (x : Nat), x ∉ as →
      (as ++ x :: bs).idxOf x = as.length := by
    intro as bs x hnotin
    induction as with
    | nil => simp
    | cons a rest ih =>
      simp only [List.mem_cons, not_or] at hnotin
      have hne : (a == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm hnotin.1)
      simp only [List.cons_append, List.idxOf_cons, hne, List.length_cons,
        Bool.false_eq_true, ite_false, ih hnotin.2]
  dsimp only
  rw [hidxOf_append _ _ id hnotTake, List.length_take, htw, List.length_take]
  have hfsLen : fs.length = (l.zOrder.filter l.root.isFloat).length - 1 := by
    have hperm : (id :: l.zOrder.erase id).Perm l.zOrder := (List.perm_cons_erase hmem).symm
    have hfp := hperm.filter l.root.isFloat
    simp only [List.filter_cons, hf, ite_true] at hfp
    have hlen := hfp.length_eq
    simp only [List.length_cons] at hlen
    dsimp only [fs]
    omega
  rw [hfsLen]
  omega

theorem mem_zipIdx_bounds {α : Type} {xs : List α} {a : α} {i k : Nat}
    (h : (a, i) ∈ xs.zipIdx k) :
    ∃ (hlt : i - k < xs.length), k ≤ i ∧ xs[i - k] = a := by
  induction xs generalizing k with
  | nil => simp [List.zipIdx] at h
  | cons x rest ih =>
    simp only [List.zipIdx, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hrest
    · refine ⟨by simp, Nat.le_refl _, by simp⟩
    · obtain ⟨hlt, hle, hget⟩ := ih hrest
      have hsub : i - k = (i - (k + 1)) + 1 := by omega
      refine ⟨by simp; omega, by omega, ?_⟩
      simpa [hsub] using hget

theorem takeWhile_ne_length_eq_idxOf {xs : List Nat} {id : Nat} (hmem : id ∈ xs) :
    (xs.takeWhile (· != id)).length = xs.idxOf id := by
  induction xs with
  | nil => cases hmem
  | cons a as ih =>
    by_cases he : a = id
    · subst he; simp [List.takeWhile]
    · have hne : (a != id) = true := bne_iff_ne.mpr he
      have hbeq : (a == id) = false := beq_eq_false_iff_ne.mpr he
      have hmem' : id ∈ as := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl he
        · exact hr
      simp only [List.takeWhile, hne, List.length_cons, List.idxOf_cons, hbeq,
        Bool.false_eq_true, ite_false]
      rw [ih hmem']

theorem takeWhile_ne_all_float_of_above {root : Floating.Tree} {xs : List Nat} {id : Nat}
    (hmem : id ∈ xs) (hf : root.isFloat id = true) (habove : FloatsAboveTiles root xs) :
    ∀ x ∈ xs.takeWhile (· != id), root.isFloat x = true := by
  induction xs with
  | nil => cases hmem
  | cons a as ih =>
    have hpair := List.pairwise_cons.mp habove
    by_cases he : a = id
    · subst he
      intro x hx
      simp [List.takeWhile] at hx
    · have hne : (a != id) = true := bne_iff_ne.mpr he
      have hmem' : id ∈ as := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl he
        · exact hr
      intro x hx
      simp only [List.takeWhile, hne, List.mem_cons] at hx
      rcases hx with rfl | hrest
      · exact hpair.1 id hmem' hf
      · exact ih hmem' hpair.2 x hrest

theorem namedOrderWith_floatsAboveTiles_unzoomed {l : Floating.Layout} {id : Nat} {name : String}
    {order : List Nat} (nd : l.zOrder.Nodup) (hmem : id ∈ l.zOrder)
    (hf : l.root.isFloat id = true) (habove : FloatsAboveTiles l.root l.zOrder)
    (hord : l.namedOrderWith l.root id name = some order) :
    FloatsAboveTiles l.root order := by
  unfold Floating.Layout.namedOrderWith at hord
  dsimp only at hord
  have hltFloat : l.zOrder.idxOf id < (l.zOrder.filter l.root.isFloat).length := by
    have hlt := Floating.takeWhile_filter_length_eq_idxOf nd hmem hf
    have hmemF : id ∈ l.zOrder.filter l.root.isFloat := List.mem_filter.mpr ⟨hmem, hf⟩
    have hlt2 : (l.zOrder.filter l.root.isFloat).idxOf id < (l.zOrder.filter l.root.isFloat).length :=
      List.idxOf_lt_length_of_mem hmemF
    have htake : (l.zOrder.takeWhile (· != id)).filter l.root.isFloat = l.zOrder.takeWhile (· != id) :=
      List.filter_eq_self.mpr (takeWhile_ne_all_float_of_above hmem hf habove)
    have htwLen := takeWhile_ne_length_eq_idxOf hmem
    rw [htake, htwLen] at hlt
    omega
  have hfsLen : ((l.zOrder.erase id).filter l.root.isFloat).length =
      (l.zOrder.filter l.root.isFloat).length - 1 := by
    have hperm : (id :: l.zOrder.erase id).Perm l.zOrder := (List.perm_cons_erase hmem).symm
    have hfp := hperm.filter l.root.isFloat
    simp only [List.filter_cons, hf, ite_true] at hfp
    have hlen := hfp.length_eq
    simp only [List.length_cons] at hlen
    omega
  have hprevLe : ∀ p, (((l.zOrder.take (l.zOrder.idxOf id)).zipIdx.filter
      (fun x => (l.root.lookup x.1).isSome)).getLast?.map Prod.snd) = some p →
      p ≤ ((l.zOrder.erase id).filter l.root.isFloat).length := by
    intro p hp
    cases hl : ((l.zOrder.take (l.zOrder.idxOf id)).zipIdx.filter
        (fun x => (l.root.lookup x.1).isSome)).getLast? with
    | none => simp [hl] at hp
    | some pair =>
      simp only [hl, Option.map_some, Option.some.injEq] at hp
      subst hp
      have hm := List.mem_of_getLast? hl
      have hzip := (List.mem_filter.mp hm).1
      obtain ⟨hltZ, _, _⟩ := mem_zipIdx_bounds hzip
      simp only [Nat.sub_zero] at hltZ
      have hltTake : (l.zOrder.take (l.zOrder.idxOf id)).length ≤ l.zOrder.idxOf id :=
        List.length_take_le _ _
      omega
  have hnextLe : ∀ p, ((((l.zOrder.drop (l.zOrder.idxOf id + 1)).zipIdx.filter
      (fun x => (l.root.lookup x.1).isSome)).head?.bind fun x =>
        if l.root.isFloat x.1 then some (l.zOrder.idxOf id + 1 + x.2) else none)) = some p →
      p ≤ ((l.zOrder.erase id).filter l.root.isFloat).length := by
    intro p hp
    cases hh : ((l.zOrder.drop (l.zOrder.idxOf id + 1)).zipIdx.filter
        (fun x => (l.root.lookup x.1).isSome)).head? with
    | none => simp [hh] at hp
    | some pair =>
      simp only [hh, Option.bind_some] at hp
      cases hfp : l.root.isFloat pair.1 with
      | false => simp [hfp] at hp
      | true =>
        simp only [hfp, ite_true, Option.some.injEq] at hp
        subst hp
        have hm := List.mem_of_head? hh
        have hzip := (List.mem_filter.mp hm).1
        obtain ⟨hltD, _, hgetD⟩ := mem_zipIdx_bounds hzip
        simp only [Nat.sub_zero, List.length_drop, List.getElem_drop] at hltD hgetD
        have hposLt : l.zOrder.idxOf id + 1 + pair.2 < l.zOrder.length := by omega
        have htw := (floatsAboveTiles_partition habove).1
        have hdw := (floatsAboveTiles_partition habove).2
        have hidxLe : l.zOrder.idxOf id + 1 + pair.2 < (l.zOrder.filter l.root.isFloat).length := by
          rw [← htw]
          by_cases hlt : l.zOrder.idxOf id + 1 + pair.2 < (l.zOrder.takeWhile l.root.isFloat).length
          · exact hlt
          · have hge : (l.zOrder.takeWhile l.root.isFloat).length ≤ l.zOrder.idxOf id + 1 + pair.2 := by omega
            have hmemDrop : l.zOrder[l.zOrder.idxOf id + 1 + pair.2] ∈ l.zOrder.dropWhile l.root.isFloat := by
              have heq := List.takeWhile_append_dropWhile (p := l.root.isFloat) (l := l.zOrder)
              have hgetApp : (l.zOrder.takeWhile l.root.isFloat ++ l.zOrder.dropWhile l.root.isFloat)[l.zOrder.idxOf id + 1 + pair.2]'(by rw [heq]; exact hposLt) =
                  l.zOrder[l.zOrder.idxOf id + 1 + pair.2] := by
                congr 1
              rw [← hgetApp, List.getElem_append_right hge]
              exact List.getElem_mem _
            rw [hdw, hgetD] at hmemDrop
            have := (List.mem_filter.mp hmemDrop).2
            simp [hfp] at this
        omega
  split at hord
  · simp only [Option.some.injEq] at hord
    subst order
    exact moveInOrder_floatsAboveTiles habove hf (Nat.zero_le _)
  · simp only [Option.some.injEq] at hord
    subst order
    exact insertRank_floatsAboveTiles habove hf
  · simp only [Option.some.injEq] at hord
    subst order
    cases hpr : (((l.zOrder.take (l.zOrder.idxOf id)).zipIdx.filter
        (fun x => (l.root.lookup x.1).isSome)).getLast?.map Prod.snd) with
    | none => exact habove
    | some p => exact moveInOrder_floatsAboveTiles habove hf (hprevLe p hpr)
  · simp only [Option.some.injEq] at hord
    subst order
    cases hpr : (((l.zOrder.take (l.zOrder.idxOf id)).zipIdx.filter
        (fun x => (l.root.lookup x.1).isSome)).getLast?.map Prod.snd) with
    | none => exact insertRank_floatsAboveTiles habove hf
    | some p => exact moveInOrder_floatsAboveTiles habove hf (hprevLe p hpr)
  · simp only [Option.some.injEq] at hord
    subst order
    cases hnx : ((((l.zOrder.drop (l.zOrder.idxOf id + 1)).zipIdx.filter
        (fun x => (l.root.lookup x.1).isSome)).head?.bind fun x =>
          if l.root.isFloat x.1 then some (l.zOrder.idxOf id + 1 + x.2) else none)) with
    | none => exact habove
    | some p => exact moveInOrder_floatsAboveTiles habove hf (hnextLe p hnx)
  · simp only [Option.some.injEq] at hord
    subst order
    cases hnx : ((((l.zOrder.drop (l.zOrder.idxOf id + 1)).zipIdx.filter
        (fun x => (l.root.lookup x.1).isSome)).head?.bind fun x =>
          if l.root.isFloat x.1 then some (l.zOrder.idxOf id + 1 + x.2) else none)) with
    | none => exact moveInOrder_floatsAboveTiles habove hf (Nat.zero_le _)
    | some p => exact moveInOrder_floatsAboveTiles habove hf (hnextLe p hnx)
  · cases hord

theorem moveFloating_preserves_floatsAboveTiles_unzoomed {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (hfl : w.floating = some l)
    (hzoom : w.zoom = none) (flOk : FloatingOK w)
    (habove : FloatsAboveTiles l.root l.zOrder) :
    let st' := (moveFloating g st inv cmd t w l id).state
    ∃ w' l', windowById st' w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = none ∧
      FloatsAboveTiles l'.root l'.zOrder := by
  have hnd : l.zOrder.Nodup := (flOk.stack l hfl).nodup_iff.mpr (windowPaneIds_unique wf live)
  have hsame : ∃ w' l', windowById st w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = none ∧ FloatsAboveTiles l'.root l'.zOrder :=
    ⟨w, l, windowById_of_mem wf live, hfl, rfl, hzoom, habove⟩
  have hvisEq : Formats.floatingWindowRoot w l true = l.root := by
    simp [Formats.floatingWindowRoot, hzoom]
  unfold moveFloating
  simp only [Id.run, Pure.pure, hvisEq]
  cases hlk : l.root.lookup id with
  | none => exact hsame
  | some pair =>
    rcases pair with ⟨r, b⟩
    cases b with
    | false => exact hsame
    | true =>
      have hf : l.root.isFloat id = true := by simp [Floating.Tree.isFloat, hlk]
      have hmem : id ∈ l.zOrder :=
        (flOk.stack l hfl).mem_iff.mpr ((flOk.members l hfl).mem_iff.mp
          (by rw [← Floating.Tree.owned_eq_classes]; exact Floating.Tree.isFloat_mem_owned hf))
      have hall : ∀ x ∈ l.zOrder, (l.root.lookup x).isSome = true := by
        intro x hx
        have hown : x ∈ l.root.owned := by
          rw [Floating.Tree.owned_eq_classes]
          exact (flOk.members l hfl).mem_iff.mpr ((flOk.stack l hfl).mem_iff.mp hx)
        exact (Floating.Tree.mem_owned_iff_lookup_isSome l.root x).mp hown
      dsimp only
      cases hP : flag cmd 'P' with
      | some name =>
        dsimp only
        cases hord : l.namedOrderWith l.root id (textOf name) with
        | some order =>
          dsimp only
          refine ⟨floatWindowWith w (l.reorder order), l.reorder order, ?_, rfl, rfl, hzoom, ?_⟩
          · simpa [updateLiveFloating, updateFloatingWindow, floatWindowWith, success, hzoom] using
              windowById_replaceWindow_same (w' := floatWindowWith w (l.reorder order)) wf live rfl
          · dsimp only [Floating.Layout.reorder]
            exact namedOrderWith_floatsAboveTiles_unzoomed hnd hmem hf habove hord
        | none =>
          dsimp only
          cases hpos : Floating.namedPosition l.width l.height r (floatBorder g st id) (textOf name) with
          | none => exact hsame
          | some xy =>
            dsimp only
            by_cases heq : (Floating.relocate r xy.1 xy.2 == r) = true
            · simp only [heq, ite_true]
              refine ⟨floatWindowWith w l, l, ?_, rfl, rfl, hzoom, habove⟩
              simpa [updateLiveFloating, updateFloatingWindow, floatWindowWith, success, hzoom] using
                windowById_replaceWindow_same (w' := floatWindowWith w l) wf live rfl
            · have hne : (Floating.relocate r xy.1 xy.2 == r) = false := Bool.eq_false_iff.mpr heq
              simp only [hne, Bool.false_eq_true, ite_false]
              let next := editActual (l.fixStatus (Formats.paneStatus (zoomContext g) st w)) id
                (Floating.relocate r xy.1 xy.2)
              refine ⟨floatWindowWith w next, next, ?_, rfl, rfl, hzoom, ?_⟩
              · simpa [updateLiveFloating, updateFloatingWindow, floatWindowWith, success, hzoom, next] using
                  windowById_replaceWindow_same (w' := floatWindowWith w next) wf live rfl
              · have hisEq : ∀ k, next.root.isFloat k = l.root.isFloat k :=
                  tree_isFloat_of_paneClasses (Floating.Tree.classes_editFloat _ _ _)
                exact habove.imp (fun {a b} h imp => by rw [hisEq] at imp ⊢; exact h imp)
      | none =>
        dsimp only
        cases hzFlag : flag cmd 'z' with
        | some raw =>
          dsimp only
          cases hnum : Options.strtonumCause raw 0 4294967295 with
          | error e => exact hsame
          | ok rank =>
            dsimp only
            let ord := l.insertRankWith l.root id rank.toNat
            refine ⟨floatWindowWith w (l.reorder ord), l.reorder ord, ?_, rfl, rfl, hzoom, ?_⟩
            · simpa [updateLiveFloating, updateFloatingWindow, floatWindowWith, success, hzoom, ord] using
                windowById_replaceWindow_same (w' := floatWindowWith w (l.reorder ord)) wf live rfl
            · dsimp only [ord, Floating.Layout.reorder]
              rw [insertRankWith_eq_insertRank_unzoomed hall]
              exact insertRank_floatsAboveTiles habove hf
        | none =>
          dsimp only
          cases hoff : floatOffset g st inv cmd t l r (floatBorder g st id) with
          | none => exact hsame
          | some parsed =>
            dsimp only
            cases parsed with
            | error e => exact hsame
            | ok xy =>
              dsimp only
              by_cases heq : (Floating.relocate r xy.1 xy.2 == r) = true
              · simp only [heq, ite_true]
                exact hsame
              · have hne : (Floating.relocate r xy.1 xy.2 == r) = false := Bool.eq_false_iff.mpr heq
                simp only [hne, Bool.false_eq_true, ite_false]
                let next := editActual (l.fixStatus (Formats.paneStatus (zoomContext g) st w)) id
                  (Floating.relocate r xy.1 xy.2)
                refine ⟨floatWindowWith w next, next, ?_, rfl, rfl, hzoom, ?_⟩
                · simpa [updateLiveFloating, updateFloatingWindow, floatWindowWith, success, hzoom, next] using
                    windowById_replaceWindow_same (w' := floatWindowWith w next) wf live rfl
                · have hisEq : ∀ k, next.root.isFloat k = l.root.isFloat k :=
                    tree_isFloat_of_paneClasses (Floating.Tree.classes_editFloat _ _ _)
                  exact habove.imp (fun {a b} h imp => by rw [hisEq] at imp ⊢; exact h imp)

theorem moveFloating_rank_front {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout}
    {id : Nat} {r : Rect} {raw : Bytes}
    (wf : WellFormed st) (live : w ∈ st.windows) (hfl : w.floating = some l)
    (hflag : flag cmd 'P' = some raw) (htxt : textOf raw = "front")
    (hlk : (Formats.floatingWindowRoot w l true).lookup id = some (r, true)) :
    let st' := (moveFloating g st inv cmd t w l id).state
    ∃ w', windowById st' w.id = some w' ∧ Formats.floatingPaneRank w' id = 0 := by
  have hord : l.namedOrderWith (Formats.floatingWindowRoot w l true) id "front" =
      some (Floating.moveInOrder l.zOrder id 0) := rfl
  let active := { l with root := Formats.floatingWindowRoot w l true }
  let current := active.reorder (Floating.moveInOrder l.zOrder id 0)
  have hstep : (moveFloating g st inv cmd t w l id).state = updateLiveFloating st w l current := by
    unfold moveFloating
    simp [Id.run, Pure.pure, success, hlk, hflag, htxt, hord, active, current]
  rw [hstep]
  let l' := if w.zoom.isSome then { l with
    live := some (mixedZoomTarget w, current.root)
    liveApplied := current.liveApplied
    zOrder := current.zOrder }
    else current
  let w' := floatWindowWith w l'
  have hfl' : w'.floating = some l' := rfl
  refine ⟨w', windowById_replaceWindow_same (w' := w') wf live rfl, ?_⟩
  have hvis' : Formats.floatingWindowRoot w' l' true = Formats.floatingWindowRoot w l true := by
    cases hz : w.zoom <;>
      simp [Formats.floatingWindowRoot, w', l', hz, floatWindowWith, current, active, Floating.Layout.reorder]
  have hz' : l'.zOrder = id :: l.zOrder.erase id := by
    cases hz : w.zoom <;> simp [l', hz, current, active, Floating.Layout.reorder, Floating.moveInOrder]
  have hf : (Formats.floatingWindowRoot w l true).isFloat id = true := by
    simp [Floating.Tree.isFloat, hlk]
  simp only [Formats.floatingPaneRank, hfl', Option.elim_some, hvis', hz', hf, List.takeWhile,
    bne_self_eq_false, List.filter_nil, List.length_nil, ite_true]

theorem moveFloating_rank_back {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout}
    {id : Nat} {r : Rect} {raw : Bytes}
    (wf : WellFormed st) (live : w ∈ st.windows) (hfl : w.floating = some l)
    (hzoom : w.zoom = none) (flOk : FloatingOK w)
    (habove : FloatsAboveTiles l.root l.zOrder)
    (hflag : flag cmd 'P' = some raw) (htxt : textOf raw = "back")
    (hlk : l.root.lookup id = some (r, true)) :
    let st' := (moveFloating g st inv cmd t w l id).state
    ∃ w', windowById st' w.id = some w' ∧
      Formats.floatingPaneRank w' id = (l.zOrder.filter l.root.isFloat).length - 1 := by
  have hnd : l.zOrder.Nodup := (flOk.stack l hfl).nodup_iff.mpr (windowPaneIds_unique wf live)
  have hf : l.root.isFloat id = true := by simp [Floating.Tree.isFloat, hlk]
  have hmem : id ∈ l.zOrder :=
    (flOk.stack l hfl).mem_iff.mpr ((flOk.members l hfl).mem_iff.mp
      (by rw [← Floating.Tree.owned_eq_classes]; exact Floating.Tree.isFloat_mem_owned hf))
  have hvisEq : Formats.floatingWindowRoot w l true = l.root := by
    simp [Formats.floatingWindowRoot, hzoom]
  have hord : l.namedOrderWith l.root id "back" = some (l.insertRank id l.zOrder.length) := rfl
  let current := l.reorder (l.insertRank id l.zOrder.length)
  have hstep : (moveFloating g st inv cmd t w l id).state = updateLiveFloating st w l current := by
    unfold moveFloating
    simp [Id.run, Pure.pure, success, hvisEq, hlk, hflag, htxt, hord, current, Floating.Layout.reorder]
  rw [hstep]
  let w' := floatWindowWith w current
  refine ⟨w', by simpa [updateLiveFloating, updateFloatingWindow, floatWindowWith, hzoom, w'] using
    windowById_replaceWindow_same (w' := w') wf live rfl, ?_⟩
  have hnd' : (l.insertRank id l.zOrder.length).Nodup :=
    (l.insertRank_perm id l.zOrder.length hmem).nodup_iff.mpr hnd
  have hmem' : id ∈ l.insertRank id l.zOrder.length :=
    (l.insertRank_perm id l.zOrder.length hmem).mem_iff.mpr hmem
  have hvis' : Formats.floatingWindowRoot w' current true = l.root := by
    simp [Formats.floatingWindowRoot, w', floatWindowWith, hzoom, current, Floating.Layout.reorder]
  rw [floatingPaneRank_of_float (l := current) rfl hnd' hmem' (by rw [hvis']; exact hf), hvis']
  change ((l.insertRank id l.zOrder.length).filter l.root.isFloat).idxOf id = _
  rw [insertRank_rank hnd hmem hf habove]
  have hle : (l.zOrder.filter l.root.isFloat).length - 1 ≤ l.zOrder.length := by
    have := List.length_filter_le l.root.isFloat l.zOrder
    omega
  exact Nat.min_eq_right hle

theorem moveFloating_rank_zIndex {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout}
    {id : Nat} {r : Rect} {raw : Bytes} {rank : Int}
    (wf : WellFormed st) (live : w ∈ st.windows) (hfl : w.floating = some l)
    (hzoom : w.zoom = none) (flOk : FloatingOK w)
    (habove : FloatsAboveTiles l.root l.zOrder)
    (hnoP : flag cmd 'P' = none) (hflag : flag cmd 'z' = some raw)
    (hnum : Options.strtonumCause raw 0 4294967295 = .ok rank)
    (hlk : l.root.lookup id = some (r, true)) :
    let st' := (moveFloating g st inv cmd t w l id).state
    ∃ w', windowById st' w.id = some w' ∧
      Formats.floatingPaneRank w' id = min rank.toNat ((l.zOrder.filter l.root.isFloat).length - 1) := by
  have hnd : l.zOrder.Nodup := (flOk.stack l hfl).nodup_iff.mpr (windowPaneIds_unique wf live)
  have hf : l.root.isFloat id = true := by simp [Floating.Tree.isFloat, hlk]
  have hmem : id ∈ l.zOrder :=
    (flOk.stack l hfl).mem_iff.mpr ((flOk.members l hfl).mem_iff.mp
      (by rw [← Floating.Tree.owned_eq_classes]; exact Floating.Tree.isFloat_mem_owned hf))
  have hall : ∀ x ∈ l.zOrder, (l.root.lookup x).isSome = true := by
    intro x hx
    have hown : x ∈ l.root.owned := by
      rw [Floating.Tree.owned_eq_classes]
      exact (flOk.members l hfl).mem_iff.mpr ((flOk.stack l hfl).mem_iff.mp hx)
    exact (Floating.Tree.mem_owned_iff_lookup_isSome l.root x).mp hown
  have hvisEq : Formats.floatingWindowRoot w l true = l.root := by
    simp [Formats.floatingWindowRoot, hzoom]
  let ord := l.insertRank id rank.toNat
  let current := l.reorder ord
  have hstep : (moveFloating g st inv cmd t w l id).state = updateLiveFloating st w l current := by
    unfold moveFloating
    simp [Id.run, Pure.pure, success, hvisEq, hlk, hnoP, hflag, hnum,
      insertRankWith_eq_insertRank_unzoomed hall, current, ord, Floating.Layout.reorder]
  rw [hstep]
  let w' := floatWindowWith w current
  refine ⟨w', by simpa [updateLiveFloating, updateFloatingWindow, floatWindowWith, hzoom, w'] using
    windowById_replaceWindow_same (w' := w') wf live rfl, ?_⟩
  have hnd' : ord.Nodup := (l.insertRank_perm id rank.toNat hmem).nodup_iff.mpr hnd
  have hmem' : id ∈ ord := (l.insertRank_perm id rank.toNat hmem).mem_iff.mpr hmem
  have hvis' : Formats.floatingWindowRoot w' current true = l.root := by
    simp [Formats.floatingWindowRoot, w', floatWindowWith, hzoom, current, Floating.Layout.reorder]
  rw [floatingPaneRank_of_float (l := current) rfl hnd' hmem' (by rw [hvis']; exact hf), hvis']
  exact insertRank_rank hnd hmem hf habove

theorem moveFloating_rank_geometry_unchanged {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (hfl : w.floating = some l)
    (hnoP : flag cmd 'P' = none) (hnoZ : flag cmd 'z' = none) :
    let st' := (moveFloating g st inv cmd t w l id).state
    ∃ w', windowById st' w.id = some w' ∧
      ∀ q, Formats.floatingPaneRank w' q = Formats.floatingPaneRank w q := by
  have hsame : ∃ w', windowById st w.id = some w' ∧
      ∀ q, Formats.floatingPaneRank w' q = Formats.floatingPaneRank w q :=
    ⟨w, windowById_of_mem wf live, fun _ => rfl⟩
  unfold moveFloating
  simp only [Id.run, Pure.pure, hnoP, hnoZ]
  cases hlk : (Formats.floatingWindowRoot w l true).lookup id with
  | none => exact hsame
  | some pair =>
    rcases pair with ⟨r, b⟩
    cases b with
    | false => exact hsame
    | true =>
      dsimp only
      cases hoff : floatOffset g st inv cmd t l r (floatBorder g st id) with
      | none => exact hsame
      | some parsed =>
        cases parsed with
        | error e => exact hsame
        | ok xy =>
          by_cases heq : (Floating.relocate r xy.1 xy.2 == r) = true
          · simp only [heq, ite_true]; exact hsame
          · have hne : (Floating.relocate r xy.1 xy.2 == r) = false := Bool.eq_false_iff.mpr heq
            simp only [hne, Bool.false_eq_true, ite_false]
            let active := { l with root := Formats.floatingWindowRoot w l true }
            let current := editActual (active.fixStatus (Formats.paneStatus (zoomContext g) st w)) id
              (Floating.relocate r xy.1 xy.2)
            let l' := if w.zoom.isSome then { l with
              live := some (mixedZoomTarget w, current.root)
              liveApplied := current.liveApplied
              zOrder := current.zOrder }
              else current
            let w' := floatWindowWith w l'
            have hfl' : w'.floating = some l' := rfl
            refine ⟨w', windowById_replaceWindow_same (w' := w') wf live rfl, ?_⟩
            intro q
            have hvis' : Formats.floatingWindowRoot w' l' true =
                (Formats.floatingWindowRoot w l true).editFloat id (fun _ => Floating.relocate r xy.1 xy.2) := by
              cases hz : w.zoom <;>
                simp [Formats.floatingWindowRoot, w', l', hz, floatWindowWith, current, active,
                  editActual, Floating.Layout.edit, Floating.Layout.fixStatus]
            have hz' : l'.zOrder = l.zOrder := by
              cases hz : w.zoom <;>
                simp [l', hz, current, active, editActual, Floating.Layout.edit, Floating.Layout.fixStatus]
            have hisEq : (Formats.floatingWindowRoot w' l' true).isFloat =
                (Formats.floatingWindowRoot w l true).isFloat := by
              funext k
              rw [hvis']
              exact tree_isFloat_of_paneClasses (Floating.Tree.classes_editFloat _ _ _) k
            simp only [Formats.floatingPaneRank, hfl, hfl', Option.elim_some, hz', hisEq]

theorem compare_uint8_swap (a b : UInt8) :
    (compareOfLessAndEq a b).swap = compareOfLessAndEq b a := by
  unfold compareOfLessAndEq
  have ha : (a < b) ↔ a.toBitVec.toNat < b.toBitVec.toNat := Iff.rfl
  have hb : (b < a) ↔ b.toBitVec.toNat < a.toBitVec.toNat := Iff.rfl
  by_cases h1 : a < b
  · have h2 : ¬ b < a := by rw [ha] at h1; rw [hb]; omega
    have h3 : b ≠ a := by intro heq; subst heq; rw [ha] at h1; omega
    simp [h1, h2, h3, Ordering.swap]
  · by_cases h2 : a = b
    · subst h2; simp [h1, Ordering.swap]
    · have h3 : b < a := by
        rw [ha] at h1; rw [hb]
        have hne : a.toBitVec.toNat ≠ b.toBitVec.toNat := fun heq => h2 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq))
        omega
      simp [h1, h2, h3, Ordering.swap]

theorem compare_uint8_eq_iff (a b : UInt8) : compareOfLessAndEq a b = .eq ↔ a = b := by
  unfold compareOfLessAndEq
  by_cases h1 : a < b
  · simp only [h1, ite_true, reduceCtorEq, false_iff]
    intro heq; subst heq
    exact Nat.lt_irrefl a.toBitVec.toNat h1
  · by_cases h2 : a = b
    · simp [h2]
    · simp [h1, h2]

theorem compare_uint8_lt_trans {a b c : UInt8}
    (h1 : compareOfLessAndEq a b = .lt) (h2 : compareOfLessAndEq b c = .lt) :
    compareOfLessAndEq a c = .lt := by
  unfold compareOfLessAndEq at h1 h2 ⊢
  have hab : a < b := by split at h1; assumption; split at h1 <;> cases h1
  have hbc : b < c := by split at h2; assumption; split at h2 <;> cases h2
  have hac : a < c := Nat.lt_trans hab hbc
  simp [hac]

theorem compare_bytes_swap (xs ys : Bytes) : (compare xs ys).swap = compare ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> rfl
  | cons x rest ih =>
    cases ys with
    | nil => rfl
    | cons y more =>
      simp only [compare, List.compareLex]
      rw [← compare_uint8_swap x y]
      cases h : compareOfLessAndEq x y with
      | lt => rfl
      | gt => rfl
      | eq => exact ih more

theorem compare_bytes_eq_iff (xs ys : Bytes) : compare xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp [compare, List.compareLex]
  | cons x rest ih =>
    cases ys with
    | nil => simp [compare, List.compareLex]
    | cons y more =>
      simp only [compare, List.compareLex]
      cases h : compareOfLessAndEq x y with
      | lt =>
        simp only [reduceCtorEq, false_iff]
        intro heq
        injection heq with hxy _
        have := (compare_uint8_eq_iff x y).mpr hxy
        rw [h] at this; cases this
      | gt =>
        simp only [reduceCtorEq, false_iff]
        intro heq
        injection heq with hxy _
        have := (compare_uint8_eq_iff x y).mpr hxy
        rw [h] at this; cases this
      | eq =>
        have hxy := (compare_uint8_eq_iff x y).mp h
        subst hxy
        simpa [compare] using ih more

theorem compare_bytes_lt_trans {xs ys zs : Bytes}
    (h1 : compare xs ys = .lt) (h2 : compare ys zs = .lt) : compare xs zs = .lt := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil => cases h1
    | cons y more =>
      cases zs with
      | nil => cases h2
      | cons z tail => rfl
  | cons x rest ih =>
    cases ys with
    | nil => cases h1
    | cons y more =>
      cases zs with
      | nil => cases h2
      | cons z tail =>
        simp only [compare, List.compareLex] at h1 h2 ⊢
        cases hxy : compareOfLessAndEq x y with
        | lt =>
          cases hyz : compareOfLessAndEq y z with
          | lt => simp [compare_uint8_lt_trans hxy hyz]
          | eq =>
            have hyz' := (compare_uint8_eq_iff y z).mp hyz
            subst hyz'
            simp [hxy]
          | gt => simp [hyz] at h2
        | eq =>
          simp only [hxy] at h1
          have hxy' := (compare_uint8_eq_iff x y).mp hxy
          subst hxy'
          cases hyz : compareOfLessAndEq x z with
          | lt => simp
          | eq =>
            simp only [hyz] at h2
            exact ih h1 h2
          | gt => simp [hyz] at h2
        | gt => simp [hxy] at h1

theorem compare_bytes_le_trans {xs ys zs : Bytes}
    (h1 : (compare xs ys != .gt) = true) (h2 : (compare ys zs != .gt) = true) :
    (compare xs zs != .gt) = true := by
  cases hxy : compare xs ys with
  | gt => simp [hxy] at h1
  | eq =>
    have heq := (compare_bytes_eq_iff xs ys).mp hxy
    subst heq; exact h2
  | lt =>
    cases hyz : compare ys zs with
    | gt => simp [hyz] at h2
    | eq =>
      have heq := (compare_bytes_eq_iff ys zs).mp hyz
      subst heq; simp [hxy]
    | lt =>
      rw [compare_bytes_lt_trans hxy hyz]; rfl

theorem compare_nat_le_iff (a b : Nat) : (compare a b != .gt) = true ↔ a ≤ b := by
  change (compareOfLessAndEq a b != .gt) = true ↔ a ≤ b
  unfold compareOfLessAndEq
  by_cases h1 : a < b
  · simp [h1]; omega
  · by_cases h2 : a = b
    · subst h2; simp
    · simp [h1, h2]; omega

theorem paneCmpZ_total (w : Window) (a b : Pane) :
    ((((compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w b.id)).then
        (compare a.title b.title)) != .gt) ||
     (((compare (Formats.floatingPaneRank w b.id) (Formats.floatingPaneRank w a.id)).then
        (compare b.title a.title)) != .gt)) = true := by
  rw [Bool.or_eq_true]
  by_cases hlt : Formats.floatingPaneRank w a.id < Formats.floatingPaneRank w b.id
  · left
    have h1 : compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w b.id) = .lt := by
      change compareOfLessAndEq _ _ = .lt; simp [compareOfLessAndEq, hlt]
    simp [h1, Ordering.then]
  · by_cases heq : Formats.floatingPaneRank w a.id = Formats.floatingPaneRank w b.id
    · have h1 : compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w b.id) = .eq := by
        change compareOfLessAndEq _ _ = .eq; simp [compareOfLessAndEq, heq]
      have h2 : compare (Formats.floatingPaneRank w b.id) (Formats.floatingPaneRank w a.id) = .eq := by
        change compareOfLessAndEq _ _ = .eq; simp [compareOfLessAndEq, heq]
      simp only [h1, h2, Ordering.then]
      cases ht : compare a.title b.title with
      | lt => left; rfl
      | eq => left; rfl
      | gt =>
        right
        have hsw := compare_bytes_swap a.title b.title
        rw [ht] at hsw
        rw [← hsw]
        rfl
    · right
      have hgt : Formats.floatingPaneRank w b.id < Formats.floatingPaneRank w a.id := by omega
      have h1 : compare (Formats.floatingPaneRank w b.id) (Formats.floatingPaneRank w a.id) = .lt := by
        change compareOfLessAndEq _ _ = .lt; simp [compareOfLessAndEq, hgt]
      simp [h1, Ordering.then]

theorem paneCmpZ_le_rank {w : Window} {a b : Pane}
    (h : (((compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w b.id)).then
        (compare a.title b.title)) != .gt) = true) :
    Formats.floatingPaneRank w a.id ≤ Formats.floatingPaneRank w b.id := by
  by_cases hle : Formats.floatingPaneRank w a.id ≤ Formats.floatingPaneRank w b.id
  · exact hle
  · have : compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w b.id) = .gt := by
      change compareOfLessAndEq _ _ = .gt; unfold compareOfLessAndEq
      have h1' : ¬ Formats.floatingPaneRank w a.id < Formats.floatingPaneRank w b.id := by omega
      have h2' : Formats.floatingPaneRank w a.id ≠ Formats.floatingPaneRank w b.id := by omega
      simp [h1', h2']
    simp [this, Ordering.then] at h

theorem paneCmpZ_trans (w : Window) (a b c : Pane)
    (h1 : (((compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w b.id)).then
        (compare a.title b.title)) != .gt) = true)
    (h2 : (((compare (Formats.floatingPaneRank w b.id) (Formats.floatingPaneRank w c.id)).then
        (compare b.title c.title)) != .gt) = true) :
    (((compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w c.id)).then
        (compare a.title c.title)) != .gt) = true := by
  have hle1 : Formats.floatingPaneRank w a.id ≤ Formats.floatingPaneRank w b.id :=
    paneCmpZ_le_rank h1
  have hle2 : Formats.floatingPaneRank w b.id ≤ Formats.floatingPaneRank w c.id :=
    paneCmpZ_le_rank h2
  by_cases hlt : Formats.floatingPaneRank w a.id < Formats.floatingPaneRank w c.id
  · have : compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w c.id) = .lt := by
      change compareOfLessAndEq _ _ = .lt; simp [compareOfLessAndEq, hlt]
    simp [this, Ordering.then]
  · have hab : Formats.floatingPaneRank w a.id = Formats.floatingPaneRank w b.id := by omega
    have hbc : Formats.floatingPaneRank w b.id = Formats.floatingPaneRank w c.id := by omega
    have hac : Formats.floatingPaneRank w a.id = Formats.floatingPaneRank w c.id := by omega
    have c1 : compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w b.id) = .eq := by
      change compareOfLessAndEq _ _ = .eq; simp [compareOfLessAndEq, hab]
    have c2 : compare (Formats.floatingPaneRank w b.id) (Formats.floatingPaneRank w c.id) = .eq := by
      change compareOfLessAndEq _ _ = .eq; simp [compareOfLessAndEq, hbc]
    have c3 : compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w c.id) = .eq := by
      change compareOfLessAndEq _ _ = .eq; simp [compareOfLessAndEq, hac]
    simp only [c1, Ordering.then] at h1
    simp only [c2, Ordering.then] at h2
    simp only [c3, Ordering.then]
    exact compare_bytes_le_trans h1 h2

theorem perm_eq_of_pairwise_idxOf {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    (hperm : xs.Perm ys) (nd : ys.Nodup)
    (hord : xs.Pairwise (fun a b => ys.idxOf a < ys.idxOf b)) : xs = ys := by
  have haux : ∀ (n : Nat) (as bs : List α),
      as.length = n → as.Perm bs → bs.Nodup →
      as.Pairwise (fun a b => bs.idxOf a < bs.idxOf b) → as = bs := by
    intro n
    induction n with
    | zero =>
      intro as bs hlen hpm _ _
      cases as with
      | nil => exact hpm.nil_eq
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro as bs hlen hpm hnd hpw
      cases as with
      | nil => simp at hlen
      | cons a rest =>
        cases bs with
        | nil => exact absurd hpm.symm.nil_eq (by simp)
        | cons b tail =>
          have hpair := List.pairwise_cons.mp hpw
          have hab : a = b := by
            by_cases heq : a = b
            · exact heq
            · have hbIn : b ∈ a :: rest := hpm.mem_iff.mpr (by simp)
              have hbRest : b ∈ rest := by
                rcases List.mem_cons.mp hbIn with rfl | hr
                · exact absurd rfl heq
                · exact hr
              have hlt := hpair.1 b hbRest
              simp [List.idxOf_cons] at hlt
          subst hab
          have hpm' : rest.Perm tail := (List.perm_cons a).mp hpm
          have hnd' : tail.Nodup := (List.nodup_cons.mp hnd).2
          have hna : a ∉ tail := (List.nodup_cons.mp hnd).1
          have hpw' : rest.Pairwise (fun x y => tail.idxOf x < tail.idxOf y) := by
            have hmemAll : ∀ x ∈ rest, x ≠ a := fun x hx heq =>
              hna (heq ▸ hpm'.mem_iff.mp hx)
            have hauxPw : ∀ (l : List α),
                (∀ x ∈ l, x ≠ a) →
                l.Pairwise (fun x y => (a :: tail).idxOf x < (a :: tail).idxOf y) →
                l.Pairwise (fun x y => tail.idxOf x < tail.idxOf y) := by
              intro l hneAll hp
              induction l with
              | nil => exact List.Pairwise.nil
              | cons u us ihu =>
                have hpl := List.pairwise_cons.mp hp
                refine List.pairwise_cons.mpr ⟨?_, ihu (fun x hx => hneAll x (List.mem_cons_of_mem _ hx)) hpl.2⟩
                intro v hv
                have h1 := hpl.1 v hv
                have hnu : (a == u) = false := beq_eq_false_iff_ne.mpr (Ne.symm (hneAll u (by simp)))
                have hnv : (a == v) = false := beq_eq_false_iff_ne.mpr (Ne.symm (hneAll v (List.mem_cons_of_mem _ hv)))
                simp only [List.idxOf_cons, hnu, hnv, Bool.false_eq_true, ite_false] at h1
                omega
            exact hauxPw rest hmemAll hpair.2
          exact congrArg (a :: ·) (ih rest tail (by simpa using hlen) hpm' hnd' hpw')
  exact haux xs.length xs ys rfl hperm nd hord

theorem sortedPanes_z_floats_order (g : Given) (st : State) {w : Window} {l : Floating.Layout}
    (hfl : w.floating = some l) (flOk : FloatingOK w) (ndPanes : (w.panes.map Pane.id).Nodup) :
    let visible := Formats.floatingWindowRoot w l true
    ((sortedPanes g st w (some .z) false).map Pane.id).filter visible.isFloat =
      l.zOrder.filter visible.isFloat := by
  let visible := Formats.floatingWindowRoot w l true
  let leZ : Pane → Pane → Bool := fun a b =>
    ((compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w b.id)).then
      (compare a.title b.title)) != .gt
  have hdef : sortedPanes g st w (some .z) false = w.panes.mergeSort leZ := rfl
  rw [hdef]
  have hpermP : (w.panes.mergeSort leZ).Perm w.panes := List.mergeSort_perm w.panes leZ
  have hpermIds : ((w.panes.mergeSort leZ).map Pane.id).Perm l.zOrder :=
    (hpermP.map Pane.id).trans (flOk.stack l hfl).symm
  have hndZ : l.zOrder.Nodup := (flOk.stack l hfl).nodup_iff.mpr ndPanes
  have hndF : (l.zOrder.filter visible.isFloat).Nodup := hndZ.filter visible.isFloat
  have hpermF : (((w.panes.mergeSort leZ).map Pane.id).filter visible.isFloat).Perm
      (l.zOrder.filter visible.isFloat) := hpermIds.filter visible.isFloat
  have hpwP : (w.panes.mergeSort leZ).Pairwise (fun a b => leZ a b = true) :=
    List.pairwise_mergeSort (paneCmpZ_trans w) (paneCmpZ_total w) w.panes
  have hpwRank : ((w.panes.mergeSort leZ).map Pane.id).Pairwise
      (fun a b => Formats.floatingPaneRank w a ≤ Formats.floatingPaneRank w b) := by
    rw [List.pairwise_map]
    exact hpwP.imp (fun h => paneCmpZ_le_rank h)
  have hpwFilt : (((w.panes.mergeSort leZ).map Pane.id).filter visible.isFloat).Pairwise
      (fun a b => Formats.floatingPaneRank w a ≤ Formats.floatingPaneRank w b) :=
    hpwRank.filter visible.isFloat
  have hndFilt : (((w.panes.mergeSort leZ).map Pane.id).filter visible.isFloat).Nodup :=
    hpermF.nodup_iff.mpr hndF
  have hpwIdx : (((w.panes.mergeSort leZ).map Pane.id).filter visible.isFloat).Pairwise
      (fun a b => (l.zOrder.filter visible.isFloat).idxOf a <
        (l.zOrder.filter visible.isFloat).idxOf b) := by
    have haux : ∀ (xs : List Nat),
        xs.Nodup →
        (∀ x ∈ xs, x ∈ l.zOrder ∧ visible.isFloat x = true) →
        xs.Pairwise (fun a b => Formats.floatingPaneRank w a ≤ Formats.floatingPaneRank w b) →
        xs.Pairwise (fun a b => (l.zOrder.filter visible.isFloat).idxOf a <
          (l.zOrder.filter visible.isFloat).idxOf b) := by
      intro xs hndX hmemX hpwX
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons a rest ih =>
        have ⟨hna, hndR⟩ := List.nodup_cons.mp hndX
        have ⟨haAll, hpwR⟩ := List.pairwise_cons.mp hpwX
        refine List.pairwise_cons.mpr ⟨?_, ih hndR (fun x hx => hmemX x (List.mem_cons_of_mem _ hx)) hpwR⟩
        intro b hb
        have hle := haAll b hb
        have ⟨haZ, haF⟩ := hmemX a (by simp)
        have ⟨hbZ, hbF⟩ := hmemX b (List.mem_cons_of_mem _ hb)
        rw [floatingPaneRank_of_float hfl hndZ haZ haF,
            floatingPaneRank_of_float hfl hndZ hbZ hbF] at hle
        have hne : a ≠ b := fun heq => hna (heq ▸ hb)
        have hidxNe : (l.zOrder.filter visible.isFloat).idxOf a ≠
            (l.zOrder.filter visible.isFloat).idxOf b := by
          intro heq
          have haMemF : a ∈ l.zOrder.filter visible.isFloat := List.mem_filter.mpr ⟨haZ, haF⟩
          have hbMemF : b ∈ l.zOrder.filter visible.isFloat := List.mem_filter.mpr ⟨hbZ, hbF⟩
          have hltA := List.idxOf_lt_length_of_mem haMemF
          have hltB := List.idxOf_lt_length_of_mem hbMemF
          have h1 := List.getElem_idxOf hltA
          have h2 := List.getElem_idxOf hltB
          have h3 : (l.zOrder.filter visible.isFloat)[(l.zOrder.filter visible.isFloat).idxOf a] =
              (l.zOrder.filter visible.isFloat)[(l.zOrder.filter visible.isFloat).idxOf b] := by
            congr 1
          rw [h1, h2] at h3
          exact hne h3
        dsimp only [visible] at hle hidxNe ⊢
        omega
    exact haux _ hndFilt
      (fun x hx => ⟨(List.mem_filter.mp (hpermF.mem_iff.mp hx)).1, (List.mem_filter.mp hx).2⟩)
      hpwFilt
  exact perm_eq_of_pairwise_idxOf hpermF hndF hpwIdx

theorem sortedPanes_z_aboveTiles_prefix (g : Given) (st : State) {w : Window} {l : Floating.Layout}
    (hfl : w.floating = some l) (flOk : FloatingOK w) (ndPanes : (w.panes.map Pane.id).Nodup)
    (habove : FloatsAboveTiles (Formats.floatingWindowRoot w l true) l.zOrder) :
    let visible := Formats.floatingWindowRoot w l true
    let ids := (sortedPanes g st w (some .z) false).map Pane.id
    FloatsAboveTiles visible ids ∧
      ids.take (l.zOrder.filter visible.isFloat).length = l.zOrder.filter visible.isFloat := by
  let visible := Formats.floatingWindowRoot w l true
  let leZ : Pane → Pane → Bool := fun a b =>
    ((compare (Formats.floatingPaneRank w a.id) (Formats.floatingPaneRank w b.id)).then
      (compare a.title b.title)) != .gt
  have hdef : sortedPanes g st w (some .z) false = w.panes.mergeSort leZ := rfl
  have hpermIds : ((sortedPanes g st w (some .z) false).map Pane.id).Perm l.zOrder := by
    rw [hdef]
    exact ((List.mergeSort_perm w.panes leZ).map Pane.id).trans (flOk.stack l hfl).symm
  have hndZ : l.zOrder.Nodup := (flOk.stack l hfl).nodup_iff.mpr ndPanes
  have hpwRank : ((sortedPanes g st w (some .z) false).map Pane.id).Pairwise
      (fun a b => Formats.floatingPaneRank w a ≤ Formats.floatingPaneRank w b) := by
    rw [hdef, List.pairwise_map]
    exact (List.pairwise_mergeSort (paneCmpZ_trans w) (paneCmpZ_total w) w.panes).imp
      (fun h => paneCmpZ_le_rank h)
  have hfat : FloatsAboveTiles visible ((sortedPanes g st w (some .z) false).map Pane.id) := by
    have haux : ∀ (xs : List Nat),
        (∀ x ∈ xs, x ∈ l.zOrder) →
        xs.Pairwise (fun a b => Formats.floatingPaneRank w a ≤ Formats.floatingPaneRank w b) →
        FloatsAboveTiles visible xs := by
      intro xs hmemX hpwX
      induction xs with
      | nil => exact List.Pairwise.nil
      | cons a rest ih =>
        have ⟨haAll, hpwR⟩ := List.pairwise_cons.mp hpwX
        refine List.pairwise_cons.mpr ⟨?_, ih (fun x hx => hmemX x (List.mem_cons_of_mem _ hx)) hpwR⟩
        intro b hb hbf
        cases haf : visible.isFloat a with
        | true => rfl
        | false =>
          have hle := haAll b hb
          have haZ := hmemX a (by simp)
          have hbZ := hmemX b (List.mem_cons_of_mem _ hb)
          rw [floatingPaneRank_nonfloat_aboveTiles hfl haZ haf habove,
              floatingPaneRank_of_float hfl hndZ hbZ hbf] at hle
          have hlt := List.idxOf_lt_length_of_mem (List.mem_filter.mpr ⟨hbZ, hbf⟩)
          dsimp only [visible] at hle hlt
          omega
    exact haux _ (fun x hx => hpermIds.mem_iff.mp hx) hpwRank
  have hfilt := sortedPanes_z_floats_order g st hfl flOk ndPanes
  obtain ⟨htw, hdw⟩ := floatsAboveTiles_partition hfat
  have hsplit : (sortedPanes g st w (some .z) false).map Pane.id =
      l.zOrder.filter visible.isFloat ++
        ((sortedPanes g st w (some .z) false).map Pane.id).filter (fun x => !visible.isFloat x) := by
    have h1 := List.takeWhile_append_dropWhile (p := visible.isFloat)
      (l := (sortedPanes g st w (some .z) false).map Pane.id)
    rw [htw, hdw, hfilt] at h1
    exact h1.symm
  refine ⟨hfat, ?_⟩
  have htake : ((sortedPanes g st w (some .z) false).map Pane.id).take
      (l.zOrder.filter visible.isFloat).length = l.zOrder.filter visible.isFloat := by
    rw [hsplit]
    simp
  exact htake

theorem runFloating_move_listPanes_default {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "move-pane") (mouse : has cmd 'M' = false)
    (geometry : floatMoveFlags.any (has cmd) = true)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (hfl : w.floating = some l) (wf : WellFormed st) (flOk : FloatingOK w)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    ∃ w', windowById step.state w.id = some w' ∧
      sortedPanes g step.state w' none false = w.panes := by
  have hr := runFloating_move_keeps_rects (zoomContext g) name mouse geometry target hfl wf flOk ran
  obtain ⟨w', _, hwin, _, hpanes, _⟩ := hr
  exact ⟨w', hwin, hpanes⟩

theorem runFloating_move_listPanes_zOrder {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "move-pane") (mouse : has cmd 'M' = false)
    (geometry : floatMoveFlags.any (has cmd) = true)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (hfl : w.floating = some l) (wf : WellFormed st) (before : FloatingOKState st)
    (zoomBefore : ZoomOKState (floatingTargetGiven g st cmd) st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    ∃ w' l', windowById step.state w.id = some w' ∧ w'.floating = some l' ∧
      let visible' := Formats.floatingWindowRoot w' l' true
      ((sortedPanes g step.state w' (some .z) false).map Pane.id).filter visible'.isFloat =
        l'.zOrder.filter visible'.isFloat := by
  have live := zoomTarget_mem target
  have heff := runFloating_move_effect name mouse geometry target hfl live wf before zoomBefore ran
  have hr := runFloating_move_keeps_rects (zoomContext g) name mouse geometry target hfl wf (before w live) ran
  obtain ⟨w', l', hwin, hfl', hpanes, _⟩ := hr
  have hw'Mem : w' ∈ step.state.windows := List.mem_of_find?_eq_some hwin
  have hnd' : (w'.panes.map Pane.id).Nodup := windowPaneIds_unique heff.1 hw'Mem
  exact ⟨w', l', hwin, hfl', sortedPanes_z_floats_order g step.state hfl' (heff.2.1 w' hw'Mem) hnd'⟩

theorem runFloating_move_listPanes_zOrder_aboveTiles {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "move-pane") (mouse : has cmd 'M' = false)
    (geometry : floatMoveFlags.any (has cmd) = true)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (hfl : w.floating = some l) (hzoom : w.zoom = none)
    (wf : WellFormed st) (before : FloatingOKState st)
    (zoomBefore : ZoomOKState (floatingTargetGiven g st cmd) st)
    (habove : FloatsAboveTiles l.root l.zOrder)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    ∃ w' l', windowById step.state w.id = some w' ∧ w'.floating = some l' ∧
      w'.zoom = none ∧
      FloatsAboveTiles l'.root l'.zOrder ∧
      let ids := (sortedPanes g step.state w' (some .z) false).map Pane.id
      FloatsAboveTiles l'.root ids ∧
      ids.take (l'.zOrder.filter l'.root.isFloat).length = l'.zOrder.filter l'.root.isFloat := by
  have live := zoomTarget_mem target
  have heff := runFloating_move_effect name mouse geometry target hfl live wf before zoomBefore ran
  let engine := floatingTargetGiven g st cmd
  let id := t.pane.getD w.focus.active
  let handle := withTarget engine st inv cmd 's' .pane { defaultMarked := true } fun _ =>
    moveFloating engine st inv cmd t w l id
  have dispatch : floatTransition g st inv cmd = some handle := by
    simp [floatTransition, name, mouse, geometry, target, engine, hfl, handle, id]
  unfold runFloatingUnchecked at ran
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  have hstEq : step.state = (finishFloating st (textOf (entryName cmd)) handle).state := by
    rw [← ran]
  have habStep : ∃ w' l', windowById step.state w.id = some w' ∧ w'.floating = some l' ∧
      w'.panes = w.panes ∧ w'.zoom = none ∧ FloatsAboveTiles l'.root l'.zOrder := by
    rw [hstEq]
    have hsame : ∃ w' l', windowById st w.id = some w' ∧ w'.floating = some l' ∧
        w'.panes = w.panes ∧ w'.zoom = none ∧ FloatsAboveTiles l'.root l'.zOrder :=
      ⟨w, l, windowById_of_mem wf live, hfl, rfl, hzoom, habove⟩
    apply finishFloating_property (P := fun out =>
      ∃ w' l', windowById out w.id = some w' ∧ w'.floating = some l' ∧
        w'.panes = w.panes ∧ w'.zoom = none ∧ FloatsAboveTiles l'.root l'.zOrder) hsame
    unfold handle withTarget
    split
    · exact moveFloating_preserves_floatsAboveTiles_unzoomed wf live hfl hzoom (before w live) habove
    · rename_i _ reported _ _
      cases reported <;> exact hsame
    · exact hsame
  obtain ⟨w', l', hwin, hfl', _, hzm', hab'⟩ := habStep
  have hw'Mem : w' ∈ step.state.windows := List.mem_of_find?_eq_some hwin
  have hnd' : (w'.panes.map Pane.id).Nodup := windowPaneIds_unique heff.1 hw'Mem
  have hvis' : Formats.floatingWindowRoot w' l' true = l'.root := by
    simp [Formats.floatingWindowRoot, hzm']
  have hpref := sortedPanes_z_aboveTiles_prefix g step.state hfl' (heff.2.1 w' hw'Mem) hnd'
    (by rw [hvis']; exact hab')
  rw [hvis'] at hpref
  exact ⟨w', l', hwin, hfl', hzm', hab', hpref.1, hpref.2⟩

theorem renderFloatingWindow_classic_omits_floats (ctx : Formats.Context) (st : State)
    (scope : Formats.Scope) (w : Window) (l : Floating.Layout) (visible : Bool)
    (hclassic : scope.creator.any (fun c => c.control && !ctx.newLayouts c) = true) :
    let root := Formats.floatingWindowRoot w l visible
    Formats.renderFloatingWindow ctx st scope w l visible = .text (bytes root.printV1) ∧
      (root.owned.Nodup → ∀ c, root.tiles = some c →
        ∀ id, root.isFloat id = true → id ∉ c.paneIds) ∧
      ((∀ p ∈ root.leaves, p.2.2 = true) → root.printV1 = "0000,") := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Formats.renderFloatingWindow, hclassic, floatingV1Bytes_eq]
  · intro nd c hc id hfl
    exact Floating.Tree.tiles_omits_floats nd hc hfl
  · intro hall
    exact Floating.Tree.printV1_all_floats hall

theorem renderFloatingWindow_json_emits_all_floats (ctx : Formats.Context) (st : State)
    (scope : Formats.Scope) {w : Window} {l : Floating.Layout} (visible : Bool)
    (hjson : scope.creator.any (fun c => c.control && !ctx.newLayouts c) = false)
    (hfl : w.floating = some l) (flOk : FloatingOK w) (ndPanes : (w.panes.map Pane.id).Nodup)
    (hne : (Formats.floatingWindowRoot w l visible).NonEmptyNodes)
    (hndRoot : (Formats.floatingWindowRoot w l visible).owned.Nodup)
    (hsubRoot : ∀ id ∈ (Formats.floatingWindowRoot w l visible).owned, id ∈ w.panes.map Pane.id) :
    let root := Formats.floatingWindowRoot w l visible
    let zOrder := if !visible && w.zoom.isSome && l.root.isFloat w.focus.active &&
        (l.live.map Prod.fst).getD w.focus.active == w.focus.active then
      w.focus.active :: l.zOrder.erase w.focus.active
    else l.zOrder
    ∃ s, Formats.renderFloatingWindow ctx st scope w l visible = .text (bytes s) ∧
      (∀ id r, (id, r, true) ∈ root.leaves →
        List.IsInfix (Floating.Tree.floatLeafChars w.focus (Formats.paneBaseIndex ctx st w) id
          ((w.panes.map Pane.id).idxOf id)
          (((zOrder.takeWhile (· != id)).filter root.isFloat).length) r) s.toList) ∧
      (∀ id r, (id, r, false) ∈ root.leaves →
        List.IsInfix (Floating.Tree.tiledLeafChars w.focus (Formats.paneBaseIndex ctx st w) id
          ((w.panes.map Pane.id).idxOf id) r) s.toList) := by
  let root := Formats.floatingWindowRoot w l visible
  let zOrder := if !visible && w.zoom.isSome && l.root.isFloat w.focus.active &&
      (l.live.map Prod.fst).getD w.focus.active == w.focus.active then
    w.focus.active :: l.zOrder.erase w.focus.active
  else l.zOrder
  have hzPerm : zOrder.Perm (w.panes.map Pane.id) := by
    dsimp only [zOrder]
    split
    · rename_i hcond
      have hfa : l.root.isFloat w.focus.active = true := by
        cases h1 : (!visible && w.zoom.isSome) <;> cases h2 : l.root.isFloat w.focus.active <;>
          simp_all
      have hmemA : w.focus.active ∈ l.zOrder :=
        (flOk.stack l hfl).mem_iff.mpr ((flOk.members l hfl).mem_iff.mp
          (by rw [← Floating.Tree.owned_eq_classes]; exact Floating.Tree.isFloat_mem_owned hfa))
      exact (List.perm_cons_erase hmemA).symm.trans (flOk.stack l hfl)
    · exact flOk.stack l hfl
  have hndZ : zOrder.Nodup := hzPerm.nodup_iff.mpr ndPanes
  have hzAll : ∀ id ∈ root.owned, root.isFloat id = true → id ∈ zOrder := fun id hid _ =>
    hzPerm.mem_iff.mpr (hsubRoot id hid)
  obtain ⟨s, hprint, hflEmit, htlEmit⟩ := Floating.Tree.printV2_emits_all_leaves root
    (w.panes.map Pane.id) zOrder w.focus (Formats.paneBaseIndex ctx st w)
    hne hndRoot hndZ hsubRoot hzAll
  refine ⟨s, ?_, hflEmit, htlEmit⟩
  unfold Formats.renderFloatingWindow Formats.text
  simp only [hjson, Bool.false_eq_true, ite_false, Formats.floatingWindowJsonBytes_eq]
  unfold Formats.floatingWindowJson
  rw [hprint]
  rfl

end Tmuxspec.Server.Panes
