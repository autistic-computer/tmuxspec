import Tmuxspec.Server.PanesFloating
import Tmuxspec.Server.PanesZoomThm
import Tmuxspec.Layout.FloatingEditThm
import Tmuxspec.Layout.FloatingOpsThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds

theorem resizePane_trim_state (g : Given) (st : State) (inv : Invocation) (cmd : Command)
    (trim : has cmd 'T' = true) : (resizePane g st inv cmd).state = st := by
  apply withWindow_prop (P := fun next => next = st) rfl
  intro _ _ _
  simp only [trim, ite_true, Id.run, Pure.pure, success]

mutual
private theorem refitMixedTree_classes (edges : List Nat) (extra : Nat) (r : Rect) (tree : Floating.Tree) :
    (refitMixedTree edges extra r tree).paneClasses = tree.paneClasses := by
  cases tree with
  | pane id old floating => rfl
  | node axis old children =>
    simp only [refitMixedTree, Floating.Tree.paneClasses, Floating.Tree.leaves]
    exact refitMixedChildren_classes edges extra axis r _ _ _ children
private theorem refitMixedChildren_classes (edges : List Nat) (extra : Nat) (axis : Dir) (r : Rect)
    (previous remaining count : Nat) (children : List Floating.Tree) :
    (Floating.Tree.leavesList (refitMixedChildren edges extra axis r previous remaining count children)).map
        (fun (id, _, floating) => (id, floating)) =
      (Floating.Tree.leavesList children).map (fun (id, _, floating) => (id, floating)) := by
  cases children with
  | nil => rfl
  | cons child rest =>
    simp only [refitMixedChildren]
    split
    · simp only [Floating.Tree.leavesList, List.map_append,
        refitMixedChildren_classes edges extra axis r previous _ _ rest]
      exact congrArg (· ++ _) (refitMixedTree_classes edges extra _ child)
    · simp only [Floating.Tree.leavesList, List.map_append,
        refitMixedChildren_classes edges extra axis r previous remaining count rest]
end

theorem splitFullMixed_classes {root result : Floating.Tree} {axis : Dir} {border : Option Bool}
    {new : Nat} {before : Bool} {size : Option Size} {activeExtra targetExtra : Nat}
    (split : splitFullMixed root axis border new before size activeExtra targetExtra = some result) :
    result.paneClasses.Perm ((new, false) :: root.paneClasses) := by
  let rect := root.geometry
  let extent := Floating.dimension rect axis
  let minimum := if axis == .lr then max 3 (2 + targetExtra) else if border.isSome then 4 else 3
  let splitAt := splitSizes extent (size.map (Size.resolve extent)) before
  let kept := if before then splitAt.2 else splitAt.1
  let added := if before then splitAt.1 else splitAt.2
  let edges := (border.bind fun top => root.tiles.map (Formats.horizontalEdgePanes top)).getD []
  let inserted := Floating.Tree.pane new (Floating.withSize rect axis added) false
  let old := refitMixedTree edges activeExtra (Floating.withSize rect axis kept) root
  let children := match old with
    | .node dir _ children => if dir == axis then children else [old]
    | .pane .. => [old]
  change (if extent < minimum then none else
    if !mixedSizeCheck axis edges activeExtra kept root then none else
      some ((Floating.Tree.node axis rect (if before then inserted :: children
        else children ++ [inserted])).fixOffsets 0 0)) = some result at split
  by_cases small : extent < minimum
  · rw [if_pos small] at split
    contradiction
  rw [if_neg small] at split
  by_cases fails : (!mixedSizeCheck axis edges activeExtra kept root) = true
  · rw [if_pos fails] at split
    contradiction
  rw [if_neg fails] at split
  rw [← Option.some.inj split]
  rw [Floating.Tree.fixOffsets_paneClasses]
  have classes : old.paneClasses = root.paneClasses := refitMixedTree_classes _ _ _ root
  have order (children : List Floating.Tree)
      (hc : (Floating.Tree.leavesList children).map (fun (id, _, floating) => (id, floating)) =
        old.paneClasses) (r R : Rect) :
      (Floating.Tree.node axis R (if before then .pane new r false :: children
        else children ++ [.pane new r false])).paneClasses.Perm ((new, false) :: old.paneClasses) := by
    cases before <;> simp only [Bool.false_eq_true, ite_false, ite_true, Floating.Tree.paneClasses,
      Floating.Tree.leaves, Floating.Tree.leavesList, Floating.Tree.leavesList_append,
      List.map_append, List.map_cons, List.map_nil] at hc ⊢
    · rw [hc]
      exact List.perm_append_singleton _ _
    · rw [hc]
      exact .refl _
  rw [← classes]
  dsimp only [children, inserted]
  generalize old = prior at order ⊢
  cases prior with
  | pane id r floating =>
    exact order _ (by simp [Floating.Tree.leavesList, Floating.Tree.paneClasses]) _ _
  | node dir r children =>
    by_cases same : (dir == axis) = true
    · simp only [same, ite_true]
      exact order _ rfl _ _
    · simp only [if_neg same]
      exact order _ (by simp [Floating.Tree.leavesList, Floating.Tree.paneClasses]) _ _

theorem splitFullMixed_zero_height :
    let root := Floating.Tree.node .tb ⟨0, 0, 20, 5⟩ [
      .node .lr ⟨0, 0, 20, 3⟩ [
        .node .tb ⟨0, 0, 10, 3⟩ [.pane 0 ⟨0, 0, 10, 1⟩ false, .pane 3 ⟨0, 2, 10, 1⟩ false],
        .pane 2 ⟨11, 0, 9, 3⟩ false],
      .pane 1 ⟨0, 4, 20, 1⟩ false, .pane 4 ⟨0, 0, 6, 3⟩ true]
    ((splitFullMixed root .lr none 5 false none).bind (·.lookup 3)).map (fun (r, _) => r.h) = some 0 := by
  decide +kernel

def tiledProjection (w : Window) : Option Cell :=
  w.floating.elim (some w.layout.root) (fun l => l.root.tiles)

def BoundedViewport (l : Floating.Layout) : Prop :=
  ∀ tree, l.live.map Prod.snd = some tree →
    tree.Bounded ∧ ∀ p ∈ tree.leaves, p.2.2 = true → l.root.isFloat p.1 = true

def FloatsAboveTiles (root : Floating.Tree) (order : List Nat) : Prop :=
  order.Pairwise fun above under => root.isFloat under = true → root.isFloat above = true

def floatingStack (w : Window) (l : Floating.Layout) : List Nat :=
  let root := Formats.floatingWindowRoot w l true
  l.zOrder.filter root.isFloat ++ l.zOrder.filter (fun id => !root.isFloat id)

structure FloatingOK (w : Window) : Prop where
  members : ∀ l, w.floating = some l →
    (l.root.paneClasses.map Prod.fst).Perm (w.panes.map Pane.id)
  unique : ∀ l, w.floating = some l → (l.root.paneClasses.map Prod.fst).Nodup
  stack : ∀ l, w.floating = some l → l.zOrder.Perm (w.panes.map Pane.id)
  geometry : ∀ l, w.floating = some l → l.root.Bounded
  liveGeometry : ∀ l, w.floating = some l → BoundedViewport l
  tiled : ∀ l, w.floating = some l → ∀ c, l.root.tiles = some c → WF c
  fits : ∀ l, w.floating = some l → l.root.geometryFits = true
  dimensions : ∀ l, w.floating = some l → 1 ≤ l.width ∧ 1 ≤ l.height

def FloatingOKState (st : State) : Prop :=
  ∀ w ∈ st.windows, FloatingOK w

theorem floatWindowWith_valid (w : Window) (l : Floating.Layout) (valid : w.Valid) :
    (floatWindowWith w l).Valid :=
  ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩

theorem updateFloatingWindow_preserves {st : State} {w : Window} (wf : WellFormed st)
    (live : w ∈ st.windows) (l : Floating.Layout) :
    Preserves st (updateFloatingWindow st w l) :=
  replace_metadata_of_mem wf live rfl (floatWindowWith_valid w l (wf.windowsValid w live)) rfl rfl

theorem unzoom_valid (w : Window) (valid : w.Valid) : (unzoom w).Valid :=
  ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩

theorem mixedUnzoom_valid (w : Window) (l : Floating.Layout) (v : w.Valid) :
    (mixedUnzoom w l).Valid := by
  unfold mixedUnzoom
  split
  · exact v
  · exact ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩

theorem mixedUnzoom_id (w : Window) (l : Floating.Layout) : (mixedUnzoom w l).id = w.id := by
  unfold mixedUnzoom
  split <;> rfl

theorem mixedUnzoom_panes (w : Window) (l : Floating.Layout) :
    (mixedUnzoom w l).panes = w.panes := by
  unfold mixedUnzoom
  split <;> rfl

theorem mixedUnzoom_layout (w : Window) (l : Floating.Layout) :
    (mixedUnzoom w l).layout = w.layout := by
  unfold mixedUnzoom
  split <;> rfl

theorem mixedUnzoom_zoom (w : Window) (l : Floating.Layout) :
    (mixedUnzoom w l).zoom = none := by
  unfold mixedUnzoom
  cases hz : w.zoom <;> simp [hz]

theorem updateFloatingWindow_after_unzoom_preserves {st : State} {w : Window}
    (wf : WellFormed st) (live : w ∈ st.windows) (l : Floating.Layout) :
    Preserves st (updateFloatingWindow st (unzoom w) l) :=
  replace_metadata_of_mem wf live rfl (floatWindowWith_valid _ _ (unzoom_valid w (wf.windowsValid w live))) rfl rfl

theorem updateFloatingWindow_after_mixedUnzoom_preserves {st : State} {w : Window}
    (wf : WellFormed st) (live : w ∈ st.windows) (l l' : Floating.Layout) :
    Preserves st (updateFloatingWindow st (mixedUnzoom w l) l') :=
  replace_metadata_of_mem wf live (mixedUnzoom_id w l)
    (floatWindowWith_valid _ _ (mixedUnzoom_valid w l (wf.windowsValid w live)))
    (congrArg (List.map Pane.id) (mixedUnzoom_panes w l))
    (congrArg Layout.root (mixedUnzoom_layout w l)).symm

theorem floatReplace_unchanged (st : State) (w : Window) (l : Floating.Layout) :
    (updateFloatingWindow st w l).sessions = st.sessions := rfl

theorem unzoomFloatLeaves_invariants (root : Floating.Tree) (leaves : List (Nat × Rect × Bool))
    (bounds : ∀ p ∈ leaves, p.2.2 = true → Floating.FloatSize p.2.1)
    (base : root.Bounded) :
    let out := leaves.foldl (fun tree (id, r, floating) =>
      if floating then tree.editFloat id (fun _ => r) else tree) root
    out.paneClasses = root.paneClasses ∧ out.Bounded := by
  induction leaves generalizing root with
  | nil => exact ⟨rfl, base⟩
  | cons p rest ih =>
    obtain ⟨id, r, flag⟩ := p
    have remaining := fun leaf mem => bounds leaf (List.mem_cons_of_mem _ mem)
    cases flag
    · exact ih root remaining base
    · obtain ⟨classes, good⟩ := ih (root.editFloat id fun _ => r) remaining
        (Floating.Tree.bounded_editFloat root id _ base
          (fun _ _ => bounds (id, r, true) (by simp) rfl))
      exact ⟨classes.trans (Floating.Tree.classes_editFloat root id _), good⟩

theorem unzoomFloatLeaves_tiles (root : Floating.Tree) (leaves : List (Nat × Rect × Bool)) :
    (leaves.foldl (fun tree (id, r, floating) =>
      if floating then tree.editFloat id (fun _ => r) else tree) root).tiles = root.tiles := by
  induction leaves generalizing root with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨id, r, flag⟩ := p
    rw [List.foldl_cons, ih]
    cases flag
    · rfl
    · exact Floating.Tree.tiles_editFloat _ _ _

theorem unzoomFloatLeaves_geometryFits (root : Floating.Tree) (leaves : List (Nat × Rect × Bool)) :
    (leaves.foldl (fun tree (id, r, floating) =>
      if floating then tree.editFloat id (fun _ => r) else tree) root).geometryFits = root.geometryFits := by
  induction leaves generalizing root with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨id, r, flag⟩ := p
    rw [List.foldl_cons, ih]
    cases flag
    · rfl
    · exact Floating.Tree.geometryFits_editFloat _ _ _

theorem tree_isFloat_of_paneClasses {t1 t2 : Floating.Tree} (h : t1.paneClasses = t2.paneClasses)
    (id : Nat) : t1.isFloat id = t2.isFloat id := by
  have aux : ∀ (xs ys : List (Nat × Rect × Bool)),
      xs.map (fun (k, _, f) => (k, f)) = ys.map (fun (k, _, f) => (k, f)) →
      (xs.lookup id).any Prod.snd = (ys.lookup id).any Prod.snd := by
    intro xs ys heq
    induction xs generalizing ys with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at heq
    | cons x xs ih =>
      cases ys with
      | nil => simp at heq
      | cons y ys =>
        obtain ⟨x1, x2, x3⟩ := x
        obtain ⟨y1, y2, y3⟩ := y
        simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, hrest⟩ := heq
        simp only [List.lookup_cons]
        split
        · rfl
        · exact ih ys hrest
  exact aux t1.leaves t2.leaves h

theorem float_member_stack {w : Window} {l : Floating.Layout} {id : Nat}
    (before : FloatingOK w) (data : w.floating = some l)
    (hit : l.root.isFloat id = true) : id ∈ l.zOrder := by
  have owned : id ∈ l.root.paneClasses.map Prod.fst := by
    cases located : l.root.lookup id with
    | none => simp [Floating.Tree.isFloat, located] at hit
    | some item =>
      obtain ⟨r, flag⟩ := item
      have yes : flag = true := by simpa [Floating.Tree.isFloat, located] using hit
      subst flag
      have leaf : (id, r, true) ∈ l.root.leaves := Floating.Tree.lookup_mem located
      exact List.mem_map.mpr ⟨(id, true), List.mem_map_of_mem leaf, rfl⟩
  exact (before.stack l data).mem_iff.mpr ((before.members l data).mem_iff.mp owned)

theorem mixedUnzoom_floating_props {w : Window} {l : Floating.Layout}
    (data : w.floating = some l) (before : FloatingOK w) :
    let l' := (mixedUnzoom w l).floating.getD l
    (mixedUnzoom w l).floating = some l' ∧
      l'.root.paneClasses = l.root.paneClasses ∧
      l'.root.tiles = l.root.tiles ∧
      l'.root.geometryFits = true ∧
      l'.root.Bounded ∧
      BoundedViewport l' ∧
      l'.zOrder.Perm l.zOrder ∧
      l'.width = l.width ∧ l'.height = l.height := by
  cases hz : w.zoom.isSome with
  | false =>
    have hmu : mixedUnzoom w l = w := by simp [mixedUnzoom, hz]
    simp only [hmu, data, Option.getD_some]
    exact ⟨trivial, trivial, trivial, before.fits l data, before.geometry l data,
      before.liveGeometry l data, .refl _, trivial, trivial⟩
  | true =>
    let saved := match l.live with
      | none => l.root
      | some (_, live) => live.leaves.foldl (fun (root : Floating.Tree) (entry : Nat × Rect × Bool) =>
          if entry.2.2 = true then root.editFloat entry.1 (fun _ => entry.2.1) else root) l.root
    let order := if l.root.isFloat (mixedZoomTarget w) then
        if w.focus.active == mixedZoomTarget w then mixedZoomTarget w :: l.zOrder.erase (mixedZoomTarget w)
        else l.insertRank (mixedZoomTarget w) l.zOrder.length
        else l.zOrder
    have hmu : mixedUnzoom w l =
        { w with zoom := none, floating := some ({ l with root := saved, live := none, liveApplied := [], zOrder := order }).fix } := by
      simp [mixedUnzoom, hz, saved, order] <;> cases l.live <;> rfl
    have rootOk : saved.paneClasses = l.root.paneClasses ∧ saved.Bounded ∧
        saved.tiles = l.root.tiles ∧ saved.geometryFits = true := by
      cases h : l.live with
      | none =>
        exact ⟨by simp [saved, h], by simpa [saved, h] using before.geometry l data,
          by simp [saved, h], by simpa [saved, h] using before.fits l data⟩
      | some pair =>
        obtain ⟨target, tree⟩ := pair
        have good := (before.liveGeometry l data tree (by simp [h])).1
        have hinv := unzoomFloatLeaves_invariants l.root tree.leaves good (before.geometry l data)
        have ht := unzoomFloatLeaves_tiles l.root tree.leaves
        have hf := (unzoomFloatLeaves_geometryFits l.root tree.leaves).trans (before.fits l data)
        exact ⟨by simpa [saved, h] using hinv.1, by simpa [saved, h] using hinv.2,
          by simpa [saved, h] using ht, by simpa [saved, h] using hf⟩
    have orderOk : order.Perm l.zOrder := by
      unfold order
      split
      next hit =>
        have inOrder := float_member_stack before data hit
        split
        · exact (List.perm_cons_erase inOrder).symm
        · exact Floating.Layout.insertRank_perm _ _ _ inOrder
      next => exact .refl _
    simp only [hmu, Option.getD_some, Floating.Layout.fix]
    exact ⟨trivial, rootOk.1, rootOk.2.2.1, rootOk.2.2.2, rootOk.2.1,
      by simp [BoundedViewport], orderOk, trivial, trivial⟩

theorem fixWindowStatus_id (g : Given) (st : State) (w : Window) :
    (fixWindowStatus g st w).id = w.id := rfl

theorem fixWindowStatus_panes (g : Given) (st : State) (w : Window) :
    (fixWindowStatus g st w).panes = w.panes := rfl

theorem fixWindowStatus_layout (g : Given) (st : State) (w : Window) :
    (fixWindowStatus g st w).layout = w.layout := rfl

theorem fixWindowStatus_zoom (g : Given) (st : State) (w : Window) :
    (fixWindowStatus g st w).zoom = w.zoom := rfl

theorem fixWindowStatus_valid {g : Given} {st : State} {w : Window} (valid : w.Valid) :
    (fixWindowStatus g st w).Valid :=
  ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩

theorem fixWindowStatus_floatingOK {g : Given} {st : State} {w : Window} (before : FloatingOK w) :
    FloatingOK (fixWindowStatus g st w) := by
  constructor <;> intro stored eq <;>
    simp only [fixWindowStatus, Option.map_eq_some_iff] at eq <;>
    obtain ⟨l, hfl, rfl⟩ := eq
  · exact before.members l hfl
  · exact before.unique l hfl
  · exact before.stack l hfl
  · exact before.geometry l hfl
  · exact before.liveGeometry l hfl
  · exact before.tiled l hfl
  · exact before.fits l hfl
  · exact before.dimensions l hfl

theorem fixWindowStatus_zoomOK {g h : Given} {st st' : State} {w : Window}
    (_ : ZoomOK g st w) (hplain : w.zoom = none) :
    ZoomOK g st (fixWindowStatus h st' w) := by
  intro cache hit
  change w.zoom = some cache at hit
  rw [hplain] at hit
  cases hit

theorem fixWindowStatus_floating_getD_eq {g : Given} {st : State} {w : Window}
    {l fallback : Floating.Layout} (hfl : w.floating = some l) :
    (fixWindowStatus g st w).floating.getD fallback =
      l.fixStatus (Formats.paneStatus (zoomContext g) st w) := by
  simp [fixWindowStatus, hfl]

theorem moveFloating_effect {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) :
    Preserves st (moveFloating g st inv cmd t w l id).state := by
  unfold moveFloating updateLiveFloating
  simp only [Id.run, Pure.pure]
  repeat' first | exact Preserves.refl st | exact updateFloatingWindow_preserves wf live _ | split

theorem resizeFloating_effect {g : Given} {st : State} {cmd : Command}
    {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) :
    Preserves st (resizeFloating g st cmd w l id).state := by
  unfold resizeFloating
  dsimp only
  repeat' first | exact Preserves.refl st |
    exact updateFloatingWindow_after_mixedUnzoom_preserves wf live _ _ | split

theorem resizeOverZoomFloating_effect {g : Given} {st : State} {cmd : Command}
    {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) :
    Preserves st (resizeOverZoomFloating g st cmd w l id).state := by
  unfold resizeOverZoomFloating updateLiveFloating
  simp only [Id.run, Pure.pure]
  repeat' first | exact Preserves.refl st | exact updateFloatingWindow_preserves wf live _ | split

theorem replaceFloat_tiled {st : State} {w old : Window} {l : Floating.Layout}
    (wf : WellFormed st) (live : w ∈ st.windows) (same : old.id = w.id)
    (projection : tiledProjection (floatWindowWith old l) = tiledProjection w) :
    ∀ result ∈ (updateFloatingWindow st old l).windows,
      ∃ before ∈ st.windows, before.id = result.id ∧ tiledProjection before = tiledProjection result := by
  intro result mem
  obtain ⟨prior, present, eq⟩ := List.mem_map.mp mem
  change (if prior.id == old.id then floatWindowWith old l else prior) = result at eq
  by_cases key : prior.id = old.id
  · have found : prior = w := same_of_mem_nodup_map wf.windowIds present live (key.trans same)
    have changed : floatWindowWith old l = result := by simpa [key] using eq
    have sameKey : (floatWindowWith old l).id = result.id := congrArg Window.id changed
    exact ⟨prior, present, key.trans sameKey, by
      rw [found, ← changed]
      exact projection.symm⟩
  · have prior := show prior = result by simpa [key] using eq
    exact ⟨_, present, congrArg Window.id prior, congrArg tiledProjection prior⟩

theorem floatMove_projection {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l) :
    ∀ result ∈ (moveFloating g st inv cmd t w l id).state.windows,
      ∃ before ∈ st.windows, before.id = result.id ∧ tiledProjection before = tiledProjection result := by
  have frame (next : Floating.Layout)
      (root : next.root.tiles = (Formats.floatingWindowRoot w l true).tiles) :
      ∀ result ∈ (updateLiveFloating st w l next).windows,
        ∃ before ∈ st.windows, before.id = result.id ∧ tiledProjection before = tiledProjection result := by
    unfold updateLiveFloating
    apply replaceFloat_tiled wf live rfl
    unfold tiledProjection floatWindowWith
    cases zoomed : w.zoom.isSome
    · simpa [data, Formats.floatingWindowRoot, zoomed] using root
    · simp [data]
  unfold moveFloating
  simp only [Id.run, Pure.pure]
  repeat' first
    | exact fun result mem => ⟨result, mem, rfl, rfl⟩
    | apply frame
      first | rfl | exact Floating.Layout.tiles_edit _ _ _
    | split

theorem floatResize_projection {g : Given} {st : State} {cmd : Command}
    {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (before : FloatingOK w) :
    ∀ result ∈ (resizeFloating g st cmd w l id).state.windows,
      ∃ before ∈ st.windows, before.id = result.id ∧ tiledProjection before = tiledProjection result := by
  have props := mixedUnzoom_floating_props data before
  have frame (next : Floating.Layout) (root : next.root.tiles = l.root.tiles) :
      ∀ result ∈ (updateFloatingWindow st (mixedUnzoom w l) next).windows,
        ∃ before ∈ st.windows, before.id = result.id ∧ tiledProjection before = tiledProjection result := by
    apply replaceFloat_tiled (old := mixedUnzoom w l) wf live (mixedUnzoom_id w l)
    simpa [tiledProjection, data, floatWindowWith] using root
  unfold resizeFloating
  dsimp only
  repeat' first
    | exact fun result mem => ⟨result, mem, rfl, rfl⟩
    | apply frame
      first
      | exact (Floating.Layout.tiles_edit _ _ _).trans props.2.2.1
      | exact ((Floating.Layout.edit _ _ _).root.fixOffsets_tiles 0 0).trans
          ((Floating.Layout.tiles_edit _ _ _).trans props.2.2.1)
    | split

theorem FloatingOK.replace {st : State} {w old : Window} {l l' : Floating.Layout}
    (ok : FloatingOKState st) (live : w ∈ st.windows) (data : w.floating = some l)
    (ids : old.panes = w.panes) (classes : l'.root.paneClasses = l.root.paneClasses)
    (order : l'.zOrder.Perm l.zOrder) (geom : l'.root.Bounded)
    (viewport : BoundedViewport l') (tiles : l'.root.tiles = l.root.tiles)
    (fits : l'.root.geometryFits = true) (dims : 1 ≤ l'.width ∧ 1 ≤ l'.height) :
    FloatingOKState (updateFloatingWindow st old l') := by
  intro result mem
  obtain ⟨prior, present, eq⟩ := List.mem_map.mp mem
  change (if prior.id == old.id then floatWindowWith old l' else prior) = result at eq
  split at eq
  · subst result
    have before := ok w live
    constructor <;> intro stored same <;>
      simp only [floatWindowWith, Option.some.injEq] at same <;> subst stored
    · change (l'.root.paneClasses.map Prod.fst).Perm (old.panes.map Pane.id)
      rw [ids, classes]
      exact before.members l data
    · rw [classes]
      exact before.unique l data
    · change l'.zOrder.Perm (old.panes.map Pane.id)
      rw [ids]
      exact order.trans (before.stack l data)
    · exact geom
    · exact viewport
    · intro c present
      exact before.tiled l data c (tiles ▸ present)
    · exact fits
    · exact dims
  · exact eq ▸ ok prior present

theorem floatResizeOne_bounded {r next : Rect} {d : Dir} {amount pad : Int}
    {absolute opposite : Bool} (before : Floating.FloatSize r)
    (result : floatResizeOne r d amount pad absolute opposite = .ok next) :
    Floating.FloatSize next := by
  unfold floatResizeOne at result
  split at result
  · cases result
    exact before
  dsimp only at result
  let length := floatResizeLength r d amount pad absolute
  have good : (decide (length < 1) || decide (length > 10000)) = false := by
    cases invalid : (decide (length < 1) || decide (length > 10000))
    · rfl
    · have h := invalid
      dsimp only [length] at h
      rw [h] at result
      contradiction
  have lo : 1 ≤ length := by
    have h := (Bool.or_eq_false_iff.mp good).1
    exact Int.le_of_not_gt (fun impossible => by simp [impossible] at h)
  have hi : length ≤ 10000 := by
    have h := (Bool.or_eq_false_iff.mp good).2
    exact Int.le_of_not_gt (fun impossible => by simp [impossible] at h)
  have h := good
  dsimp only [length] at h
  simp only [h, Bool.false_eq_true, ite_false] at result
  split at result <;> cases result
  all_goals
    dsimp only [Floating.FloatSize, Floating.rect] at before ⊢
    dsimp only [length] at lo hi
    rcases before with ⟨w, wMax, height, hMax⟩
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem floatResized_bounded (pad : Int) (r : Rect) (edge : Bool)
    (args : List (Except Bytes (Dir × Int × Bool × Bool)))
    (before : Floating.FloatSize r) :
    Floating.FloatSize (floatResized pad r edge args).1 := by
  induction args generalizing r edge with
  | nil => exact before
  | cons a rest ih =>
    cases a with
    | error e => exact before
    | ok value =>
      rcases value with ⟨d, amount, absolute, opposite⟩
      simp only [floatResized]
      cases result : floatResizeOne r d amount pad absolute (edge || opposite) with
      | error err => exact before
      | ok after =>
        exact ih after (edge || opposite) (floatResizeOne_bounded before result)

theorem floatLayout_edit_bounded (l : Floating.Layout) (id : Nat) (r : Rect)
    (before : l.root.Bounded) (bounded : Floating.FloatSize r) : (l.edit id r).root.Bounded :=
  l.root.bounded_editFloat id (fun _ => r) before (fun _ _ => bounded)

theorem resizeFloating_preserves_floatingOK {g : Given} {st : State} {cmd : Command}
    {w : Window} {l : Floating.Layout} {id : Nat}
    (before : FloatingOKState st) (live : w ∈ st.windows) (data : w.floating = some l) :
    FloatingOKState (resizeFloating g st cmd w l id).state := by
  have props := mixedUnzoom_floating_props data (before w live)
  let plain := mixedUnzoom w l
  let l' := plain.floating.getD l
  unfold resizeFloating
  dsimp only
  cases got : ((mixedUnzoom w l).floating.getD l).root.lookup id with
  | none => exact before
  | some value =>
    rcases value with ⟨r, f⟩
    cases f
    · exact before
    · simp only
      have mem : (id, r, true) ∈ l'.root.leaves := Floating.Tree.lookup_mem got
      have bounded := props.2.2.2.2.1 _ mem rfl
      let result := floatResized (floatBorder g st id) r false (floatResizeArgs g st plain l' cmd id)
      have after : Floating.FloatSize result.1 := floatResized_bounded _ _ _ _ bounded
      have geom : (l'.edit id result.1).root.Bounded :=
        floatLayout_edit_bounded l' id _ props.2.2.2.2.1 after
      have vp : BoundedViewport (l'.edit id result.1) := by
        intro tree ht
        have ⟨hb, hfl⟩ := props.2.2.2.2.2.1 tree ht
        refine ⟨hb, fun p hp hpf => ?_⟩
        change (l'.root.editFloat id _).isFloat p.1 = true
        rw [tree_isFloat_of_paneClasses (Floating.Tree.classes_editFloat l'.root id _) p.1]
        exact hfl p hp hpf
      have hfits : (l'.edit id result.1).root.geometryFits = true :=
        (Floating.Tree.geometryFits_editFloat l'.root id _).trans props.2.2.2.1
      have hdims : 1 ≤ l'.width ∧ 1 ≤ l'.height := by
        rw [props.2.2.2.2.2.2.2.1, props.2.2.2.2.2.2.2.2]
        exact (before w live).dimensions l data
      have kept : FloatingOKState (updateFloatingWindow st plain (l'.edit id result.1)) :=
        FloatingOK.replace before live data (mixedUnzoom_panes w l)
          ((Floating.Tree.classes_editFloat l'.root id _).trans props.2.1)
          props.2.2.2.2.2.2.1 geom vp
          ((Floating.Layout.tiles_edit _ _ _).trans props.2.2.1) hfits hdims
      let edited := l'.edit id result.1
      let root := edited.root.fixOffsets 0 0
      have classes : root.paneClasses = edited.root.paneClasses := edited.root.fixOffsets_paneClasses 0 0
      have fixedVp : BoundedViewport { edited with root } := by
        intro tree ht
        have ⟨bounded, floats⟩ := vp tree ht
        exact ⟨bounded, fun p hp hpf => by
          change root.isFloat p.1 = true
          rw [tree_isFloat_of_paneClasses classes]
          exact floats p hp hpf⟩
      have fixed : FloatingOKState (updateFloatingWindow st plain
          ({ edited with root }.fixStatus (Formats.paneStatus (zoomContext g) st plain))) :=
        FloatingOK.replace before live data (mixedUnzoom_panes w l)
          (classes.trans ((Floating.Tree.classes_editFloat l'.root id _).trans props.2.1))
          props.2.2.2.2.2.2.1 (edited.root.fixOffsets_bounded 0 0 geom) fixedVp
          ((edited.root.fixOffsets_tiles 0 0).trans ((Floating.Layout.tiles_edit _ _ _).trans props.2.2.1))
          ((edited.root.fixOffsets_geometryFits 0 0).trans hfits) hdims
      split
      · exact kept
      · exact fixed

theorem floatSpawnOrder_perm (cmd : Command) (tiled : Bool) (target id : Nat) (ids : List Nat) :
    (floatSpawnOrder cmd tiled target id ids).Perm (id :: ids) := by
  unfold floatSpawnOrder
  repeat' first | exact List.Perm.refl _ | exact insertPane_perm _ _ _ _ |
    exact List.perm_append_singleton _ _ | split

theorem floatingSlot_wf (w : Window) (id : Nat) (order : List Nat)
    (wf : WF w.layout.root) : WF (addFloatingSlot w id order).root := by
  have sizes := LayoutV1.wf_sizes wf
  apply WF.node
  · simp
  · intro child hc
    rcases List.mem_cons.mp hc with rfl | only
    · exact wf
    · have eq := List.mem_singleton.mp only
      subst child
      exact WF.pane sizes.1 (by decide)
  · intro child hc
    rcases List.mem_cons.mp hc with rfl | only
    · rfl
    · have eq := List.mem_singleton.mp only
      subst child
      rfl
  · simp [Cell.sz, pick, Cell.sx, Cell.sy]

theorem floatedWindow_valid (w : Window) (l : Floating.Layout) (cmd : Command)
    (tiled : Bool) (target : Nat) (pane : Pane) (cascade : Int × Int) (valid : w.Valid) :
    let next := floatedWindow w l cmd tiled target pane cascade
    next.Valid ∧ (next.panes.map Pane.id).Perm (pane.id :: w.panes.map Pane.id) := by
  let order := floatSpawnOrder cmd tiled target pane.id (w.panes.map Pane.id)
  let next := floatedWindow w l cmd tiled target pane cascade
  change next.Valid ∧ (next.panes.map Pane.id).Perm (pane.id :: w.panes.map Pane.id)
  have perm := floatSpawnOrder_perm cmd tiled target pane.id (w.panes.map Pane.id)
  have listed : next.layout.paneIds = order := rfl
  have paneOrder : next.panes.map Pane.id = order := by
    have available (id : Nat) (hi : id ∈ next.layout.paneIds) :
        id ∈ (pane :: w.panes).map Pane.id := by
      rw [listed] at hi
      exact perm.mem_iff.mp hi
    exact (orderedPanes_ids available).trans listed
  have root : next.layout.root.paneIds = w.layout.root.paneIds ++ [pane.id] := by
    simp [next, floatedWindow, addFloatingSlot, ids_node, List.flatMap]
  have inclusion (id : Nat) (mem : id ∈ w.panes.map Pane.id) : id ∈ next.panes.map Pane.id := by
    rw [paneOrder]
    exact perm.mem_iff.mpr (List.mem_cons_of_mem _ mem)
  refine ⟨⟨?_, paneOrder.trans listed.symm, ?_, inclusion _ valid.activePane, ?_⟩, paneOrder.symm ▸ perm⟩
  · rw [root]
    simp
  · rw [root, listed]
    have original : (w.panes.map Pane.id).Perm w.layout.root.paneIds :=
      valid.paneOrder.symm ▸ valid.paneCells
    exact perm.trans ((original.cons _).trans (List.perm_append_singleton _ _).symm)
  · exact ⟨valid.lastPanes.1, fun id mem =>
      inclusion _ (valid.lastPanes.2 id mem)⟩

theorem mixedZoom_valid (g : Given) (st : State) (w : Window) (l : Floating.Layout)
    (id : Nat) {kept : List (Nat × Rect)} (v : w.Valid) : (mixedZoom g st w l id kept).Valid := by
  unfold mixedZoom
  split
  · exact v
  · exact ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩

theorem mixedZoom_ids (g : Given) (st : State) (w : Window) (l : Floating.Layout) (id : Nat)
    {kept : List (Nat × Rect)} : (mixedZoom g st w l id kept).panes = w.panes := by
  unfold mixedZoom
  split <;> rfl

theorem mixedZoom_id (g : Given) (st : State) (w : Window) (l : Floating.Layout) (id : Nat)
    {kept : List (Nat × Rect)} : (mixedZoom g st w l id kept).id = w.id := by
  unfold mixedZoom
  split <;> rfl

theorem mixedZoom_layout (g : Given) (st : State) (w : Window) (l : Floating.Layout) (id : Nat)
    {kept : List (Nat × Rect)} : (mixedZoom g st w l id kept).layout = w.layout := by
  unfold mixedZoom
  split <;> rfl

theorem SplitEffect.withKept {full : Bool} {st next : State} (e : SplitEffect full st next)
    (k : List (Nat × Rect)) : SplitEffect full st { next with keptRects := k } := by
  refine ⟨?_, e.panes, e.geometry⟩
  exact ⟨{ e.valid.toRegistryWF with }, { e.valid.toReferencesMatch with }, { e.valid.optionsMatch with }⟩

theorem floatInstall_effect (g : Given) {st : State} {w : Window} (l : Floating.Layout)
    (cmd : Command) (tiled : Bool) (target : Nat) (pane : Pane) (cascade : Int × Int)
    (wf : WellFormed st) (mem : w ∈ st.windows) (new : pane.id = st.nextPane)
    (detached restore : Bool) (zoomTarget : Window → Nat) :
    let pending := floatedWindow w l cmd tiled target pane cascade
    let ready := (freshPane st).2
    let unfitted : List (Nat × Rect) := if has cmd 'Z' then [(pane.id, ⟨0, 0, l.width, l.height⟩)] else []
    let (next, changed) := if detached then (ready, pending) else activate ready pending pane.id
    let changed := if restore then mixedZoom g next changed l (zoomTarget changed) unfitted else changed
    let floatOverZoom := if !tiled && (has cmd 'A' || has cmd 'O') then pane.id :: next.floatOverZoom
      else next.floatOverZoom
    let next := replaceWindow { next with options := Options.addPane next.options pane.id w.id, floatOverZoom } changed
    SplitEffect false st { next with keptRects := unfitted ++ next.keptRects } := by
  let pending := floatedWindow w l cmd tiled target pane cascade
  let ready := (freshPane st).2
  let unfitted : List (Nat × Rect) := if has cmd 'Z' then [(pane.id, ⟨0, 0, l.width, l.height⟩)] else []
  let frame := if detached then (ready, pending) else activate ready pending pane.id
  let changed := if restore then mixedZoom g frame.1 frame.2 l (zoomTarget frame.2) unfitted else frame.2
  let floatOverZoom := if !tiled && (has cmd 'A' || has cmd 'O') then pane.id :: frame.1.floatOverZoom
    else frame.1.floatOverZoom
  change SplitEffect false st { (replaceWindow
    { frame.1 with options := Options.addPane frame.1.options pane.id w.id, floatOverZoom } changed) with
      keptRects := unfitted ++ (replaceWindow
        { frame.1 with options := Options.addPane frame.1.options pane.id w.id, floatOverZoom } changed).keptRects }
  apply SplitEffect.withKept
  have ⟨pv, pp⟩ := floatedWindow_valid w l cmd tiled target pane cascade (wf.windowsValid w mem)
  have pd : pane.id ∈ pending.panes.map Pane.id := pp.mem_iff.mpr (by simp)
  have readyWf := freshPane_wellFormed wf
  have frameWf : WellFormed frame.1 := by
    cases detached <;> simp only [frame, Bool.false_eq_true, ite_false, ite_true]
    · exact activate_wf _ _ readyWf
    · exact readyWf
  have frameWindows : frame.1.windows = st.windows := by
    cases detached <;> simp [frame, ready, freshPane, activate_windows]
  have frameNext : frame.1.nextPane = st.nextPane + 1 := by
    cases detached <;> simp [frame, ready, freshPane, activate, freshActivePoint] <;> split <;> rfl
  have v : frame.2.Valid := by
    cases detached <;> simp only [frame, Bool.false_eq_true, ite_false, ite_true]
    · exact activate_valid pv pd
    · exact pv
  have panes : frame.2.panes.map Pane.id = pending.panes.map Pane.id := by
    cases detached <;> simp [frame, activate_ids]
  have sameId : frame.2.id = w.id := by
    cases detached <;> simp [frame, activate_id, pending, floatedWindow]
  have root : frame.2.layout.root = (addFloatingSlot w pane.id
      (floatSpawnOrder cmd tiled target pane.id (w.panes.map Pane.id))).root := by
    cases detached <;> simp [frame, activate_layout, pending, floatedWindow]
  have ids : changed.id = w.id := by
    cases restore <;> simpa [changed, mixedZoom_id] using sameId
  have val : changed.Valid := by
    cases restore <;> simp only [changed, Bool.false_eq_true, ite_false, ite_true]
    · exact v
    · exact mixedZoom_valid _ _ _ _ _ v
  have owners : (changed.panes.map Pane.id).Perm (pane.id :: w.panes.map Pane.id) := by
    cases restore <;> simpa [changed, mixedZoom_ids, panes] using pp
  have absent : pane.id ∉ paneRegistry frame.1 := by
    rw [paneRegistry, frameWindows, new]
    exact freshPane_not_registered wf
  have bound : pane.id < frame.1.nextPane := by
    rw [frameNext, new]
    omega
  have frameWf' : WellFormed { frame.1 with floatOverZoom } :=
    { sessionIds := frameWf.sessionIds
      windowIds := frameWf.windowIds
      paneIds := frameWf.paneIds
      sessionOrder := frameWf.sessionOrder
      windowOrder := frameWf.windowOrder
      sessionBound := frameWf.sessionBound
      windowBound := frameWf.windowBound
      paneBound := frameWf.paneBound
      sessionsValid := frameWf.sessionsValid
      windowsValid := frameWf.windowsValid
      linkWindows := frameWf.linkWindows
      windowLinks := frameWf.windowLinks
      clientSessions := frameWf.clientSessions
      markedPane := frameWf.markedPane
      optionsMatch := ⟨frameWf.optionsMatch.sessions, frameWf.optionsMatch.windows, frameWf.optionsMatch.panes⟩ }
  have effect := addPane_window (st := { frame.1 with floatOverZoom }) frameWf' (frameWindows.symm ▸ mem) ids val absent bound owners
  rw [ids] at effect
  have prior : paneRegistry frame.1 = paneRegistry st := by simp [paneRegistry, frameWindows]
  have registry := effect.2
  change (paneRegistry (replaceWindow { frame.1 with
    options := Options.addPane frame.1.options pane.id w.id, floatOverZoom } changed)).Perm
    (pane.id :: paneRegistry frame.1) at registry
  refine ⟨effect.1, .inr (by simpa only [new, prior] using registry), ?_⟩
  intro _
  have tiledRoot (before : WF w.layout.root) : WF changed.layout.root := by
    cases restore <;> simp [changed, mixedZoom_layout, root]
    all_goals exact floatingSlot_wf _ _ _ before
  have geometry := replaceWindow_tiling wf mem ids.symm tiledRoot
  intro result member
  apply geometry result
  simpa only [replaceWindow, frameWindows] using member

theorem installMixedPane_effect (g : Given) {st : State} {w : Window} (l : Floating.Layout)
    (cmd : Command) (tiled : Bool) (target : Nat) (pane : Pane) (cascade : Int × Int)
    (wf : WellFormed st) (mem : w ∈ st.windows) (new : pane.id = st.nextPane)
    (detached restore : Bool) (zoomTarget : Window → Nat) :
    SplitEffect false st
      (installMixedPane g st w l cmd tiled target pane cascade detached restore zoomTarget).1 :=
  floatInstall_effect g l cmd tiled target pane cascade wf mem new detached restore zoomTarget

theorem installMixedPane_mem (g : Given) {st : State} {w : Window} (l : Floating.Layout)
    (cmd : Command) (tiled : Bool) (target : Nat) (pane : Pane) (cascade : Int × Int)
    (mem : w ∈ st.windows) (detached restore : Bool) (zoomTarget : Window → Nat) :
    let result := installMixedPane g st w l cmd tiled target pane cascade detached restore zoomTarget
    result.2 ∈ result.1.windows := by
  unfold installMixedPane
  let pending := floatedWindow w l cmd tiled target pane cascade
  let ready := (freshPane st).2
  let unfitted : List (Nat × Rect) := if has cmd 'Z' then [(pane.id, ⟨0, 0, l.width, l.height⟩)] else []
  let frame := if detached then (ready, pending) else activate ready pending pane.id
  let changed := if restore then mixedZoom g frame.1 frame.2 l (zoomTarget frame.2) unfitted else frame.2
  have frameWindows : frame.1.windows = st.windows := by
    cases detached <;> simp [frame, ready, freshPane, activate_windows]
  have frameId : frame.2.id = w.id := by
    cases detached <;> simp [frame, pending, floatedWindow, activate_id]
  have newId : changed.id = w.id := by
    cases restore <;> simpa [changed, mixedZoom_id] using frameId
  change changed ∈ (replaceWindow
    { frame.1 with options := Options.addPane frame.1.options pane.id w.id
                   floatOverZoom := if !tiled && (has cmd 'A' || has cmd 'O') then pane.id :: frame.1.floatOverZoom
                     else frame.1.floatOverZoom } changed).windows
  exact List.mem_map.mpr ⟨w, frameWindows.symm ▸ mem, by simp [newId]⟩

theorem installMixedPane_FloatingOK (g : Given) {st : State} {w : Window}
    (l : Floating.Layout) (cmd : Command) (tiled : Bool) (target : Nat) (pane : Pane)
    (cascade : Int × Int) (detached : Bool) (zoomTarget : Window → Nat)
    (wf : WellFormed st) (before : FloatingOKState st) (live : w ∈ st.windows)
    (freshId : pane.id = st.nextPane)
    (owners : (l.root.paneClasses.map Prod.fst).Perm (pane.id :: w.panes.map Pane.id))
    (order : l.zOrder.Perm (pane.id :: w.panes.map Pane.id)) (size : l.root.Bounded)
    (viewport : BoundedViewport l) (tiling : ∀ c, l.root.tiles = some c → WF c)
    (fits : l.root.geometryFits = true) (dims : 1 ≤ l.width ∧ 1 ≤ l.height) :
    FloatingOKState
      (installMixedPane g st w l cmd tiled target pane cascade detached false zoomTarget).1 := by
  let pending := floatedWindow w l cmd tiled target pane cascade
  let base := (freshPane st).2
  let selected := if detached then (base, pending) else activate base pending pane.id
  have panes : selected.2.panes.map Pane.id = pending.panes.map Pane.id := by
    cases detached <;> simp [selected, activate_ids]
  have data : selected.2.floating = some l := by
    cases detached
    · change (activate base pending pane.id).2.floating = some l
      unfold activate
      split <;> rfl
    · rfl
  have frame : selected.1.windows = st.windows := by
    cases detached <;> simp [selected, base, freshPane, activate_windows]
  intro out mem
  change out ∈ (replaceWindow
    { selected.1 with options := Options.addPane selected.1.options pane.id w.id
                      floatOverZoom := if !tiled && (has cmd 'A' || has cmd 'O') then pane.id :: selected.1.floatOverZoom
                        else selected.1.floatOverZoom } selected.2).windows at mem
  obtain ⟨old, prior, eq⟩ := List.mem_map.mp mem
  change old ∈ selected.1.windows at prior
  rw [frame] at prior
  split at eq
  · subst out
    have listed := (floatedWindow_valid w l cmd tiled target pane cascade (wf.windowsValid w live)).2
    have unique : (pane.id :: w.panes.map Pane.id).Nodup := by
      apply List.nodup_cons.mpr
      refine ⟨?_, window_pane_ids_nodup wf live⟩
      intro member
      have global : pane.id ∈ paneRegistry st := by
        rw [paneRegistry, paneOwners_ids]
        exact List.mem_flatMap.mpr ⟨w, live, member⟩
      exact freshPane_not_registered wf (freshId ▸ global)
    constructor <;> intro stored given <;> rw [data] at given <;>
      cases given
    · rw [panes]
      exact owners.trans listed.symm
    · exact owners.symm.nodup unique
    · rw [panes]
      exact order.trans listed.symm
    · exact size
    · exact viewport
    · exact tiling
    · exact fits
    · exact dims
  · exact eq ▸ before old prior

theorem finishMixedSpawn_effect (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) (w changed : Window) (next : State) (restore : Bool) (wf : WellFormed st)
    (allocation : SplitEffect false st next) (live : changed ∈ next.windows) :
    SplitEffect false st (finishMixedSpawn g st inv cmd t w changed next restore).state := by
  let styled := splitStyleOptions next cmd st.nextPane
  have prepared : SplitEffect false st styled := allocation.trans (splitStyles_preserves _ _ _)
  have member : changed ∈ styled.windows := by
    simpa only [styled, splitStyles_windows] using live
  have titled (title : Bytes) :
      SplitEffect false st (replaceWindow styled (modifyPane changed st.nextPane fun p => { p with title })) :=
    prepared.trans (modifyPane_preserves prepared.valid member (fun _ => rfl))
  have finishPrint {r : Step} {target : Find.FindState}
      (ready : SplitEffect false st r.state) :
      SplitEffect false st (printResult g st inv cmd target r).state :=
    printResult_property (P := SplitEffect false st) (SplitEffect.refl wf) ready
  unfold finishMixedSpawn
  simp only [Id.run, Pure.pure]
  repeat' first
    | apply finishPrint
    | rw [setCurrent_state]
    | exact prepared
    | exact titled _
    | exact SplitEffect.refl wf
    | split

theorem spawnMixed_effect (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) {w : Window} (target : Nat) (tiled : Bool)
    (l : Floating.Layout) (root : Floating.Tree) (cascade : Int × Int)
    (wf : WellFormed st) (live : w ∈ st.windows) :
    SplitEffect false st (spawnMixed g st inv cmd t w target tiled l root cascade).state := by
  have installed (l' : Floating.Layout) (p : Pane) (new : p.id = st.nextPane)
      (keep restore : Bool) (zoomTarget : Window → Nat) :
      let next := installMixedPane g st w l' cmd tiled target p cascade keep restore zoomTarget
      SplitEffect false st (finishMixedSpawn g st inv cmd t w next.2 next.1 restore).state := by
    apply finishMixedSpawn_effect _ _ _ _ _ _ _ _ wf
    · exact installMixedPane_effect _ _ _ _ _ _ _ wf live new _ _ _
    · exact installMixedPane_mem _ _ _ _ _ _ _ live _ _ _
  unfold spawnMixed
  simp only [Id.run, Pure.pure]
  apply installed
  split <;> rfl

theorem moveFloating_preserves_floatingOK {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (before : FloatingOKState st) (live : w ∈ st.windows) (data : w.floating = some l) :
    FloatingOKState (moveFloating g st inv cmd t w l id).state := by
  let active := { l with root := Formats.floatingWindowRoot w l true }
  have ok := before w live
  have activeProps : active.root.Bounded ∧
      (∀ p ∈ active.root.leaves, p.2.2 = true → l.root.isFloat p.1 = true) := by
    cases hz : w.zoom.isSome with
    | false =>
      have plain : active.root = l.root := by simp [active, Formats.floatingWindowRoot, hz]
      rw [plain]
      refine ⟨ok.geometry l data, fun p hp hfl => ?_⟩
      have nd : (l.root.leaves.map Prod.fst).Nodup := by
        have h := ok.unique l data
        simpa [Floating.Tree.paneClasses, List.map_map, Function.comp_def] using h
      have hlook := Floating.lookup_of_mem_nodup nd hp
      simp [Floating.Tree.isFloat, Floating.Tree.lookup, hlook, hfl]
    | true =>
      cases hlive : l.live with
      | none =>
        have fallback : active.root = .pane w.focus.active ⟨0, 0, l.width, l.height⟩ false := by
          simp [active, Formats.floatingWindowRoot, hz, hlive]
        rw [fallback]
        exact ⟨by simp [Floating.Tree.Bounded, Floating.Tree.leaves],
          by simp [Floating.Tree.leaves]⟩
      | some pair =>
        obtain ⟨zt, tree⟩ := pair
        have eq : active.root = tree := by simp [active, Formats.floatingWindowRoot, hz, hlive]
        rw [eq]
        exact ok.liveGeometry l data tree (by simp [hlive])
  have frame (updated : Floating.Layout)
      (classes : updated.root.paneClasses = active.root.paneClasses)
      (stack : updated.zOrder.Perm l.zOrder) (geom : updated.root.Bounded)
      (viewport : updated.live = l.live) (tiles : updated.root.tiles = active.root.tiles)
      (fits : w.zoom.isSome = false → updated.root.geometryFits = true)
      (dims : 1 ≤ updated.width ∧ 1 ≤ updated.height) :
      FloatingOKState (updateLiveFloating st w l updated) := by
    unfold updateLiveFloating
    cases hz : w.zoom.isSome with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have plain : active.root = l.root := by simp [active, Formats.floatingWindowRoot, hz]
      have hcl : updated.root.paneClasses = l.root.paneClasses :=
        classes.trans (congrArg Floating.Tree.paneClasses plain)
      have vp : BoundedViewport updated := by
        intro tree ht
        have ⟨hb, hfl⟩ := ok.liveGeometry l data tree (by simpa only [viewport] using ht)
        refine ⟨hb, fun p hp hpf => ?_⟩
        rw [tree_isFloat_of_paneClasses hcl p.1]
        exact hfl p hp hpf
      exact FloatingOK.replace before live data rfl hcl stack geom vp
        (tiles.trans (congrArg Floating.Tree.tiles plain)) (fits hz) dims
    | true =>
      simp only [ite_true]
      have vp : BoundedViewport { l with
          live := some (mixedZoomTarget w, updated.root)
          liveApplied := updated.liveApplied
          zOrder := updated.zOrder } := by
        intro tree ht
        simp only [Option.map_some, Option.some.injEq] at ht
        subst tree
        refine ⟨geom, fun p hp hpf => ?_⟩
        have hmem : (p.1, true) ∈ active.root.paneClasses := by
          rw [← classes]
          exact List.mem_map.mpr ⟨p, hp, by simp [hpf]⟩
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hmem
        simp only [Prod.mk.injEq] at hqeq
        exact hqeq.1 ▸ activeProps.2 q hq hqeq.2
      exact FloatingOK.replace before live data rfl rfl stack (ok.geometry l data) vp rfl
        (ok.fits l data) (ok.dimensions l data)
  have orderFrame (order : List Nat) (perm : order.Perm active.zOrder) :
      FloatingOKState (updateLiveFloating st w l (active.reorder order)) :=
    frame _ rfl perm activeProps.1 rfl rfl
      (fun hz => by simp [active, Floating.Layout.reorder, Formats.floatingWindowRoot, hz, ok.fits l data])
      (ok.dimensions l data)
  let fitted := active.fixStatus (Formats.paneStatus (zoomContext g) st w)
  have editFrame (r : Rect) (hit : active.root.lookup id = some (r, true)) (x y : Int) :
      FloatingOKState (updateLiveFloating st w l (editActual fitted id (Floating.relocate r x y))) := by
    have bounds : Floating.FloatSize r := Floating.Tree.lookup_bounded activeProps.1 hit
    exact frame (editActual fitted id (Floating.relocate r x y))
      (Floating.Tree.classes_editFloat active.root id _) (.refl _)
      (floatLayout_edit_bounded active id _ activeProps.1 bounds)
      rfl (Floating.Layout.tiles_edit _ _ _)
      (fun hz => by
        simp only [fitted, Floating.Layout.fixStatus, editActual, Floating.Layout.edit, Floating.Tree.geometryFits_editFloat]
        simp [active, Formats.floatingWindowRoot, hz, ok.fits l data])
      (ok.dimensions l data)
  unfold moveFloating
  simp only [Id.run, Pure.pure]
  split
  next r hit =>
    have liveId : id ∈ active.zOrder := by
      have located : (id, r, true) ∈ active.root.leaves := Floating.Tree.lookup_mem hit
      have hfl : l.root.isFloat id = true := activeProps.2 (id, r, true) located rfl
      show id ∈ l.zOrder
      exact float_member_stack ok data hfl
    repeat' first
      | exact before
      | exact frame active rfl (.refl _) activeProps.1 rfl rfl
          (fun hz => by simp [active, Formats.floatingWindowRoot, hz, ok.fits l data])
          (ok.dimensions l data)
      | exact editFrame r hit _ _
      | exact orderFrame _ (Floating.Layout.insertRankWith_perm l active.root id _ liveId)
      | apply orderFrame
        apply Floating.Layout.namedOrderWith_perm l active.root id _ _ liveId
        assumption
      | split
  next => exact before


theorem paneRank_visible {w : Window} {l : Floating.Layout} {id : Nat}
    (stored : w.floating = some l) :
    let view := { l with root := Formats.floatingWindowRoot w l true }
    Formats.floatingPaneRank w id = view.rank id + if view.root.isFloat id then 0 else 1 := by
  simp [Formats.floatingPaneRank, stored, Floating.Layout.rank]

theorem FloatingOK.floatStack {w : Window} (h : FloatingOK w) (l : Floating.Layout)
    (data : w.floating = some l) :
    (l.zOrder.filter l.root.isFloat).Perm ((w.panes.map Pane.id).filter l.root.isFloat) :=
  (h.stack l data).filter l.root.isFloat

theorem FloatingOK.stackingOrder {w : Window} (h : FloatingOK w) {l : Floating.Layout}
    (data : w.floating = some l) :
    let visible := Formats.floatingWindowRoot w l true
    (floatingStack w l).Perm (w.panes.map Pane.id) ∧
      FloatsAboveTiles visible (floatingStack w l) ∧
      (floatingStack w l).filter visible.isFloat = l.zOrder.filter visible.isFloat := by
  let visible := Formats.floatingWindowRoot w l true
  change (floatingStack w l).Perm _ ∧ FloatsAboveTiles visible _ ∧
    (floatingStack w l).filter visible.isFloat = _
  have float : ∀ id ∈ l.zOrder.filter visible.isFloat, visible.isFloat id = true :=
    fun _ hit => (List.mem_filter.mp hit).2
  have tile : ∀ id ∈ l.zOrder.filter (fun id => !visible.isFloat id), visible.isFloat id = false := by
    intro id hit
    have no := (List.mem_filter.mp hit).2
    cases found : visible.isFloat id <;> simp_all
  refine ⟨(List.filter_append_perm visible.isFloat l.zOrder).trans (h.stack l data), ?_, ?_⟩
  · unfold FloatsAboveTiles floatingStack
    apply List.pairwise_append.mpr
    exact ⟨List.pairwise_of_forall_mem_list (fun a ha _ _ _ => float a ha),
      List.pairwise_of_forall_mem_list (fun _ _ b hb eq => by simp [tile b hb] at eq),
      fun _ ha _ _ _ => float _ ha⟩
  · have absent : (l.zOrder.filter (fun id => !visible.isFloat id)).filter visible.isFloat = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro id mem yes
      simp [tile id mem] at yes
    change ((l.zOrder.filter visible.isFloat) ++
      l.zOrder.filter (fun id => !visible.isFloat id)).filter visible.isFloat = _
    rw [List.filter_append, List.filter_eq_self.mpr float, absent, List.append_nil]

theorem updateFloatingWindow_zoomOK {g : Given} {st : State}
    {w : Window} (before : ZoomOKState g st) (noZoom : w.zoom = none) (l : Floating.Layout) :
    ZoomOKState g (updateFloatingWindow st w l) := by
  intro result member
  obtain ⟨old, live, eq⟩ := List.mem_map.mp member
  change (if old.id == w.id then { w with floating := some l } else old) = result at eq
  split at eq
  · subst result
    intro cache present
    change w.zoom = some cache at present
    rw [noZoom] at present
    contradiction
  · subst result
    exact zoomOK_options_frame rfl rfl (before old live)

theorem zoomOK_floating_live_frame {g : Given} {st : State} {w : Window} {l l' : Floating.Layout}
    (before : ZoomOK g st w) (data : w.floating = some l)
    (sameRoot : l'.root = l.root) (sameActual : l'.actual = l.actual) :
    ZoomOK g st { w with floating := some l' } := by
  intro cache present
  obtain ⟨wf, many, ids, active, vis, keys, nd, unfitted, status, bars, kept, skip, hStat, eq⟩ := before cache present
  refine ⟨wf, many, ids, active, vis, keys, nd, unfitted, status, bars, kept, skip, hStat, ?_⟩
  rw [eq]
  unfold zoomRectsAt
  congr 1
  funext pane
  simp only [fullZoomRect, fittedRectAt, Formats.unzoomedPaneRectAt, Formats.paneRectInStatus,
    data, Option.bind_some, sameRoot, sameActual]

theorem updateLiveFloating_zoomOK {g : Given} {st : State} {w : Window} {l current : Floating.Layout}
    (before : ZoomOKState g st) (live : w ∈ st.windows) (data : w.floating = some l) :
    ZoomOKState g (updateLiveFloating st w l current) := by
  unfold updateLiveFloating
  cases hz : w.zoom with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
    exact updateFloatingWindow_zoomOK before hz current
  | some cache =>
    simp only [Option.isSome_some, ite_true]
    intro result member
    obtain ⟨old, oldLive, eq⟩ := List.mem_map.mp member
    let stored := { l with
      live := some (mixedZoomTarget w, current.root)
      liveApplied := current.liveApplied
      zOrder := current.zOrder }
    change (if old.id == w.id then { w with floating := some stored } else old) = result at eq
    split at eq
    · subst result
      exact zoomOK_options_frame rfl rfl
        (zoomOK_floating_live_frame (before w live) data rfl rfl)
    · subst result
      exact zoomOK_options_frame rfl rfl (before old oldLive)

theorem moveFloating_zoomOK {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (before : ZoomOKState g st) (live : w ∈ st.windows) (data : w.floating = some l) :
    ZoomOKState g (moveFloating g st inv cmd t w l id).state := by
  unfold moveFloating
  simp only [Id.run, Pure.pure]
  repeat' first | exact before | exact updateLiveFloating_zoomOK before live data | split

theorem resizeFloating_zoomOK {g : Given} {st : State} {cmd : Command} {w : Window}
    {l : Floating.Layout} {id : Nat} (before : ZoomOKState g st) :
    ZoomOKState g (resizeFloating g st cmd w l id).state := by
  unfold resizeFloating
  dsimp only
  repeat' first | exact before |
    exact updateFloatingWindow_zoomOK before (w := mixedUnzoom w l) (mixedUnzoom_zoom w l) _ | split

private theorem overZoomResizeInput_bounded {g : Given} {st : State} {cmd : Command}
    {w : Window} {l : Floating.Layout} {tree : Floating.Tree} {id : Nat}
    {old changed : Rect} {error : Option Bytes} (bound : tree.Bounded)
    (input : overZoomResizeInput g st cmd w l tree id = some (old, changed, error)) :
    Floating.FloatSize changed := by
  cases hit : tree.lookup id with
  | none => simp [overZoomResizeInput, hit] at input
  | some pair =>
    obtain ⟨rect, floating⟩ := pair
    cases floating
    · simp [overZoomResizeInput, hit] at input
    · let active := { l with actual := [(id, (l.liveApplied.lookup id).getD rect)] }
      let resized := floatResized (floatBorder g st id) rect false (floatResizeArgs g st w active cmd id)
      have same : resized.1 = changed := by
        have dims := congrArg (fun v : Option (Rect × (Rect × Option Bytes)) =>
          v.map fun x => x.2.1) input
        simpa [overZoomResizeInput, hit, active, resized] using dims
      exact same ▸ floatResized_bounded _ _ _ _ (Floating.Tree.lookup_bounded bound hit)

theorem resizeOverZoomFloating_invariants {base g : Given} {st : State} {cmd : Command}
    {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (zoomed : w.zoom.isSome = true) (before : FloatingOKState st) (zoomBefore : ZoomOKState base st) :
    let out := (resizeOverZoomFloating g st cmd w l id).state
    FloatingOKState out ∧ ZoomOKState base out ∧
      ∀ result ∈ out.windows,
        ∃ prior ∈ st.windows, prior.id = result.id ∧ tiledProjection prior = tiledProjection result := by
  let stable := fun out => FloatingOKState out ∧ ZoomOKState base out ∧
    ∀ result ∈ out.windows,
      ∃ prior ∈ st.windows, prior.id = result.id ∧ tiledProjection prior = tiledProjection result
  have keep : stable st := ⟨before, zoomBefore, fun prior mem => ⟨prior, mem, rfl, rfl⟩⟩
  change stable (resizeOverZoomFloating g st cmd w l id).state
  cases viewport : l.live with
  | none => simpa only [resizeOverZoomFloating, Id.run, Pure.pure, viewport, silentError] using keep
  | some pair =>
    obtain ⟨target, tree⟩ := pair
    cases input : overZoomResizeInput g st cmd w l tree id with
    | none => simpa only [resizeOverZoomFloating, Id.run, Pure.pure, viewport, input, silentError] using keep
    | some result =>
      obtain ⟨old, changed, error⟩ := result
      let edited := tree.editFloat id (fun _ => changed)
      have oldOK := before w live
      obtain ⟨bounded, floats⟩ := oldOK.liveGeometry l data tree (by simp [viewport])
      have size := overZoomResizeInput_bounded bounded input
      have editedBound := tree.bounded_editFloat id (fun _ => changed) bounded (fun _ _ => size)
      have editedClasses := Floating.Tree.classes_editFloat tree id (fun _ => changed)
      have install (root : Floating.Tree) (applied : List (Nat × Rect))
          (rootBound : root.Bounded) (classes : root.paneClasses = tree.paneClasses) :
          stable (updateLiveFloating st w l { l with root, liveApplied := applied }) := by
        let stored := { l with live := some (mixedZoomTarget w, root), liveApplied := applied }
        have liveBound : BoundedViewport stored := by
          intro t same
          simp only [stored, Option.map_some, Option.some.injEq] at same
          subst t
          refine ⟨rootBound, fun p hp hpf => ?_⟩
          have found : (p.1, true) ∈ tree.paneClasses := by
            rw [← classes]
            exact List.mem_map.mpr ⟨p, hp, by simp [hpf]⟩
          obtain ⟨q, member, eq⟩ := List.mem_map.mp found
          simp only [Prod.mk.injEq] at eq
          exact eq.1 ▸ floats q member eq.2
        have liveOK : FloatingOKState (updateFloatingWindow st w stored) :=
          FloatingOK.replace before live data rfl rfl (.refl _) (oldOK.geometry l data)
            liveBound rfl (oldOK.fits l data) (oldOK.dimensions l data)
        have tiling := replaceFloat_tiled (old := w) (l := stored) wf live rfl
          (by simp [tiledProjection, floatWindowWith, data, stored])
        have zoomOK := updateLiveFloating_zoomOK
          (current := { l with root, liveApplied := applied }) zoomBefore live data
        simp only [updateLiveFloating, zoomed, ite_true]
        exact ⟨liveOK, by simpa only [updateLiveFloating, zoomed, ite_true] using zoomOK, tiling⟩
      simp only [resizeOverZoomFloating, Id.run, Pure.pure, viewport, input]
      cases error with
      | some err =>
        dsimp only
        split
        · exact keep
        · simpa only [message, viewport] using
            (install edited ((id, (l.liveApplied.lookup id).getD old) ::
              l.liveApplied.filter (·.1 != id)) editedBound editedClasses)
      | none =>
        simpa only [success, viewport] using
          (install (edited.fixOffsets 0 0) [] (edited.fixOffsets_bounded 0 0 editedBound)
            ((edited.fixOffsets_paneClasses 0 0).trans editedClasses))

theorem finishFloating_property {st : State} {name : String} {step : Step} {P : State → Prop}
    (before : P st) (after : P step.state) :
    P (finishFloating st name step).state := by
  unfold finishFloating
  split
  · exact after
  · exact finish_property before after

theorem floatCreate_effect (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) {w : Window} (target : Nat) (isSplit : Bool)
    (wf : WellFormed st) (live : w ∈ st.windows) :
    SplitEffect false st (floatCreate g st inv cmd t w target isSplit).state := by
  have cascade (next : Int × Int) :
      SplitEffect false st (replaceWindow st { w with floatCascade := next }) := by
    have v := wf.windowsValid w live
    have valid : ({ w with floatCascade := next } : Window).Valid :=
      ⟨v.layoutHasPane, v.paneOrder, v.paneCells, v.activePane, v.lastPanes⟩
    exact (SplitEffect.refl wf).trans (replace_metadata_of_mem wf live rfl valid rfl rfl)
  unfold floatCreate
  simp only [Id.run, Pure.pure]
  generalize floatLayoutOf g st w = initial
  generalize (mixedUnzoom w initial).floating.getD initial = layout
  cases isSplit <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    repeat' first
      | exact SplitEffect.refl wf
      | exact spawnMixed_effect _ _ _ _ _ _ _ _ _ wf live
      | exact cascade _
      | split

theorem mixedTileCreate_effect (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (t : Find.FindState) {w : Window} (l : Floating.Layout) (id : Nat)
    (wf : WellFormed st) (live : w ∈ st.windows) :
    SplitEffect false st (mixedTileCreate g st inv cmd t w l id).state := by
  unfold mixedTileCreate
  simp only [Id.run, Pure.pure]
  repeat' first | exact SplitEffect.refl wf | exact spawnMixed_effect _ _ _ _ _ _ _ _ _ wf live | split

theorem runFloating_newPane_effect {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {step : Step} (name : textOf (entryName cmd) = "new-pane") (floating : has cmd 'L' = false)
    (wf : WellFormed st) (ran : runFloatingUnchecked g st inv cmd = some step) :
    SplitEffect false st step.state := by
  unfold runFloatingUnchecked at ran
  simp only [floatTransition, name, beq_self_eq_true, ite_true, Pure.pure,
    floating, Bool.false_eq_true, ite_false, Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property (P := SplitEffect false st) (SplitEffect.refl wf)
  apply withWindow_prop (P := SplitEffect false st) (SplitEffect.refl wf)
  intro target w hw
  split
  · exact SplitEffect.refl wf
  · exact floatCreate_effect _ _ _ _ _ _ wf (targetWindow_mem hw)

theorem runFloating_move_effect {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "move-pane") (mouse : has cmd 'M' = false)
    (geometry : floatMoveFlags.any (has cmd) = true)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (wf : WellFormed st) (before : FloatingOKState st)
    (zoomBefore : ZoomOKState (floatingTargetGiven g st cmd) st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
    ZoomOKState (floatingTargetGiven g st cmd) step.state ∧
      ∀ result ∈ step.state.windows,
        ∃ prior ∈ st.windows, prior.id = result.id ∧ tiledProjection prior = tiledProjection result := by
  unfold runFloatingUnchecked at ran
  let engine := floatingTargetGiven g st cmd
  let handle := withTarget engine st inv cmd 's' .pane { defaultMarked := true } fun _ =>
    moveFloating engine st inv cmd t w l (t.pane.getD w.focus.active)
  have dispatch : floatTransition g st inv cmd = some handle := by
    simp [floatTransition, name, mouse, geometry, target, engine, data, handle]
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply (finishFloating_property (P := fun out =>
    WellFormed out ∧ FloatingOKState out ∧ ZoomOKState (floatingTargetGiven g st cmd) out ∧
      ∀ result ∈ out.windows,
        ∃ prior ∈ st.windows, prior.id = result.id ∧ tiledProjection prior = tiledProjection result))
  · exact ⟨wf, before, zoomBefore, fun w live => ⟨w, live, rfl, rfl⟩⟩
  · unfold handle withTarget
    split
    · exact ⟨(moveFloating_effect wf live).wf wf,
        moveFloating_preserves_floatingOK before live data,
        moveFloating_zoomOK zoomBefore live data,
        floatMove_projection wf live data⟩
    · rename_i err reported updated h
      cases reported <;> exact ⟨wf, before, zoomBefore, fun w live => ⟨w, live, rfl, rfl⟩⟩
    · exact ⟨wf, before, zoomBefore, fun w live => ⟨w, live, rfl, rfl⟩⟩

theorem runFloating_resize_effect {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "resize-pane")
    (flags : (has cmd 'M' || has cmd 'T' || has cmd 'Z') = false)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (floating : l.root.isFloat (t.pane.getD w.focus.active) = true)
    (wf : WellFormed st) (before : FloatingOKState st)
    (zoomBefore : ZoomOKState (floatingTargetGiven g st cmd) st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
    ZoomOKState (floatingTargetGiven g st cmd) step.state ∧
      ∀ result ∈ step.state.windows,
        ∃ prior ∈ st.windows, prior.id = result.id ∧ tiledProjection prior = tiledProjection result := by
  have noM : has cmd 'M' = false := by cases a : has cmd 'M' <;> simp_all
  have noT : has cmd 'T' = false := by
    cases a : has cmd 'T' <;> simp_all
  have noZ : has cmd 'Z' = false := by
    cases a : has cmd 'Z' <;> simp_all
  unfold runFloatingUnchecked at ran
  let resized := if w.zoom.isSome && Formats.paneIsFloating w (t.pane.getD w.focus.active) then
      resizeOverZoomFloating (floatingTargetGiven g st cmd) st cmd w l (t.pane.getD w.focus.active)
    else resizeFloating (floatingTargetGiven g st cmd) st cmd w l (t.pane.getD w.focus.active)
  have dispatch : floatTransition g st inv cmd = some resized := by
    simp [floatTransition, name, target, data, floating, noM, noT, noZ, resized]
    split <;> rfl
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply (finishFloating_property (P := fun out =>
    WellFormed out ∧ FloatingOKState out ∧ ZoomOKState (floatingTargetGiven g st cmd) out ∧
      ∀ result ∈ out.windows,
        ∃ prior ∈ st.windows, prior.id = result.id ∧ tiledProjection prior = tiledProjection result))
  · exact ⟨wf, before, zoomBefore, fun w live => ⟨w, live, rfl, rfl⟩⟩
  · unfold resized
    split
    · rename_i zoomed
      have effect := resizeOverZoomFloating_invariants (g := floatingTargetGiven g st cmd)
        (cmd := cmd) (id := t.pane.getD w.focus.active) wf live data
        (Bool.and_eq_true_iff.mp zoomed).1 before zoomBefore
      exact ⟨(resizeOverZoomFloating_effect wf live).wf wf, effect⟩
    · exact ⟨(resizeFloating_effect wf live).wf wf,
        resizeFloating_preserves_floatingOK before live data,
        resizeFloating_zoomOK zoomBefore,
        floatResize_projection wf live data (before w live)⟩


theorem floatActivateStep_preserves {st : State} {original w : Window} (cmd : Command)
    (l : Floating.Layout) (id : Nat) (wf : WellFormed st) (live : original ∈ st.windows)
    (key : w.id = original.id) (ids : w.panes.map Pane.id = original.panes.map Pane.id)
    (root : original.layout.root = w.layout.root) (valid : w.Valid)
    (member : id ∈ w.panes.map Pane.id) :
    Preserves st (floatActivateStep st cmd w l id).state := by
  let withFloat := floatWindowWith w l
  have withFloatValid := floatWindowWith_valid w l valid
  have unfocused : Preserves st (replaceWindow st withFloat) :=
    replace_metadata_of_mem wf live key withFloatValid ids root
  have activated : Preserves st
      (replaceWindow (activate st withFloat id).1 (activate st withFloat id).2) := by
    let frame := activate st withFloat id
    have windows : frame.1.windows = st.windows := activate_windows _ _ _
    have phase : Preserves st frame.1 := by
      unfold frame activate
      split
      · exact Preserves.refl _
      · exact ⟨freshActivePoint_wellFormed, .refl _,
          fun w mem => ⟨w, mem, rfl, fun tiled => tiled⟩⟩
    refine phase.trans (replace_metadata_of_mem (activate_wf _ _ wf) (windows.symm ▸ live)
      ((activate_id _ _ _).trans key) (activate_valid withFloatValid member)
      ((activate_ids _ _ _).trans ids) ?_)
    rw [activate_layout]
    exact root
  unfold floatActivateStep
  split
  · exact unfocused
  · exact activated

theorem retileFloating_preserves {g : Given} {st : State} {cmd : Command} {w : Window}
    {l : Floating.Layout} {id : Nat} (wf : WellFormed st) (live : w ∈ st.windows)
    (before : FloatingOK w) (data : w.floating = some l) :
    Preserves st (retileFloating g st cmd w l id).state := by
  unfold retileFloating
  simp only [Id.run, Pure.pure]
  split
  · rename_i geometry hit
    have present : (id, geometry, true) ∈ l.root.leaves := by
      unfold Floating.Tree.lookup at hit
      obtain ⟨first, last, eq, _⟩ := List.lookup_eq_some_iff.mp hit
      rw [eq]
      simp
    have member : id ∈ w.panes.map Pane.id := by
      apply (before.members l data).mem_iff.mp
      exact List.mem_map.mpr ⟨(id, true), List.mem_map_of_mem present, rfl⟩
    split
    · exact Preserves.refl st
    split
    · exact floatActivateStep_preserves _ _ _ wf live rfl rfl rfl
        (unzoom_valid w (wf.windowsValid w live)) member
    · exact updateFloatingWindow_after_unzoom_preserves wf live _
  · exact Preserves.refl st

theorem floatLayoutOf_owned (g : Given) {st : State} {w : Window}
    (wf : WellFormed st) (ok : FloatingOKState st) (live : w ∈ st.windows) :
    ((floatLayoutOf g st w).root.owned).Perm (w.panes.map Pane.id) := by
  unfold floatLayoutOf
  cases data : w.floating with
  | none =>
    simp only [Option.getD_none, Floating.Tree.owned, Floating.Tree.leaves_fromCell, List.map_map]
    change ((w.layout.root.panes 0 0).map Prod.fst).Perm _
    rw [ids_at]
    exact (wf.windowsValid w live).paneOrder.symm ▸ (wf.windowsValid w live).paneCells.symm
  | some l =>
    simp only [Option.getD_some]
    rw [Floating.Tree.owned_eq_classes]
    exact (ok w live).members l data

theorem convertToFloat_preserves (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) (ok : FloatingOKState st) :
    Preserves st (convertToFloat g st inv cmd).state := by
  have clean := Preserves.refl st
  unfold convertToFloat
  apply withTarget_prop clean _
  intro source
  apply withTarget_prop clean _
  intro target
  simp only [Id.run, Pure.pure]
  split
  · rename_i w existsWindow
    have live := targetWindow_mem existsWindow
    have valid := wf.windowsValid w live
    have owned := floatLayoutOf_owned g wf ok live
    have cascade (pos : Int × Int) :
        Preserves st (replaceWindow st { w with floatCascade := pos }) :=
      replace_metadata_of_mem wf live rfl
        ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩ rfl rfl
    have dropGeometry (pos : Int × Int) (id : Nat) (r : Rect) (next : Floating.Tree)
        (found : (floatLayoutOf g st w).root.floatPane id r = some next)
        (data : Floating.Layout) :
        Preserves st (floatActivateStep st cmd { w with floatCascade := pos } data id).state := by
      have member := owned.mem_iff.mp (Floating.Tree.floatPane_has_pane found)
      apply floatActivateStep_preserves (w := { w with floatCascade := pos }) _ _ _
        wf live rfl rfl rfl ?_ member
      exact ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩
    repeat' first | exact clean | exact cascade _ | apply dropGeometry <;> assumption | split
  · exact clean

theorem raiseSelectedFloat_stack (root : Floating.Tree) (l : Floating.Layout) (id : Nat)
    (present : id ∈ l.zOrder) :
    (raiseSelectedFloat root l id).zOrder.Perm l.zOrder ∧
      (raiseSelectedFloat root l id).root = l.root := by
  unfold raiseSelectedFloat
  split
  · exact ⟨(List.perm_cons_erase present).symm, rfl⟩
  · exact ⟨.refl _, rfl⟩

theorem hiddenFloatingSplit_zooms_on_request (cmd : Command) (w : Window) (l : Floating.Layout)
    (target : Nat) (split : entryName cmd = Parse.bytes "split-window")
    (hidden : (Formats.floatingWindowRoot w (w.floating.getD l) true).lookup target = none) :
    mixedSpawnRestoresZoom cmd w l target false =
      (has cmd 'Z' && !(has cmd 'A' || has cmd 'O')) := by
  simp [mixedSpawnRestoresZoom, split, hidden]

theorem floatEditSelect_effect {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {w : Window} {l : Floating.Layout} {select : Bool} (wf : WellFormed st) :
    Preserves st (floatEditSelect g st inv cmd w l select).state := by
  let effective := withoutFlags cmd [Parse.Args.ascii 'Z']
  let raw := (if select then selectPane else lastPane) g st inv effective
  have frame : Preserves st raw.state := by
    cases select
    · exact lastPane_preserves g inv effective wf
    · exact selectPane_preserves g inv effective wf
  have ready := frame.wf wf
  have update {s : State} (pres : Preserves st s) (old : Window) (mem : old ∈ s.windows)
      (zoom : Option (List (Nat × Rect))) (l' : Floating.Layout) :
      Preserves st (updateFloatingWindow s { old with zoom } l') := by
    have valid := (pres.wf wf).windowsValid old mem
    exact pres.trans (replace_metadata_of_mem (pres.wf wf) mem rfl
      ⟨valid.layoutHasPane, valid.paneOrder, valid.paneCells, valid.activePane, valid.lastPanes⟩ rfl rfl)
  have updateInitial (zoom : Option (List (Nat × Rect))) (l' : Floating.Layout) :
      Preserves st (match windowById st w.id with
        | none => st
        | some old => updateFloatingWindow st { old with zoom } l') := by
    cases h : windowById st w.id with
    | none => exact Preserves.refl st
    | some old => exact update (Preserves.refl st) old (List.mem_of_find?_eq_some h) zoom l'
  have activated (old : Window) (mem : old ∈ raw.state.windows) (tid : Nat)
      (present : (paneIn old tid).isSome = true) (l' : Floating.Layout) :
      let pair := activate raw.state old tid
      Preserves st (updateFloatingWindow pair.1 pair.2 l') := by
    let pair := activate raw.state old tid
    have member : tid ∈ old.panes.map Pane.id := by
      cases hp : paneIn old tid with
      | none => simp [hp] at present
      | some p =>
        exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hp, by simpa [paneIn] using List.find?_some hp⟩
    have phase : Preserves raw.state pair.1 := by
      unfold pair activate
      split
      · exact Preserves.refl _
      · exact ⟨freshActivePoint_wellFormed, .refl _, fun w mem => ⟨w, mem, rfl, fun tiled => tiled⟩⟩
    have winMem : old ∈ pair.1.windows := (activate_windows _ _ _).symm ▸ mem
    have validF : pair.2.Valid := activate_valid (ready.windowsValid old mem) member
    have validW : (floatWindowWith pair.2 l').Valid :=
      ⟨validF.layoutHasPane, validF.paneOrder, validF.paneCells, validF.activePane, validF.lastPanes⟩
    exact frame.trans (phase.trans (replace_metadata_of_mem (activate_wf _ _ ready) winMem
      (activate_id _ _ _) validW (activate_ids _ _ _) (congrArg Layout.root (activate_layout _ _ _).symm)))
  have unzoomed (old : Window) (mem : old ∈ raw.state.windows) (l' : Floating.Layout)
      (restore : Bool) (id : Nat) :
      let prior := fixWindowStatus g raw.state { old with zoom := none, floating := some l' }
      let changed := if restore then mixedZoom g raw.state prior (prior.floating.getD l') id else prior
      Preserves st (replaceWindow raw.state changed) := by
    let prior := fixWindowStatus g raw.state { old with zoom := none, floating := some l' }
    let changed := if restore then mixedZoom g raw.state prior (prior.floating.getD l') id else prior
    have key : changed.id = old.id := by
      cases restore <;> simp [changed, prior, mixedZoom_id, fixWindowStatus_id]
    have ids : changed.panes.map Pane.id = old.panes.map Pane.id := by
      cases restore <;> simp [changed, prior, mixedZoom_ids, fixWindowStatus_panes]
    have root : old.layout.root = changed.layout.root := by
      cases restore <;> simp [changed, prior, mixedZoom_layout, fixWindowStatus_layout]
    have valid : changed.Valid := by
      have original := ready.windowsValid old mem
      have saved : ({ old with zoom := none, floating := some l' } : Window).Valid :=
        ⟨original.layoutHasPane, original.paneOrder, original.paneCells, original.activePane,
          original.lastPanes⟩
      have valid := fixWindowStatus_valid (g := g) (st := raw.state) saved
      cases restore
      · exact valid
      · exact mixedZoom_valid _ _ _ _ _ valid
    exact frame.trans (replace_metadata_of_mem ready mem key valid ids root)
  unfold floatEditSelect
  simp only [Id.run, Pure.pure]
  by_cases hmark : (select && !has cmd 'l' && (has cmd 'm' || has cmd 'M')) = true
  · simp only [hmark, ite_true]
    have hsel : select = true := by
      cases select <;> simp at hmark ⊢
    have hraw : selectPane g st inv effective = raw := by
      simp [raw, hsel]
    split
    · exact Preserves.refl st
    · rw [hraw]
      cases (zoomTarget g st inv effective 't' .pane).bind (·.1.pane) with
      | none => exact frame
      | some tid =>
        cases found : windowById raw.state w.id with
        | none => exact frame
        | some changed =>
          have live : changed ∈ raw.state.windows := List.mem_of_find?_eq_some found
          by_cases hact : (Formats.paneIsFloating w tid && tid != changed.focus.active &&
              l.modal.all (· == tid) && (paneIn changed tid).isSome) = true
          · simp only [hact, ite_true]
            have hpres : (paneIn changed tid).isSome = true := (Bool.and_eq_true _ _).mp hact |>.2
            exact activated changed live tid hpres _
          · simp only [hact, Bool.false_eq_true, ite_false]
            exact frame
  · simp only [hmark, Bool.false_eq_true, ite_false]
    have key : windowById ((if select then selectPane else lastPane) g st inv effective).state w.id =
        windowById raw.state w.id := rfl
    rw [key]
    cases found : windowById raw.state w.id with
    | none => exact frame
    | some changed =>
      have live : changed ∈ raw.state.windows := List.mem_of_find?_eq_some found
      split
      all_goals
        try simp only [Option.some.injEq] at *
        subst_vars
        repeat' first
          | exact frame
          | exact Preserves.refl st
          | exact update frame _ live _ _
          | exact updateInitial _ _
          | exact unzoomed _ live _ (has cmd 'Z') _
          | exact unzoomed _ live _ true _
          | exact unzoomed _ live _ false _
          | dsimp only [success]
          | split

theorem resizeMixedWindow_effect {g : Given} {st : State} {cmd : Command} {w : Window}
    {l : Floating.Layout} {session : Option Nat} (wf : WellFormed st) (live : w ∈ st.windows) :
    Preserves st (resizeMixedWindow g st cmd w l session).state := by
  have install (data : Floating.Layout) (manual : Nat × Nat) :
      let plain := mixedUnzoom w l
      let resized := { plain with floating := some data, layout := { w.layout with manual := some manual } }
      let styled := setNumber st (.window w.id) "window-size" 2
      let updated := if w.zoom.isSome then mixedZoom g styled resized data (mixedZoomTarget w) else resized
      Preserves st (replaceWindow styled updated) := by
    let plain := mixedUnzoom w l
    let resized := { plain with floating := some data, layout := { w.layout with manual := some manual } }
    let styled := setNumber st (.window w.id) "window-size" 2
    let updated := if w.zoom.isSome then mixedZoom g styled resized data (mixedZoomTarget w) else resized
    have styledPres : Preserves st styled := setOption_preserves _ _ _ _
    have prior : plain.Valid := mixedUnzoom_valid w l (wf.windowsValid w live)
    have valid : resized.Valid := by
      have root := mixedUnzoom_layout w l
      have cells : resized.layout.paneIds = plain.layout.paneIds := by
        rw [root]
        rfl
      have ids : resized.layout.root.paneIds = plain.layout.root.paneIds := by simp [resized, plain, root]
      exact ⟨ids.symm ▸ prior.layoutHasPane, cells.symm ▸ prior.paneOrder,
        cells.symm ▸ ids.symm ▸ prior.paneCells, prior.activePane, prior.lastPanes⟩
    have key : updated.id = w.id := by
      cases hz : w.zoom.isSome <;> simp [updated, resized, plain, hz, mixedZoom_id, mixedUnzoom_id]
    have ids : updated.panes.map Pane.id = w.panes.map Pane.id := by
      cases hz : w.zoom.isSome <;> simp [updated, resized, plain, hz, mixedZoom_ids, mixedUnzoom_panes]
    have root : w.layout.root = updated.layout.root := by
      cases hz : w.zoom.isSome <;> simp [updated, resized, hz, mixedZoom_layout]
    have valid : updated.Valid := by
      cases hz : w.zoom.isSome <;> simp only [updated, hz, Bool.false_eq_true, ite_false, ite_true]
      · exact valid
      · exact mixedZoom_valid _ _ _ _ _ valid
    exact styledPres.trans (replace_metadata_of_mem (styledPres.wf wf) live key valid ids root)
  unfold resizeMixedWindow
  simp only [Id.run, Pure.pure]
  repeat' first | exact Preserves.refl st | exact install _ _ | split

def visibleTiledProjection (w : Window) : Option Cell :=
  w.floating.elim (some (Formats.visibleRoot w))
    (fun l => (Formats.floatingWindowRoot w l true).tiles)

theorem floatMove_visibleProjection {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l) :
    ∀ result ∈ (moveFloating g st inv cmd t w l id).state.windows,
      ∃ before ∈ st.windows, before.id = result.id ∧
        visibleTiledProjection before = visibleTiledProjection result := by
  have changed (next : Floating.Layout)
      (same : next.root.tiles = (Formats.floatingWindowRoot w l true).tiles) :
      ∀ out ∈ (updateLiveFloating st w l next).windows,
        ∃ old ∈ st.windows, old.id = out.id ∧ visibleTiledProjection old = visibleTiledProjection out := by
    let data' := if w.zoom.isSome then
      { l with
        live := some (mixedZoomTarget w, next.root)
        liveApplied := next.liveApplied
        zOrder := next.zOrder }
      else next
    intro out member
    change out ∈ (updateFloatingWindow st w data').windows at member
    obtain ⟨prior, present, eq⟩ := List.mem_map.mp member
    change (if prior.id == w.id then floatWindowWith w data' else prior) = out at eq
    by_cases key : prior.id = w.id
    · have h : floatWindowWith w data' = out := by simpa [key] using eq
      have before := same_of_mem_nodup_map wf.windowIds present live key
      subst prior out
      refine ⟨w, live, rfl, ?_⟩
      cases hzoom : w.zoom.isSome <;>
        simpa [data', data, hzoom, visibleTiledProjection, Formats.floatingWindowRoot, floatWindowWith]
          using same.symm
    · have unchanged : prior = out := by simpa [key] using eq
      exact ⟨prior, present, congrArg Window.id unchanged, congrArg visibleTiledProjection unchanged⟩
  unfold moveFloating
  simp only [Id.run, Pure.pure]
  repeat' first
    | exact fun result mem => ⟨result, mem, rfl, rfl⟩
    | apply changed
      first | rfl | exact Floating.Layout.tiles_edit _ _ _
    | split

theorem mixedZoom_overlays_tiles (saved live : Floating.Tree) (id : Nat) (overlays : List Nat) :
    (overlays.foldl (fun tree p =>
      match saved.lookup p with
      | some (r, true) => (tree.insertAfter id (.pane p r true)).getD tree
      | _ => tree) live).tiles = live.tiles := by
  induction overlays generalizing live with
  | nil => rfl
  | cons p rest ih =>
    rw [List.foldl_cons, ih]
    split
    · exact Floating.Tree.insertFloat_keeps_tiles _ _ _ _
    · rfl

theorem mixedZoom_overlays_bounded (saved live : Floating.Tree) (id : Nat) (overlays : List Nat)
    (savedBounds : saved.Bounded) (liveBounds : live.Bounded) :
    (overlays.foldl (fun tree p =>
      match saved.lookup p with
      | some (r, true) => (tree.insertAfter id (.pane p r true)).getD tree
      | _ => tree) live).Bounded := by
  induction overlays generalizing live with
  | nil => exact liveBounds
  | cons p rest ih =>
    rw [List.foldl_cons]
    apply ih
    split
    next r found =>
      cases inserted : live.insertAfter id (.pane p r true) with
      | none => exact liveBounds
      | some result =>
        exact Floating.Tree.insertAfter_bounded inserted liveBounds (Floating.Tree.lookup_bounded savedBounds found)
    next => exact liveBounds

theorem mixedZoom_visible_tiles {g : Given} {st : State} {w : Window} {l : Floating.Layout}
    {id : Nat} {kept : List (Nat × Rect)} (many : 1 < w.panes.length) :
    let updated := mixedZoom g st w l id kept
    let viewport := updated.floating.map (fun data => Formats.floatingWindowRoot updated data true)
    viewport.bind Floating.Tree.tiles = some (.pane id l.width l.height) := by
  simp only [mixedZoom, Nat.not_le.mpr many, ite_false, Option.map_some, Option.bind_some,
    Formats.floatingWindowRoot, Option.isSome_some, Bool.and_true, ite_true]
  exact (mixedZoom_overlays_tiles _ _ _ _).trans rfl

theorem mixedZoom_saved_root {g : Given} {st : State} {w : Window} {l : Floating.Layout}
    {id : Nat} {kept : List (Nat × Rect)} (many : 1 < w.panes.length) :
    (mixedZoom g st w l id kept).floating.map (·.root) = some l.root := by
  simp [mixedZoom, Nat.not_le.mpr many]

theorem mixedZoom_unzoom_tree {g : Given} {st : State} {w : Window} {l : Floating.Layout}
    {id : Nat} (many : 1 < w.panes.length) (_plain : w.zoom = none)
    (overlays : l.overZoom = []) :
    let zoomed := mixedZoom g st w l id
    let restored := mixedUnzoom zoomed (zoomed.floating.getD l)
    restored.floating.map (·.root) = some l.root ∧ restored.zoom = none ∧ restored.focus = w.focus := by
  have empty : (w.panes.map Pane.id).filter (fun _ => false) = [] := by simp
  simp [mixedZoom, mixedUnzoom, Nat.not_le.mpr many, overlays, empty,
    Floating.Tree.leaves, Floating.Layout.fix]

theorem mixedZoom_overlays_liveFloats (saved live : Floating.Tree) (id : Nat) (overlays : List Nat)
    (init : ∀ p ∈ live.leaves, p.2.2 = true → saved.isFloat p.1 = true) :
    ∀ p ∈ (overlays.foldl (fun tree p =>
      match saved.lookup p with
      | some (r, true) => (tree.insertAfter id (.pane p r true)).getD tree
      | _ => tree) live).leaves, p.2.2 = true → saved.isFloat p.1 = true := by
  induction overlays generalizing live with
  | nil => exact init
  | cons q rest ih =>
    rw [List.foldl_cons]
    apply ih
    split
    next r found =>
      cases inserted : live.insertAfter id (.pane q r true) with
      | none => exact init
      | some result =>
        intro p hp hfl
        have mem := (Floating.Tree.insertAfter_leaves inserted).mem_iff.mp hp
        rcases List.mem_append.mp mem with old | extra
        · exact init p old hfl
        · simp only [Floating.Tree.leaves, List.mem_singleton] at extra
          subst p
          simp [Floating.Tree.isFloat, found]
    next => exact init

theorem mixedZoom_window_invariants {g : Given} {st : State} {w : Window} {l : Floating.Layout}
    {id : Nat} {kept : List (Nat × Rect)} (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (before : FloatingOK w) (tiled : WF w.layout.root) (many : 1 < w.panes.length) :
    FloatingOK (mixedZoom g st w l id kept) ∧ ZoomOK g st (mixedZoom g st w l id kept) := by
  have stayOrder : (if l.root.isFloat id then l.zOrder.erase id ++ [id] else l.zOrder).Perm l.zOrder := by
    split
    next hit =>
      have inOrder := float_member_stack before data hit
      exact List.perm_append_comm.trans (List.perm_cons_erase inOrder).symm
    next => exact .refl _
  constructor
  · constructor <;> intro stored same <;>
      simp only [mixedZoom, Nat.not_le.mpr many, ite_false, Option.some.injEq] at same <;>
      subst stored
    · simpa [mixedZoom, Nat.not_le.mpr many] using before.members l data
    · exact before.unique l data
    · simpa [mixedZoom, Nat.not_le.mpr many] using stayOrder.trans (before.stack l data)
    · exact before.geometry l data
    · intro tree present
      simp only [Option.map_some, Option.some.injEq] at present
      subst tree
      exact ⟨mixedZoom_overlays_bounded _ _ _ _ (before.geometry l data)
          (by simp [Floating.Tree.Bounded, Floating.Tree.leaves]),
        mixedZoom_overlays_liveFloats _ _ _ _ (by simp [Floating.Tree.leaves])⟩
    · exact before.tiled l data
    · exact before.fits l data
    · exact before.dimensions l data
  · apply zoomOK_from_rectangles (rects := zoomRects g st w none (zoomBars (zoomContext g) st w) kept)
      (unfitted := none) (bars := zoomBars (zoomContext g) st w) (kept := kept)
      (mixedZoom_valid _ _ _ _ _ (wf.windowsValid w live))
    · simpa only [mixedZoom_layout] using tiled
    · simpa only [mixedZoom_ids] using many
    · simp [mixedZoom, Nat.not_le.mpr many]
    · simpa only [mixedZoom_ids] using windowPaneIds_unique wf live
    · intro other impossible
      cases impossible
    · simp [zoomRects, zoomRectsAt, fittedRectAt, mixedZoom, Nat.not_le.mpr many, Formats.unzoomedPaneRectAt, data,
        Formats.paneRectInStatus, Formats.paneStatus]

theorem replaceMixed_invariants {g : Given} {st : State} {w changed : Window}
    (wf : WellFormed st) (live : w ∈ st.windows)
    (before : FloatingOKState st) (zoomBefore : ZoomOKState g st)
    (key : changed.id = w.id) (valid : changed.Valid) (panes : changed.panes = w.panes)
    (layout : changed.layout = w.layout) (updated : FloatingOK changed ∧ ZoomOK g st changed) :
    let out := replaceWindow st changed
    WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out := by
  let out := replaceWindow st changed
  change WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out
  have structureOk := replace_metadata_of_mem wf live key valid
    (congrArg (List.map Pane.id) panes) (congrArg Layout.root layout).symm
  have frame (result : Window) (present : result ∈ out.windows) :
      FloatingOK result ∧ ZoomOK g out result := by
    obtain ⟨old, member, eq⟩ := List.mem_map.mp present
    change (if old.id == changed.id then changed else old) = result at eq
    split at eq
    · subst result
      exact ⟨updated.1, zoomOK_options_frame rfl rfl updated.2⟩
    · subst result
      exact ⟨before old member, zoomOK_options_frame rfl rfl (zoomBefore old member)⟩
  exact ⟨structureOk.wf wf, fun w member => (frame w member).1, fun w member => (frame w member).2⟩

theorem mixedZoom_state_invariants {g : Given} {st : State} {w : Window} {l : Floating.Layout}
    {id : Nat} {kept : List (Nat × Rect)} (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (before : FloatingOKState st) (zoomBefore : ZoomOKState g st)
    (tiled : WF w.layout.root) (many : 1 < w.panes.length) :
    let out := replaceWindow st (mixedZoom g st w l id kept)
    WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out :=
  replaceMixed_invariants wf live before zoomBefore (mixedZoom_id g st w l id)
    (mixedZoom_valid g st w l id (wf.windowsValid w live))
    (mixedZoom_ids g st w l id) (mixedZoom_layout g st w l id)
    (mixedZoom_window_invariants wf live data (before w live) tiled many)

theorem mixedUnzoom_window_invariants_any {g : Given} {st : State} {w : Window} {l : Floating.Layout}
    (data : w.floating = some l) (before : FloatingOK w) :
    FloatingOK (mixedUnzoom w l) ∧ ZoomOK g st (mixedUnzoom w l) := by
  have props := mixedUnzoom_floating_props data before
  constructor
  · constructor <;> intro stored same <;> rw [props.1] at same <;> cases same
    · rw [mixedUnzoom_panes, props.2.1]
      exact before.members l data
    · rw [props.2.1]
      exact before.unique l data
    · rw [mixedUnzoom_panes]
      exact props.2.2.2.2.2.2.1.trans (before.stack l data)
    · exact props.2.2.2.2.1
    · exact props.2.2.2.2.2.1
    · intro c present
      exact before.tiled l data c (props.2.2.1 ▸ present)
    · exact props.2.2.2.1
    · rw [props.2.2.2.2.2.2.2.1, props.2.2.2.2.2.2.2.2]
      exact before.dimensions l data
  · intro cache impossible
    rw [mixedUnzoom_zoom] at impossible
    cases impossible

theorem mixedUnzoom_window_invariants {g : Given} {st : State} {w : Window} {l : Floating.Layout}
    (data : w.floating = some l) (before : FloatingOK w)
    (_zoomed : w.zoom.isSome = true) :
    FloatingOK (mixedUnzoom w l) ∧ ZoomOK g st (mixedUnzoom w l) :=
  mixedUnzoom_window_invariants_any data before

theorem mixedUnzoom_state_invariants_any {g : Given} {st : State} {w : Window} {l : Floating.Layout}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (before : FloatingOKState st) (zoomBefore : ZoomOKState g st) :
    let out := replaceWindow st (mixedUnzoom w l)
    WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out :=
  replaceMixed_invariants wf live before zoomBefore (mixedUnzoom_id w l)
    (mixedUnzoom_valid w l (wf.windowsValid w live))
    (mixedUnzoom_panes w l) (mixedUnzoom_layout w l)
    (mixedUnzoom_window_invariants_any data (before w live))

theorem mixedUnzoom_state_invariants {g : Given} {st : State} {w : Window} {l : Floating.Layout}
    (wf : WellFormed st) (live : w ∈ st.windows) (data : w.floating = some l)
    (before : FloatingOKState st) (zoomBefore : ZoomOKState g st)
    (_zoomed : w.zoom.isSome = true) :
    let out := replaceWindow st (mixedUnzoom w l)
    WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out :=
  mixedUnzoom_state_invariants_any wf live data before zoomBefore

theorem unzoomMixedAt_preserves (g : Given) {st : State} (wf : WellFormed st) (wid : Nat) :
    Preserves st (unzoomMixedAt g st wid) := by
  unfold unzoomMixedAt
  split
  · next w found =>
    split
    · cases data : w.floating with
      | none => exact .refl st
      | some l =>
        have live := List.mem_of_find?_eq_some found
        exact replace_metadata_of_mem wf live
          ((fixWindowStatus_id ..).trans (mixedUnzoom_id w l))
          (fixWindowStatus_valid (mixedUnzoom_valid w l (wf.windowsValid w live)))
          (congrArg (List.map Pane.id) ((fixWindowStatus_panes ..).trans (mixedUnzoom_panes w l)))
          (congrArg Layout.root ((fixWindowStatus_layout ..).trans (mixedUnzoom_layout w l))).symm
    · exact .refl st
  · exact .refl st

theorem unzoomMixedAt_invariants (h : Given) {g : Given} {st : State} (wid : Nat)
    (wf : WellFormed st) (floating : FloatingOKState st) (zoomed : ZoomOKState g st)
    (tiled : AllTiled st) :
    WellFormed (unzoomMixedAt h st wid) ∧ FloatingOKState (unzoomMixedAt h st wid) ∧
      ZoomOKState g (unzoomMixedAt h st wid) ∧ AllTiled (unzoomMixedAt h st wid) := by
  have frame := unzoomMixedAt_preserves h wf wid
  suffices both : FloatingOKState (unzoomMixedAt h st wid) ∧ ZoomOKState g (unzoomMixedAt h st wid) from
    ⟨frame.wf wf, both.1, both.2, frame.geometry.allTiled tiled⟩
  unfold unzoomMixedAt
  split
  · next w found =>
    split
    · cases data : w.floating with
      | none => exact ⟨floating, zoomed⟩
      | some l =>
        have live := List.mem_of_find?_eq_some found
        have win := mixedUnzoom_window_invariants_any (g := g) (st := st) data (floating w live)
        exact (replaceMixed_invariants wf live floating zoomed
          ((fixWindowStatus_id ..).trans (mixedUnzoom_id w l))
          (fixWindowStatus_valid (mixedUnzoom_valid w l (wf.windowsValid w live)))
          ((fixWindowStatus_panes ..).trans (mixedUnzoom_panes w l))
          ((fixWindowStatus_layout ..).trans (mixedUnzoom_layout w l))
          ⟨fixWindowStatus_floatingOK win.1, fixWindowStatus_zoomOK win.2 (mixedUnzoom_zoom w l)⟩).2
    · exact ⟨floating, zoomed⟩
  · exact ⟨floating, zoomed⟩

theorem killMixedStart_preserves (g : Given) {st : State} (wf : WellFormed st) (cmd : Command) (wid : Nat) :
    Preserves st (killMixedStart g st cmd wid) := by
  unfold killMixedStart
  split
  · exact unzoomMixedAt_preserves g wf wid
  · exact .refl st

theorem killMixedStart_windows (g : Given) (st : State) (cmd : Command) (wid : Nat) :
    ∀ w ∈ (killMixedStart g st cmd wid).windows,
      ∃ old ∈ st.windows, w.id = old.id ∧ w.panes = old.panes := by
  intro w member
  unfold killMixedStart at member
  split at member
  · unfold unzoomMixedAt at member
    split at member
    · next target found =>
      split at member
      · cases data : target.floating with
        | none =>
          simp only [data, Option.elim] at member
          exact ⟨w, member, rfl, rfl⟩
        | some l =>
          simp only [data, Option.elim] at member
          let fitted := fixWindowStatus g st (mixedUnzoom target l)
          obtain ⟨old, live, eq⟩ := List.mem_map.mp member
          change (if old.id == fitted.id then fitted else old) = w at eq
          split at eq
          · subst w
            exact ⟨target, List.mem_of_find?_eq_some found,
              (fixWindowStatus_id ..).trans (mixedUnzoom_id target l),
              (fixWindowStatus_panes ..).trans (mixedUnzoom_panes target l)⟩
          · subst w
            exact ⟨old, live, rfl, rfl⟩
      · exact ⟨w, member, rfl, rfl⟩
    · exact ⟨w, member, rfl, rfl⟩
  · exact ⟨w, member, rfl, rfl⟩

theorem runFloating_unzoom_invariants {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "resize-pane") (z : has cmd 'Z' = true)
    (flags : (has cmd 'T' || has cmd 'M') = false)
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, w))
    (live : w ∈ st.windows) (data : w.floating = some l) (zoomed : w.zoom.isSome = true)
    (wf : WellFormed st) (before : FloatingOKState st)
    (zoomBefore : ZoomOKState (floatingTargetGiven g st cmd) st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState (floatingTargetGiven g st cmd) step.state := by
  simp [runFloatingUnchecked, floatTransition, name, target, data, flags, z, zoomed] at ran
  rw [← ran]
  apply (finishFloating_property (P := fun out => WellFormed out ∧ FloatingOKState out ∧
    ZoomOKState (floatingTargetGiven g st cmd) out))
  · exact ⟨wf, before, zoomBefore⟩
  · have hwin := mixedUnzoom_window_invariants (g := floatingTargetGiven g st cmd) (st := st) data (before w live) zoomed
    exact replaceMixed_invariants wf live before zoomBefore
      (fixWindowStatus_id _ _ _ |>.trans (mixedUnzoom_id w l))
      (fixWindowStatus_valid (mixedUnzoom_valid w l (wf.windowsValid w live)))
      (fixWindowStatus_panes _ _ _ |>.trans (mixedUnzoom_panes w l))
      (fixWindowStatus_layout _ _ _ |>.trans (mixedUnzoom_layout w l))
      ⟨fixWindowStatus_floatingOK hwin.1, fixWindowStatus_zoomOK hwin.2 (mixedUnzoom_zoom w l)⟩

end Tmuxspec.Server.Panes

