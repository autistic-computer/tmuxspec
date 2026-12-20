import Tmuxspec.Server.PanesFloatingKillBreakThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds
open Tmuxspec.Parse (bytes)

theorem mem_of_mem_dropWhile {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (h : x ∈ xs.dropWhile p) : x ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.dropWhile_cons] at h
    split at h
    · exact List.mem_cons_of_mem a (ih h)
    · exact h

theorem adjacentId_mem {ids : List Nat} {id : Nat} {forward : Bool}
    (hne : ids ≠ []) : adjacentId ids id forward ∈ ids := by
  unfold adjacentId
  let order := if forward then ids else ids.reverse
  have hordMem (x : Nat) : x ∈ order ↔ x ∈ ids := by
    dsimp only [order]
    cases forward <;> simp
  have hordNe : order ≠ [] := by
    intro h
    dsimp only [order] at h
    cases forward with
    | true => exact hne h
    | false => exact hne (List.reverse_eq_nil_iff.mp h)
  have hheadMem : order.headD id ∈ order := by
    cases ho : order with
    | nil => exact absurd ho hordNe
    | cons a as => simp [List.headD]
  have hsub : ∀ x ∈ (order.dropWhile (· != id)).drop 1, x ∈ order := fun x hx =>
    mem_of_mem_dropWhile (List.mem_of_mem_drop hx)
  change ((order.dropWhile (· != id)).drop 1).headD (order.headD id) ∈ ids
  cases hd : (order.dropWhile (· != id)).drop 1 with
  | nil => exact (hordMem _).mp hheadMem
  | cons a as => exact (hordMem a).mp (hsub a (by rw [hd]; simp))

theorem paneIn_of_mem_ids {w : Window} {id : Nat} (hmem : id ∈ w.panes.map Pane.id) :
    ∃ p, paneIn w id = some p ∧ p ∈ w.panes ∧ p.id = id := by
  unfold paneIn
  have hsome : (w.panes.find? (·.id == id)).isSome = true := by
    apply List.find?_isSome.mpr
    obtain ⟨p, hp, hpid⟩ := List.mem_map.mp hmem
    exact ⟨p, hp, beq_iff_eq.mpr hpid⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨p, hp, paneIn_mem hp, paneIn_id hp⟩

mutual
theorem extract_none_isSome (t : Floating.Tree) (id : Nat) (root : Bool)
    (hnode : ∀ k r f, t ≠ .pane k r f) (hmem : id ∈ t.owned) :
    (t.extract id none root).isSome = true := by
  cases t with
  | pane k r f => exact absurd rfl (hnode k r f)
  | node d r cs =>
    simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.owned_eq_leavesList_fst] at hmem
    have hch := extractChildren_none_isSome cs [] d id hmem
    obtain ⟨pair, hpair⟩ := Option.isSome_iff_exists.mp hch
    simp [Floating.Tree.extract, hpair]
theorem extractChildren_none_isSome (cs past : List Floating.Tree) (d : Dir) (id : Nat)
    (hmem : id ∈ (cs.map Floating.Tree.owned).flatten) :
    (Floating.Tree.extractChildren cs past d id none).isSome = true := by
  cases cs with
  | nil => simp at hmem
  | cons c rest =>
    simp only [List.map_cons, List.flatten_cons, List.mem_append] at hmem
    unfold Floating.Tree.extractChildren
    by_cases his : c.isPane id = true
    · simp [his]
    · simp only [his, Bool.false_eq_true, ite_false]
      cases hsub : c.extract id none false with
      | some edited => simp
      | none =>
        rcases hmem with hc | hrest
        · cases c with
          | pane k r f =>
            simp only [Floating.Tree.owned, Floating.Tree.leaves, List.map_cons, List.map_nil,
              List.mem_singleton] at hc
            subst hc
            simp [Floating.Tree.isPane] at his
          | node d2 r2 kids =>
            have hok := extract_none_isSome (.node d2 r2 kids) id false (fun _ _ _ h => by cases h) hc
            rw [hsub] at hok; cases hok
        · exact extractChildren_none_isSome rest (c :: past) d id hrest
end

theorem close_isSome {t : Floating.Tree} {id : Nat}
    (hlen : 1 < t.owned.length) (hmem : id ∈ t.owned) :
    (t.close id).isSome = true := by
  have hnode : ∀ k r f, t ≠ .pane k r f := by
    intro k r f heq; subst heq
    simp [Floating.Tree.owned, Floating.Tree.leaves] at hlen
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp (extract_none_isSome t id true hnode hmem)
  simp [Floating.Tree.close, hout]

theorem editFloat_tiled (t : Floating.Tree) (k : Nat) (f : Rect → Rect) :
    (t.editFloat k f).tiled = t.tiled := by
  have ht := Floating.Tree.tiles_editFloat t k f
  unfold Floating.Tree.tiled
  rw [ht]

theorem editFloat_isPane (t : Floating.Tree) (k id : Nat) (f : Rect → Rect) :
    (t.editFloat k f).isPane id = t.isPane id := by
  cases t with
  | pane a r fl =>
    simp only [Floating.Tree.editFloat]
    split <;> rfl
  | node d r cs => rfl

theorem editFloat_geometry_of_tiled (t : Floating.Tree) (k : Nat) (f : Rect → Rect)
    (ht : t.tiled = true) :
    (t.editFloat k f).geometry = t.geometry := by
  cases t with
  | pane a r fl =>
    cases fl with
    | true => simp [Floating.Tree.tiled, Floating.Tree.tiles] at ht
    | false => simp [Floating.Tree.editFloat]
  | node d r cs => rfl

theorem find_editFloats_tiled (cs : List Floating.Tree) (k : Nat) (f : Rect → Rect) :
    (Floating.Tree.editFloats cs k f).find? Floating.Tree.tiled =
      (cs.find? Floating.Tree.tiled).map (fun c => c.editFloat k f) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    simp only [Floating.Tree.editFloats, List.find?_cons, editFloat_tiled]
    cases c.tiled <;> simp [ih]

theorem foldl_editFloat_isFloat (entries : List (Nat × Rect × Bool)) (root : Floating.Tree)
    (id : Nat) :
    (entries.foldl (fun acc (k, r, fl) => if fl then acc.editFloat k (fun _ => r) else acc) root).isFloat id =
      root.isFloat id := by
  induction entries generalizing root with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨k, r, fl⟩
    simp only [List.foldl_cons]
    cases fl with
    | false => exact ih root
    | true =>
      refine (ih _).trans ?_
      simp only [ite_true]
      unfold Floating.Tree.isFloat
      rw [lookup_editFloat root k (fun _ => r) id]
      cases root.lookup id with
      | none => rfl
      | some p =>
        rcases p with ⟨rect, b⟩
        cases b <;> cases (id == k) <;> rfl

theorem foldl_editFloat_retileFits (minExtra : Nat → Nat) (shrinkExtra : Nat)
    (entries : List (Nat × Rect × Bool)) (root : Floating.Tree) (id : Nat) :
    (entries.foldl (fun acc (k, r, fl) => if fl then acc.editFloat k (fun _ => r) else acc) root).retileFits
        minExtra shrinkExtra id =
      root.retileFits minExtra shrinkExtra id := by
  induction entries generalizing root with
  | nil => rfl
  | cons e rest ih =>
    rcases e with ⟨k, r, fl⟩
    simp only [List.foldl_cons]
    cases fl with
    | false => exact ih root
    | true => exact (ih _).trans (Floating.Tree.retileFits_editFloat minExtra shrinkExtra root k id _)

theorem mixedUnzoom_retileFits (minExtra : Nat → Nat) (shrinkExtra : Nat)
    {w : Window} {l : Floating.Layout} (data : w.floating = some l) (id : Nat) :
    ((mixedUnzoom w l).floating.getD l).root.retileFits minExtra shrinkExtra id =
      l.root.retileFits minExtra shrinkExtra id := by
  unfold mixedUnzoom
  cases w.zoom.isSome with
  | false => simp [data]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Option.getD_some, Floating.Layout.fix]
    cases l.live with
    | none => rfl
    | some pair => exact foldl_editFloat_retileFits minExtra shrinkExtra pair.2.leaves l.root id

theorem mixedUnzoom_isFloat {w : Window} {l : Floating.Layout} (data : w.floating = some l)
    (id : Nat) :
    ((mixedUnzoom w l).floating.getD l).root.isFloat id = l.root.isFloat id := by
  unfold mixedUnzoom
  cases w.zoom.isSome with
  | false => simp [data]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Option.getD_some, Floating.Layout.fix]
    cases l.live with
    | none => rfl
    | some pair => exact foldl_editFloat_isFloat pair.2.leaves l.root id

theorem rotateId_map_perm (dir : RotateDir) {ids : List Nat} (nd : ids.Nodup) :
    (ids.map (Cell.rotateId dir ids)).Perm ids := by
  have hperm := rotateOrder_perm dir ids
  have hmap : ids.map (Cell.rotateId dir ids) = Cell.rotateOrder dir ids := by
    have hlen : ids.length = (Cell.rotateOrder dir ids).length := hperm.length_eq.symm
    have hgen : ∀ (as bs : List Nat),
        as.length = bs.length → (∀ a ∈ as, a ∈ ids) →
        (∀ p ∈ as.zip bs, p ∈ ids.zip (Cell.rotateOrder dir ids)) →
        as.map (Cell.rotateId dir ids) = bs := by
      intro as bs hlab hsub hzip
      induction as generalizing bs with
      | nil => cases bs with | nil => rfl | cons _ _ => simp at hlab
      | cons a atail ih =>
        cases bs with
        | nil => simp at hlab
        | cons b btail =>
          simp only [List.length_cons, Nat.succ.injEq] at hlab
          simp only [List.map_cons]
          have hab : (a, b) ∈ ids.zip (Cell.rotateOrder dir ids) := hzip (a, b) (by simp)
          have hrot : Cell.rotateId dir ids a = b := lookupId_pair nd hab
          rw [hrot, ih btail hlab (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
            (fun p hp => hzip p (List.mem_cons_of_mem _ hp))]
    exact hgen ids (Cell.rotateOrder dir ids) hlen (fun _ h => h) (fun _ h => h)
  rw [hmap]
  exact hperm

theorem swapId_map_eq_replace {a b : Nat} {ids : List Nat} (hnot : b ∉ ids) :
    ids.map (fun i => if i == a then b else i) = ids.map (Cell.swapId a b) := by
  apply List.map_congr_left
  intro x hx
  have hne : x ≠ b := fun heq => hnot (heq ▸ hx)
  by_cases ha : x = a
  · simp [ha, Cell.swapId]
  · simp [beq_eq_false_iff_ne.mpr ha, Cell.swapId, ha, hne]

theorem nodup_map_of_injective {α β : Type} {f : α → β} {xs : List α}
    (hinj : Function.Injective f) (hnd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2⟩
    intro hm
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hm
    exact hnd.1 (hinj hfb ▸ hb)

theorem unzoom_plain_invariants {g : Given} {st : State} {w : Window}
    (wf : WellFormed st) (live : w ∈ st.windows)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    let out := replaceWindow st (unzoom w)
    WellFormed out ∧ FloatingOKState out ∧ ZoomOKState g out ∧ AllTiled out := by
  have hpres := replace_metadata_of_mem (w := unzoom w) wf live rfl { wf.windowsValid w live with } rfl rfl
  refine ⟨hpres.wf wf, ?_, ?_, hpres.geometry.allTiled beforeTiled⟩
  · intro u hu
    obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
    change (if old.id == (unzoom w).id then unzoom w else old) = u at eq
    split at eq
    · subst eq
      exact (beforeFl w live).sameData rfl rfl
    · exact eq ▸ beforeFl old oldMem
  · intro u hu
    obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
    change (if old.id == (unzoom w).id then unzoom w else old) = u at eq
    split at eq
    · subst eq
      intro cache hit
      simp [unzoom] at hit
    · exact eq ▸ zoomOK_options_frame rfl rfl (beforeZoom old oldMem)

theorem swapUnzoom_invariants {g h : Given} {st : State} {w : Window}
    (wf : WellFormed st) (live : w ∈ st.windows)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    let next := replaceWindow st (swapUnzoom w (floatLayoutOf h st w))
    WellFormed next ∧ FloatingOKState next ∧ ZoomOKState g next ∧ AllTiled next := by
  cases data : w.floating with
  | none =>
    simpa only [swapUnzoom, data, Option.isSome_none, Bool.false_eq_true, ite_false] using
      unzoom_plain_invariants wf live beforeFl beforeZoom beforeTiled
  | some l =>
    simp only [swapUnzoom, data, Option.isSome_some, ite_true, floatLayoutOf, Option.getD_some]
    have inv := mixedUnzoom_state_invariants_any wf live data beforeFl beforeZoom
    have frame := replace_metadata_of_mem wf live (mixedUnzoom_id w l)
      (mixedUnzoom_valid w l (wf.windowsValid w live))
      (congrArg (List.map Pane.id) (mixedUnzoom_panes w l))
      (congrArg Layout.root (mixedUnzoom_layout w l)).symm
    exact ⟨inv.1, inv.2.1, inv.2.2, frame.geometry.allTiled beforeTiled⟩

def sameSwapResult (st : State) (src : Window) (a b : Pane) (detached : Bool) : State × Window :=
  let before := { src.layout with paneOrder := some src.layout.paneIds }
  let after := match before.exec (.swap a.id b.id) with | .done l => l | _ => before
  let swapped := withSwappedLayout src after a b
  let (st, swapped, _) :=
    if !(swapDetachedFor src detached) || swapped.focus.active == a.id then
      let (st, w) := activate st swapped b.id
      (st, w, if w.focus.active == src.focus.active then [] else ["window-pane-changed"])
    else (st, swapped, [])
  let (st, swapped, _) :=
    if swapDetachedFor src detached && swapped.focus.active == b.id then
      let (st, w) := activate st swapped a.id
      (st, w, ["window-pane-changed"])
    else (st, swapped, [])
  (st, swapped)

theorem sameSwap_props (st : State) (src : Window) (a b : Pane) (detached : Bool)
    (hne : a.id ≠ b.id) :
    let before := { src.layout with paneOrder := some src.layout.paneIds }
    let res := sameSwapResult st src a b detached
    (applySwap st src src a b detached).state = replaceWindow res.1 res.2 ∧
      res.1.windows = st.windows ∧ res.1.options = st.options ∧
      res.2.id = src.id ∧ res.2.layout = (match before.exec (.swap a.id b.id) with | .done l => l | _ => before) := by
  have hbfAB : (a.id == b.id) = false := beq_eq_false_iff_ne.mpr hne
  dsimp only
  cases hEx : ({ src.layout with paneOrder := some src.layout.paneIds } : Layout).exec (.swap a.id b.id) with
  | done after =>
    let swapped := withSwappedLayout src after a b
    let t1 : State × Window × List String :=
      if !(swapDetachedFor src detached) || swapped.focus.active == a.id then
        let p := activate st swapped b.id
        (p.1, p.2, if p.2.focus.active == src.focus.active then [] else ["window-pane-changed"])
      else (st, swapped, [])
    have ht1 : t1.1.windows = st.windows ∧ t1.1.options = st.options ∧
        t1.2.1.id = src.id ∧ t1.2.1.layout = after := by
      dsimp only [t1]
      split
      · exact ⟨activate_windows .., activate_options .., activate_id .., activate_layout ..⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    have hresEq : sameSwapResult st src a b detached =
        if swapDetachedFor src detached && t1.2.1.focus.active == b.id then
          (activate t1.1 t1.2.1 a.id)
        else (t1.1, t1.2.1) := by
      unfold sameSwapResult
      simp only [hEx, t1, swapped]
      by_cases h1 : (!(swapDetachedFor src detached) || (withSwappedLayout src after a b).focus.active == a.id) = true
      · simp only [h1, ite_true]
        by_cases h2 : (swapDetachedFor src detached && (activate st (withSwappedLayout src after a b) b.id).2.focus.active == b.id) = true
        · simp only [h2, ite_true]
        · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ite_false]
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ite_false]
        by_cases h2 : (swapDetachedFor src detached && (withSwappedLayout src after a b).focus.active == b.id) = true
        · simp only [h2, ite_true]
        · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold applySwap sameSwapResult
      simp only [hbfAB, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, success, hEx]
    · rw [hresEq]
      split
      · exact (activate_windows ..).trans ht1.1
      · exact ht1.1
    · rw [hresEq]
      split
      · exact (activate_options ..).trans ht1.2.1
      · exact ht1.2.1
    · rw [hresEq]
      split
      · exact (activate_id ..).trans ht1.2.2.1
      · exact ht1.2.2.1
    · rw [hresEq]
      split
      · exact (activate_layout ..).trans ht1.2.2.2
      · exact ht1.2.2.2
  | noop | undefined =>
    let after := { src.layout with paneOrder := some src.layout.paneIds }
    let swapped := withSwappedLayout src after a b
    let t1 : State × Window × List String :=
      if !(swapDetachedFor src detached) || swapped.focus.active == a.id then
        let p := activate st swapped b.id
        (p.1, p.2, if p.2.focus.active == src.focus.active then [] else ["window-pane-changed"])
      else (st, swapped, [])
    have ht1 : t1.1.windows = st.windows ∧ t1.1.options = st.options ∧
        t1.2.1.id = src.id ∧ t1.2.1.layout = after := by
      dsimp only [t1]
      split
      · exact ⟨activate_windows .., activate_options .., activate_id .., activate_layout ..⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    have hresEq : sameSwapResult st src a b detached =
        if swapDetachedFor src detached && t1.2.1.focus.active == b.id then
          (activate t1.1 t1.2.1 a.id)
        else (t1.1, t1.2.1) := by
      unfold sameSwapResult
      simp only [hEx, t1, swapped, after]
      by_cases h1 : (!(swapDetachedFor src detached) || (withSwappedLayout src { src.layout with paneOrder := some src.layout.paneIds } a b).focus.active == a.id) = true
      · simp only [h1, ite_true]
        by_cases h2 : (swapDetachedFor src detached && (activate st (withSwappedLayout src { src.layout with paneOrder := some src.layout.paneIds } a b) b.id).2.focus.active == b.id) = true
        · simp only [h2, ite_true]
        · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ite_false]
      · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ite_false]
        by_cases h2 : (swapDetachedFor src detached && (withSwappedLayout src { src.layout with paneOrder := some src.layout.paneIds } a b).focus.active == b.id) = true
        · simp only [h2, ite_true]
        · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold applySwap sameSwapResult
      simp only [hbfAB, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, success, hEx]
    · rw [hresEq]
      split
      · exact (activate_windows ..).trans ht1.1
      · exact ht1.1
    · rw [hresEq]
      split
      · exact (activate_options ..).trans ht1.2.1
      · exact ht1.2.1
    · rw [hresEq]
      split
      · exact (activate_id ..).trans ht1.2.2.1
      · exact ht1.2.2.1
    · rw [hresEq]
      split
      · exact (activate_layout ..).trans ht1.2.2.2
      · exact ht1.2.2.2

theorem applySwap_spec {g : Given} {st : State} {src dst : Window} {a b : Pane}
    {detached : Bool}
    (wf : WellFormed st) (hs : src ∈ st.windows) (ht : dst ∈ st.windows)
    (pa : a ∈ src.panes) (pb : b ∈ dst.panes)
    (unmarked : src.id ≠ dst.id → ∀ m, st.marked = some m → m.pane ≠ a.id ∧ m.pane ≠ b.id)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    let out := (applySwap st src dst a b detached).state
    WellFormed out ∧ AllTiled out ∧
      (∀ u ∈ out.windows, u.id ≠ src.id → u.id ≠ dst.id →
        u ∈ st.windows ∧ FloatingOK u ∧ ZoomOK g out u ∧ WF u.layout.root) ∧
      (∃ wd, windowById out dst.id = some wd ∧ wd ∈ out.windows ∧
        (wd.panes.map Pane.id).Perm ((dst.panes.map Pane.id).map (Cell.swapId a.id b.id))) ∧
      (∃ ws, windowById out src.id = some ws ∧ ws ∈ out.windows ∧
        (ws.panes.map Pane.id).Perm ((src.panes.map Pane.id).map (Cell.swapId a.id b.id))) := by
  have heff := applySwap_effect wf hs ht pa pb detached
  have hwfOut := heff.2.2
  have htiledOut : AllTiled (applySwap st src dst a b detached).state :=
    heff.1.allTiled beforeTiled
  refine ⟨hwfOut, htiledOut, ?_, ?_, ?_⟩
  · by_cases hab : a.id = b.id
    · have hstEq : (applySwap st src dst a b detached).state = st := by
        simp [applySwap, hab, success]
      rw [hstEq]
      exact fun u hu _ _ => ⟨hu, beforeFl u hu, beforeZoom u hu, beforeTiled u hu⟩
    · have hbfAB : (a.id == b.id) = false := beq_eq_false_iff_ne.mpr hab
      by_cases hsd : src.id = dst.id
      · have heq := same_of_mem_nodup_map wf.windowIds hs ht hsd
        subst dst
        obtain ⟨hstate, hwin, hopt, hwid, _⟩ := sameSwap_props st src a b detached hab
        intro u hu hns _
        rw [hstate] at hu ⊢
        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
        rw [hwin] at oldMem
        change (if old.id == (sameSwapResult st src a b detached).2.id then (sameSwapResult st src a b detached).2 else old) = u at eq
        split at eq
        · subst eq; exact absurd hwid hns
        · subst eq
          exact ⟨oldMem, beforeFl old oldMem,
            zoomOK_options_frame rfl hopt.symm (beforeZoom old oldMem), beforeTiled old oldMem⟩
      · have hbfSD : (src.id == dst.id) = false := beq_eq_false_iff_ne.mpr hsd
        let left0 := exchangeLayoutPane src a b
        let right0 := exchangeLayoutPane dst b a
        let pairL := if !(swapDetachedFor left0 detached) || left0.focus.active == a.id then activate st left0 b.id else (st, left0)
        let pairR := if !(swapDetachedFor right0 detached) || right0.focus.active == b.id then activate pairL.1 right0 a.id else (pairL.1, right0)
        let leftFin := { pairL.2 with focus := { pairL.2.focus with last := pairL.2.focus.last.erase a.id } }
        let rightFin := { pairR.2 with focus := { pairR.2.focus with last := pairR.2.focus.last.erase b.id } }
        let base := { displacePaneMark pairR.1 a.id b.id with
          options := Options.reparentPane (Options.reparentPane pairR.1.options a.id dst.id) b.id src.id }
        have hstSwap : (applySwap st src dst a b detached).state = replaceWindow (replaceWindow base leftFin) rightFin := by
          unfold applySwap
          simp only [hbfAB, Bool.false_eq_true, ite_false, hbfSD, success]
          dsimp only [base, leftFin, rightFin, pairL, pairR, left0, right0]
        have hrightId : rightFin.id = dst.id := by
          dsimp only [rightFin, pairR]; split <;> simp [activate_id, right0, exchangeLayoutPane, withPaneOrder]
        have hleftId : leftFin.id = src.id := by
          dsimp only [leftFin, pairL]; split <;> simp [activate_id, left0, exchangeLayoutPane, withPaneOrder]
        have hpairWin : pairR.1.windows = st.windows := by
          have h1 : pairL.1.windows = st.windows := by dsimp only [pairL]; split <;> simp [activate_windows]
          dsimp only [pairR]; split <;> simp [activate_windows, h1]
        have hpairOpt : pairR.1.options = st.options := by
          have h1 : pairL.1.options = st.options := by dsimp only [pairL]; split <;> simp [activate_options]
          dsimp only [pairR]; split <;> simp [activate_options, h1]
        rw [hstSwap]
        intro u hu hns hnd
        obtain ⟨x, hx, eqR⟩ := List.mem_map.mp hu
        change (if x.id == rightFin.id then rightFin else x) = u at eqR
        split at eqR
        · subst eqR; exact absurd hrightId hnd
        · subst eqR
          obtain ⟨orig, origMem, eqL⟩ := List.mem_map.mp hx
          change (if orig.id == leftFin.id then leftFin else orig) = x at eqL
          split at eqL
          · subst eqL; exact absurd hleftId hns
          · subst eqL
            have horigMem : orig ∈ st.windows := hpairWin ▸ origMem
            have hps : Formats.paneStatus (zoomContext g) (replaceWindow (replaceWindow base leftFin) rightFin) orig =
                Formats.paneStatus (zoomContext g) st orig := by
              have h1 : Formats.paneStatus (zoomContext g) (replaceWindow (replaceWindow base leftFin) rightFin) orig =
                  Formats.paneStatus (zoomContext g)
                    { st with options := Options.reparentPane (Options.reparentPane st.options a.id dst.id) b.id src.id } orig := by
                apply paneStatus_windowTree_eq <;> simp [replaceWindow, base, hpairOpt]
              exact h1.trans ((paneStatus_reparentPane (zoomContext g)
                { st with options := Options.reparentPane st.options a.id dst.id } orig b.id src.id).trans
                (paneStatus_reparentPane (zoomContext g) st orig a.id dst.id))
            exact ⟨horigMem, beforeFl orig horigMem, zoomOK_paneStatus_frame hps.symm (beforeZoom orig horigMem),
              beforeTiled orig horigMem⟩
  · by_cases hab : a.id = b.id
    · have hstEq : (applySwap st src dst a b detached).state = st := by
        simp [applySwap, hab, success]
      rw [hstEq]
      have hmapId : (dst.panes.map Pane.id).map (Cell.swapId a.id b.id) = dst.panes.map Pane.id := by
        conv => rhs; rw [← List.map_id (l := dst.panes.map Pane.id)]
        apply List.map_congr_left
        intro x _
        by_cases hx : x = b.id <;> simp [Cell.swapId, hab, hx]
      rw [hmapId]
      exact ⟨dst, windowById_of_mem wf ht, ht, .refl _⟩
    · have hbfAB : (a.id == b.id) = false := beq_eq_false_iff_ne.mpr hab
      by_cases hsd : src.id = dst.id
      · have heq := same_of_mem_nodup_map wf.windowIds hs ht hsd
        subst dst
        obtain ⟨hstate, hwin, _, hwid, hwlay⟩ := sameSwap_props st src a b detached hab
        let wd := (sameSwapResult st src a b detached).2
        have hmemW : wd ∈ (applySwap st src src a b detached).state.windows := by
          rw [hstate]
          exact List.mem_map.mpr ⟨src, hwin.symm ▸ hs, by simp [wd, hwid]⟩
        have hwd : windowById (applySwap st src src a b detached).state src.id = some wd := by
          rw [← hwid]; exact windowById_of_mem hwfOut hmemW
        have hwdIds : (wd.panes.map Pane.id).Perm (src.panes.map Pane.id) := by
          have hv := hwfOut.windowsValid wd hmemW
          have hsrcV := wf.windowsValid src hs
          rw [hv.paneOrder]
          have h2 := hv.paneCells
          rw [congrArg Layout.root hwlay] at h2
          have haRoot : a.id ∈ src.layout.root.paneIds :=
            hsrcV.paneCells.mem_iff.mp (hsrcV.paneOrder ▸ List.mem_map_of_mem pa)
          have hbRoot : b.id ∈ src.layout.root.paneIds :=
            hsrcV.paneCells.mem_iff.mp (hsrcV.paneOrder ▸ List.mem_map_of_mem pb)
          have hstepIds : (match ({ src.layout with paneOrder := some src.layout.paneIds } : Layout).exec (.swap a.id b.id) with
              | .done l => l | _ => { src.layout with paneOrder := some src.layout.paneIds }).root.paneIds =
              src.layout.root.paneIds.map (Cell.swapId a.id b.id) := by
            have haP : a.id ∈ ({ src.layout with paneOrder := some src.layout.paneIds } : Layout).paneIds := by
              change a.id ∈ src.layout.paneIds
              rw [← hsrcV.paneOrder]; exact List.mem_map_of_mem pa
            have hbP : b.id ∈ ({ src.layout with paneOrder := some src.layout.paneIds } : Layout).paneIds := by
              change b.id ∈ src.layout.paneIds
              rw [← hsrcV.paneOrder]; exact List.mem_map_of_mem pb
            simp [Layout.exec, Cell.swapPanes, ids_mapPaneIds, haP, hbP]
          rw [hstepIds] at h2
          rw [hsrcV.paneOrder]
          exact h2.trans ((swapId_perm a.id b.id
            (hsrcV.paneCells.nodup_iff.mp (hsrcV.paneOrder ▸ windowPaneIds_unique wf hs))
            haRoot hbRoot).trans hsrcV.paneCells.symm)
        exact ⟨wd, hwd, hmemW, hwdIds.trans (swapId_perm a.id b.id (windowPaneIds_unique wf hs)
          (List.mem_map_of_mem pa) (List.mem_map_of_mem pb)).symm⟩
      · have hbfSD : (src.id == dst.id) = false := beq_eq_false_iff_ne.mpr hsd
        have haNotDst : a.id ∉ dst.panes.map Pane.id := fun h =>
          hsd (congrArg Window.id (paneWindow_unique wf hs ht (List.mem_map_of_mem pa) h))
        let renameR := fun i => if i == b.id then a.id else i
        let left0 := exchangeLayoutPane src a b
        let right0 := exchangeLayoutPane dst b a
        let pairL := if !(swapDetachedFor left0 detached) || left0.focus.active == a.id then activate st left0 b.id else (st, left0)
        let pairR := if !(swapDetachedFor right0 detached) || right0.focus.active == b.id then activate pairL.1 right0 a.id else (pairL.1, right0)
        let leftFin := { pairL.2 with focus := { pairL.2.focus with last := pairL.2.focus.last.erase a.id } }
        let rightFin := { pairR.2 with focus := { pairR.2.focus with last := pairR.2.focus.last.erase b.id } }
        let base := { displacePaneMark pairR.1 a.id b.id with
          options := Options.reparentPane (Options.reparentPane pairR.1.options a.id dst.id) b.id src.id }
        have hstSwap : (applySwap st src dst a b detached).state = replaceWindow (replaceWindow base leftFin) rightFin := by
          unfold applySwap
          simp only [hbfAB, Bool.false_eq_true, ite_false, hbfSD, success]
          dsimp only [base, leftFin, rightFin, pairL, pairR, left0, right0]
        have hrId : rightFin.id = dst.id := by dsimp only [rightFin, pairR]; split <;> simp [activate_id, right0, exchangeLayoutPane, withPaneOrder]
        have hlId : leftFin.id = src.id := by dsimp only [leftFin, pairL]; split <;> simp [activate_id, left0, exchangeLayoutPane, withPaneOrder]
        have hdstInP : dst ∈ base.windows := by
          have h1 : pairL.1.windows = st.windows := by dsimp only [pairL]; split <;> simp [activate_windows]
          have h2 : pairR.1.windows = pairL.1.windows := by dsimp only [pairR]; split <;> simp [activate_windows]
          simpa [base, displacePaneMark, h2, h1] using ht
        have hrm : rightFin ∈ (applySwap st src dst a b detached).state.windows := by
          rw [hstSwap]
          exact List.mem_map.mpr ⟨dst, List.mem_map.mpr ⟨dst, hdstInP, by simp [hlId, beq_eq_false_iff_ne.mpr (Ne.symm hsd)]⟩, by simp [hrId]⟩
        have hrf : windowById (applySwap st src dst a b detached).state dst.id = some rightFin := by
          rw [← hrId]; exact windowById_of_mem hwfOut hrm
        have hrIds : rightFin.panes.map Pane.id = (dst.panes.map Pane.id).map renameR := by
          have hv := hwfOut.windowsValid rightFin hrm
          rw [hv.paneOrder]
          have hpo : rightFin.layout.paneIds = dst.layout.paneIds.map renameR := by
            dsimp only [rightFin, pairR]
            split <;> simp [activate_layout, right0, exchangeLayoutPane, withPaneOrder, Layout.paneIds, renameR]
          rw [hpo, (wf.windowsValid dst ht).paneOrder]
        refine ⟨rightFin, hrf, hrm, ?_⟩
        rw [hrIds, swapId_map_eq_replace haNotDst]
        have hcomm : (dst.panes.map Pane.id).map (Cell.swapId b.id a.id) =
            (dst.panes.map Pane.id).map (Cell.swapId a.id b.id) := by
          apply List.map_congr_left
          intro x _
          unfold Cell.swapId
          by_cases hx1 : x = a.id <;> by_cases hx2 : x = b.id <;> simp_all
        rw [hcomm]
  · by_cases hab : a.id = b.id
    · have hstEq : (applySwap st src dst a b detached).state = st := by
        simp [applySwap, hab, success]
      rw [hstEq]
      have hmapId : (src.panes.map Pane.id).map (Cell.swapId a.id b.id) = src.panes.map Pane.id := by
        conv => rhs; rw [← List.map_id (l := src.panes.map Pane.id)]
        apply List.map_congr_left
        intro x _
        by_cases hx : x = b.id <;> simp [Cell.swapId, hab, hx]
      rw [hmapId]
      exact ⟨src, windowById_of_mem wf hs, hs, .refl _⟩
    · have hbfAB : (a.id == b.id) = false := beq_eq_false_iff_ne.mpr hab
      by_cases hsd : src.id = dst.id
      · have heq := same_of_mem_nodup_map wf.windowIds hs ht hsd
        subst dst
        obtain ⟨hstate, hwin, _, hwid, hwlay⟩ := sameSwap_props st src a b detached hab
        let ws := (sameSwapResult st src a b detached).2
        have hmemW : ws ∈ (applySwap st src src a b detached).state.windows := by
          rw [hstate]
          exact List.mem_map.mpr ⟨src, hwin.symm ▸ hs, by simp [ws, hwid]⟩
        have hws : windowById (applySwap st src src a b detached).state src.id = some ws := by
          rw [← hwid]; exact windowById_of_mem hwfOut hmemW
        have hwsIds : (ws.panes.map Pane.id).Perm (src.panes.map Pane.id) := by
          have hv := hwfOut.windowsValid ws hmemW
          have hsrcV := wf.windowsValid src hs
          rw [hv.paneOrder]
          have h2 := hv.paneCells
          rw [congrArg Layout.root hwlay] at h2
          have haRoot : a.id ∈ src.layout.root.paneIds :=
            hsrcV.paneCells.mem_iff.mp (hsrcV.paneOrder ▸ List.mem_map_of_mem pa)
          have hbRoot : b.id ∈ src.layout.root.paneIds :=
            hsrcV.paneCells.mem_iff.mp (hsrcV.paneOrder ▸ List.mem_map_of_mem pb)
          have hstepIds : (match ({ src.layout with paneOrder := some src.layout.paneIds } : Layout).exec (.swap a.id b.id) with
              | .done l => l | _ => { src.layout with paneOrder := some src.layout.paneIds }).root.paneIds =
              src.layout.root.paneIds.map (Cell.swapId a.id b.id) := by
            have haP : a.id ∈ ({ src.layout with paneOrder := some src.layout.paneIds } : Layout).paneIds := by
              change a.id ∈ src.layout.paneIds
              rw [← hsrcV.paneOrder]; exact List.mem_map_of_mem pa
            have hbP : b.id ∈ ({ src.layout with paneOrder := some src.layout.paneIds } : Layout).paneIds := by
              change b.id ∈ src.layout.paneIds
              rw [← hsrcV.paneOrder]; exact List.mem_map_of_mem pb
            simp [Layout.exec, Cell.swapPanes, ids_mapPaneIds, haP, hbP]
          rw [hstepIds] at h2
          rw [hsrcV.paneOrder]
          exact h2.trans ((swapId_perm a.id b.id
            (hsrcV.paneCells.nodup_iff.mp (hsrcV.paneOrder ▸ windowPaneIds_unique wf hs))
            haRoot hbRoot).trans hsrcV.paneCells.symm)
        exact ⟨ws, hws, hmemW, hwsIds.trans (swapId_perm a.id b.id (windowPaneIds_unique wf hs)
          (List.mem_map_of_mem pa) (List.mem_map_of_mem pb)).symm⟩
      · have hbfSD : (src.id == dst.id) = false := beq_eq_false_iff_ne.mpr hsd
        have hbNotSrc : b.id ∉ src.panes.map Pane.id := fun h =>
          hsd (congrArg Window.id (paneWindow_unique wf hs ht h (List.mem_map_of_mem pb)))
        let renameL := fun i => if i == a.id then b.id else i
        let left0 := exchangeLayoutPane src a b
        let right0 := exchangeLayoutPane dst b a
        let pairL := if !(swapDetachedFor left0 detached) || left0.focus.active == a.id then activate st left0 b.id else (st, left0)
        let pairR := if !(swapDetachedFor right0 detached) || right0.focus.active == b.id then activate pairL.1 right0 a.id else (pairL.1, right0)
        let leftFin := { pairL.2 with focus := { pairL.2.focus with last := pairL.2.focus.last.erase a.id } }
        let rightFin := { pairR.2 with focus := { pairR.2.focus with last := pairR.2.focus.last.erase b.id } }
        let base := { displacePaneMark pairR.1 a.id b.id with
          options := Options.reparentPane (Options.reparentPane pairR.1.options a.id dst.id) b.id src.id }
        have hstSwap : (applySwap st src dst a b detached).state = replaceWindow (replaceWindow base leftFin) rightFin := by
          unfold applySwap
          simp only [hbfAB, Bool.false_eq_true, ite_false, hbfSD, success]
          dsimp only [base, leftFin, rightFin, pairL, pairR, left0, right0]
        have hlId : leftFin.id = src.id := by dsimp only [leftFin, pairL]; split <;> simp [activate_id, left0, exchangeLayoutPane, withPaneOrder]
        have hrId : rightFin.id = dst.id := by dsimp only [rightFin, pairR]; split <;> simp [activate_id, right0, exchangeLayoutPane, withPaneOrder]
        have hsrcInP : src ∈ base.windows := by
          have h1 : pairL.1.windows = st.windows := by dsimp only [pairL]; split <;> simp [activate_windows]
          have h2 : pairR.1.windows = pairL.1.windows := by dsimp only [pairR]; split <;> simp [activate_windows]
          simpa [base, displacePaneMark, h2, h1] using hs
        have hlm : leftFin ∈ (applySwap st src dst a b detached).state.windows := by
          rw [hstSwap]
          have hl1 : leftFin ∈ (replaceWindow base leftFin).windows :=
            List.mem_map.mpr ⟨src, hsrcInP, by simp [hlId]⟩
          exact List.mem_map.mpr ⟨leftFin, hl1, by simp [hlId, hrId, beq_eq_false_iff_ne.mpr hsd]⟩
        have hlf : windowById (applySwap st src dst a b detached).state src.id = some leftFin := by
          rw [← hlId]; exact windowById_of_mem hwfOut hlm
        have hlIds : leftFin.panes.map Pane.id = (src.panes.map Pane.id).map renameL := by
          have hv := hwfOut.windowsValid leftFin hlm
          rw [hv.paneOrder]
          have hpo : leftFin.layout.paneIds = src.layout.paneIds.map renameL := by
            dsimp only [leftFin, pairL]
            split <;> simp [activate_layout, left0, exchangeLayoutPane, withPaneOrder, Layout.paneIds, renameL]
          rw [hpo, (wf.windowsValid src hs).paneOrder]
        refine ⟨leftFin, hlf, hlm, ?_⟩
        rw [hlIds, swapId_map_eq_replace hbNotSrc]

theorem swapFloatTree_floatingOK {g : Given} {st : State} {old w : Window}
    {data : Floating.Layout} {overZoom : List Nat} {rename : Nat → Nat} {status : Int}
    (hinj : Function.Injective rename)
    (hcompat : ∀ l, old.floating = some l → l = data)
    (hcompatNone : old.floating = none → data.live = none)
    (hflOld : FloatingOK { old with floating := some data })
    (hids : (w.panes.map Pane.id).Perm ((old.panes.map Pane.id).map rename)) :
    let plain := (mixedUnzoom old data).floating.getD { data with live := none }
    let swapped := (swapFloatTree { plain with live := none, overZoom } rename).fixStatus status
    FloatingOK (unzoom (floatWindowWith w swapped)) := by
  have hplainInv :
      let plain := (mixedUnzoom old data).floating.getD { data with live := none }
      plain.root.owned.Perm (old.panes.map Pane.id) ∧
        plain.root.owned.Nodup ∧
        plain.zOrder.Perm (old.panes.map Pane.id) ∧
        plain.root.Bounded ∧
        (∀ c, plain.root.tiles = some c → WF c) ∧
        plain.root.geometryFits = true ∧
        1 ≤ plain.width ∧ 1 ≤ plain.height := by
    have hflMu := mixedUnzoom_window_invariants_any (g := g) (st := st) (w := { old with floating := some data }) (l := data) rfl hflOld
    cases hzm : old.zoom.isSome with
    | false =>
      have hown : data.root.owned.Perm (old.panes.map Pane.id) := by
        rw [Floating.Tree.owned_eq_classes]; exact hflOld.members data rfl
      have hnd : data.root.owned.Nodup := by
        rw [Floating.Tree.owned_eq_classes]; exact hflOld.unique data rfl
      cases hof : old.floating with
      | none =>
        simpa [mixedUnzoom, hzm, hof] using
          ⟨hown, hnd, hflOld.stack data rfl, hflOld.geometry data rfl,
            hflOld.tiled data rfl, hflOld.fits data rfl, hflOld.dimensions data rfl⟩
      | some l =>
        have hld : l = data := hcompat l hof
        subst hld
        simpa [mixedUnzoom, hzm, hof] using
          ⟨hown, hnd, hflOld.stack l rfl, hflOld.geometry l rfl,
            hflOld.tiled l rfl, hflOld.fits l rfl, hflOld.dimensions l rfl⟩
    | true =>
      let p := (mixedUnzoom old data).floating.getD { data with live := none }
      have hp : (mixedUnzoom old data).floating = some p := by
        dsimp only [p]
        unfold mixedUnzoom
        simp only [hzm, Bool.not_true, Bool.false_eq_true, ite_false, Option.getD_some]
      have hflEq : (mixedUnzoom { old with floating := some data } data).floating =
          (mixedUnzoom old data).floating := by
        cases hof : old.floating with
        | some l =>
          have hld : l = data := hcompat l hof
          subst hld
          have holdEq : { old with floating := some l } = old := by
            cases old with | mk _ _ _ _ _ _ fl _ => simp at hof; subst hof; rfl
          rw [holdEq]
        | none =>
          have hliveNone : data.live = none := hcompatNone hof
          have hmt : mixedZoomTarget { old with floating := some data } = mixedZoomTarget old := by
            simp [mixedZoomTarget, hof, hliveNone]
          unfold mixedUnzoom
          simp only [hzm, Bool.not_true, Bool.false_eq_true, ite_false, hmt]
      have hp' : (mixedUnzoom { old with floating := some data } data).floating = some p :=
        hflEq.trans hp
      have hown : p.root.owned.Perm (old.panes.map Pane.id) := by
        rw [Floating.Tree.owned_eq_classes]
        simpa [mixedUnzoom, hzm] using hflMu.1.members p hp'
      have hnd : p.root.owned.Nodup := by
        rw [Floating.Tree.owned_eq_classes]; exact hflMu.1.unique p hp'
      have hst : p.zOrder.Perm (old.panes.map Pane.id) := by
        simpa [mixedUnzoom, hzm] using hflMu.1.stack p hp'
      simpa [hp] using
        ⟨hown, hnd, hst, hflMu.1.geometry p hp', hflMu.1.tiled p hp',
          hflMu.1.fits p hp', hflMu.1.dimensions p hp'⟩
  dsimp only
  let plain := (mixedUnzoom old data).floating.getD { data with live := none }
  let swapped := (swapFloatTree { plain with live := none, overZoom } rename).fixStatus status
  have hpos : plain.root.TiledPos := Floating.Tree.wf_tiles_pos plain.root hplainInv.2.2.2.2.1
  have hownMap : (plain.root.mapIds rename).owned.Perm (w.panes.map Pane.id) := by
    rw [Floating.Tree.mapIds_owned]
    exact (hplainInv.1.map rename).trans hids.symm
  have hndMap : (plain.root.mapIds rename).owned.Nodup := by
    rw [Floating.Tree.mapIds_owned]
    exact nodup_map_of_injective hinj hplainInv.2.1
  have hstMap : (plain.zOrder.map rename).Perm (w.panes.map Pane.id) :=
    (hplainInv.2.2.1.map rename).trans hids.symm
  have hbdMap : (plain.root.mapIds rename).Bounded :=
    Floating.Tree.mapIds_bounded plain.root rename hplainInv.2.2.2.1
  have hfitsMap : (plain.root.mapIds rename).geometryFits = true := by
    rw [Floating.Tree.mapIds_geometryFits]; exact hplainInv.2.2.2.2.2.1
  have hposMap : (plain.root.mapIds rename).TiledPos :=
    Floating.Tree.mapIds_tiledPos plain.root rename hpos
  constructor <;> intro stored hst <;>
    simp only [unzoom, floatWindowWith, Option.some.injEq] at hst <;> subst stored
  · rw [← Floating.Tree.owned_eq_classes]; exact hownMap
  · rw [← Floating.Tree.owned_eq_classes]; exact hndMap
  · exact hstMap
  · exact hbdMap
  · intro tree hlv; simp [swapped, Floating.Layout.fixStatus, swapFloatTree] at hlv
  · intro c hc; exact (plain.root.mapIds rename).geometryFits_wf hfitsMap hposMap c hc
  · exact hfitsMap
  · exact hplainInv.2.2.2.2.2.2

theorem swapMixed_window_update {g h : Given} {acc : State} {old w : Window}
    {data : Floating.Layout} {overZoom : List Nat} {rename : Nat → Nat} {cmd : Command}
    {keep : Nat → Prop} {status : Int}
    (hg : zoomContext h = zoomContext g)
    (hinj : Function.Injective rename)
    (hcompat : ∀ l, old.floating = some l → l = data)
    (hcompatNone : old.floating = none → data.live = none)
    (hwf : WellFormed acc) (hmem : w ∈ acc.windows) (hid : w.id = old.id)
    (hflOld : FloatingOK { old with floating := some data })
    (hids : (w.panes.map Pane.id).Perm ((old.panes.map Pane.id).map rename))
    (hflOther : ∀ u ∈ acc.windows, u.id ≠ old.id → keep u.id → FloatingOK u)
    (hzmOther : ∀ u ∈ acc.windows, u.id ≠ old.id → keep u.id → ZoomOK g acc u)
    (htiledAcc : AllTiled acc) :
    let plain := (mixedUnzoom old data).floating.getD { data with live := none }
    let swapped := (swapFloatTree { plain with live := none, overZoom } rename).fixStatus status
    let w1 := unzoom (floatWindowWith w swapped)
    let w2 := if old.zoom.isSome && has cmd 'Z' then mixedZoom h acc w1 swapped (rezoomTarget old w1 swapped) else w1
    let out := replaceWindow acc w2
    WellFormed out ∧ AllTiled out ∧
      (∀ u ∈ out.windows, u.id = old.id → FloatingOK u ∧ ZoomOK g out u) ∧
      (∀ u ∈ out.windows, u.id ≠ old.id → u ∈ acc.windows ∧ (keep u.id → FloatingOK u ∧ ZoomOK g out u)) := by
  let plain := (mixedUnzoom old data).floating.getD { data with live := none }
  let swapped := (swapFloatTree { plain with live := none, overZoom } rename).fixStatus status
  let w1 := unzoom (floatWindowWith w swapped)
  have hflW1 : FloatingOK w1 := swapFloatTree_floatingOK (g := g) (st := acc) (status := status) hinj hcompat hcompatNone hflOld hids
  have hstep1Pres : Preserves acc (replaceWindow acc w1) :=
    replace_metadata_of_mem (w := w1) hwf hmem rfl { hwf.windowsValid w hmem with } rfl rfl
  have hwf1 := hstep1Pres.wf hwf
  have htiled1 := hstep1Pres.geometry.allTiled htiledAcc
  have hzm1 : ZoomOK g acc w1 := fun cache hit => by simp [w1, unzoom] at hit
  by_cases hrez : (old.zoom.isSome && has cmd 'Z') = true
  · simp only [hrez, ite_true]
    by_cases hle : w1.panes.length ≤ 1
    · have hsame : mixedZoom h acc w1 swapped (rezoomTarget old w1 swapped) = w1 := by
        simp [mixedZoom, hle]
      rw [hsame]
      refine ⟨hwf1, htiled1, ?_, ?_⟩
      · intro u hu huid
        obtain ⟨x, hx, eq⟩ := List.mem_map.mp hu
        change (if x.id == w1.id then w1 else x) = u at eq
        split at eq
        · subst eq; exact ⟨hflW1, zoomOK_options_frame rfl rfl hzm1⟩
        · subst eq
          rename_i hne
          exact absurd (by simp [w1, unzoom, floatWindowWith, hid, huid]) hne
      · intro u hu hne
        obtain ⟨x, hx, eq⟩ := List.mem_map.mp hu
        change (if x.id == w1.id then w1 else x) = u at eq
        split at eq
        · subst eq; exact absurd hid hne
        · subst eq; exact ⟨hx, fun hk => ⟨hflOther x hx hne hk, zoomOK_options_frame rfl rfl (hzmOther x hx hne hk)⟩⟩
    · have hmany : 1 < w1.panes.length := by omega
      have hzmWin : FloatingOK (mixedZoom h acc w1 swapped (rezoomTarget old w1 swapped)) ∧
          ZoomOK h acc (mixedZoom h acc w1 swapped (rezoomTarget old w1 swapped)) :=
        mixedZoom_window_invariants_valid h acc w1 swapped (rezoomTarget old w1 swapped)
          rfl hflW1 { hwf.windowsValid w hmem with } (htiledAcc w hmem) hmany
          (by simpa [w1, unzoom, floatWindowWith] using windowPaneIds_unique hwf hmem)
      let w2 := mixedZoom h acc w1 swapped (rezoomTarget old w1 swapped)
      have hpres2 : Preserves acc (replaceWindow acc w2) :=
        replace_metadata_of_mem hwf hmem (mixedZoom_id h acc w1 swapped _)
          (mixedZoom_valid h acc w1 swapped _ { hwf.windowsValid w hmem with })
          (congrArg (List.map Pane.id) (mixedZoom_ids h acc w1 swapped _))
          (congrArg Layout.root (mixedZoom_layout h acc w1 swapped _)).symm
      refine ⟨hpres2.wf hwf, hpres2.geometry.allTiled htiledAcc, ?_, ?_⟩
      · intro u hu huid
        obtain ⟨x, hx, eq⟩ := List.mem_map.mp hu
        change (if x.id == w2.id then w2 else x) = u at eq
        split at eq
        · subst eq; exact ⟨hzmWin.1, zoomOK_options_frame hg rfl hzmWin.2⟩
        · subst eq
          rename_i hne
          have hw2Id : w2.id = old.id := (mixedZoom_id h acc w1 swapped _).trans hid
          exact absurd (by simp [hw2Id, huid]) hne
      · intro u hu hne
        obtain ⟨x, hx, eq⟩ := List.mem_map.mp hu
        change (if x.id == w2.id then w2 else x) = u at eq
        split at eq
        · subst eq
          have hw2Id : w2.id = old.id := (mixedZoom_id h acc w1 swapped _).trans hid
          exact absurd hw2Id hne
        · subst eq; exact ⟨hx, fun hk => ⟨hflOther x hx hne hk, zoomOK_options_frame rfl rfl (hzmOther x hx hne hk)⟩⟩
  · simp only [hrez, Bool.false_eq_true, ite_false]
    refine ⟨hwf1, htiled1, ?_, ?_⟩
    · intro u hu huid
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp hu
      change (if x.id == w1.id then w1 else x) = u at eq
      split at eq
      · subst eq; exact ⟨hflW1, zoomOK_options_frame rfl rfl hzm1⟩
      · subst eq
        rename_i hne
        exact absurd (by simp [w1, unzoom, floatWindowWith, hid, huid]) hne
    · intro u hu hne
      obtain ⟨x, hx, eq⟩ := List.mem_map.mp hu
      change (if x.id == w1.id then w1 else x) = u at eq
      split at eq
      · subst eq; exact absurd hid hne
      · subst eq; exact ⟨hx, fun hk => ⟨hflOther x hx hne hk, zoomOK_options_frame rfl rfl (hzmOther x hx hne hk)⟩⟩

theorem swapMixed_invariants {g h : Given} {st : State} {cmd : Command}
    {src dst : Window} {source target : Pane}
    (hg : zoomContext h = zoomContext g)
    (wf : WellFormed st) (hs : src ∈ st.windows) (ht : dst ∈ st.windows)
    (pa : source ∈ src.panes) (pb : target ∈ dst.panes)
    (unmarked : src.id ≠ dst.id → ∀ m, st.marked = some m → m.pane ≠ source.id ∧ m.pane ≠ target.id)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    WellFormed (swapMixed h st cmd src dst source target).state ∧
      FloatingOKState (swapMixed h st cmd src dst source target).state ∧
      ZoomOKState g (swapMixed h st cmd src dst source target).state ∧
      AllTiled (swapMixed h st cmd src dst source target).state := by
  have hclean : WellFormed st ∧ FloatingOKState st ∧ ZoomOKState g st ∧ AllTiled st :=
    ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  have hflLeft : FloatingOK { src with floating := some (floatLayoutOf h st src) } :=
    floatLayoutOf_floatingOK wf hs beforeFl (beforeTiled src hs)
  have hflRight : FloatingOK { dst with floating := some (floatLayoutOf h st dst) } :=
    floatLayoutOf_floatingOK wf ht beforeFl (beforeTiled dst ht)
  unfold swapMixed
  simp only [Id.run, Pure.pure]
  by_cases hmod : (floatLayoutOf h st src).modal == some source.id ||
      (floatLayoutOf h st dst).modal == some target.id
  · simp [hmod, message]; exact hclean
  · simp only [hmod, Bool.false_eq_true, ite_false]
    let directional := has cmd 'D' || has cmd 'U'
    by_cases hdirFl : (directional && (floatLayoutOf h st dst).root.isFloat target.id) = true
    · simp only [directional, hdirFl, ite_true, message]
      cases hk : has cmd 'Z' with
      | false => exact swapUnzoom_invariants wf ht beforeFl beforeZoom beforeTiled
      | true =>
        cases hzd : dst.zoom.isSome with
        | false => exact hclean
        | true =>
          have hupd := swapMixed_window_update (g := g) (h := h) (cmd := cmd) (keep := fun _ => True)
            (status := Formats.paneStatus (zoomContext h) st dst) (rename := id)
            (overZoom := (dst.panes.map Pane.id).filter fun i =>
              st.floatOverZoom.contains i || (floatLayoutOf h st src).overZoom.contains i ||
                (floatLayoutOf h st dst).overZoom.contains i)
            hg Function.injective_id (fun l hl => by simp [floatLayoutOf, hl])
            (fun hl => by simp [floatLayoutOf, hl, Floating.Layout.fix]) wf ht rfl hflRight (by simp)
            (fun u hu _ _ => beforeFl u hu) (fun u hu _ _ => beforeZoom u hu) beforeTiled
          dsimp only at hupd
          simp only [hzd, hk, Bool.and_self, ite_true] at hupd
          refine ⟨hupd.1, ?_, ?_, hupd.2.1⟩
          · intro u hu
            by_cases huid : u.id = dst.id
            · exact (hupd.2.2.1 u hu huid).1
            · exact ((hupd.2.2.2 u hu huid).2 trivial).1
          · intro u hu
            by_cases huid : u.id = dst.id
            · exact (hupd.2.2.1 u hu huid).2
            · exact ((hupd.2.2.2 u hu huid).2 trivial).2
    · simp only [directional, hdirFl, Bool.false_eq_true, ite_false]
      let src' := if directional then dst else src
      let source' := if directional then
          let tiles := (dst.panes.map Pane.id).filter fun i => !(floatLayoutOf h st dst).root.isFloat i
          (paneIn dst (adjacentId tiles target.id (has cmd 'D'))).getD source
        else source
      have hsrc'Mem : src' ∈ st.windows := by
        dsimp only [src']; cases directional <;> assumption
      have hsource'Mem : source' ∈ src'.panes := by
        dsimp only [src', source']
        cases hdir : directional with
        | false => exact pa
        | true =>
          have hnotFl : (floatLayoutOf h st dst).root.isFloat target.id = false := by
            cases hf : (floatLayoutOf h st dst).root.isFloat target.id with
            | false => rfl
            | true => simp [hdir, hf] at hdirFl
          let tiles := (dst.panes.map Pane.id).filter fun i => !(floatLayoutOf h st dst).root.isFloat i
          have htIn : target.id ∈ tiles :=
            List.mem_filter.mpr ⟨List.mem_map_of_mem pb, by simp [hnotFl]⟩
          have htNe : tiles ≠ [] := fun h => by rw [h] at htIn; cases htIn
          have hadjMem : adjacentId tiles target.id (has cmd 'D') ∈ dst.panes.map Pane.id :=
            (List.mem_filter.mp (adjacentId_mem htNe)).1
          obtain ⟨q, hqFind, hqMem, _⟩ := paneIn_of_mem_ids hadjMem
          simpa [tiles, hqFind] using hqMem
      have hunm' : src'.id ≠ dst.id → ∀ m, st.marked = some m → m.pane ≠ source'.id ∧ m.pane ≠ target.id := by
        dsimp only [src', source']
        cases directional with
        | true => intro hne; exact absurd rfl hne
        | false => exact unmarked
      by_cases hsamePane : source'.id = target.id
      · have hbt : (source'.id == target.id) = true := beq_iff_eq.mpr hsamePane
        change (let s : Step := if (source'.id == target.id) = true then _ else _
          WellFormed s.state ∧ FloatingOKState s.state ∧ ZoomOKState g s.state ∧ AllTiled s.state)
        simp only [hbt, ite_true]
        split
        · dsimp only [success]
          split
          · exact hclean
          · exact swapUnzoom_invariants wf ht beforeFl beforeZoom beforeTiled
        · rename_i hcond
          have hz : dst.zoom.isSome = true := by
            revert hcond
            cases dst.zoom <;> simp
          have hk : has cmd 'Z' = true := by
            revert hcond
            cases has cmd 'Z' <;> simp
          have hupd := swapMixed_window_update (g := g) (h := h) (cmd := cmd) (keep := fun _ => True)
            (status := Formats.paneStatus (zoomContext h) st dst) (rename := id)
            (overZoom := (dst.panes.map Pane.id).filter fun i =>
              st.floatOverZoom.contains i || (floatLayoutOf h st src).overZoom.contains i ||
                (floatLayoutOf h st dst).overZoom.contains i)
            hg Function.injective_id (fun l hl => by simp [floatLayoutOf, hl])
            (fun hl => by simp [floatLayoutOf, hl, Floating.Layout.fix]) wf ht rfl hflRight (by simp)
            (fun u hu _ _ => beforeFl u hu) (fun u hu _ _ => beforeZoom u hu) beforeTiled
          dsimp only at hupd
          simp only [hz, hk, Bool.and_self, ite_true] at hupd
          dsimp only [success]
          refine ⟨hupd.1, ?_, ?_, hupd.2.1⟩
          · intro u hu
            by_cases huid : u.id = dst.id
            · exact (hupd.2.2.1 u hu huid).1
            · exact ((hupd.2.2.2 u hu huid).2 trivial).1
          · intro u hu
            by_cases huid : u.id = dst.id
            · exact (hupd.2.2.1 u hu huid).2
            · exact ((hupd.2.2.2 u hu huid).2 trivial).2
      · have hbfSP : (source'.id == target.id) = false := beq_eq_false_iff_ne.mpr hsamePane
        change (let s : Step := if (source'.id == target.id) = true then _ else _
          WellFormed s.state ∧ FloatingOKState s.state ∧ ZoomOKState g s.state ∧ AllTiled s.state)
        simp only [hbfSP, Bool.false_eq_true, ite_false]
        let rename := Cell.swapId source'.id target.id
        have hinj : Function.Injective rename := fun x y hxy => by
          have := congrArg rename hxy
          dsimp only [rename] at this
          rwa [Cell.swapId_twice, Cell.swapId_twice] at this
        have hswap := applySwap_spec wf hsrc'Mem ht hsource'Mem pb hunm' beforeFl beforeZoom beforeTiled (detached := has cmd 'd')
        obtain ⟨hwfS, htiledS, hothS, ⟨wd, hwdFind, hwdMem, hwdIds⟩, ⟨ws, hwsFind, hwsMem, hwsIds⟩⟩ := hswap
        have hcompatDst : ∀ l, dst.floating = some l → l = floatLayoutOf h st dst := fun l hl => by
          simp [floatLayoutOf, hl]
        have hcompatNoneDst : dst.floating = none → (floatLayoutOf h st dst).live = none := fun hl => by
          simp [floatLayoutOf, hl, Floating.Layout.fix]
        have hcompatSrc : ∀ l, src.floating = some l → l = floatLayoutOf h st src := fun l hl => by
          simp [floatLayoutOf, hl]
        have hcompatNoneSrc : src.floating = none → (floatLayoutOf h st src).live = none := fun hl => by
          simp [floatLayoutOf, hl, Floating.Layout.fix]
        by_cases hsd : src'.id = dst.id
        · have hbtSD : (src'.id == dst.id) = true := beq_iff_eq.mpr hsd
          change (let used := if (src'.id == dst.id) = true then [(dst, floatLayoutOf h st dst)] else [(dst, floatLayoutOf h st dst), (src', floatLayoutOf h st src)]
            let next := used.foldl (fun acc (old, data) =>
              match windowById acc old.id with
              | none => acc
              | some w =>
                let plain := (mixedUnzoom old data).floating.getD { data with live := none }
                let overZoom := (w.panes.map Pane.id).filter fun i =>
                  st.floatOverZoom.contains i || (floatLayoutOf h st src).overZoom.contains i || (floatLayoutOf h st dst).overZoom.contains i
                let swapped := (swapFloatTree { plain with live := none, overZoom } rename).fixStatus
                  (Formats.paneStatus (zoomContext h) acc w)
                let w := unzoom (floatWindowWith w swapped)
                let w := if old.zoom.isSome && has cmd 'Z' then
                    mixedZoom h acc w swapped (rezoomTarget old w swapped)
                  else w
                replaceWindow acc w) (applySwap st src' dst source' target (has cmd 'd')).state
            WellFormed next ∧ FloatingOKState next ∧ ZoomOKState g next ∧ AllTiled next)
          simp only [hbtSD, ite_true, List.foldl_cons, List.foldl_nil, hwdFind]
          have hupd := swapMixed_window_update (g := g) (h := h) (cmd := cmd) (keep := fun _ => True)
            (status := Formats.paneStatus (zoomContext h) (applySwap st src' dst source' target (has cmd 'd')).state wd)
            (overZoom := (wd.panes.map Pane.id).filter fun i =>
              st.floatOverZoom.contains i || (floatLayoutOf h st src).overZoom.contains i || (floatLayoutOf h st dst).overZoom.contains i)
            hg hinj hcompatDst hcompatNoneDst hwfS hwdMem (windowById_key hwdFind) hflRight hwdIds
            (fun u hu hne _ => (hothS u hu (by rwa [hsd]) hne).2.1)
            (fun u hu hne _ => (hothS u hu (by rwa [hsd]) hne).2.2.1)
            htiledS
          refine ⟨hupd.1, ?_, ?_, hupd.2.1⟩
          · intro u hu
            by_cases huid : u.id = dst.id
            · exact (hupd.2.2.1 u hu huid).1
            · exact ((hupd.2.2.2 u hu huid).2 trivial).1
          · intro u hu
            by_cases huid : u.id = dst.id
            · exact (hupd.2.2.1 u hu huid).2
            · exact ((hupd.2.2.2 u hu huid).2 trivial).2
        · have hbfSD : (src'.id == dst.id) = false := beq_eq_false_iff_ne.mpr hsd
          have hdirFalse : directional = false := by
            cases hd : directional with
            | false => rfl
            | true => simp [src', hd] at hsd
          have hsrc'Eq : src' = src := by simp [src', hdirFalse]
          change (let used := if (src'.id == dst.id) = true then [(dst, floatLayoutOf h st dst)] else [(dst, floatLayoutOf h st dst), (src', floatLayoutOf h st src)]
            let next := used.foldl (fun acc (old, data) =>
              match windowById acc old.id with
              | none => acc
              | some w =>
                let plain := (mixedUnzoom old data).floating.getD { data with live := none }
                let overZoom := (w.panes.map Pane.id).filter fun i =>
                  st.floatOverZoom.contains i || (floatLayoutOf h st src).overZoom.contains i || (floatLayoutOf h st dst).overZoom.contains i
                let swapped := (swapFloatTree { plain with live := none, overZoom } rename).fixStatus
                  (Formats.paneStatus (zoomContext h) acc w)
                let w := unzoom (floatWindowWith w swapped)
                let w := if old.zoom.isSome && has cmd 'Z' then
                    mixedZoom h acc w swapped (rezoomTarget old w swapped)
                  else w
                replaceWindow acc w) (applySwap st src' dst source' target (has cmd 'd')).state
            WellFormed next ∧ FloatingOKState next ∧ ZoomOKState g next ∧ AllTiled next)
          simp only [hbfSD, Bool.false_eq_true, ite_false, List.foldl_cons, List.foldl_nil, hwdFind]
          have hupd1 := swapMixed_window_update (g := g) (h := h) (cmd := cmd) (keep := fun k => k ≠ src'.id)
            (status := Formats.paneStatus (zoomContext h) (applySwap st src' dst source' target (has cmd 'd')).state wd)
            (overZoom := (wd.panes.map Pane.id).filter fun i =>
              st.floatOverZoom.contains i || (floatLayoutOf h st src).overZoom.contains i || (floatLayoutOf h st dst).overZoom.contains i)
            hg hinj hcompatDst hcompatNoneDst hwfS hwdMem (windowById_key hwdFind) hflRight hwdIds
            (fun u hu hneD hneS => (hothS u hu hneS hneD).2.1)
            (fun u hu hneD hneS => (hothS u hu hneS hneD).2.2.1)
            htiledS
          have hwsId : ws.id = src'.id := windowById_key hwsFind
          let plainD := (mixedUnzoom dst (floatLayoutOf h st dst)).floating.getD { floatLayoutOf h st dst with live := none }
          let ozD := (wd.panes.map Pane.id).filter fun i =>
            st.floatOverZoom.contains i || (floatLayoutOf h st src).overZoom.contains i || (floatLayoutOf h st dst).overZoom.contains i
          let swD := (swapFloatTree { plainD with live := none, overZoom := ozD } rename).fixStatus
            (Formats.paneStatus (zoomContext h) (applySwap st src' dst source' target (has cmd 'd')).state wd)
          let wd1 := unzoom (floatWindowWith wd swD)
          let wd2 := if dst.zoom.isSome && has cmd 'Z' then
              mixedZoom h (applySwap st src' dst source' target (has cmd 'd')).state wd1 swD (rezoomTarget dst wd1 swD)
            else wd1
          have hwsIn1 : ws ∈ (replaceWindow (applySwap st src' dst source' target (has cmd 'd')).state wd2).windows := by
            have hneW : ws.id ≠ wd2.id := by
              have hwd1Id : wd1.id = dst.id := by
                change wd.id = dst.id
                exact windowById_key hwdFind
              have hw2Id : wd2.id = dst.id := by
                dsimp only [wd2]
                split
                · exact (mixedZoom_id h _ wd1 swD _).trans hwd1Id
                · exact hwd1Id
              rw [hwsId, hw2Id]
              exact hsd
            exact List.mem_map.mpr ⟨ws, hwsMem, by simp [beq_eq_false_iff_ne.mpr hneW]⟩
          have hwsFind1 : windowById (replaceWindow (applySwap st src' dst source' target (has cmd 'd')).state wd2) src'.id = some ws := by
            rw [← hwsId]; exact windowById_of_mem hupd1.1 hwsIn1
          rw [show windowById (replaceWindow (applySwap st src' dst source' target (has cmd 'd')).state wd2) src'.id = some ws from hwsFind1]
          have hflLeft' : FloatingOK { src' with floating := some (floatLayoutOf h st src) } := by
            rw [hsrc'Eq]; exact hflLeft
          have hcompatSrc' : ∀ l, src'.floating = some l → l = floatLayoutOf h st src := by
            rw [hsrc'Eq]; exact hcompatSrc
          have hcompatNoneSrc' : src'.floating = none → (floatLayoutOf h st src).live = none := by
            rw [hsrc'Eq]; exact hcompatNoneSrc
          have hupd2 := swapMixed_window_update (g := g) (h := h) (cmd := cmd) (keep := fun _ => True)
            (status := Formats.paneStatus (zoomContext h) (replaceWindow (applySwap st src' dst source' target (has cmd 'd')).state wd2) ws)
            (overZoom := (ws.panes.map Pane.id).filter fun i =>
              st.floatOverZoom.contains i || (floatLayoutOf h st src).overZoom.contains i || (floatLayoutOf h st dst).overZoom.contains i)
            hg hinj hcompatSrc' hcompatNoneSrc' hupd1.1 hwsIn1 hwsId hflLeft' hwsIds
            (fun u hu hneS _ => by
              by_cases huD : u.id = dst.id
              · exact (hupd1.2.2.1 u hu huD).1
              · exact ((hupd1.2.2.2 u hu huD).2 hneS).1)
            (fun u hu hneS _ => by
              by_cases huD : u.id = dst.id
              · exact (hupd1.2.2.1 u hu huD).2
              · exact ((hupd1.2.2.2 u hu huD).2 hneS).2)
            hupd1.2.1
          refine ⟨hupd2.1, ?_, ?_, hupd2.2.1⟩
          · intro u hu
            by_cases huid : u.id = src'.id
            · exact (hupd2.2.2.1 u hu huid).1
            · exact ((hupd2.2.2.2 u hu huid).2 trivial).1
          · intro u hu
            by_cases huid : u.id = src'.id
            · exact (hupd2.2.2.1 u hu huid).2
            · exact ((hupd2.2.2.2 u hu huid).2 trivial).2

theorem runFloating_swap_invariants {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t s : Find.FindState} {dst src : Window} {source target : Pane} {step : Step}
    (name : textOf (entryName cmd) = "swap-pane")
    (tgt : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, dst))
    (srcTgt : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 's' .pane { defaultMarked := true } = some (s, src))
    (srcPane : (s.pane >>= paneIn src) = some source)
    (tgtPane : paneIn dst (t.pane.getD dst.focus.active) = some target)
    (hasFloat : src.floating.isSome || dst.floating.isSome = true)
    (unmarked : src.id ≠ dst.id → ∀ m, st.marked = some m → m.pane ≠ source.id ∧ m.pane ≠ target.id)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let given := floatingTargetGiven g st cmd
  have hnotBothNone : (src.floating.isNone && dst.floating.isNone) = false := by
    cases h1 : src.floating <;> cases h2 : dst.floating <;> simp_all
  have dispatch : floatTransition g st inv cmd = some (swapMixed given st cmd src dst source target) := by
    unfold floatTransition
    dsimp only
    have h1 : ("swap-pane" == "new-pane") = false := rfl
    have h2 : ("swap-pane" == "break-pane") = false := rfl
    have h3 : (["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
        "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
        "previous-layout"].contains "swap-pane") = true := rfl
    have h4 : (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "swap-pane") = false := rfl
    rw [name, h1, h2, h3, h4]
    have hspBind : s.pane.bind (paneIn src) = some source := srcPane
    simp only [Bool.false_eq_true, Bool.not_true, ite_false, ite_true, beq_self_eq_true,
      Bool.true_or, tgt, srcTgt, tgtPane, hnotBothNone, Bind.bind, hspBind, Option.bind_some, Pure.pure]
    rfl
  unfold runFloatingUnchecked at ran
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property
    (P := fun u => WellFormed u ∧ FloatingOKState u ∧ ZoomOKState g u ∧ AllTiled u)
    ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  have hpa : source ∈ src.panes := by
    cases hsp : s.pane with
    | none => simp [hsp] at srcPane
    | some pid => exact paneIn_mem (by simpa [hsp] using srcPane)
  exact swapMixed_invariants rfl wf (zoomTarget_mem srcTgt) (zoomTarget_mem tgt)
    hpa (paneIn_mem tgtPane) unmarked beforeFl beforeZoom beforeTiled

theorem stampFocus_props (st : State) (before after : Window) :
    (stampFocus st before after).1.windows = st.windows ∧
      (stampFocus st before after).1.options = st.options ∧
      (stampFocus st before after).2.id = after.id ∧
      (stampFocus st before after).2.layout = after.layout := by
  unfold stampFocus
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

theorem rotateWindow_spec {g h : Given} {st : State} {inv : Invocation} {cmd : Command}
    {w : Window} (noZ : has cmd 'Z' = false)
    (wf : WellFormed st) (live : w ∈ st.windows)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    let res := rotateWindow h st inv cmd
    Preserves st res.state ∧ res.state.options = st.options ∧
      (∀ u ∈ res.state.windows, u.id ≠ w.id →
        (u ∈ st.windows ∨ ∃ w0 ∈ st.windows, w0.id = u.id) ∧
        (u ∈ st.windows → FloatingOK u ∧ ZoomOK g res.state u ∧ WF u.layout.root)) ∧
      (∀ upd, windowById res.state w.id = some upd →
        upd ∈ res.state.windows ∧ upd.id = w.id ∧
        (upd.panes.map Pane.id).Perm (w.panes.map Pane.id)) := by
  have hpres := rotateWindow_preserves h inv cmd wf
  have hopt : (rotateWindow h st inv cmd).state.options = st.options := by
    unfold rotateWindow withWindow withTarget
    cases hrt : resolveTarget h st inv (flag cmd 't') .window {} with
    | failed err rep _ => simp only [hrt, failedTarget]; cases rep <;> rfl
    | fatal => simp only [hrt, outside]
    | found t =>
      simp only [hrt]
      cases htw : targetWindow st t with
      | none => simp only [htw, silentError]
      | some w0 =>
        simp only [htw, noZ, Bool.false_eq_true, ite_false, replaceWindow, success]
        exact (stampFocus_props st w0 _).2.1
  refine ⟨hpres, hopt, ?_, ?_⟩
  · intro u hu hne
    refine ⟨?_, fun hm => ⟨beforeFl u hm, zoomOK_options_frame rfl hopt.symm (beforeZoom u hm), beforeTiled u hm⟩⟩
    unfold rotateWindow withWindow withTarget at hu
    cases hrt : resolveTarget h st inv (flag cmd 't') .window {} with
    | failed err rep _ =>
      simp only [hrt, failedTarget] at hu
      cases rep <;> exact Or.inl hu
    | fatal => simp only [hrt, outside] at hu; exact Or.inl hu
    | found t =>
      simp only [hrt] at hu
      cases htw : targetWindow st t with
      | none => simp only [htw, silentError] at hu; exact Or.inl hu
      | some w0 =>
        simp only [htw, noZ, Bool.false_eq_true, ite_false, replaceWindow, success] at hu
        let after := match ({ w0.layout with paneOrder := some w0.layout.paneIds } : Layout).exec (.rotate (if has cmd 'D' then .down else .up)) with
          | .done l => l | _ => { w0.layout with paneOrder := some w0.layout.paneIds }
        let wRot := withRotatedLayout w0 after (if has cmd 'D' then .down else .up) (w0.focus.step { w0.layout with paneOrder := some w0.layout.paneIds }
          (.rotate (if has cmd 'D' then .down else .up)) false after)
        have ⟨hsw, _, hsid, _⟩ := stampFocus_props st w0 wRot
        obtain ⟨orig, origMem, eq⟩ := List.mem_map.mp hu
        change orig ∈ (stampFocus st w0 wRot).1.windows at origMem
        rw [hsw] at origMem
        change (if orig.id == (stampFocus st w0 wRot).2.id then (stampFocus st w0 wRot).2 else orig) = u at eq
        split at eq
        · subst eq; exact Or.inr ⟨w0, targetWindow_mem htw, hsid.symm⟩
        · subst eq; exact Or.inl origMem
  · intro upd hfind
    have hm := List.mem_of_find?_eq_some hfind
    have hid := windowById_key hfind
    refine ⟨hm, hid, ?_⟩
    have hwfR := hpres.wf wf
    unfold rotateWindow withWindow withTarget at hfind
    cases hrt : resolveTarget h st inv (flag cmd 't') .window {} with
    | failed err rep _ =>
      simp only [hrt, failedTarget] at hfind
      have hstEq : (if rep = true then message st err else silentError st).state = st := by cases rep <;> rfl
      rw [hstEq, windowById_of_mem wf live] at hfind; cases hfind; exact .refl _
    | fatal =>
      simp only [hrt, outside] at hfind
      rw [windowById_of_mem wf live] at hfind; cases hfind; exact .refl _
    | found t =>
      simp only [hrt] at hfind
      cases htw : targetWindow st t with
      | none =>
        simp only [htw, silentError] at hfind
        rw [windowById_of_mem wf live] at hfind; cases hfind; exact .refl _
      | some w0 =>
        have hw0Mem := targetWindow_mem htw
        let after := match ({ w0.layout with paneOrder := some w0.layout.paneIds } : Layout).exec (.rotate (if has cmd 'D' then .down else .up)) with
          | .done l => l | _ => { w0.layout with paneOrder := some w0.layout.paneIds }
        let wRot := withRotatedLayout w0 after (if has cmd 'D' then .down else .up) (w0.focus.step { w0.layout with paneOrder := some w0.layout.paneIds }
          (.rotate (if has cmd 'D' then .down else .up)) false after)
        have ⟨hsw, _, hsid, hslay⟩ := stampFocus_props st w0 wRot
        by_cases hsame : w0.id = w.id
        · have hwEq := same_of_mem_nodup_map wf.windowIds hw0Mem live hsame
          subst w0
          have hv := hwfR.windowsValid upd hm
          have hvW := wf.windowsValid w live
          rw [hv.paneOrder]
          have hpo : upd.layout.paneIds.Perm w.layout.paneIds := by
            have h1 : upd.layout.root = (match ({ w.layout with paneOrder := some w.layout.paneIds } : Layout).exec (.rotate (if has cmd 'D' then .down else .up)) with
                | .done l => l | _ => { w.layout with paneOrder := some w.layout.paneIds }).root := by
              have hwinEq : (rotateWindow h st inv cmd).state.windows = (replaceWindow (stampFocus st w wRot).1 (stampFocus st w wRot).2).windows := by
                unfold rotateWindow withWindow withTarget
                simp only [hrt, htw, noZ, Bool.false_eq_true, ite_false, success]
                rfl
              have hin : (stampFocus st w wRot).2 ∈ (rotateWindow h st inv cmd).state.windows := by
                rw [hwinEq]
                dsimp only [replaceWindow]
                exact List.mem_map.mpr ⟨w, hsw.symm ▸ live, by rw [hsid]; simp [wRot, withRotatedLayout, withPaneOrder]⟩
              have heq := same_of_mem_nodup_map hwfR.windowIds hin hm (hsid.trans hid.symm)
              rw [← heq, hslay]
              rfl
            have h2 := hv.paneCells
            rw [h1] at h2
            have hstepIds : (match ({ w.layout with paneOrder := some w.layout.paneIds } : Layout).exec (.rotate (if has cmd 'D' then .down else .up)) with
                | .done l => l | _ => { w.layout with paneOrder := some w.layout.paneIds }).root.paneIds.Perm w.layout.root.paneIds := by
              have hndR : w.layout.paneIds.Nodup := hvW.paneOrder ▸ windowPaneIds_unique wf live
              have hperm1 := hvW.paneCells.map (Cell.rotateId (if has cmd 'D' then .down else .up) w.layout.paneIds)
              have hrotP : (w.layout.root.paneIds.map (Cell.rotateId (if has cmd 'D' then .down else .up) w.layout.paneIds)).Perm w.layout.root.paneIds :=
                hperm1.symm.trans ((rotateId_map_perm _ hndR).trans hvW.paneCells)
              have hEq : (match ({ w.layout with paneOrder := some w.layout.paneIds } : Layout).exec (.rotate (if has cmd 'D' then .down else .up)) with
                  | .done l => l | _ => { w.layout with paneOrder := some w.layout.paneIds }).root.paneIds =
                  (Cell.mapPaneIds (Cell.rotateId (if has cmd 'D' then .down else .up) w.layout.paneIds) w.layout.root).paneIds := by
                simp [Layout.exec, Layout.paneIds]
              rw [hEq, ids_mapPaneIds]
              exact hrotP
            exact h2.trans (hstepIds.trans hvW.paneCells.symm)
          exact hpo.trans (by rw [hvW.paneOrder])
        · have hwinIn : w ∈ (rotateWindow h st inv cmd).state.windows := by
            have hwinEq : (rotateWindow h st inv cmd).state.windows = (replaceWindow (stampFocus st w0 wRot).1 (stampFocus st w0 wRot).2).windows := by
              unfold rotateWindow withWindow withTarget
              simp only [hrt, htw, noZ, Bool.false_eq_true, ite_false, success]
              rfl
            rw [hwinEq]
            have hneW : w.id ≠ (stampFocus st w0 wRot).2.id := by
              rw [hsid]; exact Ne.symm hsame
            exact List.mem_map.mpr ⟨w, hsw.symm ▸ live, by simp [beq_eq_false_iff_ne.mpr hneW]⟩
          have heq := same_of_mem_nodup_map hwfR.windowIds hwinIn hm hid.symm
          rw [← heq]

theorem rotateMixedLayout_actual (l : Floating.Layout) (rename : Nat → Nat)
    (injective : Function.Injective rename) (id : Nat) :
    (rotateMixedLayout l rename).actual.lookup (rename id) = l.actual.lookup id := by
  change (l.actual.map (fun (key, r) => (rename key, r))).lookup (rename id) = l.actual.lookup id
  induction l.actual with
  | nil => rfl
  | cons entry rest ih =>
    obtain ⟨key, r⟩ := entry
    by_cases same : id = key
    · subst key
      simp [List.lookup]
    · have different : rename id ≠ rename key := fun eq => same (injective eq)
      simp [List.lookup, beq_eq_false_iff_ne.mpr same, beq_eq_false_iff_ne.mpr different, ih]

theorem rotateMixed_invariants {g h : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {w : Window} {l : Floating.Layout}
    (hg : zoomContext h = zoomContext g)
    (target : zoomTarget h st inv cmd 't' .window = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) :
    WellFormed (rotateMixed h st inv cmd w l).state ∧
      FloatingOKState (rotateMixed h st inv cmd w l).state ∧
      ZoomOKState g (rotateMixed h st inv cmd w l).state ∧
      AllTiled (rotateMixed h st inv cmd w l).state := by
  let eff := withoutFlags cmd [Parse.Args.ascii 'Z']
  have hnoZ : has eff 'Z' = false := by
    cases cmd with
    | mk index line group flags args =>
      unfold eff has flagUse withoutFlags
      dsimp only
      have hnone : (flags.filter (fun p => ![Parse.Args.ascii 'Z'].contains p.1)).find?
          (fun p => p.1 == Parse.Args.ascii 'Z') = none := by
        apply List.find?_eq_none.mpr
        intro x hx
        have hmem := (List.mem_filter.mp hx).2
        simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.not_eq_true'] at hmem
        intro heq
        have h1 : x.1 = Parse.Args.ascii 'Z' := beq_iff_eq.mp heq
        rw [h1] at hmem
        simp at hmem
      rw [hnone]; rfl
  have hflagT : flag eff 't' = flag cmd 't' :=
    flag_withoutFlags_ne cmd [Parse.Args.ascii 'Z'] 't' (by decide)
  have hresEq : resolveTarget h st inv (flag eff 't') .window {} = .found t ∧ targetWindow st t = some w := by
    unfold zoomTarget at target
    cases hrt : resolveTarget h st inv (flag cmd 't') .window {} with
    | failed _ _ _ => simp [hrt] at target
    | fatal => simp [hrt] at target
    | found s =>
      simp only [hrt, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
        Prod.mk.injEq] at target
      obtain ⟨w', hw', rfl, rfl⟩ := target
      exact ⟨by rw [hflagT, hrt], hw'⟩
  have hrot := rotateWindow_spec (g := g) (h := h) (inv := inv) (cmd := eff) hnoZ wf live
    beforeFl beforeZoom beforeTiled
  have hwfR := hrot.1.wf wf
  have htiledR := hrot.1.geometry.allTiled beforeTiled
  have hotherR : ∀ u ∈ (rotateWindow h st inv eff).state.windows, u.id ≠ w.id →
      u ∈ st.windows := by
    intro u hu hne
    unfold rotateWindow withWindow withTarget at hu
    simp only [hresEq.1, hresEq.2, hnoZ, Bool.false_eq_true, ite_false, replaceWindow, success] at hu
    let after := match ({ w.layout with paneOrder := some w.layout.paneIds } : Layout).exec (.rotate (if has eff 'D' then .down else .up)) with
      | .done l => l | _ => { w.layout with paneOrder := some w.layout.paneIds }
    let wRot := withRotatedLayout w after (if has eff 'D' then .down else .up) (w.focus.step { w.layout with paneOrder := some w.layout.paneIds }
      (.rotate (if has eff 'D' then .down else .up)) false after)
    have ⟨hsw, _, hsid, _⟩ := stampFocus_props st w wRot
    obtain ⟨orig, origMem, eq⟩ := List.mem_map.mp hu
    change orig ∈ (stampFocus st w wRot).1.windows at origMem
    rw [hsw] at origMem
    change (if orig.id == (stampFocus st w wRot).2.id then (stampFocus st w wRot).2 else orig) = u at eq
    split at eq
    · subst eq; exact absurd hsid hne
    · subst eq; exact origMem
  unfold rotateMixed
  simp only [Id.run, Pure.pure]
  cases hfind : windowById (rotateWindow h st inv eff).state w.id with
  | none =>
    refine ⟨hwfR, ?_, ?_, htiledR⟩
    · intro u hu
      have hne : u.id ≠ w.id := fun heq => by
        have := windowById_of_mem hwfR hu
        rw [heq, hfind] at this; cases this
      exact (hrot.2.2.1 u hu hne).2 (hotherR u hu hne) |>.1
    · intro u hu
      have hne : u.id ≠ w.id := fun heq => by
        have := windowById_of_mem hwfR hu
        rw [heq, hfind] at this; cases this
      exact (hrot.2.2.1 u hu hne).2 (hotherR u hu hne) |>.2.1
  | some updated =>
    obtain ⟨hupdMem, hupdId, hupdPerm⟩ := hrot.2.2.2 updated hfind
    let dir := if has cmd 'D' then RotateDir.down else RotateDir.up
    let rename := Cell.rotateId dir (w.panes.map Pane.id)
    let plain := (mixedUnzoom w l).floating.getD { l with live := none }
    let actual := if w.zoom.isSome then (plain.fixStatus (Formats.paneStatus (zoomContext h) st w)).actual
      else plain.actual
    let modalBlocked := l.modal.any (· != updated.focus.active)
    let upd2 := if modalBlocked then { updated with focus := w.focus } else updated
    let fixed := rotateMixedLayout { plain with actual } rename
    let kept := copiedRects h st (floatWindowWith (unzoom w) { plain with actual }) rename
    have hupd2Valid : upd2.Valid := by
      have hvU := hwfR.windowsValid updated hupdMem
      have hvW := wf.windowsValid w live
      dsimp only [upd2]
      split
      · refine { hvU with
          activePane := hupdPerm.symm.mem_iff.mp hvW.activePane
          lastPanes := ⟨hvW.lastPanes.1, fun id hid =>
            hupdPerm.symm.mem_iff.mp (hvW.lastPanes.2 id hid)⟩ }
      · exact hvU
    have hupd2Id : upd2.id = w.id := by dsimp only [upd2]; split <;> exact hupdId
    have hupd2Panes : upd2.panes = updated.panes := by dsimp only [upd2]; split <;> rfl
    have hupd2Layout : upd2.layout = updated.layout := by dsimp only [upd2]; split <;> rfl
    have hndW := windowPaneIds_unique wf live
    have hinj : Function.Injective rename := fun a b hab => by
      have h1 := rotateId_leftInverse dir (w.panes.map Pane.id) hndW a
      have h2 := rotateId_leftInverse dir (w.panes.map Pane.id) hndW b
      rw [← h1, ← h2]
      exact congrArg (lookupId (Cell.rotateOrder dir (w.panes.map Pane.id)) (w.panes.map Pane.id)) hab
    have hplainMu := mixedUnzoom_window_invariants_any (g := g) (st := st) data (beforeFl w live)
    have hplainInv : plain.root.owned.Perm (w.panes.map Pane.id) ∧
        plain.root.owned.Nodup ∧ plain.zOrder.Perm (w.panes.map Pane.id) ∧
        plain.root.Bounded ∧ (∀ c, plain.root.tiles = some c → WF c) ∧
        plain.root.geometryFits = true ∧ 1 ≤ plain.width ∧ 1 ≤ plain.height := by
      cases hzm : w.zoom.isSome with
      | false =>
        have hflW := beforeFl w live
        have hown : l.root.owned.Perm (w.panes.map Pane.id) := by
          rw [Floating.Tree.owned_eq_classes]; exact hflW.members l data
        have hnd : l.root.owned.Nodup := by
          rw [Floating.Tree.owned_eq_classes]; exact hflW.unique l data
        simpa [plain, mixedUnzoom, hzm, data] using
          ⟨hown, hnd, hflW.stack l data, hflW.geometry l data,
            hflW.tiled l data, hflW.fits l data, hflW.dimensions l data⟩
      | true =>
        obtain ⟨p, hp⟩ : ∃ p, (mixedUnzoom w l).floating = some p := by simp [mixedUnzoom, hzm]
        have hown : p.root.owned.Perm (w.panes.map Pane.id) := by
          rw [Floating.Tree.owned_eq_classes]
          simpa [mixedUnzoom, hzm] using hplainMu.1.members p hp
        have hnd : p.root.owned.Nodup := by
          rw [Floating.Tree.owned_eq_classes]; exact hplainMu.1.unique p hp
        have hst : p.zOrder.Perm (w.panes.map Pane.id) := by
          simpa [mixedUnzoom, hzm] using hplainMu.1.stack p hp
        simpa [plain, hp] using
          ⟨hown, hnd, hst, hplainMu.1.geometry p hp, hplainMu.1.tiled p hp,
            hplainMu.1.fits p hp, hplainMu.1.dimensions p hp⟩
    let rot1 := unzoom (floatWindowWith upd2 fixed)
    have hflRot1 : FloatingOK rot1 := by
      have hpos := Floating.Tree.wf_tiles_pos plain.root hplainInv.2.2.2.2.1
      have hownMap : (plain.root.mapIds rename).owned.Perm (upd2.panes.map Pane.id) := by
        rw [Floating.Tree.mapIds_owned, hupd2Panes]
        exact (hplainInv.1.map rename).trans ((rotateId_map_perm dir hndW).trans hupdPerm.symm)
      have hndMap : (plain.root.mapIds rename).owned.Nodup := by
        rw [Floating.Tree.mapIds_owned]; exact nodup_map_of_injective hinj hplainInv.2.1
      have hstMap : plain.zOrder.Perm (upd2.panes.map Pane.id) := by
        rw [hupd2Panes]; exact hplainInv.2.2.1.trans hupdPerm.symm
      have hbdMap := Floating.Tree.mapIds_bounded plain.root rename hplainInv.2.2.2.1
      have hfitsMap : (plain.root.mapIds rename).geometryFits = true := by
        rw [Floating.Tree.mapIds_geometryFits]; exact hplainInv.2.2.2.2.2.1
      have hposMap := Floating.Tree.mapIds_tiledPos plain.root rename hpos
      constructor <;> intro stored hst <;>
        simp only [rot1, unzoom, floatWindowWith, Option.some.injEq] at hst <;> subst stored
      · rw [← Floating.Tree.owned_eq_classes]; exact hownMap
      · rw [← Floating.Tree.owned_eq_classes]; exact hndMap
      · exact hstMap
      · exact hbdMap
      · intro tree hlv; simp [fixed, rotateMixedLayout] at hlv
      · intro c hc; exact (plain.root.mapIds rename).geometryFits_wf hfitsMap hposMap c hc
      · exact hfitsMap
      · exact hplainInv.2.2.2.2.2.2
    have hrot1Wf : WF rot1.layout.root := by
      change WF upd2.layout.root; rw [hupd2Layout]; exact htiledR updated hupdMem
    have hrot1Ids : rot1.panes.map Pane.id = updated.panes.map Pane.id :=
      congrArg (List.map Pane.id) hupd2Panes
    have hrot1Nd : (rot1.panes.map Pane.id).Nodup := by
      rw [hrot1Ids]; exact windowPaneIds_unique hwfR hupdMem
    by_cases hrez : (w.zoom.isSome && has cmd 'Z') = true
    · simp only [hrez, ite_true]
      by_cases hle : rot1.panes.length ≤ 1
      · have hsame : mixedZoom h (rotateWindow h st inv eff).state rot1 fixed (rezoomTarget w rot1 fixed) kept = rot1 := by
          simp [mixedZoom, hle]
        rw [show (mixedZoom h (rotateWindow h st inv eff).state rot1 fixed (rezoomTarget w rot1 fixed) kept) = rot1 from hsame]
        have hpres := replace_metadata_of_mem (w := rot1) hwfR hupdMem (hupd2Id.trans hupdId.symm)
          { hupd2Valid with } hrot1Ids (congrArg Layout.root hupd2Layout).symm
        refine ⟨(hpres.withKept _).wf hwfR, ?_, ?_, (hpres.withKept _).geometry.allTiled htiledR⟩
        · intro u hu
          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
          change (if old.id == rot1.id then rot1 else old) = u at eq
          split at eq
          · exact eq ▸ hflRot1
          · subst eq
            rename_i hne
            have hneW : old.id ≠ w.id := fun heq => hne (by simp [rot1, unzoom, floatWindowWith, hupd2Id, heq])
            exact (hrot.2.2.1 old oldMem hneW).2 (hotherR old oldMem hneW) |>.1
        · intro u hu
          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
          change (if old.id == rot1.id then rot1 else old) = u at eq
          split at eq
          · subst eq; intro cache hit; simp [rot1, unzoom] at hit
          · subst eq
            rename_i hne
            have hneW : old.id ≠ w.id := fun heq => hne (by simp [rot1, unzoom, floatWindowWith, hupd2Id, heq])
            exact zoomOK_options_frame rfl rfl ((hrot.2.2.1 old oldMem hneW).2 (hotherR old oldMem hneW) |>.2.1)
      · have hmany : 1 < rot1.panes.length := by omega
        let rot2 := mixedZoom h (rotateWindow h st inv eff).state rot1 fixed (rezoomTarget w rot1 fixed) kept
        have hzmWin := mixedZoom_window_invariants_valid (kept := kept) h (rotateWindow h st inv eff).state
          rot1 fixed (rezoomTarget w rot1 fixed)
          rfl hflRot1 { hupd2Valid with } hrot1Wf hmany hrot1Nd
        have hpres := replace_metadata_of_mem (w := rot2) hwfR hupdMem
          ((mixedZoom_id h _ rot1 fixed _).trans (hupd2Id.trans hupdId.symm))
          (mixedZoom_valid h _ rot1 fixed _ { hupd2Valid with })
          ((congrArg (List.map Pane.id) (mixedZoom_ids h _ rot1 fixed _)).trans hrot1Ids)
          ((congrArg Layout.root (mixedZoom_layout h _ rot1 fixed _)).trans (congrArg Layout.root hupd2Layout)).symm
        refine ⟨(hpres.withKept _).wf hwfR, ?_, ?_, (hpres.withKept _).geometry.allTiled htiledR⟩
        · intro u hu
          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
          change (if old.id == rot2.id then rot2 else old) = u at eq
          split at eq
          · exact eq ▸ hzmWin.1
          · subst eq
            rename_i hne
            have hneW : old.id ≠ w.id := fun heq => hne (by
              have : rot2.id = w.id := (mixedZoom_id ..).trans hupd2Id
              simp [this, heq])
            exact (hrot.2.2.1 old oldMem hneW).2 (hotherR old oldMem hneW) |>.1
        · intro u hu
          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
          change (if old.id == rot2.id then rot2 else old) = u at eq
          split at eq
          · exact eq ▸ zoomOK_options_frame hg rfl hzmWin.2
          · subst eq
            rename_i hne
            have hneW : old.id ≠ w.id := fun heq => hne (by
              have : rot2.id = w.id := (mixedZoom_id ..).trans hupd2Id
              simp [this, heq])
            exact zoomOK_options_frame rfl rfl ((hrot.2.2.1 old oldMem hneW).2 (hotherR old oldMem hneW) |>.2.1)
    · simp only [hrez, Bool.false_eq_true, ite_false]
      have hpres := replace_metadata_of_mem (w := rot1) hwfR hupdMem (hupd2Id.trans hupdId.symm)
        { hupd2Valid with } hrot1Ids (congrArg Layout.root hupd2Layout).symm
      refine ⟨(hpres.withKept _).wf hwfR, ?_, ?_, (hpres.withKept _).geometry.allTiled htiledR⟩
      · intro u hu
        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
        change (if old.id == rot1.id then rot1 else old) = u at eq
        split at eq
        · exact eq ▸ hflRot1
        · subst eq
          rename_i hne
          have hneW : old.id ≠ w.id := fun heq => hne (by simp [rot1, unzoom, floatWindowWith, hupd2Id, heq])
          exact (hrot.2.2.1 old oldMem hneW).2 (hotherR old oldMem hneW) |>.1
      · intro u hu
        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
        change (if old.id == rot1.id then rot1 else old) = u at eq
        split at eq
        · subst eq; intro cache hit; simp [rot1, unzoom] at hit
        · subst eq
          rename_i hne
          have hneW : old.id ≠ w.id := fun heq => hne (by simp [rot1, unzoom, floatWindowWith, hupd2Id, heq])
          exact zoomOK_options_frame rfl rfl ((hrot.2.2.1 old oldMem hneW).2 (hotherR old oldMem hneW) |>.2.1)

theorem runFloating_rotate_invariants {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {t : Find.FindState} {w : Window} {l : Floating.Layout} {step : Step}
    (name : textOf (entryName cmd) = "rotate-window")
    (target : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .window = some (t, w))
    (data : w.floating = some l) (live : w ∈ st.windows)
    (wf : WellFormed st) (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let given := floatingTargetGiven g st cmd
  have dispatch : floatTransition g st inv cmd = some (rotateMixed given st inv cmd w l) := by
    unfold floatTransition
    dsimp only
    have h1 : ("rotate-window" == "new-pane") = false := rfl
    have h2 : ("rotate-window" == "break-pane") = false := rfl
    have h3 : (["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
        "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
        "previous-layout"].contains "rotate-window") = true := rfl
    have h4 : (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "rotate-window") = true := rfl
    rw [name, h1, h2, h3, h4]
    simp only [Bool.false_eq_true, Bool.not_true, ite_false, ite_true, beq_self_eq_true,
      target, data, Bind.bind, Option.bind_some, Pure.pure]
    rfl
  unfold runFloatingUnchecked at ran
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property
    (P := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s)
    ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  exact rotateMixed_invariants rfl target data live wf beforeFl beforeZoom beforeTiled

theorem retileFloating_invariants {g h : Given} {st : State} {cmd : Command}
    {w : Window} {l : Floating.Layout} {id : Nat}
    (wf : WellFormed st) (live : w ∈ st.windows)
    (hflW : FloatingOK { w with floating := some l })
    (hfitsRet : l.root.retileFits (fun pid => scrollbarExtra h st w pid) (scrollbarExtra h st w) id = true)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    WellFormed (retileFloating h st cmd w l id).state ∧
      FloatingOKState (retileFloating h st cmd w l id).state ∧
      ZoomOKState g (retileFloating h st cmd w l id).state ∧
      AllTiled (retileFloating h st cmd w l id).state := by
  unfold retileFloating
  simp only [Id.run, Pure.pure]
  cases hlook : l.root.lookup id with
  | none => simp [message]; exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  | some pair =>
    rcases pair with ⟨geom, isFl⟩
    cases isFl with
    | false => simp [message]; exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
    | true =>
      dsimp only
      by_cases hsb : ((scrollbarExtraOption h st w).isNone ||
          !(l.root.retileNeighbourPane id).all (fun pid => (scrollbarExtraOption h st w pid).isSome)) = true
      · simp only [hsb, ite_true, outside]
        exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
      simp only [hsb, Bool.false_eq_true, ite_false]
      have hflId : l.root.isFloat id = true := Floating.Tree.lookup_eq_some_true_iff.mpr ⟨geom, hlook⟩
      have hndRoot : l.root.owned.Nodup := by
        rw [Floating.Tree.owned_eq_classes]; exact hflW.unique l rfl
      have hownW : l.root.owned.Perm (w.panes.map Pane.id) := by
        rw [Floating.Tree.owned_eq_classes]; exact hflW.members l rfl
      have hdims := hflW.dimensions l rfl
      have hpos := Floating.Tree.wf_tiles_pos l.root (hflW.tiled l rfl)
      cases hret : l.root.retile (fun pid => scrollbarExtra h st w pid) (scrollbarExtra h st w) id l.width l.height with
      | none =>
        simp only [rememberFloat, hret, message]
        have hrep := replace_metadata_of_mem
          (w := { unzoom w with floating := some { rememberFloat l id geom with live := none } })
          wf live rfl { wf.windowsValid w live with } rfl rfl
        refine ⟨hrep.wf wf, ?_, ?_, hrep.geometry.allTiled beforeTiled⟩
        · intro u hu
          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
          change (if old.id == w.id then { unzoom w with floating := some { rememberFloat l id geom with live := none } } else old) = u at eq
          split at eq
          · subst eq
            constructor <;> intro stored hst <;>
              simp only [unzoom, rememberFloat, Option.some.injEq] at hst <;> subst stored
            · exact hflW.members l rfl
            · exact hflW.unique l rfl
            · exact hflW.stack l rfl
            · exact hflW.geometry l rfl
            · intro tree hlv; simp at hlv
            · exact hflW.tiled l rfl
            · exact hflW.fits l rfl
            · exact hdims
          · exact eq ▸ beforeFl old oldMem
        · intro u hu
          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
          change (if old.id == w.id then { unzoom w with floating := some { rememberFloat l id geom with live := none } } else old) = u at eq
          split at eq
          · subst eq; intro cache hit; simp [unzoom] at hit
          · exact eq ▸ zoomOK_options_frame rfl rfl (beforeZoom old oldMem)
      | some root' =>
        simp only [rememberFloat, hret]
        have hretSpec := Floating.Tree.retile_wf hret hflId hfitsRet hdims.1 hdims.2
          (hflW.fits l rfl) hpos (hflW.geometry l rfl) hndRoot
        have hfixOwn : (root'.fixOffsets 0 0).owned = root'.owned := by
          rw [Floating.Tree.owned_eq_classes, Floating.Tree.fixOffsets_paneClasses, ← Floating.Tree.owned_eq_classes]
        have hfixBd : (root'.fixOffsets 0 0).Bounded :=
          Floating.Tree.fixOffsets_bounded root' 0 0 hretSpec.2.2.2.1
        have hfixFits : (root'.fixOffsets 0 0).geometryFits = true := by
          rw [Floating.Tree.fixOffsets_geometryFits]; exact hretSpec.2.1
        have hfixTiled : ∀ c, (root'.fixOffsets 0 0).tiles = some c → WF c := by
          intro c hc
          rw [Floating.Tree.fixOffsets_tiles] at hc
          exact hretSpec.2.2.2.2 c hc
        have hidStack : id ∈ l.zOrder :=
          (hflW.stack l rfl).mem_iff.mpr (hownW.mem_iff.mp
            ((Floating.Tree.mem_owned_iff_lookup_isSome l.root id).mpr (by simp [hlook])))
        have hstackPerm : (l.zOrder.erase id ++ [id]).Perm (w.panes.map Pane.id) :=
          (List.perm_append_comm.trans (List.perm_cons_erase hidStack).symm).trans (hflW.stack l rfl)
        have hidMem : id ∈ w.panes.map Pane.id := (hflW.stack l rfl).mem_iff.mp hidStack
        let nextL : Floating.Layout :=
          { rememberFloat l id geom with
            root := root'.fixOffsets 0 0, zOrder := l.zOrder.erase id ++ [id], live := none }
        let fixedL := nextL.fixStatus (Formats.paneStatus (zoomContext h) st w)
        have hflNext : FloatingOK { unzoom w with floating := some fixedL } := by
          constructor <;> intro stored hst <;>
            simp only [unzoom, Option.some.injEq] at hst <;> subst stored
          · dsimp only [fixedL, nextL, Floating.Layout.fixStatus]
            rw [← Floating.Tree.owned_eq_classes, hfixOwn, hretSpec.1]; exact hownW
          · dsimp only [fixedL, nextL, Floating.Layout.fixStatus]
            rw [← Floating.Tree.owned_eq_classes, hfixOwn, hretSpec.1]; exact hndRoot
          · exact hstackPerm
          · exact hfixBd
          · intro tree hlv; simp [fixedL, nextL, rememberFloat, Floating.Layout.fixStatus] at hlv
          · exact hfixTiled
          · exact hfixFits
          · exact hdims
        have hact := floatActivateStep_invariants (g := g) (st := st) (cmd := cmd)
          (w := unzoom w) (l := fixedL) (id := id)
          wf live rfl rfl rfl { wf.windowsValid w live with } hidMem (by simp [unzoom])
          beforeFl beforeZoom beforeTiled hflNext
        exact ⟨hact.1.wf wf, hact.2.1, hact.2.2.1, hact.2.2.2⟩

theorem transferSelect_step_eq (s : State) (t : Find.FindState) (dst : Window) (active : Nat)
    (detached : Bool) (events : State → List String) :
    let res : Step := Id.run do
      let mut current := none
      let mut next := s
      if !detached then
        if let some sess := t.session >>= sessionById next then
          if let some l := sess.links.find? (·.window == dst.id) then
            let l := ((t.link.bind fun ref => linkAt sess ref.index).filter (·.window == dst.id)).getD l
            next := replaceSession next (selectSessionLink sess l.index)
            current := some (linkTarget sess l active)
      return { success next (events next) with current }
    res.state = (if detached then s else
      match t.session >>= sessionById s with
      | none => s
      | some sess => match sess.links.find? (·.window == dst.id) with
        | none => s
        | some l => replaceSession s (selectSessionLink sess
            (((t.link.bind fun ref => linkAt sess ref.index).filter (·.window == dst.id)).getD l).index)) ∧
      res.status = Status.ok := by
  dsimp only [Id.run, Pure.pure]
  cases detached with
  | true => exact ⟨rfl, rfl⟩
  | false =>
    simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    cases hs : t.session >>= sessionById s with
    | none => simp only [hs]; exact ⟨rfl, rfl⟩
    | some sess =>
      simp only [hs]
      cases hl : sess.links.find? (·.window == dst.id) with
      | none => simp only [hl]; exact ⟨rfl, rfl⟩
      | some l => simp only [hl]; exact ⟨rfl, rfl⟩

theorem transferPane_slot_invariants {g h : Given} {st : State} {cmd : Command}
    {t : Find.FindState} {src dst : Window} {p : Pane} {target : Nat}
    (wf : WellFormed st) (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (pm : p ∈ src.panes) (hmemT : target ∈ dst.panes.map Pane.id)
    (hsrcUnz : src.zoom = none) (hdstUnz : dst.zoom = none)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    let backed := addFloatingSlot dst st.nextPane (Layout.insertPane target st.nextPane (has cmd 'b') dst.layout.paneIds)
    let res := transferPane h st cmd t src dst p target backed
    WellFormed res.state ∧ AllTiled res.state ∧
      (res.status ≠ .ok → res.state = st) ∧
      (∀ u ∈ res.state.windows, u.id ≠ src.id → u.id ≠ dst.id →
        u ∈ st.windows ∧ FloatingOK u ∧ ZoomOK g res.state u ∧ WF u.layout.root) ∧
      (res.status = .ok →
        ∃ wd, windowById res.state dst.id = some wd ∧ wd ∈ res.state.windows ∧
          (wd.panes.map Pane.id).Perm
            (if src.id == dst.id then dst.panes.map Pane.id else p.id :: dst.panes.map Pane.id) ∧
          (src.id ≠ dst.id → ∀ ws, windowById res.state src.id = some ws →
            ws ∈ res.state.windows ∧
            ws.panes.map Pane.id = (src.panes.map Pane.id).filter (· != p.id))) := by
  let order0 := Layout.insertPane target st.nextPane (has cmd 'b') dst.layout.paneIds
  let backed := addFloatingSlot dst st.nextPane order0
  have heff := transferPane_effect h cmd t target backed wf sm dm pm
  have hbackedWf : WF backed.root := addFloatingSlot_wf st.nextPane order0 (beforeTiled dst dm)
  have htiledOut : AllTiled (transferPane h st cmd t src dst p target backed).state :=
    (heff.2 (fun _ => hbackedWf)).allTiled beforeTiled
  have hfresh : st.nextPane ∉ dst.layout.root.paneIds := by
    intro hm
    have hv := wf.windowsValid dst dm
    have hmemW : st.nextPane ∈ dst.panes.map Pane.id := by
      rw [hv.paneOrder]; exact hv.paneCells.mem_iff.mpr hm
    have hlt := wf.paneBound st.nextPane (by
      simp only [paneOwners, List.mem_map, List.mem_flatMap]
      obtain ⟨q, hq, hqid⟩ := List.mem_map.mp hmemW
      exact ⟨(q.id, dst.id), ⟨dst, dm, ⟨q, hq, rfl⟩⟩, hqid⟩)
    omega
  have hbackedIds : backed.root.paneIds = dst.layout.root.paneIds ++ [st.nextPane] := by
    simp [backed, addFloatingSlot, ids_node, List.flatMap]
  have hndDst := windowPaneIds_unique wf dm
  have hvDst := wf.windowsValid dst dm
  have hndRootDst : dst.layout.root.paneIds.Nodup :=
    hvDst.paneCells.nodup_iff.mp (hvDst.paneOrder ▸ hndDst)
  have hndBacked : backed.root.paneIds.Nodup := by
    rw [hbackedIds]
    exact (List.perm_append_singleton st.nextPane dst.layout.root.paneIds).nodup_iff.mpr
      (List.nodup_cons.mpr ⟨hfresh, hndRootDst⟩)
  let order := Layout.insertPane target p.id (has cmd 'b') (dst.layout.paneIds.filter (· != p.id))
  let rename := fun i => if i == st.nextPane then p.id else i
  have horderPerm : order.Perm (p.id :: (dst.panes.map Pane.id).filter (· != p.id)) := by
    rw [hvDst.paneOrder]
    exact insertPane_ids _ _ _ _
  by_cases hsame : src.id = dst.id
  · have hsrcEq := same_of_mem_nodup_map wf.windowIds sm dm hsame
    subst src
    have hpMem : p.id ∈ dst.panes.map Pane.id := List.mem_map_of_mem pm
    have hpRoot : p.id ∈ dst.layout.root.paneIds :=
      hvDst.paneCells.mem_iff.mp (hvDst.paneOrder ▸ hpMem)
    have hpermDst : (p.id :: (dst.panes.map Pane.id).filter (· != p.id)).Perm (dst.panes.map Pane.id) := by
      rw [← hndDst.erase_eq_filter (a := p.id)]; exact (List.perm_cons_erase hpMem).symm
    have horderDst : order.Perm (dst.panes.map Pane.id) := horderPerm.trans hpermDst
    cases hkx : ({ backed with paneOrder := some order } : Layout).exec (.kill p.id) with
    | noop =>
      unfold transferPane
      simp only [Id.run, Pure.pure, beq_self_eq_true, ite_true, Bool.true_or]
      rw [show ({ backed with paneOrder := some (Layout.insertPane target p.id (has cmd 'b') (dst.layout.paneIds.filter (· != p.id))) } : Layout).exec (.kill p.id) = .noop from hkx]
      simp only [outside]
      exact ⟨wf, beforeTiled, fun _ => trivial, fun u hu _ _ => ⟨hu, beforeFl u hu, beforeZoom u hu, beforeTiled u hu⟩,
        fun h => by cases h⟩
    | undefined =>
      unfold transferPane
      simp only [Id.run, Pure.pure, beq_self_eq_true, ite_true, Bool.true_or]
      rw [show ({ backed with paneOrder := some (Layout.insertPane target p.id (has cmd 'b') (dst.layout.paneIds.filter (· != p.id))) } : Layout).exec (.kill p.id) = .undefined from hkx]
      simp only [outside]
      exact ⟨wf, beforeTiled, fun _ => trivial, fun u hu _ _ => ⟨hu, beforeFl u hu, beforeZoom u hu, beforeTiled u hu⟩,
        fun h => by cases h⟩
    | done closed =>
      have hclosedIds : closed.root.paneIds = backed.root.paneIds.filter (· != p.id) := by
        unfold Layout.exec Layout.ofOption at hkx
        cases hcell : Tmuxspec.kill p.id backed.root with
        | none => simp [hcell] at hkx
        | some r =>
          simp only [hcell, Option.map_some] at hkx
          injection hkx with heq
          subst heq
          exact (kill_exact backed.root hndBacked hcell).2
      have hneNext : st.nextPane ≠ p.id := fun heq => hfresh (heq ▸ hpRoot)
      have hcellsPerm : order.Perm ((closed.root.mapPaneIds rename).paneIds) := by
        rw [ids_mapPaneIds, hclosedIds, hbackedIds, List.filter_append]
        have hfiltNext : [st.nextPane].filter (· != p.id) = [st.nextPane] := by
          simp [bne_iff_ne.mpr hneNext]
        rw [hfiltNext, List.map_append]
        have hmapLeft : (dst.layout.root.paneIds.filter (· != p.id)).map rename =
            dst.layout.root.paneIds.filter (· != p.id) := by
          conv => rhs; rw [← List.map_id (l := dst.layout.root.paneIds.filter (· != p.id))]
          apply List.map_congr_left
          intro x hx
          have hxin := (List.mem_filter.mp hx).1
          have hne : x ≠ st.nextPane := fun heq => hfresh (heq ▸ hxin)
          simp [rename, hne]
        rw [hmapLeft]
        simp only [List.map_cons, List.map_nil, rename, beq_self_eq_true, ite_true]
        have h1 := List.perm_append_singleton p.id (dst.layout.root.paneIds.filter (· != p.id))
        have h2 : (dst.panes.map Pane.id).filter (· != p.id) |>.Perm (dst.layout.root.paneIds.filter (· != p.id)) := by
          rw [hvDst.paneOrder]; exact hvDst.paneCells.filter _
        exact horderPerm.trans ((h2.cons p.id).trans h1.symm)
      let lay : Layout := { closed with root := closed.root.mapPaneIds rename, paneOrder := some order, next := dst.layout.next }
      have hbase : (transferLayoutPane dst (manualRefit h st dst lay) p target (has cmd 'b')).Valid :=
        moveDestination_valid hvDst
          (by simpa [lay, manualRefit_paneOrder, Layout.paneIds] using horderPerm)
          (by rw [manualRefit_ids]; simpa [lay, manualRefit_paneOrder, Layout.paneIds] using hcellsPerm)
      let upd := transferLayoutPane dst (manualRefit h st dst lay) p target (has cmd 'b')
      have hupdPerm : (upd.panes.map Pane.id).Perm (dst.panes.map Pane.id) := by
        simpa only [upd, transferLayoutPane_ids, hvDst.paneOrder, order] using horderDst
      have hinc : p.id ∈ upd.panes.map Pane.id := hupdPerm.mem_iff.mpr hpMem
      let pair := if transferKeepsFocus cmd dst p.id then (st, upd) else activate st upd p.id
      have hnewValid : pair.2.Valid := by
        dsimp only [pair]; split; exact hbase; exact activate_valid hbase hinc
      have hnewId : pair.2.id = dst.id := by
        dsimp only [pair]; split; rfl; exact activate_id ..
      have hnewIds : (pair.2.panes.map Pane.id).Perm (dst.panes.map Pane.id) := by
        dsimp only [pair]; split; exact hupdPerm; rw [activate_ids]; exact hupdPerm
      have hwfMid : WellFormed pair.1 := by
        dsimp only [pair]; split; exact wf; exact activate_wf upd p.id wf
      have hdstMid : dst ∈ pair.1.windows := by
        dsimp only [pair]; split; exact dm; rw [activate_windows]; exact dm
      have hwfRep : WellFormed (replaceWindow pair.1 pair.2) :=
        replaceWindow_samePanes_wellFormed hwfMid hnewValid fun old ho hi => by
          have eq := same_of_mem_nodup_map hwfMid.windowIds ho hdstMid (hi.trans hnewId)
          subst old; exact hnewIds
      have hreparentEq : Options.reparentPane (replaceWindow pair.1 pair.2).options p.id dst.id =
          (replaceWindow pair.1 pair.2).options := by
        have hoptMid : pair.1.options = st.options := by
          dsimp only [pair]; split; rfl; exact activate_options ..
        change Options.reparentPane pair.1.options p.id dst.id = pair.1.options
        rw [hoptMid]
        exact reparentSame_options wf dm hpMem
      have hwfBase : WellFormed { replaceWindow pair.1 pair.2 with options := Options.reparentPane (replaceWindow pair.1 pair.2).options p.id dst.id } := by
        rw [hreparentEq]; exact hwfRep
      let st1 := { replaceWindow pair.1 pair.2 with options := Options.reparentPane (replaceWindow pair.1 pair.2).options p.id dst.id }
      have hst1Win : st1.windows = (replaceWindow pair.1 pair.2).windows := rfl
      have hst1Opt : st1.options = st.options := by
        have hoptMid : pair.1.options = st.options := by
          dsimp only [pair]; split; rfl; exact activate_options ..
        dsimp only [st1]; rw [hreparentEq]; exact hoptMid
      have hselWf := transfer_select_wellFormed (st := st1) (t := t) (dst := dst) (detached := has cmd 'd') hwfBase
      let finState := if has cmd 'd' then st1 else
        match t.session >>= sessionById st1 with
        | none => st1
        | some s =>
          match s.links.find? (·.window == dst.id) with
          | none => st1
          | some l => replaceSession st1 (selectSessionLink s
              (((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).getD l).index)
      have hfinWin : finState.windows = st1.windows := by
        dsimp only [finState]
        cases has cmd 'd' with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hs : t.session >>= sessionById st1 with
          | none => simp only [hs]
          | some s =>
            simp only [hs]
            cases hl : s.links.find? (·.window == dst.id) with
            | none => simp only [hl]
            | some l => simp only [hl]; rfl
      have hfinOpt : finState.options = st.options := by
        dsimp only [finState]
        cases has cmd 'd' with
        | true => exact hst1Opt
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hs : t.session >>= sessionById st1 with
          | none => simp only [hs]; exact hst1Opt
          | some s =>
            simp only [hs]
            cases hl : s.links.find? (·.window == dst.id) with
            | none => simp only [hl]; exact hst1Opt
            | some l => simp only [hl]; exact hst1Opt
      have hstepEq : (transferPane h st cmd t dst dst p target backed).state = finState ∧
          (transferPane h st cmd t dst dst p target backed).status = Status.ok := by
        unfold transferPane
        simp only [Id.run, Pure.pure, beq_self_eq_true, ite_true, Bool.true_or,
          Bool.not_true, Bool.false_and]
        rw [show ({ backed with paneOrder := some (Layout.insertPane target p.id (has cmd 'b') (dst.layout.paneIds.filter (· != p.id))) } : Layout).exec (.kill p.id) = .done closed from hkx]
        exact transferSelect_step_eq st1 t dst pair.2.focus.active (has cmd 'd') (fun _ =>
          (["window-layout-changed"] ++
            (if !true && (none : Option Window).isSome && dst.focus.active == p.id then ["window-pane-changed"] else []) ++
            (if !transferKeepsFocus cmd dst p.id && dst.focus.active != p.id then ["window-pane-changed"] else []) ++ ["pane-moved"] ++
            ["window-layout-changed"]) ++ ["window-layout-changed"])
      dsimp only
      rw [hstepEq.1, hstepEq.2]
      refine ⟨hselWf, hstepEq.1 ▸ htiledOut, fun h => absurd rfl h, ?_, ?_⟩
      · intro u hu _ hne
        rw [hfinWin, hst1Win] at hu
        obtain ⟨orig, origMem, eq⟩ := List.mem_map.mp hu
        have hpairWin : pair.1.windows = st.windows := by
          dsimp only [pair]; split; rfl; exact activate_windows ..
        rw [hpairWin] at origMem
        change (if orig.id == pair.2.id then pair.2 else orig) = u at eq
        split at eq
        · subst eq; exact absurd hnewId hne
        · subst eq
          exact ⟨origMem, beforeFl orig origMem, zoomOK_options_frame rfl hfinOpt.symm (beforeZoom orig origMem),
            beforeTiled orig origMem⟩
      · intro _
        have hnewIn : pair.2 ∈ finState.windows := by
          rw [hfinWin, hst1Win]
          exact List.mem_map.mpr ⟨dst, hdstMid, by simp [hnewId]⟩
        have hfindNew : windowById finState dst.id = some pair.2 := by
          rw [← hnewId]; exact windowById_of_mem hselWf hnewIn
        exact ⟨pair.2, hfindNew, hnewIn, by simpa using hnewIds, fun h => absurd rfl h⟩
  · have hbfSD : (src.id == dst.id) = false := beq_eq_false_iff_ne.mpr hsame
    have hnotHere : p.id ∉ dst.panes.map Pane.id := fun hit =>
      hsame (congrArg Window.id (paneWindow_unique wf sm dm (List.mem_map_of_mem pm) hit))
    have hcellsPerm : order.Perm (backed.root.mapPaneIds rename).paneIds := by
      rw [ids_mapPaneIds, hbackedIds, List.map_append]
      have hmapLeft : dst.layout.root.paneIds.map rename = dst.layout.root.paneIds := by
        conv => rhs; rw [← List.map_id (l := dst.layout.root.paneIds)]
        apply List.map_congr_left
        intro x hx
        have hne : x ≠ st.nextPane := fun heq => hfresh (heq ▸ hx)
        simp [rename, hne]
      rw [hmapLeft]
      simp only [List.map_cons, List.map_nil, rename, beq_self_eq_true, ite_true]
      have h1 := List.perm_append_singleton p.id dst.layout.root.paneIds
      rw [filter_keep_other hnotHere] at horderPerm
      exact horderPerm.trans ((hvDst.paneOrder ▸ hvDst.paneCells).cons p.id |>.trans h1.symm)
    let lay : Layout := { backed with root := backed.root.mapPaneIds rename, paneOrder := some order, next := dst.layout.next }
    have hbase : (transferLayoutPane dst (manualRefit h st dst lay) p target (has cmd 'b')).Valid :=
      moveDestination_valid hvDst
        (by simpa [lay, manualRefit_paneOrder, Layout.paneIds] using horderPerm)
        (by rw [manualRefit_ids]; simpa [lay, manualRefit_paneOrder, Layout.paneIds] using hcellsPerm)
    let upd := transferLayoutPane dst (manualRefit h st dst lay) p target (has cmd 'b')
    have hupdPerm : (upd.panes.map Pane.id).Perm (p.id :: dst.panes.map Pane.id) := by
      rw [hbase.paneOrder]
      have hpo : upd.layout.paneIds = order := by
        change upd.panes.map Pane.id = order
        simp only [upd, transferLayoutPane_ids, hvDst.paneOrder, order]
      rw [hpo]
      simpa [filter_keep_other hnotHere] using horderPerm
    have hinc : p.id ∈ upd.panes.map Pane.id := hupdPerm.mem_iff.mpr (by simp)
    let remOpt := if src.panes.length == 1 then none else removeTiledPane src p.id
    by_cases hfail : (remOpt.isNone && src.panes.length != 1) = true
    · have hresEq : transferPane h st cmd t src dst p target backed = outside st "move source layout" := by
        unfold transferPane
        simp only [Id.run, Pure.pure, hbfSD, Bool.false_eq_true, ite_false, Bool.false_or,
          Bool.not_false, Bool.true_and]
        change (if (remOpt.isNone && src.panes.length != 1) = true then outside st "move source layout" else _) = _
        rw [ite_eq_left hfail]
      dsimp only
      rw [hresEq]
      exact ⟨wf, beforeTiled, fun _ => rfl, fun u hu _ _ => ⟨hu, beforeFl u hu, beforeZoom u hu, beforeTiled u hu⟩,
        fun h => by cases h⟩
    · by_cases hmiss : (remOpt.any fun old => (scrollbarExtraOption h st old).isNone) = true
      · have hresEq : transferPane h st cmd t src dst p target backed =
            outside st ScrollbarGeometry.missingReason := by
          cases hro : remOpt with
          | none => simp [hro] at hmiss
          | some old =>
            have hsb : (scrollbarExtraOption h st old).isNone = true := by simpa [hro] using hmiss
            unfold transferPane
            simp only [Id.run, Pure.pure, hbfSD, Bool.false_eq_true, ite_false, Bool.false_or,
              Bool.not_false, Bool.true_and]
            generalize hremVal : (if src.panes.length == 1 then none else removeTiledPane src p.id) = remVal
            have hEq : remVal = remOpt := hremVal.symm
            rw [hEq, ite_eq_right hfail]
            simp only [hro, hsb, ite_true]
        dsimp only
        rw [hresEq]
        exact ⟨wf, beforeTiled, fun _ => rfl, fun u hu _ _ => ⟨hu, beforeFl u hu, beforeZoom u hu, beforeTiled u hu⟩,
          fun h => by cases h⟩
      let remRefit := remOpt.map fun old => { old with layout := manualRefit h st old old.layout }
      let pair := if transferKeepsFocus cmd dst p.id then (st, upd) else activate st upd p.id
      have hnewValid : pair.2.Valid := by
        dsimp only [pair]; split; exact hbase; exact activate_valid hbase hinc
      have hnewId : pair.2.id = dst.id := by
        dsimp only [pair]; split; rfl; exact activate_id ..
      have hnewIds : pair.2.panes.map Pane.id = upd.panes.map Pane.id := by
        dsimp only [pair]; split; rfl; exact activate_ids ..
      have hwfMid : WellFormed pair.1 := by
        dsimp only [pair]; split; exact wf; exact activate_wf upd p.id wf
      have hpairWin : pair.1.windows = st.windows := by
        dsimp only [pair]; split; rfl; exact activate_windows ..
      have hpairOpt : pair.1.options = st.options := by
        dsimp only [pair]; split; rfl; exact activate_options ..
      have hsmMid : src ∈ pair.1.windows := hpairWin.symm ▸ sm
      have hdmMid : dst ∈ pair.1.windows := hpairWin.symm ▸ dm
      have hwfBase : WellFormed
          { (match remRefit with
            | none => destroyWindow h (replaceWindow (clearPaneMark pair.1 p.id) pair.2) { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
            | some old => replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2) old) with
            options := Options.reparentPane
              (match remRefit with
              | none => destroyWindow h (replaceWindow (clearPaneMark pair.1 p.id) pair.2) { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
              | some old => replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2) old).options p.id dst.id } := by
        dsimp only [remRefit]
        cases hro : remOpt with
        | none =>
          simp only [Option.map_none]
          have hsolo : src.panes.length = 1 := by
            by_cases h1 : src.panes.length = 1
            · exact h1
            · have hne : (src.panes.length != 1) = true := bne_iff_ne.mpr h1
              simp [hro, hne] at hfail
          obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hsolo
          have hpq : p = q := by rw [hq, List.mem_singleton] at pm; exact pm
          subst hpq
          exact relocateLast_wellFormed hwfMid hsmMid hdmMid hq hsame hnewId hnewValid
            (by rw [hnewIds]; exact hupdPerm)
        | some old =>
          simp only [Option.map_some]
          have hmore : src.panes.length ≠ 1 := by
            intro h1; simp [remOpt, h1] at hro
          have hremEq : removeTiledPane src p.id = some old := by
            simpa [remOpt, beq_eq_false_iff_ne.mpr hmore] using hro
          have hnonempty : (src.panes.map Pane.id).filter (· != p.id) ≠ [] := by
            intro he
            have hndS := windowPaneIds_unique wf sm
            have hperm := List.perm_cons_erase (List.mem_map_of_mem (f := Pane.id) pm)
            rw [hndS.erase_eq_filter (a := p.id), he] at hperm
            have hlen := hperm.length_eq
            simp at hlen
            exact hmore hlen
          let baseCore := replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2) old
          let baseNext := { baseCore with options := Options.reparentPane baseCore.options p.id dst.id }
          have baseWf : WellFormed baseNext :=
            relocateKept_wellFormed (g := h) hwfMid hsmMid hdmMid pm hsame hremEq hnonempty
              hnewId hnewValid (by rw [hnewIds]; exact hupdPerm)
          have oldValid : old.Valid :=
            (removeTiledPane_valid (hwfMid.windowsValid src hsmMid)
              (window_pane_ids_nodup hwfMid hsmMid) hnonempty hremEq).1
          let refitted : Window := { old with layout := manualRefit h st old old.layout }
          have refitValid : refitted.Valid := by
            have hIds : refitted.layout.root.paneIds = old.layout.root.paneIds := manualRefit_ids ..
            have hOrder : refitted.layout.paneIds = old.layout.paneIds := by
              change refitted.layout.paneOrder.getD refitted.layout.root.paneIds =
                old.layout.paneOrder.getD old.layout.root.paneIds
              rw [show refitted.layout.paneOrder = old.layout.paneOrder from manualRefit_paneOrder .., hIds]
            exact ⟨hIds.symm ▸ oldValid.layoutHasPane, hOrder.symm ▸ oldValid.paneOrder,
              hOrder.symm ▸ hIds.symm ▸ oldValid.paneCells, oldValid.activePane, oldValid.lastPanes⟩
          let refitCore := replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2) refitted
          let refitNext := { refitCore with options := Options.reparentPane refitCore.options p.id dst.id }
          have eqNext : refitNext = replaceWindow baseNext refitted := by
            simp only [refitNext, refitCore, baseNext, baseCore, replaceWindow, List.map_map, Function.comp_def]
            congr 1
            apply List.map_congr_left
            intro w _
            cases h1 : (if w.id == pair.2.id then pair.2 else w).id == old.id <;>
              simp only [refitted, h1, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true]
          change WellFormed refitNext
          rw [eqNext]
          have oldMem : old ∈ baseNext.windows := by
            simp only [baseNext, baseCore, replaceWindow, List.mem_map]
            refine ⟨if src.id == pair.2.id then pair.2 else src,
              ⟨src, by simpa [clearPaneMark] using hsmMid, rfl⟩, ?_⟩
            have ne : old.id ≠ pair.2.id := fun eq => hsame ((removeTiledPane_key hremEq).symm.trans (eq.trans hnewId))
            have key : src.id = old.id := (removeTiledPane_key hremEq).symm
            simp [key, ne]
          apply replaceWindow_samePanes_wellFormed baseWf refitValid
          intro w hw eq
          have same := same_of_mem_nodup_map baseWf.windowIds hw oldMem eq
          subst w
          exact .refl _
      let st1 := { (match remRefit with
        | none => destroyWindow h (replaceWindow (clearPaneMark pair.1 p.id) pair.2) { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
        | some old => replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2) old) with
        options := Options.reparentPane
          (match remRefit with
          | none => destroyWindow h (replaceWindow (clearPaneMark pair.1 p.id) pair.2) { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
          | some old => replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2) old).options p.id dst.id }
      have hselWf := transfer_select_wellFormed (st := st1) (t := t) (dst := dst) (detached := has cmd 'd') hwfBase
      let finState := if has cmd 'd' then st1 else
        match t.session >>= sessionById st1 with
        | none => st1
        | some s =>
          match s.links.find? (·.window == dst.id) with
          | none => st1
          | some l => replaceSession st1 (selectSessionLink s
              (((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).getD l).index)
      have hfinWin : finState.windows = st1.windows := by
        dsimp only [finState]
        cases has cmd 'd' with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hs : t.session >>= sessionById st1 with
          | none => simp only [hs]
          | some s =>
            simp only [hs]
            cases hl : s.links.find? (·.window == dst.id) with
            | none => simp only [hl]
            | some l => simp only [hl]; rfl
      have hfinOpt : finState.options = st1.options := by
        dsimp only [finState]
        cases has cmd 'd' with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hs : t.session >>= sessionById st1 with
          | none => simp only [hs]
          | some s =>
            simp only [hs]
            cases hl : s.links.find? (·.window == dst.id) with
            | none => simp only [hl]
            | some l => simp only [hl]; rfl
      have hstepEq : (transferPane h st cmd t src dst p target backed).state = finState ∧
          (transferPane h st cmd t src dst p target backed).status = Status.ok := by
        unfold transferPane
        simp only [Id.run, Pure.pure, hbfSD, Bool.false_eq_true, ite_false, Bool.false_or,
          Bool.not_false, Bool.true_and]
        generalize hremVal : (if src.panes.length == 1 then none else removeTiledPane src p.id) = remVal
        have hEq : remVal = remOpt := hremVal.symm
        rw [hEq, ite_eq_right hfail]
        cases hro : remOpt with
        | none =>
          let baseSt := { destroyWindow h (replaceWindow (clearPaneMark pair.1 p.id) pair.2)
              { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp } with
            options := Options.reparentPane
              (destroyWindow h (replaceWindow (clearPaneMark pair.1 p.id) pair.2)
                { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }).options
              p.id dst.id }
          have hSt1 : st1 = baseSt := by simp [st1, remRefit, hro, baseSt]
          dsimp only [finState]
          rw [hSt1]
          simp only [Option.map_none]
          cases hd : has cmd 'd' with
          | true =>
            simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, success]
            exact ⟨rfl, trivial⟩
          | false =>
            simp only [hd, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
            cases hs : t.session >>= sessionById baseSt with
            | none =>
              simp only [hs, success]
              exact ⟨rfl, trivial⟩
            | some s =>
              simp only [hs]
              cases hl : s.links.find? (·.window == dst.id) with
              | none =>
                simp only [hl, success]
                exact ⟨rfl, trivial⟩
              | some l =>
                simp only [hl, success]
                exact ⟨rfl, trivial⟩
        | some old =>
          have hsb : (scrollbarExtraOption h st old).isNone = false := by
            cases h0 : (scrollbarExtraOption h st old).isNone with
            | false => rfl
            | true => exact False.elim (hmiss (by simp [hro, h0]))
          let baseSt := { replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2)
              { old with layout := manualRefit h st old old.layout } with
            options := Options.reparentPane
              (replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2)
                { old with layout := manualRefit h st old old.layout }).options
              p.id dst.id }
          have hSt1 : st1 = baseSt := by simp [st1, remRefit, hro, baseSt]
          dsimp only [finState]
          rw [hSt1]
          simp only [hsb, Bool.false_eq_true, ite_false, Option.map_some]
          cases hd : has cmd 'd' with
          | true =>
            simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, success]
            exact ⟨rfl, trivial⟩
          | false =>
            simp only [hd, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
            cases hs : t.session >>= sessionById baseSt with
            | none =>
              simp only [hs, success]
              exact ⟨rfl, trivial⟩
            | some s =>
              simp only [hs]
              cases hl : s.links.find? (·.window == dst.id) with
              | none =>
                simp only [hl, success]
                exact ⟨rfl, trivial⟩
              | some l =>
                simp only [hl, success]
                exact ⟨rfl, trivial⟩
      have hselPs (u : Window) (hneS : u.id ≠ src.id) :
          Formats.paneStatus (zoomContext g) finState u = Formats.paneStatus (zoomContext g) st u := by
        have h1 : Formats.paneStatus (zoomContext g) finState u =
            Formats.paneStatus (zoomContext g) st1 u := by
          apply paneStatus_windowTree_eq <;> rw [hfinOpt]
        rw [h1]
        cases hro : remRefit with
        | none =>
          have hst1Eq : st1 = { destroyWindow h (replaceWindow (clearPaneMark pair.1 p.id) pair.2)
              { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp } with
            options := Options.reparentPane
              (destroyWindow h (replaceWindow (clearPaneMark pair.1 p.id) pair.2)
                { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp }).options
              p.id dst.id } := by simp [st1, hro]
          rw [hst1Eq, paneStatus_reparentPane]
          have h3 := destroyWindow_paneStatus (zoomContext g) h (replaceWindow (clearPaneMark pair.1 p.id) pair.2)
            { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp } u hneS
          have h4 : Formats.paneStatus (zoomContext g) (replaceWindow (clearPaneMark pair.1 p.id) pair.2) u =
              Formats.paneStatus (zoomContext g) st u := by
            apply paneStatus_windowTree_eq <;> simp [replaceWindow, clearPaneMark, hpairOpt]
          exact h3.trans h4
        | some old =>
          have hst1Eq : st1 = { replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2) old with
            options := Options.reparentPane
              (replaceWindow (replaceWindow (clearPaneMark pair.1 p.id) pair.2) old).options p.id dst.id } := by
            simp [st1, hro]
          rw [hst1Eq, paneStatus_reparentPane]
          apply paneStatus_windowTree_eq <;> simp [replaceWindow, clearPaneMark, hpairOpt]
      dsimp only
      rw [hstepEq.1, hstepEq.2]
      refine ⟨hselWf, hstepEq.1 ▸ htiledOut, fun h => absurd rfl h, ?_, ?_⟩
      · intro u hu hneS hneD
        rw [hfinWin] at hu
        have huMem : u ∈ st.windows := by
          dsimp only [st1, remRefit] at hu
          cases hro : remOpt with
          | none =>
            simp only [hro, Option.map_none] at hu
            have hsub := (destroyWindow_windows_sub h _ { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp } u hu).1
            obtain ⟨orig, origMem, eq⟩ := List.mem_map.mp hsub
            have horigMem : orig ∈ st.windows := hpairWin ▸ origMem
            change (if orig.id == pair.2.id then pair.2 else orig) = u at eq
            split at eq
            · subst eq; exact absurd hnewId hneD
            · subst eq; exact horigMem
          | some old =>
            simp only [hro, Option.map_some] at hu
            have hmore : src.panes.length ≠ 1 := fun h1 => by simp [remOpt, h1] at hro
            have hremEq : removeTiledPane src p.id = some old := by
              simpa [remOpt, beq_eq_false_iff_ne.mpr hmore] using hro
            have holdId : old.id = src.id := by
              unfold removeTiledPane at hremEq
              cases hkx : src.layout.exec (.kill p.id) <;> simp [hkx] at hremEq
              cases hremEq; rfl
            obtain ⟨mid, midMem, eq1⟩ := List.mem_map.mp hu
            change (if mid.id == old.id then { old with layout := manualRefit h st old old.layout } else mid) = u at eq1
            split at eq1
            · subst eq1; exact absurd holdId hneS
            · subst eq1
              obtain ⟨orig, origMem, eq2⟩ := List.mem_map.mp midMem
              have horigMem : orig ∈ st.windows := hpairWin ▸ origMem
              change (if orig.id == pair.2.id then pair.2 else orig) = mid at eq2
              split at eq2
              · subst eq2; exact absurd hnewId hneD
              · subst eq2; exact horigMem
        exact ⟨huMem, beforeFl u huMem, zoomOK_paneStatus_frame (hselPs u hneS).symm (beforeZoom u huMem),
          beforeTiled u huMem⟩
      · intro _
        have hnewIn : pair.2 ∈ finState.windows := by
          rw [hfinWin]
          dsimp only [st1, remRefit]
          have h1 : pair.2 ∈ (replaceWindow (clearPaneMark pair.1 p.id) pair.2).windows :=
            List.mem_map.mpr ⟨dst, hdmMid, by simp [hnewId]⟩
          cases hro : remOpt with
          | none =>
            simp only [Option.map_none, destroyWindow, reconcileLinks, removeWindow, List.mem_filter]
            exact ⟨h1, bne_iff_ne.mpr (by rw [hnewId]; exact Ne.symm hsame)⟩
          | some old =>
            simp only [Option.map_some]
            have hmore : src.panes.length ≠ 1 := fun h1 => by simp [remOpt, h1] at hro
            have hremEq : removeTiledPane src p.id = some old := by
              simpa [remOpt, beq_eq_false_iff_ne.mpr hmore] using hro
            have holdId : old.id = src.id := by
              unfold removeTiledPane at hremEq
              cases hkx : src.layout.exec (.kill p.id) <;> simp [hkx] at hremEq
              cases hremEq; rfl
            exact List.mem_map.mpr ⟨pair.2, h1, by simp [hnewId, holdId, beq_eq_false_iff_ne.mpr (Ne.symm hsame)]⟩
        have hfindNew : windowById finState dst.id = some pair.2 := by
          rw [← hnewId]; exact windowById_of_mem hselWf hnewIn
        refine ⟨pair.2, hfindNew, hnewIn, by simp only [hbfSD, Bool.false_eq_true, ite_false]; rw [hnewIds]; exact hupdPerm, ?_⟩
        intro _ ws hwsFind
        have hwsMem := List.mem_of_find?_eq_some hwsFind
        refine ⟨hwsMem, ?_⟩
        cases hro : remOpt with
        | none =>
          exfalso
          rw [hfinWin] at hwsMem
          dsimp only [st1, remRefit] at hwsMem
          simp only [hro, Option.map_none] at hwsMem
          exact (destroyWindow_windows_sub h _ { src with panes := [], tiledZOrder := none, tiledOrderValid := by simp } ws hwsMem).2 (windowById_key hwsFind)
        | some old =>
          have hmore : src.panes.length ≠ 1 := fun h1 => by simp [remOpt, h1] at hro
          have hremEq : removeTiledPane src p.id = some old := by
            simpa [remOpt, beq_eq_false_iff_ne.mpr hmore] using hro
          have hnonempty : (src.panes.map Pane.id).filter (· != p.id) ≠ [] := by
            intro he
            have hndS := windowPaneIds_unique wf sm
            have hperm := List.perm_cons_erase (List.mem_map_of_mem (f := Pane.id) pm)
            rw [hndS.erase_eq_filter (a := p.id), he] at hperm
            have hlen := hperm.length_eq
            simp at hlen
            exact hmore hlen
          have ⟨holdId, _, holdIds, _⟩ := removeTiledPane_spec (wf.windowsValid src sm)
            (windowPaneIds_unique wf sm) (beforeTiled src sm) hnonempty hremEq
          let refitted : Window := { old with layout := manualRefit h st old old.layout }
          have holdIn : refitted ∈ finState.windows := by
            rw [hfinWin]; dsimp only [st1, remRefit]; simp only [hro, Option.map_some]
            have hsrcIn1 : src ∈ (replaceWindow (clearPaneMark pair.1 p.id) pair.2).windows :=
              List.mem_map.mpr ⟨src, hsmMid, by simp [hnewId, beq_eq_false_iff_ne.mpr hsame]⟩
            exact List.mem_map.mpr ⟨src, hsrcIn1, by simp [refitted, holdId]⟩
          have hwsEq := same_of_mem_nodup_map hselWf.windowIds holdIn hwsMem (holdId.trans (windowById_key hwsFind).symm)
          rw [← hwsEq]
          exact holdIds

theorem transferPaneGrouped_slot_invariants {g h : Given} {st : State} {cmd : Command}
    {t : Find.FindState} {src dst : Window} {p : Pane} {target : Nat}
    (wf : WellFormed st) (hgok : Groups.GroupsOK st) (hsync : Groups.Synchronized st)
    (hsafe : Groups.SafeGroupedKill h st)
    (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (pm : p ∈ src.panes) (hmemT : target ∈ dst.panes.map Pane.id)
    (hsrcUnz : src.zoom = none) (hdstUnz : dst.zoom = none)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    let backed := addFloatingSlot dst st.nextPane (Layout.insertPane target st.nextPane (has cmd 'b') dst.layout.paneIds)
    let res := transferPaneGrouped h st cmd t src dst p target backed
    WellFormed res.state ∧ AllTiled res.state ∧
      (res.status ≠ .ok → res.state = st) ∧
      (∀ u ∈ res.state.windows, u.id ≠ src.id → u.id ≠ dst.id →
        u ∈ st.windows ∧ FloatingOK u ∧ ZoomOK g res.state u ∧ WF u.layout.root) ∧
      (res.status = .ok →
        ∃ wd, windowById res.state dst.id = some wd ∧ wd ∈ res.state.windows ∧
          (wd.panes.map Pane.id).Perm
            (if src.id == dst.id then dst.panes.map Pane.id else p.id :: dst.panes.map Pane.id) ∧
          (src.id ≠ dst.id → ∀ ws, windowById res.state src.id = some ws →
            ws ∈ res.state.windows ∧
            ws.panes.map Pane.id = (src.panes.map Pane.id).filter (· != p.id))) := by
  let order0 := Layout.insertPane target st.nextPane (has cmd 'b') dst.layout.paneIds
  let backed := addFloatingSlot dst st.nextPane order0
  dsimp only
  unfold transferPaneGrouped
  simp only [Id.run, Pure.pure]
  by_cases plain : (src.id == dst.id || src.panes.length != 1) = true
  · simp only [plain, ite_true]
    exact transferPane_slot_invariants wf sm dm pm hmemT hsrcUnz hdstUnz beforeFl beforeZoom beforeTiled
  · simp only [plain, Bool.false_eq_true, ite_false]
    have hsame : src.id ≠ dst.id := fun heq => plain (by simp [heq])
    have hbfSD : (src.id == dst.id) = false := beq_eq_false_iff_ne.mpr hsame
    have hbackedWf : WF backed.root := addFloatingSlot_wf st.nextPane order0 (beforeTiled dst dm)
    have hfresh : st.nextPane ∉ dst.layout.root.paneIds := by
      intro hm
      have hv := wf.windowsValid dst dm
      have hmemW : st.nextPane ∈ dst.panes.map Pane.id := by
        rw [hv.paneOrder]; exact hv.paneCells.mem_iff.mpr hm
      have hlt := wf.paneBound st.nextPane (by
        simp only [paneOwners, List.mem_map, List.mem_flatMap]
        obtain ⟨q, hq, hqid⟩ := List.mem_map.mp hmemW
        exact ⟨(q.id, dst.id), ⟨dst, dm, ⟨q, hq, rfl⟩⟩, hqid⟩)
      omega
    have hbackedIds : backed.root.paneIds = dst.layout.root.paneIds ++ [st.nextPane] := by
      simp [backed, addFloatingSlot, ids_node, List.flatMap]
    have hvDst := wf.windowsValid dst dm
    let order := Layout.insertPane target p.id (has cmd 'b') (dst.layout.paneIds.filter (· != p.id))
    let rename := fun i => if i == st.nextPane then p.id else i
    have horderPerm : order.Perm (p.id :: (dst.panes.map Pane.id).filter (· != p.id)) := by
      rw [hvDst.paneOrder]
      exact insertPane_ids _ _ _ _
    have hnotHere : p.id ∉ dst.panes.map Pane.id := fun hit =>
      hsame (congrArg Window.id (paneWindow_unique wf sm dm (List.mem_map_of_mem pm) hit))
    have hcellsPerm : order.Perm (backed.root.mapPaneIds rename).paneIds := by
      rw [ids_mapPaneIds, hbackedIds, List.map_append]
      have hmapLeft : dst.layout.root.paneIds.map rename = dst.layout.root.paneIds := by
        conv => rhs; rw [← List.map_id (l := dst.layout.root.paneIds)]
        apply List.map_congr_left
        intro x hx
        have hne : x ≠ st.nextPane := fun heq => hfresh (heq ▸ hx)
        simp [rename, hne]
      rw [hmapLeft]
      simp only [List.map_cons, List.map_nil, rename, beq_self_eq_true, ite_true]
      have h1 := List.perm_append_singleton p.id dst.layout.root.paneIds
      rw [filter_keep_other hnotHere] at horderPerm
      exact horderPerm.trans ((hvDst.paneOrder ▸ hvDst.paneCells).cons p.id |>.trans h1.symm)
    let lay : Layout := { backed with root := backed.root.mapPaneIds rename, paneOrder := some order, next := dst.layout.next }
    let base := clearPaneMark st p.id
    have wfBase : WellFormed base :=
      (clearPaneMark_preserves st p.id).wf wf
    have baseSafe : Groups.SafeGroupedKill h base := clearPaneMark_safeGroupedKill p.id hsafe
    have selProp :
        let triple := if has cmd 'd' then (base, [], none) else
          match t.session >>= sessionById base with
          | none => (base, [], none)
          | some s =>
            match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
                (fun () => s.links.find? (·.window == dst.id)) with
            | none => (base, [], none)
            | some l =>
              let (next, evs) := Groups.selectSlot base s l.index
              (next, evs, some s.id)
        GroupStateWF triple.1 ∧ Groups.SafeGroupedKill h triple.1 ∧ WindowsOptsSub st triple.1 := by
      dsimp only
      split
      · exact ⟨⟨wfBase, hgok, hsync⟩, baseSafe, .refl st⟩
      · cases hS : t.session >>= sessionById base with
        | none => exact ⟨⟨wfBase, hgok, hsync⟩, baseSafe, .refl st⟩
        | some s =>
          dsimp only
          have sMem : s ∈ base.sessions := by
            cases ts : t.session with
            | none => simp [ts] at hS
            | some sid => exact List.mem_of_find?_eq_some (by simpa [ts, sessionById] using hS)
          cases ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => exact ⟨⟨wfBase, hgok, hsync⟩, baseSafe, .refl st⟩
          | some l =>
            have live := Groups.selectSlot_preserves_live (Groups.live_nil wfBase hgok) sMem l.index
            have sync := Groups.selectSlot_synchronized (st := base) hsync sMem l.index
            have sf := selectSlot_safeGroupedKill l.index wfBase hgok sMem baseSafe
            exact ⟨⟨live.1.close, live.2, sync⟩, sf, selectSlot_windowsOptsSub base s l.index⟩
    have hunchanged (step : Step) (hs : step.state = st) (hnotOk : step.status ≠ .ok) :
        WellFormed step.state ∧ AllTiled step.state ∧
          (step.status ≠ .ok → step.state = st) ∧
          (∀ u ∈ step.state.windows, u.id ≠ src.id → u.id ≠ dst.id →
            u ∈ st.windows ∧ FloatingOK u ∧ ZoomOK g step.state u ∧ WF u.layout.root) ∧
          (step.status = .ok →
            ∃ wd, windowById step.state dst.id = some wd ∧ wd ∈ step.state.windows ∧
              (wd.panes.map Pane.id).Perm
                (if src.id == dst.id then dst.panes.map Pane.id else p.id :: dst.panes.map Pane.id) ∧
              (src.id ≠ dst.id → ∀ ws, windowById step.state src.id = some ws →
                ws ∈ step.state.windows ∧
                ws.panes.map Pane.id = (src.panes.map Pane.id).filter (· != p.id))) := by
      rw [hs]
      exact ⟨wf, beforeTiled, fun _ => rfl,
        fun u hu _ _ => ⟨hu, beforeFl u hu, beforeZoom u hu, beforeTiled u hu⟩,
        fun hok => absurd hok hnotOk⟩
    cases hSel : (if has cmd 'd' then (base, [], none) else
        match t.session >>= sessionById base with
        | none => (base, [], none)
        | some s =>
          match ((t.link.bind fun ref => linkAt s ref.index).filter (·.window == dst.id)).orElse
              (fun () => s.links.find? (·.window == dst.id)) with
          | none => (base, [], none)
          | some l =>
            let (next, evs) := Groups.selectSlot base s l.index
            (next, evs, some s.id)) with
    | mk selected rest =>
      rcases rest with ⟨selectEvs, targetSid⟩
      rw [hSel] at selProp
      dsimp only at selProp ⊢
      have killedSpec := Groups.killWindowId_safe h selected src.id true
        (Groups.live_nil selProp.1.1 selProp.1.2.1) selProp.1.2.2 selProp.2.1
      cases hKill : Groups.killWindowId h selected src.id true with
      | error failed =>
        rw [hKill] at killedSpec
        obtain ⟨_, reason, rfl⟩ := killedSpec
        exact hunchanged _ rfl (by intro heq; simp [Sessions.atomicOutside, Sessions.outside] at heq)
      | ok res =>
        rw [hKill] at killedSpec
        rcases res with ⟨killed, killEvs⟩
        dsimp only at killedSpec ⊢
        have wfKilled : WellFormed killed := killedSpec.1.1.close
        have hsub : WindowsOptsSub st killed :=
          selProp.2.2.trans (killWindowId_windowsOptsSub h selected src.id true hKill)
        cases hSrcAlive : windowById killed src.id with
        | some _ =>
          simp only [Option.isSome_some, ite_true]
          exact hunchanged _ rfl (by simp [silentError])
        | none =>
          simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
          cases hDstLive : windowById killed dst.id with
          | none => exact hunchanged _ rfl (by simp [outside])
          | some liveDst =>
            dsimp only
            cases hSaved : st.options.panes.find? (·.id == p.id) with
            | none => exact hunchanged _ rfl (by simp [silentError])
            | some saved =>
              dsimp only
              have liveDstMem : liveDst ∈ killed.windows := List.mem_of_find?_eq_some hDstLive
              have liveDstId : liveDst.id = dst.id := by
                simpa [windowById] using List.find?_some hDstLive
              have dstEq : liveDst = dst :=
                same_of_mem_nodup_map wf.windowIds (hsub.1 liveDst liveDstMem) dm liveDstId
              subst liveDst
              have savedId : saved.id = p.id := by
                simpa using List.find?_some hSaved
              have pFresh : p.id ∉ paneRegistry killed := by
                intro mem
                obtain ⟨pair, hpair, hpEq⟩ := List.mem_map.mp mem
                obtain ⟨u, hu, huP⟩ := List.mem_flatMap.mp hpair
                obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp huP
                have qId : q.id = p.id := (congrArg Prod.fst hqEq).trans hpEq
                have uInSt : u ∈ st.windows := hsub.1 u hu
                have uEq : u = src := paneWindow_unique wf uInSt sm
                  (List.mem_map.mpr ⟨q, hq, qId⟩) (List.mem_map_of_mem pm)
                subst u
                have absent := List.find?_eq_none.mp hSrcAlive src hu
                simp at absent
              have pBound : p.id < killed.nextPane :=
                hsub.2.1.symm ▸ wf.paneBound p.id
                  (List.mem_map_of_mem (f := Prod.fst) (owner_of_pane sm (List.mem_map_of_mem pm)))
              have hlayWf : WF (manualRefit h killed dst lay).root :=
                manualRefit_wf h killed dst lay (Cell.mapPaneIds_wf rename backed.root hbackedWf)
              let upd := transferLayoutPane dst (manualRefit h killed dst lay) p target (has cmd 'b')
              have hbase : upd.Valid :=
                moveDestination_valid hvDst
                  (by simpa [lay, manualRefit_paneOrder, Layout.paneIds] using horderPerm)
                  (by rw [manualRefit_ids]; simpa [lay, manualRefit_paneOrder, Layout.paneIds] using hcellsPerm)
              have hupdPerm : (upd.panes.map Pane.id).Perm (p.id :: dst.panes.map Pane.id) := by
                rw [hbase.paneOrder]
                have hpo : upd.layout.paneIds = order := by
                  change upd.panes.map Pane.id = order
                  simp only [upd, transferLayoutPane_ids, hvDst.paneOrder, order]
                rw [hpo]
                simpa [filter_keep_other hnotHere] using horderPerm
              have hinc : p.id ∈ upd.panes.map Pane.id := hupdPerm.mem_iff.mpr (by simp)
              let pair := if transferKeepsFocus cmd dst p.id then (killed, upd) else activate killed upd p.id
              have hpairEq : (if transferKeepsFocus cmd dst p.id then (killed, upd) else activate killed upd p.id) = pair := rfl
              have validNew : pair.2.Valid := by
                dsimp only [pair]; split; exact hbase; exact activate_valid hbase hinc
              have newId : pair.2.id = dst.id := by
                dsimp only [pair]; split; rfl; exact activate_id ..
              have newOrder : pair.2.panes.map Pane.id = upd.panes.map Pane.id := by
                dsimp only [pair]; split; rfl; exact activate_ids ..
              have newLayout : pair.2.layout = upd.layout := by
                dsimp only [pair]; split; rfl; exact activate_layout ..
              have wfMid : WellFormed pair.1 := by
                dsimp only [pair]; split; exact wfKilled; exact activate_wf _ _ wfKilled
              have midWin : pair.1.windows = killed.windows := by
                dsimp only [pair]; split; rfl; exact activate_windows ..
              have midOpt : pair.1.options = killed.options := by
                dsimp only [pair]; split; rfl; exact activate_options ..
              have midNext : pair.1.nextPane = killed.nextPane := by
                dsimp only [pair]; split; rfl; unfold activate; split <;> rfl
              let finState : State :=
                { replaceWindow pair.1 pair.2 with
                  options := { (replaceWindow pair.1 pair.2).options with
                    panes := { saved with window := dst.id } :: (replaceWindow pair.1 pair.2).options.panes } }
              have wfFin : WellFormed finState :=
                replaceWindow_addPane_wellFormed wfMid (midWin.symm ▸ liveDstMem)
                  newId validNew (newOrder.symm ▸ hupdPerm)
                  (by simpa [paneRegistry, midWin] using pFresh) (midNext.symm ▸ pBound) savedId
              have hfinWin : finState.windows =
                  killed.windows.map (fun old => if old.id == pair.2.id then pair.2 else old) := by
                simp [finState, replaceWindow, midWin]
              have hfinOptW : finState.options.windows = killed.options.windows := by
                simp [finState, replaceWindow, midOpt]
              have hfinOptG : finState.options.globalWindow = killed.options.globalWindow := by
                simp [finState, replaceWindow, midOpt]
              have ⟨hkFl, hkZm, hkTl⟩ := hsub.invariants beforeFl beforeZoom beforeTiled
              refine ⟨wfFin, ?_, fun h => absurd rfl h, ?_, ?_⟩
              · intro u hu
                rw [hfinWin] at hu
                obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
                split at eq
                · subst eq
                  rw [newLayout]
                  exact hlayWf
                · subst eq
                  exact hkTl old oldMem
              · intro u hu _ hneD
                rw [hfinWin] at hu
                obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
                split at eq
                · subst eq; exact absurd newId hneD
                · subst eq
                  have hps : Formats.paneStatus (zoomContext g) finState old =
                      Formats.paneStatus (zoomContext g) killed old :=
                    paneStatus_windowTree_eq (zoomContext g) (by rw [hfinOptW]) hfinOptG
                  exact ⟨hsub.1 old oldMem, hkFl old oldMem,
                    zoomOK_paneStatus_frame hps.symm (hkZm old oldMem), hkTl old oldMem⟩
              · intro _
                have hnewIn : pair.2 ∈ finState.windows := by
                  rw [hfinWin]
                  exact List.mem_map.mpr ⟨dst, liveDstMem, by simp [newId]⟩
                have hfindNew : windowById finState dst.id = some pair.2 := by
                  rw [← newId]; exact windowById_of_mem wfFin hnewIn
                refine ⟨pair.2, hfindNew, hnewIn, ?_, ?_⟩
                · simp only [hbfSD, Bool.false_eq_true, ite_false]
                  rw [newOrder]
                  exact hupdPerm
                · intro _ ws hws
                  have hwsMem : ws ∈ finState.windows := List.mem_of_find?_eq_some hws
                  have hwsId : ws.id = src.id := windowById_key hws
                  rw [hfinWin] at hwsMem
                  obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hwsMem
                  split at eq
                  · subst eq; exact absurd (newId.symm.trans hwsId).symm hsame
                  · subst eq
                    have hnone := List.find?_eq_none.mp hSrcAlive old oldMem
                    simp [hwsId] at hnone

theorem transferPaneForGroups_slot_invariants {g h : Given} {st : State} {cmd : Command}
    {t : Find.FindState} {src dst : Window} {p : Pane} {target : Nat}
    (wf : WellFormed st)
    (grouped : st.sessions.any (·.group.isSome) = true →
      Groups.GroupsOK st ∧ Groups.Synchronized st ∧ Groups.SafeGroupedKill h st)
    (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (pm : p ∈ src.panes) (hmemT : target ∈ dst.panes.map Pane.id)
    (hsrcUnz : src.zoom = none) (hdstUnz : dst.zoom = none)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st) :
    let backed := addFloatingSlot dst st.nextPane (Layout.insertPane target st.nextPane (has cmd 'b') dst.layout.paneIds)
    let res := transferPaneForGroups h st cmd t src dst p target backed
    WellFormed res.state ∧ AllTiled res.state ∧
      (res.status ≠ .ok → res.state = st) ∧
      (∀ u ∈ res.state.windows, u.id ≠ src.id → u.id ≠ dst.id →
        u ∈ st.windows ∧ FloatingOK u ∧ ZoomOK g res.state u ∧ WF u.layout.root) ∧
      (res.status = .ok →
        ∃ wd, windowById res.state dst.id = some wd ∧ wd ∈ res.state.windows ∧
          (wd.panes.map Pane.id).Perm
            (if src.id == dst.id then dst.panes.map Pane.id else p.id :: dst.panes.map Pane.id) ∧
          (src.id ≠ dst.id → ∀ ws, windowById res.state src.id = some ws →
            ws ∈ res.state.windows ∧
            ws.panes.map Pane.id = (src.panes.map Pane.id).filter (· != p.id))) := by
  dsimp only
  unfold transferPaneForGroups
  by_cases hG : st.sessions.any (·.group.isSome) = true
  · simp only [hG, ite_true]
    obtain ⟨hgok, hsync, hsafe⟩ := grouped hG
    exact transferPaneGrouped_slot_invariants wf hgok hsync hsafe sm dm pm hmemT
      hsrcUnz hdstUnz beforeFl beforeZoom beforeTiled
  · simp only [hG, Bool.false_eq_true, ite_false]
    exact transferPane_slot_invariants wf sm dm pm hmemT hsrcUnz hdstUnz beforeFl beforeZoom beforeTiled

theorem joinMixed_invariants {g h : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t : Find.FindState} {src dst : Window} {p : Pane} {id : Nat}
    (wf : WellFormed st)
    (grouped : st.sessions.any (·.group.isSome) = true →
      Groups.GroupsOK st ∧ Groups.Synchronized st ∧ Groups.SafeGroupedKill h st)
    (sm : src ∈ st.windows) (dm : dst ∈ st.windows)
    (pm : p ∈ src.panes) (hmemId : id ∈ dst.panes.map Pane.id)
    (hretFits : src.id = dst.id → p.id = id →
      (floatLayoutOf h st dst).root.isFloat id = true →
      (floatLayoutOf h st dst).root.retileFits (fun pid => scrollbarExtra h st dst pid)
        (scrollbarExtra h st dst) id = true)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st)
    (noFull : has cmd 'f' = false) :
    WellFormed (joinMixed h st inv cmd t src dst p id).state ∧
      FloatingOKState (joinMixed h st inv cmd t src dst p id).state ∧
      ZoomOKState g (joinMixed h st inv cmd t src dst p id).state ∧
      AllTiled (joinMixed h st inv cmd t src dst p id).state := by
  let P : State → Prop := fun s => WellFormed s ∧ FloatingOKState s ∧ ZoomOKState g s ∧ AllTiled s
  have hclean : P st := ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  let dest0 := floatLayoutOf h st dst
  let origin0 := floatLayoutOf h st src
  unfold joinMixed
  simp only [Id.run, Pure.pure]
  by_cases hmod : (origin0.modal == some p.id || dest0.modal == some id) = true
  · simp [dest0, origin0, hmod, message]; exact hclean
  · simp only [dest0, origin0, hmod, Bool.false_eq_true, ite_false]
    let same := src.id == dst.id
    let dstPlain := if dst.floating.isSome then mixedUnzoom dst dest0 else unzoom dst
    let srcPlain := if same then dstPlain else if src.floating.isSome then mixedUnzoom src origin0 else unzoom src
    let unz1 := replaceWindow st dstPlain
    let unz := if same then unz1 else replaceWindow unz1 srcPlain
    have hdstPlainId : dstPlain.id = dst.id := by
      dsimp only [dstPlain]; cases dst.floating.isSome <;> simp [mixedUnzoom_id, unzoom]
    have hdstPlainPanes : dstPlain.panes = dst.panes := by
      dsimp only [dstPlain]; cases dst.floating.isSome <;> simp [mixedUnzoom_panes, unzoom]
    have hdstPlainZoom : dstPlain.zoom = none := by
      dsimp only [dstPlain]
      cases hfl : dst.floating.isSome with
      | false => rfl
      | true =>
        unfold mixedUnzoom
        cases hzm : dst.zoom with
        | none => simpa [hzm]
        | some _ => simp [hzm]
    have hunz1Inv : P unz1 := by
      dsimp only [unz1, dstPlain]
      cases hfl : dst.floating with
      | none => exact unzoom_plain_invariants wf dm beforeFl beforeZoom beforeTiled
      | some l =>
        have hdestEq : dest0 = l := by simp [dest0, floatLayoutOf, hfl]
        simp only [Option.isSome_some, ite_true, hdestEq]
        have hmu := mixedUnzoom_state_invariants_any wf dm hfl beforeFl beforeZoom
        have hpres := replace_metadata_of_mem wf dm (mixedUnzoom_id dst l)
          (mixedUnzoom_valid dst l (wf.windowsValid dst dm))
          (congrArg (List.map Pane.id) (mixedUnzoom_panes dst l))
          (congrArg Layout.root (mixedUnzoom_layout dst l)).symm
        exact ⟨hmu.1, hmu.2.1, hmu.2.2, hpres.geometry.allTiled beforeTiled⟩
    have hunzInv : P unz := by
      dsimp only [unz]
      cases hsm : same with
      | true => exact hunz1Inv
      | false =>
        have hne : src.id ≠ dst.id := by simpa [same, beq_iff_eq] using hsm
        have hsrcIn1 : src ∈ unz1.windows :=
          List.mem_map.mpr ⟨src, sm, by simp [hdstPlainId, beq_eq_false_iff_ne.mpr hne]⟩
        dsimp only [srcPlain]
        simp only [hsm, Bool.false_eq_true, ite_false]
        cases hfl : src.floating with
        | none => exact unzoom_plain_invariants hunz1Inv.1 hsrcIn1 hunz1Inv.2.1 hunz1Inv.2.2.1 hunz1Inv.2.2.2
        | some l =>
          have horigEq : origin0 = l := by simp [origin0, floatLayoutOf, hfl]
          simp only [Option.isSome_some, ite_true, horigEq]
          have hmu := mixedUnzoom_state_invariants_any hunz1Inv.1 hsrcIn1 hfl hunz1Inv.2.1 hunz1Inv.2.2.1
          have hpres := replace_metadata_of_mem hunz1Inv.1 hsrcIn1 (mixedUnzoom_id src l)
            (mixedUnzoom_valid src l (hunz1Inv.1.windowsValid src hsrcIn1))
            (congrArg (List.map Pane.id) (mixedUnzoom_panes src l))
            (congrArg Layout.root (mixedUnzoom_layout src l)).symm
          exact ⟨hmu.1, hmu.2.1, hmu.2.2, hpres.geometry.allTiled hunz1Inv.2.2.2⟩
    have hdstInUnz : dstPlain ∈ unz.windows := by
      have h1 : dstPlain ∈ unz1.windows := List.mem_map.mpr ⟨dst, dm, by simp [hdstPlainId]⟩
      dsimp only [unz]
      cases hsm : same with
      | true => exact h1
      | false =>
        have hne : src.id ≠ dst.id := by simpa [same, beq_iff_eq] using hsm
        have hsrcId : srcPlain.id = src.id := by
          dsimp only [srcPlain]; simp only [hsm, Bool.false_eq_true, ite_false]
          cases src.floating.isSome <;> simp [mixedUnzoom_id, unzoom]
        exact List.mem_map.mpr ⟨dstPlain, h1, by simp [hdstPlainId, hsrcId, beq_eq_false_iff_ne.mpr hne.symm]⟩
    have hsrcInUnz : srcPlain ∈ unz.windows := by
      dsimp only [unz, srcPlain]
      cases hsm : same with
      | true =>
        simp only [ite_true]
        exact List.mem_map.mpr ⟨dst, dm, by simp [hdstPlainId]⟩
      | false =>
        have hne : src.id ≠ dst.id := by simpa [same, beq_iff_eq] using hsm
        have hsrcIn1 : src ∈ unz1.windows :=
          List.mem_map.mpr ⟨src, sm, by simp [hdstPlainId, beq_eq_false_iff_ne.mpr hne]⟩
        have hsrcId : (if src.floating.isSome then mixedUnzoom src origin0 else unzoom src).id = src.id := by
          cases src.floating.isSome <;> simp [mixedUnzoom_id, unzoom]
        simp only [Bool.false_eq_true, ite_false]
        exact List.mem_map.mpr ⟨src, hsrcIn1, by simp [hsrcId]⟩
    have hsrcPlainZoom : srcPlain.zoom = none := by
      dsimp only [srcPlain]
      cases same with
      | true => exact hdstPlainZoom
      | false =>
        cases src.floating.isSome with
        | false => rfl
        | true =>
          unfold mixedUnzoom
          cases hzm : src.zoom with
          | none => simpa [hzm]
          | some _ => simp [hzm]
    have hsrcPlainPanes : srcPlain.panes = src.panes := by
      dsimp only [srcPlain]
      cases hsm : same with
      | true =>
        have heq := same_of_mem_nodup_map wf.windowIds sm dm (by simpa [same] using hsm)
        simp only [ite_true]
        rw [hdstPlainPanes, heq]
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases src.floating.isSome <;> simp [mixedUnzoom_panes, unzoom]
    let dest := dstPlain.floating.getD dest0
    let origin := srcPlain.floating.getD origin0
    have alreadyFloating {w : Window} {l : Floating.Layout} (found : w.floating = some l) :
        floatWindowWith w l = w := by
      cases w
      cases found
      rfl
    have hdestFlOK : FloatingOK (floatWindowWith dstPlain dest) := by
      by_cases present : dst.floating.isSome = true
      · obtain ⟨l, data⟩ := Option.isSome_iff_exists.mp present
        have hdestEq : dest0 = l := by simp [dest0, floatLayoutOf, data]
        have hdpEq : dstPlain = mixedUnzoom dst l := by simp [dstPlain, data, hdestEq]
        have hflSome : dstPlain.floating.isSome = true := by
          rw [hdpEq]
          unfold mixedUnzoom
          cases dst.zoom.isSome <;> simp [data]
        obtain ⟨l', saved⟩ := Option.isSome_iff_exists.mp hflSome
        have selected : dest = l' := by simp [dest, saved]
        rw [selected, alreadyFloating saved]
        exact hunzInv.2.1 dstPlain hdstInUnz
      · have data : dst.floating = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr present))
        have plain : dstPlain = unzoom dst := by simp [dstPlain, data]
        have selected : dest = dest0 := by simp [dest, plain, unzoom, data]
        rw [plain, selected]
        exact (floatLayoutOf_floatingOK (g := h) wf dm beforeFl (beforeTiled dst dm)).sameData rfl rfl
    have horigFlOK : FloatingOK (floatWindowWith srcPlain origin) := by
      by_cases hsm : same = true
      · have heq := same_of_mem_nodup_map wf.windowIds sm dm (by simpa [same] using hsm)
        have hdoEq : origin0 = dest0 := by dsimp only [origin0, dest0]; rw [heq]
        have plain : srcPlain = dstPlain := by simp [srcPlain, hsm]
        have selected : origin = dest := by simp [origin, dest, plain, hdoEq]
        rwa [plain, selected]
      · by_cases present : src.floating.isSome = true
        · obtain ⟨l, data⟩ := Option.isSome_iff_exists.mp present
          have horigEq : origin0 = l := by simp [origin0, floatLayoutOf, data]
          have hspEq : srcPlain = mixedUnzoom src l := by simp [srcPlain, hsm, data, horigEq]
          have hflSome : srcPlain.floating.isSome = true := by
            rw [hspEq]
            unfold mixedUnzoom
            cases src.zoom.isSome <;> simp [data]
          obtain ⟨l', saved⟩ := Option.isSome_iff_exists.mp hflSome
          have selected : origin = l' := by simp [origin, saved]
          rw [selected, alreadyFloating saved]
          exact hunzInv.2.1 srcPlain hsrcInUnz
        · have data : src.floating = none := Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr present))
          have plain : srcPlain = unzoom src := by simp [srcPlain, hsm, data]
          have selected : origin = origin0 := by simp [origin, plain, unzoom, data]
          rw [plain, selected]
          exact (floatLayoutOf_floatingOK (g := h) wf sm beforeFl (beforeTiled src sm)).sameData rfl rfl
    by_cases hpid : p.id = id
    · simp only [hpid, beq_self_eq_true, ite_true]
      cases hflId : dest.root.isFloat id with
      | false =>
        simp only [Bool.false_eq_true, ite_false, message]
        exact hunzInv
      | true =>
        simp only [ite_true]
        have hsameWin : src.id = dst.id := by
          have hpMem : id ∈ src.panes.map Pane.id := hpid ▸ List.mem_map_of_mem pm
          exact congrArg Window.id (paneWindow_unique wf sm dm hpMem hmemId)
        have hisFl0 : dest0.root.isFloat id = true := by
          dsimp only [dest, dstPlain] at hflId
          cases hfl : dst.floating with
          | none => simpa [unzoom, hfl] using hflId
          | some l =>
            have hdestEq : dest0 = l := by simp [dest0, floatLayoutOf, hfl]
            simpa [hfl, hdestEq, mixedUnzoom_isFloat hfl id] using hflId
        have hdstPlainFocus : dstPlain.focus = dst.focus := by
          dsimp only [dstPlain]
          cases dst.floating.isSome with
          | false => rfl
          | true => unfold mixedUnzoom; cases dst.zoom.isSome <;> rfl
        have hunzOpts : unz.options = st.options := by dsimp only [unz, unz1]; cases same <;> rfl
        have hunzStyles : unz.scrollbarStyles = st.scrollbarStyles := by dsimp only [unz, unz1]; cases same <;> rfl
        have hMinEq : (fun pid => scrollbarExtra h unz dstPlain pid) =
            (fun pid => scrollbarExtra h st dst pid) := by
          funext pid
          exact ScrollbarGeometry.extra_congr (zoomContext h) hunzOpts (by rw [hunzStyles]) hdstPlainId hdstPlainPanes rfl
        have hShrinkEq : scrollbarExtra h unz dstPlain = scrollbarExtra h st dst :=
          ScrollbarGeometry.extra_congr (zoomContext h) hunzOpts (by rw [hunzStyles, hdstPlainFocus]) hdstPlainId hdstPlainPanes
            (congrArg Focus.active hdstPlainFocus)
        have hfits0 : dest.root.retileFits (fun pid => scrollbarExtra h unz dstPlain pid)
            (scrollbarExtra h unz dstPlain) id = true := by
          rw [hMinEq, hShrinkEq]
          have h0 := hretFits hsameWin hpid hisFl0
          dsimp only [dest, dstPlain]
          cases hfl : dst.floating with
          | none => simpa [unzoom, hfl, dest0] using h0
          | some l =>
            have hdestEq : dest0 = l := by simp [dest0, floatLayoutOf, hfl]
            simpa [hfl, hdestEq, mixedUnzoom_retileFits _ _ hfl id] using (hdestEq ▸ h0)
        exact retileFloating_invariants hunzInv.1 hdstInUnz hdestFlOK hfits0
          hunzInv.2.1 hunzInv.2.2.1 hunzInv.2.2.2
    · have hbfPid : (p.id == id) = false := beq_eq_false_iff_ne.mpr hpid
      simp only [hbfPid, Bool.false_eq_true, ite_false]
      cases hflId : dest.root.isFloat id with
      | true =>
        simp only [ite_true, message]
        exact hunzInv
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        by_cases hf : has cmd 'f' = true
        · simp [noFull] at hf
        · simp only [mixedSplitReference, noFull, Bool.false_eq_true, ite_false]
          cases hss : splitSize h unz inv cmd t
              (((dest.root.lookup id).map fun (r, _) => Floating.dimension r (axis cmd)).getD 0) with
          | none => simp only [outside]; exact hclean
          | some parsed =>
            cases parsed with
            | error err => simp only [message]; exact hunzInv
            | ok size =>
              simp only []
              by_cases hsb : (!scrollbarExtraReady h unz dstPlain id) = true
              · dsimp only [unz, unz1, dstPlain, srcPlain, same, dest0, origin0] at hsb
                simp only [hsb, ite_true, outside]; exact hclean
              dsimp only [unz, unz1, dstPlain, srcPlain, same, dest0, origin0] at hsb
              simp only [hsb, Bool.false_eq_true, ite_false]
              cases hres : reserveMixedTile h unz dstPlain cmd dest.root id st.nextPane size with
              | none => exact hunzInv
              | some rootSplit =>
                have hsp : dest.root.splitTiled id st.nextPane (axis cmd) (has cmd 'b') size = some rootSplit := by
                  unfold reserveMixedTile at hres
                  simp only [noFull, Bool.false_eq_true, ite_false] at hres
                  split at hres
                  · cases hres
                  · exact hres
                simp only []
                have hunzNext : unz.nextPane = st.nextPane := by
                  dsimp only [unz, unz1]; cases same <;> rfl
                have hunzGrouped : unz.sessions.any (·.group.isSome) = true →
                    Groups.GroupsOK unz ∧ Groups.Synchronized unz ∧ Groups.SafeGroupedKill h unz := by
                  have hsameS : unz.sessions = st.sessions := by dsimp only [unz, unz1]; cases same <;> rfl
                  have hsameO : unz.options = st.options := by dsimp only [unz, unz1]; cases same <;> rfl
                  intro hG
                  have ⟨hgok, hsync, hsafe⟩ := grouped (hsameS ▸ hG)
                  refine ⟨Groups.groupsOK_of_sessions hsameS hgok,
                    Groups.synchronized_of_sessions hsameS hsync, ?_⟩
                  dsimp only [unz, unz1]
                  cases same <;> exact hsafe
                have htrans := transferPaneForGroups_slot_invariants (g := g) (h := h) (st := unz) (cmd := cmd)
                  (t := t) (src := srcPlain) (dst := dstPlain) (p := p) (target := id)
                  hunzInv.1 hunzGrouped hsrcInUnz hdstInUnz (hsrcPlainPanes.symm ▸ pm) (hdstPlainPanes.symm ▸ hmemId)
                  hsrcPlainZoom hdstPlainZoom hunzInv.2.1 hunzInv.2.2.1 hunzInv.2.2.2
                rw [hunzNext] at htrans
                let backed := addFloatingSlot dstPlain st.nextPane
                  (Layout.insertPane id st.nextPane (has cmd 'b') dstPlain.layout.paneIds)
                let res := transferPaneForGroups h unz cmd t srcPlain dstPlain p id backed
                by_cases hresOk : res.status = Status.ok
                · have hneOk : (res.status != Status.ok) = false := by rw [hresOk]; rfl
                  change P ((if (res.status != Status.ok) = true then { res with events := _ } else _ : Step).state)
                  simp only [hneOk, Bool.false_eq_true, ite_false]
                  obtain ⟨targetW, htwFind, htwMem, htwPerm, hsrcRem⟩ := htrans.2.2.2.2 hresOk
                  have htwFindDst : windowById res.state dst.id = some targetW := by
                    rwa [hdstPlainId] at htwFind
                  rw [htwFindDst]
                  dsimp only
                  have hsrcId : srcPlain.id = src.id := by
                    dsimp only [srcPlain]; cases hsm : same with
                    | true => exact hdstPlainId.trans (by simpa [same] using hsm : src.id = dst.id).symm
                    | false => cases src.floating.isSome <;> simp [mixedUnzoom_id, unzoom]
                  have hflDest := hdestFlOK
                  have hdestOwn : dest.root.owned.Perm (dst.panes.map Pane.id) := by
                    rw [Floating.Tree.owned_eq_classes, ← hdstPlainPanes]; exact hflDest.members dest rfl
                  have hdestNd : dest.root.owned.Nodup := by
                    rw [Floating.Tree.owned_eq_classes]; exact hflDest.unique dest rfl
                  have hdestStack : dest.zOrder.Perm (dst.panes.map Pane.id) := by
                    rw [← hdstPlainPanes]; exact hflDest.stack dest rfl
                  have hdestPos := Floating.Tree.wf_tiles_pos dest.root (hflDest.tiled dest rfl)
                  have hspSpec := Floating.Tree.splitTiled_wf hsp (hflDest.fits dest rfl) hdestPos
                    (hflDest.geometry dest rfl)
                  have hfreshDst : st.nextPane ∉ dst.panes.map Pane.id := fun hm => by
                    have hlt := wf.paneBound st.nextPane (by
                      simp only [paneOwners, List.mem_map, List.mem_flatMap]
                      obtain ⟨q, hq, hqid⟩ := List.mem_map.mp hm
                      exact ⟨(q.id, dst.id), ⟨dst, dm, ⟨q, hq, rfl⟩⟩, hqid⟩)
                    omega
                  have hnextNeP : st.nextPane ≠ p.id := fun heq => by
                    have hlt := wf.paneBound p.id (by
                      simp only [paneOwners, List.mem_map, List.mem_flatMap]
                      exact ⟨(p.id, src.id), ⟨src, sm, ⟨p, pm, rfl⟩⟩, rfl⟩)
                    omega
                  have hspNd : rootSplit.owned.Nodup :=
                    hspSpec.1.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h => hfreshDst (hdestOwn.mem_iff.mp h), hdestNd⟩)
                  let destOpt : Option Floating.Layout :=
                    if same then removeFloatMetadata { dest with root := rootSplit } p.id
                    else some { dest with root := rootSplit }
                  rw [show (if same then removeFloatMetadata { dest with root := rootSplit } p.id else some { dest with root := rootSplit }) = destOpt from rfl]
                  cases hdo : destOpt with
                  | none =>
                    simp only [outside]; exact hclean
                  | some dest1 =>
                    dsimp only
                    have hdest1Spec :
                        dest1.root.owned.Perm (st.nextPane :: (dst.panes.map Pane.id).filter (· != p.id)) ∧
                        dest1.root.owned.Nodup ∧
                        dest1.zOrder.Perm ((dst.panes.map Pane.id).filter (· != p.id)) ∧
                        dest1.root.Bounded ∧
                        dest1.root.TiledPos ∧
                        dest1.root.geometryFits = true ∧
                        1 ≤ dest1.width ∧ 1 ≤ dest1.height := by
                      cases hsm : same with
                      | false =>
                        simp only [destOpt, hsm, Bool.false_eq_true, ite_false, Option.some.injEq] at hdo
                        subst dest1
                        have hnotIn : p.id ∉ dst.panes.map Pane.id := fun hit => by
                          have hne : src.id ≠ dst.id := by simpa [same] using hsm
                          exact hne (congrArg Window.id (paneWindow_unique wf sm dm (List.mem_map_of_mem pm) hit))
                        rw [filter_keep_other hnotIn]
                        exact ⟨hspSpec.1.trans (hdestOwn.cons st.nextPane), hspNd, hdestStack,
                          hspSpec.2.2.2.2.1, hspSpec.2.2.2.1, hspSpec.2.2.1,
                          hflDest.dimensions dest rfl⟩
                      | true =>
                        simp only [destOpt, hsm, ite_true, removeFloatMetadata, Bind.bind,
                          Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hdo
                        obtain ⟨rootC, hclose, rfl⟩ := hdo
                        have hcls := Floating.Tree.close_spec hclose hspSpec.2.2.1 hspSpec.2.2.2.1
                          hspSpec.2.2.2.2.1 hspNd
                        have hownC : rootC.owned.Perm (st.nextPane :: (dst.panes.map Pane.id).filter (· != p.id)) := by
                          rw [hcls.1]
                          have h1 := (hspSpec.1.trans (hdestOwn.cons st.nextPane)).filter (· != p.id)
                          simpa [List.filter_cons, bne_iff_ne.mpr hnextNeP] using h1
                        have hndDst := windowPaneIds_unique wf dm
                        have hstC : (dest.zOrder.erase p.id).Perm ((dst.panes.map Pane.id).filter (· != p.id)) := by
                          rw [← hndDst.erase_eq_filter]
                          exact hdestStack.erase p.id
                        exact ⟨hownC, hcls.2.2.1, hstC, hcls.2.2.2.2.2.1, hcls.2.2.2.2.1, hcls.2.2.2.1,
                          hflDest.dimensions dest rfl⟩
                    let rename := fun i => if i == st.nextPane then p.id else i
                    have htwPermDst : (targetW.panes.map Pane.id).Perm
                        (p.id :: (dst.panes.map Pane.id).filter (· != p.id)) := by
                      have hndDst := windowPaneIds_unique wf dm
                      rw [hsrcId, hdstPlainId, hdstPlainPanes] at htwPerm
                      cases hsm : same with
                      | true =>
                        have hsd : src.id = dst.id := by simpa [same] using hsm
                        have hse := same_of_mem_nodup_map wf.windowIds sm dm hsd
                        have hpInDst : p.id ∈ dst.panes.map Pane.id := hse ▸ List.mem_map_of_mem pm
                        have h1 : (p.id :: (dst.panes.map Pane.id).filter (· != p.id)).Perm (dst.panes.map Pane.id) := by
                          rw [← hndDst.erase_eq_filter (a := p.id)]; exact (List.perm_cons_erase hpInDst).symm
                        simp only [hsd, beq_self_eq_true, ite_true] at htwPerm
                        exact htwPerm.trans h1.symm
                      | false =>
                        have hne : src.id ≠ dst.id := by simpa [same] using hsm
                        have hnotIn : p.id ∉ dst.panes.map Pane.id := fun hit =>
                          hne (congrArg Window.id (paneWindow_unique wf sm dm (List.mem_map_of_mem pm) hit))
                        rw [filter_keep_other hnotIn]
                        simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ite_false] at htwPerm
                        exact htwPerm
                    have hmapRootOwn : (dest1.root.mapIds rename).owned.Perm (targetW.panes.map Pane.id) := by
                      rw [Floating.Tree.mapIds_owned]
                      have hmapFilt : ((dst.panes.map Pane.id).filter (· != p.id)).map rename =
                          (dst.panes.map Pane.id).filter (· != p.id) := by
                        conv => rhs; rw [← List.map_id (l := (dst.panes.map Pane.id).filter (· != p.id))]
                        apply List.map_congr_left
                        intro x hx
                        have hne : x ≠ st.nextPane := fun heq => hfreshDst (heq ▸ (List.mem_filter.mp hx).1)
                        simp [rename, hne]
                      have h1 : (dest1.root.owned.map rename).Perm
                          (p.id :: (dst.panes.map Pane.id).filter (· != p.id)) := by
                        have hmp := hdest1Spec.1.map rename
                        rw [List.map_cons, show rename st.nextPane = p.id from by simp [rename], hmapFilt] at hmp
                        exact hmp
                      exact h1.trans htwPermDst.symm
                    have hmapRootNd : (dest1.root.mapIds rename).owned.Nodup :=
                      hmapRootOwn.nodup_iff.mpr (windowPaneIds_unique htrans.1 htwMem)
                    let destOver := if (st.floatOverZoom.contains p.id || origin.overZoom.contains p.id) &&
                        !dest1.overZoom.contains p.id then p.id :: dest1.overZoom else dest1.overZoom
                    let dest2 : Floating.Layout :=
                      { dest1 with
                        root := (dest1.root.mapIds rename).fixOffsets 0 0
                        zOrder := Layout.insertPane id p.id (has cmd 'b') dest1.zOrder
                        overZoom := destOver, live := none }
                    let dstStatus := Formats.paneStatus (zoomContext h) res.state targetW
                    have hflDst2 : FloatingOK { unzoom targetW with floating := some (dest2.fixStatus dstStatus) } := by
                      have hfixOwn : ((dest1.root.mapIds rename).fixOffsets 0 0).owned =
                          (dest1.root.mapIds rename).owned := by
                        rw [Floating.Tree.owned_eq_classes, Floating.Tree.fixOffsets_paneClasses,
                          ← Floating.Tree.owned_eq_classes]
                      have hmapFits : (dest1.root.mapIds rename).geometryFits = true := by
                        rw [Floating.Tree.mapIds_geometryFits]; exact hdest1Spec.2.2.2.2.2.1
                      have hfixFits : ((dest1.root.mapIds rename).fixOffsets 0 0).geometryFits = true := by
                        rw [Floating.Tree.fixOffsets_geometryFits]; exact hmapFits
                      have hmapPos := Floating.Tree.mapIds_tiledPos dest1.root rename hdest1Spec.2.2.2.2.1
                      have hfixBd := Floating.Tree.fixOffsets_bounded _ 0 0
                        (Floating.Tree.mapIds_bounded dest1.root rename hdest1Spec.2.2.2.1)
                      have hstack2 : (Layout.insertPane id p.id (has cmd 'b') dest1.zOrder).Perm
                          (targetW.panes.map Pane.id) :=
                        (insertPane_ids id p.id (has cmd 'b') dest1.zOrder).trans
                          ((hdest1Spec.2.2.1.cons p.id).trans htwPermDst.symm)
                      constructor <;> intro stored hst <;>
                        simp only [Option.some.injEq] at hst <;> subst stored
                      · dsimp only [dest2, Floating.Layout.fixStatus, unzoom]
                        rw [← Floating.Tree.owned_eq_classes, hfixOwn]; exact hmapRootOwn
                      · dsimp only [dest2, Floating.Layout.fixStatus]
                        rw [← Floating.Tree.owned_eq_classes, hfixOwn]; exact hmapRootNd
                      · dsimp only [dest2, Floating.Layout.fixStatus, unzoom]
                        exact hstack2
                      · exact hfixBd
                      · intro tree hlv; simp [dest2, Floating.Layout.fixStatus] at hlv
                      · intro c hc
                        dsimp only [dest2, Floating.Layout.fixStatus] at hc
                        rw [Floating.Tree.fixOffsets_tiles] at hc
                        exact (dest1.root.mapIds rename).geometryFits_wf hmapFits hmapPos c hc
                      · exact hfixFits
                      · exact hdest1Spec.2.2.2.2.2.2
                    let next1 := updateFloatingWindow res.state (unzoom targetW) (dest2.fixStatus dstStatus)
                    have hpres1 := replace_metadata_of_mem (w := { unzoom targetW with floating := some (dest2.fixStatus dstStatus) })
                      htrans.1 htwMem rfl { htrans.1.windowsValid targetW htwMem with } rfl rfl
                    have hwf1 : WellFormed next1 := hpres1.wf htrans.1
                    have htiled1 : AllTiled next1 := hpres1.geometry.allTiled htrans.2.1
                    have htwId : targetW.id = dst.id := windowById_key htwFindDst
                    change P (if same then next1 else
                      match windowById next1 src.id, removeFloatMetadata origin p.id with
                      | some changed, some l => updateFloatingWindow next1 (unzoom changed)
                          ((manualRefitMixed h next1 changed l).fixStatus
                            (Formats.paneStatus (zoomContext h) next1 changed))
                      | _, _ => next1)
                    cases hsm : same with
                    | true =>
                      simp only [ite_true]
                      have hsd : src.id = dst.id := by simpa [same] using hsm
                      refine ⟨hwf1, ?_, ?_, htiled1⟩
                      · intro u hu
                        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
                        change (if old.id == targetW.id then { unzoom targetW with floating := some (dest2.fixStatus dstStatus) } else old) = u at eq
                        split at eq
                        · exact eq ▸ hflDst2
                        · subst eq
                          rename_i hne
                          have hneD : old.id ≠ dst.id := fun heq => hne (by simp [htwId, heq])
                          have hneS : old.id ≠ srcPlain.id := by rwa [hsrcId, hsd]
                          exact (htrans.2.2.2.1 old oldMem hneS (by rwa [hdstPlainId])).2.1
                      · intro u hu
                        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
                        change (if old.id == targetW.id then { unzoom targetW with floating := some (dest2.fixStatus dstStatus) } else old) = u at eq
                        split at eq
                        · subst eq; intro cache hit; simp [unzoom] at hit
                        · subst eq
                          rename_i hne
                          have hneD : old.id ≠ dst.id := fun heq => hne (by simp [htwId, heq])
                          have hneS : old.id ≠ srcPlain.id := by rwa [hsrcId, hsd]
                          exact zoomOK_options_frame rfl rfl (htrans.2.2.2.1 old oldMem hneS (by rwa [hdstPlainId])).2.2.1
                    | false =>
                      simp only [Bool.false_eq_true, ite_false]
                      have hneSD : src.id ≠ dst.id := by simpa [same] using hsm
                      have hflNext1 (u : Window) (hu : u ∈ next1.windows) (hneS : u.id ≠ src.id) :
                          FloatingOK u ∧ ZoomOK g next1 u := by
                        obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
                        change (if old.id == targetW.id then { unzoom targetW with floating := some (dest2.fixStatus dstStatus) } else old) = u at eq
                        split at eq
                        · subst eq
                          exact ⟨hflDst2, fun cache hit => by simp [unzoom] at hit⟩
                        · subst eq
                          rename_i hne
                          have hneD : old.id ≠ dstPlain.id := fun heq => hne (by simp [htwId, hdstPlainId, heq])
                          have hneS' : old.id ≠ srcPlain.id := by rwa [hsrcId]
                          have ho := htrans.2.2.2.1 old oldMem hneS' hneD
                          exact ⟨ho.2.1, zoomOK_options_frame rfl rfl ho.2.2.1⟩
                      cases hfwSrc : windowById next1 src.id with
                      | none =>
                        refine ⟨hwf1, ?_, ?_, htiled1⟩
                        · intro u hu
                          have hneS : u.id ≠ src.id := fun heq => by
                            have := windowById_of_mem hwf1 hu
                            rw [heq, hfwSrc] at this; cases this
                          exact (hflNext1 u hu hneS).1
                        · intro u hu
                          have hneS : u.id ≠ src.id := fun heq => by
                            have := windowById_of_mem hwf1 hu
                            rw [heq, hfwSrc] at this; cases this
                          exact (hflNext1 u hu hneS).2
                      | some changed =>
                        have hchMem1 := List.mem_of_find?_eq_some hfwSrc
                        have hchId : changed.id = src.id := windowById_key hfwSrc
                        have hchInRes : changed ∈ res.state.windows := by
                          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hchMem1
                          change (if old.id == targetW.id then { unzoom targetW with floating := some (dest2.fixStatus dstStatus) } else old) = changed at eq
                          split at eq
                          · exfalso; exact hneSD (hchId.symm.trans (eq ▸ htwId))
                          · exact eq ▸ oldMem
                        have hchFindRes : windowById res.state srcPlain.id = some changed := by
                          rw [hsrcId, ← hchId]; exact windowById_of_mem htrans.1 hchInRes
                        have ⟨_, hchIds⟩ := hsrcRem (by rw [hsrcId, hdstPlainId]; exact hneSD) changed hchFindRes
                        rw [hsrcPlainPanes] at hchIds
                        have hchNonempty : changed.panes ≠ [] := by
                          have hv := hwf1.windowsValid changed hchMem1
                          intro he
                          have := hv.activePane
                          simp [he] at this
                        have horigOwn : origin.root.owned.Perm (src.panes.map Pane.id) := by
                          rw [Floating.Tree.owned_eq_classes, ← hsrcPlainPanes]; exact horigFlOK.members origin rfl
                        have horigNd : origin.root.owned.Nodup := by
                          rw [Floating.Tree.owned_eq_classes]; exact horigFlOK.unique origin rfl
                        have hlenOrig : 1 < origin.root.owned.length := by
                          rw [horigOwn.length_eq]
                          have hndS := windowPaneIds_unique wf sm
                          have hperm := List.perm_cons_erase (List.mem_map_of_mem (f := Pane.id) pm)
                          rw [hndS.erase_eq_filter (a := p.id), ← hchIds] at hperm
                          have hlen := hperm.length_eq
                          have hpos : 0 < changed.panes.length := by
                            cases hch : changed.panes with
                            | nil => exact absurd hch hchNonempty
                            | cons _ _ => simp
                          simp at hlen
                          rw [List.length_map]
                          omega
                        have hpInOrig : p.id ∈ origin.root.owned :=
                          horigOwn.mem_iff.mpr (List.mem_map_of_mem pm)
                        have hclsSome : (origin.root.close p.id).isSome = true :=
                          close_isSome hlenOrig hpInOrig
                        obtain ⟨rootSrc, hclsSrc⟩ := Option.isSome_iff_exists.mp hclsSome
                        have hrmSrcSome : (removeFloatMetadata origin p.id).isSome = true := by
                          simp [removeFloatMetadata, hclsSrc]
                        obtain ⟨lSrc, hlSrc⟩ := Option.isSome_iff_exists.mp hrmSrcSome
                        rw [hlSrc]
                        dsimp only
                        have hlSrcSpec := removeFloatMetadata_spec hlSrc horigOwn horigNd
                          (by rw [← hsrcPlainPanes]; exact horigFlOK.stack origin rfl)
                          (horigFlOK.geometry origin rfl) (horigFlOK.tiled origin rfl)
                          (horigFlOK.fits origin rfl) (horigFlOK.dimensions origin rfl)
                        let lSrcFit := manualRefitMixed h next1 changed lSrc
                        have hlSrcFit : lSrcFit.root.owned.Perm (src.panes.map Pane.id |>.filter (· != p.id)) ∧
                            lSrcFit.root.owned.Nodup ∧
                            lSrcFit.zOrder.Perm (src.panes.map Pane.id |>.filter (· != p.id)) ∧
                            lSrcFit.root.Bounded ∧
                            (∀ c, lSrcFit.root.tiles = some c → WF c) ∧
                            lSrcFit.root.geometryFits = true ∧
                            lSrcFit.live = none ∧
                            (1 ≤ lSrcFit.width ∧ 1 ≤ lSrcFit.height) := by
                          unfold lSrcFit manualRefitMixed
                          cases changed.layout.manual with
                          | none => exact hlSrcSpec
                          | some sz =>
                            dsimp only
                            split
                            · exact hlSrcSpec
                            · have hbdSize : 1 ≤ (Sessions.boundSize ((Sessions.linkedWindowSize h next1 changed).getD sz)).1 ∧
                                  (Sessions.boundSize ((Sessions.linkedWindowSize h next1 changed).getD sz)).1 < 4294967296 ∧
                                  1 ≤ (Sessions.boundSize ((Sessions.linkedWindowSize h next1 changed).getD sz)).2 ∧
                                  (Sessions.boundSize ((Sessions.linkedWindowSize h next1 changed).getD sz)).2 < 4294967296 := by
                                simp only [Sessions.boundSize]; omega
                              have hf := fitMixed_invariants h next1 (l := lSrc)
                                (border := paneBorder h next1 changed) (extra := scrollbarExtra h next1 changed)
                                hlSrcSpec.2.1 hlSrcSpec.2.2.2.1 hlSrcSpec.2.2.2.2.1 hlSrcSpec.2.2.2.2.2.1
                                hbdSize.1 hbdSize.2.1 hbdSize.2.2.1 hbdSize.2.2.2
                              refine ⟨?_, ?_, ?_, hf.2.1, hf.2.2.1, hf.2.2.2.1, ?_, hf.2.2.2.2.2.2⟩
                              · rw [Floating.Tree.owned_eq_classes, hf.1, ← Floating.Tree.owned_eq_classes]; exact hlSrcSpec.1
                              · rw [Floating.Tree.owned_eq_classes, hf.1, ← Floating.Tree.owned_eq_classes]; exact hlSrcSpec.2.1
                              · rw [hf.2.2.2.2.1]; exact hlSrcSpec.2.2.1
                              · rw [hf.2.2.2.2.2.1]; exact hlSrcSpec.2.2.2.2.2.2.1
                        let srcStatus := Formats.paneStatus (zoomContext h) next1 changed
                        have hflSrc : FloatingOK { unzoom changed with floating := some (lSrcFit.fixStatus srcStatus) } := by
                          constructor <;> intro stored hst <;>
                            simp only [Option.some.injEq] at hst <;> subst stored
                          · dsimp only [unzoom, Floating.Layout.fixStatus]
                            rw [← Floating.Tree.owned_eq_classes, hchIds]; exact hlSrcFit.1
                          · rw [← Floating.Tree.owned_eq_classes]; exact hlSrcFit.2.1
                          · dsimp only [unzoom, Floating.Layout.fixStatus]
                            rw [hchIds]; exact hlSrcFit.2.2.1
                          · exact hlSrcFit.2.2.2.1
                          · intro tree hlv; simp [Floating.Layout.fixStatus, hlSrcFit.2.2.2.2.2.2.1] at hlv
                          · exact hlSrcFit.2.2.2.2.1
                          · exact hlSrcFit.2.2.2.2.2.1
                          · exact hlSrcFit.2.2.2.2.2.2.2
                        have hpres2 := replace_metadata_of_mem (w := { unzoom changed with floating := some (lSrcFit.fixStatus srcStatus) })
                          hwf1 hchMem1 rfl { hwf1.windowsValid changed hchMem1 with } rfl rfl
                        refine ⟨hpres2.wf hwf1, ?_, ?_, hpres2.geometry.allTiled htiled1⟩
                        · intro u hu
                          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
                          change (if old.id == changed.id then { unzoom changed with floating := some (lSrcFit.fixStatus srcStatus) } else old) = u at eq
                          split at eq
                          · exact eq ▸ hflSrc
                          · subst eq
                            rename_i hne
                            have hneS : old.id ≠ src.id := fun heq => hne (by simp [hchId, heq])
                            exact (hflNext1 old oldMem hneS).1
                        · intro u hu
                          obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
                          change (if old.id == changed.id then { unzoom changed with floating := some (lSrcFit.fixStatus srcStatus) } else old) = u at eq
                          split at eq
                          · subst eq; intro cache hit; simp [unzoom] at hit
                          · subst eq
                            rename_i hne
                            have hneS : old.id ≠ src.id := fun heq => hne (by simp [hchId, heq])
                            exact zoomOK_options_frame rfl rfl (hflNext1 old oldMem hneS).2
                · have hneOk : (res.status != Status.ok) = true := by
                    cases hs : res.status with
                    | ok => exact absurd hs hresOk
                    | error => rfl
                    | outside => rfl
                  change P (if (res.status != Status.ok) = true then { res with events := _ } else _).state
                  simp only [hneOk, ite_true]
                  rw [htrans.2.2.1 hresOk]
                  exact hunzInv

theorem runFloating_join_invariants {g : Given} {st : State} {inv : Invocation} {cmd : Command}
    {t s : Find.FindState} {dst src : Window} {source : Pane} {step : Step}
    (name : textOf (entryName cmd) = "join-pane" ∨
      (textOf (entryName cmd) = "move-pane" ∧ has cmd 'M' = false ∧ floatMoveFlags.any (has cmd) = false))
    (tgt : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 't' .pane = some (t, dst))
    (srcTgt : zoomTarget (floatingTargetGiven g st cmd) st inv cmd 's' .pane { defaultMarked := true } = some (s, src))
    (srcPane : (s.pane >>= paneIn src) = some source)
    (hasFloat : src.floating.isSome || dst.floating.isSome = true)
    (inWindow : ∀ p, t.pane = some p → p ∈ dst.panes.map Pane.id)
    (hretFits : src.id = dst.id → source.id = t.pane.getD dst.focus.active →
      (floatLayoutOf (floatingTargetGiven g st cmd) st dst).root.isFloat (t.pane.getD dst.focus.active) = true →
      (floatLayoutOf (floatingTargetGiven g st cmd) st dst).root.retileFits
        (fun pid => scrollbarExtra (floatingTargetGiven g st cmd) st dst pid)
        (scrollbarExtra (floatingTargetGiven g st cmd) st dst) (t.pane.getD dst.focus.active) = true)
    (wf : WellFormed st)
    (grouped : st.sessions.any (·.group.isSome) = true →
      Groups.GroupsOK st ∧ Groups.Synchronized st ∧ Groups.SafeGroupedKill g st)
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st)
    (beforeTiled : AllTiled st) (noFull : has cmd 'f' = false)
    (ran : runFloatingUnchecked g st inv cmd = some step) :
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  let given := floatingTargetGiven g st cmd
  let id := t.pane.getD dst.focus.active
  have hnotBothNone : (src.floating.isNone && dst.floating.isNone) = false := by
    cases h1 : src.floating <;> cases h2 : dst.floating <;> simp_all
  have hspBind : s.pane.bind (paneIn src) = some source := srcPane
  have dispatch : floatTransition g st inv cmd = some (joinMixed given st inv cmd t src dst source id) := by
    unfold floatTransition
    dsimp only
    rcases name with hnm | ⟨hnm, hnoM, hnoF⟩
    · have h1 : ("join-pane" == "new-pane") = false := rfl
      have h2 : ("join-pane" == "break-pane") = false := rfl
      have h3 : (["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
          "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
          "previous-layout"].contains "join-pane") = true := rfl
      have h4 : (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "join-pane") = false := rfl
      have h5 : ("join-pane" == "swap-pane") = false := rfl
      rw [hnm, h1, h2, h3, h4, h5]
      simp only [Bool.false_eq_true, Bool.not_true, ite_false, ite_true, beq_self_eq_true,
        Bool.false_or, Bool.true_or, tgt, srcTgt, hnotBothNone, Bind.bind, hspBind,
        Option.bind_some, Pure.pure]
      rfl
    · have h1 : ("move-pane" == "new-pane") = false := rfl
      have h2 : ("move-pane" == "break-pane") = false := rfl
      have h3 : (["split-window", "resize-pane", "resize-window", "move-pane", "join-pane", "kill-pane",
          "select-pane", "last-pane", "swap-pane", "rotate-window", "select-layout", "next-layout",
          "previous-layout"].contains "move-pane") = true := rfl
      have h4 : (["last-pane", "rotate-window", "resize-window", "next-layout", "previous-layout"].contains "move-pane") = false := rfl
      have h5 : ("move-pane" == "swap-pane") = false := rfl
      have h6 : ("move-pane" == "join-pane") = false := rfl
      rw [hnm, h1, h2, h3, h4, h5, h6]
      simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false, ite_false, ite_true,
        beq_self_eq_true, Bool.false_or, Bool.true_and, hnoM, hnoF, tgt, srcTgt,
        hnotBothNone, Bind.bind, hspBind, Option.bind_some, Pure.pure]
      rfl
  unfold runFloatingUnchecked at ran
  rw [dispatch] at ran
  simp only [Option.map_some, Option.some.injEq] at ran
  rw [← ran]
  apply finishFloating_property
    (P := fun u => WellFormed u ∧ FloatingOKState u ∧ ZoomOKState g u ∧ AllTiled u)
    ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
  have hdstMem := zoomTarget_mem tgt
  have hidMem : id ∈ dst.panes.map Pane.id := by
    cases hp : t.pane with
    | none => simpa [id, hp] using (wf.windowsValid dst hdstMem).activePane
    | some q => simpa [id, hp] using inWindow q hp
  have hpa : source ∈ src.panes := by
    cases hsp : s.pane with
    | none => simp [hsp] at srcPane
    | some pid => exact paneIn_mem (by simpa [hsp] using srcPane)
  exact joinMixed_invariants wf grouped (zoomTarget_mem srcTgt) hdstMem hpa hidMem hretFits
    beforeFl beforeZoom beforeTiled noFull

end Tmuxspec.Server.Panes
