import Tmuxspec.Server.PanesWfRemoval

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds

theorem swapId_perm (a b : Nat) {ids : List Nat} (nd : ids.Nodup)
    (ha : a ∈ ids) (hb : b ∈ ids) : (ids.map (Cell.swapId a b)).Perm ids := by
  have live (i : Nat) (hi : i ∈ ids) : Cell.swapId a b i ∈ ids := by
    unfold Cell.swapId
    split
    · exact hb
    · split
      · exact ha
      · exact hi
  have involution (i : Nat) : Cell.swapId a b (Cell.swapId a b i) = i := by
    by_cases h : a = b
    · subst b
      by_cases hi : i = a <;> simp [Cell.swapId, hi]
    · by_cases ha : i = a <;> by_cases hb : i = b <;>
        simp_all [Cell.swapId, Ne.symm h]
  have oneToOne : Function.Injective (Cell.swapId a b) := by
    intro x y eq
    have h := congrArg (Cell.swapId a b) eq
    simpa only [involution] using h
  apply (List.perm_ext_iff_of_nodup (nd.map _ (fun _ _ ne e => ne (oneToOne e))) nd).mpr
  intro i
  constructor
  · intro hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact live j hj
  · intro hi
    exact List.mem_map.mpr ⟨Cell.swapId a b i, live i hi, involution i⟩

theorem activate_layout (st : State) (w : Window) (id : Nat) :
    (activate st w id).2.layout = w.layout := by
  unfold activate
  split <;> rfl

theorem activate_id (st : State) (w : Window) (id : Nat) :
    (activate st w id).2.id = w.id := by
  unfold activate
  split <;> rfl

theorem activate_ids (st : State) (w : Window) (id : Nat) :
    (activate st w id).2.panes.map Pane.id = w.panes.map Pane.id := by
  unfold activate
  split
  · rfl
  · exact modifyPane_ids _ _ _ (fun _ => rfl)

theorem activate_valid {st : State} {w : Window} {id : Nat} (v : w.Valid)
    (live : id ∈ w.panes.map Pane.id) : (activate st w id).2.Valid := by
  unfold activate
  split
  · exact v
  · have focus := selectFocus_valid v live
    exact modifyPane_valid (w := { w with focus := w.focus.select id }) focus (fun _ => rfl)

theorem activate_wf {st : State} (w : Window) (id : Nat) (wf : WellFormed st) :
    WellFormed (activate st w id).1 := by
  unfold activate
  split
  · exact wf
  · exact freshActivePoint_wellFormed wf

theorem activate_windows (st : State) (w : Window) (id : Nat) :
    (activate st w id).1.windows = st.windows := by
  unfold activate
  split <;> rfl

theorem sameSwap_preserves {st : State} {w : Window} {src dst : Pane}
    (wf : WellFormed st) (hw : w ∈ st.windows) (hs : src.id ∈ w.panes.map Pane.id)
    (ht : dst.id ∈ w.panes.map Pane.id) (d : Bool) :
    Preserves st (applySwap st w w src dst d).state := by
  by_cases same : (src.id == dst.id) = true
  · simpa only [applySwap, same, ite_true, success] using Preserves.refl st
  simp only [applySwap, same, ite_false, beq_self_eq_true, ite_true]
  let l := { w.layout with paneOrder := some w.layout.paneIds }
  let after := match l.exec (.swap src.id dst.id) with | .done l' => l' | _ => l
  let swapped := withSwappedLayout w after src dst
  have old := wf.windowsValid w hw
  have listed : after.paneIds = w.layout.paneIds.map (Cell.swapId src.id dst.id) := by
    have hit : (l.paneIds.contains src.id && l.paneIds.contains dst.id) = true := by
      change (w.layout.paneIds.contains src.id && w.layout.paneIds.contains dst.id) = true
      simp [List.contains_eq_mem, ← old.paneOrder, hs, ht]
    simp only [after, Layout.exec, hit, ite_true]
    simp only [Layout.paneIds, l, Option.map_some, Option.getD_some]
  have cells : after.root.paneIds = w.layout.root.paneIds.map (Cell.swapId src.id dst.id) := by
    have hit : (l.paneIds.contains src.id && l.paneIds.contains dst.id) = true := by
      change (w.layout.paneIds.contains src.id && w.layout.paneIds.contains dst.id) = true
      simp [List.contains_eq_mem, ← old.paneOrder, hs, ht]
    simp only [after, Layout.exec, hit, ite_true, Cell.swapPanes, mapped_cell_ids]
    rfl
  have perm : after.paneIds.Perm (w.panes.map Pane.id) := by
    rw [listed, ← old.paneOrder]
    exact swapId_perm _ _ (window_pane_ids_nodup wf hw) hs ht
  have order : swapped.panes.map Pane.id = after.paneIds :=
    (swapPaneRecords_ids src dst w.panes).trans
      ((congrArg (List.map (Cell.swapId src.id dst.id)) old.paneOrder).trans listed.symm)
  have valid : swapped.Valid := by
    refine ⟨?_, order, ?_, ?_, ?_⟩
    · change after.root.paneIds ≠ []
      rw [cells]
      exact fun h => old.layoutHasPane (List.map_eq_nil_iff.mp h)
    · change after.paneIds.Perm after.root.paneIds
      rw [listed, cells]
      exact old.paneCells.map _
    · exact order.symm ▸ perm.mem_iff.mpr old.activePane
    · exact ⟨old.lastPanes.1, fun id hm =>
        order.symm ▸ perm.mem_iff.mpr (old.lastPanes.2 id hm)⟩
  have keep : WF w.layout.root → WF after.root := by
    intro hwf
    by_cases hit : (l.paneIds.contains src.id && l.paneIds.contains dst.id) = true
    · simp only [after, Layout.exec, hit, ite_true, Cell.swapPanes]
      exact Cell.mapPaneIds_wf _ _ hwf
    · simp only [after, Layout.exec, hit, ite_false]
      exact hwf
  have finishSwap (mid : State) (new : Window) (pre : Preserves st mid) (hmem : w ∈ mid.windows)
      (hkey : new.id = w.id) (v : new.Valid) (ids : new.panes.map Pane.id = after.paneIds)
      (geometry : new.layout = after) :
      Preserves st (replaceWindow mid new) :=
    pre.trans (localWindow_preserves (pre.wf wf) hmem hkey.symm v (ids.symm ▸ perm) (geometry.symm ▸ keep))
  have second (mid : State) (new : Window) (pre : Preserves st mid) (hmem : w ∈ mid.windows)
      (hkey : new.id = w.id) (v : new.Valid) (ids : new.panes.map Pane.id = after.paneIds)
      (geometry : new.layout = after) :
      Preserves st (replaceWindow
        (if swapDetachedFor w d && new.focus.active == dst.id then (activate mid new src.id).1 else mid)
        (if swapDetachedFor w d && new.focus.active == dst.id then (activate mid new src.id).2 else new)) := by
    split <;> rename_i h
    · exact finishSwap _ _ (pre.trans ⟨activate_wf _ _, by rw [paneRegistry, activate_windows]; exact .refl _,
          by intro w hw; rw [activate_windows] at hw; exact ⟨w, hw, rfl, id⟩⟩)
        (by rwa [activate_windows]) ((activate_id _ _ _).trans hkey)
        (activate_valid v (ids.symm ▸ perm.mem_iff.mpr hs))
        ((activate_ids _ _ _).trans ids) ((activate_layout _ _ _).trans geometry)
    · exact finishSwap mid new pre hmem hkey v ids geometry
  change Preserves st (let (mid, new, _) :=
    if !(swapDetachedFor w d) || swapped.focus.active == src.id then
      let (mid, new) := activate st swapped dst.id
      (mid, new, if new.focus.active == w.focus.active then [] else ["window-pane-changed"])
    else (st, swapped, [])
    let (mid, new, _) := if swapDetachedFor w d && new.focus.active == dst.id then
      let (mid, new) := activate mid new src.id
      (mid, new, ["window-pane-changed"])
    else (mid, new, [])
    replaceWindow mid new)
  by_cases firstSwap : (!(swapDetachedFor w d) || swapped.focus.active == src.id) = true
  · rw [ite_eq_left firstSwap]
    dsimp only
    have p : Preserves st (activate st swapped dst.id).1 :=
      ⟨activate_wf _ _, by rw [paneRegistry, activate_windows]; exact .refl _,
        by intro w hw; rw [activate_windows] at hw; exact ⟨w, hw, rfl, id⟩⟩
    have result := second _ _ p (by rwa [activate_windows]) (activate_id st swapped dst.id)
      (activate_valid (st := st) valid (order.symm ▸ perm.mem_iff.mpr ht))
      ((activate_ids st swapped dst.id).trans order) (activate_layout st swapped dst.id)
    split <;> rename_i h
    · simpa only [ite_eq_left h] using result
    · simpa only [ite_eq_right h] using result
  · rw [ite_eq_right firstSwap]
    dsimp only
    have result := second st swapped (Preserves.refl _) hw rfl valid order rfl
    split <;> rename_i h
    · simpa only [ite_eq_left h] using result
    · simpa only [ite_eq_right h] using result

def swapCandidates (st : State) (cmd : Command) (s t : Find.FindState)
    (dst : Window) : Option (Window × Pane × Pane) := do
  let to ← t.pane >>= paneIn dst
  let fromWindow ← targetWindow st s
  let origin ← s.pane >>= paneIn fromWindow
  if has cmd 'D' || has cmd 'U' then
    let id := adjacentId dst.layout.paneIds to.id (has cmd 'D')
    let origin ← paneIn dst id
    return (dst, origin, to)
  else return (fromWindow, origin, to)

theorem paneIn_mem {w : Window} {id : Nat} {p : Pane} (h : paneIn w id = some p) :
    p ∈ w.panes := List.mem_of_find?_eq_some h

theorem paneBound_mem {w : Window} {id : Option Nat} {p : Pane}
    (h : id >>= paneIn w = some p) : p ∈ w.panes := by
  cases id with
  | none => contradiction
  | some i => exact paneIn_mem h

theorem swapCandidates_mem {st : State} {cmd : Command} {s t : Find.FindState}
    {src dst : Window} {a b : Pane} (hdst : dst ∈ st.windows)
    (h : swapCandidates st cmd s t dst = some (src, a, b)) :
    src ∈ st.windows ∧ a ∈ src.panes ∧ b ∈ dst.panes := by
  unfold swapCandidates at h
  cases ht : t.pane >>= paneIn dst with
  | none => simp [ht] at h
  | some to =>
    simp only [ht, Option.bind_some] at h
    cases hs : targetWindow st s with
    | none => simp [hs] at h
    | some originWindow =>
      simp only [hs, Option.bind_some] at h
      cases ha : s.pane.bind (paneIn originWindow) with
      | none => simp [ha] at h
      | some origin =>
        simp [ha] at h
        split at h
        · cases e : paneIn dst (adjacentId dst.layout.paneIds to.id (has cmd 'D')) with
          | none => simp [e] at h
          | some p =>
            simp [e, Pure.pure] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨hdst, paneIn_mem e, paneBound_mem ht⟩
        · simp [Pure.pure] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨targetWindow_mem hs, paneBound_mem ha, paneBound_mem ht⟩

theorem replaceWindow_geometry {st : State} {old new : Window}
    (unique : (st.windows.map Window.id).Nodup) (member : old ∈ st.windows)
    (key : new.id = old.id) (keep : WF old.layout.root → WF new.layout.root) :
    TilingKept st (replaceWindow st new) := by
  intro w hw
  obtain ⟨before, hb, eq⟩ := List.mem_map.mp hw
  by_cases same : before.id = new.id
  · have original := same_of_mem_nodup_map unique hb member (same.trans key)
    subst before
    have h : new = w := by simpa [same] using eq
    exact ⟨old, member, same.trans (congrArg Window.id h), fun tiled => h ▸ keep tiled⟩
  · have h : before = w := by simpa [same] using eq
    exact ⟨before, hb, congrArg Window.id h, fun tiled => h ▸ tiled⟩

theorem replaceTwoWindows_geometry {st : State} {left right left' right' : Window}
    (unique : (st.windows.map Window.id).Nodup) (src : left ∈ st.windows) (dst : right ∈ st.windows)
    (distinct : left.id ≠ right.id) (leftKey : left'.id = left.id) (rightKey : right'.id = right.id)
    (leftRoot : WF left.layout.root → WF left'.layout.root)
    (rightRoot : WF right.layout.root → WF right'.layout.root) :
    TilingKept st (replaceWindow (replaceWindow st left') right') := by
  have first := replaceWindow_geometry unique src leftKey leftRoot
  have keys : ((replaceWindow st left').windows.map Window.id) = st.windows.map Window.id :=
    map_replace_key Window.id Window.id left' st.windows (fun _ _ h => h)
  have present : right ∈ (replaceWindow st left').windows := by
    apply List.mem_map.mpr
    refine ⟨right, dst, ?_⟩
    have different : right.id ≠ left'.id := fun h => distinct (leftKey.symm.trans h.symm)
    simp [different]
  exact first.trans (replaceWindow_geometry (keys.symm ▸ unique) present rightKey rightRoot)

theorem paneWindow_unique {st : State} {a b : Window} {id : Nat}
    (wf : WellFormed st) (ha : a ∈ st.windows) (hb : b ∈ st.windows)
    (pa : id ∈ a.panes.map Pane.id) (pb : id ∈ b.panes.map Pane.id) : a = b := by
  have owned (w : Window) (hm : w ∈ st.windows) (hp : id ∈ w.panes.map Pane.id) :
      (id, w.id) ∈ paneOwners st.windows := by
    obtain ⟨p, ph, rfl⟩ := List.mem_map.mp hp
    exact List.mem_flatMap.mpr ⟨w, hm, List.mem_map_of_mem ph⟩
  have eq := same_of_mem_nodup_map wf.paneIds (owned a ha pa) (owned b hb pb) rfl
  exact same_of_mem_nodup_map wf.windowIds ha hb (congrArg Prod.snd eq)

theorem flatMap_equal_on {xs : List α} {f g : α → List β}
    (equal : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatMap_cons, List.flatMap_cons, equal a (by simp)]
    rw [ih (fun b hb => equal b (List.mem_cons_of_mem _ hb))]

theorem swap_other_id {a b id : Nat} (notA : id ≠ a) (notB : id ≠ b) :
    Cell.swapId a b id = id := by
  simp [Cell.swapId, notA, notB]

theorem activate_focus (st : State) (w : Window) (id : Nat) :
    (activate st w id).2.focus = w.focus.select id := by
  unfold activate
  split
  · rename_i same
    simp [Focus.select, beq_iff_eq.mp same]
  · rfl

theorem exchange_focus {w : Window} {ids : List Nat} {going coming : Nat} (old : w.Valid)
    (fresh : coming ∉ w.panes.map Pane.id)
    (belongs : ∀ i, i ∈ ids ↔ i = coming ∨ i ∈ w.panes.map Pane.id ∧ i ≠ going)
    (changeFocus : Bool) (active : w.focus.active = going → changeFocus = true) :
    let focus := if changeFocus then w.focus.select coming else w.focus
    let focus := { focus with last := focus.last.erase going }
    focus.active ∈ ids ∧ focus.last.Nodup ∧
      ∀ i ∈ focus.last, i ∈ ids := by
  cases changeFocus with
  | false =>
    have dead : w.focus.active ≠ going := fun e => Bool.noConfusion (active e)
    refine ⟨(belongs _).mpr (.inr ⟨old.activePane, dead⟩), old.lastPanes.1.erase _, ?_⟩
    intro i hi
    obtain ⟨ne, last⟩ := old.lastPanes.1.mem_erase_iff.mp hi
    exact (belongs _).mpr (.inr ⟨old.lastPanes.2 i last, ne⟩)
  | true =>
    have different : coming ≠ w.focus.active := fun eq => fresh (eq.symm ▸ old.activePane)
    simp only [Bool.true_eq, ite_true, Focus.select, different, ite_false]
    let tail := (w.focus.last.erase coming).erase w.focus.active
    let history := w.focus.active :: tail
    have nd : history.Nodup :=
      List.nodup_cons.mpr ⟨(old.lastPanes.1.erase coming).not_mem_erase, (old.lastPanes.1.erase coming).erase _⟩
    refine ⟨(belongs _).mpr (.inl rfl), nd.erase _, ?_⟩
    intro i hi
    obtain ⟨neq, was⟩ := nd.mem_erase_iff.mp hi
    rcases List.mem_cons.mp was with eq | ht
    · exact (belongs _).mpr (.inr ⟨eq.symm ▸ old.activePane, neq⟩)
    · have oldMem := List.mem_of_mem_erase (List.mem_of_mem_erase ht)
      exact (belongs _).mpr (.inr ⟨old.lastPanes.2 i oldMem, neq⟩)

theorem paneExchange_valid (st : State) {w : Window} {going coming : Pane} (v : w.Valid)
    (fresh : coming.id ∉ w.panes.map Pane.id) (present : going.id ∈ w.panes.map Pane.id)
    (detached : Bool) :
    let rebuilt := exchangeLayoutPane w going coming
    let activated := if !detached || rebuilt.focus.active == going.id then
      (activate st rebuilt coming.id).2 else rebuilt
    ({ activated with focus := { activated.focus with last := activated.focus.last.erase going.id } } : Window).Valid := by
  let rename := fun i => if i == going.id then coming.id else i
  let layout : Layout := { w.layout with
    root := w.layout.root.mapPaneIds rename
    paneOrder := some (w.layout.paneIds.map rename) }
  let rebuilt := exchangeLayoutPane w going coming
  let useIncoming := !detached || rebuilt.focus.active == going.id
  let activated := if useIncoming then (activate st rebuilt coming.id).2 else rebuilt
  let updated := { activated with focus := { activated.focus with last := activated.focus.last.erase going.id } }
  change updated.Valid
  have paneOrder : layout.paneIds = w.layout.paneIds.map rename := rfl
  have rebuiltIds : rebuilt.panes.map Pane.id = layout.paneIds :=
    (exchangePaneRecords_ids going coming w.panes).trans ((congrArg (List.map rename) v.paneOrder).trans paneOrder.symm)
  have updatedIds : updated.panes.map Pane.id = layout.paneIds := by
    change activated.panes.map Pane.id = _
    dsimp only [activated]
    split
    · exact (activate_ids _ _ _).trans rebuiltIds
    · exact rebuiltIds
  have root : updated.layout = layout := by
    change activated.layout = _
    dsimp only [activated]
    split
    · exact activate_layout _ _ _
    · rfl
  have focus : activated.focus = if useIncoming then w.focus.select coming.id else w.focus := by
    dsimp only [activated]
    split
    · exact activate_focus _ _ _
    · rfl
  have need (eq : w.focus.active = going.id) : useIncoming = true := by
    change (!detached || w.focus.active == going.id) = true
    simp [eq]
  have belongs (i : Nat) : i ∈ layout.paneIds ↔
      i = coming.id ∨ i ∈ w.panes.map Pane.id ∧ i ≠ going.id := by
    rw [paneOrder, ← v.paneOrder]
    constructor
    · intro hi
      obtain ⟨j, hm, eq⟩ := List.mem_map.mp hi
      unfold rename at eq
      split at eq
      · exact .inl eq.symm
      · rename_i no
        have ne : j ≠ going.id := fun e => no (beq_iff_eq.mpr e)
        exact .inr ⟨eq ▸ hm, eq ▸ ne⟩
    · rintro (rfl | ⟨hm, ne⟩)
      · exact List.mem_map.mpr ⟨going.id, present, by simp [rename]⟩
      · exact List.mem_map.mpr ⟨i, hm, by simp [rename, ne]⟩
  have focusValid := exchange_focus v fresh belongs useIncoming need
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [root, show layout.root = _ from rfl, mapped_cell_ids]
    exact fun h => v.layoutHasPane (List.map_eq_nil_iff.mp h)
  · rw [updatedIds, root]
  · rw [root, paneOrder, show layout.root = _ from rfl, mapped_cell_ids]
    exact v.paneCells.map rename
  · change activated.focus.active ∈ updated.panes.map Pane.id
    rw [focus, updatedIds]
    exact focusValid.1
  · change (activated.focus.last.erase going.id).Nodup ∧
      ∀ i ∈ activated.focus.last.erase going.id, i ∈ updated.panes.map Pane.id
    rw [updatedIds, focus]
    exact focusValid.2

def exchangeItem [DecidableEq α] (a b x : α) : α :=
  if x = a then b else if x = b then a else x

theorem exchangeItem_perm [DecidableEq α] {a b : α} {xs : List α} (nd : xs.Nodup)
    (ha : a ∈ xs) (hb : b ∈ xs) : (xs.map (exchangeItem a b)).Perm xs := by
  have live (x : α) (hx : x ∈ xs) : exchangeItem a b x ∈ xs := by
    unfold exchangeItem
    split
    · exact hb
    · split
      · exact ha
      · exact hx
  have twice (x : α) : exchangeItem a b (exchangeItem a b x) = x := by
    by_cases h : a = b
    · subst b
      by_cases eq : x = a <;> simp [exchangeItem, eq]
    · by_cases aKey : x = a <;> by_cases bKey : x = b <;>
        simp_all [exchangeItem, Ne.symm h]
  have inject : Function.Injective (exchangeItem a b) := by
    intro x y eq
    simpa only [twice] using congrArg (exchangeItem a b) eq
  apply (List.perm_ext_iff_of_nodup (nd.map _ (fun _ _ ne eq => ne (inject eq))) nd).mpr
  intro x
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    exact live i hi
  · intro h
    exact List.mem_map.mpr ⟨exchangeItem a b x, live x h, twice x⟩

theorem chooseSwap_state (st : State) (w : Window) (going coming : Nat) (detached : Bool) :
    let out := (if !detached || w.focus.active == going then activate st w coming else (st, w)).1
    out = { st with nextActivePoint := out.nextActivePoint } := by
  dsimp only
  split
  · unfold activate
    split <;> cases st <;> rfl
  · cases st
    rfl

theorem applySwap_effect {st : State} {src dst : Window} {a b : Pane} (wf : WellFormed st)
    (hs : src ∈ st.windows) (ht : dst ∈ st.windows) (pa : a ∈ src.panes) (pb : b ∈ dst.panes)
    (detached : Bool) :
    TilingKept st (applySwap st src dst a b detached).state ∧
      (paneRegistry (applySwap st src dst a b detached).state).Perm (paneRegistry st) ∧
      WellFormed (applySwap st src dst a b detached).state := by
  by_cases same : src.id = dst.id
  · have equal := same_of_mem_nodup_map wf.windowIds hs ht same
    subst dst
    have h := sameSwap_preserves wf hs (List.mem_map_of_mem pa) (List.mem_map_of_mem pb) detached
    exact ⟨h.geometry, h.panes, h.wf wf⟩
  by_cases pane : a.id = b.id
  · simpa only [applySwap, pane, beq_self_eq_true, ite_true, success] using
      (show TilingKept st st ∧ (paneRegistry st).Perm (paneRegistry st) ∧
        WellFormed st from
        ⟨(Preserves.refl st).geometry, .refl _, wf⟩)
  simp only [applySwap, beq_eq_false_iff_ne.mpr pane, beq_eq_false_iff_ne.mpr same,
    Bool.false_eq_true, ite_false]
  let move := exchangeLayoutPane
  let removeHistory := fun (w : Window) (p : Pane) =>
    { w with focus := { w.focus with last := w.focus.last.erase p.id } }
  let choose := fun (st : State) (w : Window) (going incoming : Pane) =>
    if !(swapDetachedFor w detached) || w.focus.active == going.id then activate st w incoming.id else (st, w)
  have keys (mid : State) (w : Window) (going incoming : Pane) :
      (choose mid (move w going incoming) going incoming).2.id = w.id := by
    dsimp only [choose]
    split
    · rw [activate_id]
      rfl
    · rfl
  have layouts (mid : State) (w : Window) (going incoming : Pane)
      (h : WF w.layout.root) : WF (choose mid (move w going incoming) going incoming).2.layout.root := by
    dsimp only [choose]
    split
    · rw [activate_layout]
      exact Cell.mapPaneIds_wf _ _ h
    · exact Cell.mapPaneIds_wf _ _ h
  have windows (mid : State) (w : Window) (going incoming : Pane) :
      (choose mid (move w going incoming) going incoming).1.windows = mid.windows := by
    dsimp only [choose]
    split
    · exact activate_windows _ _ _
    · rfl
  let left := choose st (move src a b) a b
  let right := choose left.1 (move dst b a) b a
  let opts := Options.reparentPane (Options.reparentPane right.1.options a.id dst.id) b.id src.id
  let mid := { displacePaneMark right.1 a.id b.id with options := opts }
  let changed := replaceWindow
    (replaceWindow mid (removeHistory left.2 a)) (removeHistory right.2 b)
  change TilingKept st changed ∧ (paneRegistry changed).Perm (paneRegistry st) ∧
    WellFormed changed
  have origins : mid.windows = st.windows := (windows _ _ _ _).trans (windows _ _ _ _)
  have sameWindows :
      (replaceWindow (replaceWindow mid (removeHistory left.2 a)) (removeHistory right.2 b)).windows =
      (replaceWindow (replaceWindow st (removeHistory left.2 a)) (removeHistory right.2 b)).windows := by
    dsimp only [replaceWindow]
    rw [origins]
  constructor
  · intro w hw
    rw [sameWindows] at hw
    exact replaceTwoWindows_geometry (left' := removeHistory left.2 a) (right' := removeHistory right.2 b)
      wf.windowIds hs ht same (keys st src a b) (keys left.1 dst b a)
      (layouts st src a b) (layouts left.1 dst b a) w hw
  · let swap := Cell.swapId a.id b.id
    let view := fun w : Window => w.panes.map Pane.id
    have liveA : a.id ∈ paneRegistry st := by
      rw [paneRegistry, paneOwners_ids]
      exact List.mem_flatMap.mpr ⟨src, hs, List.mem_map_of_mem pa⟩
    have liveB : b.id ∈ paneRegistry st := by
      rw [paneRegistry, paneOwners_ids]
      exact List.mem_flatMap.mpr ⟨dst, ht, List.mem_map_of_mem pb⟩
    have moved (first : State) (w : Window) (going incoming : Pane) (hw : w ∈ st.windows) :
        view (choose first (move w going incoming) going incoming).2 =
          (view w).map (fun i => if i == going.id then incoming.id else i) := by
      have original : view (move w going incoming) =
          (view w).map (fun i => if i == going.id then incoming.id else i) :=
        exchangePaneRecords_ids going incoming w.panes
      dsimp only [choose]
      split
      · exact (activate_ids _ _ _).trans original
      · exact original
    have bNotSrc : b.id ∉ view src := fun hp =>
      same (congrArg Window.id (paneWindow_unique wf hs ht hp (List.mem_map_of_mem pb)))
    have aNotDst : a.id ∉ view dst := fun hp =>
      same (congrArg Window.id (paneWindow_unique wf hs ht (List.mem_map_of_mem pa) hp))
    have leftMap : view (removeHistory left.2 a) = (view src).map swap := by
      change view left.2 = _
      rw [moved st src a b hs]
      apply List.map_congr_left
      intro i hi
      have ne : i ≠ b.id := fun e => bNotSrc (e ▸ hi)
      simp [swap, Cell.swapId, ne]
    have rightMap : view (removeHistory right.2 b) = (view dst).map swap := by
      change view right.2 = _
      rw [moved left.1 dst b a ht]
      apply List.map_congr_left
      intro i hi
      have ne : i ≠ a.id := fun e => aNotDst (e ▸ hi)
      simp [swap, Cell.swapId, ne]
    let l := removeHistory left.2 a
    let r := removeHistory right.2 b
    have lKey : l.id = src.id := keys st src a b
    have rKey : r.id = dst.id := keys left.1 dst b a
    let update := fun w : Window => if w.id == r.id then r else if w.id == l.id then l else w
    have winList : changed.windows = st.windows.map update := by
      rw [sameWindows]
      simp only [replaceWindow, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro w _
      change (if (if w.id == l.id then l else w).id == r.id then r else if w.id == l.id then l else w) =
        (if w.id == r.id then r else if w.id == l.id then l else w)
      have no : l.id ≠ r.id := fun h => same (lKey.symm.trans (h.trans rKey))
      by_cases lk : w.id = l.id <;> by_cases rk : w.id = r.id
      · exact (no (lk.symm.trans rk)).elim
      · simp [update, lk, rk, no]
      · simp [update, lk, rk, Ne.symm no]
      · simp [update, lk, rk]
    have keyKept (w : Window) : (update w).id = w.id := by
      dsimp only [update]
      split
      · symm; exact beq_iff_eq.mp (by assumption)
      · split
        · symm; exact beq_iff_eq.mp (by assumption)
        · rfl
    have swappedPanes (w : Window) (hw : w ∈ st.windows) :
        view (update w) = (view w).map swap := by
      dsimp only [update]
      by_cases rk : w.id = r.id
      · rw [ite_eq_left (beq_iff_eq.mpr rk)]
        have eq := same_of_mem_nodup_map wf.windowIds hw ht (rk.trans rKey)
        subst w
        exact rightMap
      · rw [ite_eq_right (fun h => rk (beq_iff_eq.mp h))]
        by_cases lk : w.id = l.id
        · rw [ite_eq_left (beq_iff_eq.mpr lk)]
          have eq := same_of_mem_nodup_map wf.windowIds hw hs (lk.trans lKey)
          subst w
          exact leftMap
        · rw [ite_eq_right (fun h => lk (beq_iff_eq.mp h))]
          symm
          calc
            _ = (view w).map id := by
              apply List.map_congr_left
              intro i hi
              have noA : i ≠ a.id := fun eq => lk (congrArg Window.id
                (paneWindow_unique wf hw hs (eq ▸ hi) (List.mem_map_of_mem pa)) |>.trans lKey.symm)
              have noB : i ≠ b.id := fun eq => rk (congrArg Window.id
                (paneWindow_unique wf hw ht (eq ▸ hi) (List.mem_map_of_mem pb)) |>.trans rKey.symm)
              exact swap_other_id noA noB
            _ = view w := List.map_id _
    let swapOwner : Nat × Nat → Nat × Nat := fun q => (swap q.1, q.2)
    have exactOwners : paneOwners changed.windows = (paneOwners st.windows).map swapOwner := by
      rw [winList]
      simp only [paneOwners, List.flatMap_map, List.map_flatMap, Function.comp_def]
      apply flatMap_equal_on
      intro w hm
      have out : ((update w).panes.map Pane.id).map (·, (update w).id) =
          w.panes.map (fun p => swapOwner (p.id, w.id)) := by
        change (view (update w)).map (·, (update w).id) = _
        rw [keyKept, swappedPanes w hm]
        simp only [view, List.map_map, Function.comp_def, swapOwner]
      simpa only [List.map_map, Function.comp_def] using out
    have exactIds : paneRegistry changed = (paneRegistry st).map swap := by
      simp only [paneRegistry, exactOwners, List.map_map, Function.comp_def, swapOwner]
    have global : (paneRegistry changed).Perm (paneRegistry st) := by
      rw [exactIds]
      exact swapId_perm _ _ wf.paneIds liveA liveB
    refine ⟨global, ?_⟩
    have pick (first : State) (w : Window) (out incoming : Pane) :
        (choose first w out incoming).2 =
          if !(swapDetachedFor w detached) || w.focus.active == out.id then (activate first w incoming.id).2 else w := by
      dsimp only [choose]
      split <;> rfl
    have leftValid : l.Valid := by
      change (removeHistory (choose st (move src a b) a b).2 a).Valid
      rw [pick]
      exact paneExchange_valid st (wf.windowsValid src hs) bNotSrc (List.mem_map_of_mem pa) (swapDetachedFor (move src a b) detached)
    have rightValid : r.Valid := by
      change (removeHistory (choose left.1 (move dst b a) b a).2 b).Valid
      rw [pick]
      exact paneExchange_valid left.1 (wf.windowsValid dst ht) aNotDst (List.mem_map_of_mem pb) (swapDetachedFor (move dst b a) detached)
    have windowValid (w : Window) (hm : w ∈ st.windows) : (update w).Valid := by
      dsimp only [update]
      split
      · exact rightValid
      · split
        · exact leftValid
        · exact wf.windowsValid w hm
    have keptWin (w : Window) (hm : w ∈ st.windows) : update w ∈ changed.windows := by
      rw [winList]
      exact List.mem_map_of_mem hm
    have windowKeys : changed.windows.map Window.id = st.windows.map Window.id := by
      rw [winList, List.map_map, ← List.map_id st.windows]
      apply List.map_congr_left
      intro w _
      exact keyKept w
    have lframe : left.1 = { st with nextActivePoint := left.1.nextActivePoint } :=
      chooseSwap_state st (move src a b) a.id b.id (swapDetachedFor (move src a b) detached)
    have rframe : right.1 = { left.1 with nextActivePoint := right.1.nextActivePoint } :=
      chooseSwap_state left.1 (move dst b a) b.id a.id (swapDetachedFor (move dst b a) detached)
    have origin {α : Type} (f : State → α) (h : ∀ s point, f { s with nextActivePoint := point } = f s) :
        f right.1 = f st := by
      calc
        f right.1 = f { left.1 with nextActivePoint := right.1.nextActivePoint } := congrArg f rframe
        _ = f left.1 := h _ _
        _ = f { st with nextActivePoint := left.1.nextActivePoint } := congrArg f lframe
        _ = f st := h _ _
    have sessions : changed.sessions = st.sessions := origin State.sessions (fun _ _ => rfl)
    have clients : changed.clients = st.clients := origin State.clients (fun _ _ => rfl)
    have marked : changed.marked =
        st.marked.filter (fun m => !(m.pane == a.id || m.pane == b.id)) :=
      origin (fun s => (displacePaneMark s a.id b.id).marked) (fun _ _ => rfl)
    have nextSession : changed.nextSession = st.nextSession := origin State.nextSession (fun _ _ => rfl)
    have nextWindow : changed.nextWindow = st.nextWindow := origin State.nextWindow (fun _ _ => rfl)
    have nextPane : changed.nextPane = st.nextPane := origin State.nextPane (fun _ _ => rfl)
    have oldOptions : right.1.options = st.options := origin State.options (fun _ _ => rfl)
    let reparent : Nat × Nat → Nat × Nat := fun q =>
      (q.1, if q.1 == b.id then src.id else if q.1 == a.id then dst.id else q.2)
    have optView : (changed.options.panes.map fun p => (p.id, p.window)) =
        (st.options.panes.map fun p => (p.id, p.window)).map reparent := by
      change (opts.panes.map fun p => (p.id, p.window)) = _
      dsimp only [opts]
      rw [oldOptions]
      simp only [Options.reparentPane, List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro p _
      by_cases sent : p.id = a.id <;> by_cases received : p.id = b.id <;>
        simp [reparent, sent, received, pane, Ne.symm pane]
    have paneSrc : (a.id, src.id) ∈ paneOwners st.windows :=
      List.mem_flatMap.mpr ⟨src, hs, List.mem_map_of_mem pa⟩
    have paneDst : (b.id, dst.id) ∈ paneOwners st.windows :=
      List.mem_flatMap.mpr ⟨dst, ht, List.mem_map_of_mem pb⟩
    have inject : (paneOwners st.windows).Nodup := by
      have p : ((paneOwners st.windows).map Prod.fst).Pairwise (· ≠ ·) := wf.paneIds
      exact (List.pairwise_map.mp p).imp (fun ne eq => ne (congrArg Prod.fst eq))
    let exch := exchangeItem (a.id, src.id) (b.id, dst.id)
    have order := (exchangeItem_perm inject paneSrc paneDst).map swapOwner
    have reorder : (paneOwners st.windows).map reparent =
        ((paneOwners st.windows).map exch).map swapOwner := by
      rw [List.map_map]
      apply List.map_congr_left
      intro q hq
      by_cases ha : q.1 = a.id
      · have eq := same_of_mem_nodup_map wf.paneIds hq paneSrc ha
        subst q
        simp [reparent, exch, exchangeItem, swapOwner, swap, Cell.swapId, pane, Ne.symm pane]
      · by_cases hb : q.1 = b.id
        · have eq := same_of_mem_nodup_map wf.paneIds hq paneDst hb
          subst q
          simp [reparent, exch, exchangeItem, swapOwner, swap, Cell.swapId, pane, Ne.symm pane]
        · have neA : q ≠ (a.id, src.id) := fun h => ha (congrArg Prod.fst h)
          have neB : q ≠ (b.id, dst.id) := fun h => hb (congrArg Prod.fst h)
          simp [reparent, exch, exchangeItem, swapOwner, swap, Cell.swapId, ha, hb, neA, neB]
    refine ⟨⟨?_, ?_, global.symm.nodup wf.paneIds, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · simpa only [sessions] using wf.sessionIds
    · simpa only [windowKeys] using wf.windowIds
    · simpa only [sessions] using wf.sessionOrder
    · rw [← List.pairwise_map (f := Window.id), windowKeys, List.pairwise_map]
      exact wf.windowOrder
    · rw [sessions, nextSession]
      exact wf.sessionBound
    · intro w hw
      rw [nextWindow]
      rw [winList] at hw
      obtain ⟨old, hm, rfl⟩ := List.mem_map.mp hw
      rw [keyKept]
      exact wf.windowBound old hm
    · intro id hi
      rw [nextPane]
      exact wf.paneBound id (global.mem_iff.mp hi)
    · rw [sessions]
      exact wf.sessionsValid
    · intro w hw
      rw [winList] at hw
      obtain ⟨old, hm, rfl⟩ := List.mem_map.mp hw
      exact windowValid _ hm
    · rw [sessions]
      intro s hm link hl
      obtain ⟨w, hw, matchKey⟩ := wf.linkWindows s hm link hl
      exact ⟨update w, keptWin w hw, (keyKept w).trans matchKey⟩
    · intro w hw
      rw [winList] at hw
      obtain ⟨old, hm, rfl⟩ := List.mem_map.mp hw
      rw [sessions, keyKept]
      exact wf.windowLinks old hm
    · rw [clients, sessions]
      exact wf.clientSessions
    · intro m hm
      rw [marked] at hm
      obtain ⟨kept, miss⟩ := Option.filter_eq_some_iff.mp hm
      have unrelated : m.pane ≠ a.id ∧ m.pane ≠ b.id := by simpa using miss
      obtain ⟨session, hs, link, hl, w, hw, a, b, c, live⟩ := wf.markedPane m kept
      refine ⟨session, sessions.symm ▸ hs, link, hl, update w, keptWin w hw, a, b,
        (keyKept w).trans c, ?_⟩
      change m.pane ∈ view (update w)
      rw [swappedPanes w hw]
      exact List.mem_map.mpr ⟨m.pane, live, swap_other_id unrelated.1 unrelated.2⟩
    · change (opts.sessions.map Prod.fst).Perm (changed.sessions.map Session.id)
      dsimp only [opts, Options.reparentPane]
      rw [sessions, oldOptions]
      exact wf.optionsMatch.sessions
    · change (opts.windows.map Prod.fst).Perm (changed.windows.map Window.id)
      dsimp only [opts, Options.reparentPane]
      rw [windowKeys, oldOptions]
      exact wf.optionsMatch.windows
    · rw [optView, exactOwners]
      exact (wf.optionsMatch.panes.map reparent).trans (reorder ▸ order)

example :
    let src := (windowById beforeMarkedSwap 0).getD default
    let dst := (windowById beforeMarkedSwap 1).getD default
    let a := (paneIn src 0).getD default
    let b := (paneIn dst 1).getD default
    WellFormed (applySwap beforeMarkedSwap src dst a b false).state := by
  intro src dst a b
  have hs : src ∈ beforeMarkedSwap.windows := by
    have live : (windowById beforeMarkedSwap 0).isSome := by
      simp only [beforeMarkedSwap]; checkPaneSequence
    exact List.mem_of_find?_eq_some (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp live) default).symm
  have ht : dst ∈ beforeMarkedSwap.windows := by
    have live : (windowById beforeMarkedSwap 1).isSome := by
      simp only [beforeMarkedSwap]; checkPaneSequence
    exact List.mem_of_find?_eq_some (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp live) default).symm
  have ha : a ∈ src.panes :=
    List.mem_of_find?_eq_some (show paneIn src 0 = some a by
      dsimp only [a, src, beforeMarkedSwap]; checkPaneSequence)
  have hb : b ∈ dst.panes :=
    List.mem_of_find?_eq_some (show paneIn dst 1 = some b by
      dsimp only [b, dst, beforeMarkedSwap]; checkPaneSequence)
  exact (applySwap_effect beforeMarkedSwap_wellFormed hs ht ha hb false).2.2

theorem applySwap_geometry_registry {st : State} {src dst : Window} {a b : Pane} (wf : WellFormed st)
    (hs : src ∈ st.windows) (ht : dst ∈ st.windows) (pa : a ∈ src.panes) (pb : b ∈ dst.panes)
    (detached : Bool) :
    TilingKept st (applySwap st src dst a b detached).state ∧
      (paneRegistry (applySwap st src dst a b detached).state).Perm (paneRegistry st) :=
  let p := applySwap_effect wf hs ht pa pb detached
  ⟨p.1, p.2.1⟩

theorem swapPane_geometry_registry (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) : TilingKept st (swapPane g st inv cmd).state ∧
      (paneRegistry (swapPane g st inv cmd).state).Perm (paneRegistry st) := by
  have same := And.intro (Preserves.refl st).geometry (Preserves.refl st).panes
  unfold swapPane withWindow withTarget
  cases hs : resolveTarget g st inv (flag cmd 's') .pane { defaultMarked := true } with
  | found s =>
    simp only
    cases ht : resolveTarget g st inv (flag cmd 't') .pane {} with
    | found t =>
      simp only
      cases hw : targetWindow st t with
      | none => exact same
      | some dst =>
        dsimp only
        split
        · exact same
        · let result := match swapCandidates st cmd s t dst with
              | none => silentError st
              | some (src, a, b) => applySwap st src dst a b (has cmd 'd')
          change TilingKept st result.state ∧ (paneRegistry result.state).Perm (paneRegistry st)
          dsimp only [result]
          cases result : swapCandidates st cmd s t dst with
          | none => exact same
          | some triple =>
            rcases triple with ⟨src, a, b⟩
            have hdst := targetWindow_mem hw
            obtain ⟨hsrc, ha, hb⟩ := swapCandidates_mem hdst result
            exact applySwap_geometry_registry wf hsrc hdst ha hb _
    | failed => dsimp only [failedTarget]; split <;> exact same
    | fatal => exact same
  | failed => dsimp only [failedTarget]; split <;> exact same
  | fatal => exact same

theorem swapPane_geometry (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) : TilingKept st (swapPane g st inv cmd).state :=
  (swapPane_geometry_registry g inv cmd wf).1

def SameWindowSwap (g : Given) (st : State) (inv : Invocation) (cmd : Command) : Prop :=
  ∀ s t dst src a b,
    resolveTarget g st inv (flag cmd 's') .pane { defaultMarked := true } = .found s →
    resolveTarget g st inv (flag cmd 't') .pane {} = .found t →
    targetWindow st t = some dst →
    swapCandidates st cmd s t dst = some (src, a, b) → src.id = dst.id

theorem swapPane_local_preserves (g : Given) {st : State} (inv : Invocation) (cmd : Command)
    (wf : WellFormed st) (localSwap : SameWindowSwap g st inv cmd) :
    Preserves st (swapPane g st inv cmd).state := by
  unfold swapPane withWindow withTarget
  cases hs : resolveTarget g st inv (flag cmd 's') .pane { defaultMarked := true } with
  | found s =>
    simp only
    cases ht : resolveTarget g st inv (flag cmd 't') .pane {} with
    | found t =>
      simp only
      cases hw : targetWindow st t with
      | none => exact Preserves.refl _
      | some dst =>
        dsimp only
        split
        · exact Preserves.refl _
        · change Preserves st ((match swapCandidates st cmd s t dst with
              | none => silentError st
              | some (src, a, b) => applySwap st src dst a b (has cmd 'd')).state)
          generalize he : swapCandidates st cmd s t dst = found
          cases found with
          | none => exact Preserves.refl _
          | some triple =>
            rcases triple with ⟨src, a, b⟩
            have hm := targetWindow_mem hw
            obtain ⟨hSrc, ha, hb⟩ := swapCandidates_mem hm he
            have eq := same_of_mem_nodup_map wf.windowIds hSrc hm (localSwap s t dst src a b hs ht hw he)
            subst src
            exact sameSwap_preserves wf hm (List.mem_map_of_mem ha) (List.mem_map_of_mem hb) _
    | failed => dsimp only [failedTarget]; split <;> exact Preserves.refl _
    | fatal => exact Preserves.refl _
  | failed => dsimp only [failedTarget]; split <;> exact Preserves.refl _
  | fatal => exact Preserves.refl _

end Tmuxspec.Server.Panes
