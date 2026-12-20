import Tmuxspec.Server.PanesWfSplit

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds

theorem filter_keep_other {pane : Nat} {ids : List Nat} (h : pane ∉ ids) :
    ids.filter (· != pane) = ids := by
  apply List.filter_eq_self.mpr
  intro id hi
  have ne : id ≠ pane := fun eq => h (eq ▸ hi)
  simp [ne]

theorem isPane_ids {c : Cell} {pane : Nat} (h : c.isPane pane = true) :
    c.paneIds = [pane] := by
  cases c <;> simp_all [Cell.isPane]

theorem killChild_exact {pane : Nat} (d : Dir) :
    ∀ (cs rs : List Cell), (idsList cs).Nodup → killChild pane d cs = some rs →
      pane ∈ idsList cs ∧ idsList rs = (idsList cs).filter (· != pane)
  | [], _, _, h => by simp [killChild] at h
  | [_], _, _, h => by simp [killChild] at h
  | a :: b :: rest, rs, nd, h => by
    rw [killChild] at h
    simp only [List.flatMap_cons, List.filter_append] at nd ⊢
    split at h
    · rename_i hit
      cases h
      rw [isPane_ids hit] at nd ⊢
      have no : pane ∉ b.paneIds ++ idsList rest := (List.nodup_cons.mp nd).1
      exact ⟨by simp, by simp [← List.filter_append, filter_keep_other no]⟩
    · split at h
      · rename_i hit
        obtain ⟨rfl, hit⟩ := hit
        cases h
        rw [isPane_ids hit] at nd ⊢
        have no : pane ∉ a.paneIds := fun hm => (List.nodup_append.mp nd).2.2 pane hm pane (by simp) rfl
        exact ⟨by simp, by simp [filter_keep_other no]⟩
      · cases e : killChild pane d (b :: rest) with
        | none => simp [e] at h
        | some tail =>
          simp only [e, Option.map_some, Option.some.injEq] at h
          subst rs
          obtain ⟨live, kept⟩ := killChild_exact d (b :: rest) tail (List.nodup_append.mp nd).2.1 e
          have no : pane ∉ a.paneIds := fun ha => (List.nodup_append.mp nd).2.2 pane ha pane live rfl
          simp only [List.flatMap_cons, List.mem_append, List.filter_append] at live kept
          exact ⟨List.mem_append.mpr (.inr (List.mem_append.mpr live)), by simp [kept, filter_keep_other no]⟩

mutual
theorem kill_exact {pane : Nat} (c : Cell) {r : Cell} (nd : c.paneIds.Nodup)
    (h : kill pane c = some r) :
    pane ∈ c.paneIds ∧ r.paneIds = c.paneIds.filter (· != pane) := by
  cases c with
  | pane => simp [kill] at h
  | node d sx sy cs =>
    rw [kill] at h
    rw [ids_node] at nd ⊢
    cases e : killChild pane d cs with
    | none =>
      cases he : killList pane cs with
      | none => simp [e, he] at h
      | some rs =>
        simp only [e, he, Option.map_some, Option.some.injEq] at h
        subst r
        rw [ids_node]
        exact killList_exact cs nd he
    | some rs =>
      simp only [e, Option.some.injEq] at h
      subst r
      rw [ids_collapse]
      exact killChild_exact d cs rs nd e
theorem killList_exact {pane : Nat} (cs : List Cell) {rs : List Cell}
    (nd : (idsList cs).Nodup) (h : killList pane cs = some rs) :
    pane ∈ idsList cs ∧ idsList rs = (idsList cs).filter (· != pane) := by
  cases cs with
  | nil => simp [killList] at h
  | cons a tail =>
    rw [killList] at h
    simp only [List.flatMap_cons, List.mem_append, List.filter_append] at nd ⊢
    obtain ⟨ha, ht, disjoint⟩ := List.nodup_append.mp nd
    cases e : kill pane a with
    | none =>
      cases he : killList pane tail with
      | none => simp [e, he] at h
      | some rest =>
        simp only [e, he, Option.map_some, Option.some.injEq] at h
        subst rs
        obtain ⟨live, kept⟩ := killList_exact tail ht he
        have no : pane ∉ a.paneIds := fun hm => disjoint pane hm pane live rfl
        exact ⟨.inr live, by simp [kept, filter_keep_other no]⟩
    | some b =>
      simp only [e, Option.some.injEq] at h
      subst rs
      obtain ⟨live, kept⟩ := kill_exact a ha e
      have no : pane ∉ idsList tail := fun hm => disjoint pane live pane hm rfl
      exact ⟨.inl live, by simp [kept, filter_keep_other no]⟩
end

theorem removeFocus_valid {f : Focus} {ids : List Nat} {pane : Nat}
    (active : f.active ∈ ids)
    (history : f.last.Nodup ∧ ∀ i ∈ f.last, i ∈ ids)
    (remaining : ids.filter (· != pane) ≠ []) :
    let after := f.remove ids (ids.filter (· != pane)) pane
    after.active ∈ ids.filter (· != pane) ∧
      after.last.Nodup ∧ ∀ i ∈ after.last, i ∈ ids.filter (· != pane) := by
  have lastLive : ∀ i ∈ f.last.erase pane, i ∈ ids.filter (· != pane) := by
    intro i h
    obtain ⟨ne, old⟩ := history.1.mem_erase_iff.mp h
    exact List.mem_filter.mpr ⟨history.2 i old, by simpa using ne⟩
  by_cases focus : pane = f.active
  · simp only [Focus.remove, focus, ite_true]
    have same : pane = f.active := focus
    subst pane
    let last := f.last.erase f.active
    let new := (last.head?.or
      (((ids.takeWhile (· != f.active)).getLast?).or
        (ids.filter (· != f.active)).head?)).getD f.active
    change new ∈ ids.filter (· != f.active) ∧
      (last.erase new).Nodup ∧ ∀ i ∈ last.erase new, i ∈ ids.filter (· != f.active)
    have nd : last.Nodup := history.1.erase _
    refine ⟨?_, nd.erase _, ?_⟩
    · cases hl : last.head? with
      | some i => simpa [new, hl] using lastLive i (List.mem_of_head? hl)
      | none =>
        cases hp : (ids.takeWhile (· != f.active)).getLast? with
        | some i =>
          have hm := List.mem_of_getLast? hp
          have hfilter : i ∈ ids.filter (· != f.active) :=
            List.mem_filter.mpr ⟨List.takeWhile_subset _ hm, List.all_eq_true.mp List.all_takeWhile i hm⟩
          simpa [new, hl, hp] using hfilter
        | none =>
          cases hn : (ids.filter (· != f.active)).head? with
          | none => exact False.elim (remaining (List.head?_eq_none_iff.mp hn))
          | some i => simpa [new, hl, hp, hn] using List.mem_of_head? hn
    · intro i hi
      exact lastLive i (List.mem_of_mem_erase hi)
  · simp only [Focus.remove, focus, ite_false]
    refine ⟨List.mem_filter.mpr ⟨active, ?_⟩, history.1.erase _, ?_⟩
    · simpa using Ne.symm focus
    · exact lastLive

theorem window_pane_ids_nodup {st : State} {w : Window} (wf : WellFormed st)
    (member : w ∈ st.windows) : (w.panes.map Pane.id).Nodup :=
  (flatMap_has_sublist member (fun w => w.panes.map Pane.id)).nodup
    (by simpa only [paneOwners_ids] using wf.paneIds)

theorem removeTiledPane_valid {w after : Window} {id : Nat} (v : w.Valid)
    (nd : (w.panes.map Pane.id).Nodup) (keep : (w.panes.map Pane.id).filter (· != id) ≠ [])
    (h : removeTiledPane w id = some after) :
    after.Valid ∧ id ∈ w.panes.map Pane.id := by
  unfold removeTiledPane at h
  simp only [Layout.exec, Layout.ofOption] at h
  cases e : kill id w.layout.root with
  | none => simp [e] at h
  | some r =>
    simp only [e, Option.map_some] at h
    cases h
    let layout := ({ w.layout with root := r, paneOrder := some (w.layout.paneIds.filter (· != id)) } : Layout)
    have listed : layout.paneIds = (w.panes.map Pane.id).filter (· != id) := by
      change layout.paneOrder.getD _ = _
      simp [layout, v.paneOrder]
    have exactCells := kill_exact w.layout.root (v.paneCells.nodup (v.paneOrder ▸ nd)) e
    have cells : layout.root.paneIds = w.layout.root.paneIds.filter (· != id) := by
      exact exactCells.2
    have perm : layout.paneIds.Perm layout.root.paneIds := by
      rw [listed, cells, v.paneOrder]
      exact v.paneCells.filter _
    have live := v.paneOrder.symm ▸ (v.paneCells.mem_iff.mpr exactCells.1)
    have order : (w.panes.filter (fun p => p.id != id)).map Pane.id = layout.paneIds :=
      (List.filter_map (f := Pane.id) (p := (· != id)) (l := w.panes)).symm.trans listed.symm
    have trigger : (w.layout.paneIds.contains id && !layout.paneIds.contains id) = true := by
      simp [List.contains_eq_mem, listed, ← v.paneOrder, live]
    refine ⟨⟨?_, order, perm, ?_, ?_⟩, live⟩
    · intro hn
      exact keep (listed ▸ (List.perm_nil.mp (hn ▸ perm)))
    all_goals
      have focus := removeFocus_valid (pane := id) (v.paneOrder ▸ v.activePane)
        ⟨v.lastPanes.1, fun i hi => v.paneOrder ▸ v.lastPanes.2 i hi⟩
        (v.paneOrder ▸ keep)
      have step : w.focus.step w.layout (.kill id) false layout =
          w.focus.remove w.layout.paneIds (w.layout.paneIds.filter (· != id)) id := by
        rw [Focus.step, if_pos trigger, listed, v.paneOrder]
      dsimp only [withRemovedLayout, withPaneOrder]
      change _
      try rw [show (({ w.layout with root := r, paneOrder := some (w.layout.paneIds.filter (· != id)) } : Layout)) = layout from rfl]
      rw [step, order]
      rw [← v.paneOrder] at focus
      rw [listed, ← v.paneOrder]
      first | exact focus.1 | exact focus.2

theorem filter_retains {ids : List Nat} {id : Nat} (nd : ids.Nodup)
    (many : ids.length ≠ 1) (nonempty : ids ≠ []) :
    ids.filter (· != id) ≠ [] := by
  cases ids with
  | nil => contradiction
  | cons a tail =>
    cases tail with
    | nil => simp at many
    | cons b tail =>
      intro h
      have ne : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ (List.mem_cons_self))
      have notA : a = id := by
        apply Classical.byContradiction
        intro neA
        have hm : a ∈ (a :: b :: tail).filter (· != id) := by simp [neA]
        simp [h] at hm
      have notB : b = id := by
        apply Classical.byContradiction
        intro neB
        have hm : b ∈ (a :: b :: tail).filter (· != id) := by simp [neB]
        simp [h] at hm
      exact ne (notA.trans notB.symm)

end Tmuxspec.Server.Panes
