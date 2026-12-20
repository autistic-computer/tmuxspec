import Tmuxspec.Layout.JsonApply

namespace Tmuxspec.LayoutV2

open LayoutJson

theorem mergeRanks_perm (le : α → α → Bool) (fuel : Nat) (left right : List α) :
    (mergeRanks le fuel left right).Perm (left ++ right) := by
  induction fuel generalizing left right with
  | zero => cases left <;> cases right <;> simp [mergeRanks]
  | succ fuel ih =>
    cases left with
    | nil => simp [mergeRanks]
    | cons a left =>
      cases right with
      | nil => simp [mergeRanks]
      | cons b right =>
        simp only [mergeRanks]
        split
        · exact (ih left (b :: right)).cons a
        · have perm := (ih (a :: left) right).cons b
          exact perm.trans (by simpa using (List.perm_middle (a := b) (l₁ := a :: left) (l₂ := right)).symm)

theorem mergeRankRuns_perm (le : α → α → Bool) (runs : List (List α)) :
    (mergeRankRuns le runs).flatten.Perm runs.flatten := by
  cases runs with
  | nil => simp [mergeRankRuns]
  | cons left rest =>
    cases rest with
    | nil => simp [mergeRankRuns]
    | cons right rest =>
      simp only [mergeRankRuns, List.flatten_cons]
      have a := mergeRanks_perm le (left.length + right.length) left right
      have b := mergeRankRuns_perm le rest
      simpa [List.append_assoc] using a.append b

theorem sortRankRuns_perm (le : α → α → Bool) (fuel : Nat) (runs : List (List α)) :
    (sortRankRuns le fuel runs).Perm runs.flatten := by
  induction fuel generalizing runs with
  | zero =>
    cases runs with
    | nil => simp [sortRankRuns]
    | cons r rs => cases rs <;> simp [sortRankRuns]
  | succ fuel ih =>
    cases runs with
    | nil => simp [sortRankRuns]
    | cons a rest =>
      cases rest with
      | nil => simp [sortRankRuns]
      | cons b rest =>
        exact (ih (mergeRankRuns le (a :: b :: rest))).trans (mergeRankRuns_perm le _)

theorem sortRanks_perm (le : α → α → Bool) (entries : List α) :
    (sortRanks le entries).Perm entries := by
  have flat : (entries.map (· :: [])).flatten = entries := by
    induction entries <;> simp_all
  simpa only [flat, sortRanks] using sortRankRuns_perm le entries.length (entries.map (· :: []))

theorem mergeRanks_eq_merge (le : α → α → Bool) (fuel : Nat)
    (left right : List α) (h : left.length + right.length ≤ fuel) :
    mergeRanks le fuel left right = List.merge left right le := by
  induction fuel generalizing left right with
  | zero =>
    cases left <;> cases right <;> simp_all [mergeRanks, List.merge]
  | succ fuel ih =>
    cases left with
    | nil => simp [mergeRanks, List.merge]
    | cons a left =>
      cases right with
      | nil => simp [mergeRanks, List.merge]
      | cons b right =>
        have hl : left.length + (b :: right).length ≤ fuel := by simp at h ⊢; omega
        have hr : (a :: left).length + right.length ≤ fuel := by simp at h ⊢; omega
        simp only [mergeRanks, List.merge, ih left (b :: right) hl, ih (a :: left) right hr]

theorem mergeRankRuns_length_le (le : α → α → Bool) (runs : List (List α)) :
    (mergeRankRuns le runs).length ≤ runs.length := by
  cases runs with
  | nil => exact Nat.le_refl _
  | cons a rest =>
    cases rest with
    | nil => exact Nat.le_refl _
    | cons b rest =>
      have h := mergeRankRuns_length_le le rest
      simp only [mergeRankRuns, List.length_cons]
      omega

theorem mergeRankRuns_sorted (key : α → Nat) (runs : List (List α))
    (h : ∀ r ∈ runs, r.Pairwise (fun a b => key a ≤ key b)) :
    ∀ r ∈ mergeRankRuns (fun a b => key a ≤ key b) runs, r.Pairwise (fun a b => key a ≤ key b) := by
  cases runs with
  | nil => simpa [mergeRankRuns] using h
  | cons a rest =>
    cases rest with
    | nil => simpa [mergeRankRuns] using h
    | cons b rest =>
      intro r hr
      simp only [mergeRankRuns, List.mem_cons] at hr
      rcases hr with rfl | hm
      · rw [mergeRanks_eq_merge _ _ _ _ (Nat.le_refl _)]
        have htrans (a b c : α) (hab : (decide (key a ≤ key b)) = true)
            (hbc : (decide (key b ≤ key c)) = true) : (decide (key a ≤ key c)) = true :=
          decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
        have htotal (a b : α) : (decide (key a ≤ key b) || decide (key b ≤ key a)) = true := by
          rcases Nat.le_total (key a) (key b) with h | h <;> simp [h]
        simpa using List.pairwise_merge (le := fun a b => decide (key a ≤ key b)) htrans htotal a b
          (by simpa using h a (by simp)) (by simpa using h b (by simp))
      · exact mergeRankRuns_sorted key rest (fun a ha => h a (by simp [ha])) _ hm

theorem sortRankRuns_sorted (key : α → Nat) (fuel : Nat) (runs : List (List α))
    (hl : runs.length ≤ fuel + 1) (h : ∀ r ∈ runs, r.Pairwise (fun a b => key a ≤ key b)) :
    (sortRankRuns (fun a b => key a ≤ key b) fuel runs).Pairwise (fun a b => key a ≤ key b) := by
  induction fuel generalizing runs with
  | zero =>
    cases runs with
    | nil => simp [sortRankRuns]
    | cons a rest =>
      cases rest with
      | nil => simpa [sortRankRuns] using h a (by simp)
      | cons b rest => simp at hl
  | succ fuel ih =>
    cases runs with
    | nil => simp [sortRankRuns]
    | cons a rest =>
      cases rest with
      | nil => simpa [sortRankRuns] using h a (by simp)
      | cons b rest =>
        let le := fun a b => decide (key a ≤ key b)
        have len := mergeRankRuns_length_le le rest
        have enough : (mergeRankRuns le (a :: b :: rest)).length ≤ fuel + 1 := by
          simp only [mergeRankRuns, List.length_cons] at hl ⊢
          omega
        exact ih _ enough (mergeRankRuns_sorted key _ h)

theorem sortRanks_sorted (key : α → Nat) (xs : List α) :
    (sortRanks (fun a b => key a ≤ key b) xs).Pairwise (fun a b => key a ≤ key b) := by
  apply sortRankRuns_sorted
  · simp
  · simp

theorem idxOf_at {xs : List Nat} (h : xs.Nodup) {i : Nat} (hi : i < xs.length) :
    xs.idxOf? xs[i] = some i := by
  exact List.idxOf?_eq_some_iff.mpr ⟨hi, rfl, fun j hj =>
    List.pairwise_iff_getElem.mp h j i (by omega) hi hj⟩

def absoluteIndex (xs : List Nat) (base id : Nat) : Nat := base + (xs.idxOf? id).getD 0

theorem absoluteIndices (xs : List Nat) (base : Nat) (h : xs.Nodup) :
    xs.map (absoluteIndex xs base) = List.range' base xs.length := by
  apply List.ext_getElem (by simp)
  intro i hi hk
  have hm : i < xs.length := by simpa using hi
  simp [absoluteIndex, idxOf_at h hm, Nat.add_comm]

theorem paneBindings {order ids : List Nat} {base : Nat}
    (live : order.Perm ids) (unique : ids.Nodup) :
    (bindPanes (order.map (absoluteIndex ids base)) ids).Perm (order.zipIdx.map Prod.swap) := by
  let indices := order.map (absoluteIndex ids base)
  let sorted := sortRanks (fun a b => a.1 ≤ b.1) indices.zipIdx
  let attach := fun (e : Nat × Nat) => (e.2, order[e.2]?.getD 0)
  have perm : sorted.Perm indices.zipIdx := sortRanks_perm _ _
  have aligned : sorted.map Prod.fst = List.range' base ids.length := by
    have mapped : (sorted.map Prod.fst).Perm (List.range' base ids.length) := by
      have induced := perm.map Prod.fst
      simp only [List.zipIdx_map_fst] at induced
      exact induced.trans ((live.map _).trans (by rw [absoluteIndices _ _ unique]))
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => Nat.le_antisymm)
    · exact List.pairwise_map.mpr (sortRanks_sorted Prod.fst indices.zipIdx)
    · exact List.pairwise_le_range'
    · exact mapped
  have len : sorted.length = ids.length := by simpa [indices] using perm.length_eq.trans (by simp [indices, live.length_eq])
  have attachIndex {q : Nat × Nat} (hq : q ∈ sorted) :
      ∃ id, order[q.2]? = some id ∧ q.1 = absoluteIndex ids base id := by
    have h := List.mem_zipIdx_iff_getElem?.mp (perm.mem_iff.mp hq)
    rw [List.getElem?_map] at h
    cases hw : order[q.2]? with
    | none => simp [hw] at h
    | some id => exact ⟨id, rfl, by simpa [hw] using h.symm⟩
  have attached : bindPanes indices ids = sorted.map attach := by
    change (sorted.map Prod.snd).zip ids = _
    apply List.ext_getElem (by simp [len])
    intro i hi hj
    have hs : i < sorted.length := by simpa [len] using hj
    have hid : i < ids.length := by omega
    let p := sorted[i]
    have hp : p ∈ sorted := List.getElem_mem hs
    obtain ⟨id, lookup, rank⟩ := attachIndex hp
    have pos : p.1 = base + i := by
      have eq := congrArg (fun xs : List Nat => xs[i]?) aligned
      simpa [p, hs, hid, Nat.add_comm] using eq
    have member : id ∈ ids := live.mem_iff.mp (List.mem_of_getElem? lookup)
    have idx : ids.idxOf? id = some i := by
      cases he : ids.idxOf? id with
      | none => exact False.elim ((List.idxOf?_eq_none_iff.mp he) member)
      | some j =>
        have e : j = i := by
          have t := rank.symm.trans pos
          simp [absoluteIndex, he] at t
          omega
        simp [e]
    obtain ⟨_, hget, _⟩ := List.idxOf?_eq_some_iff.mp idx
    simp [p, attach, lookup, hget]
  have zipped : indices.zipIdx.map attach = order.zipIdx.map Prod.swap := by
    have eq : indices.zipIdx = order.zipIdx.map (Prod.map (absoluteIndex ids base) id) := by
      rw [List.map_zipIdx]
    rw [eq]
    simp only [List.map_map]
    apply List.map_congr_left
    intro p hp
    obtain ⟨a, j⟩ := p
    have h := List.mk_mem_zipIdx_iff_getElem?.mp hp
    simp [Function.comp_def, attach, h]
  rw [attached]
  simpa only [zipped] using perm.map attach

theorem sort_ranked_pairs {order : List Nat} {bindings : List (Nat × Nat)}
    (attached : bindings.Perm (order.zipIdx.map Prod.swap)) :
    (sortRanks (fun (a b : Nat × Nat) => a.1 ≤ b.1) bindings).map Prod.snd = order := by
  let canonical := order.zipIdx.map Prod.swap
  let sorted := sortRanks (fun (a b : Nat × Nat) => a.1 ≤ b.1) bindings
  have perm : sorted.Perm canonical := (sortRanks_perm _ _).trans attached
  have pw : canonical.Pairwise (fun a b => a.1 ≤ b.1) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    have hi' : i < order.zipIdx.length := by simpa [canonical] using hi
    have hj' : j < order.zipIdx.length := by simpa [canonical] using hj
    simpa [canonical, List.getElem_zipIdx hi', List.getElem_zipIdx hj'] using Nat.le_of_lt lt
  have eq : sorted = canonical := by
    apply List.Perm.eq_of_pairwise ?_ (sortRanks_sorted Prod.fst _) pw perm
    intro a b ha hb h₁ h₂
    have aCanonical := perm.mem_iff.mp ha
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp aCanonical
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have pos : x.2 = y.2 := Nat.le_antisymm h₁ h₂
    have hx' := List.mem_zipIdx_iff_getElem?.mp hx
    have hy' := List.mem_zipIdx_iff_getElem?.mp hy
    have hi : order[x.2]? = some y.1 := by simpa only [pos] using hy'
    have eq : x.1 = y.1 := Option.some.inj (hx'.symm.trans hi)
    congr 1
    exact Prod.ext eq pos
  change sorted.map Prod.snd = _
  rw [eq]
  simp [canonical, Function.comp_def]

theorem paneBinding_order {order ids : List Nat} {base : Nat}
    (live : order.Perm ids) (unique : ids.Nodup) :
    (sortRanks (fun (a b : Nat × Nat) => a.1 ≤ b.1)
        (bindPanes (order.map (absoluteIndex ids base)) ids)).map Prod.snd = order :=
  sort_ranked_pairs (paneBindings live unique)

end Tmuxspec.LayoutV2
