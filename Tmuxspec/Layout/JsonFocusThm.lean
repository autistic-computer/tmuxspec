import Tmuxspec.Layout.JsonRankThm
import Tmuxspec.Layout.JsonThm

namespace Tmuxspec.LayoutV2

theorem boundRecords_ids (leaves : List Leaf) (indices : List Nat)
    (bindings : List (Nat × Nat)) :
    ((boundRecords leaves indices bindings).map Prod.snd).Sublist (bindings.map Prod.snd) := by
  induction bindings with
  | nil => simp [boundRecords]
  | cons entry rest ih =>
    obtain ⟨pos, id⟩ := entry
    cases hi : indices[pos]? with
    | none => simpa [boundRecords, hi] using ih.cons id
    | some index =>
      cases hl : leaves.find? (·.index == index) with
      | none => simpa [boundRecords, hi, hl] using ih.cons id
      | some leaf => simpa [boundRecords, hi, hl] using ih.cons_cons id

theorem zip_ids_sublist (positions : List α) (ids : List Nat) :
    ((positions.zip ids).map Prod.snd).Sublist ids := by
  induction ids generalizing positions with
  | nil => simp
  | cons id ids ih =>
    cases positions with
    | nil => simp
    | cons pos positions => simpa using (ih positions).cons_cons id

theorem bindPanes_ids (indices ids : List Nat) :
    ((bindPanes indices ids).map Prod.snd).Sublist ids :=
  zip_ids_sublist _ _

def markedActive (fallback : Nat) (records : List (Leaf × Nat)) : Nat :=
  ((records.find? (fun p => p.1.active == some true)).map (·.2)).getD fallback

theorem applyFocus_last_mem {f : Focus} {records : List (Leaf × Nat)} {id : Nat} :
    id ∈ (applyFocus f records).last ↔
      ∃ p ∈ records, p.2 = id ∧ p.1.last.isSome = true := by
  simp only [applyFocus, List.mem_map]
  constructor
  · rintro ⟨ranked, hr, eq⟩
    have tagged := (sortRanks_perm _ _).mem_iff.mp hr
    obtain ⟨p, hp, ht⟩ := List.mem_filterMap.mp tagged
    cases last : p.1.last with
    | none => simp [last] at ht
    | some n =>
      cases (show (n, p.2) = ranked by simpa [last] using ht)
      exact ⟨p, hp, eq, by simp [last]⟩
  · rintro ⟨p, hp, rfl, hl⟩
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hl
    exact ⟨(n, p.2), (sortRanks_perm _ _).mem_iff.mpr
      (List.mem_filterMap.mpr ⟨p, hp, by simp [hn]⟩), rfl⟩

theorem applyFocus_live_iff {f : Focus} {records : List (Leaf × Nat)} {ids : List Nat}
    (listed : records.map Prod.snd ⊆ ids) :
    (applyFocus f records).LiveIn ids ↔ markedActive f.active records ∈ ids := by
  constructor
  · exact And.left
  · intro active
    refine ⟨active, ?_⟩
    intro id h
    obtain ⟨p, hp, rfl, _⟩ := applyFocus_last_mem.mp h
    exact listed (List.mem_map_of_mem (f := Prod.snd) hp)

theorem applyFocus_live {f : Focus} {records : List (Leaf × Nat)} {ids : List Nat}
    (active : f.active ∈ ids) (listed : records.map Prod.snd ⊆ ids) :
    (applyFocus f records).LiveIn ids := by
  apply (applyFocus_live_iff listed).mpr
  unfold markedActive
  cases h : records.find? (fun p => p.1.active == some true) with
  | none => exact active
  | some p => exact listed (List.mem_map_of_mem (f := Prod.snd) (List.mem_of_find?_eq_some h))

theorem applyFocus_last_nodup {f : Focus} {records : List (Leaf × Nat)}
    (unique : (records.map Prod.snd).Nodup) : (applyFocus f records).last.Nodup := by
  let tag := fun p : Leaf × Nat => p.1.last.map (·, p.2)
  have perm := (sortRanks_perm (fun a b : Nat × Nat => a.1 ≤ b.1) (records.filterMap tag)).map Prod.snd
  apply perm.symm.nodup
  rw [List.map_filterMap, List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at unique
  apply unique.imp
  intro a b ne x hx y hy
  cases ha : a.1.last <;> cases hb : b.1.last <;> simp_all [tag]

theorem applyFocus_history_iff {f : Focus} {records : List (Leaf × Nat)}
    (unique : (records.map Prod.snd).Nodup) :
    (applyFocus f records).HistoryOk ↔
      ∀ p ∈ records, p.2 = markedActive f.active records → p.1.last = none := by
  change (applyFocus f records).last.Nodup ∧
      markedActive f.active records ∉ (applyFocus f records).last ↔ _
  rw [and_iff_right (applyFocus_last_nodup unique), applyFocus_last_mem]
  simp only [not_exists, not_and]
  constructor
  · intro h p hp he
    cases hl : p.1.last with
    | none => rfl
    | some n => exact False.elim (h p hp he (by simp [hl]))
  · intro h p hp he
    simp [h p hp he]

def rankedHistory (records : List (Leaf × Nat)) : List (Nat × Nat) :=
  sortRanks (fun a b => a.1 ≤ b.1) (records.filterMap fun (leaf, id) => leaf.last.map (·, id))

theorem rankedHistory_spec (records : List (Leaf × Nat)) :
    (rankedHistory records).Perm (records.filterMap fun (leaf, id) => leaf.last.map (·, id)) ∧
      (rankedHistory records).Pairwise (fun a b => a.1 ≤ b.1) :=
  ⟨sortRanks_perm _ _, sortRanks_sorted Prod.fst _⟩

theorem markedActive_none {fallback : Nat} {records : List (Leaf × Nat)}
    (absent : ∀ p ∈ records, p.1.active ≠ some true) : markedActive fallback records = fallback := by
  have h : records.find? (fun p => p.1.active == some true) = none := by
    apply List.find?_eq_none.mpr
    intro p hp he
    exact absent p hp (by simpa using he)
  simp [markedActive, h]

theorem markedActive_some {fallback : Nat} {records : List (Leaf × Nat)} {p : Leaf × Nat}
    (marked : records.find? (fun p => p.1.active == some true) = some p) :
    markedActive fallback records = p.2 := by
  simp [markedActive, marked]

theorem apply_focus_exact {l l' : Layout} {f f' : Focus} {p : ParsedCell} {windowId : Nat}
    (accepted : apply l f p windowId = .ok (l', f')) :
    ∃ prepared, prepareSelection l.paneIds.length p windowId = .ok prepared ∧
      let records := boundRecords p.leaves prepared.paneIds (bindPanes prepared.paneIds l.paneIds)
      f' = applyFocus f records := by
  cases prep : prepareSelection l.paneIds.length p windowId with
  | error e => simp [apply, prep, bind, Except.bind] at accepted
  | ok prepared =>
    simp only [apply, prep, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at accepted
    obtain ⟨_, rfl⟩ := accepted
    exact ⟨prepared, rfl, rfl⟩

theorem validateLeaves_rejects_multiple_active (p : ParsedCell)
    (multiple : 1 < (p.leaves.filter (·.active == some true)).length) :
    validateLeaves p = .error (.text "more than one active pane") := by
  simp [validateLeaves, multiple]

theorem validateLeaves_active_bound {p q : ParsedCell} (h : validateLeaves p = .ok q) :
    p = q ∧ (q.leaves.filter (·.active == some true)).length ≤ 1 := by
  unfold validateLeaves at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i active
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    cases h
    exact ⟨rfl, Nat.le_of_not_gt active⟩

open LayoutJson

theorem readLeaf_with_active {fields : Fields} {index : Int} {flag : Bool} {floating : Option Nat}
    (noChildren : (field fields "c").isSome = false)
    (validIndex : intField fields "i" "index" 0 2147483647 = .ok index)
    (present : (field fields "a").isSome = true)
    (validActive : typed fields "a" "a boolean" (fun | .bool b => some b | _ => none) = .ok flag)
    (validZ : optionalNat fields "z" "floating zindex" 2147483646 = .ok floating) :
    readLeaf fields = .ok ⟨index.toNat, some flag, none, floating⟩ := by
  cases fieldActive : field fields "a" with
  | none => simp [fieldActive] at present
  | some value =>
    cases value <;> simp_all [readLeaf, typed, bind, Except.bind, Except.map, pure, Except.pure]

def layoutObject : Value → Option Value
  | .object fs => some (.object fs)
  | _ => none

theorem interpret_object (fs : Fields) :
    interpret (.object fs) = (do
      let version ← number fs "V"
      let layout ← typed fs "L" "an object" layoutObject
      let root ← readCell 199 layout
      if version != 2 then .error (.text "version mismatch") else validateLeaves root) := by
  rfl

theorem interpret_rejects_multiple_active {fs : Fields} {v : Value} {p : ParsedCell}
    (version : number fs "V" = .ok 2)
    (layout : typed fs "L" "an object" layoutObject = .ok v)
    (tree : readCell 199 v = .ok p)
    (multiple : 1 < (p.leaves.filter (·.active == some true)).length) :
    interpret (.object fs) = .error (.text "more than one active pane") := by
  simp [interpret_object, version, layout, tree, bind, Except.bind,
    validateLeaves_rejects_multiple_active p multiple]

theorem interpret_checked {v : Value} {p : ParsedCell} (h : interpret v = .ok p) :
    validateLeaves p = .ok p ∧ ∃ root, readCell 199 root = .ok p := by
  cases v with
  | object fs =>
    cases hv : number fs "V" with
    | error e => simp [interpret_object, hv, bind, Except.bind] at h
    | ok version =>
      cases hl : typed fs "L" "an object" layoutObject with
      | error e => simp [interpret_object, hv, hl, bind, Except.bind] at h
      | ok layout =>
        cases hr : readCell 199 layout with
        | error e => simp [interpret_object, hv, hl, hr, bind, Except.bind] at h
        | ok root =>
          simp only [interpret_object, hv, hl, hr, bind, Except.bind] at h
          split at h
          · contradiction
          · obtain ⟨rfl, _⟩ := validateLeaves_active_bound h
            exact ⟨h, _, hr⟩
  | _ => simp [interpret] at h

theorem read_checked {input : Bytes} {p : ParsedCell} (h : read input = .ok p) :
    validateLeaves p = .ok p := by
  cases parsed : readValue (input.dropWhile cSpace) with
  | error e => simp [read, parsed, bind, Except.bind] at h
  | ok v => exact (interpret_checked (by simpa [read, parsed, bind, Except.bind] using h)).1

theorem interpret_active_bound {v : Value} {p : ParsedCell} (h : interpret v = .ok p) :
    (p.leaves.filter (·.active == some true)).length ≤ 1 :=
  (validateLeaves_active_bound (interpret_checked h).1).2

theorem read_active_bound {input : Bytes} {p : ParsedCell} (h : read input = .ok p) :
    (p.leaves.filter (·.active == some true)).length ≤ 1 :=
  (validateLeaves_active_bound (read_checked h)).2

theorem except_bind_result {input : Except Error α} {next : α → Except Error β} {b : β}
    (accepted : input >>= next = .ok b) : ∃ a, input = .ok a ∧ next a = .ok b := by
  cases input with
  | error => contradiction
  | ok a => exact ⟨a, rfl, accepted⟩

theorem readLeaf_marked_last {fields : Fields} {leaf : Leaf} (accepted : readLeaf fields = .ok leaf)
    (marked : leaf.active.isSome = true) : leaf.last = none := by
  unfold readLeaf at accepted
  split at accepted
  · contradiction
  · obtain ⟨index, _, accepted⟩ := except_bind_result accepted
    have finish (active : Option Bool) (finished : (do
        let last ← if active.isSome then Except.ok none else optionalNat fields "l" "last" 2147483647
        let z ← optionalNat fields "z" "floating zindex" 2147483646
        pure (⟨index.toNat, active, last, z⟩ : Leaf)) = .ok leaf) : leaf.last = none := by
      split at finished
      · obtain ⟨last, readLast, finished⟩ := except_bind_result finished
        obtain ⟨z, _, finished⟩ := except_bind_result finished
        have cleared : last = none := (Except.ok.inj readLast).symm
        have same : (⟨index.toNat, active, last, z⟩ : Leaf) = leaf := Except.ok.inj finished
        subst leaf
        exact cleared
      · rename_i absent
        obtain ⟨last, _, finished⟩ := except_bind_result finished
        obtain ⟨z, _, finished⟩ := except_bind_result finished
        have same : (⟨index.toNat, active, last, z⟩ : Leaf) = leaf := Except.ok.inj finished
        subst leaf
        exact (absent marked).elim
    split at accepted
    · obtain ⟨active, _, accepted⟩ := except_bind_result accepted
      exact finish active accepted
    · exact finish none accepted

theorem mapped_cell_leaf {f : Value → Except Error ParsedCell} {values : List Value}
    {cells : List ParsedCell} {leaf : Leaf} (accepted : values.mapM f = .ok cells)
    (member : leaf ∈ ParsedCell.leavesList cells) : ∃ v c, f v = .ok c ∧ leaf ∈ c.leaves := by
  induction values generalizing cells with
  | nil => simp_all [pure, Except.pure, ParsedCell.leavesList]
  | cons v vs ih =>
    rw [List.mapM_cons] at accepted
    cases first : f v with
    | error e => simp [first, bind, Except.bind] at accepted
    | ok c =>
      cases rest : vs.mapM f with
      | error e => simp [first, rest, bind, Except.bind] at accepted
      | ok cs =>
        have same : c :: cs = cells := by simpa [first, rest, bind, Except.bind, pure, Except.pure] using accepted
        subst cells
        rcases List.mem_append.mp (show leaf ∈ c.leaves ++ ParsedCell.leavesList cs from member) with here | later
        · exact ⟨v, c, first, here⟩
        · exact ih rest later

theorem readCell_marked_last {n : Nat} {v : Value} {p : ParsedCell} {leaf : Leaf}
    (accepted : readCell n v = .ok p) (member : leaf ∈ p.leaves)
    (marked : leaf.active.isSome = true) : leaf.last = none := by
  induction n generalizing v p with
  | zero => cases v <;> simp [readCell] at accepted
  | succ n ih =>
    cases v <;> try simp [readCell] at accepted
    case object fs =>
      obtain ⟨dir, _, accepted⟩ := except_bind_result accepted
      obtain ⟨geo, _, accepted⟩ := except_bind_result accepted
      cases dir with
      | none =>
        obtain ⟨data, pane, accepted⟩ := except_bind_result accepted
        have same : ParsedCell.pane geo data = p := Except.ok.inj accepted
        subst p
        have sameLeaf : leaf = data := by simpa [ParsedCell.leaves] using member
        subst leaf
        exact readLeaf_marked_last pane marked
      | some axis =>
        obtain ⟨cs, _, accepted⟩ := except_bind_result accepted
        split at accepted
        · contradiction
        · change (cs.mapM (readCell n)).map (ParsedCell.node axis geo) = .ok p at accepted
          cases parsed : cs.mapM (readCell n) with
          | error => simp [parsed, Except.map] at accepted
          | ok parsedChildren =>
            have same : ParsedCell.node axis geo parsedChildren = p := by simpa [parsed, Except.map] using accepted
            subst p
            obtain ⟨_, _, this, inChild⟩ := mapped_cell_leaf parsed member
            exact ih this inChild

theorem read_marked_last {input : Bytes} {p : ParsedCell} {leaf : Leaf}
    (accepted : read input = .ok p) (member : leaf ∈ p.leaves)
    (marked : leaf.active.isSome = true) : leaf.last = none := by
  cases parsed : readValue (input.dropWhile cSpace) with
  | error e => simp [read, parsed, bind, Except.bind] at accepted
  | ok v =>
    have ok : interpret v = .ok p := by simpa [read, parsed, bind, Except.bind] using accepted
    obtain ⟨_, tree⟩ := (interpret_checked ok).2
    exact readCell_marked_last tree member marked

theorem adjacent_sorted_nodup (xs : List Nat) (sorted : xs.Pairwise (· ≤ ·))
    (adjacent : (xs.zip (xs.drop 1)).all (fun (a, b) => a != b) = true) : xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases xs with
    | nil => simp
    | cons b rest =>
      have next : a ≠ b ∧
          ((b :: rest).zip rest).all (fun (a, b) => a != b) = true := by
        simpa using adjacent
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
      have ab : a < b := Nat.lt_of_le_of_ne (head b (by simp)) next.1
      refine List.nodup_cons.mpr ⟨?_, ih tail next.2⟩
      intro member
      rcases List.mem_cons.mp member with eq | hm
      · exact next.1 eq
      · have le : b ≤ a := (List.pairwise_cons.mp tail).1 a hm
        omega

theorem distinctRanks_nodup {xs : List Nat} (h : distinctRanks xs = true) : xs.Nodup :=
  (sortRanks_perm _ _).nodup (adjacent_sorted_nodup _ (sortRanks_sorted id _) h)

theorem read_focus_ranks {input : Bytes} {p : ParsedCell} (h : read input = .ok p) :
    (p.leaves.map Leaf.index).Nodup ∧ (p.leaves.filterMap Leaf.last).Nodup := by
  have checked := read_checked h
  unfold validateLeaves at checked
  dsimp only at checked
  split at checked
  · contradiction
  split at checked
  · contradiction
  split at checked
  · contradiction
  rename_i indices
  split at checked
  · contradiction
  split at checked
  · contradiction
  rename_i history
  exact ⟨distinctRanks_nodup (by simpa using indices), distinctRanks_nodup (by simpa using history)⟩

theorem keyed_mem_inj {α β : Type} {xs : List α} {key : α → β}
    (unique : (xs.map key).Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (same : key a = key b) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp ha with hax | ha
    · subst a
      rcases List.mem_cons.mp hb with hbx | hb
      · exact hbx.symm
      · exact False.elim (absent (same.symm ▸ List.mem_map_of_mem hb))
    · rcases List.mem_cons.mp hb with hbx | hb
      · subst b
        exact False.elim (absent (same ▸ List.mem_map_of_mem ha))
      · exact ih tail ha hb

def recordAt (leaves : List Leaf) (indices : List Nat) (entry : Nat × Nat) :
    Option (Leaf × Nat) := do
  let index ← indices[entry.1]?
  let leaf ← leaves.find? (·.index == index)
  return (leaf, entry.2)

theorem recordAt_key {leaves : List Leaf} {indices : List Nat} {entry : Nat × Nat}
    {record : Leaf × Nat} (h : recordAt leaves indices entry = some record) :
    record.1 ∈ leaves ∧ indices[entry.1]? = some record.1.index := by
  cases found : indices[entry.1]? with
  | none => simp [recordAt, found] at h
  | some i =>
    cases leaf : leaves.find? (·.index == i) with
    | none => simp [recordAt, found, leaf] at h
    | some p =>
      have eq : (p, entry.2) = record := by simpa [recordAt, found, leaf] using h
      subst record
      have key : p.index = i := by simpa using List.find?_some leaf
      exact ⟨List.mem_of_find?_eq_some leaf, by simp only [key]⟩

theorem boundRecords_leaf_mem {leaves : List Leaf} {indices : List Nat}
    {bindings : List (Nat × Nat)} {record : Leaf × Nat}
    (h : record ∈ boundRecords leaves indices bindings) : record.1 ∈ leaves := by
  change record ∈ bindings.filterMap (recordAt leaves indices) at h
  obtain ⟨_, _, found⟩ := List.mem_filterMap.mp h
  exact (recordAt_key found).1

theorem bindPanes_positions {indices ids : List Nat} (len : indices.length = ids.length) :
    ((bindPanes indices ids).map Prod.fst).Nodup := by
  unfold bindPanes
  let positions := (sortRanks (fun a b => a.1 ≤ b.1) indices.zipIdx).map Prod.snd
  have order : positions.Perm (indices.zipIdx.map Prod.snd) := (sortRanks_perm _ _).map _
  have count : positions.length ≤ ids.length := by simpa [len] using Nat.le_of_eq order.length_eq
  change ((positions.zip ids).map Prod.fst).Nodup
  rw [List.map_fst_zip count]
  exact order.symm.nodup (by rw [List.zipIdx_map_snd]; exact List.nodup_range' _)

theorem boundRecords_index_nodup {leaves : List Leaf} {indices : List Nat}
    {bindings : List (Nat × Nat)} (distinct : indices.Nodup)
    (positions : (bindings.map Prod.fst).Nodup) :
    ((boundRecords leaves indices bindings).map (fun p => p.1.index)).Nodup := by
  change ((bindings.filterMap (recordAt leaves indices)).map (fun p => p.1.index)).Nodup
  rw [List.map_filterMap, List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at positions
  apply positions.imp
  intro a b ne x hx y hy eq
  subst y
  cases first : recordAt leaves indices a with
  | none => simp [first] at hx
  | some p =>
    cases second : recordAt leaves indices b with
    | none => simp [second] at hy
    | some q =>
      have ha := (recordAt_key first).2
      have hb := (recordAt_key second).2
      simp only [first, second, Option.map_some, Option.some.injEq] at hx hy
      rw [hx] at ha
      rw [hy] at hb
      obtain ⟨ia, ea⟩ := List.getElem?_eq_some_iff.mp ha
      obtain ⟨ib, eb⟩ := List.getElem?_eq_some_iff.mp hb
      exact ne (distinct.eq_of_getElem_eq ia ib (ea.trans eb.symm))

theorem boundRecords_active_bound {leaves : List Leaf} {indices : List Nat}
    {bindings : List (Nat × Nat)} (active : (leaves.filter (·.active == some true)).length ≤ 1)
    (unique : ((boundRecords leaves indices bindings).map (fun p => p.1.index)).Nodup) :
    ((boundRecords leaves indices bindings).filter (fun p => p.1.active == some true)).length ≤ 1 := by
  let records := boundRecords leaves indices bindings
  have distinct : (records.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at unique
    exact unique.imp (fun ne eq => ne (congrArg Leaf.index eq))
  have incl : (records.map Prod.fst).filter (·.active == some true) ⊆ leaves.filter (·.active == some true) := by
    intro leaf member
    obtain ⟨hl, flag⟩ := List.mem_filter.mp member
    obtain ⟨entry, he, rfl⟩ := List.mem_map.mp hl
    exact List.mem_filter.mpr ⟨boundRecords_leaf_mem he, flag⟩
  have filtered : ((records.map Prod.fst).filter (·.active == some true)).Nodup := distinct.filter _
  have len := filtered.length_le_of_subset incl
  rw [List.filter_map, List.length_map] at len
  exact Nat.le_trans len active

theorem boundRecords_last_nodup {leaves : List Leaf} {indices : List Nat}
    {bindings : List (Nat × Nat)} (ranks : (leaves.filterMap Leaf.last).Nodup)
    (unique : ((boundRecords leaves indices bindings).map (fun p => p.1.index)).Nodup) :
    ((boundRecords leaves indices bindings).filterMap (fun p => p.1.last)).Nodup := by
  let tagged := leaves.filterMap (fun leaf => leaf.last.map (·, leaf))
  have keys : (tagged.map Prod.fst).Nodup := by
    rw [List.map_filterMap]
    have same : (fun leaf : Leaf => (leaf.last.map (·, leaf)).map Prod.fst) = Leaf.last := by
      funext leaf
      cases leaf.last <;> rfl
    rwa [same]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map] at unique
  apply unique.imp_of_mem
  intro a b ha hb ne k hk r hr eq
  subst r
  have ak : (k, a.1) ∈ tagged := List.mem_filterMap.mpr
    ⟨a.1, boundRecords_leaf_mem ha, by simp [hk]⟩
  have bk : (k, b.1) ∈ tagged := List.mem_filterMap.mpr
    ⟨b.1, boundRecords_leaf_mem hb, by simp [hr]⟩
  exact ne (congrArg (fun p => (Prod.snd p).index) (keyed_mem_inj keys ak bk rfl))

theorem sortRanks_eq_mergeSort_of_nodup {α : Type} (key : α → Nat) (xs : List α)
    (unique : (xs.map key).Nodup) :
    sortRanks (fun a b => key a ≤ key b) xs = xs.mergeSort (fun a b => key a ≤ key b) := by
  let le := fun a b : α => decide (key a ≤ key b)
  have left := sortRanks_perm le xs
  have right := List.mergeSort_perm xs le
  have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    simp only [le, decide_eq_true_eq] at hab hbc ⊢
    exact Nat.le_trans hab hbc
  have total : ∀ a b, (le a b || le b a) = true := by
    intro a b
    simpa only [le, Bool.or_eq_true, decide_eq_true_eq] using Nat.le_total (key a) (key b)
  apply List.Perm.eq_of_pairwise (le := fun a b => key a ≤ key b) ?_
    (sortRanks_sorted key xs) ?_ (left.trans right.symm)
  · intro a b ha hb ab ba
    exact keyed_mem_inj unique (left.mem_iff.mp ha) (right.mem_iff.mp hb) (Nat.le_antisymm ab ba)
  · simpa only [le, decide_eq_true_eq] using List.pairwise_mergeSort (le := le) trans total xs

theorem applyFocus_plain {f : Focus} {records : List (Leaf × Nat)}
    (unique : (records.filterMap (fun p => p.1.last)).Nodup) :
    (applyFocus f records).active =
      ((records.filter (fun p => p.1.active == some true)).head?.map Prod.snd).getD f.active ∧
    (applyFocus f records).last =
      ((records.filterMap fun (leaf, id) => leaf.last.map (·, id)).mergeSort
        (fun a b => a.1 ≤ b.1)).map Prod.snd := by
  constructor
  · simp [applyFocus]
  · let entries := records.filterMap fun (leaf, id) => leaf.last.map (·, id)
    have keys : (entries.map Prod.fst).Nodup := by
      unfold entries
      rw [List.map_filterMap]
      have same : (fun p : Leaf × Nat => (p.1.last.map (·, p.2)).map Prod.fst) = (fun p => p.1.last) := by
        funext p
        cases p.1.last <;> rfl
      rwa [same]
    change (sortRanks (fun a b => a.1 ≤ b.1) entries).map Prod.snd = _
    rw [sortRanks_eq_mergeSort_of_nodup Prod.fst entries keys]

theorem applyFocus_active_last_iff {f : Focus} {records : List (Leaf × Nat)}
    (unique : (records.map Prod.snd).Nodup)
    (marks : ∀ record ∈ records, record.1.active.isSome = true → record.1.last = none) :
    (applyFocus f records).active ∈ (applyFocus f records).last ↔
      records.filter (fun p => p.1.active == some true) = [] ∧
      ∃ record ∈ records, record.2 = f.active ∧ record.1.last.isSome = true := by
  rw [applyFocus_last_mem]
  let isActive := fun p : Leaf × Nat => p.1.active == some true
  cases selected : records.find? isActive with
  | none =>
    have empty : records.filter isActive = [] :=
      List.head?_eq_none_iff.mp (by rw [List.head?_filter, selected])
    have found : records.find? (fun p => p.1.active == some true) = none := selected
    have absent : records.filter (fun p => p.1.active == some true) = [] := empty
    simp [applyFocus, found, absent]
  | some chosen =>
    have member := List.mem_of_find?_eq_some selected
    have flag : chosen.1.active = some true := by simpa [isActive] using List.find?_some selected
    have nonempty : records.filter isActive ≠ [] := by
      intro empty
      have found := List.head?_filter (l := records) (p := isActive)
      rw [empty, selected] at found
      contradiction
    have active : (applyFocus f records).active = chosen.2 := by
      have found : records.find? (fun p => p.1.active == some true) = some chosen := selected
      simp [applyFocus, found]
    constructor
    · rintro ⟨record, hr, eq, last⟩
      have same := keyed_mem_inj unique hr member (eq.trans active)
      subst record
      simp [marks chosen member (by simp [flag])] at last
    · rintro ⟨empty, _⟩
      exact False.elim (nonempty empty)

end Tmuxspec.LayoutV2
