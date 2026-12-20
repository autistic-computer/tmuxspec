import Tmuxspec.Layout.FloatingEditThm

namespace Tmuxspec.Floating

open Tmuxspec.LayoutIds

mutual
theorem Tree.tiles_paneIds (t : Tree) :
    (t.tiles.map Cell.paneIds).getD [] = (t.leaves.filter (fun p => !p.2.2)).map Prod.fst := by
  cases t with
  | pane id r fl =>
    cases fl <;> rfl
  | node d r cs =>
    simp only [tiles, leaves]
    have hcs := tilesList_paneIds cs
    cases htl : tilesList cs with
    | nil =>
      rw [htl] at hcs
      simpa using hcs
    | cons c rest =>
      cases rest with
      | nil =>
        rw [htl] at hcs
        simpa using hcs
      | cons c2 more =>
        rw [htl] at hcs
        simpa [ids_node, idsList] using hcs
theorem Tree.tilesList_paneIds (cs : List Tree) :
    (tilesList cs).flatMap Cell.paneIds = ((leavesList cs).filter (fun p => !p.2.2)).map Prod.fst := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    simp only [tilesList, leavesList, List.flatMap_append, List.filter_append, List.map_append]
    rw [tilesList_paneIds rest, ← tiles_paneIds c]
    cases c.tiles <;> simp
end

theorem Tree.tiles_omits_floats {t : Tree} {c : Cell} {id : Nat}
    (nd : t.owned.Nodup) (ht : t.tiles = some c) (hfl : t.isFloat id = true) :
    id ∉ c.paneIds := by
  have hp := Tree.tiles_paneIds t
  rw [ht, Option.map_some, Option.getD_some] at hp
  intro hmem
  rw [hp] at hmem
  obtain ⟨entry, hflt, hfst⟩ := List.mem_map.mp hmem
  obtain ⟨hleaf, hnotfl⟩ := List.mem_filter.mp hflt
  obtain ⟨r1, hfl1⟩ : ∃ r1, (id, r1, true) ∈ t.leaves := by
    cases hl : t.lookup id with
    | none => simp [Tree.isFloat, hl] at hfl
    | some pair =>
      rcases pair with ⟨r1, b⟩
      cases b with
      | false => simp [Tree.isFloat, hl] at hfl
      | true => exact ⟨r1, Tree.lookup_mem hl⟩
  rcases entry with ⟨eid, er, efl⟩
  dsimp only at hfst hnotfl
  subst hfst
  have hefl : efl = false := by cases efl <;> simp at hnotfl <;> rfl
  subst hefl
  have hl1 : t.leaves.lookup eid = some (r1, true) := by
    have hnd : (t.leaves.map Prod.fst).Nodup := nd
    have aux : ∀ (xs : List (Nat × (Rect × Bool))) (k : Nat) (v : Rect × Bool),
        (xs.map Prod.fst).Nodup → (k, v) ∈ xs → xs.lookup k = some v := by
      intro xs k v hndXs hm
      induction xs with
      | nil => cases hm
      | cons x ys ih =>
        simp only [List.map_cons, List.nodup_cons] at hndXs
        rcases List.mem_cons.mp hm with rfl | hrest
        · simp [List.lookup]
        · have hne : k ≠ x.1 := fun heq => hndXs.1 (heq ▸ List.mem_map.mpr ⟨(k, v), hrest, rfl⟩)
          have hb : (k == x.1) = false := beq_eq_false_iff_ne.mpr hne
          simp [List.lookup, hb, ih hndXs.2 hrest]
    exact aux t.leaves eid (r1, true) hnd hfl1
  have hl2 : t.leaves.lookup eid = some (er, false) := by
    have hnd : (t.leaves.map Prod.fst).Nodup := nd
    have aux : ∀ (xs : List (Nat × (Rect × Bool))) (k : Nat) (v : Rect × Bool),
        (xs.map Prod.fst).Nodup → (k, v) ∈ xs → xs.lookup k = some v := by
      intro xs k v hndXs hm
      induction xs with
      | nil => cases hm
      | cons x ys ih =>
        simp only [List.map_cons, List.nodup_cons] at hndXs
        rcases List.mem_cons.mp hm with rfl | hrest
        · simp [List.lookup]
        · have hne : k ≠ x.1 := fun heq => hndXs.1 (heq ▸ List.mem_map.mpr ⟨(k, v), hrest, rfl⟩)
          have hb : (k == x.1) = false := beq_eq_false_iff_ne.mpr hne
          simp [List.lookup, hb, ih hndXs.2 hrest]
    exact aux t.leaves eid (er, false) hnd hleaf
  rw [hl1] at hl2
  cases hl2

theorem Tree.tiles_contains_all_tiled {t : Tree} {c : Cell} {id : Nat} {r : Rect}
    (ht : t.tiles = some c) (hmem : (id, r, false) ∈ t.leaves) :
    id ∈ c.paneIds := by
  have hp := Tree.tiles_paneIds t
  rw [ht, Option.map_some, Option.getD_some] at hp
  rw [hp]
  exact List.mem_map.mpr ⟨(id, r, false), List.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩

mutual
theorem Tree.tiles_none_of_all_floats (t : Tree)
    (hall : ∀ p ∈ t.leaves, p.2.2 = true) : t.tiles = none := by
  cases t with
  | pane id r fl =>
    have hfl : fl = true := hall (id, r, fl) (by simp [leaves])
    subst hfl
    rfl
  | node d r cs =>
    simp only [tiles, tilesList_nil_of_all_floats cs hall]
theorem Tree.tilesList_nil_of_all_floats (cs : List Tree)
    (hall : ∀ p ∈ leavesList cs, p.2.2 = true) : tilesList cs = [] := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    have hc : c.tiles = none := tiles_none_of_all_floats c
      (fun p hp => hall p (List.mem_append_left _ hp))
    have hr : tilesList rest = [] := tilesList_nil_of_all_floats rest
      (fun p hp => hall p (List.mem_append_right _ hp))
    simp [tilesList, hc, hr]
end

theorem Tree.printV1_eq_of_tiles {t1 t2 : Tree} (h : t1.tiles = t2.tiles) :
    t1.printV1 = t2.printV1 := by
  simp [Tree.printV1, h]

theorem Tree.printV1_eq_layoutV1 {t : Tree} {c : Cell} (ht : t.tiles = some c) :
    t.printV1 = LayoutV1.print c := by
  simp [Tree.printV1, ht]

theorem Tree.printV1_all_floats {t : Tree} (hall : ∀ p ∈ t.leaves, p.2.2 = true) :
    t.printV1 = "0000," := by
  simp [Tree.printV1, Tree.tiles_none_of_all_floats t hall]

theorem Tree.printV1_editFloat (t : Tree) (id : Nat) (f : Rect → Rect) :
    (t.editFloat id f).printV1 = t.printV1 :=
  Tree.printV1_eq_of_tiles (Tree.tiles_editFloat t id f)

theorem Tree.printV1_insertAfter_float {t out : Tree} {anchor id : Nat} {r : Rect}
    (h : t.insertAfter anchor (.pane id r true) = some out) :
    out.printV1 = t.printV1 :=
  Tree.printV1_eq_of_tiles (Tree.insertAfter_keeps_tiles h)

mutual
def Tree.NonEmptyNodes : Tree → Prop
  | .pane _ _ _ => True
  | .node _ _ cs => cs ≠ [] ∧ Tree.NonEmptyNodesList cs
def Tree.NonEmptyNodesList : List Tree → Prop
  | [] => True
  | c :: cs => c.NonEmptyNodes ∧ Tree.NonEmptyNodesList cs
end

def Tree.floatLeafChars (focus : Focus) (base id index rank : Nat) (r : Rect) : List Char :=
  LayoutV2.header 'p' r ++ LayoutV2.renderMark (LayoutV2.paneMark focus id) ++
    ",\"i\":".toList ++ Nat.toDigits 10 (base + index) ++
    ",\"z\":".toList ++ Nat.toDigits 10 rank ++
    ",\"I\":\"%".toList ++ Nat.toDigits 10 id ++ "\"}".toList

def Tree.tiledLeafChars (focus : Focus) (base id index : Nat) (r : Rect) : List Char :=
  LayoutV2.header 'p' r ++ LayoutV2.renderMark (LayoutV2.paneMark focus id) ++
    ",\"i\":".toList ++ Nat.toDigits 10 (base + index) ++
    ",\"I\":\"%".toList ++ Nat.toDigits 10 id ++ "\"}".toList

theorem idxOf?_eq_some_idxOf {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a : α}
    (hmem : a ∈ xs) : xs.idxOf? a = some (xs.idxOf a) := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    by_cases heq : x = a
    · subst heq
      simp [List.idxOf?, List.idxOf, List.findIdx?, List.findIdx, List.findIdx?.go, List.findIdx.go]
    · have hne : (x == a) = false := beq_eq_false_iff_ne.mpr heq
      have hrest : a ∈ rest := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl heq
        · exact hr
      have hsub := ih hrest
      simp only [List.idxOf?_cons, hne, List.idxOf_cons, Bool.cond_false]
      rw [hsub]
      rfl

theorem takeWhile_filter_length_eq_idxOf {zOrder : List Nat} {isF : Nat → Bool} {id : Nat}
    (nd : zOrder.Nodup) (hmem : id ∈ zOrder) (hf : isF id = true) :
    ((zOrder.takeWhile (· != id)).filter isF).length = (zOrder.filter isF).idxOf id := by
  induction zOrder with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.nodup_cons] at nd
    by_cases heq : x = id
    · subst heq
      simp [List.takeWhile, hf]
    · have hne : (x != id) = true := bne_iff_ne.mpr heq
      have hbeq : (x == id) = false := beq_eq_false_iff_ne.mpr heq
      have hmem' : id ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl heq
        · exact hr
      have hih := ih nd.2 hmem'
      cases hfx : isF x with
      | true =>
        simp only [List.takeWhile, hne, List.filter_cons, hfx, ite_true, List.length_cons,
          List.idxOf_cons, hbeq, Bool.false_eq_true, ite_false, hih]
      | false =>
        simp only [List.takeWhile, hne, List.filter_cons, hfx, Bool.false_eq_true, ite_false, hih]

theorem infix_append_left {α : Type} {xs ys zs : List α} (h : List.IsInfix xs ys) :
    List.IsInfix xs (ys ++ zs) := by
  obtain ⟨s, t, heq⟩ := h
  exact ⟨s, t ++ zs, by rw [← heq]; simp [List.append_assoc]⟩

theorem infix_append_right {α : Type} {xs ys zs : List α} (h : List.IsInfix xs zs) :
    List.IsInfix xs (ys ++ zs) := by
  obtain ⟨s, t, heq⟩ := h
  exact ⟨ys ++ s, t, by rw [← heq]; simp [List.append_assoc]⟩

mutual
theorem Tree.render_some (t : Tree) (ids floatOrder : List Nat) (focus : Focus) (base : Nat)
    (hne : t.NonEmptyNodes)
    (hids : ∀ p ∈ t.leaves, p.1 ∈ ids)
    (hfl : ∀ p ∈ t.leaves, p.2.2 = true → p.1 ∈ floatOrder) :
    ∃ body, t.render ids floatOrder focus base = some body := by
  cases t with
  | pane id r fl =>
    have hid : id ∈ ids := hids (id, r, fl) (by simp [leaves])
    rw [Tree.render, idxOf?_eq_some_idxOf hid]
    cases fl with
    | false => exact ⟨_, rfl⟩
    | true =>
      have hfm : id ∈ floatOrder := hfl (id, r, true) (by simp [leaves]) rfl
      rw [idxOf?_eq_some_idxOf hfm]
      exact ⟨_, rfl⟩
  | node d r cs =>
    obtain ⟨hcsNe, hcsOk⟩ := hne
    have hcsEmpty : cs.isEmpty = false := by cases cs with | nil => exact absurd rfl hcsNe | cons _ _ => rfl
    obtain ⟨ch, hch⟩ := Tree.renderChildren_some cs ids floatOrder focus base hcsOk hids hfl
    refine ⟨LayoutV2.header (if d == .lr then 'h' else 'v') r ++ ",\"c\":[".toList ++ ch ++ "]}".toList, ?_⟩
    simp [Tree.render, hcsEmpty, hch]
theorem Tree.renderChildren_some (cs : List Tree) (ids floatOrder : List Nat) (focus : Focus) (base : Nat)
    (hne : Tree.NonEmptyNodesList cs)
    (hids : ∀ p ∈ leavesList cs, p.1 ∈ ids)
    (hfl : ∀ p ∈ leavesList cs, p.2.2 = true → p.1 ∈ floatOrder) :
    ∃ body, Tree.renderChildren ids floatOrder focus base cs = some body := by
  cases cs with
  | nil => exact ⟨[], rfl⟩
  | cons c rest =>
    obtain ⟨hc, hrest⟩ := hne
    obtain ⟨bc, hbc⟩ := Tree.render_some c ids floatOrder focus base hc
      (fun p hp => hids p (List.mem_append_left _ hp))
      (fun p hp hf => hfl p (List.mem_append_left _ hp) hf)
    obtain ⟨br, hbr⟩ := Tree.renderChildren_some rest ids floatOrder focus base hrest
      (fun p hp => hids p (List.mem_append_right _ hp))
      (fun p hp hf => hfl p (List.mem_append_right _ hp) hf)
    refine ⟨bc ++ (if rest.isEmpty then [] else [',']) ++ br, ?_⟩
    simp [Tree.renderChildren, hbc, hbr]
end

mutual
theorem Tree.render_emits_leaves (t : Tree) (ids floatOrder : List Nat) (focus : Focus) (base : Nat)
    {body : List Char} (hren : t.render ids floatOrder focus base = some body) :
    (∀ id r, (id, r, true) ∈ t.leaves →
      ∃ idx rank, ids.idxOf? id = some idx ∧ floatOrder.idxOf? id = some rank ∧
        List.IsInfix (Tree.floatLeafChars focus base id idx rank r) body) ∧
    (∀ id r, (id, r, false) ∈ t.leaves →
      ∃ idx, ids.idxOf? id = some idx ∧
        List.IsInfix (Tree.tiledLeafChars focus base id idx r) body) := by
  cases t with
  | pane pid r fl =>
    simp only [Tree.render] at hren
    cases hi : ids.idxOf? pid with
    | none => simp [hi] at hren
    | some idx =>
      rw [hi] at hren
      cases fl with
      | true =>
        cases hz : floatOrder.idxOf? pid with
        | none => simp [hz] at hren
        | some rank =>
          simp only [hz, Option.map_some, ite_true, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq] at hren
          subst body
          refine ⟨?_, ?_⟩
          · intro id r' hmem
            simp only [leaves, List.mem_singleton, Prod.mk.injEq] at hmem
            obtain ⟨rfl, rfl, _⟩ := hmem
            exact ⟨idx, rank, hi, hz, ⟨[], [], by simp [Tree.floatLeafChars, List.append_assoc]⟩⟩
          · intro id r' hmem
            simp only [leaves, List.mem_singleton, Prod.mk.injEq] at hmem
            cases hmem.2.2
      | false =>
        simp only [Bool.false_eq_true, ite_false, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq] at hren
        subst body
        refine ⟨?_, ?_⟩
        · intro id r' hmem
          simp only [leaves, List.mem_singleton, Prod.mk.injEq] at hmem
          cases hmem.2.2
        · intro id r' hmem
          simp only [leaves, List.mem_singleton, Prod.mk.injEq] at hmem
          obtain ⟨rfl, rfl, _⟩ := hmem
          exact ⟨idx, hi, ⟨[], [], by simp [Tree.tiledLeafChars, List.append_assoc]⟩⟩
  | node d r cs =>
    simp only [Tree.render] at hren
    cases hempty : cs.isEmpty with
    | true => simp [hempty] at hren
    | false =>
      simp only [hempty, Bool.false_eq_true, ite_false] at hren
      cases hch : Tree.renderChildren ids floatOrder focus base cs with
      | none => simp [hch] at hren
      | some ch =>
        simp only [hch, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq] at hren
        subst body
        have ih := Tree.renderChildren_emits_leaves cs ids floatOrder focus base hch
        refine ⟨?_, ?_⟩
        · intro id r' hmem
          obtain ⟨idx, rank, hi, hz, hinf⟩ := ih.1 id r' hmem
          exact ⟨idx, rank, hi, hz, infix_append_left (infix_append_right hinf)⟩
        · intro id r' hmem
          obtain ⟨idx, hi, hinf⟩ := ih.2 id r' hmem
          exact ⟨idx, hi, infix_append_left (infix_append_right hinf)⟩
theorem Tree.renderChildren_emits_leaves (cs : List Tree) (ids floatOrder : List Nat)
    (focus : Focus) (base : Nat) {body : List Char}
    (hren : Tree.renderChildren ids floatOrder focus base cs = some body) :
    (∀ id r, (id, r, true) ∈ leavesList cs →
      ∃ idx rank, ids.idxOf? id = some idx ∧ floatOrder.idxOf? id = some rank ∧
        List.IsInfix (Tree.floatLeafChars focus base id idx rank r) body) ∧
    (∀ id r, (id, r, false) ∈ leavesList cs →
      ∃ idx, ids.idxOf? id = some idx ∧
        List.IsInfix (Tree.tiledLeafChars focus base id idx r) body) := by
  cases cs with
  | nil =>
    exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
  | cons c rest =>
    simp only [Tree.renderChildren] at hren
    cases hc : c.render ids floatOrder focus base with
    | none => simp [hc] at hren
    | some bc =>
      simp only [hc, Bind.bind, Option.bind_some] at hren
      cases hr : Tree.renderChildren ids floatOrder focus base rest with
      | none => simp [hr] at hren
      | some br =>
        simp only [hr, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq] at hren
        subst body
        have ihC := Tree.render_emits_leaves c ids floatOrder focus base hc
        have ihR := Tree.renderChildren_emits_leaves rest ids floatOrder focus base hr
        refine ⟨?_, ?_⟩
        · intro id r' hmem
          rcases List.mem_append.mp hmem with hm | hm
          · obtain ⟨idx, rank, hi, hz, hinf⟩ := ihC.1 id r' hm
            exact ⟨idx, rank, hi, hz, infix_append_left (infix_append_left hinf)⟩
          · obtain ⟨idx, rank, hi, hz, hinf⟩ := ihR.1 id r' hm
            exact ⟨idx, rank, hi, hz, infix_append_right hinf⟩
        · intro id r' hmem
          rcases List.mem_append.mp hmem with hm | hm
          · obtain ⟨idx, hi, hinf⟩ := ihC.2 id r' hm
            exact ⟨idx, hi, infix_append_left (infix_append_left hinf)⟩
          · obtain ⟨idx, hi, hinf⟩ := ihR.2 id r' hm
            exact ⟨idx, hi, infix_append_right hinf⟩
end

theorem Tree.isFloat_of_leaf_nodup {t : Tree} {id : Nat} {r : Rect}
    (nd : t.owned.Nodup) (hmem : (id, r, true) ∈ t.leaves) : t.isFloat id = true := by
  have aux : ∀ (xs : List (Nat × (Rect × Bool))) (k : Nat) (v : Rect × Bool),
      (xs.map Prod.fst).Nodup → (k, v) ∈ xs → xs.lookup k = some v := by
    intro xs k v hndXs hm
    induction xs with
    | nil => cases hm
    | cons x ys ih =>
      simp only [List.map_cons, List.nodup_cons] at hndXs
      rcases List.mem_cons.mp hm with rfl | hrest
      · simp [List.lookup]
      · have hne : k ≠ x.1 := fun heq => hndXs.1 (heq ▸ List.mem_map.mpr ⟨(k, v), hrest, rfl⟩)
        have hb : (k == x.1) = false := beq_eq_false_iff_ne.mpr hne
        simp [List.lookup, hb, ih hndXs.2 hrest]
  have hlk : t.lookup id = some (r, true) := aux t.leaves id (r, true) nd hmem
  simp [Tree.isFloat, hlk]

theorem Tree.printV2_emits_all_leaves (t : Tree) (ids zOrder : List Nat)
    (focus : Focus) (base : Nat)
    (hne : t.NonEmptyNodes) (ndT : t.owned.Nodup) (ndZ : zOrder.Nodup)
    (hids : ∀ id ∈ t.owned, id ∈ ids)
    (hz : ∀ id ∈ t.owned, t.isFloat id = true → id ∈ zOrder) :
    ∃ s, t.printV2 ids zOrder focus base = some s ∧
      (∀ id r, (id, r, true) ∈ t.leaves →
        List.IsInfix (Tree.floatLeafChars focus base id (ids.idxOf id)
          (((zOrder.takeWhile (· != id)).filter t.isFloat).length) r) s.toList) ∧
      (∀ id r, (id, r, false) ∈ t.leaves →
        List.IsInfix (Tree.tiledLeafChars focus base id (ids.idxOf id) r) s.toList) := by
  have hidsLeaves : ∀ p ∈ t.leaves, p.1 ∈ ids := fun p hp =>
    hids p.1 (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have hflLeaves : ∀ p ∈ t.leaves, p.2.2 = true → p.1 ∈ zOrder.filter t.isFloat := by
    intro p hp hfl
    rcases p with ⟨pid, pr, pfl⟩
    dsimp only at hfl
    subst hfl
    have htf : t.isFloat pid = true := Tree.isFloat_of_leaf_nodup ndT hp
    exact List.mem_filter.mpr ⟨hz pid (List.mem_map.mpr ⟨(pid, pr, true), hp, rfl⟩) htf, htf⟩
  obtain ⟨body, hren⟩ := Tree.render_some t ids (zOrder.filter t.isFloat) focus base hne hidsLeaves hflLeaves
  have hemits := Tree.render_emits_leaves t ids (zOrder.filter t.isFloat) focus base hren
  refine ⟨String.ofList (("\"V\":2,\"L\":".toList ++ body ++ ['}']).cons '{'), ?_, ?_, ?_⟩
  · simp [Tree.printV2, hren]
  · intro id r hmem
    obtain ⟨idx, rank, hi, hrk, hinf⟩ := hemits.1 id r hmem
    have hidMem : id ∈ ids := hids id (List.mem_map.mpr ⟨(id, r, true), hmem, rfl⟩)
    have htf : t.isFloat id = true := Tree.isFloat_of_leaf_nodup ndT hmem
    have hzMem : id ∈ zOrder := hz id (List.mem_map.mpr ⟨(id, r, true), hmem, rfl⟩) htf
    have hfltMem : id ∈ zOrder.filter t.isFloat := List.mem_filter.mpr ⟨hzMem, htf⟩
    have hidxEq : idx = ids.idxOf id := by
      have h1 := idxOf?_eq_some_idxOf hidMem
      rw [hi] at h1
      exact Option.some.inj h1
    have hrkEq : rank = ((zOrder.takeWhile (· != id)).filter t.isFloat).length := by
      have h1 := idxOf?_eq_some_idxOf hfltMem
      rw [hrk] at h1
      rw [takeWhile_filter_length_eq_idxOf ndZ hzMem htf]
      exact Option.some.inj h1
    subst hidxEq; subst hrkEq
    rw [String.toList_ofList]
    have hcons : List.IsInfix (Tree.floatLeafChars focus base id (ids.idxOf id)
        (((zOrder.takeWhile (· != id)).filter t.isFloat).length) r)
        (['{'] ++ ("\"V\":2,\"L\":".toList ++ body ++ ['}'])) :=
      infix_append_right (infix_append_left (infix_append_right hinf))
    exact hcons
  · intro id r hmem
    obtain ⟨idx, hi, hinf⟩ := hemits.2 id r hmem
    have hidMem : id ∈ ids := hids id (List.mem_map.mpr ⟨(id, r, false), hmem, rfl⟩)
    have hidxEq : idx = ids.idxOf id := by
      have h1 := idxOf?_eq_some_idxOf hidMem
      rw [hi] at h1
      exact Option.some.inj h1
    subst hidxEq
    rw [String.toList_ofList]
    have hcons : List.IsInfix (Tree.tiledLeafChars focus base id (ids.idxOf id) r)
        (['{'] ++ ("\"V\":2,\"L\":".toList ++ body ++ ['}'])) :=
      infix_append_right (infix_append_left (infix_append_right hinf))
    exact hcons

end Tmuxspec.Floating
