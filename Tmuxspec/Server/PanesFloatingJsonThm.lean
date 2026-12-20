import Tmuxspec.Server.PanesFloatingSwapJoinThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds
open Tmuxspec.Parse (bytes)

theorem perm_filter_partition {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p ++ xs.filter (fun x => !p x)).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl []
  | cons a as ih =>
    simp only [List.filter_cons]
    cases p a with
    | true => exact ih.cons a
    | false => exact List.perm_middle.trans (ih.cons a)

theorem mergeRanks_perm {α : Type} (le : α → α → Bool) (fuel : Nat) (xs ys : List α) :
    (LayoutV2.mergeRanks le fuel xs ys).Perm (xs ++ ys) := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simp [LayoutV2.mergeRanks]
    | cons a as =>
      cases ys with
      | nil => simp [LayoutV2.mergeRanks]
      | cons b bs => simp [LayoutV2.mergeRanks]
  | succ f ih =>
    cases xs with
    | nil => simp [LayoutV2.mergeRanks]
    | cons a as =>
      cases ys with
      | nil => simp [LayoutV2.mergeRanks]
      | cons b bs =>
        simp only [LayoutV2.mergeRanks]
        split
        · exact (ih as (b :: bs)).cons a
        · exact ((ih (a :: as) bs).cons b).trans
            (by simpa [List.cons_append] using (List.perm_middle (l₁ := a :: as) (a := b) (l₂ := bs)).symm)

theorem mergeRankRuns_perm {α : Type} (le : α → α → Bool) (runs : List (List α)) :
    (LayoutV2.mergeRankRuns le runs).flatten.Perm runs.flatten := by
  match runs with
  | [] => exact List.Perm.refl []
  | [r] => exact List.Perm.refl _
  | a :: b :: rest =>
    simp only [LayoutV2.mergeRankRuns, List.flatten_cons]
    rw [← List.append_assoc]
    exact (mergeRanks_perm le (a.length + b.length) a b).append (mergeRankRuns_perm le rest)

theorem sortRankRuns_perm {α : Type} (le : α → α → Bool) (fuel : Nat) (runs : List (List α)) :
    (LayoutV2.sortRankRuns le fuel runs).Perm runs.flatten := by
  induction fuel generalizing runs with
  | zero =>
    match runs with
    | [] => exact List.Perm.refl []
    | [r] => simp [LayoutV2.sortRankRuns]
    | a :: b :: rest => exact List.Perm.refl _
  | succ f ih =>
    match runs with
    | [] => exact List.Perm.refl []
    | [r] => simp [LayoutV2.sortRankRuns]
    | a :: b :: rest =>
      simp only [LayoutV2.sortRankRuns]
      exact (ih (LayoutV2.mergeRankRuns le (a :: b :: rest))).trans
        (mergeRankRuns_perm le (a :: b :: rest))

theorem sortRanks_perm {α : Type} (le : α → α → Bool) (xs : List α) :
    (LayoutV2.sortRanks le xs).Perm xs := by
  have hflat : (xs.map (· :: [])).flatten = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simpa [LayoutV2.sortRanks, hflat] using sortRankRuns_perm le xs.length (xs.map (· :: []))

theorem mergeRanks_nat_pairwise (fuel : Nat) (xs ys : List Nat)
    (hfuel : xs.length + ys.length ≤ fuel)
    (hx : xs.Pairwise (· ≤ ·)) (hy : ys.Pairwise (· ≤ ·)) :
    (LayoutV2.mergeRanks (· ≤ ·) fuel xs ys).Pairwise (· ≤ ·) := by
  induction fuel generalizing xs ys with
  | zero =>
    cases xs with
    | nil => simpa [LayoutV2.mergeRanks] using hy
    | cons a as =>
      cases ys with
      | nil => simpa [LayoutV2.mergeRanks] using hx
      | cons b bs => simp at hfuel
  | succ f ih =>
    cases xs with
    | nil => simpa [LayoutV2.mergeRanks] using hy
    | cons a as =>
      cases ys with
      | nil => simpa [LayoutV2.mergeRanks] using hx
      | cons b bs =>
        simp only [LayoutV2.mergeRanks]
        have hx' := List.pairwise_cons.mp hx
        have hy' := List.pairwise_cons.mp hy
        split
        · rename_i hle
          have hab : a ≤ b := by simpa using hle
          have hf1 : as.length + (b :: bs).length ≤ f := by
            simp only [List.length_cons] at hfuel ⊢; omega
          refine List.pairwise_cons.mpr ⟨?_, ih as (b :: bs) hf1 hx'.2 hy⟩
          intro z hz
          have hmem := (mergeRanks_perm (· ≤ ·) f as (b :: bs)).mem_iff.mp hz
          rcases List.mem_append.mp hmem with h1 | h2
          · exact hx'.1 z h1
          · rcases List.mem_cons.mp h2 with rfl | h3
            · exact hab
            · exact Nat.le_trans hab (hy'.1 z h3)
        · rename_i hgt
          have hba : b ≤ a := by
            have hnot : ¬ (a ≤ b) := by simpa using hgt
            omega
          have hf2 : (a :: as).length + bs.length ≤ f := by
            simp only [List.length_cons] at hfuel ⊢; omega
          refine List.pairwise_cons.mpr ⟨?_, ih (a :: as) bs hf2 hx hy'.2⟩
          intro z hz
          have hmem := (mergeRanks_perm (· ≤ ·) f (a :: as) bs).mem_iff.mp hz
          rcases List.mem_append.mp hmem with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h3
            · exact hba
            · exact Nat.le_trans hba (hx'.1 z h3)
          · exact hy'.1 z h2

theorem mergeRankRuns_len {α : Type} (le : α → α → Bool) (runs : List (List α)) :
    (LayoutV2.mergeRankRuns le runs).length ≤ (runs.length + 1) / 2 := by
  match runs with
  | [] => simp [LayoutV2.mergeRankRuns]
  | [r] => simp [LayoutV2.mergeRankRuns]
  | a :: b :: rest =>
    have ih := mergeRankRuns_len le rest
    simp only [LayoutV2.mergeRankRuns, List.length_cons]
    omega

theorem mergeRankRuns_nat_pairwise (runs : List (List Nat))
    (hall : ∀ r ∈ runs, r.Pairwise (· ≤ ·)) :
    ∀ r ∈ LayoutV2.mergeRankRuns (· ≤ ·) runs, r.Pairwise (· ≤ ·) := by
  match runs with
  | [] => simp [LayoutV2.mergeRankRuns]
  | [r] => simpa [LayoutV2.mergeRankRuns] using hall
  | a :: b :: rest =>
    intro r hr
    simp only [LayoutV2.mergeRankRuns, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact mergeRanks_nat_pairwise (a.length + b.length) a b (Nat.le_refl _)
        (hall a (by simp)) (hall b (by simp))
    · exact mergeRankRuns_nat_pairwise rest (fun x hx => hall x (by simp [hx])) r hr

theorem sortRankRuns_nat_pairwise (fuel : Nat) (runs : List (List Nat))
    (hlen : runs.length ≤ fuel + 1) (hall : ∀ r ∈ runs, r.Pairwise (· ≤ ·)) :
    (LayoutV2.sortRankRuns (· ≤ ·) fuel runs).Pairwise (· ≤ ·) := by
  induction fuel generalizing runs with
  | zero =>
    match runs with
    | [] => simp [LayoutV2.sortRankRuns]
    | [r] => exact hall r (by simp)
    | a :: b :: rest => simp at hlen
  | succ f ih =>
    match runs with
    | [] => simp [LayoutV2.sortRankRuns]
    | [r] => exact hall r (by simp)
    | a :: b :: rest =>
      simp only [LayoutV2.sortRankRuns]
      have hmlen := mergeRankRuns_len (· ≤ ·) (a :: b :: rest)
      simp only [List.length_cons] at hlen hmlen
      exact ih _ (by omega) (mergeRankRuns_nat_pairwise _ hall)

theorem sortRanks_nat_pairwise (xs : List Nat) :
    (LayoutV2.sortRanks (· ≤ ·) xs).Pairwise (· ≤ ·) := by
  apply sortRankRuns_nat_pairwise xs.length (xs.map (· :: []))
  · simp
  · intro r hr
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hr
    simp

theorem nodup_of_pairwise_le_adj {xs : List Nat}
    (hp : xs.Pairwise (· ≤ ·))
    (hadj : (xs.zip (xs.drop 1)).all (fun p => p.1 != p.2) = true) :
    xs.Nodup := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp
    | cons b tail =>
      simp only [List.drop_succ_cons, List.drop_zero, List.zip_cons_cons, List.all_cons,
        Bool.and_eq_true, bne_iff_ne] at hadj
      obtain ⟨habNe, hadjRest⟩ := hadj
      obtain ⟨haLe, hpRest⟩ := List.pairwise_cons.mp hp
      have habLt : a < b := Nat.lt_of_le_of_ne (haLe b (by simp)) habNe
      have hndRest : (b :: tail).Nodup := ih hpRest (by simpa using hadjRest)
      refine List.nodup_cons.mpr ⟨?_, hndRest⟩
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact habNe rfl
      · have hba : b ≤ a := (List.pairwise_cons.mp hpRest).1 a htail
        omega

theorem distinctRanks_nodup {xs : List Nat} (h : LayoutV2.distinctRanks xs = true) :
    xs.Nodup := by
  unfold LayoutV2.distinctRanks at h
  have hnd : (LayoutV2.sortRanks (· ≤ ·) xs).Nodup :=
    nodup_of_pairwise_le_adj (sortRanks_nat_pairwise xs) h
  exact (sortRanks_perm (· ≤ ·) xs).nodup_iff.mp hnd

mutual
def ParsedCell.RectBounds : LayoutV2.ParsedCell → Prop
  | .pane r _ => 1 ≤ r.w ∧ r.w ≤ 10000 ∧ 1 ≤ r.h ∧ r.h ≤ 10000
  | .node _ _ cs => ParsedCell.RectBoundsList cs
def ParsedCell.RectBoundsList : List LayoutV2.ParsedCell → Prop
  | [] => True
  | c :: cs => ParsedCell.RectBounds c ∧ ParsedCell.RectBoundsList cs
end

theorem intField_bounds {fields : LayoutV2.Fields} {key name : String} {lo hi n : Int}
    (h : LayoutV2.intField fields key name lo hi = .ok n) : lo ≤ n ∧ n ≤ hi := by
  unfold LayoutV2.intField at h
  cases hn : LayoutV2.number fields key with
  | error e => simp [hn, Bind.bind, Except.bind] at h
  | ok v =>
    simp only [hn, Bind.bind, Except.bind] at h
    split at h
    · rename_i hcond
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      simpa [Bool.and_eq_true] using hcond
    · cases h

theorem geometry_bounds {fields : LayoutV2.Fields} {r : LayoutV2.Geometry}
    (h : LayoutV2.geometry fields = .ok r) :
    1 ≤ r.w ∧ r.w ≤ 10000 ∧ 1 ≤ r.h ∧ r.h ≤ 10000 := by
  unfold LayoutV2.geometry at h
  cases hw : LayoutV2.intField fields "w" "width" 1 10000 with
  | error e => simp [hw, Bind.bind, Except.bind] at h
  | ok w =>
    cases hh : LayoutV2.intField fields "h" "height" 1 10000 with
    | error e => simp [hw, hh, Bind.bind, Except.bind] at h
    | ok ht =>
      cases hx : LayoutV2.intField fields "x" "x-offset" (-10000) 10000 with
      | error e => simp [hw, hh, hx, Bind.bind, Except.bind] at h
      | ok x =>
        cases hy : LayoutV2.intField fields "y" "y-offset" (-10000) 10000 with
        | error e => simp [hw, hh, hx, hy, Bind.bind, Except.bind] at h
        | ok y =>
          simp only [hw, hh, hx, hy, Bind.bind, Except.bind, Pure.pure, Except.pure,
            Except.ok.injEq] at h
          subst h
          have ⟨hw1, hw2⟩ := intField_bounds hw
          have ⟨hh1, hh2⟩ := intField_bounds hh
          dsimp only
          omega

theorem readCell_rectBounds (depth : Nat) (v : LayoutJson.Value) {c : LayoutV2.ParsedCell}
    (h : LayoutV2.readCell depth v = .ok c) : ParsedCell.RectBounds c := by
  induction depth generalizing v c with
  | zero => simp [LayoutV2.readCell] at h
  | succ d ih =>
    cases v with
    | object fields =>
      unfold LayoutV2.readCell at h
      cases hk : LayoutV2.cellKind fields with
      | error e => simp [hk, Bind.bind, Except.bind] at h
      | ok kind =>
        cases hg : LayoutV2.geometry fields with
        | error e => simp [hk, hg, Bind.bind, Except.bind] at h
        | ok rect =>
          simp only [hk, hg, Bind.bind, Except.bind] at h
          cases kind with
          | none =>
            dsimp only at h
            cases hl : LayoutV2.readLeaf fields with
            | error e => simp [hl] at h
            | ok leaf =>
              simp only [hl, Pure.pure, Except.pure, Except.ok.injEq] at h
              subst h
              exact geometry_bounds hg
          | some dir =>
            dsimp only at h
            split at h
            · cases h
            · rename_i children _
              split at h
              · cases h
              · split at h
                · cases h
                · rename_i parsed hm
                  simp only [Pure.pure, Except.pure, Except.ok.injEq] at h
                  cases h
                  change ParsedCell.RectBoundsList parsed
                  have aux : ∀ (vs : List LayoutJson.Value) (ps : List LayoutV2.ParsedCell),
                      vs.mapM (LayoutV2.readCell d) = .ok ps → ParsedCell.RectBoundsList ps := by
                    intro vs
                    induction vs with
                    | nil =>
                      intro ps hmap
                      simp only [List.mapM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hmap
                      cases hmap
                      trivial
                    | cons v0 vs ihv =>
                      intro ps hmap
                      simp only [List.mapM_cons, Bind.bind, Except.bind] at hmap
                      cases h0 : LayoutV2.readCell d v0 with
                      | error e => simp [h0] at hmap
                      | ok p0 =>
                        simp only [h0] at hmap
                        cases hrest : vs.mapM (LayoutV2.readCell d) with
                        | error e => simp [hrest] at hmap
                        | ok prest =>
                          simp only [hrest, Pure.pure, Except.pure, Except.ok.injEq] at hmap
                          cases hmap
                          exact ⟨ih v0 h0, ihv prest hrest⟩
                  exact aux children parsed hm
    | _ => simp [LayoutV2.readCell] at h

theorem read_spec {raw : Bytes} {parsed : LayoutV2.ParsedCell}
    (h : LayoutV2.read raw = .ok parsed) :
    ParsedCell.RectBounds parsed ∧
      parsed.leaves ≠ [] ∧
      (parsed.leaves.map LayoutV2.Leaf.index).Nodup := by
  unfold LayoutV2.read at h
  cases hv : LayoutJson.readValue (raw.dropWhile LayoutJson.cSpace) with
  | error e => simp [hv, Bind.bind, Except.bind] at h
  | ok val =>
    simp only [hv, Bind.bind, Except.bind] at h
    cases val with
    | object fields =>
      unfold LayoutV2.interpret at h
      simp only [Bind.bind, Except.bind] at h
      split at h
      · cases h
      · split at h
        · cases h
        · rename_i lay _
          split at h
          · cases h
          · rename_i root hrc
            split at h
            · cases h
            · unfold LayoutV2.validateLeaves at h
              dsimp only at h
              split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · split at h
                    · cases h
                    · split at h
                      · cases h
                      · simp only [Except.ok.injEq] at h
                        subst h
                        rename_i _ hne hidx _ _
                        have hne' : root.leaves ≠ [] := by
                          cases hl : root.leaves with
                          | nil => simp [hl] at hne
                          | cons _ _ => simp
                        have hdist : LayoutV2.distinctRanks (root.leaves.map LayoutV2.Leaf.index) = true := by
                          simpa using hidx
                        exact ⟨readCell_rectBounds 199 lay hrc, hne', distinctRanks_nodup hdist⟩
    | _ => simp [LayoutV2.interpret] at h

mutual
theorem parsedMixedTree_spec (c : LayoutV2.ParsedCell) (hb : ParsedCell.RectBounds c) :
    (parsedMixedTree id c).paneClasses = c.leaves.map (fun l => (l.index, l.zindex.isSome)) ∧
      (parsedMixedTree id c).Bounded ∧
      (parsedMixedTree id c).TiledPos := by
  cases c with
  | pane r leaf =>
    obtain ⟨hw1, hw2, hh1, hh2⟩ := hb
    refine ⟨rfl, ?_, ?_⟩
    · intro p hp _
      simp only [parsedMixedTree, Floating.Tree.leaves, List.mem_singleton] at hp
      subst hp
      dsimp only [Floating.rect]
      exact ⟨by omega, by omega, by omega, by omega⟩
    · intro p hp _
      simp only [parsedMixedTree, Floating.Tree.leaves, List.mem_singleton] at hp
      subst hp
      dsimp only [Floating.rect]
      exact ⟨hw1, hh1⟩
  | node d r cs =>
    obtain ⟨hcls, hbd, hpos⟩ := parsedMixedChildren_spec cs hb
    exact ⟨hcls, hbd, hpos⟩
theorem parsedMixedChildren_spec (cs : List LayoutV2.ParsedCell)
    (hb : ParsedCell.RectBoundsList cs) :
    (Floating.Tree.leavesList (parsedMixedChildren id cs)).map (fun (k, _, f) => (k, f)) =
      (LayoutV2.ParsedCell.leavesList cs).map (fun l => (l.index, l.zindex.isSome)) ∧
    (∀ p ∈ Floating.Tree.leavesList (parsedMixedChildren id cs), p.2.2 = true → Floating.FloatSize p.2.1) ∧
    (∀ p ∈ Floating.Tree.leavesList (parsedMixedChildren id cs), p.2.2 = false → 1 ≤ p.2.1.w ∧ 1 ≤ p.2.1.h) := by
  cases cs with
  | nil => exact ⟨rfl, (fun _ h _ => by cases h), (fun _ h _ => by cases h)⟩
  | cons c rest =>
    obtain ⟨h1, h2, h3⟩ := parsedMixedTree_spec c hb.1
    obtain ⟨r1, r2, r3⟩ := parsedMixedChildren_spec rest hb.2
    refine ⟨?_, ?_, ?_⟩
    · simp only [parsedMixedChildren, Floating.Tree.leavesList, LayoutV2.ParsedCell.leavesList,
        List.map_append]
      simp only [Floating.Tree.paneClasses] at h1
      rw [h1, r1]
    · intro p hp hfl
      simp only [parsedMixedChildren, Floating.Tree.leavesList, List.mem_append] at hp
      rcases hp with h | h
      · exact h2 p h hfl
      · exact r2 p h hfl
    · intro p hp hfl
      simp only [parsedMixedChildren, Floating.Tree.leavesList, List.mem_append] at hp
      rcases hp with h | h
      · exact h3 p h hfl
      · exact r3 p h hfl
end

mutual
theorem grow_basic_spec (t : Floating.Tree) (d : Dir) (n : Nat) (ht : t.tiled = true)
    (bd : t.Bounded) (pos : t.TiledPos) :
    (t.grow d n).paneClasses = t.paneClasses ∧
      (t.grow d n).Bounded ∧
      (t.grow d n).TiledPos := by
  cases t with
  | pane key r fl =>
    cases fl with
    | true => simp [Floating.Tree.tiled, Floating.Tree.tiles] at ht
    | false =>
      obtain ⟨hw, hh⟩ := pos (key, r, false) (by simp [Floating.Tree.leaves]) rfl
      dsimp only at hw hh
      refine ⟨rfl, ?_, ?_⟩
      · intro p hp hfl
        simp only [Floating.Tree.grow, Floating.Tree.leaves, List.mem_singleton] at hp
        subst hp
        cases hfl
      · intro p hp _
        simp only [Floating.Tree.grow, Floating.Tree.leaves, List.mem_singleton] at hp
        subst hp
        cases d <;> simp [Floating.withSize, Floating.dimension, pick] <;> omega
  | node axis r cs =>
    have hbd : ∀ x ∈ cs, x.Bounded := fun x hx p hp hfl =>
      bd p (Floating.leavesList_mem_of_mem hx hp) hfl
    have hpos : ∀ x ∈ cs, x.TiledPos := fun x hx p hp hfl =>
      pos p (Floating.leavesList_mem_of_mem hx hp) hfl
    obtain ⟨hc, hb, hp⟩ := growChildren_basic_spec cs d
      (if axis == d then n / (cs.filter Floating.Tree.tiled).length else n)
      (if axis == d then n % (cs.filter Floating.Tree.tiled).length else 0) hbd hpos
    exact ⟨hc, hb, hp⟩
theorem growChildren_basic_spec (cs : List Floating.Tree) (d : Dir) (base rem : Nat)
    (bd : ∀ x ∈ cs, x.Bounded) (pos : ∀ x ∈ cs, x.TiledPos) :
    (Floating.Tree.leavesList (Floating.Tree.growChildren cs d base rem)).map (fun (k, _, f) => (k, f)) =
      (Floating.Tree.leavesList cs).map (fun (k, _, f) => (k, f)) ∧
    (∀ p ∈ Floating.Tree.leavesList (Floating.Tree.growChildren cs d base rem), p.2.2 = true → Floating.FloatSize p.2.1) ∧
    (∀ p ∈ Floating.Tree.leavesList (Floating.Tree.growChildren cs d base rem), p.2.2 = false → 1 ≤ p.2.1.w ∧ 1 ≤ p.2.1.h) := by
  cases cs with
  | nil => exact ⟨rfl, (fun _ h _ => by cases h), (fun _ h _ => by cases h)⟩
  | cons c rest =>
    have hcBd := bd c (by simp)
    have hcPos := pos c (by simp)
    have hrBd : ∀ x ∈ rest, x.Bounded := fun x hx => bd x (List.mem_cons_of_mem _ hx)
    have hrPos : ∀ x ∈ rest, x.TiledPos := fun x hx => pos x (List.mem_cons_of_mem _ hx)
    simp only [Floating.Tree.growChildren]
    cases hct : c.tiled with
    | true =>
      simp only [ite_true]
      obtain ⟨g1, g2, g3⟩ := grow_basic_spec c d (base + if rem > 0 then 1 else 0) hct hcBd hcPos
      obtain ⟨r1, r2, r3⟩ := growChildren_basic_spec rest d base (rem - 1) hrBd hrPos
      refine ⟨?_, ?_, ?_⟩
      · simp only [Floating.Tree.leavesList, List.map_append]
        simp only [Floating.Tree.paneClasses] at g1
        rw [g1, r1]
      · intro p hp hfl
        rcases List.mem_append.mp hp with h | h
        · exact g2 p h hfl
        · exact r2 p h hfl
      · intro p hp hfl
        rcases List.mem_append.mp hp with h | h
        · exact g3 p h hfl
        · exact r3 p h hfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      obtain ⟨r1, r2, r3⟩ := growChildren_basic_spec rest d base rem hrBd hrPos
      refine ⟨?_, ?_, ?_⟩
      · simp only [Floating.Tree.leavesList, List.map_append]
        rw [r1]
      · intro p hp hfl
        rcases List.mem_append.mp hp with h | h
        · exact hcBd p h hfl
        · exact r2 p h hfl
      · intro p hp hfl
        rcases List.mem_append.mp hp with h | h
        · exact hcPos p h hfl
        · exact r3 p h hfl
end

theorem growLeftmost_basic_spec {cs out : List Floating.Tree} {d : Dir} {n : Nat}
    (hg : Floating.Tree.growLeftmost cs d n = some out)
    (bd : ∀ x ∈ cs, x.Bounded) (pos : ∀ x ∈ cs, x.TiledPos) :
    out.map Floating.Tree.paneClasses = cs.map Floating.Tree.paneClasses ∧
      (∀ x ∈ out, x.Bounded) ∧ (∀ x ∈ out, x.TiledPos) := by
  induction cs generalizing out with
  | nil => simp [Floating.Tree.growLeftmost] at hg
  | cons c rest ih =>
    simp only [Floating.Tree.growLeftmost] at hg
    cases hct : c.tiled with
    | true =>
      simp only [hct, ite_true, Option.some.injEq] at hg
      subst hg
      obtain ⟨g1, g2, g3⟩ := grow_basic_spec c d n hct (bd c (by simp)) (pos c (by simp))
      refine ⟨by simp [g1], ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact g2
        · exact bd x (List.mem_cons_of_mem _ hmem)
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact g3
        · exact pos x (List.mem_cons_of_mem _ hmem)
    | false =>
      simp only [hct, Bool.false_eq_true, ite_false] at hg
      cases hr : Floating.Tree.growLeftmost rest d n with
      | none => simp [hr] at hg
      | some rest' =>
        simp only [hr, Option.map_some, Option.some.injEq] at hg
        subst hg
        obtain ⟨r1, r2, r3⟩ := ih hr (fun x hx => bd x (List.mem_cons_of_mem _ hx))
          (fun x hx => pos x (List.mem_cons_of_mem _ hx))
        refine ⟨by simp [r1], ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact bd _ (by simp)
          · exact r2 x hmem
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact pos _ (by simp)
          · exact r3 x hmem

theorem redistribute_basic_spec {past next past' next' : List Floating.Tree} {d : Dir} {n : Nat}
    (hr : Floating.Tree.redistribute past next d n = some (past', next'))
    (bdP : ∀ x ∈ past, x.Bounded) (posP : ∀ x ∈ past, x.TiledPos)
    (bdN : ∀ x ∈ next, x.Bounded) (posN : ∀ x ∈ next, x.TiledPos) :
    past'.map Floating.Tree.paneClasses = past.map Floating.Tree.paneClasses ∧
      next'.map Floating.Tree.paneClasses = next.map Floating.Tree.paneClasses ∧
      (∀ x ∈ past', x.Bounded) ∧ (∀ x ∈ past', x.TiledPos) ∧
      (∀ x ∈ next', x.Bounded) ∧ (∀ x ∈ next', x.TiledPos) := by
  unfold Floating.Tree.redistribute at hr
  cases hn : Floating.Tree.growLeftmost next d n with
  | some cs =>
    simp only [hn, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨c1, c2, c3⟩ := growLeftmost_basic_spec hn bdN posN
    exact ⟨rfl, c1, bdP, posP, c2, c3⟩
  | none =>
    simp only [hn] at hr
    cases hp : Floating.Tree.growLeftmost past d n with
    | none => simp [hp] at hr
    | some cs =>
      simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      obtain ⟨c1, c2, c3⟩ := growLeftmost_basic_spec hp bdP posP
      exact ⟨c1, rfl, c2, c3, bdN, posN⟩

mutual
theorem extract_none_mem {t out : Floating.Tree} {id : Nat} {root : Bool}
    (taken : t.extract id none root = some out) : id ∈ t.owned := by
  cases t with
  | pane key r fl =>
    simp only [Floating.Tree.extract] at taken
    split at taken <;> simp at taken
  | node d r cs =>
    simp only [Floating.Tree.extract] at taken
    cases hch : Floating.Tree.extractChildren cs [] d id none with
    | none => simp [hch] at taken
    | some pair =>
      have hmem := extractChildren_none_mem hch
      simpa [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.owned_eq_leavesList_fst] using hmem
theorem extractChildren_none_mem {cs past children : List Floating.Tree} {d : Dir}
    {id : Nat} {emptied : Bool}
    (taken : Floating.Tree.extractChildren cs past d id none = some (children, emptied)) :
    id ∈ (cs.map Floating.Tree.owned).flatten := by
  cases cs with
  | nil => simp [Floating.Tree.extractChildren] at taken
  | cons c rest =>
    simp only [Floating.Tree.extractChildren] at taken
    by_cases his : c.isPane id = true
    · cases c with
      | node _ _ _ => simp [Floating.Tree.isPane] at his
      | pane key r fl =>
        have hkid : key = id := beq_iff_eq.mp his
        subst hkid
        simp [Floating.Tree.owned, Floating.Tree.leaves]
    · simp only [his, Bool.false_eq_true, ite_false] at taken
      cases hsub : c.extract id none false with
      | some edited =>
        exact List.mem_append_left _ (extract_none_mem hsub)
      | none =>
        simp only [hsub] at taken
        exact List.mem_append_right _ (extractChildren_none_mem taken)
end

mutual
theorem extract_none_basic_spec {t out : Floating.Tree} {id : Nat} {root : Bool}
    (taken : t.extract id none root = some out)
    (bd : t.Bounded) (pos : t.TiledPos) (nd : t.owned.Nodup) :
    out.paneClasses = t.paneClasses.filter (·.1 != id) ∧
      out.Bounded ∧ out.TiledPos := by
  cases t with
  | pane key r fl =>
    simp only [Floating.Tree.extract] at taken
    split at taken <;> simp at taken
  | node d r cs =>
    simp only [Floating.Tree.extract] at taken
    cases hch : Floating.Tree.extractChildren cs [] d id none with
    | none => simp [hch] at taken
    | some pair =>
      obtain ⟨children, emptied⟩ := pair
      simp only [hch, Bind.bind, Option.bind_some, Pure.pure, Option.some.injEq] at taken
      have hbdAll : ∀ x ∈ cs, x.Bounded := fun x hx p hp hfl =>
        bd p (Floating.leavesList_mem_of_mem hx hp) hfl
      have hposAll : ∀ x ∈ cs, x.TiledPos := fun x hx p hp hfl =>
        pos p (Floating.leavesList_mem_of_mem hx hp) hfl
      have hndAll : (cs.map Floating.Tree.owned).flatten.Nodup := by
        simpa [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.owned_eq_leavesList_fst] using nd
      obtain ⟨hcls, hbdCh, hposCh⟩ := extractChildren_none_basic_spec (past := []) hch
        (by simpa using hbdAll) (by simpa using hposAll) (by simpa using hndAll)
      have hnodeCls : (Floating.Tree.node d r cs).paneClasses = (cs.map Floating.Tree.paneClasses).flatten := by
        simp [Floating.Tree.paneClasses, Floating.Tree.leaves, Floating.Tree.leavesList_classes_eq_flatten]
      have hfinCls : (children.map Floating.Tree.paneClasses).flatten =
          (Floating.Tree.node d r cs).paneClasses.filter (·.1 != id) := by
        simpa [hnodeCls] using hcls
      cases children with
      | nil =>
        cases taken
        refine ⟨by simpa [Floating.Tree.paneClasses, Floating.Tree.leaves, Floating.Tree.leavesList] using hfinCls,
          (fun _ h _ => by cases h), (fun _ h _ => by cases h)⟩
      | cons c1 rest =>
        cases rest with
        | nil =>
          cases taken
          cases hany : cs.any (Floating.Tree.isPane id) with
          | true =>
            simp only [Option.isNone_none, hany, Bool.and_self, ite_true]
            exact ⟨by simpa using hfinCls, hbdCh c1 (by simp), hposCh c1 (by simp)⟩
          | false =>
            simp only [Option.isNone_none, hany, Bool.true_and, Bool.false_eq_true, ite_false]
            refine ⟨?_, ?_, ?_⟩
            · simpa [Floating.Tree.paneClasses, Floating.Tree.leaves,
                Floating.Tree.leavesList_classes_eq_flatten] using hfinCls
            · intro p hp hfl
              simp only [Floating.Tree.leaves, Floating.Tree.leavesList, List.append_nil] at hp
              exact hbdCh c1 (by simp) p hp hfl
            · intro p hp hfl
              simp only [Floating.Tree.leaves, Floating.Tree.leavesList, List.append_nil] at hp
              exact hposCh c1 (by simp) p hp hfl
        | cons c2 more =>
          cases taken
          refine ⟨?_, ?_, ?_⟩
          · simpa [Floating.Tree.paneClasses, Floating.Tree.leaves,
              Floating.Tree.leavesList_classes_eq_flatten] using hfinCls
          · intro p hp hfl
            obtain ⟨x, hx, hpx⟩ := Floating.mem_leavesList_iff.mp hp
            exact hbdCh x hx p hpx hfl
          · intro p hp hfl
            obtain ⟨x, hx, hpx⟩ := Floating.mem_leavesList_iff.mp hp
            exact hposCh x hx p hpx hfl
theorem extractChildren_none_basic_spec {cs past children : List Floating.Tree} {d : Dir}
    {id : Nat} {emptied : Bool}
    (taken : Floating.Tree.extractChildren cs past d id none = some (children, emptied))
    (bd : ∀ x ∈ past.reverse ++ cs, x.Bounded)
    (pos : ∀ x ∈ past.reverse ++ cs, x.TiledPos)
    (nd : ((past.reverse ++ cs).map Floating.Tree.owned).flatten.Nodup) :
    (children.map Floating.Tree.paneClasses).flatten =
      ((past.reverse ++ cs).map Floating.Tree.paneClasses).flatten.filter (·.1 != id) ∧
    (∀ x ∈ children, x.Bounded) ∧ (∀ x ∈ children, x.TiledPos) := by
  cases cs with
  | nil => simp [Floating.Tree.extractChildren] at taken
  | cons c rest =>
    have hbdP : ∀ x ∈ past, x.Bounded := fun x hx =>
      bd x (List.mem_append_left _ (List.mem_reverse.mpr hx))
    have hposP : ∀ x ∈ past, x.TiledPos := fun x hx =>
      pos x (List.mem_append_left _ (List.mem_reverse.mpr hx))
    have hbdC : c.Bounded := bd c (List.mem_append_right _ (by simp))
    have hposC : c.TiledPos := pos c (List.mem_append_right _ (by simp))
    have hbdR : ∀ x ∈ rest, x.Bounded := fun x hx =>
      bd x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hposR : ∀ x ∈ rest, x.TiledPos := fun x hx =>
      pos x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hndSplit : ((past.reverse.map Floating.Tree.owned).flatten ++
        c.owned ++ (rest.map Floating.Tree.owned).flatten).Nodup := by
      simpa [List.map_append, List.flatten_append, List.append_assoc] using nd
    have hndC : c.owned.Nodup :=
      ((List.nodup_append.mp hndSplit).1 |> List.nodup_append.mp).2.1
    have hrelease : ∀ (rep : List Floating.Tree)
        (hrepCls : (rep.map Floating.Tree.paneClasses).flatten = c.paneClasses.filter (·.1 != id))
        (hrepBd : ∀ x ∈ rep, x.Bounded) (hrepPos : ∀ x ∈ rep, x.TiledPos)
        (hidInC : id ∈ c.owned),
        let room := c.tiled && !rep.any Floating.Tree.tiled
        let possible := if room then Floating.Tree.redistribute past rest d (Floating.dimension c.geometry d + 1) else none
        let out := (possible.getD (past, rest)).1.reverse ++ rep ++ (possible.getD (past, rest)).2
        (out.map Floating.Tree.paneClasses).flatten =
          ((past.reverse ++ c :: rest).map Floating.Tree.paneClasses).flatten.filter (·.1 != id) ∧
        (∀ x ∈ out, x.Bounded) ∧ (∀ x ∈ out, x.TiledPos) := by
      intro rep hrepCls hrepBd hrepPos hidInC
      have hidNotP : id ∉ (past.reverse.map Floating.Tree.owned).flatten := by
        intro hmem
        exact ((List.nodup_append.mp (List.nodup_append.mp hndSplit).1).2.2 id hmem id hidInC) rfl
      have hidNotR : id ∉ (rest.map Floating.Tree.owned).flatten := by
        intro hmem
        exact ((List.nodup_append.mp hndSplit).2.2 id (List.mem_append_right _ hidInC) id hmem) rfl
      have hfiltP : (past.reverse.map Floating.Tree.paneClasses).flatten.filter (·.1 != id) =
          (past.reverse.map Floating.Tree.paneClasses).flatten := by
        apply List.filter_eq_self.mpr
        intro p hp
        refine bne_iff_ne.mpr fun heq => hidNotP ?_
        obtain ⟨xs, hxs, hpx⟩ := List.mem_flatten.mp hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hxs
        exact List.mem_flatten.mpr ⟨x.owned, List.mem_map.mpr ⟨x, hx, rfl⟩,
          by rw [Floating.Tree.owned_eq_classes, ← heq]; exact List.mem_map.mpr ⟨p, hpx, rfl⟩⟩
      have hfiltR : (rest.map Floating.Tree.paneClasses).flatten.filter (·.1 != id) =
          (rest.map Floating.Tree.paneClasses).flatten := by
        apply List.filter_eq_self.mpr
        intro p hp
        refine bne_iff_ne.mpr fun heq => hidNotR ?_
        obtain ⟨xs, hxs, hpx⟩ := List.mem_flatten.mp hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hxs
        exact List.mem_flatten.mpr ⟨x.owned, List.mem_map.mpr ⟨x, hx, rfl⟩,
          by rw [Floating.Tree.owned_eq_classes, ← heq]; exact List.mem_map.mpr ⟨p, hpx, rfl⟩⟩
      intro room possible out
      have hpair :
          (possible.getD (past, rest)).1.map Floating.Tree.paneClasses = past.map Floating.Tree.paneClasses ∧
          (possible.getD (past, rest)).2.map Floating.Tree.paneClasses = rest.map Floating.Tree.paneClasses ∧
          (∀ x ∈ (possible.getD (past, rest)).1, x.Bounded) ∧
          (∀ x ∈ (possible.getD (past, rest)).1, x.TiledPos) ∧
          (∀ x ∈ (possible.getD (past, rest)).2, x.Bounded) ∧
          (∀ x ∈ (possible.getD (past, rest)).2, x.TiledPos) := by
        cases hpos' : possible with
        | none => exact ⟨rfl, rfl, hbdP, hposP, hbdR, hposR⟩
        | some pr =>
          simp only [possible] at hpos'
          split at hpos'
          · exact redistribute_basic_spec hpos' hbdP hposP hbdR hposR
          · cases hpos'
      obtain ⟨hpm, hrm, hpbd, hppos, hrbd, hrpos⟩ := hpair
      have hrevMap : (possible.getD (past, rest)).1.reverse.map Floating.Tree.paneClasses =
          past.reverse.map Floating.Tree.paneClasses := by
        rw [List.map_reverse, List.map_reverse, hpm]
      refine ⟨?_, ?_, ?_⟩
      · simp only [out, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
          List.filter_append, hrevMap, hrm, hrepCls, hfiltP, hfiltR, List.append_assoc]
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_append.mp h1 with h3 | h4
          · exact hpbd x (List.mem_reverse.mp h3)
          · exact hrepBd x h4
        · exact hrbd x h2
      · intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_append.mp h1 with h3 | h4
          · exact hppos x (List.mem_reverse.mp h3)
          · exact hrepPos x h4
        · exact hrpos x h2
    simp only [Floating.Tree.extractChildren] at taken
    by_cases his : c.isPane id = true
    · simp only [his, ite_true, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false,
        Option.map_none, Option.toList_none, Option.some.injEq, Prod.mk.injEq] at taken
      obtain ⟨rfl, _⟩ := taken
      cases c with
      | node _ _ _ => simp [Floating.Tree.isPane] at his
      | pane key r fl =>
        have hkid : key = id := beq_iff_eq.mp his
        subst hkid
        have hrep : (([] : List Floating.Tree).map Floating.Tree.paneClasses).flatten =
            (Floating.Tree.pane key r fl).paneClasses.filter (·.1 != key) := by
          simp [Floating.Tree.paneClasses, Floating.Tree.leaves]
        exact hrelease [] hrep (fun _ h => by cases h) (fun _ h => by cases h)
          (by simp [Floating.Tree.owned, Floating.Tree.leaves])
    · simp only [his, Bool.false_eq_true, ite_false] at taken
      cases hsub : c.extract id none false with
      | some edited =>
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at taken
        obtain ⟨rfl, _⟩ := taken
        obtain ⟨eCls, eBd, ePos⟩ := extract_none_basic_spec hsub hbdC hposC hndC
        have hidInC : id ∈ c.owned := extract_none_mem hsub
        exact hrelease [edited] (by simpa using eCls)
          (fun x hx => by simp at hx; exact hx ▸ eBd)
          (fun x hx => by simp at hx; exact hx ▸ ePos)
          hidInC
      | none =>
        simp only [hsub] at taken
        have heq : (c :: past).reverse ++ rest = past.reverse ++ c :: rest := by
          simp [List.reverse_cons, List.append_assoc]
        have hrec := extractChildren_none_basic_spec taken
          (by simpa [heq] using bd) (by simpa [heq] using pos) (by simpa [heq] using nd)
        simpa [heq] using hrec
end

theorem close_basic_spec {t out : Floating.Tree} {id : Nat}
    (hc : t.close id = some out) (bd : t.Bounded) (pos : t.TiledPos) (nd : t.owned.Nodup) :
    out.paneClasses = t.paneClasses.filter (·.1 != id) ∧
      out.Bounded ∧ out.TiledPos := by
  unfold Floating.Tree.close at hc
  cases he : t.extract id none with
  | none => simp [he] at hc
  | some mid =>
    simp only [he, Option.map_some, Option.some.injEq] at hc
    subst hc
    obtain ⟨h1, h2, h3⟩ := extract_none_basic_spec he bd pos nd
    exact ⟨(Floating.Tree.fixOffsets_paneClasses mid 0 0).trans h1,
      Floating.Tree.fixOffsets_bounded mid 0 0 h2,
      Floating.Tree.fixOffsets_tiledPos mid 0 0 h3⟩

theorem map_fst_filter_fst {α β : Type} (p : α → Bool) (xs : List (α × β)) :
    (xs.filter (fun pair => p pair.1)).map Prod.fst = (xs.map Prod.fst).filter p := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.filter_cons, List.map_cons]
    cases p a.1 <;> simp [ih]

theorem trim_basic_spec (n : Nat) {t out : Floating.Tree}
    (ht : t.trim n = some out) (bd : t.Bounded) (pos : t.TiledPos) (nd : t.owned.Nodup) :
    out.paneClasses.Sublist t.paneClasses ∧
      out.owned.length + n = t.owned.length ∧
      out.Bounded ∧ out.TiledPos ∧ out.owned.Nodup := by
  induction n generalizing t out with
  | zero =>
    simp only [Floating.Tree.trim, Option.some.injEq] at ht
    subst ht
    exact ⟨List.Sublist.refl _, by omega, bd, pos, nd⟩
  | succ k ih =>
    simp only [Floating.Tree.trim, Bind.bind] at ht
    cases hlast : t.leaves.getLast? with
    | none => simp [hlast] at ht
    | some leaf =>
      simp only [hlast, Option.bind_some] at ht
      cases hcl : t.close leaf.1 with
      | none => simp [hcl] at ht
      | some shorter =>
        simp only [hcl, Option.bind_some] at ht
        obtain ⟨hcls, hbd, hpos⟩ := close_basic_spec hcl bd pos nd
        have hsub1 : shorter.paneClasses.Sublist t.paneClasses := by
          rw [hcls]
          exact List.filter_sublist
        have hownEq : shorter.owned = t.owned.filter (· != leaf.1) := by
          rw [Floating.Tree.owned_eq_classes, hcls, map_fst_filter_fst (· != leaf.1),
            Floating.Tree.owned_eq_classes]
        have hnd1 : shorter.owned.Nodup := by
          rw [hownEq]
          exact nd.filter _
        have hleafMem : leaf.1 ∈ t.owned := by
          have hm : leaf ∈ t.leaves := List.mem_of_getLast? hlast
          exact List.mem_map.mpr ⟨leaf, hm, rfl⟩
        have hlen1 : shorter.owned.length + 1 = t.owned.length := by
          rw [hownEq, ← List.Nodup.erase_eq_filter nd, List.length_erase_of_mem hleafMem]
          have hposLen : 0 < t.owned.length := List.length_pos_of_mem hleafMem
          omega
        obtain ⟨hsub2, hlen2, hbd2, hpos2, hnd2⟩ := ih ht hbd hpos hnd1
        exact ⟨hsub2.trans hsub1, by omega, hbd2, hpos2, hnd2⟩

theorem repairRoot_leaves (t : Floating.Tree) : t.repairRoot.leaves = t.leaves := by
  cases t with
  | pane _ _ _ => rfl
  | node d r cs =>
    unfold Floating.Tree.repairRoot
    dsimp only
    cases (cs.filter Floating.Tree.tiled).getLast? <;> rfl

theorem repairRoot_paneClasses (t : Floating.Tree) : t.repairRoot.paneClasses = t.paneClasses := by
  simp [Floating.Tree.paneClasses, repairRoot_leaves]

theorem repairRoot_owned (t : Floating.Tree) : t.repairRoot.owned = t.owned := by
  simp [Floating.Tree.owned, repairRoot_leaves]

theorem repairRoot_bounded {t : Floating.Tree} (bd : t.Bounded) : t.repairRoot.Bounded := by
  intro p hp hfl
  rw [repairRoot_leaves] at hp
  exact bd p hp hfl

theorem repairRoot_tiledPos {t : Floating.Tree} (pos : t.TiledPos) : t.repairRoot.TiledPos := by
  intro p hp hfl
  rw [repairRoot_leaves] at hp
  exact pos p hp hfl

theorem stampFocus_full_props (st : State) (before after : Window) :
    (stampFocus st before after).1.windows = st.windows ∧
      (stampFocus st before after).1.options = st.options ∧
      (stampFocus st before after).2.id = after.id ∧
      (stampFocus st before after).2.layout = after.layout ∧
      (stampFocus st before after).2.zoom = after.zoom ∧
      (stampFocus st before after).2.floating = after.floating ∧
      (stampFocus st before after).2.focus = after.focus ∧
      (stampFocus st before after).2.panes.map Pane.id = after.panes.map Pane.id := by
  unfold stampFocus
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact modifyPane_ids after after.focus.active _ (fun _ => rfl)

theorem stampFocus_valid (st : State) (before after : Window) (v : after.Valid) :
    (stampFocus st before after).2.Valid := by
  have hp := stampFocus_full_props st before after
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hp.2.2.2.1]; exact v.layoutHasPane
  · rw [hp.2.2.2.1, hp.2.2.2.2.2.2.2]; exact v.paneOrder
  · rw [hp.2.2.2.1]; exact v.paneCells
  · rw [hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]; exact v.activePane
  · rw [hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]; exact v.lastPanes

theorem stampFocus_floatingOK (st : State) (before after : Window) (fl : FloatingOK after) :
    FloatingOK (stampFocus st before after).2 := by
  have hp := stampFocus_full_props st before after
  constructor
  · intro l hl; rw [hp.2.2.2.2.2.1] at hl; rw [hp.2.2.2.2.2.2.2]; exact fl.members l hl
  · intro l hl; rw [hp.2.2.2.2.2.1] at hl; exact fl.unique l hl
  · intro l hl; rw [hp.2.2.2.2.2.1] at hl; rw [hp.2.2.2.2.2.2.2]; exact fl.stack l hl
  · intro l hl; rw [hp.2.2.2.2.2.1] at hl; exact fl.geometry l hl
  · intro l hl; rw [hp.2.2.2.2.2.1] at hl; exact fl.liveGeometry l hl
  · intro l hl; rw [hp.2.2.2.2.2.1] at hl; exact fl.tiled l hl
  · intro l hl; rw [hp.2.2.2.2.2.1] at hl; exact fl.fits l hl
  · intro l hl; rw [hp.2.2.2.2.2.1] at hl; exact fl.dimensions l hl

theorem stampFocus_wellFormed (st : State) (before after : Window) (wf : WellFormed st) :
    WellFormed (stampFocus st before after).1 := by
  unfold stampFocus
  split
  · exact wf
  · exact freshActivePoint_wellFormed wf

theorem filter_sublist_perm {α : Type} [DecidableEq α] {xs ys : List α}
    (hsub : xs.Sublist ys) (hnd : ys.Nodup) :
    (ys.filter (fun y => decide (y ∈ xs))).Perm xs := by
  induction hsub with
  | slnil => simp
  | @cons l₁ l₂ a hsub' ih =>
    simp only [List.nodup_cons] at hnd
    have hnot : a ∉ l₁ := fun h => hnd.1 (hsub'.subset h)
    simp only [List.filter_cons, hnot, decide_false, Bool.false_eq_true, ite_false]
    exact ih hnd.2
  | @cons_cons l₁ l₂ a hsub' ih =>
    simp only [List.nodup_cons] at hnd
    simp only [List.filter_cons, List.mem_cons_self, decide_true, ite_true]
    have hfiltEq : ∀ l : List α, a ∉ l →
        l.filter (fun y => decide (y = a ∨ y ∈ l₁)) = l.filter (fun y => decide (y ∈ l₁)) := by
      intro l hnot
      induction l with
      | nil => rfl
      | cons b bs ihl =>
        simp only [List.mem_cons, not_or] at hnot
        have hne : b ≠ a := Ne.symm hnot.1
        simp only [List.filter_cons, hne, false_or, ihl hnot.2]
    have hEq := hfiltEq l₂ hnd.1
    simp only [List.mem_cons]
    rw [hEq]
    exact (ih hnd.2).cons a

theorem filterMap_zindex_snd (bindings : List (LayoutV2.Leaf × Nat)) (f : Nat → Bool)
    (hmatch : ∀ p ∈ bindings, p.1.zindex.isSome = f p.2) :
    (bindings.filterMap (fun (p, id) => p.zindex.map (·, id))).map Prod.snd =
      (bindings.map Prod.snd).filter f := by
  induction bindings with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨leaf, id⟩ := pair
    have h0 := hmatch (leaf, id) (by simp)
    have hr := ih (fun p hp => hmatch p (List.mem_cons_of_mem _ hp))
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
    cases hz : leaf.zindex with
    | none =>
      simp only [hz, Option.isSome_none] at h0
      simp only [Option.map_none, ← h0, Bool.false_eq_true, ite_false]
      exact hr
    | some z =>
      simp only [hz, Option.isSome_some] at h0
      simp only [Option.map_some, List.map_cons, ← h0, ite_true]
      exact congrArg (id :: ·) hr

theorem arrangeMixedJson_invariants {g h : Given} {st saved : State} {w shell : Window}
    {l : Floating.Layout} {raw : Bytes}
    (wf : WellFormed st) (live : w ∈ st.windows)
    (wfSaved : WellFormed saved) (shellMemSaved : shell ∈ saved.windows)
    (hshId : shell.id = w.id) (hshPanes : shell.panes = w.panes)
    (hshLayout : shell.layout = w.layout) (hshZoom : shell.zoom = none)
    (hshValid : shell.Valid)
    (hflShell : FloatingOK shell)
    (hflL : FloatingOK { shell with floating := some l })
    (beforeFl : FloatingOKState st) (beforeZoom : ZoomOKState g st) (beforeTiled : AllTiled st)
    (savedFl : FloatingOKState saved) (savedZoom : ZoomOKState g saved) (savedTiled : AllTiled saved) :
    let step := arrangeMixedJson h st saved w shell l raw
    WellFormed step.state ∧ FloatingOKState step.state ∧
      ZoomOKState g step.state ∧ AllTiled step.state := by
  have hfailInv : WellFormed (replaceWindow st shell) ∧ FloatingOKState (replaceWindow st shell) ∧
      ZoomOKState g (replaceWindow st shell) ∧ AllTiled (replaceWindow st shell) := by
    have hpr := replace_metadata_of_mem wf live hshId hshValid
      (congrArg (List.map Pane.id) hshPanes) (congrArg Layout.root hshLayout).symm
    refine ⟨hpr.wf wf, ?_, ?_, hpr.geometry.allTiled beforeTiled⟩
    · intro u hu
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
      change (if old.id == shell.id then shell else old) = u at eq
      split at eq
      · exact eq ▸ hflShell
      · exact eq ▸ beforeFl old oldMem
    · intro u hu
      obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
      change (if old.id == shell.id then shell else old) = u at eq
      split at eq
      · subst eq; intro cache hit; rw [hshZoom] at hit; cases hit
      · subst eq; exact zoomOK_options_frame rfl rfl (beforeZoom old oldMem)
  unfold arrangeMixedJson
  simp only [Id.run, Pure.pure]
  cases hout : LayoutV2.read raw with
  | error e =>
    simp only [hout]
    exact hfailInv
  | ok parsed =>
    simp only [hout]
    split
    · exact hfailInv
    · rename_i hlenNotGt
      have hlenLe : (w.panes.map Pane.id).length ≤ parsed.leaves.length := by omega
      cases htrim : (parsedMixedTree id parsed).trim (parsed.leaves.length - (w.panes.map Pane.id).length) with
      | none =>
        simp only [htrim]
        exact ⟨wf, beforeFl, beforeZoom, beforeTiled⟩
      | some trimmed =>
        simp only [htrim]
        let all := w.panes.map Pane.id
        let records := parsed.leaves
        let leaves := records.filter fun entry => (trimmed.lookup entry.index).isSome
        let ordered := LayoutV2.sortRanks (fun a b : LayoutV2.Leaf => a.index ≤ b.index) leaves
        let bindings := ordered.zip all
        let byIndex := bindings.map fun (leaf, id) => (leaf.index, id)
        let root := trimmed.repairRoot.mapIds (fun i => (byIndex.lookup i).getD i)
        let ranks := bindings.filterMap fun (p, id) => p.zindex.map (·, id)
        let zOrder := (LayoutV2.sortRanks (fun a b => a.1 ≤ b.1) ranks).map Prod.snd ++
          l.zOrder.filter (fun id => !root.isFloat id)
        split
        · exact hfailInv
        · rename_i hnotFits
          have hfits : root.geometryFits = true := by
            cases hgf : root.geometryFits with
            | true => rfl
            | false =>
              have hbad : (!root.geometryFits) = true := by simp [hgf]
              exact absurd hbad hnotFits
          obtain ⟨hbounds, _, hrecIdxNd⟩ := read_spec hout
          obtain ⟨hinitCls, hinitBd, hinitPos⟩ := parsedMixedTree_spec parsed hbounds
          have hinitOwn : (parsedMixedTree id parsed).owned = records.map LayoutV2.Leaf.index := by
            rw [Floating.Tree.owned_eq_classes, hinitCls, List.map_map]
            rfl
          have hinitNd : (parsedMixedTree id parsed).owned.Nodup := by
            rw [hinitOwn]; exact hrecIdxNd
          obtain ⟨htrimSub, htrimLen, htrimBd, htrimPos, htrimNd⟩ :=
            trim_basic_spec _ htrim hinitBd hinitPos hinitNd
          have htrimOwnLen : trimmed.owned.length = all.length := by
            rw [hinitOwn, List.length_map] at htrimLen
            dsimp only [all, records] at htrimLen hlenLe ⊢
            rw [List.length_map] at htrimLen hlenLe ⊢
            omega
          have htrimOwnSub : trimmed.owned.Sublist (records.map LayoutV2.Leaf.index) := by
            rw [← hinitOwn, Floating.Tree.owned_eq_classes, Floating.Tree.owned_eq_classes]
            exact htrimSub.map Prod.fst
          have hleavesIdxEq : leaves.map LayoutV2.Leaf.index =
              (records.map LayoutV2.Leaf.index).filter (fun i => decide (i ∈ trimmed.owned)) := by
            have aux : ∀ rs : List LayoutV2.Leaf,
                (rs.filter (fun entry => (trimmed.lookup entry.index).isSome)).map LayoutV2.Leaf.index =
                (rs.map LayoutV2.Leaf.index).filter (fun i => decide (i ∈ trimmed.owned)) := by
              intro rs
              induction rs with
              | nil => rfl
              | cons r rs ihr =>
                simp only [List.filter_cons, List.map_cons]
                have hiff : (trimmed.lookup r.index).isSome = decide (r.index ∈ trimmed.owned) := by
                  cases hmem : decide (r.index ∈ trimmed.owned) with
                  | true => exact (Floating.Tree.mem_owned_iff_lookup_isSome trimmed r.index).mp (of_decide_eq_true hmem)
                  | false =>
                    cases hlu : (trimmed.lookup r.index).isSome with
                    | false => rfl
                    | true =>
                      exact absurd ((Floating.Tree.mem_owned_iff_lookup_isSome trimmed r.index).mpr hlu)
                        (of_decide_eq_false hmem)
                rw [hiff]
                cases decide (r.index ∈ trimmed.owned) <;> simp [ihr]
            exact aux records
          have hleavesIdxPerm : (leaves.map LayoutV2.Leaf.index).Perm trimmed.owned := by
            rw [hleavesIdxEq]
            exact filter_sublist_perm htrimOwnSub hrecIdxNd
          have hordPerm : ordered.Perm leaves := sortRanks_perm _ leaves
          have hordIdxPerm : (ordered.map LayoutV2.Leaf.index).Perm trimmed.owned :=
            (hordPerm.map _).trans hleavesIdxPerm
          have hordLen : ordered.length = all.length := by
            calc ordered.length = (ordered.map LayoutV2.Leaf.index).length := (List.length_map ..).symm
              _ = trimmed.owned.length := hordIdxPerm.length_eq
              _ = all.length := htrimOwnLen
          have hordIdxNd : (ordered.map LayoutV2.Leaf.index).Nodup :=
            hordIdxPerm.nodup_iff.mpr htrimNd
          have hallNd : all.Nodup := windowPaneIds_unique wf live
          have hbindFst : bindings.map Prod.fst = ordered := List.map_fst_zip (by omega)
          have hbindSnd : bindings.map Prod.snd = all := List.map_snd_zip (by omega)
          have hbyFstNd : (byIndex.map Prod.fst).Nodup := by
            have heq : byIndex.map Prod.fst = ordered.map LayoutV2.Leaf.index := by
              simp only [byIndex, List.map_map]
              rw [← hbindFst, List.map_map]; rfl
            rw [heq]; exact hordIdxNd
          let f : Nat → Nat := fun i => (byIndex.lookup i).getD i
          have hfBind : ∀ pair ∈ bindings, f pair.1.index = pair.2 := by
            intro pair hmem
            have hmemBy : (pair.1.index, pair.2) ∈ byIndex :=
              List.mem_map.mpr ⟨pair, hmem, rfl⟩
            have hlu := List.lookup_eq_of_mem_nodup hbyFstNd hmemBy
            simp [f, hlu]
          have hfMap : (ordered.map LayoutV2.Leaf.index).map f = all := by
            rw [← hbindFst, List.map_map, List.map_map]
            calc bindings.map (f ∘ LayoutV2.Leaf.index ∘ Prod.fst)
                = bindings.map Prod.snd := by
                    apply List.map_congr_left
                    intro pair hmem
                    exact hfBind pair hmem
              _ = all := hbindSnd
          have hrootOwnPerm : root.owned.Perm all := by
            have h1 : root.owned = trimmed.owned.map f := by
              change (trimmed.repairRoot.mapIds f).owned = trimmed.owned.map f
              rw [Floating.Tree.mapIds_owned, repairRoot_owned]
            rw [h1, ← hfMap]
            exact hordIdxPerm.symm.map f
          have hrootOwnNd : root.owned.Nodup := hrootOwnPerm.nodup_iff.mpr hallNd
          have hrootBd : root.Bounded :=
            Floating.Tree.mapIds_bounded _ f (repairRoot_bounded htrimBd)
          have hrootPos : root.TiledPos :=
            Floating.Tree.mapIds_tiledPos _ f (repairRoot_tiledPos htrimPos)
          have hrootWf : ∀ c, root.tiles = some c → WF c :=
            Floating.Tree.geometryFits_wf hfits hrootPos
          have hbindFloat : ∀ pair ∈ bindings, pair.1.zindex.isSome = root.isFloat pair.2 := by
            intro pair hmem
            have hordMem : pair.1 ∈ ordered := by
              rw [← hbindFst]; exact List.mem_map.mpr ⟨pair, hmem, rfl⟩
            have hleafMem : pair.1 ∈ leaves := hordPerm.mem_iff.mp hordMem
            obtain ⟨hrecMem, hluSome⟩ := List.mem_filter.mp hleafMem
            have hinitMem : (pair.1.index, pair.1.zindex.isSome) ∈ (parsedMixedTree id parsed).paneClasses := by
              rw [hinitCls]; exact List.mem_map.mpr ⟨pair.1, hrecMem, rfl⟩
            have htrimIdxMem : pair.1.index ∈ trimmed.owned :=
              (Floating.Tree.mem_owned_iff_lookup_isSome trimmed pair.1.index).mpr hluSome
            have htrimPairMem : (pair.1.index, pair.1.zindex.isSome) ∈ trimmed.paneClasses := by
              obtain ⟨q, hqMem, hqFst⟩ := List.mem_map.mp (by rw [← Floating.Tree.owned_eq_classes]; exact htrimIdxMem)
              rcases q with ⟨q1, q2⟩
              dsimp only at hqFst
              subst hqFst
              have hqInInit : (pair.1.index, q2) ∈ (parsedMixedTree id parsed).paneClasses := htrimSub.subset hqMem
              have hinitFstNd : ((parsedMixedTree id parsed).paneClasses.map Prod.fst).Nodup := by
                rw [← Floating.Tree.owned_eq_classes]; exact hinitNd
              have hq1 := List.lookup_eq_of_mem_nodup hinitFstNd hinitMem
              have hq2 := List.lookup_eq_of_mem_nodup hinitFstNd hqInInit
              rw [hq1] at hq2
              have hqEq : pair.1.zindex.isSome = q2 := Option.some.inj hq2
              rw [hqEq]
              exact hqMem
            have hrootPairMem : (pair.2, pair.1.zindex.isSome) ∈ root.paneClasses := by
              have hmap : root.paneClasses = trimmed.paneClasses.map (fun (k, fl) => (f k, fl)) := by
                change (trimmed.repairRoot.mapIds f).paneClasses = _
                rw [Floating.Tree.mapIds_paneClasses, repairRoot_paneClasses]
              rw [hmap, ← hfBind pair hmem]
              exact List.mem_map.mpr ⟨(pair.1.index, pair.1.zindex.isSome), htrimPairMem, rfl⟩
            have hrootFstNd : (root.paneClasses.map Prod.fst).Nodup := by
              rw [← Floating.Tree.owned_eq_classes]; exact hrootOwnNd
            have hluRoot : root.paneClasses.lookup pair.2 = some pair.1.zindex.isSome :=
              List.lookup_eq_of_mem_nodup hrootFstNd hrootPairMem
            have hisFl : root.isFloat pair.2 = (root.paneClasses.lookup pair.2).getD false := by
              unfold Floating.Tree.isFloat Floating.Tree.lookup Floating.Tree.paneClasses
              induction root.leaves with
              | nil => rfl
              | cons e es ih =>
                simp only [List.map_cons, List.lookup]
                cases (pair.2 == e.1) <;> simp [ih]
            rw [hisFl, hluRoot]
            rfl
          have hzOrderPerm : zOrder.Perm all := by
            have hranksSnd : ranks.map Prod.snd = all.filter root.isFloat := by
              have h := filterMap_zindex_snd bindings root.isFloat hbindFloat
              simpa [ranks, hbindSnd] using h
            have hfirst : ((LayoutV2.sortRanks (fun a b => a.1 ≤ b.1) ranks).map Prod.snd).Perm
                (all.filter root.isFloat) := by
              rw [← hranksSnd]
              exact (sortRanks_perm _ ranks).map Prod.snd
            have hlStack : l.zOrder.Perm all := by
              simpa [hshPanes] using hflL.stack l rfl
            have hsecond : (l.zOrder.filter (fun id => !root.isFloat id)).Perm
                (all.filter (fun id => !root.isFloat id)) :=
              hlStack.filter _
            exact (hfirst.append hsecond).trans (perm_filter_partition root.isFloat all)
          let width := (root.tiles.map Cell.sx).getD l.width
          let height := (root.tiles.map Cell.sy).getD l.height
          have hdims : 1 ≤ width ∧ 1 ≤ height := by
            cases ht : root.tiles with
            | none =>
              simpa [width, height, ht] using hflL.dimensions l rfl
            | some c =>
              have hwfC := hrootWf c ht
              simpa [width, height, ht] using ⟨wf_sz_pos c hwfC .lr, wf_sz_pos c hwfC .tb⟩
          let fixed := root.fixOffsets 0 0
          let l' := ({ l with root := fixed, zOrder, width, height, live := none } : Floating.Layout).fixStatus
            (Formats.paneStatus (zoomContext h) st w)
          let focus := LayoutV2.applyFocus w.focus bindings
          try dsimp only
          let cand : Window := { floatWindowWith shell l' with focus }
          have hcandValid : cand.Valid := by
            have hF : focus.LiveIn all :=
              LayoutV2.applyFocus_live (wf.windowsValid w live).activePane (hbindSnd.symm ▸ List.Subset.refl all)
            refine ⟨hshValid.layoutHasPane, hshValid.paneOrder, hshValid.paneCells, ?_,
              LayoutV2.applyFocus_last_nodup (hbindSnd.symm ▸ hallNd), ?_⟩
            · simpa [cand, floatWindowWith, hshPanes, all] using hF.1
            · intro id mem
              simpa [cand, floatWindowWith, hshPanes, all] using hF.2 mem
          have hcandFl : FloatingOK cand := by
            constructor <;> intro stored eq <;> cases eq
            · dsimp only [cand, floatWindowWith, l', Floating.Layout.fixStatus, fixed]
              rw [Floating.Tree.fixOffsets_paneClasses, ← Floating.Tree.owned_eq_classes, hshPanes]
              exact hrootOwnPerm
            · dsimp only [l', Floating.Layout.fixStatus, fixed]
              rw [Floating.Tree.fixOffsets_paneClasses, ← Floating.Tree.owned_eq_classes]
              exact hrootOwnNd
            · dsimp only [cand, floatWindowWith, l', Floating.Layout.fixStatus]
              rw [hshPanes]
              exact hzOrderPerm
            · exact Floating.Tree.fixOffsets_bounded root 0 0 hrootBd
            · intro tree hlv; simp [l', Floating.Layout.fixStatus] at hlv
            · intro c hc
              dsimp only [l', Floating.Layout.fixStatus, fixed] at hc
              rw [Floating.Tree.fixOffsets_tiles] at hc
              exact hrootWf c hc
            · dsimp only [l', Floating.Layout.fixStatus, fixed]
              rw [Floating.Tree.fixOffsets_geometryFits]
              exact hfits
            · exact hdims
          have hstProps := stampFocus_full_props saved w cand
          have hwfNext := stampFocus_wellFormed saved w cand wfSaved
          have hchValid := stampFocus_valid saved w cand hcandValid
          have hchFl := stampFocus_floatingOK saved w cand hcandFl
          have hshMemNext : shell ∈ (stampFocus saved w cand).1.windows := by
            rw [hstProps.1]; exact shellMemSaved
          have hpr := replace_metadata_of_mem (w := (stampFocus saved w cand).2)
            hwfNext hshMemNext (by simpa [cand, floatWindowWith] using hstProps.2.2.1)
            hchValid (by simpa [cand, floatWindowWith] using hstProps.2.2.2.2.2.2.2)
            (by simpa [cand, floatWindowWith] using congrArg Layout.root hstProps.2.2.2.1.symm)
          refine ⟨hpr.wf hwfNext, ?_, ?_, ?_⟩
          · intro u hu
            obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
            change (if old.id == (stampFocus saved w cand).2.id then (stampFocus saved w cand).2 else old) = u at eq
            split at eq
            · exact eq ▸ hchFl
            · subst eq; rw [hstProps.1] at oldMem; exact savedFl old oldMem
          · intro u hu
            obtain ⟨old, oldMem, eq⟩ := List.mem_map.mp hu
            change (if old.id == (stampFocus saved w cand).2.id then (stampFocus saved w cand).2 else old) = u at eq
            split at eq
            · subst eq
              intro cache hit
              rw [hstProps.2.2.2.2.1] at hit
              simp [cand, floatWindowWith, hshZoom] at hit
            · subst eq
              rw [hstProps.1] at oldMem
              exact zoomOK_options_frame rfl hstProps.2.1.symm (savedZoom old oldMem)
          · exact hpr.geometry.allTiled (by intro u hu; rw [hstProps.1] at hu; exact savedTiled u hu)

end Tmuxspec.Server.Panes
