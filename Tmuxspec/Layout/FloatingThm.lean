import Tmuxspec.Layout.FloatingEdit

namespace Tmuxspec.Floating

set_option maxHeartbeats 3000000

mutual
theorem Tree.tiles_editFloat (t : Tree) (id : Nat) (f : Rect → Rect) :
    (t.editFloat id f).tiles = t.tiles := by
  cases t with
  | pane key r floating =>
    cases floating <;> simp [editFloat, tiles]
  | node d r cs =>
    simp [editFloat, tiles, tilesList_editFloats cs id f]
theorem Tree.tilesList_editFloats (cs : List Tree) (id : Nat) (f : Rect → Rect) :
    tilesList (editFloats cs id f) = tilesList cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [editFloats, tilesList, tiles_editFloat c id f, tilesList_editFloats cs id f]
end

theorem Layout.tiles_edit (l : Layout) (id : Nat) (r : Rect) :
    (l.edit id r).root.tiles = l.root.tiles :=
  l.root.tiles_editFloat id (fun _ => r)

theorem Layout.tiles_reorder (l : Layout) (order : List Nat) :
    (l.reorder order).root.tiles = l.root.tiles := rfl

theorem Layout.tiles_fix (l : Layout) : l.fix.root.tiles = l.root.tiles := rfl

mutual
theorem Tree.tiles_fromCell (c : Cell) (x y : Nat) :
    (fromCell x y c).tiles = c.layoutCompat := by
  cases c with
  | pane id w h => rfl
  | node d w h cs =>
    simp [fromCell, tiles, Cell.layoutCompat, tilesList_fromCells cs d x y] <;> rfl
theorem Tree.tilesList_fromCells (cs : List Cell) (d : Dir) (x y : Nat) :
    tilesList (fromCells d x y cs) = Cell.layoutCompatList cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [fromCells, tilesList, Cell.layoutCompatList, tiles_fromCell c x y,
      tilesList_fromCells cs d (stepX d x c) (stepY d y c)]
end

theorem Tree.fromCells_empty (cs : List Cell) (d : Dir) (x y : Nat) :
    (fromCells d x y cs).isEmpty = cs.isEmpty := by cases cs <;> rfl

mutual
theorem Tree.render_fromCell (c : Cell) (x y : Nat) (ids order : List Nat) (f : Focus) (base : Nat) :
    (fromCell x y c).render ids order f base =
      (LayoutV2.snapshot ids f base x y c).map LayoutV2.Snapshot.render := by
  cases c with
  | pane id w h =>
    simp only [fromCell, render, LayoutV2.snapshot]
    cases ids.idxOf? id <;> simp [Option.map, Option.bind, LayoutV2.Snapshot.render]
  | node d w h cs =>
    simp only [fromCell, render, LayoutV2.snapshot, fromCells_empty cs d x y]
    cases empty : cs.isEmpty
    · simp only [Bool.false_eq_true, ite_false]
      have eq := renderChildren_fromCells cs d x y ids order f base
      rw [eq]
      cases LayoutV2.snapshotList ids f base d x y cs <;> cases d <;> rfl
    · rfl
theorem Tree.renderChildren_fromCells (cs : List Cell) (d : Dir) (x y : Nat)
    (ids order : List Nat) (f : Focus) (base : Nat) :
    renderChildren ids order f base (fromCells d x y cs) =
      (LayoutV2.snapshotList ids f base d x y cs).map LayoutV2.Snapshot.renderList := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [fromCells, renderChildren, render_fromCell c x y ids order f base,
      renderChildren_fromCells cs d (stepX d x c) (stepY d y c) ids order f base,
      LayoutV2.snapshotList]
    cases one : LayoutV2.snapshot ids f base x y c <;>
      cases rest : LayoutV2.snapshotList ids f base d (stepX d x c) (stepY d y c) cs
    all_goals try rfl
    rename_i a rows
    have emptiness : (fromCells d (stepX d x c) (stepY d y c) cs).isEmpty = rows.isEmpty := by
      cases cs with
      | nil => simp [LayoutV2.snapshotList] at rest; cases rest; rfl
      | cons head tail =>
        simp only [fromCells, List.isEmpty_cons]
        simp only [LayoutV2.snapshotList] at rest
        cases hs : LayoutV2.snapshot ids f base (stepX d x c) (stepY d y c) head <;>
          cases ht : LayoutV2.snapshotList ids f base d (stepX d (stepX d x c) head)
            (stepY d (stepY d y c) head) tail <;>
          simp [hs, ht] at rest
        subst rows
        rfl
    simp [Option.map, Option.bind, LayoutV2.Snapshot.renderList, emptiness]
end

theorem Tree.printV2_fromCell (c : Cell)
    (indices zOrder : List Nat) (focus : Focus) (base : Nat) :
    (fromCell 0 0 c).printV2 indices zOrder focus base =
      (LayoutV2.snapshot indices focus base 0 0 c).map (fun snap =>
        String.ofList ("{\"V\":2,\"L\":".toList ++ snap.render ++ ['}'])) := by
  simp only [printV2, render_fromCell, Option.map_map]
  congr

def Tree.paneClasses (t : Tree) : List (Nat × Bool) :=
  t.leaves.map fun (id, _, floating) => (id, floating)

mutual
theorem Tree.classes_editFloat (t : Tree) (id : Nat) (f : Rect → Rect) :
    (t.editFloat id f).paneClasses = t.paneClasses := by
  cases t with
  | pane key r floating => simp [paneClasses, editFloat, leaves]
  | node d r cs => exact classes_editFloats cs id f
theorem Tree.classes_editFloats (cs : List Tree) (id : Nat) (f : Rect → Rect) :
    (leavesList (editFloats cs id f)).map (fun (key, _, floating) => (key, floating)) =
      (leavesList cs).map (fun (key, _, floating) => (key, floating)) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [editFloats, leavesList, List.map_append]
    rw [classes_editFloats cs id f]
    exact congrArg (· ++ _) (classes_editFloat c id f)
end

def Tree.Bounded (t : Tree) : Prop :=
  ∀ p ∈ t.leaves, p.2.2 = true →
    0 < p.2.1.w ∧ p.2.1.w < 4294967296 ∧
    0 < p.2.1.h ∧ p.2.1.h < 4294967296

def FloatSize (r : Rect) : Prop :=
  0 < r.w ∧ r.w < 4294967296 ∧ 0 < r.h ∧ r.h < 4294967296

theorem Tree.lookup_mem {t : Tree} {id : Nat} {r : Rect} {floating : Bool}
    (found : t.lookup id = some (r, floating)) : (id, r, floating) ∈ t.leaves := by
  unfold Tree.lookup at found
  obtain ⟨first, last, eq, _⟩ := List.lookup_eq_some_iff.mp found
  rw [eq]
  simp

theorem Tree.lookup_bounded {t : Tree} {id : Nat} {r : Rect}
    (bounds : t.Bounded) (found : t.lookup id = some (r, true)) : FloatSize r :=
  bounds _ (lookup_mem found) rfl

mutual
theorem Tree.bounded_editFloat (t : Tree) (id : Nat) (f : Rect → Rect)
    (valid : t.Bounded) (bounds : ∀ r, FloatSize r → FloatSize (f r)) :
    (t.editFloat id f).Bounded := by
  cases t with
  | pane key r floating =>
    intro p mem hp
    simp only [editFloat, leaves, List.mem_singleton] at mem
    subst p
    have geom := valid (key, r, floating) (by simp [leaves]) hp
    change FloatSize (if floating && key == id then f r else r)
    split
    · exact bounds r geom
    · exact geom
  | node d r cs =>
    exact bounded_editFloats cs id f (fun p hp => valid p hp) bounds
theorem Tree.bounded_editFloats (cs : List Tree) (id : Nat) (f : Rect → Rect)
    (valid : ∀ p ∈ leavesList cs, p.2.2 = true → FloatSize p.2.1)
    (bounds : ∀ r, FloatSize r → FloatSize (f r)) :
    ∀ p ∈ leavesList (editFloats cs id f), p.2.2 = true → FloatSize p.2.1 := by
  cases cs with
  | nil => simp [editFloats, leavesList]
  | cons c cs =>
    intro p hp flag
    simp only [editFloats, leavesList, List.mem_append] at hp
    rcases hp with hp | hp
    · exact bounded_editFloat c id f
        (fun q hq => valid q (List.mem_append_left _ hq)) bounds p hp flag
    · exact bounded_editFloats cs id f
        (fun q hq => valid q (List.mem_append_right _ hq)) bounds p hp flag
end

theorem moveInOrder_perm (xs : List Nat) (id pos : Nat) (live : id ∈ xs) :
    (moveInOrder xs id pos).Perm xs := by
  unfold moveInOrder
  refine (List.perm_middle).trans ?_
  rw [List.take_append_drop]
  exact (List.perm_cons_erase live).symm

theorem Layout.insertRank_perm (l : Layout) (id rank : Nat) (live : id ∈ l.zOrder) :
    (l.insertRank id rank).Perm l.zOrder :=
  moveInOrder_perm _ _ _ live

theorem Layout.namedOrder_perm (l : Layout) (id : Nat) (name : String) (order : List Nat)
    (live : id ∈ l.zOrder) (result : l.namedOrder id name = some order) :
    order.Perm l.zOrder := by
  unfold namedOrder at result
  repeat' split at result
  all_goals
    first
    | contradiction
    | injection result with eq
      subst order
      repeat' first | exact moveInOrder_perm _ _ _ live | exact insertRank_perm _ _ _ live |
        exact List.Perm.refl _ | split

theorem Layout.insertRankWith_perm (l : Layout) (visible : Tree) (id rank : Nat)
    (live : id ∈ l.zOrder) : (l.insertRankWith visible id rank).Perm l.zOrder :=
  moveInOrder_perm _ _ _ live

theorem Layout.namedOrderWith_perm (l : Layout) (visible : Tree) (id : Nat) (name : String)
    (order : List Nat) (live : id ∈ l.zOrder)
    (result : l.namedOrderWith visible id name = some order) :
    order.Perm l.zOrder := by
  unfold namedOrderWith at result
  repeat' split at result
  all_goals
    first
    | contradiction
    | injection result with eq
      subst order
      cases ((l.zOrder.take (l.zOrder.idxOf id)).zipIdx.filter
        (fun x => (visible.lookup x.1).isSome)).getLast?.map Prod.snd <;>
      cases (((l.zOrder.drop (l.zOrder.idxOf id + 1)).zipIdx.filter
        (fun x => (visible.lookup x.1).isSome)).head?.bind
        fun x => if visible.isFloat x.1 then some (l.zOrder.idxOf id + 1 + x.2) else none) <;>
      repeat' first | exact moveInOrder_perm _ _ _ live | exact insertRank_perm _ _ _ live |
        exact List.Perm.refl _

theorem Tree.printV2_floatingLeaf {id base index rank : Nat} {r : Rect}
    {indices order : List Nat} {focus : Focus}
    (indexed : indices.idxOf? id = some index)
    (stacked : order.idxOf? id = some rank) :
    (Tree.pane id r true).render indices order focus base =
      some (LayoutV2.header 'p' r ++ LayoutV2.renderMark (LayoutV2.paneMark focus id) ++
        ",\"i\":".toList ++ Nat.toDigits 10 (base + index) ++
        ",\"z\":".toList ++ Nat.toDigits 10 rank ++
        ",\"I\":\"%".toList ++ Nat.toDigits 10 id ++ "\"}".toList) := by
  simp [Tree.render, indexed, stacked, Option.bind, Option.map, List.append_assoc]

mutual
theorem Tree.insertAfter_keeps_tiles {t out : Tree} {id new : Nat} {r : Rect}
    (inserted : t.insertAfter id (.pane new r true) = some out) :
    out.tiles = t.tiles := by
  cases t with
  | pane key geometry floating =>
    simp only [insertAfter] at inserted
    split at inserted
    · cases inserted
      cases floating <;> rfl
    · contradiction
  | node d geometry children =>
    simp only [insertAfter] at inserted
    cases result : insertAfterChild children id (.pane new r true) with
    | none => simp [result] at inserted
    | some cs =>
      simp only [result, Option.map_some, Option.some.injEq] at inserted
      subst out
      simp [tiles, insertAfterChild_keeps_tiles result]
theorem Tree.insertAfterChild_keeps_tiles {cs out : List Tree} {id new : Nat} {r : Rect}
    (inserted : insertAfterChild cs id (.pane new r true) = some out) :
    tilesList out = tilesList cs := by
  cases cs with
  | nil => simp [insertAfterChild] at inserted
  | cons c cs =>
    cases c with
    | pane key geometry floating =>
      simp only [insertAfterChild] at inserted
      split at inserted
      · cases inserted
        simp [tilesList, tiles]
      · cases rest : insertAfterChild cs id (.pane new r true) with
        | none => simp [rest] at inserted
        | some children =>
          simp only [rest, Option.map_some, Option.some.injEq] at inserted
          subst out
          simp [tilesList, insertAfterChild_keeps_tiles rest]
    | node d geometry children =>
      simp only [insertAfterChild, insertAfter] at inserted
      cases branch : insertAfterChild children id (.pane new r true) with
      | some kids =>
        simp only [branch, Option.map_some, Option.some.injEq] at inserted
        subst out
        simp [tilesList, tiles, insertAfterChild_keeps_tiles branch]
      | none =>
        cases rest : insertAfterChild cs id (.pane new r true) with
        | none => simp [branch, rest] at inserted
        | some kids =>
          simp only [branch, rest, Option.map_none, Option.map_some, Option.some.injEq] at inserted
          subst out
          simp [tilesList, insertAfterChild_keeps_tiles rest]
end

theorem Tree.insertFloat_keeps_tiles (t : Tree) (id new : Nat) (r : Rect) :
    ((t.insertAfter id (.pane new r true)).getD t).tiles = t.tiles := by
  cases outcome : t.insertAfter id (.pane new r true) with
  | none => rfl
  | some out => exact insertAfter_keeps_tiles outcome

mutual
theorem Tree.leaves_fromCell (c : Cell) (x y : Nat) :
    (fromCell x y c).leaves = (c.panes x y).map (fun (id, geometry) => (id, geometry, false)) := by
  cases c with
  | pane id w h => rfl
  | node d w h cs => exact leaves_fromCells cs d x y
theorem Tree.leaves_fromCells (cs : List Cell) (d : Dir) (x y : Nat) :
    leavesList (fromCells d x y cs) =
      (Cell.panesList d x y cs).map (fun (id, geometry) => (id, geometry, false)) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp only [fromCells, leavesList, Cell.panesList, List.map_append,
      leaves_fromCell c x y, leaves_fromCells cs d (stepX d x c) (stepY d y c)]
end

theorem moveAppendToEnd {α : Type} {a a' b c : List α}
    (h : a'.Perm (a ++ b)) :
    (a' ++ c).Perm ((a ++ c) ++ b) := by
  have base := h.append_right c
  have tail := (List.perm_append_comm (l₁ := b) (l₂ := c)).append_left a
  simpa only [List.append_assoc] using base.trans (by simpa only [List.append_assoc] using tail)

mutual
theorem Tree.insertAfter_leaves {t out leaf : Tree} {id : Nat}
    (inserted : t.insertAfter id leaf = some out) :
    out.leaves.Perm (t.leaves ++ leaf.leaves) := by
  cases t with
  | pane key g f =>
    simp only [insertAfter] at inserted
    split at inserted
    · cases inserted
      simp [leaves, leavesList]
    · contradiction
  | node d g cs =>
    simp only [insertAfter] at inserted
    cases result : insertAfterChild cs id leaf with
    | none => simp [result] at inserted
    | some changed =>
      simp only [result, Option.map_some, Option.some.injEq] at inserted
      subst out
      exact insertAfterChild_leaves result
theorem Tree.insertAfterChild_leaves {cs out : List Tree} {leaf : Tree} {id : Nat}
    (inserted : insertAfterChild cs id leaf = some out) :
    (leavesList out).Perm (leavesList cs ++ leaf.leaves) := by
  cases cs with
  | nil => simp [insertAfterChild] at inserted
  | cons c cs =>
    cases c with
    | pane key g f =>
      simp only [insertAfterChild] at inserted
      split at inserted
      · cases inserted
        have h := (List.perm_append_comm (l₁ := leaf.leaves) (l₂ := leavesList cs)).append_left
          (Tree.pane key g f).leaves
        simpa only [leavesList, List.append_assoc] using h
      · cases rest : insertAfterChild cs id leaf with
        | none => simp [rest] at inserted
        | some changed =>
          simp only [rest, Option.map_some, Option.some.injEq] at inserted
          subst out
          simpa only [leavesList, List.append_assoc] using
            (insertAfterChild_leaves rest).append_left (Tree.pane key g f).leaves
    | node d g children =>
      simp only [insertAfterChild, insertAfter] at inserted
      cases inside : insertAfterChild children id leaf with
      | some kids =>
        simp only [inside, Option.map_some, Option.some.injEq] at inserted
        subst out
        exact moveAppendToEnd (insertAfterChild_leaves inside)
      | none =>
        cases rest : insertAfterChild cs id leaf with
        | none => simp [inside, rest] at inserted
        | some kids =>
          simp only [inside, rest, Option.map_none, Option.map_some, Option.some.injEq] at inserted
          subst out
          simpa only [leavesList, List.append_assoc] using
            (insertAfterChild_leaves rest).append_left (Tree.node d g children).leaves
end

theorem Tree.insertAfter_bounded {t out : Tree} {id new : Nat} {r : Rect}
    (inserted : t.insertAfter id (.pane new r true) = some out)
    (before : t.Bounded) (size : FloatSize r) : out.Bounded := by
  intro p mem floating
  have source := (insertAfter_leaves inserted).mem_iff.mp mem
  rcases List.mem_append.mp source with old | extra
  · exact before p old floating
  · simp only [leaves, List.mem_singleton] at extra
    subst p
    exact size

def Tree.owned (t : Tree) : List Nat := t.leaves.map Prod.fst

mutual
theorem Tree.extract_has_pane {t out : Tree} {id : Nat} {replacement : Option Rect}
    {root : Bool} (taken : t.extract id replacement root = some out) :
    id ∈ t.owned := by
  cases t with
  | pane key geom floating =>
    simp only [extract] at taken
    split at taken
    · rename_i valid
      have matchKey := (Bool.and_eq_true_iff.mp valid).1
      have eq := beq_iff_eq.mp matchKey
      simp [owned, leaves, eq]
    · contradiction
  | node d geom cs =>
    simp only [extract] at taken
    cases result : extractChildren cs [] d id replacement with
    | none => simp [result] at taken
    | some out => exact extractChildren_has_pane result
theorem Tree.extractChildren_has_pane {cs past produced : List Tree} {axis : Dir} {id : Nat}
    {replacement : Option Rect} {newEmpty : Bool}
    (taken : extractChildren cs past axis id replacement = some (produced, newEmpty)) :
    id ∈ (leavesList cs).map Prod.fst := by
  cases cs with
  | nil => simp [extractChildren] at taken
  | cons c cs =>
    simp only [extractChildren] at taken
    split at taken
    · rename_i key
      cases c with
      | pane owner geom floating =>
        have same : owner = id := by simpa [isPane] using key
        simp [leavesList, leaves, same]
      | node d geom children => simp [isPane] at key
    · cases result : extract c id replacement false with
      | some changed =>
        exact List.mem_map.mpr (by
          obtain ⟨pair, mem, eq⟩ := List.mem_map.mp (extract_has_pane result)
          exact ⟨pair, List.mem_append_left _ mem, eq⟩)
      | none =>
        simp only [result] at taken
        obtain ⟨pair, mem, eq⟩ := List.mem_map.mp (extractChildren_has_pane taken)
        exact List.mem_map.mpr ⟨pair, List.mem_append_right _ mem, eq⟩
end

theorem Tree.floatPane_has_pane {t out : Tree} {id : Nat} {r : Rect}
    (floated : t.floatPane id r = some out) : id ∈ t.owned := by
  unfold floatPane at floated
  obtain ⟨old, found, _⟩ := Option.map_eq_some_iff.mp floated
  exact extract_has_pane found

theorem Tree.owned_eq_classes (t : Tree) : t.owned = t.paneClasses.map Prod.fst := by
  simp [owned, paneClasses, List.map_map, Function.comp_def]

end Tmuxspec.Floating
