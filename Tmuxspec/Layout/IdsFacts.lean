import Tmuxspec.Layout.PresetWf
import Tmuxspec.Layout.Shape

namespace Tmuxspec

open Cell

namespace LayoutIds

variable {extra : Nat}

abbrev idsList (cs : List Cell) : List Nat := cs.flatMap Cell.paneIds

@[simp] theorem ids_pane (id sx sy : Nat) : (pane id sx sy).paneIds = [id] := rfl

mutual
theorem ids_at (c : Cell) (x y : Nat) : (c.panes x y).map Prod.fst = c.paneIds := by
  cases c with
  | pane => rfl
  | node d sx sy cs => exact (idsList_at d x y cs).trans (idsList_at d 0 0 cs).symm
theorem idsList_at (d : Dir) (x y : Nat) (cs : List Cell) :
    (panesList d x y cs).map Prod.fst = idsList cs := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [panesList, ids_at c, idsList_at d _ _ cs]
end

@[simp] theorem ids_node (d : Dir) (sx sy : Nat) (cs : List Cell) :
    (node d sx sy cs).paneIds = idsList cs := idsList_at d 0 0 cs

@[simp] theorem ids_resz (t : Dir) (f : Nat → Nat) (c : Cell) :
    (c.resz t f).paneIds = c.paneIds := by cases c <;> cases t <;> rfl

def shapeIds : Shape → List Nat
  | .pane id => [id]
  | .node _ children => children.flatMap shapeIds

theorem shape_ids (c : Cell) : shapeIds c.shape = c.paneIds := by
  induction c using Cell.induct with
  | hp => simp [shape, shapeIds]
  | hn d sx sy cs ih =>
    rw [ids_node, shape, shapeIds]
    induction cs with
    | nil => rfl
    | cons c cs tail => simp [shapes, ih c (by simp), tail (fun x hx => ih x (by simp [hx]))]

theorem ids_of_shape {c r : Cell} (h : r.shape = c.shape) : r.paneIds = c.paneIds := by
  simpa only [shape_ids] using congrArg shapeIds h

@[simp] theorem ids_refit (l : Layout) : (l.refit extra).root.paneIds = l.root.paneIds :=
  ids_of_shape (Layout.refit_shape l)

@[simp] theorem ids_collapse (d : Dir) (sx sy : Nat) (cs : List Cell) :
    (collapse d sx sy cs).paneIds = idsList cs := by
  cases cs with
  | nil => rfl
  | cons c cs => cases cs <;> simp [collapse]

theorem ids_grow1 (t : Dir) (c : Cell) : (c.grow1 t).paneIds = c.paneIds := by
  induction c using Cell.induct with
  | hp => simp [grow1]
  | hn d sx sy cs ih =>
    simp only [grow1, ids_node, ids_resz]
    split
    · cases cs with
      | nil => rfl
      | cons c cs => simp [growFirst, ih c (by simp)]
    · rw [growAll_eq]
      simp only [List.flatMap_map]
      induction cs with
      | nil => rfl
      | cons c cs ht => simp [ih c (by simp), ht (fun q hq => ih q (by simp [hq]))]

theorem ids_growPass (t : Dir) (k : Nat) (cs : List Cell) :
    idsList (growPass t k cs).2 = idsList cs := by
  induction cs generalizing k with
  | nil => cases k <;> rfl
  | cons c cs ih => cases k <;> simp [growPass, ids_grow1, ih]

theorem ids_growLoop (t : Dir) (fuel k : Nat) (cs : List Cell) :
    idsList (growLoop t fuel k cs) = idsList cs := by
  induction fuel generalizing k cs with
  | zero => rfl
  | succ f ih => simp only [growLoop]; split <;> simp [ih, ids_growPass]

@[simp] theorem ids_grow (t : Dir) (k : Nat) (c : Cell) : (c.grow t k).paneIds = c.paneIds := by
  induction c using Cell.induct with
  | hp => simp [grow]
  | hn d sx sy cs ih =>
    simp only [grow, ids_resz, ids_node]
    split
    · exact ids_growLoop _ _ _ _
    · rw [growEach_eq]
      simp only [List.flatMap_map]
      induction cs with
      | nil => rfl
      | cons c cs ht => simp [ih c (by simp), ht (fun q hq => ih q (by simp [hq]))]

theorem splitLeaf_ids {new : Nat} {t : Dir} {before : Bool} {size : Option Size}
    {c : Cell} {p : Cell × Cell} (h : splitLeaf new t before size c = some p) :
    List.Perm (p.1.paneIds ++ p.2.paneIds) (new :: c.paneIds) := by
  cases c with
  | node => simp [splitLeaf] at h
  | pane id sx sy =>
    simp only [splitLeaf] at h
    split at h
    · contradiction
    · cases h
      cases before <;> simp [List.Perm.swap]

mutual
theorem split_ids {new target : Nat} {t : Dir} {before : Bool} {size : Option Size}
    (c : Cell) {r : Cell} (h : split new target t before size c = some r) :
    List.Perm r.paneIds (new :: c.paneIds) := by
  cases c with
  | pane id sx sy =>
    simp only [split] at h
    split at h
    · cases he : splitLeaf new t before size (pane id sx sy) with
      | none => simp [he] at h
      | some p =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst r
        simpa using splitLeaf_ids he
    · contradiction
  | node d sx sy cs =>
    cases he : splitList new target t before size d cs with
    | none => simp [split, he] at h
    | some rs =>
      simp only [split, he, Option.map_some, Option.some.injEq] at h
      subst r
      simpa using splitList_ids cs he
theorem splitList_ids {new target : Nat} {t : Dir} {before : Bool} {size : Option Size}
    {d : Dir} (cs : List Cell) {rs : List Cell}
    (h : splitList new target t before size d cs = some rs) :
    List.Perm (idsList rs) (new :: idsList cs) := by
  cases cs with
  | nil => simp [splitList] at h
  | cons c cs =>
    simp only [splitList] at h
    split at h
    · cases he : splitLeaf new t before size c with
      | none => simp [he] at h
      | some p =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst rs
        simpa [List.append_assoc] using (splitLeaf_ids he).append_right (idsList cs)
    · cases he : split new target t before size c with
      | some r =>
        simp only [he, Option.some.injEq] at h
        subst rs
        simpa using (split_ids c he).append_right (idsList cs)
      | none =>
        cases ht : splitList new target t before size d cs with
        | none => simp [he, ht] at h
        | some rs' =>
          simp only [he, ht, Option.map_some, Option.some.injEq] at h
          subst rs
          simpa using ((splitList_ids cs ht).append_left c.paneIds).trans
            (List.perm_middle : List.Perm (c.paneIds ++ new :: idsList cs)
              (new :: c.paneIds ++ idsList cs))
end

mutual
theorem refitTo_ids {x y : Nat} (c : Cell) {r : Cell}
    (h : c.refitTo extra x y = some r) : r.paneIds = c.paneIds := by
  cases c with
  | pane id sx sy => cases h; rfl
  | node d sx sy cs =>
    cases he : refitList extra d (pick d.flip x y) (span d cs - 1) (pick d x y) cs.length
        (pick d x y) cs with
    | none => simp [refitTo, he] at h
    | some rs =>
      simp only [refitTo, he, Option.map_some, Option.some.injEq] at h
      subst r
      simpa using refitList_ids cs he
theorem refitList_ids {d : Dir} {cross prev size count available : Nat} (cs : List Cell)
    {rs : List Cell} (h : refitList extra d cross prev size count available cs = some rs) :
    idsList rs = idsList cs := by
  cases cs with
  | nil => cases h; rfl
  | cons c cs =>
    simp only [refitList] at h
    split at h
    · contradiction
    · split at h
      · rename_i r rs' he ht
        cases h
        have hf : r.paneIds = c.paneIds := by
          cases d <;> exact refitTo_ids c he
        simp [hf, refitList_ids cs ht]
      · contradiction
end

theorem refitTo_node {x y : Nat} {d : Dir} {sx sy : Nat} {cs : List Cell} {r : Cell}
    (h : (node d sx sy cs).refitTo extra x y = some r) :
    idsList r.cells = r.paneIds := by
  cases he : refitList extra d (pick d.flip x y) (span d cs - 1) (pick d x y) cs.length
      (pick d x y) cs with
  | none => simp [refitTo, he] at h
  | some rs =>
    simp only [refitTo, he, Option.map_some, Option.some.injEq] at h
    subst r
    exact ids_node _ _ _ _ |>.symm

theorem splitFull_ids {new : Nat} {t : Dir} {before : Bool} {size : Option Size} (c : Cell)
    {r : Cell} (h : splitFull extra new t before size c = .done r) :
    List.Perm r.paneIds (new :: c.paneIds) := by
  cases before <;> simp only [splitFull, splitFullWith, id, Bool.false_eq_true, ↓reduceIte] at h
  all_goals
    split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · rename_i old he
          have hf := refitTo_ids c he
          split at h
          · rename_i hdir
            cases h
            have hold : idsList old.cells = c.paneIds := by
              rw [← hf]
              cases c with
              | pane => simp [dirIs] at hdir
              | node => exact refitTo_node he
            simp [hold]
          · cases h
            first | simp [hf] | simp [hf, List.Perm.swap]

theorem killChild_ids {target : Nat} {d : Dir} (cs : List Cell) {rs : List Cell}
    (h : killChild target d cs = some rs) : (idsList rs).Sublist (idsList cs) := by
  match cs with
  | [] | [_] => simp [killChild] at h
  | a :: b :: cs =>
    simp only [killChild] at h
    split at h
    · cases h
      simp
    · split at h
      · cases h
        simp
      · cases ht : killChild target d (b :: cs) with
        | none => simp [ht] at h
        | some rs' =>
          simp only [ht, Option.map_some, Option.some.injEq] at h
          subst rs
          simpa using (killChild_ids (b :: cs) ht).append_left a.paneIds

mutual
theorem kill_ids {target : Nat} (c : Cell) {r : Cell} (h : kill target c = some r) :
    r.paneIds.Sublist c.paneIds := by
  cases c with
  | pane => simp [kill] at h
  | node d sx sy cs =>
    simp only [kill] at h
    split at h
    · rename_i rs he
      cases h
      simpa using killChild_ids cs he
    · cases he : killList target cs with
      | none => simp [he] at h
      | some rs =>
        simp only [he, Option.map_some, Option.some.injEq] at h
        subst r
        simpa using killList_ids cs he
theorem killList_ids {target : Nat} (cs : List Cell) {rs : List Cell}
    (h : killList target cs = some rs) : (idsList rs).Sublist (idsList cs) := by
  cases cs with
  | nil => simp [killList] at h
  | cons c cs =>
    simp only [killList] at h
    split at h
    · rename_i r he
      cases h
      simpa using (kill_ids c he).append_right (idsList cs)
    · cases ht : killList target cs with
      | none => simp [ht] at h
      | some rs' =>
        simp only [ht, Option.map_some, Option.some.injEq] at h
        subst rs
        simpa using (killList_ids cs ht).append_left c.paneIds
end

theorem ids_spreadTo (d : Dir) (size : Nat) (c : Cell) :
    (c.spreadTo d size extra).paneIds = c.paneIds := by
  unfold spreadTo
  split
  · exact ids_grow _ _ _
  · exact ids_of_shape (Cell.shape_shrink _ _ _)

theorem ids_spreadSizes (d : Dir) (each rest : Nat) (cs : List Cell) :
    idsList (spreadSizes d each rest cs extra) = idsList cs := by
  induction cs generalizing rest with
  | nil => simp [spreadSizes]
  | cons c cs ih =>
    simp only [spreadSizes]
    split <;> simp [ids_spreadTo, ih]

theorem spreadPlan_ids {d : Dir} {size : Nat} {cs rs : List Cell}
    (h : spreadPlan d size cs extra = some rs) : idsList rs = idsList cs := by
  simp only [spreadPlan] at h
  split at h
  · cases h; rfl
  · split at h
    · contradiction
    · cases h; exact ids_spreadSizes _ _ _ _

theorem spreadCell_ids {d : Dir} {size : Nat} {cs rs : List Cell}
    (h : spreadCell d size cs extra = .changed rs) : idsList rs = idsList cs := by
  simp only [spreadCell] at h
  split at h
  · contradiction
  · rename_i balanced he
    split at h
    · contradiction
    · cases h
      exact spreadPlan_ids he

mutual
theorem spread_ids {target : Nat} (c : Cell) {r : Cell}
    (h : spreadOut target c extra = .changed r) : r.paneIds = c.paneIds := by
  cases c with
  | pane id sx sy => by_cases he : target = id <;> simp [spreadOut, he] at h
  | node d sx sy cs =>
    simp only [spreadOut] at h
    split at h
    · contradiction
    · rename_i rs he
      cases h
      simpa using spreadList_ids cs he
    · contradiction
    · split at h
      · rename_i rs he
        cases h
        simpa using spreadCell_ids he
      · contradiction
      · contradiction
theorem spreadList_ids {target : Nat} (cs : List Cell) {rs : List Cell}
    (h : spreadOutList target cs extra = .changed rs) : idsList rs = idsList cs := by
  cases cs with
  | nil => simp [spreadOutList] at h
  | cons c cs =>
    simp only [spreadOutList] at h
    split at h
    · contradiction
    · contradiction
    · rename_i r he
      cases h
      simp [spread_ids c he]
    · split at h
      · rename_i rs' ht
        cases h
        simp [spreadList_ids cs ht]
      · contradiction
      · contradiction
      · contradiction
end

@[simp] private theorem ids_axisPane (d : Dir) (size cross id : Nat) :
    (axisPane d size cross id).paneIds = [id] := rfl

@[simp] private theorem ids_axisNode (d : Dir) (size cross : Nat) (cs : List Cell) :
    (axisNode d size cross cs).paneIds = idsList cs := ids_node _ _ _ _

theorem arrangeLeaves_ids {d : Dir} {size cross initial : Nat} {ids : List Nat}
    {r : Cell} (h : Preset.arrangeLeaves d size cross initial ids = some r) : r.paneIds = ids := by
  simp only [Preset.arrangeLeaves] at h
  cases he : spreadPlan d size (ids.map (axisPane d initial cross)) with
  | none => simp [he] at h
  | some cs =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst r
    have hi : idsList (ids.map (axisPane d initial cross)) = ids := by
      induction ids with
      | nil => rfl
      | cons id ids ih => simp_all [List.flatMap_map]
    simpa [hi] using spreadPlan_ids he

theorem mainOther_ids {d : Dir} {cross secondary : Nat} {ids : List Nat} {r : Cell}
    (h : Preset.mainOther d cross secondary ids = some r) : r.paneIds = ids := by
  cases ids with
  | nil => exact arrangeLeaves_ids h
  | cons id ids =>
    cases ids with
    | nil => cases h; rfl
    | cons next ids => exact arrangeLeaves_ids h

theorem main_ids {d : Dir} {side : Preset.MainSide} {root : Cell} {id : Nat}
    {ids : List Nat} {opts : Preset.Options} {r : Cell}
    (h : Preset.main d side root id ids opts = some r) :
    List.Perm r.paneIds (id :: ids) := by
  simp only [Preset.main] at h
  cases he : Preset.mainOther d (max (Preset.minimumSpan ids.length) (root.sz d.flip))
    (Preset.mainSizes d (root.sz d) opts).2 ids with
  | none => simp [he] at h
  | some minor =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst r
    cases side <;> simp [Preset.mainChildren, mainOther_ids he]

theorem gridPanes_ids (width lastWidth height : Nat) (ids : List Nat) :
    idsList (Preset.gridPanes width lastWidth height ids) = ids := by
  induction ids with
  | nil => rfl
  | cons id ids ih => cases ids <;> simp [Preset.gridPanes, ih]

theorem gridRow_ids (sx width height : Nat) (ids : List Nat) :
    (Preset.gridRow sx width height ids).paneIds = ids := by
  cases ids with
  | nil => rfl
  | cons id ids => cases ids <;> simp [Preset.gridRow, gridPanes_ids]

theorem gridRows_ids (sx width height lastHeight columns rows : Nat) (ids : List Nat) :
    (idsList (Preset.gridRows sx width height lastHeight columns rows ids)).Sublist ids := by
  induction rows generalizing ids with
  | zero => simp [Preset.gridRows]
  | succ rows ih =>
    cases ids with
    | nil => simp [Preset.gridRows]
    | cons id ids =>
      simp only [Preset.gridRows, List.flatMap_cons, gridRow_ids]
      simpa using (ih ((id :: ids).drop columns)).append_left ((id :: ids).take columns)

theorem preset_ids {p : Preset} {root : Cell} {ids : List Nat} {opts : Preset.Options} {r : Cell}
    (h : p.select root ids opts = some r) :
    r.paneIds = root.paneIds ∨ ∃ kept, kept.Sublist ids ∧ List.Perm r.paneIds kept := by
  cases ids with
  | nil => cases h; exact Or.inl rfl
  | cons id ids =>
    cases ids with
    | nil => cases h; exact Or.inl rfl
    | cons next ids =>
      right
      cases p with
      | evenHorizontal | evenVertical =>
        exact ⟨_, List.Sublist.refl _, (arrangeLeaves_ids h) ▸ List.Perm.refl _⟩
      | mainHorizontal | mainHorizontalMirrored | mainVertical | mainVerticalMirrored =>
        exact ⟨_, List.Sublist.refl _, main_ids h⟩
      | tiled =>
        simp only [Preset.select] at h
        split at h
        · cases h
          refine ⟨_, ?_, List.Perm.refl _⟩
          unfold Preset.tiledGrid
          cases Preset.shape (id :: next :: ids) opts
          simpa only [ids_node] using gridRows_ids _ _ _ _ _ _ _
        · contradiction

end LayoutIds

end Tmuxspec
