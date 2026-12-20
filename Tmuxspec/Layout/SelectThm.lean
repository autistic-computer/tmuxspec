import Tmuxspec.Layout.Select
import Tmuxspec.Layout.StrThm
import Tmuxspec.Layout.Shape
import Tmuxspec.Layout.AdjustWf

namespace Tmuxspec

open Cell

theorem assigned_size (ids : List Nat) (c : Cell) (d : Dir) :
    (c.assignIds ids).1.sz d = c.sz d := by
  cases c with
  | pane id sx sy => cases ids <;> rfl
  | node d sx sy cs => rfl

theorem assigned_children (cs : List Cell) (ids : List Nat) (d : Dir) (cross : Nat)
    (ih : ∀ c ∈ cs, ∀ ids, WF c → WF (c.assignIds ids).1)
    (hall : ∀ c ∈ cs, WF c ∧ c.sz d.flip = cross) :
    (assignIdsList ids cs).1.length = cs.length ∧
      span d (assignIdsList ids cs).1 = span d cs ∧
      (∀ c ∈ (assignIdsList ids cs).1, WF c ∧ c.sz d.flip = cross) := by
  induction cs generalizing ids with
  | nil => simp [assignIdsList]
  | cons c cs hcs =>
    have hc := hall c (by simp)
    have ht := hcs (c.assignIds ids).2 (fun q hq => ih q (by simp [hq]))
      (fun q hq => hall q (by simp [hq]))
    refine ⟨?_, ?_, ?_⟩
    · simp [assignIdsList, ht.1]
    · simp [assignIdsList, assigned_size, ht.2.1]
    · intro q hq
      simp only [assignIdsList, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact ⟨ih c (by simp) ids hc.1, by simpa [assigned_size] using hc.2⟩
      · exact ht.2.2 q hq

theorem wf_assignIds {c : Cell} (h : WF c) (ids : List Nat) :
    WF (c.assignIds ids).1 := by
  induction c using Cell.induct generalizing ids with
  | hp id sx sy =>
    obtain ⟨hs, ht⟩ := wf_pane_iff.mp h
    cases ids <;> exact WF.pane hs ht
  | hn d sx sy cs ih =>
    obtain ⟨hlen, hall, hspan⟩ := wf_node_iff.mp h
    obtain ⟨hlen', hspan', hall'⟩ :=
      assigned_children cs ids d (pick d.flip sx sy) (fun c hc ids h => ih c hc h ids) hall
    exact wf_node_iff.mpr ⟨by rwa [hlen'], hall', by rwa [hspan']⟩

namespace LayoutV1

private theorem grow1_positive (t : Dir) (c : Cell) :
    c.LeavesPositive → (c.grow1 t).LeavesPositive := by
  induction c using Cell.induct with
  | hp id sx sy =>
    cases t <;> simp [grow1, resz, leavesPositive_pane_iff] <;> omega
  | hn d sx sy cs ih =>
    intro positive
    have all := leavesPositive_node_iff.mp positive
    by_cases along : d = t
    · cases cs with
      | nil => cases t <;> simp [grow1, along, growFirst, resz, leavesPositive_node_iff]
      | cons c cs =>
        have head := ih c (by simp) (all c (by simp))
        have tail : ∀ x ∈ cs, x.LeavesPositive := fun x h => all x (by simp [h])
        cases t <;> simpa [grow1, along, growFirst, resz, leavesPositive_node_iff] using
          (show ∀ x ∈ c.grow1 _ :: cs, x.LeavesPositive from
            fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ head) (tail x))
    · have grown : ∀ x ∈ cs.map (grow1 t), x.LeavesPositive := by
        intro x hx
        obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hx
        exact ih old mem (all old mem)
      cases t <;> simpa [grow1, along, growAll_eq, resz, leavesPositive_node_iff] using grown

private theorem grow_positive (t : Dir) (k : Nat) (c : Cell) :
    c.LeavesPositive → (c.grow t k).LeavesPositive := by
  induction c using Cell.induct with
  | hp id sx sy =>
    cases t <;> simp [grow, resz, leavesPositive_pane_iff] <;> omega
  | hn d sx sy cs ih =>
    intro positive
    have all := leavesPositive_node_iff.mp positive
    by_cases along : d = t
    · have grown : ∀ x ∈ growLoop t k k cs, x.LeavesPositive := by
        intro x hx
        by_cases empty : cs = []
        · subst cs
          cases k <;> simp [growLoop, growPass] at hx
        · exact (growLoop_spec t (grow1_positive t) k k cs (Nat.le_refl _) empty all).2.1 x hx
      cases t <;> simpa [grow, along, resz, leavesPositive_node_iff] using grown
    · have grown : ∀ x ∈ cs.map (grow t k), x.LeavesPositive := by
        intro x hx
        obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hx
        exact ih old mem (all old mem)
      cases t <;> simpa [grow, along, growEach_eq, resz, leavesPositive_node_iff] using grown

mutual
theorem removeEmpty_positive {c compact : Cell} (positive : c.LeavesPositive)
    (h : removeEmpty c = some compact) : compact.LeavesPositive := by
  cases c with
  | pane => cases h; exact positive
  | node d sx sy cs =>
    have all := removeEmptyList_positive cs (leavesPositive_node_iff.mp positive)
    cases clean : removeEmptyList cs with
    | nil => simp [removeEmpty, clean] at h
    | cons child rest =>
      simp only [removeEmpty, clean, Option.some.injEq] at h
      subst compact
      exact .node (by simpa only [clean] using all)
private theorem removeEmptyList_positive (cs : List Cell) (positive : ∀ c ∈ cs, c.LeavesPositive) :
    ∀ c ∈ removeEmptyList cs, c.LeavesPositive := by
  cases cs with
  | nil => simp [removeEmptyList]
  | cons c cs =>
    have tail := removeEmptyList_positive cs (fun x hx => positive x (by simp [hx]))
    cases clean : removeEmpty c with
    | none => simpa [removeEmptyList, clean] using tail
    | some compact =>
      have head := removeEmpty_positive (positive c (by simp)) clean
      intro x hx
      simp only [removeEmptyList, clean, Option.toList_some, List.cons_append,
        List.nil_append, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact head
      · exact tail x hx
end

private theorem giveSpace_positive (d : Dir) (amount : Nat) (cs : List Cell)
    (positive : ∀ c ∈ cs, c.LeavesPositive) : ∀ c ∈ giveSpace d amount cs, c.LeavesPositive := by
  induction cs with
  | nil => simp [giveSpace]
  | cons c cs ih =>
    have tail : ∀ x ∈ cs, x.LeavesPositive := fun x h => positive x (by simp [h])
    cases clean : removeEmpty c with
    | none =>
      intro x hx
      simp only [giveSpace, clean, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact positive x (by simp)
      · exact ih tail x hx
    | some compact =>
      intro x hx
      simp only [giveSpace, clean, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact grow_positive d amount compact (removeEmpty_positive (positive c (by simp)) clean)
      · exact tail x hx

private theorem collapse_positive (d : Dir) (sx sy : Nat) (cs : List Cell)
    (positive : ∀ c ∈ cs, c.LeavesPositive) : (collapse d sx sy cs).LeavesPositive := by
  cases cs with
  | nil => exact .node positive
  | cons c cs =>
    cases cs with
    | nil => exact positive c (by simp)
    | cons => exact .node positive

private theorem trimOne_positive {depth : Nat} {c result : Cell} (positive : c.LeavesPositive)
    (h : trimOne depth c = some (some result)) : result.LeavesPositive := by
  induction depth generalizing c result with
  | zero => contradiction
  | succ depth ih =>
    cases c with
    | pane => simp [trimOne] at h
    | node d sx sy cs =>
      have all := leavesPositive_node_iff.mp positive
      cases rev : cs.reverse with
      | nil => simp [trimOne, rev] at h
      | cons child previous =>
        have all' : ∀ x ∈ child :: previous, x.LeavesPositive :=
          fun x hx => all x (List.mem_reverse.mp (rev ▸ hx))
        have siblings : ∀ x ∈ previous, x.LeavesPositive := fun x hx => all' x (by simp [hx])
        have grown := giveSpace_positive d (child.sz d + 1) previous siblings
        cases one : trimOne depth child with
        | none => simp [trimOne, rev, one, bind, Option.bind] at h
        | some next =>
          cases next with
          | none =>
            simp only [trimOne, rev, one, bind, Option.bind, Option.some.injEq] at h
            subst result
            exact collapse_positive _ _ _ _ fun x hx => grown x (List.mem_reverse.mp hx)
          | some next =>
            simp only [trimOne, rev, one, bind, Option.bind, Option.some.injEq] at h
            subst result
            apply LeavesPositive.node
            intro x hx
            rcases List.mem_cons.mp (List.mem_reverse.mp hx) with rfl | hx
            · exact ih (all' child (by simp)) one
            · split at hx
              · exact grown x hx
              · exact siblings x hx

theorem trim_positive {extra : Nat} {c result : Cell} (positive : c.LeavesPositive)
    (h : trim extra c = some result) : result.LeavesPositive := by
  induction extra generalizing c with
  | zero => cases h; exact positive
  | succ extra ih =>
    cases one : trimOne (maxDepth + 1) c with
    | none => simp [trim, one, bind, Option.bind] at h
    | some next =>
      cases next with
      | none => simp [trim, one, bind, Option.bind] at h
      | some next =>
        exact ih (trimOne_positive positive one) (by simpa [trim, one, bind, Option.bind] using h)

theorem repairRoot_positive {c : Cell} (positive : c.LeavesPositive) :
    (repairRoot c).LeavesPositive := by
  cases c with
  | pane => exact positive
  | node => rw [repairRoot]; split <;> exact .node (leavesPositive_node_iff.mp positive)

private theorem shapes_eq_map (cs : List Cell) : shapes cs = cs.map shape := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [shapes, ih]

mutual
private def pruneShape : Shape → Option Shape
  | .pane id => some (.pane id)
  | .node d cs =>
    match pruneShapes cs with
    | [] => none
    | c :: rest => some (.node d (c :: rest))
private def pruneShapes : List Shape → List Shape
  | [] => []
  | c :: cs => (pruneShape c).toList ++ pruneShapes cs
end

private def pruneFirst : List Shape → List Shape
  | [] => []
  | c :: cs =>
    match pruneShape c with
    | none => c :: pruneFirst cs
    | some compact => compact :: cs

private def collapseShape (d : Dir) : List Shape → Shape
  | [c] => c
  | cs => .node d cs

inductive RightmostRemoval : Nat → Shape → Option Shape → Prop where
  | pane {id depth : Nat} : RightmostRemoval (depth + 1) (.pane id) none
  | erase : RightmostRemoval depth child none →
      RightmostRemoval (depth + 1) (.node d (previous.reverse ++ [child]))
        (some (collapseShape d (pruneFirst previous).reverse))
  | descend : RightmostRemoval depth child (some remaining) →
      RightmostRemoval (depth + 1) (.node d (previous.reverse ++ [child]))
        (some (.node d ((if (pruneShape remaining).isNone then pruneFirst previous
          else previous).reverse ++ [remaining])))

inductive RemovalsPossible : Nat → Shape → Prop where
  | zero : RemovalsPossible 0 tree
  | succ : RightmostRemoval (maxDepth + 1) tree (some remaining) →
      RemovalsPossible extra remaining → RemovalsPossible (extra + 1) tree

mutual
private theorem shape_removeEmpty (c : Cell) :
    (removeEmpty c).map shape = pruneShape c.shape := by
  cases c with
  | pane => rfl
  | node d sx sy cs =>
    rw [shape, pruneShape, ← shapes_removeEmptyList]
    cases clean : removeEmptyList cs <;> simp [removeEmpty, clean, shapes, shape]
private theorem shapes_removeEmptyList (cs : List Cell) :
    shapes (removeEmptyList cs) = pruneShapes (shapes cs) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    have head := shape_removeEmpty c
    cases clean : removeEmpty c <;>
      simp [removeEmptyList, clean, shapes, pruneShapes, ← head, shapes_removeEmptyList cs]
end

mutual
private theorem removeEmpty_none_iff (c : Cell) : removeEmpty c = none ↔ paneCount c = 0 := by
  cases c with
  | pane => simp [removeEmpty, paneCount]
  | node d sx sy cs =>
    rw [paneCount, ← removeEmptyList_nil_iff]
    cases clean : removeEmptyList cs <;> simp [removeEmpty, clean]
private theorem removeEmptyList_nil_iff (cs : List Cell) :
    removeEmptyList cs = [] ↔ paneCountList cs = 0 := by
  cases cs with
  | nil => simp [removeEmptyList, paneCountList]
  | cons c cs =>
    simp [removeEmptyList, paneCountList, removeEmpty_none_iff c, removeEmptyList_nil_iff cs]
end

private theorem pruneShape_none_iff (c : Cell) :
    pruneShape c.shape = none ↔ paneCount c = 0 := by
  rw [← shape_removeEmpty]
  cases clean : removeEmpty c <;> simp [← removeEmpty_none_iff, clean]

private theorem giveSpace_shape (d : Dir) (amount : Nat) (cs : List Cell) :
    shapes (giveSpace d amount cs) = pruneFirst (shapes cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have head := shape_removeEmpty c
    cases clean : removeEmpty c <;> simp [giveSpace, clean, shapes, pruneFirst, ← head, ih, shape_grow]

private theorem collapse_shape (d : Dir) (sx sy : Nat) (cs : List Cell) :
    (collapse d sx sy cs).shape = collapseShape d (shapes cs) := by
  cases cs with
  | nil => rfl
  | cons c cs => cases cs <;> rfl

private theorem rightmostRemoval_pane {depth id : Nat} {next : Option Shape} :
    RightmostRemoval (depth + 1) (.pane id) next ↔ next = none := by
  constructor
  · intro step
    cases step
    rfl
  · rintro rfl
    exact .pane

private theorem rightmostRemoval_node {depth : Nat} {d : Dir} {cs : List Shape}
    {next : Option Shape} :
    RightmostRemoval (depth + 1) (.node d cs) next ↔
      ∃ previous child, cs.reverse = child :: previous ∧
        ((RightmostRemoval depth child none ∧
          next = some (collapseShape d (pruneFirst previous).reverse)) ∨
        ∃ remaining, RightmostRemoval depth child (some remaining) ∧
          next = some (.node d ((if (pruneShape remaining).isNone then pruneFirst previous
            else previous).reverse ++ [remaining]))) := by
  constructor
  · intro step
    cases step with
    | erase removed => exact ⟨_, _, by simp, Or.inl ⟨removed, rfl⟩⟩
    | descend removed => exact ⟨_, _, by simp, Or.inr ⟨_, removed, rfl⟩⟩
  · rintro ⟨previous, child, h, nextStep⟩
    have hc : cs = previous.reverse ++ [child] := by
      simpa [List.reverse_cons] using congrArg List.reverse h
    subst cs
    rcases nextStep with ⟨removed, rfl⟩ | ⟨_, removed, rfl⟩
    · exact .erase removed
    · exact .descend removed

private theorem rightmostRemoval_iff {depth : Nat} {c : Cell} {next : Option Shape} :
    RightmostRemoval depth c.shape next ↔
      (trimOne depth c).map (Option.map shape) = some next := by
  induction depth generalizing c next with
  | zero =>
    constructor
    · intro removed
      cases removed
    · simp [trimOne]
  | succ depth ih =>
    cases c with
    | pane =>
      simp [shape, rightmostRemoval_pane, trimOne, eq_comm]
    | node d sx sy cs =>
      rw [shape, rightmostRemoval_node]
      have revFor (cs : List Cell) : (shapes cs).reverse = shapes cs.reverse := by
        simp [shapes_eq_map]
      have rev := revFor cs
      cases children : cs.reverse with
      | nil => simp [rev, children, shapes, trimOne]
      | cons child previous =>
        rw [rev, children, shapes]
        have unique (P : List Shape → Shape → Prop) :
            (∃ prev last, child.shape :: shapes previous = last :: prev ∧ P prev last) ↔
              P (shapes previous) child.shape := by
          constructor
          · rintro ⟨prev, last, eq, h⟩
            obtain ⟨rfl, rfl⟩ := List.cons.inj eq
            exact h
          · intro h
            exact ⟨_, _, rfl, h⟩
        simp only [unique, trimOne, children, bind, Option.bind]
        cases removed : trimOne depth child with
        | none => simp [ih (c := child), removed]
        | some result =>
          cases result with
          | none =>
            have collapsed : (collapse d sx sy (giveSpace d (child.sz d + 1) previous).reverse).shape =
                collapseShape d (pruneFirst (shapes previous)).reverse := by
              rw [collapse_shape, ← revFor (giveSpace d (child.sz d + 1) previous), giveSpace_shape]
            simp only [ih (c := child), removed, Option.map_some, Option.map_none, collapsed,
              Option.some.injEq, reduceCtorEq, false_and, exists_false, or_false, true_and]
            exact eq_comm
          | some remaining =>
            have siblings : shapes (if paneCount remaining = 0 then
                giveSpace d (child.sz d + 1) previous else previous) =
                if (pruneShape remaining.shape).isNone then pruneFirst (shapes previous)
                else shapes previous := by
              simp [pruneShape_none_iff, apply_ite (f := shapes), giveSpace_shape]
            have nodeShape : (node d sx sy (remaining :: (if paneCount remaining = 0 then
                giveSpace d (child.sz d + 1) previous else previous)).reverse).shape =
                .node d ((if (pruneShape remaining.shape).isNone then pruneFirst (shapes previous)
                  else shapes previous).reverse ++ [remaining.shape]) := by
              rw [shape, ← revFor, shapes, List.reverse_cons, siblings]
            simp only [ih (c := child), removed, Option.map_some, nodeShape, Option.some.injEq,
              reduceCtorEq, false_and, false_or, exists_eq_left']
            exact eq_comm

theorem trim_succeeds_iff {extra : Nat} {c : Cell} :
    (∃ result, trim extra c = some result) ↔ RemovalsPossible extra c.shape := by
  induction extra generalizing c with
  | zero => exact ⟨fun _ => .zero, fun _ => ⟨c, rfl⟩⟩
  | succ extra ih =>
    have step : RemovalsPossible (extra + 1) c.shape ↔
        ∃ remaining, RightmostRemoval (maxDepth + 1) c.shape (some remaining) ∧
          RemovalsPossible extra remaining := by
      constructor
      · intro possible
        cases possible with | succ remove rest => exact ⟨_, remove, rest⟩
      · rintro ⟨_, remove, rest⟩
        exact .succ remove rest
    rw [step]
    cases one : trimOne (maxDepth + 1) c with
    | none => simp [trim, one, rightmostRemoval_iff]
    | some next =>
      cases next with
      | none => simp [trim, one, rightmostRemoval_iff, bind, Option.bind]
      | some remaining =>
        simpa [trim, one, rightmostRemoval_iff, bind, Option.bind] using (ih (c := remaining))

theorem trim_none_iff {extra : Nat} {c : Cell} :
    trim extra c = none ↔ ¬ RemovalsPossible extra c.shape := by
  rw [← trim_succeeds_iff]
  cases trim extra c <;> simp

theorem select_undefined_iff {input : String} {panes : List Nat} :
    select input panes = .undefined ↔
      ∃ parsed, construct input.toList = some parsed ∧ 0 < panes.length ∧
        panes.length ≤ paneCount parsed ∧
        ¬ RemovalsPossible (paneCount parsed - panes.length) parsed.shape := by
  simp only [← trim_none_iff]
  unfold select
  cases construct input.toList with
  | none => simp
  | some parsed =>
    by_cases count : 0 < panes.length ∧ panes.length ≤ paneCount parsed
    · have valid : (decide (panes.length = 0) || decide (panes.length > paneCount parsed)) =
          false := by simp [Nat.ne_of_gt count.1, Nat.not_lt.mpr count.2]
      simp only [prepare, valid, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
        exists_eq_left', true_and, count.1, count.2]
      cases trim (paneCount parsed - panes.length) parsed with
      | none => simp
      | some trimmed => cases v : validate trimmed <;> simp [v]
    · have invalid : (decide (panes.length = 0) || decide (panes.length > paneCount parsed)) =
          true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      simp only [prepare, invalid, ↓reduceIte, Option.some.injEq, exists_eq_left', false_iff,
        reduceCtorEq]
      exact fun h => count ⟨h.1, h.2.1⟩

theorem tilingShapeList_iff (cs : List Cell) :
    TilingShapeList cs ↔ ∀ c ∈ cs, TilingShape c := by
  induction cs with
  | nil => simp [TilingShapeList]
  | cons c cs ih => simp [TilingShapeList, ih]

theorem layoutCheck_wf_iff {c : Cell} (checked : layoutCheck c = true) :
    WF c ↔ TilingShape c := by
  induction c using Cell.induct with
  | hp id sx sy => rw [wf_pane_iff, TilingShape]
  | hn d sx sy cs ih =>
    simp only [layoutCheck, Bool.and_eq_true] at checked
    have children : ∀ c ∈ cs, c.sz d.flip = pick d.flip sx sy ∧ layoutCheck c = true := by
      have all := checked.2
      clear ih checked
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [layoutCheckList, Bool.and_eq_true, beq_iff_eq] at all
        intro child hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact all.1
        · exact ih all.2 child hm
    have spanCheck := checked.1
    simp only [Bool.or_eq_true, beq_iff_eq] at spanCheck
    rw [wf_node_iff, TilingShape, tilingShapeList_iff]
    constructor
    · rintro ⟨arity, wf, _⟩
      exact ⟨arity, fun c hc => (ih c hc (children c hc).2).mp (wf c hc).1⟩
    · rintro ⟨arity, shape⟩
      refine ⟨arity, fun c hc =>
        ⟨(ih c hc (children c hc).2).mpr (shape c hc), (children c hc).1⟩, ?_⟩
      have positive : span d cs ≠ 0 := by
        cases cs with
        | nil => simp at arity
        | cons head tail => simp
      omega

theorem shape_repairRoot (c : Cell) : TilingShape (repairRoot c) ↔ TilingShape c := by
  cases c with
  | pane => rfl
  | node =>
    rw [repairRoot]
    split <;> rfl

theorem prepare_wf_iff (count : Nat) (parsed : Cell) :
    PreparedShape count parsed ↔ ∀ root, prepare count parsed = .done root → WF root := by
  by_cases bounds : 0 < count ∧ count ≤ paneCount parsed
  · have accepted : (decide (count = 0) || decide (count > paneCount parsed)) = false := by
      simp [Nat.ne_of_gt bounds.1, Nat.not_lt.mpr bounds.2]
    cases tr : trim (paneCount parsed - count) parsed with
    | none => simp [PreparedShape, prepare, accepted, tr]
    | some trimmed =>
      cases compacted : removeEmpty trimmed with
      | none =>
        simp [PreparedShape, prepare, accepted, tr, validate, compacted]
        intro t c _ _ eq hc _
        subst t
        rw [compacted] at hc
        contradiction
      | some compact =>
        cases checked : layoutCheck (repairRoot compact) with
        | false =>
          simp [PreparedShape, prepare, accepted, tr, validate, compacted, checked]
          intro t c _ _ eq hc hcheck
          subst t
          rw [compacted] at hc
          cases hc
          rw [checked] at hcheck
          contradiction
        | true =>
          have result : prepare count parsed = .done (repairRoot compact) := by
            simp [prepare, accepted, tr, validate, compacted, checked]
          constructor
          · intro hs root done
            rw [result] at done
            cases done
            exact (layoutCheck_wf_iff checked).mpr
              ((shape_repairRoot compact).mpr (hs _ _ bounds.1 bounds.2 tr compacted checked))
          · intro hs t c _ _ ht hc _
            rw [tr] at ht
            cases ht
            rw [compacted] at hc
            cases hc
            exact (shape_repairRoot compact).mp ((layoutCheck_wf_iff checked).mp (hs _ result))
  · have rejected : (decide (count = 0) || decide (count > paneCount parsed)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    constructor
    · intro _ root done
      simp [prepare, rejected] at done
    · intro _ _ _ hp hc _ _ _
      exact (bounds ⟨hp, hc⟩).elim

mutual
theorem tilingShapeb_iff (c : Cell) : tilingShapeb c = true ↔ TilingShape c := by
  cases c with
  | pane => simp [tilingShapeb, TilingShape]
  | node => simp [tilingShapeb, TilingShape, tilingShapeListb_iff]
theorem tilingShapeListb_iff (cs : List Cell) : tilingShapeListb cs = true ↔ TilingShapeList cs := by
  cases cs with
  | nil => simp [tilingShapeListb, TilingShapeList]
  | cons => simp [tilingShapeListb, TilingShapeList, tilingShapeb_iff, tilingShapeListb_iff]
end

theorem rootSizesFit_eq (c : Cell) : rootSizesFit c = layoutCheck (repairRoot c) := by
  cases c with
  | pane => rfl
  | node d sx sy cs =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      let children := c :: cs
      let last := children.getLast (by simp [children])
      change rootSizesFit (.node d sx sy children) = layoutCheck (repairRoot (.node d sx sy children))
      have hlast : children.getLast? = some last := List.getLast?_eq_some_getLast _
      have hspan : span d children ≠ 0 := by simp [children]
      by_cases heq : pick d sx sy = span d children ∧ pick d.flip sx sy = last.sz d.flip + 1
      · have hsize : span d children - 1 ≠ span d children := by omega
        simp [rootSizesFit, repairRoot, layoutCheck, lastCross, hlast, hspan, heq.1, heq.2, hsize]
      · have hdiff : (pick d sx sy != span d children || pick d.flip sx sy != last.sz d.flip + 1) = true := by
          simp only [Bool.or_eq_true, bne_iff_ne]
          omega
        have hcheck : (pick d sx sy == span d children && pick d.flip sx sy == last.sz d.flip + 1) = false := by
          simpa [Bool.eq_false_iff, Bool.and_eq_true] using heq
        have hrepair : (span d children != 0 && last.sz d.flip + 1 != 0 &&
            (pick d sx sy != span d children || pick d.flip sx sy != last.sz d.flip + 1)) = true := by
          simp [hspan, hdiff]
        simp only [rootSizesFit, hlast, Option.all_some, hcheck, Bool.not_false, Bool.true_and,
          repairRoot, lastCross, hrepair, ite_true]
        cases d <;> simp [layoutCheck, pick, Dir.flip]

theorem tilingCandidate_iff (trimmed : Cell) :
    tilingCandidate trimmed = true ↔ ∀ compact, removeEmpty trimmed = some compact →
      layoutCheck (repairRoot compact) = true → TilingShape compact := by
  simp only [tilingCandidate, Option.all_eq_true, Bool.or_eq_true, rootSizesFit_eq, tilingShapeb_iff]
  constructor
  · intro h compact hc checked
    simpa [checked] using h compact hc
  · intro h compact hc
    cases checked : layoutCheck (repairRoot compact) <;> simp [h compact hc, checked]

theorem preparedShape_iff (count : Nat) (parsed : Cell) :
    PreparedShape count parsed ↔
      (0 < count ∧ count ≤ paneCount parsed →
        (trim (paneCount parsed - count) parsed).all tilingCandidate = true) := by
  simp only [PreparedShape, Option.all_eq_true, tilingCandidate_iff]
  constructor
  · intro h bounds trimmed ht compact hc checked
    exact h trimmed compact bounds.1 bounds.2 ht hc checked
  · intro h trimmed compact positive within ht hc checked
    exact h ⟨positive, within⟩ trimmed ht compact hc checked

theorem tilingInputFor_iff (input : String) (count : Nat) :
    tilingInputFor input count = true ↔ SafeFor input count := by
  simp only [tilingInputFor, Option.all_eq_true, SafeFor, preparedShape_iff]
  apply forall_congr'
  intro parsed
  by_cases h : 0 < count ∧ count ≤ paneCount parsed <;> simp [h, Option.all_eq_true]

def AcceptedAt (input : String) (count : Nat) (compact : Cell) : Prop :=
  ∃ parsed trimmed, construct input.toList = some parsed ∧
    0 < count ∧ count ≤ paneCount parsed ∧
    trim (paneCount parsed - count) parsed = some trimmed ∧
    removeEmpty trimmed = some compact ∧ rootSizesFit compact = true

theorem select_done_iff (input : String) (panes : List Nat) (root : Cell) :
    select input panes = .done root ↔
      ∃ compact, AcceptedAt input panes.length compact ∧
        root = ((repairRoot compact).assignIds panes).1 := by
  unfold select
  cases parsed : construct input.toList with
  | none => simp [AcceptedAt, parsed]
  | some original =>
    by_cases count : 0 < panes.length ∧ panes.length ≤ paneCount original
    · have bounds : (decide (panes.length = 0) ||
          decide (panes.length > paneCount original)) = false := by
        simp [Nat.ne_of_gt count.1, Nat.not_lt.mpr count.2]
      cases cut : trim (paneCount original - panes.length) original with
      | none =>
        simp only [prepare, bounds, Bool.false_eq_true, ite_false]
        simp [AcceptedAt, parsed, cut]
      | some trimmed =>
        simp only [prepare, bounds, Bool.false_eq_true, ite_false]
        cases clean : removeEmpty trimmed with
        | none => simp [AcceptedAt, parsed, cut, validate, clean]
        | some compact =>
          cases fits : rootSizesFit compact
          · simp [AcceptedAt, parsed, count.1, count.2, cut, validate, clean,
              ← rootSizesFit_eq, fits, eq_comm (a := root)]
          · simp [AcceptedAt, parsed, count.1, count.2, cut, validate, clean,
              ← rootSizesFit_eq, fits, eq_comm (a := root)]
            exact ⟨fun h => ⟨compact, ⟨rfl, fits⟩, h⟩,
              fun ⟨_, ⟨rfl, _⟩, h⟩ => h⟩
    · have bounds : (decide (panes.length = 0) ||
          decide (panes.length > paneCount original)) = true := by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      simp only [prepare, bounds, ite_true]
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨_, ⟨_, _, hp, positive, within, _, _, _⟩, _⟩
        cases Option.some.inj (parsed.symm.trans hp)
        exact (count ⟨positive, within⟩).elim

theorem shape_assignIds (c : Cell) (ids : List Nat) :
    TilingShape (c.assignIds ids).1 ↔ TilingShape c := by
  induction c using Cell.induct generalizing ids with
  | hp id sx sy => cases ids <;> rfl
  | hn d sx sy cs ih =>
    have children (ids : List Nat) :
        (assignIdsList ids cs).1.length = cs.length ∧
          (TilingShapeList (assignIdsList ids cs).1 ↔ TilingShapeList cs) := by
      induction cs generalizing ids with
      | nil => simp [assignIdsList]
      | cons c cs tail =>
        simp [assignIdsList, TilingShapeList, ih c (by simp),
          tail (fun q hq => ih q (by simp [hq]))]
    simp [assignIds, TilingShape, (children ids).1, (children ids).2]

theorem wf_tilingShape (c : Cell) : WF c → TilingShape c := by
  induction c using Cell.induct with
  | hp id sx sy => exact wf_pane_iff.mp
  | hn d sx sy cs ih =>
    intro h
    obtain ⟨arity, all, _⟩ := wf_node_iff.mp h
    exact ⟨arity, (tilingShapeList_iff cs).mpr fun child mem => ih child mem (all child mem).1⟩

theorem select_done_and_wf_iff (input : String) (panes : List Nat) (root : Cell) :
    select input panes = .done root ∧ WF root ↔
      ∃ compact, AcceptedAt input panes.length compact ∧ TilingShape compact ∧
        root = ((repairRoot compact).assignIds panes).1 := by
  constructor
  · rintro ⟨done, wf⟩
    obtain ⟨compact, inputOK, rfl⟩ := (select_done_iff input panes root).mp done
    exact ⟨compact, inputOK,
      (shape_repairRoot compact).mp ((shape_assignIds _ _).mp (wf_tilingShape _ wf)), rfl⟩
  · rintro ⟨compact, inputOK, shape, rfl⟩
    have checked : layoutCheck (repairRoot compact) = true := by
      rw [← rootSizesFit_eq]
      obtain ⟨_, _, _, _, _, _, _, fits⟩ := inputOK
      exact fits
    exact ⟨(select_done_iff input panes _).mpr ⟨compact, inputOK, rfl⟩,
      wf_assignIds ((layoutCheck_wf_iff checked).mpr ((shape_repairRoot compact).mpr shape)) panes⟩

theorem tilingPrefixes_iff (fuel : Nat) (c : Cell) :
    tilingPrefixes fuel c = true ↔ ∀ extra < fuel, (trim extra c).all tilingCandidate = true := by
  induction fuel generalizing c with
  | zero => simp [tilingPrefixes]
  | succ fuel ih =>
    have next (extra : Nat) : trim (extra + 1) c =
        ((trimOne (maxDepth + 1) c).join).bind (trim extra) := by
      cases h : trimOne (maxDepth + 1) c <;> simp [trim, h, Option.join]
    rw [tilingPrefixes, Bool.and_eq_true, Option.all_eq_true]
    simp only [ih]
    constructor
    · rintro ⟨first, rest⟩ (extra | extra) bound
      · exact first
      · rw [next, Option.all_bind]
        exact (Option.all_eq_true _ _).mpr fun c' hc' => rest c' hc' extra (by omega)
    · intro h
      refine ⟨h 0 (by omega), ?_⟩
      intro c' hc' extra bound
      simpa [next, hc'] using h (extra + 1) (by omega)

theorem tilingInput_iff (input : String) : tilingInput input = true ↔ SafeInput input := by
  simp only [tilingInput, Option.all_eq_true, tilingPrefixes_iff, SafeInput, SafeFor, preparedShape_iff]
  constructor
  · intro h count parsed hc bounds
    exact h parsed hc (paneCount parsed - count) (by omega)
  · intro h parsed hc extra bound
    have ht := h (paneCount parsed - extra) parsed hc (by omega)
    rwa [show paneCount parsed - (paneCount parsed - extra) = extra by omega] at ht

theorem select_wf_for {input : String} {panes : List Nat} {root : Cell}
    (safe : tilingInputFor input panes.length = true) (selected : select input panes = .done root) :
    WF root := by
  unfold select at selected
  cases hc : construct input.toList with
  | none => simp [hc] at selected
  | some original =>
    simp only [hc] at selected
    cases hp : prepare panes.length original with
    | refused => simp [hp] at selected
    | undefined => simp [hp] at selected
    | done prepared =>
      simp only [hp, Selection.done.injEq] at selected
      subst root
      exact wf_assignIds ((prepare_wf_iff _ _).mp ((tilingInputFor_iff _ _).mp safe _ hc) _ hp) panes

theorem select_wf {input : String} {panes : List Nat} {root : Cell}
    (safe : tilingInput input = true) (selected : select input panes = .done root) :
    WF root :=
  select_wf_for ((tilingInputFor_iff _ _).mpr ((tilingInput_iff _).mp safe _)) selected

theorem print_outside_v1_bounds :
    WF (.pane 0 10001 1) ∧ (parse (print (.pane 0 10001 1))).isNone = true := by
  refine ⟨by decide, ?_⟩
  have hframe : printChars (.pane 0 10001 1) = frame "10001x1,0,0,0".toList := by rfl
  have hread : readHeader ['1', '0', '0', '0', '1', 'x', '1', ',', '0', ',', '0', ',', '0'] =
      none := by rfl
  simp [parse, print, parseChars, construct, hframe, frameBody_frame, readCell, hread]

theorem construct_unary :
    construct "2a46,10x4,0,0{10x4,0,0,0}".toList =
      some (.node .lr 10 4 [.pane 0 10 4]) := by
  have hframe : frameBody
      ("2a46,10x4,0,0{10x4,0,0,0}".toList.dropWhile isCWhitespace) =
        some "10x4,0,0{10x4,0,0,0}".toList := by rfl
  rw [construct, hframe]
  rfl

set_option maxRecDepth 100000 in
theorem tilingInput_binary :
    let input := "d2cf,3x1,0,0{1x1,0,0,0,1x1,2,0,1}"
    let root := node .lr 3 1 [pane 0 1 1, pane 0 1 1]
    construct input.toList = some root ∧ tilingInput input = true ∧
      prepare 2 root = .done root ∧ prepare 1 root = .done (pane 0 3 1) := by
  intro input root
  have hframe : frameBody (input.toList.dropWhile isCWhitespace) =
      some "3x1,0,0{1x1,0,0,0,1x1,2,0,1}".toList := by
    dsimp only [input]
    rfl
  have hc : construct input.toList = some root := by
    rw [construct, hframe]
    rfl
  refine ⟨hc, ?_, rfl, rfl⟩
  rw [tilingInput, hc]
  rfl

theorem tilingInput_unary :
    tilingInput "2a46,10x4,0,0{10x4,0,0,0}" = false ∧
      prepare 1 (node .lr 10 4 [pane 0 10 4]) = .done (node .lr 10 4 [pane 0 10 4]) := by
  rw [tilingInput, construct_unary]
  exact ⟨rfl, rfl⟩

example :
    let input := "2a46,10x4,0,0{10x4,0,0,0}"
    let root := node .lr 10 4 [pane 0 10 4]
    AcceptedAt input 1 root ∧ select input [7] = .done (node .lr 10 4 [pane 7 10 4]) ∧
      ¬ WF (node .lr 10 4 [pane 7 10 4]) := by
  intro input root
  have accepted : AcceptedAt input 1 root := ⟨root, root, construct_unary,
    by decide, by decide, rfl, rfl, rfl⟩
  exact ⟨accepted, (select_done_iff input [7] _).mpr ⟨root, accepted, rfl⟩, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem tilingInput_unary_after_trim :
    let input := "9d4d,3x2,0,0{1x2,0,0,0,1x2,2,0[1x1,2,0,1]}"
    let root := node .lr 3 2 [pane 0 1 2, node .tb 1 2 [pane 0 1 1]]
    construct input.toList = some root ∧ tilingInput input = false ∧
      prepare 2 root = .refused ∧ prepare 1 root = .done (node .lr 3 2 [pane 0 3 2]) := by
  intro input root
  have hframe : frameBody (input.toList.dropWhile isCWhitespace) =
      some "3x2,0,0{1x2,0,0,0,1x2,2,0[1x1,2,0,1]}".toList := by
    dsimp only [input]
    rfl
  have hc : construct input.toList = some root := by
    rw [construct, hframe]
    rfl
  refine ⟨hc, ?_, rfl, rfl⟩
  rw [tilingInput, hc]
  rfl

theorem tilingInput_root_off_by_one :
    let input := "3541,2x2,0,0{1x1,0,0}"
    let root := node .lr 2 2 [pane 0 1 1]
    construct input.toList = some root ∧ tilingInput input = true ∧ prepare 1 root = .refused := by
  intro input root
  have hframe : frameBody (input.toList.dropWhile isCWhitespace) =
      some "2x2,0,0{1x1,0,0}".toList := by
    dsimp only [input]
    rfl
  have hc : construct input.toList = some root := by
    rw [construct, hframe]
    rfl
  refine ⟨hc, ?_, rfl⟩
  rw [tilingInput, hc]
  rfl

set_option maxRecDepth 100000 in
theorem tilingInput_cross_mismatch :
    let input := "d54f,3x2,0,0{1x1,0,0,0,1x2,2,0,1}"
    let root := node .lr 3 2 [pane 0 1 1, pane 0 1 2]
    construct input.toList = some root ∧ tilingInput input = true ∧
      prepare 2 root = .refused ∧ prepare 1 root = .done (pane 0 3 1) := by
  intro input root
  have hframe : frameBody (input.toList.dropWhile isCWhitespace) =
      some "3x2,0,0{1x1,0,0,0,1x2,2,0,1}".toList := by
    dsimp only [input]
    rfl
  have hc : construct input.toList = some root := by
    rw [construct, hframe]
    rfl
  refine ⟨hc, ?_, rfl, rfl⟩
  rw [tilingInput, hc]
  rfl

theorem construct_zero_size :
    construct "105f,0x1,0,0".toList = none ∧ select "105f,0x1,0,0" [0] = .refused := by
  have hframe : frameBody ("105f,0x1,0,0".toList.dropWhile isCWhitespace) = some "0x1,0,0".toList := by rfl
  have hc : construct "105f,0x1,0,0".toList = none := by
    rw [construct, hframe]
    rfl
  exact ⟨hc, by simp only [select, hc]⟩

theorem zero_size_tilingCandidate :
    tilingCandidate (pane 0 0 1) = false ∧ prepare 1 (pane 0 0 1) = .done (pane 0 0 1) := by
  exact ⟨rfl, rfl⟩

theorem selectLayout_unary_fails_wf :
    ¬WF ((Layout.init 80 24).step (.selectLayout "2a46,10x4,0,0{10x4,0,0,0}")).root := by
  have hroot :
      ((Layout.init 80 24).step (.selectLayout "2a46,10x4,0,0{10x4,0,0,0}")).root =
        .node .lr 10 4 [.pane 0 10 4] := by
    simp only [Layout.step, Layout.exec, select, construct_unary]
    rfl
  rw [hroot]
  decide

def emptyBranchInput :=
  "7cb2,11x4,0,0{3x4,0,0,0,3x4,4,0,1,3x4,8,0[3x4,8,0,2]}"

def emptyBranchRoot :=
  node .lr 11 4 [pane 0 3 4, pane 0 3 4, node .tb 3 4 [pane 0 3 4]]

set_option maxRecDepth 100000 in
theorem construct_empty_branch :
    construct emptyBranchInput.toList = some emptyBranchRoot := by
  have hframe : frameBody (emptyBranchInput.toList.dropWhile isCWhitespace) =
      some "11x4,0,0{3x4,0,0,0,3x4,4,0,1,3x4,8,0[3x4,8,0,2]}".toList := by rfl
  rw [construct, hframe]
  rfl

theorem prepare_empty_branch :
    (match prepare 1 emptyBranchRoot with
    | .undefined => true
    | _ => false) = true := rfl

theorem tilingInput_empty_branch :
    tilingInput emptyBranchInput = false ∧
      prepare 2 emptyBranchRoot = .done (node .lr 11 4 [pane 0 3 4, pane 0 7 4]) ∧
      prepare 1 emptyBranchRoot = .undefined := by
  rw [tilingInput, construct_empty_branch]
  exact ⟨rfl, rfl, rfl⟩

example :
    let compact := node .lr 11 4 [pane 0 3 4, pane 0 7 4]
    let root := node .lr 11 4 [pane 8 3 4, pane 9 7 4]
    tilingInput emptyBranchInput = false ∧
      select emptyBranchInput [8, 9] = .done root ∧ WF root := by
  intro compact root
  refine ⟨tilingInput_empty_branch.1, (select_done_and_wf_iff emptyBranchInput [8, 9] root).mpr ?_⟩
  exact ⟨compact, ⟨emptyBranchRoot, _, construct_empty_branch,
    by decide, by decide, rfl, rfl, rfl⟩,
    (tilingShapeb_iff _).mp (by decide +kernel), rfl⟩

theorem selectLayout_empty_branch_undefined :
    (match (Layout.init 80 24).exec
      (.selectLayout "7cb2,11x4,0,0{3x4,0,0,0,3x4,4,0,1,3x4,8,0[3x4,8,0,2]}") with
    | .undefined => true
    | _ => false) = true := by
  have hc := construct_empty_branch
  have hp := prepare_empty_branch
  simp only [emptyBranchInput] at hc
  simp only [Layout.exec, Layout.paneIds, Layout.init, Option.getD_none, Cell.panes,
    List.map_cons, List.map_nil, select, hc]
  cases h : prepare 1 emptyBranchRoot <;> simp_all

theorem paneCount_mapIds (c : Cell) (f : Nat → Nat) :
    paneCount (c.mapIds f) = paneCount c := by
  induction c using Cell.induct with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    simp only [mapIds, paneCount]
    induction cs with
    | nil => rfl
    | cons c cs tail =>
      simp [mapIdsList, paneCountList, ih c (by simp), tail (fun q hq => ih q (by simp [hq]))]

theorem paneCount_pos {c : Cell} (h : WF c) : 0 < paneCount c := by
  induction c using Cell.induct with
  | hp id sx sy => simp [paneCount]
  | hn d sx sy cs ih =>
    obtain ⟨hlen, hall, _⟩ := wf_node_iff.mp h
    cases cs with
    | nil => simp at hlen
    | cons c cs =>
      have hc := ih c (by simp) (hall c (by simp)).1
      simp only [paneCount, paneCountList]
      omega

theorem length_panes (c : Cell) (x y : Nat) :
    (c.panes x y).length = paneCount c := by
  induction c using Cell.induct generalizing x y with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    simp only [panes, paneCount]
    induction cs generalizing x y with
    | nil => rfl
    | cons c cs tail =>
      simp [panesList, paneCountList, ih c (by simp), tail (fun q hq => ih q (by simp [hq]))]

theorem assignIds_mapIds_own (c : Cell) (f : Nat → Nat) (x y : Nat) (rest : List Nat) :
    (c.mapIds f).assignIds ((c.panes x y).map (·.1) ++ rest) = (c, rest) := by
  induction c using Cell.induct generalizing x y rest with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    have assigned : ∀ x y rest,
        assignIdsList ((panesList d x y cs).map (·.1) ++ rest) (mapIdsList f cs) =
          (cs, rest) := by
      intro x y rest
      induction cs generalizing x y with
      | nil => rfl
      | cons c cs tail =>
        simp [panesList, mapIdsList, assignIdsList, List.append_assoc, ih c (by simp),
          tail (fun q hq => ih q (by simp [hq]))]
    simp [panes, mapIds, assignIds, assigned]

theorem select_print {c : Cell} (h : WF c) (hf : Fits (maxDepth + 1) 0 0 c)
    (panes : List Nat) (hcount : panes.length = paneCount c) :
    select (print c) panes = .done ((c.mapIds fun _ => 0).assignIds panes).1 := by
  have hnonzero := Nat.ne_of_gt (paneCount_pos h)
  simp [select, print, construct_printChars h hf, prepare, hcount, paneCount_mapIds,
    hnonzero, trim, validate_wf (wf_mapIds h _)]

theorem select_print_wf {c : Cell} (h : WF c) (hf : Fits (maxDepth + 1) 0 0 c)
    (panes : List Nat) (hcount : panes.length = paneCount c) :
    ∃ root, select (print c) panes = .done root ∧ WF root :=
  ⟨_, select_print h hf panes hcount, wf_assignIds (wf_mapIds h _) panes⟩

theorem select_print_self {c : Cell} (h : WF c) (hf : Fits (maxDepth + 1) 0 0 c) :
    select (print c) c.paneIds = .done c := by
  have hcount : c.paneIds.length = paneCount c := by simp [Cell.paneIds, length_panes]
  have assigned : (c.mapIds fun _ => 0).assignIds c.paneIds = (c, []) := by
    simpa [Cell.paneIds] using assignIds_mapIds_own c (fun _ => 0) 0 0 []
  rw [select_print h hf _ hcount, assigned]

end LayoutV1

namespace Layout

open LayoutV1

theorem selectLayout_own_string (l : Layout) (h : WF l.root) (hf : Fits (maxDepth + 1) 0 0 l.root)
    (hids : l.paneIds = l.root.paneIds) :
    l.exec (.selectLayout (print l.root)) = .done l := by
  rw [exec, hids, select_print_self h hf]

end Layout

end Tmuxspec
