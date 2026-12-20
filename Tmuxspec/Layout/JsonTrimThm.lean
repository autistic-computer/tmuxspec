import Tmuxspec.Layout.JsonApply
import Tmuxspec.Layout.IdsFacts
import Tmuxspec.Layout.SelectThm
import Tmuxspec.Layout.OpsWf

namespace Tmuxspec.LayoutV1

open Cell

private theorem span_append (d : Dir) (cs rest : List Cell) :
    span d (cs ++ rest) = span d cs + span d rest := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp [ih, Nat.add_assoc]

private theorem span_reverse (d : Dir) (cs : List Cell) : span d cs.reverse = span d cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [List.reverse_cons, span_append, ih, Nat.add_comm]

private theorem trimOne_wf_size {depth : Nat} {c result : Cell} (wf : WF c)
    (cut : trimOne depth c = some (some result)) :
    WF result ∧ ∀ axis, result.sz axis = c.sz axis := by
  induction depth generalizing c result with
  | zero => contradiction
  | succ depth ih =>
    cases c with
    | pane => simp [trimOne] at cut
    | node d sx sy cs =>
      obtain ⟨arity, children, total⟩ := wf_node_iff.mp wf
      cases rev : cs.reverse with
      | nil => simp [trimOne, rev] at cut
      | cons last previous =>
        have order : cs = previous.reverse ++ [last] := by
          simpa [List.reverse_cons] using congrArg List.reverse rev
        subst cs
        have hlast := children last (by simp)
        have siblings : ∀ c ∈ previous, WF c ∧ c.sz d.flip = pick d.flip sx sy :=
          fun c hc => children c (by simp [List.mem_reverse.mpr hc])
        have nonempty : 1 ≤ previous.length := by simp at arity; omega
        simp only [span_append, span_cons, span_nil, Nat.add_zero, span_reverse] at total
        simp only [trimOne, List.reverse_append, List.reverse_singleton,
          List.reverse_reverse, List.cons_append, List.nil_append, bind, Option.bind] at cut
        cases removed : trimOne depth last with
        | none => simp [removed] at cut
        | some next =>
          cases next with
          | none =>
            simp only [removed, Option.some.injEq] at cut
            subst result
            cases previous with
            | nil => simp at nonempty
            | cons c cs =>
              have head := siblings c (by simp)
              simp only [giveSpace, removeEmpty_wf head.1]
              apply collapse_spec
              · simp
              · intro x hx
                rcases List.mem_cons.mp (List.mem_reverse.mp hx) with rfl | hx
                · exact ⟨wf_grow _ _ _ head.1, by simpa using head.2⟩
                · exact siblings x (by simp [hx])
              · simp only [span_reverse, span_cons, sz_grow, ↓reduceIte]
                simp only [span_cons] at total
                omega
          | some next =>
            obtain ⟨good, size⟩ := ih hlast.1 removed
            simp only [removed, Nat.ne_of_gt (paneCount_pos good), ↓reduceIte,
              Option.some.injEq] at cut
            subst result
            refine ⟨wf_node_iff.mpr ⟨?_, ?_, ?_⟩, fun _ => rfl⟩
            · simpa using arity
            · intro x hx
              rcases List.mem_cons.mp (List.mem_reverse.mp hx) with rfl | hx
              · exact ⟨good, (size _).trans hlast.2⟩
              · exact siblings x hx
            · simp only [span_reverse, span_cons, size]
              omega

theorem trim_wf {extra : Nat} {c result : Cell} (wf : WF c)
    (cut : trim extra c = some result) : WF result := by
  induction extra generalizing c with
  | zero => cases cut; exact wf
  | succ extra ih =>
    cases one : trimOne (maxDepth + 1) c with
    | none => simp [trim, one, bind, Option.bind] at cut
    | some next =>
      cases next with
      | none => simp [trim, one, bind, Option.bind] at cut
      | some next =>
        exact ih (trimOne_wf_size wf one).1 (by simpa [trim, one, bind, Option.bind] using cut)

end Tmuxspec.LayoutV1

namespace Tmuxspec.LayoutV2

open LayoutV1 LayoutIds

mutual
theorem removeEmpty_paneIds (c : Cell) : idsList (removeEmpty c).toList = c.paneIds := by
  cases c with
  | pane => rfl
  | node d w h cs =>
    simp only [removeEmpty, ids_node]
    have ids := removeEmptyList_paneIds cs
    cases compact : removeEmptyList cs <;> simp_all
theorem removeEmptyList_paneIds (cs : List Cell) : idsList (removeEmptyList cs) = idsList cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [removeEmptyList, List.flatMap_append, removeEmpty_paneIds c, removeEmptyList_paneIds cs]
end

theorem giveSpace_reversed_paneIds (d : Dir) (n : Nat) (cs : List Cell) :
    idsList (giveSpace d n cs).reverse = idsList cs.reverse := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have ids := removeEmpty_paneIds c
    cases hc : removeEmpty c with
    | none => simp [giveSpace, hc, List.reverse_cons, List.flatMap_append, ih]
    | some compact =>
      simp only [hc, Option.toList_some, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] at ids
      simp [giveSpace, hc, List.reverse_cons, List.flatMap_append, ids]

theorem trimOne_paneIds {n : Nat} {c r : Cell} (h : trimOne n c = some (some r)) :
    r.paneIds.Sublist c.paneIds := by
  induction n generalizing c r with
  | zero => simp [trimOne] at h
  | succ depth ih =>
    cases c with
    | pane => simp [trimOne] at h
    | node d w ht cs =>
      cases rev : cs.reverse with
      | nil => simp [trimOne, rev] at h
      | cons last previous =>
        have original : cs = previous.reverse ++ [last] := by
          simpa [List.reverse_cons] using congrArg List.reverse rev
        simp only [trimOne, rev, bind, Option.bind] at h
        cases one : trimOne depth last with
        | none => simp [one] at h
        | some result =>
          cases result with
          | none =>
            simp only [one, Option.some.injEq] at h
            subst r
            rw [ids_collapse, giveSpace_reversed_paneIds, ids_node, original]
            simpa only [idsList, List.flatMap_append] using
              List.sublist_append_left (idsList previous.reverse) (idsList [last])
          | some child =>
            simp only [one, Option.some.injEq] at h
            subst r
            rw [ids_node, ids_node, original]
            simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons,
              List.flatMap_nil, List.append_nil]
            by_cases empty : paneCount child = 0
            · simp only [empty, ite_true, giveSpace_reversed_paneIds]
              exact (ih one).append_left _
            · simp only [empty, ite_false]
              exact (ih one).append_left _

theorem trim_paneIds {n : Nat} {c r : Cell} (h : trim n c = some r) :
    r.paneIds.Sublist c.paneIds := by
  induction n generalizing c r with
  | zero => cases h; exact List.Sublist.refl _
  | succ n ih =>
    cases one : trimOne (maxDepth + 1) c with
    | none => simp [trim, one, bind, Option.bind] at h
    | some result =>
      cases result with
      | none => simp [trim, one, bind, Option.bind] at h
      | some tree =>
        have ht : trim n tree = some r := by simpa [trim, one, bind, Option.bind] using h
        exact (ih ht).trans (trimOne_paneIds one)

theorem repairRoot_paneIds (c : Cell) : (repairRoot c).paneIds = c.paneIds := by
  cases c with
  | pane => rfl
  | node => simp only [repairRoot]; split <;> rfl

mutual
theorem parsed_paneIds (c : ParsedCell) : c.toCell.paneIds = c.leaves.map Leaf.index := by
  cases c with
  | pane => rfl
  | node d rect cs => simpa only [ParsedCell.toCell, ids_node, ParsedCell.leaves] using parsedList_paneIds cs
theorem parsedList_paneIds (cs : List ParsedCell) :
    idsList (ParsedCell.toCells cs) = (ParsedCell.leavesList cs).map Leaf.index := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [ParsedCell.toCells, ParsedCell.leavesList, parsed_paneIds c, parsedList_paneIds cs]
end

theorem prepared_paneIds {p : ParsedCell} {panes window : Nat} {c : Cell}
    (h : prepareSelection panes p window = .ok c) :
    c.paneIds.Sublist (p.leaves.map Leaf.index) := by
  unfold prepareSelection at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i tree trimmed
  split at h
  · cases h
    rw [repairRoot_paneIds, ← parsed_paneIds]
    exact trim_paneIds trimmed
  · contradiction

end Tmuxspec.LayoutV2
