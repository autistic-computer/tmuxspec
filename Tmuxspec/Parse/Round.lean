import Tmuxspec.Parse.RoundArgs
import Tmuxspec.Parse.RoundGrammar
import Tmuxspec.Parse.RoundLex

namespace Tmuxspec.Parse

structure Printable (ctx : Ctx) (cs : List Cmd) : Prop where
  nonempty : cs ≠ []
  reparsable : ∀ c ∈ cs, Reparsable table c
  simple : ∀ c ∈ cs, ∀ w ∈ rawWords table c, Simple w
  sameGroup : cs.Pairwise (fun a b => commandGroup a = commandGroup b)
  noAlias : ∀ c ∈ cs, ctx.flags.noAlias = true ∨
    Build.aliasFor ctx ((rawWords table c).headD []) = none

private theorem rawWords_nonempty {c : Cmd} (valid : Reparsable table c) :
    rawWords table c ≠ [] := by
  cases c with
  | mk i line group flags args =>
    obtain ⟨entry, get, _⟩ := valid
    simp [rawWords, commandWords, get]

private theorem printCmd_escapedWords {c : Cmd} (valid : Reparsable table c) :
    printCmd table c = printedCommand (rawWords table c) := by
  have words : printedWords table c = (rawWords table c).map escape := by
    simp only [printedWords, rawWords, List.map_map]
    apply List.map_congr_left
    intro word mem
    have plain := reparsable_plainWords valid word mem
    cases word with
    | literal w => exact (escape_plain w plain.1 plain.2).symm
    | escaped w => rfl
  cases c with
  | mk i line group flags args =>
    obtain ⟨entry, get, _, _, _, _, text, _, _⟩ := valid
    rw [printCmd_words get text, words, printedCommand]

private theorem printList_escapedWords (cs : List Cmd)
    (valid : ∀ c ∈ cs, Reparsable table c)
    (sameGroup : cs.Pairwise (fun a b => commandGroup a = commandGroup b)) :
    printList table cs = printedInput (cs.map (rawWords table)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have head := printCmd_escapedWords (valid c (by simp))
    cases cs with
    | nil => simpa [printList, printedInput] using head
    | cons d ds =>
      obtain ⟨same, tailGroup⟩ := List.pairwise_cons.mp sameGroup
      have tail := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) tailGroup
      rw [List.map_cons, printedInput_cons _ _ (by simp), printList, head, tail]
      simp only [List.head?_cons, same d (by simp), ite_true]
      rw [show bytes " ; " = [32, 59, 32] by decide +kernel]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem parseString_printList (ctx : Ctx) (env : Env) (cs : List Cmd)
    (printable : Printable ctx cs) :
    (parseString ctx env (printList table cs)).result = .ok (cs.map (replaceLocation 0 0)) ∧
    (parseString ctx env (printList table cs)).env = env := by
  rw [printList_escapedWords cs printable.reparsable printable.sameGroup]
  let ws := cs.map (rawWords table)
  have simple : ∀ vs ∈ ws, ∀ w ∈ vs, Simple w := by
    intro vs mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    exact printable.simple c hc
  have cInput := cString_eq (printedInput ws) (printedInput_noNul ws)
  refine parseString_flat ctx env (printedInput ws) ws (cs.map (replaceLocation 0 0))
    ?_ ?_ (by simp [ws]) ?_ (cInput.symm ▸ printed_budget ws simple)
    (cInput.symm ▸ lexTrace_printed (stringCtx ctx) env 0 ws simple)
  · intro vs mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    exact rawWords_nonempty (printable.reparsable c hc)
  · intro name args mem
    obtain ⟨c, hc, words⟩ := List.mem_map.mp mem
    have h := printable.noAlias c hc
    rw [words] at h
    exact h
  · intro i hi
    have index : i < cs.length := by simpa [ws] using hi
    have parsed := parseCmd_rawWords (printable.reparsable cs[i] (List.getElem_mem index)) 0 0
    simpa only [ws, List.getElem_map] using parsed

private theorem rawWords_replaceLocation (c : Cmd) :
    rawWords table (replaceLocation 0 0 c) = rawWords table c := by
  cases c
  rfl

private theorem reparsable_replaceLocation {c : Cmd} (valid : Reparsable table c) :
    Reparsable table (replaceLocation 0 0 c) := by
  cases c
  exact valid

theorem printList_parseString_printList (ctx : Ctx) (env : Env) (cs parsed : List Cmd)
    (printable : Printable ctx cs)
    (result : (parseString ctx env (printList table cs)).result = .ok parsed) :
    printList table parsed = printList table cs := by
  have same := (parseString_printList ctx env cs printable).1
  rw [result] at same
  cases same
  have valid : ∀ c ∈ cs.map (replaceLocation 0 0), Reparsable table c := by
    intro c mem
    obtain ⟨original, hc, rfl⟩ := List.mem_map.mp mem
    exact reparsable_replaceLocation (printable.reparsable original hc)
  have groups : (cs.map (replaceLocation 0 0)).Pairwise
      (fun a b => commandGroup a = commandGroup b) := by
    rw [List.pairwise_map]
    apply List.pairwise_of_forall
    intro a b
    cases a
    cases b
    rfl
  rw [printList_escapedWords _ valid groups,
    printList_escapedWords cs printable.reparsable printable.sameGroup, List.map_map]
  apply congrArg printedInput
  apply List.map_congr_left
  intro c _
  exact rawWords_replaceLocation c

theorem parseString_printList_empty (ctx : Ctx) (env : Env) :
    (parseString ctx env (printList table [])).result = .ok [] ∧
    (parseString ctx env (printList table [])).env = env :=
  parseString_flat ctx env [] [] [] (by simp) (by simp) rfl (by simp)
    (printed_budget [] (by simp))
    (lexTrace_printed (stringCtx ctx) env 0 [] (by simp))

end Tmuxspec.Parse
