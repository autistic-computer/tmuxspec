import Tmuxspec.Parse.Round
import Tmuxspec.Parse.RoundNestedBuild
import Tmuxspec.Parse.RoundNestedGrammar

namespace Tmuxspec.Parse

mutual
  private theorem printableDeep_stringCtx {ctx : Ctx} {cs : List Cmd}
      (valid : PrintableDeep ctx cs) : PrintableDeep (stringCtx ctx) cs := by
    cases valid with
    | nil => exact .nil
    | cons valid simple noAlias same args tail =>
      exact .cons valid simple noAlias same (printableDeepArgs_stringCtx args)
        (printableDeep_stringCtx tail)
  termination_by sizeOf cs
  decreasing_by all_goals subst_vars; simp_wf; omega

  private theorem printableDeepArgs_stringCtx {ctx : Ctx} {args : List Value}
      (valid : PrintableDeepArgs ctx args) : PrintableDeepArgs (stringCtx ctx) args := by
    cases valid with
    | nil => exact .nil
    | text simple tail => exact .text simple (printableDeepArgs_stringCtx tail)
    | block cs tail => exact .block (printableDeep_stringCtx cs) (printableDeepArgs_stringCtx tail)
  termination_by sizeOf args
  decreasing_by all_goals subst_vars; simp_wf; omega
end

theorem parseText_printList_deep {ctx : Ctx} {cs : List Cmd} (valid : PrintableDeep ctx cs)
    (env : Env) :
    parseText ctx env (printList table cs) = ⟨nestedRaw ctx.firstLine (nestedCommands cs), env, none⟩ :=
  parseText_nested_trace ctx env _ _ (lexTrace_printList_deep valid env)

theorem parseString_printList_deep (ctx : Ctx) (env : Env) (cs : List Cmd)
    (valid : PrintableDeep ctx cs) :
    (parseString ctx env (printList table cs)).result = .ok (relocate cs) ∧
    (parseString ctx env (printList table cs)).env = env := by
  have stringValid := printableDeep_stringCtx valid
  have cInput : Lex.cString (printList table cs) = printList table cs := by
    apply cString_eq
    rw [printList_nested valid]
    exact printedNested_noNul _
  simp only [parseString, cInput, parseText_printList_deep stringValid env]
  rw [build_nested stringValid env 0]
  exact ⟨rfl, rfl⟩

private theorem printableText (ctx : Ctx) {args : List Value} (text : TextOnly args)
    (simple : ∀ w ∈ textWords args, Simple w.raw) : PrintableDeepArgs ctx args := by
  induction args with
  | nil => exact .nil
  | cons arg rest ih =>
    cases arg with
    | block _ => exact False.elim text
    | text word =>
      have hasWord : (.escaped word) ∈ textWords (.text word :: rest) := by simp [textWords]
      refine .text (simple _ hasWord) (ih text fun w h => simple w ?_)
      change w ∈ .escaped word :: textWords rest
      exact List.mem_cons_of_mem _ h

private theorem printableDeep_of_components (ctx : Ctx) (cs : List Cmd)
    (valid : ∀ c ∈ cs, Reparsable table c)
    (simple : ∀ c ∈ cs, ∀ w ∈ rawWords table c, Simple w)
    (same : cs.Pairwise (fun a b => commandGroup a = commandGroup b))
    (aliases : ∀ c ∈ cs, ctx.flags.noAlias = true ∨
      Build.aliasFor ctx ((rawWords table c).headD []) = none) :
    PrintableDeep ctx cs := by
  induction cs with
  | nil => exact .nil
  | cons c rest ih =>
    cases c with
    | mk i line group flags args =>
      obtain ⟨entry, get, lookup, plain, sorted, uses, text, start, types⟩ := valid (.mk i line group flags args) (by simp)
      have words (w : PrintWord) (mem : w ∈ flagWords flags ++ textWords args) :
          Simple w.raw := by
        apply simple (.mk i line group flags args) (by simp)
        simp only [rawWords, commandWords, get, List.map_cons]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨w, mem, rfl⟩)
      have noAlias := aliases (.mk i line group flags args) (by simp)
      simp only [rawWords, commandWords, get, List.map_cons, List.headD_cons, PrintWord.raw] at noAlias
      refine .cons ⟨entry, get, lookup, plain, sorted, uses, start, types⟩
        (fun w hw => words w (List.mem_append_left _ hw)) ?_ (List.pairwise_cons.mp same).1
        (printableText ctx text (fun w hw => words w (List.mem_append_right _ hw))) ?_
      · simpa [printedName, get] using noAlias
      · exact ih (fun c hc => valid c (List.mem_cons_of_mem _ hc))
          (fun c hc => simple c (List.mem_cons_of_mem _ hc)) (List.pairwise_cons.mp same).2
          (fun c hc => aliases c (List.mem_cons_of_mem _ hc))

theorem Printable.toDeep {ctx : Ctx} {cs : List Cmd} (valid : Printable ctx cs) :
    PrintableDeep ctx cs :=
  printableDeep_of_components ctx cs valid.reparsable valid.simple valid.sameGroup valid.noAlias

private theorem relocatePositionals_text (line next : Nat) {args : List Value} (text : TextOnly args) :
    relocatePositionals line next args = (args, next) := by
  induction args with
  | nil => rw [relocatePositionals]
  | cons arg rest ih =>
    cases arg with
    | block _ => exact False.elim text
    | text word => rw [relocatePositionals, ih text]

private theorem relocateCommands_text (line next : Nat) (current : Option Nat) (cs : List Cmd)
    (valid : ∀ c ∈ cs, Reparsable table c) :
    (relocateCommands line current next cs).1 = cs.map (replaceLocation line (current.getD next)) := by
  induction cs generalizing next current with
  | nil => rw [relocateCommands]; rfl
  | cons c rest ih =>
    cases c with
    | mk i oldLine oldGroup flags args =>
      obtain ⟨_, _, _, _, _, _, text, _, _⟩ := valid (.mk i oldLine oldGroup flags args) (by simp)
      rw [relocateCommands, relocatePositionals_text _ _ text]
      have tail := ih ((if current.isSome then next else next + 1) + 1) (some (current.getD next))
        (fun c hc => valid c (List.mem_cons_of_mem _ hc))
      exact congrArg (List.cons (.mk i line (current.getD next) flags args)) tail

theorem parseString_printList_from_deep (ctx : Ctx) (env : Env) (cs : List Cmd)
    (valid : Printable ctx cs) :
    (parseString ctx env (printList table cs)).result = .ok (cs.map (replaceLocation 0 0)) ∧
    (parseString ctx env (printList table cs)).env = env := by
  simpa [relocate, relocateCommands_text 0 0 none cs valid.reparsable] using
    parseString_printList_deep ctx env cs valid.toDeep

end Tmuxspec.Parse
