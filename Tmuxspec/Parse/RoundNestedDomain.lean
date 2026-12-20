import Tmuxspec.Parse.RoundNestedArgs
import Tmuxspec.Parse.RoundNestedLex

namespace Tmuxspec.Parse

def printedName (entries : Array Entry) (index : Nat) : Bytes :=
  (entries[index]?.map Entry.name).getD []

mutual
  inductive PrintableDeep (ctx : Ctx) : List Cmd → Prop where
    | nil : PrintableDeep ctx []
    | cons {i line group : Nat} {flags : Args.Flags} {args : List Value} {rest : List Cmd} :
        ReparsableHead table (.mk i line group flags args) →
        (∀ w ∈ flagWords flags, Simple w.raw) →
        (ctx.flags.noAlias = true ∨ Build.aliasFor ctx (printedName table i) = none) →
        (∀ next ∈ rest, group = commandGroup next) →
        PrintableDeepArgs ctx args →
        PrintableDeep ctx rest →
        PrintableDeep ctx (.mk i line group flags args :: rest)

  inductive PrintableDeepArgs (ctx : Ctx) : List Value → Prop where
    | nil : PrintableDeepArgs ctx []
    | text : Simple word → PrintableDeepArgs ctx rest → PrintableDeepArgs ctx (.text word :: rest)
    | block : PrintableDeep ctx cs → PrintableDeepArgs ctx rest →
        PrintableDeepArgs ctx (.block cs :: rest)
end

mutual
  theorem PrintableDeep.reparsable {ctx : Ctx} {cs : List Cmd} (valid : PrintableDeep ctx cs) :
      ReparsableCommands table cs := by
    cases valid with
    | nil => simp [ReparsableCommands]
    | cons head _ _ _ args tail =>
      rw [ReparsableCommands, ReparsableDeep]
      exact ⟨⟨head, args.reparsable⟩, tail.reparsable⟩
  termination_by sizeOf cs
  decreasing_by all_goals subst_vars; simp_wf; omega

  theorem PrintableDeepArgs.reparsable {ctx : Ctx} {args : List Value}
      (valid : PrintableDeepArgs ctx args) : ReparsablePositionals table args := by
    cases valid with
    | nil => simp [ReparsablePositionals]
    | text _ tail => rw [ReparsablePositionals]; exact tail.reparsable
    | block cs tail => rw [ReparsablePositionals]; exact ⟨cs.reparsable, tail.reparsable⟩
  termination_by sizeOf args
  decreasing_by all_goals subst_vars; simp_wf; omega
end

def nestedFlagWords (flags : Args.Flags) : List NestedArg :=
  (flagWords flags).map (fun w => .text w.raw)

mutual
  def nestedCommands : List Cmd → List NestedCommand
    | [] => []
    | .mk i _ _ flags args :: rest =>
      (printedName table i, nestedFlagWords flags ++ nestedPositionals args) :: nestedCommands rest

  def nestedPositionals : List Value → List NestedArg
    | [] => []
    | .text word :: rest => .text word :: nestedPositionals rest
    | .block cs :: rest => .block (nestedCommands cs) :: nestedPositionals rest
end

private def spacedWords : List Bytes → Bytes
  | [] => []
  | w :: rest => 32 :: (w ++ spacedWords rest)

private theorem spacedWords_intercalate (ws : List Bytes) :
    spacedWords ws = if ws.isEmpty then [] else 32 :: (bytes " ").intercalate ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    cases rest with
    | nil => simp [spacedWords, List.intercalate]
    | cons v rest =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at ih ⊢
      rw [spacedWords, ih, List.intercalate_cons_cons]
      simp [show bytes " " = [32] by decide +kernel, List.append_assoc]

private theorem name_spacedWords (name : Bytes) (ws : List Bytes) :
    (if ws.isEmpty then name else name ++ bytes " " ++ (bytes " ").intercalate ws) =
      name ++ spacedWords ws := by
  rw [spacedWords_intercalate]
  cases ws <;> simp [show bytes " " = [32] by decide +kernel, List.append_assoc]

private theorem spacedWords_append (ws vs : List Bytes) :
    spacedWords (ws ++ vs) = spacedWords ws ++ spacedWords vs := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [spacedWords, ih, List.append_assoc]

private theorem printedNestedArgs_append (as bs : List NestedArg) :
    printedNestedArgs (as ++ bs) = printedNestedArgs as ++ printedNestedArgs bs := by
  induction as with
  | nil => simp [printedNestedArgs]
  | cons a as ih => cases a <;> simp [printedNestedArgs, ih, List.append_assoc]

private theorem spacedFlags (ws : List PrintWord) (plain : ∀ w ∈ ws, w.PlainLiteral) :
    spacedWords (ws.map PrintWord.printed) =
      printedNestedArgs (ws.map (fun w => .text w.raw)) := by
  induction ws with
  | nil => simp [spacedWords, printedNestedArgs]
  | cons w ws ih =>
    have word : w.printed = escape w.raw := by
      have valid := plain w (by simp)
      cases w with
      | literal word => exact (escape_plain word valid.1 valid.2).symm
      | escaped word => rfl
    simp [spacedWords, printedNestedArgs, word, ih (fun w hw => plain w (List.mem_cons_of_mem _ hw))]

mutual
  theorem printList_nested {ctx : Ctx} {cs : List Cmd} (valid : PrintableDeep ctx cs) :
      printList table cs = printedNested (nestedCommands cs) := by
    cases valid with
    | nil => simp [printList, printedNested, nestedCommands]
    | @cons i line group flags args rest valid _ _ same pos tail =>
      obtain ⟨entry, get, _, namePlain, _, uses, _, _⟩ := valid
      have cmd : printCmd table (.mk i line group flags args) =
          escape entry.name ++ printedNestedArgs (nestedFlagWords flags ++ nestedPositionals args) := by
        simp only [printCmd, get]
        rw [name_spacedWords, spacedWords_append, printFlags_words, printedNestedArgs_append]
        change entry.name ++ (spacedWords ((flagWords flags).map PrintWord.printed) ++
          spacedWords (printPositionals table args)) = _
        rw [spacedFlags _ (flagWords_plain uses), spacedPositionals pos,
          escape_plain _ namePlain.1 namePlain.2]
        rfl
      have restEq := printList_nested tail
      rw [printList, cmd, restEq, nestedCommands, printedNested]
      simp only [printedName, get, Option.map_some, Option.getD_some]
      cases rest with
      | nil => simp [nestedCommands, printedNested]
      | cons next rest =>
        have groupEq : commandGroup (.mk i line group flags args) = commandGroup next := same next (by simp)
        simp only [List.head?_cons, groupEq, ite_true]
        cases next
        simp [nestedCommands, show bytes " ; " = [32, 59, 32] by decide +kernel, List.append_assoc]
  termination_by sizeOf cs
  decreasing_by all_goals subst_vars; simp_wf; omega

  private theorem spacedPositionals {ctx : Ctx} {args : List Value}
      (valid : PrintableDeepArgs ctx args) :
      spacedWords (printPositionals table args) = printedNestedArgs (nestedPositionals args) := by
    cases valid with
    | nil => simp [printPositionals, spacedWords, printedNestedArgs, nestedPositionals]
    | text _ rest =>
      simp [printPositionals, printValue, spacedWords, nestedPositionals, printedNestedArgs,
        spacedPositionals rest]
    | block cs rest =>
      simp [printPositionals, printValue, spacedWords, nestedPositionals, printedNestedArgs,
        printList_nested cs, spacedPositionals rest, List.append_assoc,
        show bytes "{ " = [123, 32] by decide +kernel,
        show bytes " }" = [32, 125] by decide +kernel]
  termination_by sizeOf args
  decreasing_by all_goals subst_vars; simp_wf; omega
end

private theorem simpleFlagWords (ws : List PrintWord) (simple : ∀ w ∈ ws, Simple w.raw) :
    NestedSimpleArgs (ws.map fun w => .text w.raw) := by
  induction ws with
  | nil => exact .nil
  | cons w ws ih => exact .text (simple w (by simp)) (ih fun v h => simple v (List.mem_cons_of_mem _ h))

private theorem nestedSimpleArgs_append {as bs : List NestedArg} (left : NestedSimpleArgs as)
    (right : NestedSimpleArgs bs) : NestedSimpleArgs (as ++ bs) := by
  cases left with
  | nil => exact right
  | text word rest => exact .text word (nestedSimpleArgs_append rest right)
  | block cs rest => exact .block cs (nestedSimpleArgs_append rest right)
termination_by as.length
decreasing_by all_goals subst_vars; simp

mutual
  theorem nestedCommands_simple {ctx : Ctx} {cs : List Cmd} (valid : PrintableDeep ctx cs) :
      NestedSimple (nestedCommands cs) := by
    cases valid with
    | nil => rw [nestedCommands]; exact .nil
    | @cons i line group flags args rest valid simple _ _ pos tail =>
      obtain ⟨entry, get, _, plain, _⟩ := valid
      rw [nestedCommands, printedName, get]
      exact .cons (simple_plain entry.name plain.1 plain.2)
        (nestedSimpleArgs_append (simpleFlagWords _ simple) (nestedPositionals_simple pos))
        (nestedCommands_simple tail)
  termination_by sizeOf cs
  decreasing_by all_goals subst_vars; simp_wf; omega

  private theorem nestedPositionals_simple {ctx : Ctx} {args : List Value}
      (valid : PrintableDeepArgs ctx args) : NestedSimpleArgs (nestedPositionals args) := by
    cases valid with
    | nil => rw [nestedPositionals]; exact .nil
    | text word rest => rw [nestedPositionals]; exact .text word (nestedPositionals_simple rest)
    | block cs rest =>
      rw [nestedPositionals]
      exact .block (nestedCommands_simple cs) (nestedPositionals_simple rest)
  termination_by sizeOf args
  decreasing_by all_goals subst_vars; simp_wf; omega
end

theorem lexTrace_printList_deep {ctx : Ctx} {cs : List Cmd} (valid : PrintableDeep ctx cs)
    (env : Env) :
    LexTrace ctx env ctx.firstLine (LexState.start (printList table cs) ctx.firstLine)
      (nestedTokens (nestedCommands cs) ++ [.newline, .eof]) := by
  rw [printList_nested valid]
  exact lexTrace_printedNested ctx env ctx.firstLine _ (nestedCommands_simple valid)

end Tmuxspec.Parse
