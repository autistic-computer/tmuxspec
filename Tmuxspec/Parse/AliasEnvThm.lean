import Tmuxspec.Parse.Parser

namespace Tmuxspec.Parse

namespace Build

def NoAliasName (ctx : Ctx) (noAlias : Bool) : List RawArg → Prop
  | .text name :: _ => noAlias = true ∨ aliasFor ctx name = none
  | _ => True

mutual
  def NoAliases (ctx : Ctx) (noAlias : Bool) : List RawCommand → Prop
    | [] => True
    | (_, args) :: rest =>
      NoAliasName ctx noAlias args ∧ NoAliasesArgs ctx noAlias args ∧ NoAliases ctx noAlias rest

  def NoAliasesArgs (ctx : Ctx) (noAlias : Bool) : List RawArg → Prop
    | [] => True
    | .text _ :: rest => NoAliasesArgs ctx noAlias rest
    | .block raw :: rest => NoAliases ctx noAlias raw ∧ NoAliasesArgs ctx noAlias rest
end

private theorem bind_env (first : Result (α × Cursor)) (next : α × Cursor → Result (β × Cursor))
    (preserves : ∀ value cursor, (next (value, cursor)).env = cursor.env) :
    (first >>= next).env = first.env := by
  cases first with
  | error => rfl
  | ok pair =>
    obtain ⟨value, cursor⟩ := pair
    exact preserves value cursor

mutual
  private theorem commands_env (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (current : Option Group) (raw : List RawCommand) (valid : NoAliases ctx noAlias raw) :
      (commands ops ctx noAlias cursor current raw).env = cursor.env := by
    cases raw with
    | nil => rw [commands]; cases current <;> rfl
    | cons head rest =>
      cases h : head with
      | mk line args =>
        simp only [h, NoAliases] at valid
        obtain ⟨name, nested, tail⟩ := valid
        rw [commands.eq_def]
        cases current
        case' some group =>
          by_cases same : (ctx.flags.oneGroup || group.line == line) = true <;>
            simp only [same, Bool.false_eq_true, ↓reduceIte]
        all_goals
          rw [bind_env]
          · exact command_env ops ctx noAlias _ _ args name nested
          · intro first cursor
            rw [bind_env]
            · exact commands_env ops ctx noAlias cursor _ rest tail
            · intros; rfl
  termination_by (sizeOf raw, 0)
  decreasing_by
    all_goals subst_vars; simp_wf
    all_goals first | omega | (apply Prod.Lex.left; omega)

  private theorem command_env (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (group : Nat) (args : List RawArg) (name : NoAliasName ctx noAlias args)
      (nested : NoAliasesArgs ctx noAlias args) :
      (command ops ctx noAlias cursor group args).env = cursor.env := by
    have direct : (do
        let (values, cursor) ← arguments ops ctx noAlias cursor args
        match ops.parseCmd cursor.line group values with
        | .error message => .error (atLine ctx cursor.line message, cursor.env)
        | .ok cmd => .ok ([setGroup group cmd], allocate cursor) : Result (List Cmd × Cursor)).env =
          cursor.env := by
      rw [bind_env]
      · exact arguments_env ops ctx noAlias cursor args nested
      · intro values last
        dsimp only
        cases ops.parseCmd last.line group values <;> rfl
    rw [command.eq_def]
    by_cases enabled : noAlias = false
    · cases args with
      | nil => simp [enabled, allocate, pure, Except.pure]
      | cons arg suffix =>
        cases arg with
        | block => simp [enabled, allocate, pure, Except.pure]
        | text text =>
          rcases name with disabled | missing
          · simp [enabled] at disabled
          · simp only [dite_eq_left enabled, missing]
            exact direct
    · simp only [dite_eq_right enabled]
      exact direct
  termination_by (sizeOf args, 1)
  decreasing_by simp_wf; exact Prod.Lex.right _ (by decide)

  private theorem arguments_env (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (args : List RawArg) (valid : NoAliasesArgs ctx noAlias args) :
      (arguments ops ctx noAlias cursor args).env = cursor.env := by
    cases args with
    | nil => rw [arguments]; rfl
    | cons head rest =>
      cases head with
      | text text =>
        rw [NoAliasesArgs] at valid
        rw [arguments, bind_env]
        · exact arguments_env ops ctx noAlias cursor rest valid
        · intros; rfl
      | block raw =>
        rw [NoAliasesArgs] at valid
        obtain ⟨nested, tail⟩ := valid
        rw [arguments, bind_env]
        · exact commands_env ops ctx noAlias (allocate cursor) none raw nested
        · intro values last
          rw [bind_env]
          · exact arguments_env ops ctx noAlias last rest tail
          · intros; rfl
  termination_by (sizeOf args, 0)
  decreasing_by
    all_goals subst_vars; simp_wf
    all_goals first | omega | (apply Prod.Lex.left; omega)
end

end Build

theorem build_env_no_alias (ops : BuildOps) (ctx : Ctx) (env : Env) (firstGroup : Nat)
    (raw : List RawCommand) (valid : Build.NoAliases ctx ctx.flags.noAlias raw) :
    (build ops ctx env firstGroup raw).env = env :=
  Build.commands_env ops ctx ctx.flags.noAlias ⟨env, ctx.firstLine, firstGroup⟩ none raw valid

private def singleName : List RawCommand → Option (Nat × Bytes)
  | [(line, [.text name])] => some (line, name)
  | _ => none

private theorem parsedAlias {parsed : Parsed} {line : Nat} {name : Bytes} {env : Env}
    (checked : singleName parsed.commands = some (line, name) ∧ parsed.env = env ∧ parsed.error = none) :
    parsed = ⟨[(line, [.text name])], env, none⟩ := by
  obtain ⟨raw, actual, error⟩ := parsed
  obtain ⟨found, rfl, rfl⟩ := checked
  dsimp only at found
  unfold singleName at found
  split at found <;> simp_all

private theorem parsedAssignment {parsed : Parsed} {env : Env}
    (checked : parsed.commands.isEmpty = true ∧ parsed.env = env ∧ parsed.error = none) :
    parsed = ⟨[], env, none⟩ := by
  obtain ⟨raw, actual, error⟩ := parsed
  obtain ⟨empty, rfl, rfl⟩ := checked
  rw [show raw = [] from List.isEmpty_iff.mp empty]

private theorem buildAssignment (ctx : Ctx) (line : Nat) (name rhs : Bytes) (env updated : Env)
    (enabled : ctx.flags.noAlias = false) (alias : Build.aliasFor ctx name = some rhs)
    (parsed : parseText ctx env rhs = ⟨[], updated, none⟩) :
    build (buildOps ctx) ctx env 0 [(line, [.text name])] = ⟨.ok [], updated⟩ := by
  simp [build, Build.commands, Build.command, Build.allocate, enabled, alias, buildOps, parsed,
    Build.appendSuffix, Build.rebaseCommands, bind, Except.bind, pure, Except.pure]

private def hiddenAlias : Ctx := { aliases := [(bytes "a", bytes "%hidden H=1")] }
private def plainAlias : Ctx := { aliases := [(bytes "a", bytes "H=2")] }
private def hiddenH : Env := Env.empty.put (bytes "H") (bytes "1") true
private def plainH : Env := Env.empty.put (bytes "H") (bytes "2")

theorem alias_assignment_writes :
    let hiddenString := parseString hiddenAlias Env.empty (bytes "a")
    let hiddenArgv := parseArguments hiddenAlias Env.empty [bytes "a"]
    let plainString := parseString plainAlias Env.empty (bytes "%hidden H=1\na")
    let plainArgv := parseArguments plainAlias hiddenH [bytes "a"]
    [hiddenString, hiddenArgv, plainString, plainArgv].map (fun out =>
      out.result.toOption.map List.length) = [some 0, some 0, some 0, some 0] ∧
    [hiddenString.env, hiddenArgv.env, plainString.env, plainArgv.env] =
      [hiddenH, hiddenH, plainH, plainH] := by
  have split : splitArguments 0 [bytes "a"] = [(0, [.text (bytes "a")])] := by
    have word : Build.argumentEnd (bytes "a") = (false, some (bytes "a")) := by decide +kernel
    simp [splitArguments, Build.split, word]
  have hiddenString : parseString hiddenAlias Env.empty (bytes "a") = ⟨.ok [], hiddenH⟩ := by
    have raw : parseText (stringCtx hiddenAlias) Env.empty (Lex.cString (bytes "a")) =
        ⟨[(0, [.text (bytes "a")])], Env.empty, none⟩ := parsedAlias (by decide +kernel)
    simp only [parseString, raw]
    exact buildAssignment _ _ _ (bytes "%hidden H=1") _ _ rfl
      (by decide +kernel) (parsedAssignment (by decide +kernel))
  have hiddenArgv : parseArguments hiddenAlias Env.empty [bytes "a"] = ⟨.ok [], hiddenH⟩ := by
    have raw : splitArguments (argumentsCtx hiddenAlias).firstLine [bytes "a"] = _ := split
    simp only [parseArguments, raw]
    exact buildAssignment _ _ _ (bytes "%hidden H=1") _ _ rfl
      (by decide +kernel) (parsedAssignment (by decide +kernel))
  have plainString : parseString plainAlias Env.empty (bytes "%hidden H=1\na") = ⟨.ok [], plainH⟩ := by
    have raw : parseText (stringCtx plainAlias) Env.empty (Lex.cString (bytes "%hidden H=1\na")) =
        ⟨[(1, [.text (bytes "a")])], hiddenH, none⟩ := parsedAlias (by decide +kernel)
    simp only [parseString, raw]
    exact buildAssignment _ _ _ (bytes "H=2") _ _ rfl
      (by decide +kernel) (parsedAssignment (by decide +kernel))
  have plainArgv : parseArguments plainAlias hiddenH [bytes "a"] = ⟨.ok [], plainH⟩ := by
    have raw : splitArguments (argumentsCtx plainAlias).firstLine [bytes "a"] = _ := split
    simp only [parseArguments, raw]
    exact buildAssignment _ _ _ (bytes "H=2") _ _ rfl
      (by decide +kernel) (parsedAssignment (by decide +kernel))
  simp [hiddenString, hiddenArgv, plainString, plainArgv, Except.toOption]

end Tmuxspec.Parse
