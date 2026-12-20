import Tmuxspec.Parse.RoundNestedDomain

namespace Tmuxspec.Parse

mutual
  def relocateCommands (line : Nat) (current : Option Nat) (next : Nat) :
      List Cmd → List Cmd × Nat
    | [] => ([], if current.isSome then next + 1 else next)
    | .mk i _ _ flags args :: rest =>
      let group := current.getD next
      let start := if current.isSome then next else next + 1
      let (args, next) := relocatePositionals line start args
      let (rest, next) := relocateCommands line (some group) (next + 1) rest
      (.mk i line group flags args :: rest, next)

  def relocatePositionals (line next : Nat) : List Value → List Value × Nat
    | [] => ([], next)
    | .text word :: rest =>
      let (rest, next) := relocatePositionals line next rest
      (.text word :: rest, next)
    | .block cs :: rest =>
      let (cs, next) := relocateCommands line none (next + 1) cs
      let (rest, next) := relocatePositionals line next rest
      (.block cs :: rest, next)
end

def relocate (cs : List Cmd) : List Cmd :=
  (relocateCommands 0 none 0 cs).1

private theorem relocatePositionals_same (line next : Nat) (args : List Value) :
    SamePositionals args (relocatePositionals line next args).1 := by
  induction args generalizing next with
  | nil => rw [relocatePositionals]; exact .nil
  | cons arg rest ih =>
    cases arg with
    | text word =>
      rw [relocatePositionals]
      exact .text word (ih next)
    | block cs =>
      rw [relocatePositionals]
      exact .block _ _ (ih (relocateCommands line none (next + 1) cs).2)

private theorem nestedRawArgs_append (line : Nat) (as bs : List NestedArg) :
    nestedRawArgs line (as ++ bs) = nestedRawArgs line as ++ nestedRawArgs line bs := by
  induction as with
  | nil => simp [nestedRawArgs]
  | cons a as ih => cases a <;> simp [nestedRawArgs, ih]

private theorem nestedRawArgs_words (line : Nat) (words : List PrintWord) :
    nestedRawArgs line (words.map fun w => .text w.raw) = words.map (fun w => .text w.raw) := by
  induction words with
  | nil => simp [nestedRawArgs]
  | cons w ws ih => simp [nestedRawArgs, ih]

private theorem build_flagWords (ctx : Ctx) (cursor last : Build.Cursor)
    (words : List PrintWord) (raw : List RawArg) (values : List Value)
    (built : Build.arguments (buildOps ctx) ctx ctx.flags.noAlias cursor raw =
      .ok (values, last)) :
    Build.arguments (buildOps ctx) ctx ctx.flags.noAlias cursor
      (words.map (fun w => .text w.raw) ++ raw) =
      .ok (typedWords words ++ values, last) := by
  induction words with
  | nil => exact built
  | cons w ws ih =>
    rw [List.map_cons, List.cons_append, Build.arguments, ih]
    simp [typedWords, Function.comp_def, bind, Except.bind, pure, Except.pure]

private theorem build_named (ctx : Ctx) (cursor last : Build.Cursor) (group : Nat)
    (name : Bytes) (raw : List RawArg) (values : List Value)
    (i : Nat) (flags : Args.Flags) (args : List Value)
    (noAlias : ctx.flags.noAlias = true ∨ Build.aliasFor ctx name = none)
    (built : Build.arguments (buildOps ctx) ctx ctx.flags.noAlias cursor raw =
      .ok (values, last))
    (parsed : parseCmd table last.line group (.text name :: values) =
      .ok (.mk i last.line group flags args)) :
    Build.command (buildOps ctx) ctx ctx.flags.noAlias cursor group (.text name :: raw) =
      .ok ([.mk i last.line group flags args], Build.allocate last) := by
  have arguments :
      Build.arguments (buildOps ctx) ctx ctx.flags.noAlias cursor (.text name :: raw) =
        .ok (.text name :: values, last) := by
    simp [Build.arguments, built, bind, Except.bind, pure, Except.pure]
  have parseOp : (buildOps ctx).parseCmd = parseCmd table := rfl
  rw [Build.command.eq_def]
  rcases noAlias with disabled | missing
  · rw [disabled] at arguments
    simp [disabled, arguments, parseOp, parsed, bind, Except.bind, Build.setGroup]
  · cases enabled : ctx.flags.noAlias <;>
      rw [enabled] at arguments <;>
      simp [missing, arguments, parseOp, parsed, bind, Except.bind, Build.setGroup]

mutual
  private theorem build_nestedCommands {ctx : Ctx} {cs : List Cmd}
      (valid : PrintableDeep ctx cs) (env : Env) (line next : Nat) (current : Option Nat) :
      Build.commands (buildOps ctx) ctx ctx.flags.noAlias ⟨env, line, next⟩
          (current.map fun id => ⟨line, id⟩) (nestedRaw line (nestedCommands cs)) =
        .ok ((relocateCommands line current next cs).1,
          ⟨env, line, (relocateCommands line current next cs).2⟩) := by
    cases valid with
    | nil =>
      rw [nestedCommands, nestedRaw, Build.commands, relocateCommands]
      cases current <;> rfl
    | @cons i oldLine oldGroup flags args rest valid _ noAlias _ pos tail =>
      obtain ⟨entry, get, found, namePlain, sorted, uses, startSafe, types⟩ :=
        show ReparsableHead table (.mk i oldLine oldGroup flags args) from valid
      let group := current.getD next
      let start := if current.isSome then next else next + 1
      let moved := relocatePositionals line start args
      have posBuilt := build_nestedPositionals pos env line start
      have flagBuilt := build_flagWords ctx ⟨env, line, start⟩ ⟨env, line, moved.2⟩
        (flagWords flags) (nestedRawArgs line (nestedPositionals args)) moved.1 posBuilt
      have deep : ReparsableDeep table (.mk i oldLine oldGroup flags args) := by
        rw [ReparsableDeep]
        exact ⟨valid, pos.reparsable⟩
      have parsed := parseCmd_blockValues deep get (relocatePositionals_same line start args) line group
      have nameEq : printedName table i = entry.name := by simp [printedName, get]
      have head := build_named ctx ⟨env, line, start⟩ ⟨env, line, moved.2⟩ group entry.name
        _ _ i flags moved.1 (nameEq ▸ noAlias) flagBuilt parsed
      have tailBuilt := build_nestedCommands tail env line (moved.2 + 1) (some group)
      simp only [nestedCommands, nestedRaw, nestedRawArgs_append, nestedFlagWords, nestedRawArgs_words, nameEq]
      rw [relocateCommands, Build.commands.eq_def]
      cases current <;>
        simp only [Option.map_none, Option.map_some, Bool.or_true, beq_self_eq_true, ite_true,
          Option.getD_none, Option.getD_some, Option.isSome_none, Option.isSome_some,
          Bool.false_eq_true, ite_false, group, start, moved, Build.allocate] at head tailBuilt ⊢ <;>
        rw [head] <;>
        simp only [bind, Except.bind] <;>
        rw [tailBuilt] <;> rfl
  termination_by sizeOf cs
  decreasing_by all_goals subst_vars; simp_wf; omega

  private theorem build_nestedPositionals {ctx : Ctx} {args : List Value}
      (valid : PrintableDeepArgs ctx args) (env : Env) (line next : Nat) :
      Build.arguments (buildOps ctx) ctx ctx.flags.noAlias ⟨env, line, next⟩
          (nestedRawArgs line (nestedPositionals args)) =
        .ok ((relocatePositionals line next args).1,
          ⟨env, line, (relocatePositionals line next args).2⟩) := by
    cases valid with
    | nil => rw [nestedPositionals, nestedRawArgs, Build.arguments, relocatePositionals]
    | @text word rest _ valid =>
      have tail := build_nestedPositionals valid env line next
      rw [nestedPositionals, nestedRawArgs, Build.arguments, relocatePositionals]
      dsimp only at tail ⊢
      rw [tail]
      rfl
    | @block cs rest valid tail =>
      let moved := relocateCommands line none (next + 1) cs
      have built := build_nestedCommands valid env line (next + 1) none
      have restBuilt := build_nestedPositionals tail env line moved.2
      rw [nestedPositionals, nestedRawArgs, Build.arguments, relocatePositionals]
      dsimp only [Build.allocate, Option.map_none] at built restBuilt ⊢
      rw [built]
      simp only [bind, Except.bind]
      rw [restBuilt]
      rfl
  termination_by sizeOf args
  decreasing_by all_goals subst_vars; simp_wf; omega
end

theorem build_nested {ctx : Ctx} {cs : List Cmd} (valid : PrintableDeep ctx cs)
    (env : Env) (firstGroup : Nat) :
    build (buildOps ctx) ctx env firstGroup (nestedRaw ctx.firstLine (nestedCommands cs)) =
      ⟨.ok (relocateCommands ctx.firstLine none firstGroup cs).1, env⟩ := by
  have built := build_nestedCommands valid env ctx.firstLine firstGroup none
  unfold build
  dsimp only [Option.map_none] at built
  rw [built]
  rfl

end Tmuxspec.Parse
