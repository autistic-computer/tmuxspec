import Tmuxspec.Parse.Parser

namespace Tmuxspec.Parse

section
variable [Utf8Locale]

namespace BuildVerbose

open Build

structure Trace where
  line : Nat
  reversed : List Bytes := []

abbrev Result (α : Type) := Build.Result (α × Cursor) × Trace

private def thenBuild (first : Result α) (next : α × Cursor → Trace → Result β) : Result β :=
  match first with
  | (.error error, trace) => (.error error, trace)
  | (.ok value, trace) => next value trace

omit [Utf8Locale] in
private theorem thenBuild_result (first : Result α) (next : α × Cursor → Trace → Result β)
    (base : Build.Result (α × Cursor)) (finish : α × Cursor → Build.Result (β × Cursor))
    (hfirst : first.1 = base) (hnext : ∀ value trace, (next value trace).1 = finish value) :
    (thenBuild first next).1 = (base >>= finish) := by
  subst base
  obtain ⟨result, trace⟩ := first
  cases result with
  | error => rfl
  | ok value => exact hnext value trace

def Trace.emit (trace : Trace) (text : Bytes) : Trace :=
  { trace with reversed := text :: trace.reversed }

def Trace.flush (trace : Trace) (ctx : Ctx) (reversed : List Cmd) : Trace :=
  let text := printList table reversed.reverse
  trace.emit (match ctx.file with
    | none => bytes s!"{trace.line}: " ++ text
    | some _ => (atLine ctx trace.line text).message)

def failAt (ctx : Ctx) (line : Nat) (trace : Trace) (message : Bytes) (env : Env) : Result α :=
  (.error (atLine ctx line message, env), trace.emit (atLine ctx trace.line message).message)

def emptyAliasTrace (ctx : Ctx) (cursor : Cursor) (rhs : Bytes) (trace : Trace) : Trace :=
  let (_, last) := lexAll ctx cursor.env (Lex.cString rhs) ctx.firstLine
  { trace with line := aliasLine ctx cursor.line last.line }

mutual
  def commands (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (current : Option Group) (raw : List RawCommand) (pending : List Cmd) (trace : Trace) :
      Result (List Cmd) :=
    match raw with
    | [] =>
      if current.isSome then (.ok ([], allocate cursor), trace.flush ctx pending)
      else (.ok ([], cursor), trace)
    | (line, args) :: rest =>
      let (group, cursor, pending, trace) :=
        match current with
        | some group =>
          if ctx.flags.oneGroup || group.line == line then (group, cursor, pending, trace)
          else
            let cursor := allocate cursor
            (⟨line, cursor.nextGroup⟩, allocate cursor, [], trace.flush ctx pending)
        | none => (⟨line, cursor.nextGroup⟩, allocate cursor, [], trace)
      thenBuild (command ops ctx noAlias { cursor with line } group.id args { trace with line })
        fun (first, cursor) trace =>
          thenBuild (commands ops ctx noAlias cursor (some group) rest (first.reverseAux pending) trace)
            fun (rest, cursor) trace => (.ok (first ++ rest, cursor), trace)
  termination_by (aliasRank noAlias, sizeOf raw, 0)

  def command (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (group : Nat) (args : List RawArg) (trace : Trace) : Result (List Cmd) :=
    let direct := fun () =>
      thenBuild (arguments ops ctx noAlias cursor args trace) fun (values, cursor) trace =>
        match ops.parseCmd cursor.line group values with
        | .error message => failAt ctx cursor.line trace message cursor.env
        | .ok cmd => (.ok ([setGroup group cmd], allocate cursor), trace)
    if _enabled : noAlias = false then
      match args with
      | .text name :: suffix =>
        match aliasFor ctx name with
        | none => direct ()
        | some rhs =>
          let parsed := ops.parseText cursor.env rhs
          match parsed.error with
          | some error =>
            let line := aliasLine ctx cursor.line error.line
            failAt ctx line { trace with line } error.message parsed.env
          | none =>
            let raw := appendSuffix suffix (rebaseCommands ctx cursor.line parsed.commands)
            let trace := if raw.isEmpty then emptyAliasTrace ctx cursor rhs trace else trace
            thenBuild (commands ops ctx true (allocate { cursor with env := parsed.env }) none raw [] trace)
              fun (built, cursor) trace => (.ok (built.map (setGroup group), cursor), trace)
      | _ => (.ok ([], allocate cursor), trace)
    else direct ()
  termination_by (aliasRank noAlias, sizeOf args, 1)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.right; decide)
      | (apply Prod.Lex.left; simp [aliasRank, _enabled])

  def arguments (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (args : List RawArg) (trace : Trace) : Result (List Value) :=
    match args with
    | [] => (.ok ([], cursor), trace)
    | .text text :: rest =>
      thenBuild (arguments ops ctx noAlias cursor rest trace)
        fun (values, cursor) trace => (.ok (.text text :: values, cursor), trace)
    | .block raw :: rest =>
      thenBuild (commands ops ctx noAlias (allocate cursor) none raw [] trace)
        fun (nested, cursor) trace =>
          thenBuild (arguments ops ctx noAlias cursor rest trace)
            fun (values, cursor) trace => (.ok (.block nested :: values, cursor), trace)
  termination_by (aliasRank noAlias, sizeOf args, 0)
end

mutual
  private theorem commands_result (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (current : Option Group) (raw : List RawCommand) (pending : List Cmd) (trace : Trace) :
      (commands ops ctx noAlias cursor current raw pending trace).1 =
        Build.commands ops ctx noAlias cursor current raw := by
    cases raw with
    | nil =>
      rw [commands, Build.commands]
      cases current <;> rfl
    | cons head rest =>
      obtain ⟨line, args⟩ := head
      rw [commands.eq_def, Build.commands.eq_def]
      cases current
      case' some group =>
        by_cases same : (ctx.flags.oneGroup || group.line == line) = true <;>
          simp only [same, ↓reduceIte]
      all_goals
        apply thenBuild_result
        · apply command_result
        · rintro ⟨first, cursor⟩ trace
          apply thenBuild_result
          · apply commands_result
          · rintro ⟨rest, cursor⟩ trace
            rfl
  termination_by (aliasRank noAlias, sizeOf raw, 0)

  private theorem command_result (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (group : Nat) (args : List RawArg) (trace : Trace) :
      (command ops ctx noAlias cursor group args trace).1 =
        Build.command ops ctx noAlias cursor group args := by
    have direct :
        (thenBuild (arguments ops ctx noAlias cursor args trace) fun (values, cursor) trace =>
          match ops.parseCmd cursor.line group values with
          | .error message => failAt ctx cursor.line trace message cursor.env
          | .ok cmd => (.ok ([setGroup group cmd], allocate cursor), trace)).1 =
        (do
          let (values, cursor) ← Build.arguments ops ctx noAlias cursor args
          match ops.parseCmd cursor.line group values with
          | .error message => .error (atLine ctx cursor.line message, cursor.env)
          | .ok cmd => .ok ([setGroup group cmd], allocate cursor)) := by
      apply thenBuild_result
      · apply arguments_result
      · rintro ⟨values, cursor⟩ trace
        dsimp only
        cases ops.parseCmd cursor.line group values <;> rfl
    rw [command.eq_def, Build.command.eq_def]
    by_cases enabled : noAlias = false
    · cases args with
      | nil => simp only [dite_eq_left enabled]; rfl
      | cons arg suffix =>
        cases arg with
        | block => simp only [dite_eq_left enabled]; rfl
        | text name =>
          cases found : aliasFor ctx name with
          | none =>
            simp only [dite_eq_left enabled, found]
            exact direct
          | some rhs =>
            cases failed : (ops.parseText cursor.env rhs).error with
            | some error => simp only [dite_eq_left enabled, found, failed]; rfl
            | none =>
              simp only [dite_eq_left enabled, found, failed]
              apply thenBuild_result
              · apply commands_result
              · rintro ⟨built, cursor⟩ trace
                rfl
    · simp only [dite_eq_right enabled]
      exact direct
  termination_by (aliasRank noAlias, sizeOf args, 1)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.right; decide)
      | (apply Prod.Lex.left; simp [aliasRank, enabled])

  private theorem arguments_result (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (args : List RawArg) (trace : Trace) :
      (arguments ops ctx noAlias cursor args trace).1 =
        Build.arguments ops ctx noAlias cursor args := by
    cases args with
    | nil => rw [arguments, Build.arguments]
    | cons head rest =>
      cases head with
      | text text =>
        rw [arguments, Build.arguments]
        apply thenBuild_result
        · apply arguments_result
        · rintro ⟨values, cursor⟩ trace
          rfl
      | block raw =>
        rw [arguments, Build.arguments]
        apply thenBuild_result
        · apply commands_result
        · rintro ⟨nested, cursor⟩ trace
          apply thenBuild_result
          · apply arguments_result
          · rintro ⟨values, cursor⟩ trace
            rfl
  termination_by (aliasRank noAlias, sizeOf args, 0)
end

private theorem arguments_text (ops : BuildOps) (ctx : Ctx) (cursor : Cursor)
    (words : List Bytes) (trace : Trace) :
    arguments ops ctx false cursor (words.map RawArg.text) trace =
      (.ok (words.map Value.text, cursor), trace) := by
  induction words with
  | nil => rw [List.map_nil, arguments]; rfl
  | cons word words ih => simp [arguments, ih, thenBuild]

private theorem command_text (ops : BuildOps) (ctx : Ctx) (cursor : Cursor)
    (group : Nat) (name : Bytes) (args : List Bytes) (cmd : Cmd) (trace : Trace)
    (alias : aliasFor ctx name = none)
    (parsed : ops.parseCmd cursor.line group ((name :: args).map Value.text) = .ok cmd)
    (inGroup : setGroup group cmd = cmd) :
    command ops ctx false cursor group ((name :: args).map RawArg.text) trace =
      (.ok ([cmd], allocate cursor), trace) := by
  have values := arguments_text ops ctx cursor (name :: args) trace
  simp only [List.map_cons] at parsed values ⊢
  rw [command.eq_def]
  simp [alias, values, thenBuild, parsed, inGroup]

omit [Utf8Locale] in
private theorem thenBuild_trace (first : Result α) (next : α × Cursor → Trace → Result β)
    (same : ∀ value trace, (next value trace).2 = trace) :
    (thenBuild first next).2 = first.2 := by
  obtain ⟨result, trace⟩ := first
  cases result with
  | error => rfl
  | ok value => exact same value trace

theorem commands_flat_trace (ops : BuildOps) (ctx : Ctx) (line group : Nat)
    (words : Cmd → List Bytes) (cs : List Cmd) (cursor : Cursor)
    (current : Option Group) (pending : List Cmd) (lines : List Bytes)
    (start : current = some ⟨line, group⟩ ∨
      current = none ∧ cursor.nextGroup = group ∧ pending = [])
    (nonempty : current = none → cs ≠ [])
    (parsed : ∀ c ∈ cs, ∃ name args, words c = name :: args ∧ aliasFor ctx name = none ∧
      ops.parseCmd line group ((name :: args).map Value.text) = .ok c ∧ setGroup group c = c) :
    (commands ops ctx false cursor current
      (cs.map (fun c => (line, (words c).map RawArg.text))) pending ⟨line, lines⟩).2 =
      (Trace.flush ⟨line, lines⟩ ctx (cs.reverse ++ pending)) := by
  induction cs generalizing cursor current pending with
  | nil =>
    rcases start with rfl | ⟨rfl, _⟩
    · rw [List.map_nil, commands]; rfl
    · exact (nonempty rfl rfl).elim
  | cons c cs ih =>
    obtain ⟨name, args, head, alias, parses, inGroup⟩ := parsed c (by simp)
    have headCommand (cursor : Cursor) (pending : List Cmd) :
        (thenBuild (command ops ctx false { cursor with line } group
          ((name :: args).map RawArg.text) ⟨line, lines⟩) fun (first, cursor) trace =>
          thenBuild (commands ops ctx false cursor (some ⟨line, group⟩)
            (cs.map (fun c => (line, (words c).map RawArg.text))) (first.reverseAux pending) trace)
            fun (rest, cursor) trace => (.ok (first ++ rest, cursor), trace)).2 =
          Trace.flush ⟨line, lines⟩ ctx (cs.reverse ++ c :: pending) := by
      rw [command_text ops ctx _ _ _ _ _ _ alias parses inGroup]
      change (thenBuild (commands ops ctx false (allocate { cursor with line }) (some ⟨line, group⟩)
        (cs.map (fun c => (line, (words c).map RawArg.text))) (c :: pending) ⟨line, lines⟩)
        (fun (rest, cursor) trace => (.ok (c :: rest, cursor), trace))).2 = _
      rw [thenBuild_trace _ _ (by rintro ⟨_, _⟩ _; rfl)]
      exact ih _ _ _ (.inl rfl) (by simp)
        (fun d mem => parsed d (List.mem_cons_of_mem _ mem))
    simp only [List.map_cons, head, List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [commands.eq_def]
    rcases start with rfl | ⟨rfl, sameGroup, rfl⟩
    · simpa only [beq_self_eq_true, Bool.or_true, ite_true, List.map_cons] using
        headCommand cursor pending
    · simpa only [sameGroup, List.map_cons] using headCommand (allocate cursor) []

end BuildVerbose

def buildVerbose (ops : BuildOps) (ctx : Ctx) (env : Env) (firstGroup : Nat) (raw : List RawCommand) :
    Outcome × List Bytes :=
  let (result, trace) := BuildVerbose.commands ops ctx ctx.flags.noAlias
    ⟨env, ctx.firstLine, firstGroup⟩ none raw [] ⟨ctx.firstLine, []⟩
  (result.toOutcome, trace.reversed.reverse)

theorem buildVerbose_result (ops : BuildOps) (ctx : Ctx) (env : Env) (firstGroup : Nat)
    (raw : List RawCommand) : build ops ctx env firstGroup raw =
      (buildVerbose ops ctx env firstGroup raw).1 := by
  unfold build buildVerbose
  change _ = (BuildVerbose.commands ops ctx ctx.flags.noAlias
    ⟨env, ctx.firstLine, firstGroup⟩ none raw [] ⟨ctx.firstLine, []⟩).1.toOutcome
  rw [BuildVerbose.commands_result]

def sourceCtx (ctx : Ctx) (name : Bytes) : Ctx :=
  { ctx with file := some (Lex.cString name), firstLine := 1, flags := { parseOnly := true } }

def sourceFile (ctx : Ctx) (env : Env) (name input : Bytes) : Bytes × Env :=
  let ctx := sourceCtx ctx name
  if input.isEmpty then ([], env)
  else
    let parsed := parseText ctx env input
    match parsed.error with
    | some error => ((Build.atLine ctx error.line error.message).message ++ [10], parsed.env)
    | none =>
      if parsed.commands.isEmpty then ([], parsed.env)
      else
        let (built, lines) := buildVerbose (buildOps ctx) ctx parsed.env 0 parsed.commands
        (lines.flatMap (· ++ [10]), built.env)

end

example : (sourceFile {} Env.empty (bytes "-") (bytes "\n# comment\n")).1 = [] := by decide +kernel

example :
    (sourceFile {} Env.empty (bytes "-") (bytes "%if 0\nlist-sessions\n%endif\n")).1 = [] := by decide +kernel

example :
    (sourceFile {} Env.empty (bytes "-") (bytes "list-sessions\n;")).1 =
      bytes "-:2: syntax error\n" := by decide +kernel

end Tmuxspec.Parse
