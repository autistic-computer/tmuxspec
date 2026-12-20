import Tmuxspec.Parse.GrammarThm
import Tmuxspec.Parse.AliasEnvThm
import Tmuxspec.Parse.Trace

namespace Tmuxspec.Parse

open Grammar

private theorem lineTraceLine {ctx : Ctx} {env : Env} {n : Nat} {s : LexState}
    {finished : LexState → Prop} {tokens : List Token}
    (trace : LineTrace ctx env n finished s tokens) : s.line = n := by
  cases trace with
  | done _ line _ => exact line
  | step line _ _ => exact line

private def flatState (env : Env) (phase : Phase) : State :=
  { env, phase }

private theorem readLineStep {ctx : Ctx} {env : Env} {n fuel : Nat}
    {finished : LexState → Prop} {s : LexState} {token : Token} {tail : List Token}
    {before after : State}
    (trace : LineTrace ctx env n finished s (token :: tail))
    (transition : step ctx before n token = .next after) (sameEnv : before.env = env) :
    ∃ next, LineTrace ctx env n finished next tail ∧
      readTokens (lexer ctx) ctx before s (fuel + 1) =
        readTokens (lexer ctx) ctx after next fuel := by
  cases trace with
  | step _ lexed rest =>
    exact ⟨_, rest, by simp only [readTokens, lexer, sameEnv, lexed, lineTraceLine rest, transition]⟩

private theorem readLineWords {ctx : Ctx} {env : Env} {n : Nat}
    {finished : LexState → Prop}
    (before : List RawCommand) (words : List Bytes) (tail : List Token) (fuel : Nat)
    (rev : List RawArg) {s : LexState} (trace : LineTrace ctx env n finished s (words.map Token.word ++ tail)) :
    ∃ next, LineTrace ctx env n finished next tail ∧
      readTokens (lexer ctx) ctx (flatState env (.named before rev)) s (words.length + fuel) =
        readTokens (lexer ctx) ctx
          (flatState env (.named before ((words.map RawArg.text).reverse ++ rev))) next fuel := by
  induction words generalizing s rev with
  | nil => exact ⟨s, trace, by simp⟩
  | cons word words ih =>
    change LineTrace ctx env n finished s (.word word :: (words.map Token.word ++ tail)) at trace
    have transition : step ctx (flatState env (.named before rev)) n (.word word) =
        .next (flatState env (.named before (.text word :: rev))) := rfl
    obtain ⟨next, rest, read⟩ :=
      readLineStep (fuel := words.length + fuel) trace transition rfl
    obtain ⟨last, suffix, finish⟩ := ih (.text word :: rev) rest
    refine ⟨last, suffix, ?_⟩
    simpa [Nat.succ_add, List.reverse_cons, List.append_assoc] using read.trans finish

private def flatLineEnd : List (List Bytes) → List Token
  | [] => [.newline]
  | words :: rest => .semicolon :: (flatTokens (words :: rest) ++ [.newline])

private theorem flatLineTokens_cons (words : List Bytes) (cs : List (List Bytes)) :
    flatTokens (words :: cs) ++ [.newline] = words.map Token.word ++ flatLineEnd cs := by
  cases cs <;> simp [flatTokens, flatLineEnd, List.append_assoc]

private def FlatFinish (ctx : Ctx) (env : Env) (fuel : Nat) (s : LexState) : Prop :=
  ∀ rev extra, readTokens (lexer ctx) ctx { env, lines := rev, hasLine := true } s (fuel + extra) =
    ⟨rev.reverse, env, none⟩

private theorem readLineClose {ctx : Ctx} {env : Env} {n fuel : Nat} {s : LexState} {phase : Phase}
    (rev : List RawCommand) (extra : Nat)
    (trace : LineTrace ctx env n (FlatFinish ctx env fuel) s [.newline])
    (transition : step ctx (flatState env phase) n .newline =
      .next { env, lines := rev, hasLine := true }) :
    readTokens (lexer ctx) ctx (flatState env phase) s (1 + (fuel + extra)) =
      ⟨rev.reverse, env, none⟩ := by
  obtain ⟨next, rest, read⟩ := readLineStep (fuel := fuel + extra) trace transition rfl
  rw [Nat.add_comm 1, read]
  cases rest with
  | done _ _ finish => exact finish rev extra

private theorem readLineNamed {ctx : Ctx} {env : Env} {n fuel : Nat} (extra : Nat)
    (cs : List (List Bytes)) (nonempty : ∀ c ∈ cs, c ≠ [])
    (before : List RawCommand) (name : Bytes) (args : List Bytes) {s : LexState}
    (trace : LineTrace ctx env n (FlatFinish ctx env fuel) s (args.map Token.word ++ flatLineEnd cs)) :
    readTokens (lexer ctx) ctx (flatState env (.named before [.text name])) s
      ((args.map Token.word ++ flatLineEnd cs).length + (fuel + extra)) =
      ⟨before.reverse ++ (n, (name :: args).map RawArg.text) :: flatRaw n cs, env, none⟩ := by
  induction cs generalizing before name args s with
  | nil =>
    obtain ⟨next, rest, read⟩ := readLineWords before args (flatLineEnd []) (1 + (fuel + extra)) [.text name] trace
    have lengthEq : (args.map Token.word ++ flatLineEnd []).length + (fuel + extra) =
        args.length + (1 + (fuel + extra)) := by simp [flatLineEnd, Nat.add_assoc]
    rw [lengthEq, read]
    have transition : step ctx
        (flatState env (.named before ((args.map RawArg.text).reverse ++ [.text name]))) n .newline =
          .next { env, lines := (n, (name :: args).map RawArg.text) :: before, hasLine := true } := by
      simp [step, flatState, currentScope, finishCommands, finishStatement, List.reverse_append]
    simpa [flatRaw, List.reverse_cons] using readLineClose _ extra rest transition
  | cons words cs ih =>
    cases words with
    | nil => exact (nonempty [] (by simp) rfl).elim
    | cons nextName nextArgs =>
      let tail := nextArgs.map Token.word ++ flatLineEnd cs
      have ends : flatLineEnd ((nextName :: nextArgs) :: cs) = .semicolon :: .word nextName :: tail := by
        change .semicolon :: (flatTokens ((nextName :: nextArgs) :: cs) ++ [.newline]) = _
        rw [flatLineTokens_cons]
        rfl
      rw [ends] at trace ⊢
      let remaining := tail.length + (fuel + extra)
      obtain ⟨next, rest, read⟩ :=
        readLineWords before args (.semicolon :: .word nextName :: tail) (remaining + 1 + 1) [.text name] trace
      have lengthEq :
          (args.map Token.word ++ .semicolon :: .word nextName :: tail).length + (fuel + extra) =
            args.length + (remaining + 1 + 1) := by
        simp [remaining]
        omega
      rw [lengthEq, read]
      let doneCmd : RawCommand := (n, (name :: args).map RawArg.text)
      have semi : step ctx
          (flatState env (.named before ((args.map RawArg.text).reverse ++ [.text name]))) n .semicolon =
            .next (flatState env (.afterSemi (doneCmd :: before))) := by
        simp [step, flatState, currentScope, finishCommands, doneCmd, List.reverse_append]
      obtain ⟨next, rest, read⟩ := readLineStep (fuel := remaining + 1) rest semi rfl
      rw [read]
      have word : step ctx (flatState env (.afterSemi (doneCmd :: before))) n (.word nextName) =
          .next (flatState env (.named (doneCmd :: before) [.text nextName])) := rfl
      obtain ⟨next, rest, read⟩ := readLineStep (fuel := remaining) rest word rfl
      rw [read]
      simpa [doneCmd, flatRaw, List.reverse_cons, List.append_assoc, remaining, tail] using
        ih (fun c h => nonempty c (List.mem_cons_of_mem _ h)) (doneCmd :: before) nextName nextArgs rest

private theorem parseTokens_lineTrace (ctx : Ctx) (env : Env) (s : LexState) (n : Nat)
    (cs : List (List Bytes)) (fuel tailFuel : Nat) (nonempty : ∀ c ∈ cs, c ≠ [])
    (enough : (flatTokens cs).length + 1 + tailFuel ≤ fuel)
    (trace : LineTrace ctx env n (FlatFinish ctx env tailFuel) s (flatTokens cs ++ [.newline])) :
    parseTokens (lexer ctx) ctx env s fuel = ⟨flatRaw n cs, env, none⟩ := by
  let extra := fuel - ((flatTokens cs).length + 1 + tailFuel)
  have fuelEq : (flatTokens cs ++ [Token.newline]).length + (tailFuel + extra) = fuel := by
    simp only [List.length_append, List.length_singleton]
    simpa only [← Nat.add_assoc, extra] using Nat.add_sub_of_le enough
  change readTokens (lexer ctx) ctx (flatState env .begin) s fuel = _
  rw [← fuelEq]
  cases cs with
  | nil => exact readLineClose [] extra trace rfl
  | cons words cs =>
    cases words with
    | nil => exact (nonempty [] (by simp) rfl).elim
    | cons name args =>
      rw [flatLineTokens_cons] at trace ⊢
      change LineTrace ctx env n (FlatFinish ctx env tailFuel) s
        (.word name :: (args.map Token.word ++ flatLineEnd cs)) at trace
      have transition : step ctx (flatState env .begin) n (.word name) =
          .next (flatState env (.named [] [.text name])) := rfl
      obtain ⟨next, rest, read⟩ :=
        readLineStep (fuel := (args.map Token.word ++ flatLineEnd cs).length + (tailFuel + extra)) trace transition rfl
      simp only [List.map_cons, List.cons_append, List.length_cons, Nat.succ_add]
      rw [read]
      simpa [flatRaw] using
        readLineNamed extra cs (fun c h => nonempty c (List.mem_cons_of_mem _ h)) [] name args rest

private theorem traceLine {ctx : Ctx} {env : Env} {n : Nat} {s : LexState}
    {tokens : List Token} (trace : LexTrace ctx env n s tokens) : s.line = n := by
  cases trace with
  | done _ line => exact line
  | step line _ _ => exact line

private theorem readTraceStep {ctx : Ctx} {env : Env} {n fuel : Nat}
    {s : LexState} {token : Token} {tail : List Token} {before after : State}
    (trace : LexTrace ctx env n s (token :: tail))
    (transition : step ctx before n token = .next after) (sameEnv : before.env = env) :
    ∃ next, LexTrace ctx env n next tail ∧
      readTokens (lexer ctx) ctx before s (fuel + 1) =
        readTokens (lexer ctx) ctx after next fuel := by
  cases trace with
  | step _ lexed rest =>
    exact ⟨_, rest, by simp only [readTokens, lexer, sameEnv, lexed, traceLine rest, transition]⟩

private theorem readFlatWords {ctx : Ctx} {env : Env} {n : Nat}
    (before : List RawCommand) (words : List Bytes) (tail : List Token) (fuel : Nat)
    (rev : List RawArg) {s : LexState} (trace : LexTrace ctx env n s (words.map Token.word ++ tail)) :
    ∃ next, LexTrace ctx env n next tail ∧
      readTokens (lexer ctx) ctx (flatState env (.named before rev)) s (words.length + fuel) =
        readTokens (lexer ctx) ctx
          (flatState env (.named before ((words.map RawArg.text).reverse ++ rev))) next fuel := by
  obtain ⟨next, rest, parsed⟩ := readLineWords before words tail fuel rev trace.toLineTrace
  exact ⟨next, rest.toLexTrace, parsed⟩

private def flatEnd : List (List Bytes) → List Token
  | [] => [.newline, .eof]
  | words :: rest => .semicolon :: (flatTokens (words :: rest) ++ [.newline, .eof])

private theorem flatTokens_cons (words : List Bytes) (cs : List (List Bytes)) :
    flatTokens (words :: cs) ++ [.newline, .eof] = words.map Token.word ++ flatEnd cs := by
  cases cs <;> simp [flatTokens, flatEnd, List.append_assoc]

private theorem finishAtEof {ctx : Ctx} {env : Env} {n : Nat} {s : LexState}
    {front : List Token} (trace : LexTrace ctx env n s (front ++ [.eof])) :
    LineTrace ctx env n (FlatFinish ctx env 1) s front := by
  apply (LexTrace.prefix front [.eof] trace).finishWith
  intro state finish rev extra
  cases finish with
  | step _ lexed _ =>
    rw [Nat.add_comm 1]
    simp only [readTokens, lexer, lexed, step, beginStatement]

private theorem readFlatClose {ctx : Ctx} {env : Env} {n : Nat} {s : LexState} {phase : Phase}
    (rev : List RawCommand) (extra : Nat) (trace : LexTrace ctx env n s [.newline, .eof])
    (transition : step ctx (flatState env phase) n .newline =
      .next { env, lines := rev, hasLine := true }) :
    readTokens (lexer ctx) ctx (flatState env phase) s (2 + extra) =
      ⟨rev.reverse, env, none⟩ := by
  have front := finishAtEof (front := [.newline]) trace
  rw [show 2 + extra = 1 + (1 + extra) by omega]
  exact readLineClose rev extra front transition

private theorem readFlatNamed {ctx : Ctx} {env : Env} {n : Nat} (extra : Nat)
    (cs : List (List Bytes)) (nonempty : ∀ c ∈ cs, c ≠ [])
    (before : List RawCommand) (name : Bytes) (args : List Bytes) {s : LexState}
    (trace : LexTrace ctx env n s (args.map Token.word ++ flatEnd cs)) :
    readTokens (lexer ctx) ctx (flatState env (.named before [.text name])) s
      ((args.map Token.word ++ flatEnd cs).length + extra) =
      ⟨before.reverse ++ (n, (name :: args).map RawArg.text) :: flatRaw n cs, env, none⟩ := by
  have closing : flatEnd cs = flatLineEnd cs ++ [.eof] := by
    cases cs <;> simp [flatEnd, flatLineEnd, List.append_assoc]
  have front : LexTrace ctx env n s ((args.map Token.word ++ flatLineEnd cs) ++ [.eof]) := by
    simpa only [closing, List.append_assoc] using trace
  simpa only [closing, List.length_append, List.length_singleton, Nat.add_assoc] using
    readLineNamed extra cs nonempty before name args (finishAtEof front)

theorem parseTokens_trace (ctx : Ctx) (env : Env) (s : LexState) (n : Nat)
    (cs : List (List Bytes)) (fuel : Nat) (nonempty : ∀ c ∈ cs, c ≠ [])
    (enough : (flatTokens cs).length + 2 ≤ fuel)
    (trace : LexTrace ctx env n s (flatTokens cs ++ [.newline, .eof])) :
    parseTokens (lexer ctx) ctx env s fuel = ⟨flatRaw n cs, env, none⟩ := by
  let extra := fuel - ((flatTokens cs).length + 2)
  have fuelEq : (flatTokens cs ++ [Token.newline, .eof]).length + extra = fuel := by
    simpa [extra] using Nat.add_sub_of_le enough
  change readTokens (lexer ctx) ctx (flatState env .begin) s fuel = _
  rw [← fuelEq]
  cases cs with
  | nil => exact readFlatClose [] extra trace rfl
  | cons words cs =>
    cases words with
    | nil => exact (nonempty [] (by simp) rfl).elim
    | cons name args =>
      rw [flatTokens_cons] at trace ⊢
      change LexTrace ctx env n s (.word name :: (args.map Token.word ++ flatEnd cs)) at trace
      have transition : step ctx (flatState env .begin) n (.word name) =
          .next (flatState env (.named [] [.text name])) := rfl
      obtain ⟨next, rest, read⟩ :=
        readTraceStep (fuel := (args.map Token.word ++ flatEnd cs).length + extra) trace transition rfl
      simp only [List.map_cons, List.cons_append, List.length_cons, Nat.succ_add]
      rw [read]
      simpa [flatRaw] using
        readFlatNamed extra cs (fun c h => nonempty c (List.mem_cons_of_mem _ h)) [] name args rest

theorem parseTokens_physicalLine (ctx : Ctx) (env : Env) (s : LexState) (n : Nat)
    (cs : List (List Bytes)) (fuel : Nat) (nonempty : ∀ c ∈ cs, c ≠ [])
    (enough : (flatTokens cs).length + 3 ≤ fuel)
    (trace : LineTrace ctx env n (AtPhysicalLineEnd n) s (flatTokens cs ++ [.newline])) :
    parseTokens (lexer ctx) ctx env s fuel = ⟨flatRaw n cs, env, none⟩ := by
  apply parseTokens_lineTrace ctx env s n cs fuel 2 nonempty enough
  apply trace.finishWith
  rintro state ⟨past, rfl⟩ rev extra
  rw [show 2 + extra = extra + 1 + 1 by omega]
  rfl

private theorem buildArguments_text (ops : BuildOps) (ctx : Ctx) (noAlias : Bool)
    (cursor : Build.Cursor) (words : List Bytes) :
    Build.arguments ops ctx noAlias cursor (words.map RawArg.text) =
      .ok (words.map Value.text, cursor) := by
  induction words with
  | nil => simp [Build.arguments]
  | cons word words ih => simp [Build.arguments, ih, bind, Except.bind, pure, Except.pure]

private theorem setGroup_parseCmd {n group : Nat} {name : Bytes} {args : List Value} {cmd : Cmd}
    (parsed : parseCmd table n group (.text name :: args) = .ok cmd) :
    Build.setGroup group cmd = cmd := by
  simp only [parseCmd, bind, Except.bind] at parsed
  split at parsed
  · contradiction
  · split at parsed
    · contradiction
    · split at parsed
      · cases parsed
        rfl
      · contradiction

private theorem buildCommand_flat (ctx : Ctx) (cursor : Build.Cursor) (group : Nat)
    (name : Bytes) (args : List Bytes)
    (noAlias : ctx.flags.noAlias = true ∨ Build.aliasFor ctx name = none) :
    Build.command (buildOps ctx) ctx ctx.flags.noAlias cursor group ((name :: args).map RawArg.text) =
      match parseCmd table cursor.line group ((name :: args).map Value.text) with
      | .ok cmd => .ok ([cmd], Build.allocate cursor)
      | .error e => .error (Build.atLine ctx cursor.line e, cursor.env) := by
  have direct :
      Build.command (buildOps ctx) ctx ctx.flags.noAlias cursor group ((name :: args).map RawArg.text) =
        match parseCmd table cursor.line group ((name :: args).map Value.text) with
        | .error e => .error (Build.atLine ctx cursor.line e, cursor.env)
        | .ok cmd => .ok ([Build.setGroup group cmd], Build.allocate cursor) := by
    have arguments (noAlias : Bool) :
        Build.arguments (buildOps ctx) ctx noAlias cursor (.text name :: args.map RawArg.text) =
          .ok (.text name :: args.map Value.text, cursor) :=
      buildArguments_text (buildOps ctx) ctx noAlias cursor (name :: args)
    have parseOp : (buildOps ctx).parseCmd = parseCmd table := rfl
    rcases noAlias with disabled | missing
    · simp [Build.command, disabled, arguments, bind, Except.bind, parseOp]
      cases parseCmd table cursor.line group (.text name :: args.map Value.text) <;> rfl
    · cases ctx.flags.noAlias <;>
        simp [Build.command, missing, arguments, bind, Except.bind, parseOp] <;>
        cases parseCmd table cursor.line group (.text name :: args.map Value.text) <;> rfl
  rw [direct]
  cases parsed : parseCmd table cursor.line group ((name :: args).map Value.text) with
  | error => rfl
  | ok cmd =>
    change Except.ok ([Build.setGroup group cmd], Build.allocate cursor) = _
    rw [setGroup_parseCmd parsed]

private def flatResult (ctx : Ctx) (n : Nat) (words : List Bytes) : Except ParseError Cmd :=
  (parseCmd table n 0 (words.map Value.text)).mapError (Build.atLine ctx n)

private theorem exceptOkBind (value : α) (next : α → Except ε β) :
    (Except.ok value >>= next) = next value := rfl

private theorem mapBuildCons (cmd : Cmd) (rest : Build.Result (List Cmd × Build.Cursor)) :
    (do
      let result ← rest
      pure (cmd :: result.1, result.2) : Build.Result (List Cmd × Build.Cursor)).toOutcome.result =
    (do
      let out ← rest.toOutcome.result
      pure (cmd :: out)) := by
  cases rest <;> rfl

private theorem buildCommands_flat (ctx : Ctx) (n : Nat) (cs : List (List Bytes))
    (oneGroup : ctx.flags.oneGroup = true) (nonempty : ∀ c ∈ cs, c ≠ [])
    (aliases : ∀ name args, name :: args ∈ cs →
      ctx.flags.noAlias = true ∨ Build.aliasFor ctx name = none)
    (cursor : Build.Cursor) (current : Option Build.Group)
    (zero : (current.map Build.Group.id).getD cursor.nextGroup = 0) :
    (Build.commands (buildOps ctx) ctx ctx.flags.noAlias cursor current (flatRaw n cs)).toOutcome.result =
      cs.mapM (flatResult ctx n) := by
  induction cs generalizing cursor current with
  | nil => simp [flatRaw, Build.commands, pure, Except.pure]
  | cons words cs ih =>
    cases words with
    | nil => exact (nonempty [] (by simp) rfl).elim
    | cons name args =>
      have rest := ih (fun c h => nonempty c (List.mem_cons_of_mem _ h))
        (fun name args h => aliases name args (List.mem_cons_of_mem _ h))
      simp only [flatRaw] at rest
      have head (cursor : Build.Cursor) :
          Build.command (buildOps ctx) ctx ctx.flags.noAlias cursor 0 (.text name :: args.map RawArg.text) =
            match parseCmd table cursor.line 0 ((name :: args).map Value.text) with
            | .ok cmd => .ok ([cmd], Build.allocate cursor)
            | .error e => .error (Build.atLine ctx cursor.line e, cursor.env) :=
        buildCommand_flat ctx cursor 0 name args (aliases name args (by simp))
      simp only [flatRaw, List.map_cons, List.mapM_cons]
      rw [Build.commands.eq_def]
      cases current <;> dsimp at zero
      all_goals
        simp only [oneGroup, Bool.true_or, ite_true, zero]
        rw [head]
        simp only [flatResult, List.map_cons]
        cases parseCmd table n 0 (.text name :: args.map Value.text) with
        | error => rfl
        | ok cmd =>
          simp only [Except.mapError, exceptOkBind, List.singleton_append]
          rw [mapBuildCons, rest]
          simp [zero]

private theorem build_mapM (ctx : Ctx) (env : Env) (n : Nat) (cs : List (List Bytes))
    (oneGroup : ctx.flags.oneGroup = true) (nonempty : ∀ c ∈ cs, c ≠ [])
    (aliases : ∀ name args, name :: args ∈ cs →
      ctx.flags.noAlias = true ∨ Build.aliasFor ctx name = none) :
    (build (buildOps ctx) ctx env 0 (flatRaw n cs)).result = cs.mapM (flatResult ctx n) :=
  buildCommands_flat ctx n cs oneGroup nonempty aliases _ none rfl

private theorem flatResults_ok (ctx : Ctx) (n : Nat) (cs : List (List Bytes)) (out : List Cmd)
    (lengthEq : cs.length = out.length)
    (parsed : ∀ (i : Nat) (hi : i < cs.length),
      parseCmd table n 0 (cs[i].map Value.text) = .ok (out[i]'(by omega))) :
    cs.mapM (flatResult ctx n) = .ok out := by
  induction cs generalizing out with
  | nil =>
    cases out with
    | nil => rfl
    | cons => cases lengthEq
  | cons words cs ih =>
    cases out with
    | nil => simp at lengthEq
    | cons cmd out =>
      have head : parseCmd table n 0 (words.map Value.text) = .ok cmd := parsed 0 (by simp)
      have tail : cs.mapM (flatResult ctx n) = .ok out :=
        ih out (by simpa using lengthEq) (by
          intro i hi
          exact parsed (i + 1) (by simpa using hi))
      simp [flatResult, head, tail, Except.mapError, bind, Except.bind, pure, Except.pure]

theorem build_flat (ctx : Ctx) (env : Env) (n : Nat) (cs : List (List Bytes)) (out : List Cmd)
    (oneGroup : ctx.flags.oneGroup = true) (nonempty : ∀ c ∈ cs, c ≠ [])
    (aliases : ∀ name args, name :: args ∈ cs →
      ctx.flags.noAlias = true ∨ Build.aliasFor ctx name = none)
    (lengthEq : cs.length = out.length)
    (parsed : ∀ (i : Nat) (hi : i < cs.length),
      parseCmd table n 0 (cs[i].map Value.text) = .ok (out[i]'(by omega))) :
    (build (buildOps ctx) ctx env 0 (flatRaw n cs)).result = .ok out :=
  (build_mapM ctx env n cs oneGroup nonempty aliases).trans
    (flatResults_ok ctx n cs out lengthEq parsed)

private theorem flatResults_error (ctx : Ctx) (n : Nat) (cs : List (List Bytes))
    (i : Nat) (hi : i < cs.length) (e : Bytes)
    (earlier : ∀ (j : Nat) (hj : j < i), ∃ cmd,
      parseCmd table n 0 ((cs[j]'(by omega)).map Value.text) = .ok cmd)
    (failed : parseCmd table n 0 (cs[i].map Value.text) = .error e) :
    cs.mapM (flatResult ctx n) = .error (Build.atLine ctx n e) := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons words cs ih =>
    cases i with
    | zero =>
      have head : parseCmd table n 0 (words.map Value.text) = .error e := failed
      simp [flatResult, head, Except.mapError, bind, Except.bind]
    | succ i =>
      obtain ⟨cmd, head⟩ : ∃ cmd, parseCmd table n 0 (words.map Value.text) = .ok cmd :=
        earlier 0 (by omega)
      have tail : cs.mapM (flatResult ctx n) = .error (Build.atLine ctx n e) :=
        ih i (by simpa using hi) (by
          intro j hj
          simpa using earlier (j + 1) (by omega)) (by simpa using failed)
      simp [flatResult, head, tail, Except.mapError, bind, Except.bind]

theorem build_flat_error (ctx : Ctx) (env : Env) (n : Nat) (cs : List (List Bytes))
    (oneGroup : ctx.flags.oneGroup = true) (nonempty : ∀ c ∈ cs, c ≠ [])
    (aliases : ∀ name args, name :: args ∈ cs →
      ctx.flags.noAlias = true ∨ Build.aliasFor ctx name = none)
    (i : Nat) (hi : i < cs.length) (e : Bytes)
    (earlier : ∀ (j : Nat) (hj : j < i), ∃ cmd,
      parseCmd table n 0 ((cs[j]'(by omega)).map Value.text) = .ok cmd)
    (failed : parseCmd table n 0 (cs[i].map Value.text) = .error e) :
    (build (buildOps ctx) ctx env 0 (flatRaw n cs)).result = .error (Build.atLine ctx n e) :=
  (build_mapM ctx env n cs oneGroup nonempty aliases).trans
    (flatResults_error ctx n cs i hi e earlier failed)

theorem flatRaw_noAliases (ctx : Ctx) (line : Nat) (cs : List (List Bytes))
    (aliases : ∀ name args, name :: args ∈ cs →
      ctx.flags.noAlias = true ∨ Build.aliasFor ctx name = none) :
    Build.NoAliases ctx ctx.flags.noAlias (flatRaw line cs) := by
  have textArgs (words : List Bytes) :
      Build.NoAliasesArgs ctx ctx.flags.noAlias (words.map RawArg.text) := by
    induction words with
    | nil => simp [Build.NoAliasesArgs]
    | cons word rest ih => simpa only [List.map_cons, Build.NoAliasesArgs] using ih
  induction cs with
  | nil => simp [flatRaw, Build.NoAliases]
  | cons words rest ih =>
    rw [flatRaw, List.map_cons, Build.NoAliases]
    refine ⟨?_, textArgs words, ih (fun name args mem => aliases name args (List.mem_cons_of_mem _ mem))⟩
    cases words with
    | nil => trivial
    | cons name args => exact aliases name args (by simp)

theorem parseString_flat (ctx : Ctx) (env : Env) (input : Bytes)
    (cs : List (List Bytes)) (out : List Cmd) (nonempty : ∀ c ∈ cs, c ≠ [])
    (aliases : ∀ name args, name :: args ∈ cs →
      (stringCtx ctx).flags.noAlias = true ∨ Build.aliasFor (stringCtx ctx) name = none)
    (lengthEq : cs.length = out.length)
    (parsed : ∀ (i : Nat) (hi : i < cs.length),
      parseCmd table 0 0 (cs[i].map Value.text) = .ok (out[i]'(by omega)))
    (enough : (flatTokens cs).length + 2 ≤ tokenBudget (Lex.cString input))
    (trace : LexTrace (stringCtx ctx) env 0 (LexState.start (Lex.cString input) 0)
      (flatTokens cs ++ [.newline, .eof])) :
    (parseString ctx env input).result = .ok out ∧ (parseString ctx env input).env = env := by
  have text : parseText (stringCtx ctx) env (Lex.cString input) = ⟨flatRaw 0 cs, env, none⟩ :=
    parseTokens_trace (stringCtx ctx) env (LexState.start (Lex.cString input) 0) 0 cs (tokenBudget (Lex.cString input))
      nonempty enough trace
  simp only [parseString, text]
  exact ⟨build_flat (stringCtx ctx) env 0 cs out rfl nonempty aliases lengthEq parsed,
    build_env_no_alias _ _ _ _ _ (flatRaw_noAliases _ _ _ aliases)⟩

end Tmuxspec.Parse
