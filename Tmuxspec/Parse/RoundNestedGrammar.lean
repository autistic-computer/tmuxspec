import Tmuxspec.Parse.RoundNestedLex

namespace Tmuxspec.Parse

open Grammar

private def KeepsEnv (env : Env) : Step → Prop
  | .next st => st.env = env
  | _ => True

private theorem finishStatement_keepsEnv (st : State) (rev : List RawCommand) (t : Token) :
    KeepsEnv st.env (finishStatement st rev t) := by
  simp only [finishStatement]
  split <;> simp [KeepsEnv, syntaxError]

private theorem endBranch_keepsEnv (st : State) (rev : List RawCommand) (t : Token) :
    KeepsEnv st.env (endBranch st rev t) := by
  cases frames : st.frames with
  | nil => simp [endBranch, frames, KeepsEnv, syntaxError]
  | cons frame rest =>
    cases frame with
    | block => simp [endBranch, frames, KeepsEnv, syntaxError]
    | branches _ _ _ _ _ inElse =>
      cases t <;> cases inElse <;> simp [endBranch, frames, KeepsEnv, syntaxError]

private theorem finishCommands_keepsEnv (st : State) (rev : List RawCommand) (t : Token) :
    KeepsEnv st.env (finishCommands st rev t) := by
  unfold finishCommands
  split
  · rfl
  · apply endBranch_keepsEnv
  · apply finishStatement_keepsEnv

private theorem beginCommand_keepsEnv (ctx : Ctx) (st : State) (before : List RawCommand)
    (allowMultiline : Bool) (t : Token) (notAssign : ∀ w, t ≠ .equals w) :
    KeepsEnv st.env (beginCommand ctx st before allowMultiline t) := by
  cases t <;> simp_all [beginCommand, KeepsEnv, syntaxError]

private theorem beginStatement_keepsEnv (ctx : Ctx) (st : State) (t : Token)
    (notAssign : ∀ w, t ≠ .equals w) : KeepsEnv st.env (beginStatement ctx st t) := by
  unfold beginStatement
  split
  · apply beginCommand_keepsEnv _ _ _ _ _ notAssign
  · split
    all_goals first
      | trivial
      | apply finishStatement_keepsEnv
      | apply beginCommand_keepsEnv _ _ _ _ _ notAssign
      | split <;> first | apply endBranch_keepsEnv | trivial

private theorem step_keepsEnv (ctx : Ctx) (st : State) (line : Nat) (t : Token)
    (notAssign : ∀ w, t ≠ .equals w) : KeepsEnv st.env (Grammar.step ctx st line t) := by
  unfold Grammar.step
  split
  · apply beginStatement_keepsEnv _ _ _ notAssign
  · split
    all_goals first | rfl | apply finishCommands_keepsEnv
  · split
    all_goals first | rfl | apply finishCommands_keepsEnv
  · split
    all_goals first | apply beginCommand_keepsEnv _ _ _ _ _ notAssign | apply finishCommands_keepsEnv
  · apply finishCommands_keepsEnv
  · apply finishStatement_keepsEnv
  · cases t <;> simp_all [KeepsEnv, syntaxError]
  · cases t <;> trivial
  · split
    · rfl
    · exact beginCommand_keepsEnv _ _ _ _ _ notAssign
  · cases t <;> trivial
  · cases t <;> trivial

private theorem readReplayStep {ctx : Ctx} {env : Env} {n fuel : Nat} {s : LexState}
    {st : State} {t : Token} {tail : List Token} {pos : Nat}
    {result : List RawCommand}
    (trace : LexTrace ctx env n s (t :: tail)) (envEq : st.env = env)
    (transition : Grammar.step ctx st (listLexer.line (listLexer.next env (t :: tail, pos)).2) t =
      Grammar.step ctx st n t)
    (notAssign : ∀ w, t ≠ .equals w)
    (replay : readTokens listLexer ctx st (t :: tail, pos) (fuel + 1) = ⟨result, env, none⟩)
    (resume : ∀ after next, after.env = env → LexTrace ctx env n next tail →
      readTokens listLexer ctx after (listLexer.next env (t :: tail, pos)).2 fuel =
        ⟨result, env, none⟩ →
      readTokens (lexer ctx) ctx after next fuel = ⟨result, env, none⟩) :
    readTokens (lexer ctx) ctx st s (fuel + 1) = ⟨result, env, none⟩ := by
  cases trace with
  | @step _ next _ _ _ lexed rest =>
    have token : (listLexer.next env (t :: tail, pos)).1 = t := by
      cases t <;> rfl
    have line : next.line = n := by cases rest <;> assumption
    simp only [readTokens, token, envEq, transition] at replay
    simp only [readTokens, lexer, envEq, lexed, line]
    have keep := step_keepsEnv ctx st n t notAssign
    cases h : Grammar.step ctx st n t with
    | done commands => simpa [h, envEq] using replay
    | fail message => simp [h] at replay
    | next after =>
      have preserved : after.env = env := by
        rw [h] at keep
        exact keep.trans envEq
      apply resume after next preserved rest
      simpa only [h, envEq] using replay

private theorem step_eof_line (ctx : Ctx) (st : State) (a b : Nat) :
    Grammar.step ctx st a .eof = Grammar.step ctx st b .eof := by
  have finish (rev : List RawCommand) : finishCommands st rev .eof = syntaxError := by
    cases frames : st.frames with
    | nil => simp [finishCommands, finishStatement, frames]
    | cons frame rest =>
      cases frame with
      | block => simp [finishCommands, finishStatement, frames]
      | branches _ _ _ style =>
        cases style <;> simp [finishCommands, finishStatement, endBranch, frames]
  cases phase : st.phase <;> simp [Grammar.step, phase, finish]

private theorem readReplayClose {ctx : Ctx} {env : Env} {n : Nat} {s : LexState}
    {st : State} {result : List RawCommand}
    (trace : LexTrace ctx env n s [.newline, .eof]) (envEq : st.env = env)
    (replay : readTokens listLexer ctx st ([.newline, .eof], 2 * n) 2 = ⟨result, env, none⟩) :
    readTokens (lexer ctx) ctx st s 2 = ⟨result, env, none⟩ := by
  have lineEq : listLexer.line (listLexer.next env ([.newline, .eof], 2 * n)).2 = n := by
    simp only [listLexer, replayNext, upcoming_even]
    omega
  refine readReplayStep trace envEq (by rw [lineEq]) (by intro w; simp) replay ?_
  intro after next sameEnv rest replay
  simp only [listLexer, replayNext, upcoming_even] at replay
  refine readReplayStep rest sameEnv (step_eof_line _ _ _ _) (by intro w; simp) replay ?_
  intro _ _ _ _ impossible
  simp [readTokens] at impossible

private theorem readReplayNested {ctx : Ctx} {env : Env} {n : Nat} {s : LexState}
    {st : State} {result : List RawCommand} (front : List Token)
    (trace : LexTrace ctx env n s (front ++ [.newline, .eof]))
    (inline : ∀ t ∈ front, NestedToken t) (envEq : st.env = env)
    (replay : readTokens listLexer ctx st (front ++ [.newline, .eof], 2 * n)
      (front.length + 2) = ⟨result, env, none⟩) :
    readTokens (lexer ctx) ctx st s (front.length + 2) = ⟨result, env, none⟩ := by
  induction front generalizing s st with
  | nil => exact readReplayClose trace envEq replay
  | cons token rest ih =>
    have kind := inline token (by simp)
    have notAssign : ∀ w, token ≠ .equals w := by
      intro w eq
      subst token
      exact kind
    have next : (listLexer.next env (token :: (rest ++ [.newline, .eof]), 2 * n)).2 =
        (rest ++ [.newline, .eof], 2 * n) := by
      cases token <;> first | exact kind.elim | simp [listLexer, replayNext]
    have len : (token :: rest).length + 2 = (rest.length + 2) + 1 := by simp
    rw [len] at replay ⊢
    simp only [List.cons_append] at trace replay
    refine readReplayStep trace envEq (by rw [next, listLexer_even]) notAssign replay ?_
    intro after nextState sameEnv tail replay
    rw [next] at replay
    exact ih tail (fun t mem => inline t (List.mem_cons_of_mem _ mem)) sameEnv replay

private theorem readTokens_enough {σ : Type} (lx : Lexer σ) (ctx : Ctx)
    {st : State} {s : σ} {fuel : Nat} {result : Parsed}
    (success : readTokens lx ctx st s fuel = result) (ok : result.error = none) (extra : Nat) :
    readTokens lx ctx st s (fuel + extra) = result := by
  induction fuel generalizing st s with
  | zero =>
    have err := congrArg Parsed.error success
    simp [readTokens, ok] at err
  | succ fuel ih =>
    rw [Nat.succ_add]
    simp only [readTokens] at success ⊢
    cases transition : Grammar.step ctx st (lx.line (lx.next st.env s).2) (lx.next st.env s).1 <;>
      simp only [transition] at success ⊢
    · exact ih success
    · exact success
    · exact success

theorem parseText_nested_trace (ctx : Ctx) (env : Env) (input : Bytes) (cs : List NestedCommand)
    (trace : LexTrace ctx env ctx.firstLine (LexState.start input ctx.firstLine)
      (nestedTokens cs ++ [.newline, .eof])) :
    parseText ctx env input = ⟨nestedRaw ctx.firstLine cs, env, none⟩ := by
  let fuel := (nestedTokens cs).length + 2
  have replay := parse_nested ctx env cs fuel (Nat.le_refl _)
  have read := readReplayNested (nestedTokens cs) trace (nestedTokens_inline cs) rfl replay
  have more := readTokens_enough _ _ read rfl (tokenBudget input - fuel)
  have enough : fuel ≤ tokenBudget input := nested_trace_budget trace
  change readTokens (lexer ctx) ctx { env } (LexState.start input ctx.firstLine)
    (fuel + (tokenBudget input - fuel)) = _ at more
  rw [Nat.add_sub_of_le enough] at more
  exact more

end Tmuxspec.Parse
