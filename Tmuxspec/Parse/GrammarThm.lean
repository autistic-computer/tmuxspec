import Tmuxspec.Parse.Grammar

namespace Tmuxspec.Parse

open Grammar

private def upcoming (position : Nat) : Nat :=
  (position + 1) / 2

def replayNext : List Token × Nat → Token × (List Token × Nat)
  | ([], position) => (.eof, ([], 2 * upcoming position))
  | (.newline :: rest, position) => (.newline, (rest, 2 * upcoming position + 1))
  | (token :: rest, position) => (token, (rest, 2 * upcoming position))

def listLexer : Lexer (List Token × Nat) where
  next _ := replayNext
  line cursor := cursor.2 / 2
  diagnostic _ := none

@[simp] private theorem listLexer_next (env : Env) (cursor : List Token × Nat) :
    listLexer.next env cursor = replayNext cursor := rfl

def listStart (tokens : List Token) (line : Nat) : List Token × Nat :=
  (tokens, 2 * line)

@[simp] theorem upcoming_even (line : Nat) : upcoming (2 * line) = line := by
  unfold upcoming
  omega

@[simp] private theorem upcoming_pending (line : Nat) : upcoming (2 * line + 1) = line + 1 := by
  unfold upcoming
  omega

@[simp] private theorem listLexer_line (tokens : List Token) (line pending : Nat)
    (h : pending ≤ 1) : listLexer.line (tokens, 2 * line + pending) = line := by
  change (2 * line + pending) / 2 = line
  omega

@[simp] theorem listLexer_even (tokens : List Token) (line : Nat) :
    listLexer.line (tokens, 2 * line) = line :=
  listLexer_line tokens line 0 (by decide)

def flatTokens : List (List Bytes) → List Token
  | [] => []
  | cmd :: rest => cmd.map Token.word ++ (if rest.isEmpty then [] else .semicolon :: flatTokens rest)

def flatRaw (line : Nat) (cs : List (List Bytes)) : List RawCommand :=
  cs.map fun cmd => (line, cmd.map RawArg.text)

def lineTokens : List (List (List Bytes)) → List Token
  | [] => [.eof]
  | cs :: rest => flatTokens cs ++ .newline :: lineTokens rest

def lineRaw (line : Nat) : List (List (List Bytes)) → List RawCommand
  | [] => []
  | cs :: rest => flatRaw line cs ++ lineRaw (line + 1) rest

private def plain (env : Env) (lines : List RawCommand) (hasLine : Bool) (phase : Phase) :
    State :=
  { env, lines, hasLine, phase }

private def readPrefix (ctx : Ctx) (st : State) (pos : Nat) (front tail : List Token)
    (fuel : Nat) : Parsed :=
  readTokens listLexer ctx st (front ++ tail, pos) (front.length + fuel)

private theorem readPrefix_append (ctx : Ctx) (st : State) (pos : Nat)
    (left right tail : List Token) (fuel : Nat) :
    readPrefix ctx st pos (left ++ right) tail fuel =
      readPrefix ctx st pos left (right ++ tail) (right.length + fuel) := by
  simp [readPrefix, List.append_assoc, Nat.add_assoc]

private theorem readWords (ctx : Ctx) (env : Env) (lines : List RawCommand) (hasLine : Bool)
    (line : Nat) (before : List RawCommand) (acc : List RawArg) (text : List Bytes)
    (tail : List Token) (fuel : Nat) :
    readPrefix ctx (plain env lines hasLine (.named before acc)) (2 * line)
      (text.map Token.word) tail fuel =
      readTokens listLexer ctx
        (plain env lines hasLine (.named before ((text.map RawArg.text).reverse ++ acc)))
        (tail, 2 * line) fuel := by
  induction text generalizing acc with
  | nil => simp [readPrefix]
  | cons word text ih =>
    simp only [readPrefix, List.map_cons, List.length_cons, Nat.succ_add, List.cons_append,
      readTokens, listLexer_next, replayNext, upcoming_even, step, plain]
    simp only [readPrefix, plain] at ih
    rw [ih]
    simp [List.reverse_cons, List.append_assoc]

private def lineTail (cs : List (List Bytes)) : List Token :=
  match cs with
  | [] => [.newline]
  | cmd :: rest => .semicolon :: flatTokens (cmd :: rest) ++ [.newline]

private theorem named_tokens (name : Bytes) (args : List Bytes) (cs : List (List Bytes)) :
    flatTokens ((name :: args) :: cs) ++ [.newline] =
      .word name :: (args.map Token.word ++ lineTail cs) := by
  cases cs <;> simp [lineTail, flatTokens, List.append_assoc]

private theorem readNamedLine (ctx : Ctx) (env : Env) (lines : List RawCommand)
    (hasLine : Bool) (line : Nat) (before : List RawCommand) (name : Bytes) (args : List Bytes)
    (cs : List (List Bytes)) (tail : List Token) (fuel : Nat) (hne : ∀ c ∈ cs, c ≠ []) :
    readPrefix ctx (plain env lines hasLine (.named before [.text name])) (2 * line)
      (args.map Token.word ++ lineTail cs) tail fuel =
    readTokens listLexer ctx
      (plain env ((flatRaw line cs).reverse ++ (line, (name :: args).map RawArg.text) :: before ++ lines)
        true .begin) (tail, 2 * line + 1) fuel := by
  induction cs generalizing before name args with
  | nil =>
    rw [readPrefix_append, readWords]
    simp [lineTail, Nat.one_add, readTokens, listLexer_next, replayNext, step, plain, finishCommands, finishStatement,
      currentScope, flatRaw]
  | cons cmd cs ih =>
    rw [readPrefix_append, readWords]
    cases cmd with
    | nil => exact (hne [] (by simp) rfl).elim
    | cons next args' =>
      have hrest : ∀ c ∈ cs, c ≠ [] := fun c h => hne c (List.mem_cons_of_mem _ h)
      have htail : lineTail ((next :: args') :: cs) =
          .semicolon :: .word next :: (args'.map Token.word ++ lineTail cs) := by
        simp [lineTail, named_tokens]
      rw [htail]
      simp only [List.cons_append, List.length_cons, Nat.succ_add, readTokens, listLexer_next, replayNext,
        upcoming_even, listLexer_even, step, plain, currentScope, List.headD, ↓reduceIte, finishCommands, beginCommand]
      have hstep := ih
        ((line, (name :: args).map RawArg.text) :: before) next args' hrest
      simpa [readPrefix, plain, List.reverse_cons, List.append_assoc, flatRaw] using hstep

private theorem readLine (ctx : Ctx) (env : Env) (lines : List RawCommand)
    (hasLine : Bool) (pos : Nat) (cs : List (List Bytes)) (tail : List Token) (fuel : Nat)
    (hne : ∀ c ∈ cs, c ≠ []) :
    readPrefix ctx (plain env lines hasLine .begin) pos (flatTokens cs ++ [.newline]) tail fuel =
      readTokens listLexer ctx
        (plain env ((flatRaw (upcoming pos) cs).reverse ++ lines) true .begin)
        (tail, 2 * upcoming pos + 1) fuel := by
  cases cs with
  | nil =>
    simp [flatTokens, flatRaw, readPrefix, Nat.one_add, readTokens, listLexer_next, replayNext, plain, step,
      beginStatement, finishStatement, currentScope]
  | cons cmd cs =>
    cases cmd with
    | nil => exact (hne [] (by simp) rfl).elim
    | cons name args =>
      rw [named_tokens]
      simp only [readPrefix, List.cons_append, List.length_cons, Nat.succ_add, readTokens,
        listLexer_next, replayNext, step, plain, beginStatement, beginCommand]
      have hstep := readNamedLine ctx env lines hasLine (upcoming pos) [] name args cs tail fuel
        (fun c h => hne c (List.mem_cons_of_mem _ h))
      simpa [readPrefix, plain, flatRaw, List.reverse_cons, List.append_assoc] using hstep

private theorem readLines (ctx : Ctx) (env : Env) (lines : List RawCommand) (hasLine : Bool)
    (pos : Nat) (rows : List (List (List Bytes))) (extra : Nat)
    (hne : ∀ row ∈ rows, ∀ c ∈ row, c ≠ []) :
    readPrefix ctx (plain env lines hasLine .begin) pos (lineTokens rows) [] extra =
      ⟨lines.reverse ++ lineRaw (upcoming pos) rows, env, none⟩ := by
  induction rows generalizing lines hasLine pos with
  | nil =>
    simp [readPrefix, lineTokens, lineRaw, Nat.one_add, readTokens, step, plain, beginStatement, listLexer_next, replayNext]
  | cons row rows ih =>
    have hrow : ∀ c ∈ row, c ≠ [] := hne row (by simp)
    have hrest : ∀ row ∈ rows, ∀ c ∈ row, c ≠ [] :=
      fun row h => hne row (List.mem_cons_of_mem _ h)
    rw [show lineTokens (row :: rows) = (flatTokens row ++ [.newline]) ++ lineTokens rows by
      simp [lineTokens, List.append_assoc]]
    rw [readPrefix_append]
    simp only [List.append_nil]
    rw [readLine _ _ _ _ _ _ _ _ hrow]
    have hstep := ih ((flatRaw (upcoming pos) row).reverse ++ lines) true
      (2 * upcoming pos + 1) hrest
    simpa [readPrefix, lineRaw, List.reverse_append, List.append_assoc] using hstep

theorem parse_lines (ctx : Ctx) (env : Env) (rows : List (List (List Bytes))) (fuel : Nat)
    (nonempty : ∀ row ∈ rows, ∀ c ∈ row, c ≠ []) (enough : (lineTokens rows).length ≤ fuel) :
    parseTokens listLexer ctx env (listStart (lineTokens rows) ctx.firstLine) fuel =
      ⟨lineRaw ctx.firstLine rows, env, none⟩ := by
  have h := readLines ctx env [] false (2 * ctx.firstLine) rows
    (fuel - (lineTokens rows).length) nonempty
  simpa [readPrefix, plain, parseTokens, listStart, Nat.add_sub_of_le enough] using h

theorem parse_flat (ctx : Ctx) (env : Env) (cs : List (List Bytes)) (fuel : Nat)
    (nonempty : ∀ c ∈ cs, c ≠ []) (enough : (flatTokens cs).length + 2 ≤ fuel) :
    parseTokens listLexer ctx env (listStart (flatTokens cs ++ [.newline, .eof]) ctx.firstLine) fuel =
      ⟨flatRaw ctx.firstLine cs, env, none⟩ := by
  apply (parse_lines ctx env [cs] fuel _ _).trans
  · simp [lineRaw]
  · simpa using nonempty
  · simpa [lineTokens] using enough

private def display (arg : String) : List Token :=
  [.word (bytes "display-message"), .word (bytes arg)]

private def fooName : Bytes := [70, 79, 79]

private def fooValue : Bytes := [98, 97, 114]

private def foo : Token := .equals (fooName ++ [61] ++ fooValue)

private def fooEnv : Env := Env.empty.put fooName fooValue

private def hiddenFooEnv : Env := Env.empty.put fooName fooValue true

private def replay (tokens : List Token) (ctx : Ctx := {}) : Parsed :=
  parseTokens listLexer ctx Env.empty (listStart tokens ctx.firstLine) tokens.length

theorem assignment_after_semicolon_drops :
    replay (display "a" ++ [.semicolon, foo, .newline, .eof]) = ⟨[], fooEnv, none⟩ ∧
      replay (display "a" ++ [.semicolon, foo, .semicolon] ++ display "c" ++ [.newline, .eof]) =
        ⟨flatRaw 1 [[bytes "display-message", bytes "c"]], fooEnv, none⟩ := by
  constructor <;> rfl

private def name (s : String) : Token := .word (bytes s)

private def rawDisplay (line : Nat) (s : String) : RawCommand :=
  (line, [.text (bytes "display-message"), .text (bytes s)])

example :
    replay [name "display-message", foo, .newline, .eof] =
      ⟨[(1, [.text (bytes "display-message"), .text (fooName ++ [61] ++ fooValue)])],
        Env.empty, none⟩ := rfl

example :
    replay [foo, .equals [88, 61, 49], .newline, .eof] =
      ⟨[], fooEnv, some ⟨1, bytes "syntax error"⟩⟩ := rfl

example :
    replay ([.hidden, foo, .semicolon] ++ display "a" ++ [.newline, .eof]) =
      ⟨[], hiddenFooEnv, some ⟨1, bytes "syntax error"⟩⟩ := rfl

example :
    replay ([name "bind", name "x", .lbrace, .hidden, foo, .rbrace, .semicolon] ++
      display "bar" ++ [.newline, .eof]) =
      ⟨[(1, [.text (bytes "bind"), .text (bytes "x"), .block []]), rawDisplay 1 "bar"],
        hiddenFooEnv, none⟩ := rfl

example :
    replay ([name "bind", name "x", .lbrace, .newline] ++ display "a" ++ [.newline] ++
      display "b" ++ [.newline, .rbrace, .newline, .eof]) =
      ⟨[(4, [.text (bytes "bind"), .text (bytes "x"), .block [rawDisplay 2 "a", rawDisplay 3 "b"]])],
        Env.empty, none⟩ := rfl

example :
    replay ([.ifStart, .word [48, 48]] ++ display "yes" ++ [.otherwise] ++
      display "no" ++ [.endif, .newline, .eof]) =
      ⟨[rawDisplay 1 "yes"], Env.empty, none⟩ := rfl

example :
    replay (display "a" ++ [.semicolon, .ifStart, .word [49], .newline] ++
      display "b" ++ [.newline, .endif, .newline, .eof]) =
      ⟨[], Env.empty, some ⟨1, bytes "syntax error"⟩⟩ := rfl

example :
    replay [.ifStart, .word [49], .newline, .endif, .newline, .eof] =
      ⟨[], Env.empty, some ⟨2, bytes "syntax error"⟩⟩ := rfl

example :
    replay ([.ifStart, .word [49], foo, .otherwise] ++ display "fallback" ++
      [.endif, .newline, .eof]) = ⟨[], fooEnv, none⟩ := rfl

example :
    replay ([.ifStart, .word [49]] ++ display "winner" ++
      [.elif, .word [49], foo, .endif, .semicolon] ++ display "bar" ++ [.newline, .eof]) =
      ⟨[rawDisplay 1 "winner", rawDisplay 1 "bar"], fooEnv, none⟩ := rfl

example :
    replay ([.ifStart, .word [48], .newline] ++ display "if" ++ [.newline, .elif, .word [49], .newline] ++
      display "first" ++ [.newline, .elif, .word [48], .newline] ++ display "last" ++
      [.newline, .otherwise, .newline, .hidden, foo, .newline, .endif, .newline] ++
      display "bar" ++ [.newline, .eof]) =
      ⟨[rawDisplay 4 "first", rawDisplay 10 "bar"], hiddenFooEnv, none⟩ := rfl

example :
    replay ([.ifStart, .word [48], .ifStart, .word [49], foo, .endif, .otherwise] ++
      display "" ++ [.endif, .newline, .eof]) = ⟨[rawDisplay 1 ""], Env.empty, none⟩ := rfl

example :
    replay ([foo] ++ display "" ++ [.newline, .eof]) { flags := { parseOnly := true } } =
      ⟨[rawDisplay 1 ""], Env.empty, none⟩ := rfl

inductive NestedArg where
  | text (value : Bytes)
  | block (commands : List (Bytes × List NestedArg))

abbrev NestedCommand := Bytes × List NestedArg

mutual
  def nestedTokens : List NestedCommand → List Token
    | [] => []
    | (name, args) :: rest =>
      .word name :: nestedArgTokens args ++
        (if rest.isEmpty then [] else .semicolon :: nestedTokens rest)
  def nestedArgTokens : List NestedArg → List Token
    | [] => []
    | .text text :: rest => .word text :: nestedArgTokens rest
    | .block cmds :: rest => .lbrace :: (nestedTokens cmds ++ [.rbrace]) ++ nestedArgTokens rest
end

mutual
  def nestedRaw (line : Nat) : List NestedCommand → List RawCommand
    | [] => []
    | (name, args) :: rest => (line, .text name :: nestedRawArgs line args) :: nestedRaw line rest
  def nestedRawArgs (line : Nat) : List NestedArg → List RawArg
    | [] => []
    | .text text :: rest => .text text :: nestedRawArgs line rest
    | .block cmds :: rest => .block (nestedRaw line cmds) :: nestedRawArgs line rest
end

private inductive Closing where
  | newline
  | brace (frames : List Frame) (lines : List RawCommand) (hasLine : Bool)
      (before : List RawCommand) (args : List RawArg)

private def Closing.token : Closing → Token
  | .newline => .newline
  | .brace .. => .rbrace

private def Closing.position (closing : Closing) (line : Nat) : Nat :=
  match closing with
  | .newline => 2 * line + 1
  | .brace .. => 2 * line

private def Closing.frames : Closing → List Frame
  | .newline => []
  | .brace outer lines hasLine before args => .block lines hasLine before args :: outer

private def Closing.state (closing : Closing) (env : Env) (phase : Phase) : State :=
  { env, frames := closing.frames, phase }

private def Closing.resume (closing : Closing) (env : Env) (rev : List RawCommand) : State :=
  match closing with
  | .newline => plain env rev true .begin
  | .brace frames lines hasLine before args =>
    { env, frames, lines, hasLine, phase := .named before (.block rev.reverse :: args) }

private def prepare : List RawCommand → Phase
  | [] => .begin
  | cmd :: cmds => .afterSemi (cmd :: cmds)

private theorem closeStep (closing : Closing) (ctx : Ctx) (env : Env) (pos : Nat)
    (before : List RawCommand) (named : Option (List RawArg)) (tail : List Token) (fuel : Nat) :
    let phase := match named with
      | none => prepare before
      | some args => Phase.named before args
    let rev := match named with
      | none => before
      | some args => (upcoming pos, args.reverse) :: before
    readPrefix ctx (closing.state env phase) pos [closing.token] tail fuel =
      readTokens listLexer ctx (closing.resume env rev) (tail, closing.position (upcoming pos)) fuel := by
  cases closing <;> cases named <;> cases before <;>
    simp [readPrefix, Nat.one_add, readTokens, replayNext, Closing.token, Closing.position,
      Closing.frames, Closing.state, Closing.resume, prepare, step, beginStatement, finishCommands,
      finishStatement, currentScope, plain]

private theorem openName (closing : Closing) (ctx : Ctx) (env : Env) (pos : Nat)
    (before : List RawCommand) (name : Bytes) (tokens tail : List Token) (fuel : Nat) :
    readPrefix ctx (closing.state env (prepare before)) pos (.word name :: tokens) tail fuel =
      readPrefix ctx (closing.state env (.named before [.text name])) (2 * upcoming pos)
        tokens tail fuel := by
  cases closing <;> cases before <;>
    simp [readPrefix, Nat.succ_add, readTokens, replayNext, step, Closing.state, Closing.frames,
      prepare, beginStatement, beginCommand]

mutual
  private theorem readNestedArgs (closing : Closing) (ctx : Ctx) (env : Env) (line : Nat)
      (before : List RawCommand) (rev : List RawArg) (args : List NestedArg) (tail : List Token)
      (fuel : Nat) :
      readPrefix ctx (closing.state env (.named before rev)) (2 * line) (nestedArgTokens args)
        tail fuel =
      readTokens listLexer ctx (closing.state env (.named before ((nestedRawArgs line args).reverse ++ rev)))
        (tail, 2 * line) fuel := by
    cases args with
    | nil => simp [nestedArgTokens, nestedRawArgs, readPrefix]
    | cons arg rest =>
      cases arg with
      | text text =>
        simp only [nestedArgTokens, readPrefix, List.cons_append, List.length_cons, Nat.succ_add,
          readTokens, listLexer_next, replayNext, upcoming_even, step, Closing.state]
        simpa [readPrefix, Closing.state, nestedRawArgs, List.reverse_cons, List.append_assoc] using
          readNestedArgs closing ctx env line before (.text text :: rev) rest tail fuel
      | block cmds =>
        let inner := Closing.brace closing.frames [] false before rev
        rw [nestedArgTokens]
        simp only [readPrefix, List.cons_append, List.length_cons, Nat.succ_add, readTokens,
          listLexer_next, replayNext, upcoming_even, step, Closing.state]
        change readPrefix ctx (inner.state env .begin) (2 * line)
          ((nestedTokens cmds ++ [.rbrace]) ++ nestedArgTokens rest) tail fuel = _
        rw [readPrefix_append]
        have hblock := readNestedCommands inner ctx env (2 * line) [] cmds
          (nestedArgTokens rest ++ tail) ((nestedArgTokens rest).length + fuel)
        simp only [prepare, inner, Closing.token, Closing.position, upcoming_even,
          List.append_nil, Closing.resume] at hblock
        rw [hblock]
        simpa [readPrefix, Closing.state, nestedRawArgs, List.reverse_cons, List.append_assoc] using
          readNestedArgs closing ctx env line before (.block (nestedRaw line cmds) :: rev) rest tail fuel
  termination_by sizeOf args

  private theorem readNestedCommands (closing : Closing) (ctx : Ctx) (env : Env) (pos : Nat)
      (before : List RawCommand) (cmds : List NestedCommand) (tail : List Token) (fuel : Nat) :
      readPrefix ctx (closing.state env (prepare before)) pos
        (nestedTokens cmds ++ [closing.token]) tail fuel =
      readTokens listLexer ctx (closing.resume env ((nestedRaw (upcoming pos) cmds).reverse ++ before))
        (tail, closing.position (upcoming pos)) fuel := by
    cases cmds with
    | nil =>
      simpa [nestedTokens, nestedRaw] using closeStep closing ctx env pos before none tail fuel
    | cons cmd rest =>
      obtain ⟨name, args⟩ := cmd
      simp only [nestedTokens, List.cons_append, List.append_assoc]
      rw [openName, readPrefix_append, readNestedArgs]
      cases rest with
      | nil =>
        have hclose := closeStep closing ctx env (2 * upcoming pos) before
          (some ((nestedRawArgs (upcoming pos) args).reverse ++ [.text name])) tail fuel
        dsimp only at hclose
        simpa [readPrefix, nestedRaw, List.reverse_append, List.reverse_cons] using hclose
      | cons next rest =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
          List.length_cons, Nat.succ_add, readTokens, listLexer_next, replayNext, upcoming_even,
          listLexer_even, step, Closing.state, currentScope, List.headD, finishCommands]
        simpa [readPrefix, Closing.state, nestedRaw, List.reverse_append, List.reverse_cons,
          List.append_assoc, prepare] using
          readNestedCommands closing ctx env (2 * upcoming pos)
            ((upcoming pos, .text name :: nestedRawArgs (upcoming pos) args) :: before)
            (next :: rest) tail fuel
  termination_by sizeOf cmds
end

theorem parse_nested (ctx : Ctx) (env : Env) (cmds : List NestedCommand) (fuel : Nat)
    (enough : (nestedTokens cmds).length + 2 ≤ fuel) :
    parseTokens listLexer ctx env (listStart (nestedTokens cmds ++ [.newline, .eof]) ctx.firstLine) fuel =
      ⟨nestedRaw ctx.firstLine cmds, env, none⟩ := by
  let extra := fuel - ((nestedTokens cmds).length + 2)
  have h := readNestedCommands .newline ctx env (2 * ctx.firstLine) [] cmds [.eof] (extra + 1)
  have hlen : (nestedTokens cmds).length + 1 + (extra + 1) = fuel := by
    dsimp [extra]
    omega
  have hclose :
      readTokens listLexer ctx (plain env (nestedRaw ctx.firstLine cmds).reverse true .begin)
        ([.eof], 2 * ctx.firstLine + 1) (extra + 1) =
        ⟨nestedRaw ctx.firstLine cmds, env, none⟩ := by
    simp [plain, readTokens, replayNext, step, beginStatement]
  rw [← hclose]
  simpa [readPrefix, Closing.token, Closing.position, Closing.state, Closing.frames, Closing.resume,
    parseTokens, listStart, plain, prepare, List.append_assoc, hlen] using h

end Tmuxspec.Parse
