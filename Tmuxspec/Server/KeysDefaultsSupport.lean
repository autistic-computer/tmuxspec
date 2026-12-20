import Tmuxspec.Server.Keys

namespace Tmuxspec.Server.Keys

open Tmuxspec.Parse

mutual
def replayCommands (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) :
    Nat → Build.Cursor → Option Build.Group → List RawCommand → Option (List Cmd × Build.Cursor)
  | 0, _, _, _ => none
  | _ + 1, cursor, current, [] =>
    some ([], if current.isSome then Build.allocate cursor else cursor)
  | fuel + 1, cursor, current, (line, args) :: rest => do
    let (group, cursor) :=
      match current with
      | some group =>
        if ctx.flags.oneGroup || group.line == line then (group, cursor)
        else
          let cursor := Build.allocate cursor
          (⟨line, cursor.nextGroup⟩, Build.allocate cursor)
      | none => (⟨line, cursor.nextGroup⟩, Build.allocate cursor)
    let (first, cursor) ← replayCommand ops ctx noAlias fuel { cursor with line } group.id args
    let (rest, cursor) ← replayCommands ops ctx noAlias fuel cursor (some group) rest
    return (first ++ rest, cursor)
termination_by structural fuel => fuel

def replayCommand (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) :
    Nat → Build.Cursor → Nat → List RawArg → Option (List Cmd × Build.Cursor)
  | 0, _, _, _ => none
  | fuel + 1, cursor, group, args =>
    let direct := fun _ : Unit => do
      let (values, cursor) ← replayArguments ops ctx noAlias fuel cursor args
      let command ← (ops.parseCmd cursor.line group values).toOption
      return ([Build.setGroup group command], Build.allocate cursor)
    if noAlias then direct ()
    else
      match args with
      | .text name :: _ =>
        if (Build.aliasFor ctx name).isSome then none else direct ()
      | _ => some ([], Build.allocate cursor)
termination_by structural fuel => fuel

def replayArguments (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) :
    Nat → Build.Cursor → List RawArg → Option (List Value × Build.Cursor)
  | 0, _, _ => none
  | _ + 1, cursor, [] => some ([], cursor)
  | fuel + 1, cursor, .text text :: rest => do
    let (values, cursor) ← replayArguments ops ctx noAlias fuel cursor rest
    return (.text text :: values, cursor)
  | fuel + 1, cursor, .block raw :: rest => do
    let (nested, cursor) ← replayCommands ops ctx noAlias fuel (Build.allocate cursor) none raw
    let (values, cursor) ← replayArguments ops ctx noAlias fuel cursor rest
    return (.block nested :: values, cursor)
termination_by structural fuel => fuel
end

theorem replay_sound (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (fuel : Nat) :
    (∀ cursor current raw result, replayCommands ops ctx noAlias fuel cursor current raw = some result →
      Build.commands ops ctx noAlias cursor current raw = .ok result) ∧
    (∀ cursor group args result, replayCommand ops ctx noAlias fuel cursor group args = some result →
      Build.command ops ctx noAlias cursor group args = .ok result) ∧
    (∀ cursor args result, replayArguments ops ctx noAlias fuel cursor args = some result →
      Build.arguments ops ctx noAlias cursor args = .ok result) := by
  induction fuel with
  | zero => simp [replayCommands, replayCommand, replayArguments]
  | succ fuel ih =>
    obtain ⟨commandsSound, commandSound, argsSound⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro cursor current raw result replayed
      cases raw with
      | nil => simpa [replayCommands, Build.commands.eq_1] using replayed
      | cons head tail =>
        rcases head with ⟨line, args⟩
        have advance (group : Build.Group) (next : Build.Cursor)
            (replayStep : (do
              let (first, cursor) ← replayCommand ops ctx noAlias fuel
                { next with line } group.id args
              let (rest, cursor) ← replayCommands ops ctx noAlias fuel cursor (some group) tail
              return (first ++ rest, cursor)) = some result) :
            (do
              let (first, cursor) ← Build.command ops ctx noAlias { next with line } group.id args
              let (rest, cursor) ← Build.commands ops ctx noAlias cursor (some group) tail
              return (first ++ rest, cursor)) = .ok result := by
          cases first : replayCommand ops ctx noAlias fuel { next with line } group.id args with
          | none => simp [first, bind, Option.bind] at replayStep
          | some found =>
            rcases found with ⟨firstCommands, afterFirst⟩
            cases rest : replayCommands ops ctx noAlias fuel afterFirst (some group) tail with
            | none => simp [first, rest, bind, Option.bind] at replayStep
            | some found =>
              rcases found with ⟨remaining, finish⟩
              have step := commandSound _ _ _ _ first
              have tailResult := commandsSound _ _ _ _ rest
              simp [first, rest, bind, Option.bind, pure] at replayStep
              simp [step, tailResult, bind, Except.bind, pure, Except.pure, replayStep]
        cases current with
        | none =>
          rw [Build.commands.eq_3]
          apply advance
          simpa [replayCommands] using replayed
        | some group =>
          rw [Build.commands.eq_2]
          by_cases joined : (ctx.flags.oneGroup || group.line == line) = true
          · simp only [ite_eq_left joined]
            apply advance
            simpa only [replayCommands, ite_eq_left joined] using replayed
          · simp only [ite_eq_right joined]
            refine advance ⟨line, (Build.allocate cursor).nextGroup⟩
              (Build.allocate (Build.allocate cursor)) ?_
            simpa only [replayCommands, ite_eq_right joined] using replayed
    · intro cursor group args result replayed
      have direct (successful :
          (do
            let (values, cursor) ← replayArguments ops ctx noAlias fuel cursor args
            let command ← (ops.parseCmd cursor.line group values).toOption
            return ([Build.setGroup group command], Build.allocate cursor)) = some result) :
          ∃ values next, Build.arguments ops ctx noAlias cursor args = .ok (values, next) ∧
            (show Build.Result (List Cmd × Build.Cursor) from
              match ops.parseCmd next.line group values with
              | .error message => .error (Build.atLine ctx next.line message, next.env)
              | .ok cmd => .ok ([Build.setGroup group cmd], Build.allocate next)) = .ok result := by
        cases parsed : replayArguments ops ctx noAlias fuel cursor args with
        | none => simp [parsed, bind, Option.bind] at successful
        | some found =>
          rcases found with ⟨values, next⟩
          have real := argsSound _ _ _ parsed
          cases command : ops.parseCmd next.line group values with
          | error reason => simp [parsed, command, bind, Option.bind, Except.toOption] at successful
          | ok cmd =>
            simp [parsed, command, bind, Option.bind, pure, Except.toOption] at successful
            exact ⟨values, next, real, by simp [command, successful]⟩
      rw [Build.command.eq_def]
      cases aliasMode : noAlias with
      | true =>
        obtain ⟨values, next, parsed, computed⟩ := direct
          (by simpa [replayCommand, aliasMode] using replayed)
        simp only [aliasMode] at parsed
        cases command : ops.parseCmd next.line group values <;> simp [command] at computed
        simp [parsed, command, bind, Except.bind, computed]
      | false =>
        cases args with
        | nil =>
          simpa [aliasMode, replayCommand, pure, Except.pure] using replayed
        | cons head tail =>
          cases head with
          | block raw =>
            simpa [aliasMode, replayCommand, pure, Except.pure] using replayed
          | text name =>
            cases alias : Build.aliasFor ctx name with
            | some rhs => simp [aliasMode, replayCommand, alias] at replayed
            | none =>
              obtain ⟨values, next, parsed, computed⟩ := direct
                (by simpa [aliasMode, replayCommand, alias] using replayed)
              simp only [aliasMode] at parsed
              cases command : ops.parseCmd next.line group values <;> simp [command] at computed
              simp [alias, parsed, command, bind, Except.bind, computed]
    · intro cursor args result replayed
      cases args with
      | nil => simpa [replayArguments, Build.arguments.eq_1] using replayed
      | cons head tail =>
        cases head with
        | text value =>
          rw [Build.arguments.eq_2]
          cases rest : replayArguments ops ctx noAlias fuel cursor tail with
          | none => simp [replayArguments, rest, bind, Option.bind] at replayed
          | some found =>
            rcases found with ⟨values, next⟩
            have sound := argsSound _ _ _ rest
            simp [replayArguments, rest, bind, Option.bind, pure] at replayed
            simp [sound, bind, Except.bind, pure, Except.pure, replayed]
        | block raw =>
          rw [Build.arguments.eq_3]
          cases block : replayCommands ops ctx noAlias fuel (Build.allocate cursor) none raw with
          | none => simp [replayArguments, block, bind, Option.bind] at replayed
          | some found =>
            rcases found with ⟨nested, next⟩
            have sound := commandsSound _ _ _ _ block
            cases rest : replayArguments ops ctx noAlias fuel next tail with
            | none => simp [replayArguments, block, rest, bind, Option.bind] at replayed
            | some found =>
              rcases found with ⟨values, finish⟩
              have tailSound := argsSound _ _ _ rest
              simp [replayArguments, block, rest, bind, Option.bind, pure] at replayed
              simp [sound, tailSound, bind, Except.bind, pure, Except.pure, replayed]

def replayParse (ctx : Ctx) (env : Env) (text : Bytes) : Outcome :=
  let parser := stringCtx ctx
  let parsed := parseText parser env (Lex.cString text)
  let cursor : Build.Cursor := ⟨parsed.env, parser.firstLine, 0⟩
  match parsed.error, replayCommands (buildOps parser) parser parser.flags.noAlias
    (text.length + 16) cursor none parsed.commands with
  | none, some (commands, cursor) => ⟨.ok commands, cursor.env⟩
  | _, _ => parseString ctx env text

theorem replay_parse (ctx : Ctx) (env : Env) (text : Bytes) :
    replayParse ctx env text = parseString ctx env text := by
  simp only [replayParse]
  split
  · rename_i commands cursor noError replayed
    have built := (replay_sound _ _ _ _).1 _ _ _ _ replayed
    simp [parseString, noError, build, built]
  · rfl

def installed (result : Except Failure Store) : Bool :=
  match result with
  | .ok store => store.tables.any (fun (_, current) => !current.active.isEmpty)
  | .error _ => false

def defaultParsesAndBinds (text : Bytes) : Bool :=
  installed (installDefault {} text)

theorem readTokens_more {σ : Type} (lx : Lexer σ) (ctx : Ctx) (fuel extra : Nat)
    (state : Grammar.State) (cursor : σ)
    (good : (Grammar.readTokens lx ctx state cursor fuel).error = none) :
    Grammar.readTokens lx ctx state cursor (fuel + extra) =
      Grammar.readTokens lx ctx state cursor fuel := by
  induction fuel generalizing state cursor with
  | zero => simp [Grammar.readTokens] at good
  | succ fuel ih =>
    cases lexed : lx.next state.env cursor with
    | mk token next =>
      cases stepped : Grammar.step ctx state (lx.line next) token with
      | next new =>
        have goodNext : (Grammar.readTokens lx ctx new next fuel).error = none := by
          simpa only [Grammar.readTokens, lexed, stepped] using good
        simpa only [Nat.succ_add, Grammar.readTokens, lexed, stepped] using ih new next goodNext
      | done commands => simp only [Nat.succ_add, Grammar.readTokens, lexed, stepped]
      | fail message => simp [Grammar.readTokens, lexed, stepped] at good

def readDefault (text : Bytes) (fuel : Nat) : Parsed :=
  let parser := stringCtx defaultParseContext
  Grammar.readTokens (lexer parser) parser { env := Env.empty }
    (LexState.start (Lex.cString text) parser.firstLine) fuel

def buildDefault (parsed : Parsed) (fuel : Nat) : Option (List Cmd × Build.Cursor) :=
  let parser := stringCtx defaultParseContext
  replayCommands (buildOps parser) parser parser.flags.noAlias fuel
    ⟨parsed.env, parser.firstLine, 0⟩ none parsed.commands

def checkDefault (text : Bytes) (tokenFuel buildFuel : Nat) : Bool :=
  let parsed := readDefault text tokenFuel
  if tokenFuel ≤ tokenBudget (Lex.cString text) && parsed.error.isNone then
    (buildDefault parsed buildFuel).any fun (commands, cursor) =>
      installed (installParsedDefault {} text ⟨.ok commands, cursor.env⟩ replayParse)
  else false

theorem checked_default (text : Bytes) (tokenFuel buildFuel : Nat)
    (checked : checkDefault text tokenFuel buildFuel = true) :
    defaultParsesAndBinds text = true := by
  simp only [checkDefault] at checked
  split at checked
  · rename_i conditions
    obtain ⟨budget, noError⟩ : tokenFuel ≤ tokenBudget (Lex.cString text) ∧
        (readDefault text tokenFuel).error = none := by simpa using conditions
    cases built : buildDefault (readDefault text tokenFuel) buildFuel with
    | none => simp [built] at checked
    | some result =>
      obtain ⟨commands, cursor⟩ := result
      have rawEq : parseText (stringCtx defaultParseContext) Env.empty (Lex.cString text) =
          readDefault text tokenFuel := by
        have enough : tokenFuel + (tokenBudget (Lex.cString text) - tokenFuel) =
            tokenBudget (Lex.cString text) := Nat.add_sub_of_le budget
        unfold parseText parseTokens
        rw [← enough]
        exact readTokens_more _ _ _ _ _ _ noError
      have parsedCmds :=
        (replay_sound _ _ _ _).1 _ _ _ _ built
      have outcome : parseString defaultParseContext Env.empty text =
          ⟨.ok commands, cursor.env⟩ := by
        simp [parseString, rawEq, noError, build, parsedCmds]
      have bodyParser : replayParse = parseString := by
        funext ctx env input
        exact replay_parse ctx env input
      have actually : defaultParsesAndBinds text = true := by
        unfold defaultParsesAndBinds installDefault
        change installed (installParsedDefault {} text
          (parseString defaultParseContext Env.empty text)) = true
        simpa only [outcome, built, Option.any_some, bodyParser] using checked
      exact actually
  · contradiction

def defaultBindingCheck (index : Nat) : Bool :=
  defaultParsesAndBinds defaultBindings[index]!

def defaultBindingsExcept (excluded : List Nat) : List Bytes :=
  (defaultBindings.zipIdx.filter fun (_, index) => !excluded.contains index).map Prod.fst

theorem indexed_defaults_except (excluded : List Nat)
    (checked : ((List.range' 0 defaultBindings.length).filter
      (fun index => !excluded.contains index)).all defaultBindingCheck = true) :
    (defaultBindingsExcept excluded).all defaultParsesAndBinds = true := by
  apply List.all_eq_true.mpr
  intro binding member
  unfold defaultBindingsExcept at member
  obtain ⟨entry, filtered, rfl⟩ := List.mem_map.mp member
  obtain ⟨zipped, included⟩ := List.mem_filter.mp filtered
  have bound := List.snd_lt_of_mem_zipIdx zipped
  have position : entry.2 ∈ List.range' 0 defaultBindings.length :=
    List.mem_range'.mpr ⟨entry.2, bound, by simp⟩
  have picked : entry.2 ∈ (List.range' 0 defaultBindings.length).filter
      (fun index => !excluded.contains index) :=
    List.mem_filter.mpr ⟨position, included⟩
  have result := List.all_eq_true.mp checked entry.2 picked
  have found := List.mem_zipIdx_iff_getElem?.mp zipped
  simpa only [defaultBindingCheck, List.getElem!_eq_getElem?_getD, found,
    Option.getD_some] using result

macro "check_key_default " proof:ident index:num tokenFuel:num buildFuel:num source:str : command =>
  `(theorem $proof : defaultBindingCheck $index = true := by
      change defaultParsesAndBinds (bytes $source) = true
      apply checked_default _ $tokenFuel $buildFuel
      decide +kernel)

end Tmuxspec.Server.Keys
