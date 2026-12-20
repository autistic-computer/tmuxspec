import Tmuxspec.Parse.Types

namespace Tmuxspec.Parse

namespace Grammar

inductive BranchStyle where
  | inline
  | multiline

inductive Frame where
  | block (outerLines : List RawCommand) (outerHasLine : Bool)
      (before : List RawCommand) (args : List RawArg)
  | branches (outerLines : List RawCommand) (outerHasLine : Bool)
      (before : List RawCommand) (style : BranchStyle)
      (selected : Option (List RawCommand)) (inElse : Bool)

inductive Phase where
  | begin
  | named (before : List RawCommand) (args : List RawArg)
  | assigned (before : List RawCommand)
  | afterSemi (before : List RawCommand)
  | commands (rev : List RawCommand)
  | statement (rev : List RawCommand)
  | hidden
  | ifTest (before : List RawCommand) (allowMultiline : Bool)
  | ifBody (before : List RawCommand) (allowMultiline : Bool)
  | elifTest (style : BranchStyle)
  | branchNewline

structure State where
  env : Env
  scopes : List Bool := []
  frames : List Frame := []
  lines : List RawCommand := []
  hasLine : Bool := false
  phase : Phase := .begin

inductive Step where
  | next (state : State)
  | done (commands : List RawCommand)
  | fail (message : Bytes)

def syntaxError : Step := .fail (bytes "syntax error")

def currentScope (st : State) : Bool := st.scopes.headD true

def assign (ctx : Ctx) (st : State) (payload : Bytes) (phase : Phase) (hidden : Bool := false) : Step :=
  if payload.length > 16384 then
    .fail (bytes "environment variable is too long")
  else
    let env :=
      if !ctx.flags.parseOnly && st.scopes.all id then
        match payload.dropWhile (· != 61) with
        | _ :: value => st.env.put (payload.takeWhile (· != 61)) value hidden
        | [] => st.env
      else st.env
    .next { st with env, phase }

def truth (ctx : Ctx) (test : Bytes) : Bool :=
  let expanded := Lex.cString (ctx.expand test)
  !expanded.isEmpty && expanded != [48]

def beginCommand (ctx : Ctx) (st : State) (before : List RawCommand)
    (allowMultiline : Bool) (token : Token) : Step :=
  match token with
  | .word name => .next { st with phase := .named before [.text name] }
  | .equals payload => assign ctx st payload (.assigned before)
  | .ifStart => .next { st with phase := .ifTest before allowMultiline }
  | _ => syntaxError

def finishStatement (st : State) (rev : List RawCommand) (token : Token) : Step :=
  let rev := if currentScope st then rev else []
  match token, st.frames with
  | .newline, _ => .next { st with lines := rev ++ st.lines, hasLine := true, phase := .begin }
  | .rbrace, .block outerLines outerHasLine before args :: frames =>
    .next { st with
      frames := frames
      lines := outerLines
      hasLine := outerHasLine
      phase := .named before (.block ((rev ++ st.lines).reverse) :: args) }
  | _, _ => syntaxError

def branchStart : BranchStyle → Phase
  | .inline => .begin
  | .multiline => .branchNewline

def endBranch (st : State) (rev : List RawCommand) (token : Token) : Step :=
  match st.frames with
  | .branches outerLines outerHasLine before style selected inElse :: frames =>
    let selected := if selected.isNone && currentScope st then some rev else selected
    match token with
    | .endif =>
      let chosen := selected.getD []
      let phase := match style with
        | .inline => .commands (chosen ++ before)
        | .multiline => .statement chosen
      .next { st with
        frames := frames
        lines := outerLines
        hasLine := outerHasLine
        scopes := st.scopes.drop 1
        phase := phase }
    | .elif =>
      if inElse then syntaxError
      else
        .next { st with
          lines := []
          hasLine := false
          phase := .elifTest style
          frames := .branches outerLines outerHasLine before style selected false :: frames }
    | .otherwise =>
      if inElse then syntaxError
      else
        .next { st with
          lines := []
          hasLine := false
          phase := branchStart style
          scopes := (!currentScope st) :: st.scopes.drop 1
          frames := .branches outerLines outerHasLine before style selected true :: frames }
    | _ => syntaxError
  | _ => syntaxError

def finishCommands (st : State) (rev : List RawCommand) (token : Token) : Step :=
  match token, st.frames with
  | .semicolon, _ => .next { st with phase := .afterSemi rev }
  | _, .branches _ _ _ .inline _ _ :: _ => endBranch st rev token
  | _, _ => finishStatement st rev token

def beginStatement (ctx : Ctx) (st : State) (token : Token) : Step :=
  match st.frames with
  | .branches _ _ _ .inline _ _ :: _ => beginCommand ctx st [] false token
  | _ =>
    match token, st.frames with
    | .eof, [] => .done st.lines.reverse
    | .hidden, _ => .next { st with phase := .hidden }
    | .newline, _ | .rbrace, _ => finishStatement st [] token
    | .elif, _ | .otherwise, _ | .endif, _ =>
      if st.hasLine then endBranch st st.lines token else syntaxError
    | _, _ => beginCommand ctx st [] true token

def enterBranches (st : State) (before : List RawCommand) (style : BranchStyle) : State :=
  { st with
    lines := []
    hasLine := false
    phase := .begin
    frames := .branches st.lines st.hasLine before style none false :: st.frames }

def step (ctx : Ctx) (st : State) (line : Nat) (token : Token) : Step :=
  match st.phase with
  | .begin => beginStatement ctx st token
  | .named before args =>
    match token with
    | .word text | .equals text => .next { st with phase := .named before (.text text :: args) }
    | .lbrace =>
      .next { st with
        phase := .begin
        lines := []
        hasLine := false
        frames := .block st.lines st.hasLine before args :: st.frames }
    | _ =>
      finishCommands st (if currentScope st then (line, args.reverse) :: before else []) token
  | .assigned before =>
    match token with
    | .word name => .next { st with phase := .named before [.text name] }
    | _ => finishCommands st [] token
  | .afterSemi before =>
    match token with
    | .word _ | .equals _ | .ifStart => beginCommand ctx st before false token
    | _ => finishCommands st before token
  | .commands rev => finishCommands st rev token
  | .statement rev => finishStatement st rev token
  | .hidden =>
    match token with
    | .equals payload => assign ctx st payload (.statement []) true
    | _ => syntaxError
  | .ifTest before allowMultiline =>
    match token with
    | .word test | .format test =>
      .next { st with scopes := truth ctx test :: st.scopes, phase := .ifBody before allowMultiline }
    | _ => syntaxError
  | .ifBody before allowMultiline =>
    match allowMultiline, token with
    | true, .newline => .next (enterBranches st before .multiline)
    | _, _ => beginCommand ctx (enterBranches st before .inline) [] false token
  | .elifTest style =>
    match token with
    | .word test | .format test =>
      .next { st with scopes := truth ctx test :: st.scopes.drop 1, phase := branchStart style }
    | _ => syntaxError
  | .branchNewline =>
    match token with
    | .newline => .next { st with phase := .begin }
    | _ => syntaxError

def readTokens {σ : Type} (lx : Lexer σ) (ctx : Ctx) (st : State) (cursor : σ) :
    Nat → Parsed
  | 0 => ⟨[], st.env, some ⟨lx.line cursor, bytes "fuel exhausted"⟩⟩
  | fuel + 1 =>
    let (token, cursor) := lx.next st.env cursor
    let line := lx.line cursor
    match step ctx st line token with
    | .next st => readTokens lx ctx st cursor fuel
    | .done commands => ⟨commands, st.env, none⟩
    | .fail message => ⟨[], st.env, some ⟨line, (lx.diagnostic cursor).getD message⟩⟩

end Grammar

def parseTokens {σ : Type} (lx : Lexer σ) (ctx : Ctx) (env : Env) (start : σ) (fuel : Nat) :
    Parsed :=
  Grammar.readTokens lx ctx { env } start fuel

end Tmuxspec.Parse
