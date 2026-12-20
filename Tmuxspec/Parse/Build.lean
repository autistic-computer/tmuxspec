import Tmuxspec.Parse.Types

namespace Tmuxspec.Parse

structure BuildOps where
  parseCmd : Nat → Nat → List Value → Except Bytes Cmd
  parseText : Env → Bytes → Parsed

structure Outcome where
  result : Except ParseError (List Cmd)
  env : Env

namespace Build

structure Cursor where
  env : Env
  line : Nat
  nextGroup : Nat

abbrev Result := Except (ParseError × Env)

@[simp] def Result.env : Result (α × Cursor) → Env
  | .ok (_, cursor) => cursor.env
  | .error (_, env) => env

@[simp] def Result.toOutcome (built : Result (List Cmd × Cursor)) : Outcome :=
  let result := match built with
    | .ok (commands, _) => .ok commands
    | .error (error, _) => .error error
  ⟨result, built.env⟩

structure Group where
  line : Nat
  id : Nat

def allocate (cursor : Cursor) : Cursor :=
  { cursor with nextGroup := cursor.nextGroup + 1 }

def atLine (ctx : Ctx) (line : Nat) (message : Bytes) : ParseError :=
  ⟨line, match ctx.file with
    | none => message
    | some file => file ++ bytes s!":{line}: " ++ message⟩

def aliasLine (ctx : Ctx) (start line : Nat) : Nat :=
  start + (line - ctx.firstLine)

mutual
  def rebaseCommands (ctx : Ctx) (start : Nat) : List RawCommand → List RawCommand
    | [] => []
    | (line, args) :: rest =>
      (aliasLine ctx start line, rebaseArgs ctx start args) :: rebaseCommands ctx start rest
  def rebaseArgs (ctx : Ctx) (start : Nat) : List RawArg → List RawArg
    | [] => []
    | .text word :: rest => .text word :: rebaseArgs ctx start rest
    | .block raw :: rest => .block (rebaseCommands ctx start raw) :: rebaseArgs ctx start rest
end

def appendSuffix (suffix : List RawArg) : List RawCommand → List RawCommand
  | [] => []
  | [(line, args)] => [(line, args ++ suffix)]
  | cmd :: rest => cmd :: appendSuffix suffix rest

def setGroup (group : Nat) : Cmd → Cmd
  | .mk entry line _ flags args => .mk entry line group flags args

def aliasFor (ctx : Ctx) (name : Bytes) : Option Bytes :=
  (ctx.aliases.find? (fun entry => entry.1 == name)).map (fun entry => Lex.cString entry.2)

def aliasRank (noAlias : Bool) : Nat := if noAlias then 0 else 1

mutual
  def commands (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (current : Option Group) (raw : List RawCommand) :
      Result (List Cmd × Cursor) :=
    match raw with
    | [] => .ok ([], if current.isSome then allocate cursor else cursor)
    | (line, args) :: rest => do
      let (group, cursor) :=
        match current with
        | some group =>
          if ctx.flags.oneGroup || group.line == line then (group, cursor)
          else
            let cursor := allocate cursor
            (⟨line, cursor.nextGroup⟩, allocate cursor)
        | none => (⟨line, cursor.nextGroup⟩, allocate cursor)
      let (first, cursor) ← command ops ctx noAlias { cursor with line } group.id args
      let (rest, cursor) ← commands ops ctx noAlias cursor (some group) rest
      return (first ++ rest, cursor)
  termination_by (aliasRank noAlias, sizeOf raw, 0)

  def command (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (group : Nat) (args : List RawArg) : Result (List Cmd × Cursor) := do
    if _enabled : noAlias = false then
      match args with
      | .text name :: suffix =>
        if let some rhs := aliasFor ctx name then
          let parsed := ops.parseText cursor.env rhs
          if let some error := parsed.error then
            return ← .error (atLine ctx (aliasLine ctx cursor.line error.line) error.message, parsed.env)
          let raw := appendSuffix suffix (rebaseCommands ctx cursor.line parsed.commands)
          let (built, cursor) ← commands ops ctx true (allocate { cursor with env := parsed.env })
            none raw
          return (built.map (setGroup group), cursor)
      | _ => return ([], allocate cursor)
    let (values, cursor) ← arguments ops ctx noAlias cursor args
    match ops.parseCmd cursor.line group values with
    | .error message => .error (atLine ctx cursor.line message, cursor.env)
    | .ok cmd => .ok ([setGroup group cmd], allocate cursor)
  termination_by (aliasRank noAlias, sizeOf args, 1)
  decreasing_by
    all_goals simp_wf
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.right; decide)
      | (apply Prod.Lex.left; simp [aliasRank, _enabled])

  def arguments (ops : BuildOps) (ctx : Ctx) (noAlias : Bool) (cursor : Cursor)
      (args : List RawArg) : Result (List Value × Cursor) :=
    match args with
    | [] => .ok ([], cursor)
    | .text text :: rest => do
      let (values, cursor) ← arguments ops ctx noAlias cursor rest
      return (.text text :: values, cursor)
    | .block raw :: rest => do
      let (nested, cursor) ← commands ops ctx noAlias (allocate cursor) none raw
      let (values, cursor) ← arguments ops ctx noAlias cursor rest
      return (.block nested :: values, cursor)
  termination_by (aliasRank noAlias, sizeOf args, 0)
end

def argumentEnd (arg : Bytes) : Bool × Option Bytes :=
  let arg := Lex.cString arg
  match arg.reverse with
  | 59 :: 92 :: rest => (false, some ((59 :: rest).reverse))
  | [59] => (true, none)
  | 59 :: rest => (true, some rest.reverse)
  | _ => (false, some arg)

def split (line : Nat) (rev : List RawArg) : List Bytes → List RawCommand
  | [] => if rev.isEmpty then [] else [(line, rev.reverse)]
  | arg :: rest =>
    let (ends, text) := argumentEnd arg
    let rev := match text with
      | none => rev
      | some text => .text text :: rev
    if ends then (line, rev.reverse) :: split line [] rest
    else split line rev rest

end Build

def build (ops : BuildOps) (ctx : Ctx) (env : Env) (firstGroup : Nat) (raw : List RawCommand) :
    Outcome :=
  (Build.commands ops ctx ctx.flags.noAlias ⟨env, ctx.firstLine, firstGroup⟩ none raw).toOutcome

def splitArguments (line : Nat) (argv : List Bytes) : List RawCommand :=
  Build.split line [] argv

end Tmuxspec.Parse
