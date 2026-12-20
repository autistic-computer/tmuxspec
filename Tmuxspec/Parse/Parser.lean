import Tmuxspec.Parse.Lex
import Tmuxspec.Parse.Grammar
import Tmuxspec.Parse.Build
import Tmuxspec.Parse.Table
import Tmuxspec.Parse.Lookup
import Tmuxspec.Parse.Args
import Tmuxspec.Parse.Print

namespace Tmuxspec.Parse

def tokenBudget (input : Bytes) : Nat := 2 * input.length + 16

section
variable [Utf8Locale]

def parseText (ctx : Ctx) (env : Env) (input : Bytes) : Parsed :=
  parseTokens (lexer ctx) ctx env (LexState.start input ctx.firstLine) (tokenBudget input)

def buildOps (ctx : Ctx) : BuildOps where
  parseCmd := parseCmd table
  parseText := parseText ctx

def stringCtx (ctx : Ctx) : Ctx :=
  { ctx with file := none, firstLine := 0, flags := { ctx.flags with oneGroup := true } }

def parseString (ctx : Ctx) (env : Env) (input : Bytes) : Outcome :=
  let ctx := stringCtx ctx
  let parsed := parseText ctx env (Lex.cString input)
  match parsed.error with
  | some error => ⟨.error error, parsed.env⟩
  | none => build (buildOps ctx) ctx parsed.env 0 parsed.commands

def argumentsCtx (ctx : Ctx) : Ctx :=
  { ctx with file := none, firstLine := 0 }

def parseArguments (ctx : Ctx) (env : Env) (argv : List Bytes) : Outcome :=
  let ctx := argumentsCtx ctx
  build (buildOps ctx) ctx env 0 (splitArguments ctx.firstLine argv)

end

private theorem parseString_env_empty (ctx : Ctx) (env : Env) (input : Bytes)
    (empty : (parseText (stringCtx ctx) env (Lex.cString input)).commands.isEmpty = true) :
    (parseString ctx env input).env = (parseText (stringCtx ctx) env (Lex.cString input)).env := by
  unfold parseString
  dsimp only
  split
  · rfl
  · simp [build, List.isEmpty_iff.mp empty, Build.commands]

example :
    let input := bytes "%hidden A=a\n%hidden Z=z" ++ [0] ++ bytes "\nZ=clear"
    (parseString {} Env.empty input).env =
      (Env.empty.put (bytes "A") (bytes "a") true).put (bytes "Z") (bytes "z") true := by
  refine (parseString_env_empty _ _ _ (by decide +kernel)).trans ?_
  decide +kernel

example :
    (parseString {} Env.empty (bytes "%hidden A=a\nA=b")).env =
      Env.empty.put (bytes "A") (bytes "b") := by
  refine (parseString_env_empty _ _ _ (by decide +kernel)).trans ?_
  decide +kernel

example :
    splitArguments 0 [bytes "list-sessions;" ++ [0, 120], bytes "display-message", [0, 59]] =
      [(0, [.text (bytes "list-sessions")]), (0, [.text (bytes "display-message"), .text []])] := by
  have head : Build.argumentEnd (bytes "list-sessions;" ++ [0, 120]) =
      (true, some (bytes "list-sessions")) := by decide +kernel
  have name : Build.argumentEnd (bytes "display-message") =
      (false, some (bytes "display-message")) := by decide +kernel
  have empty : Build.argumentEnd [0, 59] = (false, some []) := by decide +kernel
  simp [splitArguments, Build.split, head, name, empty]

def printEscaped [Utf8Locale] (table : Array Entry) : List Cmd → Bytes
  | [] => []
  | [command] => printCmd table command
  | command :: rest => printCmd table command ++ bytes " \\; " ++ printEscaped table rest

end Tmuxspec.Parse
