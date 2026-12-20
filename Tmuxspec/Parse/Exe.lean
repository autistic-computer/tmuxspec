import Tmuxspec.Parse.File

namespace Tmuxspec.Parse.Exe

open Tmuxspec.Parse

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def toHex (value : Bytes) : String :=
  if value.isEmpty then "-"
  else String.ofList (value.flatMap fun byte => [hexDigit (byte.toNat / 16), hexDigit (byte.toNat % 16)])

private def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

private def pairs : List Char → Option Bytes
  | [] => some []
  | high :: low :: rest => do
    let byte := (← hexValue high) * 16 + (← hexValue low)
    let tail ← pairs rest
    some (byte.toUInt8 :: tail)
  | _ => none

private def fromHex (text : String) : Option Bytes :=
  if text == "-" then some [] else pairs text.toList

structure Session where
  env : Env := Env.empty
  home : Option Bytes := none
  userHomes : List (Bytes × Bytes) := []
  aliases : List (Bytes × Bytes) := []

private def splitAlias (value : Bytes) : List (Bytes × Bytes) :=
  let value := Lex.cString value
  if value.contains 61 then
    [(value.takeWhile (· != 61), (value.dropWhile (· != 61)).drop 1)]
  else []

private def Session.ctx (s : Session) : Ctx :=
  { home := s.home, userHomes := s.userHomes, aliases := s.aliases }

private def answer (printed : List Cmd → Bytes) (outcome : Outcome) : String :=
  match outcome.result with
  | .ok commands => s!"ok {toHex (printed commands)}"
  | .error error => s!"error {toHex error.message}"

inductive Request where
  | reset
  | hidden
  | env (name value : Bytes)
  | home (path : Bytes)
  | userHome (user path : Bytes)
  | alias (value : Bytes)
  | string (text : Bytes)
  | file (name text : Bytes)
  | argv (args : List Bytes)

def decode (line : String) : Option Request :=
  let words := line.trimAscii.toString.splitOn " " |>.filter (· ≠ "")
  match words with
  | ["reset"] => some .reset
  | ["hidden"] => some .hidden
  | ["env", name, value] => do return .env (← fromHex name) (← fromHex value)
  | ["home", path] => (fromHex path).map .home
  | ["userhome", user, path] => do return .userHome (← fromHex user) (← fromHex path)
  | ["alias", value] => (fromHex value).map .alias
  | ["string", text] => (fromHex text).map .string
  | ["file", name, text] => do return .file (← fromHex name) (← fromHex text)
  | "argv" :: args => (args.mapM fromHex).map .argv
  | _ => none

variable [Utf8Locale]

def execute (s : Session) : Request → Session × String
  | .reset => ({}, "ok")
  | .hidden => (s, String.intercalate " " ("ok" :: s.env.hiddenNames.map toHex))
  | .env name value => ({ s with env := s.env.put name value }, "ok")
  | .home path => ({ s with home := some path }, "ok")
  | .userHome user path => ({ s with userHomes := s.userHomes ++ [(user, path)] }, "ok")
  | .alias value => ({ s with aliases := s.aliases ++ splitAlias value }, "ok")
  | .string text =>
    let outcome := parseString s.ctx s.env text
    ({ s with env := outcome.env }, answer (printList table) outcome)
  | .file name text =>
    let (output, env) := sourceFile s.ctx s.env name text
    ({ s with env }, s!"ok {toHex output}")
  | .argv args =>
    let outcome := parseArguments s.ctx s.env args
    ({ s with env := outcome.env }, answer (printEscaped table) outcome)

def step (s : Session) (line : String) : Session × Except String String :=
  match decode line with
  | some request =>
    let (next, reply) := execute s request
    (next, .ok reply)
  | none => (s, .error s!"bad request: {line}")

theorem step_bad_request (s : Session) (line : String) (bad : decode line = none) :
    step s line = (s, .error s!"bad request: {line}") := by
  simp only [step, bad]

end Tmuxspec.Parse.Exe
