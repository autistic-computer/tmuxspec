import Tmuxspec.Server.Env

namespace Tmuxspec.Server.Env.Exe

open Tmuxspec.Server.Env
open Tmuxspec.Parse (Bytes bytes)

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def toHex (value : Bytes) : String :=
  if value.isEmpty then "-"
  else String.ofList (value.flatMap fun byte => [hexDigit (byte.toNat / 16), hexDigit (byte.toNat % 16)])

private def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

private def hexPairs : List Char → List UInt8 → Option Bytes
  | [], acc => some acc.reverse
  | high :: low :: rest, acc => do
    let byte := (← hexValue high) * 16 + (← hexValue low)
    if byte == 0 then none else hexPairs rest (byte.toUInt8 :: acc)
  | _, _ => none

private def fromHex (text : String) : Option Bytes :=
  if text == "-" then some [] else hexPairs text.toList []

private def render (step : Step) : String :=
  let k := step.lines.length
  let header := match step.error with
    | none => s!"ok {k}"
    | some error => s!"error {k} {toHex error}"
  String.intercalate "\n" (header :: step.lines.map toHex)

private def runArguments (store : Store) (session : Option Nat) (argv : List Bytes) : Store × String :=
  let outcome := Tmuxspec.Parse.parseArguments {} (toParseEnv store.global) argv
  match outcome.result with
  | .error error => (store, render (fail store error.message))
  | .ok [cmd] =>
    if Command.entryName cmd == bytes "set-environment" && Command.has cmd 'F' then
      (store, "outside")
    else
      let target : Target :=
        { session := session.filter store.sessions.contains, text := Command.targetText cmd }
      match run store cmd target id with
      | some step => (step.store, render step)
      | none => (store, "outside")
  | .ok [] => (store, "ok 0")
  | .ok _ => (store, "outside")

inductive Request where
  | reset
  | global (name value : CStringBytes)
  | session (id : Nat)
  | run (session : Option Nat) (argv : List Bytes)

def decode (line : String) : Option Request :=
  let words := line.trimAscii.toString.splitOn " " |>.filter (· != "")
  match words with
  | ["reset"] => some .reset
  | ["global", name, value] => do
    let name := CStringBytes.ofBytes (← fromHex name)
    let value := CStringBytes.ofBytes (← fromHex value)
    return .global name value
  | ["session", id] => id.toNat?.map .session
  | "run" :: session :: arg :: args => do
    let session ← if session == "-" then some none else session.toNat?.map some
    let argv ← (arg :: args).mapM fromHex
    return .run session argv
  | _ => none

def execute (store : Store) : Request → Store × String
  | .reset => ({}, "ok")
  | .global name value => ({ store with global := environ_set store.global name value }, "ok")
  | .session id => (addSession store id, "ok")
  | .run session argv => runArguments store session argv

def step (state : Store) (line : String) : Store × String :=
  match decode line with
  | some request => execute state request
  | none => (state, "bad")

theorem step_bad_request (state : Store) (line : String) (bad : decode line = none) :
    step state line = (state, "bad") := by
  simp only [step, bad]

end Tmuxspec.Server.Env.Exe
