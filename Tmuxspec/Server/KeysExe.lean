import Tmuxspec.Server.Keys

namespace Tmuxspec.Server.Keys.Exe

open Tmuxspec.Parse (Bytes Env)
open Tmuxspec.Server.Keys

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def toHex (value : Bytes) : String :=
  if value.isEmpty then "-"
  else String.ofList (value.flatMap fun byte =>
    [hexDigit (byte.toNat / 16), hexDigit (byte.toNat % 16)])

private def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

private def hexPairs : List Char → Option Bytes
  | [] => some []
  | high :: low :: rest => do
    let byte := (← hexValue high) * 16 + (← hexValue low)
    return byte.toUInt8 :: (← hexPairs rest)
  | _ => none

private def fromHex (text : String) : Option Bytes :=
  if text == "-" then some [] else hexPairs text.toList

private def paneHex : PaneInput → String
  | .text text => toHex text
  | .key key => toHex ((List.range 8).reverse.map fun n =>
    UInt8.ofNat (key.toNat / (256 ^ n) % 256))

structure Session where
  defaults : Store
  store : Store
  env : Env := Env.empty

def boot : Except String Session :=
  match initial with
  | .ok defaults => .ok { defaults, store := defaults }
  | .error (.error message) => .error ("default binding: " ++ toHex (message.getD []))
  | .error (.outside reason) => .error ("default binding outside: " ++ toHex reason)

inductive Request where
  | reset
  | run (argv : List Bytes)

abbrev Response := List (Nat × String)

def decode (line : String) : Option Request :=
  let words := line.trimAscii.toString.splitOn " " |>.filter (· ≠ "")
  match words with
  | ["reset"] => some .reset
  | "run" :: first :: rest => ((first :: rest).mapM fromHex).map .run
  | _ => none

def render (reply : CommandReply) : Response :=
  let output (header : String) :=
    let lines := (header :: reply.lines.map toHex).map fun line => (1, line ++ "\n")
    let keys := match reply.batches with
      | none => []
      | some batches =>
        let chunks := batches.filterMap fun batch =>
          if batch.items.isEmpty then none
          else some (batch.repetitions, String.join (batch.items.map fun input => " " ++ paneHex input))
        (1, "keys") :: chunks ++ [(1, "\n")]
    lines ++ keys
  match reply.error with
  | none => output s!"ok {reply.lines.length}"
  | some (.error message) => output s!"error {reply.lines.length} {toHex (message.getD [])}"
  | some (.outside _) => [(1, "outside\n")]

def execute (s : Session) : Request → Session × Response
  | .reset => ({ s with store := s.defaults, env := Env.empty }, [(1, "ok 0\n")])
  | .run argv =>
    let reply := runArguments s.store { env := s.env } argv
    ({ s with store := reply.store, env := reply.env }, render reply)

def step (s : Session) (line : String) : Session × Response :=
  match decode line with
  | some request => execute s request
  | none => (s, [(1, "bad\n")])

theorem step_bad_request (s : Session) (line : String) (bad : decode line = none) :
    step s line = (s, [(1, "bad\n")]) := by
  simp only [step, bad]

end Tmuxspec.Server.Keys.Exe
