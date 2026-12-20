import Tmuxspec.Options.Model

namespace Tmuxspec.Options.Exe

open Tmuxspec.Options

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
  host : Host := {}
  world : World := ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩

private def orNone (text : String) : Option (Option Nat) :=
  if text == "-" then some none else text.toNat?.map some

private def render (reply : Reply) : String :=
  match reply.error with
  | none => String.intercalate "\n" (s!"ok {reply.lines.length}" :: reply.lines.map toHex)
  | some error =>
    if outside error then "outside"
    else String.intercalate "\n"
      (s!"error {reply.lines.length} {toHex error}" :: reply.lines.map toHex)

inductive Request where
  | reset (shell : Bytes) (editor : Option Bytes)
  | session (id : Nat)
  | window (id : Nat)
  | pane (id window : Nat)
  | shell (path : Bytes)
  | env (name value : Bytes)
  | run (target : Target) (args : List Bytes)

def decode (line : String) : Option Request :=
  let words := line.trimAscii.toString.splitOn " " |>.filter (· ≠ "")
  match words with
  | ["reset", shell, editor] => do
    let shell ← fromHex shell
    let editor ← if editor == "none" then some none else (fromHex editor).map some
    return .reset shell editor
  | ["session", id] => id.toNat?.map .session
  | ["window", id] => id.toNat?.map .window
  | ["pane", id, window] => do return .pane (← id.toNat?) (← window.toNat?)
  | ["shell", path] => (fromHex path).map .shell
  | ["env", name, value] => do return .env (← fromHex name) (← fromHex value)
  | "run" :: session :: window :: pane :: args => do
    let target : Target :=
      { session := ← orNone session, window := ← orNone window, pane := ← orNone pane }
    return .run target (← args.mapM fromHex)
  | _ => none

def execute (s : Session) : Request → Session × String
  | .reset shell editor =>
    let host : Host := {}
    ({ host := host, world := initial (convert host) catalog { shell := shell, editor := editor } }, "ok")
  | .session id => ({ s with world := addSession s.world id }, "ok")
  | .window id => ({ s with world := addWindow s.world id }, "ok")
  | .pane id window => ({ s with world := addPane s.world id window }, "ok")
  | .shell path => ({ s with host := { s.host with shells := s.host.shells ++ [path] } }, "ok")
  | .env name value => ({ s with host := { s.host with env := s.host.env.put name value } }, "ok")
  | .run target args =>
    let reply := runArguments s.host s.world target args
    ({ host := { s.host with env := reply.env }, world := reply.world }, render reply)

def step (state : Session) (line : String) : Session × String :=
  match decode line with
  | some request => execute state request
  | none => (state, "bad")

theorem step_bad_request (state : Session) (line : String) (bad : decode line = none) :
    step state line = (state, "bad") := by
  simp only [step, bad]

end Tmuxspec.Options.Exe
