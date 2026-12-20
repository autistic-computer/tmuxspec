import Tmuxspec.Server.Buffers

namespace Tmuxspec.Server.Buffers.Exe

open Tmuxspec.Parse (Bytes bytes)
open Tmuxspec.Server.Buffers

private def hexDigit (value : Nat) : Char :=
  Char.ofNat (if value < 10 then 48 + value else 87 + value)

private def toHex (value : Bytes) : String :=
  if value.isEmpty then "-"
  else String.ofList (value.flatMap fun byte =>
    [hexDigit (byte.toNat / 16), hexDigit (byte.toNat % 16)])

private def hexValue (digit : Char) : Option Nat :=
  if '0' ≤ digit ∧ digit ≤ '9' then some (digit.toNat - 48)
  else if 'a' ≤ digit ∧ digit ≤ 'f' then some (digit.toNat - 87)
  else none

private def hexPairs (decoded : Bytes) : List Char → Option Bytes
  | [] => some decoded.reverse
  | high :: low :: rest => do
    let byte := (← hexValue high) * 16 + (← hexValue low)
    hexPairs (byte.toUInt8 :: decoded) rest
  | _ => none

private def fromHex (token : String) : Option Bytes :=
  if token == "-" then some [] else hexPairs [] token.toList

private def readBit : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

structure Session where
  store : Store := {}
  limit : BufferLimit := defaultLimit
  pane : PaneInputState := {}
  file : Except Bytes Bytes := .ok []
  controlUtf8 : Option Bool := none
  widths : List (Bytes × UInt8) := []
  clock : Nat := 1

private def Session.context (session : Session) : Context :=
  { limit := session.limit, now := session.clock, pane := fun _ => session.pane,
    showSink := match session.controlUtf8 with
      | none => .raw
      | some true => .control
      | some false => .controlNonUtf8 session.widths
    allowStdio := session.controlUtf8.isNone
    readFile := fun path => session.file.mapError (⟨·, path⟩) }

private def render (reply : Reply) (withStatus : Bool := false) : String :=
  if reply.fault.isSome then "outside"
  else
    let count := reply.lines.length
    let header := match reply.error with
      | none => s!"ok {count}"
      | some error => s!"error {count} {toHex error}"
    let status := if !withStatus then [] else
      [if reply.fileCompleted then "status resumed" else
        if reply.abortsGroup then "status aborted" else "status normal"]
    String.intercalate "\n" (header :: reply.lines.map toHex ++ [s!"pane {toHex reply.pane}"] ++ status)

private def unsupported (command : Tmuxspec.Parse.Cmd) : Bool :=
  let entry := entryName command
  (entry == bytes "list-buffers" && (has command 'F' || has command 'f')) ||
  ((entry == bytes "set-buffer" || entry == bytes "load-buffer") && has command 'w') ||
  ((entry == bytes "save-buffer" || entry == bytes "load-buffer") &&
    (argument command).any (·.contains 35))

private def runArguments (session : Session) (argv : List Bytes) (withStatus : Bool) : Session × String :=
  match (Tmuxspec.Parse.parseArguments {} Tmuxspec.Parse.Env.empty argv).result with
  | .error error => (session, render { store := session.store, error := some error.message } withStatus)
  | .ok [command] =>
    if unsupported command then (session, "outside")
    else
      match run session.store command session.context with
      | none => (session, "outside")
      | some reply =>
        if reply.fault.isSome then (session, "outside")
        else ({ session with store := reply.store, clock := session.clock + 1 }, render reply withStatus)
  | .ok [] => (session, render { store := session.store } withStatus)
  | .ok (_ :: _ :: _) => (session, "outside")

inductive Request where
  | reset
  | limit (value : BufferLimit)
  | pane (state : PaneInputState)
  | file (result : Except Bytes Bytes)
  | control (utf8 : Option Bool)
  | width (character : Bytes) (columns : UInt8)
  | run (argv : List Bytes) (withStatus : Bool)

def decode (line : String) : Option Request :=
  let tokens := line.trimAscii.toString.splitOn " " |>.filter (· != "")
  match tokens with
  | ["reset"] => some .reset
  | ["limit", token] => do
    let value ← token.toNat?
    if positive : 0 < value then
      if value ≤ 2147483647 then some (.limit ⟨value, positive⟩)
      else none
    else none
  | ["pane", existence, inputOff, bracketed] => do
    let existsNow ← readBit existence
    let target := if existsNow then .live else .missing (bytes "no current target")
    let pane : PaneInputState :=
      { target, inputOff := ← readBit inputOff, bracketed := ← readBit bracketed }
    return .pane pane
  | ["file", token] => do return .file (.ok (← fromHex token))
  | ["file-error", token] => do return .file (.error (← fromHex token))
  | ["control", "off"] => some (.control none)
  | ["control", utf8] => do return .control (some (← readBit utf8))
  | ["width", token, columns] => do
    let character ← fromHex token
    let width ← columns.toNat?
    if width > 255 then none
    else some (.width character width.toUInt8)
  | mode :: command :: args => do
    if mode != "run" && mode != "run-status" then none
    else
      let argv ← (command :: args).mapM fromHex
      return .run argv (mode == "run-status")
  | _ => none

def execute (session : Session) : Request → Session × String
  | .reset => ({}, "ok")
  | .limit limit => ({ session with limit }, "ok")
  | .pane pane => ({ session with pane }, "ok")
  | .file file => ({ session with file }, "ok")
  | .control controlUtf8 => ({ session with controlUtf8 }, "ok")
  | .width character columns => ({ session with widths := (character, columns) :: session.widths }, "ok")
  | .run argv withStatus => runArguments session argv withStatus

def step (state : Session) (line : String) : Session × String :=
  match decode line with
  | some request => execute state request
  | none => (state, "bad")

theorem step_bad_request (state : Session) (line : String) (bad : decode line = none) :
    step state line = (state, "bad") := by
  simp only [step, bad]

end Tmuxspec.Server.Buffers.Exe
