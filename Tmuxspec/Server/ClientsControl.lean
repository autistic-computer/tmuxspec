import Tmuxspec.Server.ClientsState
import Tmuxspec.Server.ClientsFormats
import Tmuxspec.Server.Sizes
import Tmuxspec.Server.PanesThm
import Tmuxspec.Server.SessionsThm

namespace Tmuxspec.Server.Clients

open Parse (bytes)
open Sessions (outside error has flag flagUse positionals)

def consume (byte : UInt8) (input : Bytes) : Option Bytes :=
  match input with
  | b :: rest => if b == byte then some rest else none
  | [] => none

def pairSize (sep : UInt8) (input : Bytes) : Option (Nat × Nat) := do
  let (x, rest) ← scanUInt input
  let y ← (consume sep rest).bind scanUInt
  return (x, y.1)

inductive SizeRequest where
  | terminal (size : Nat × Nat)
  | window (id : Nat) (size : Option (Nat × Nat))
deriving Repr, DecidableEq

def parseSize (input : Bytes) : Option SizeRequest :=
  if input.head? == some 64 then do
    let (id, rest) ← scanUInt (input.drop 1)
    return .window id ((consume 58 rest).bind (pairSize 120))
  else
    ((pairSize 44 input).orElse (fun _ => pairSize 120 input)).map .terminal

def validSize (size : Nat × Nat) : Bool :=
  1 ≤ size.1 && size.1 ≤ 10000 && 1 ≤ size.2 && size.2 ≤ 10000

export Sizes (setAssoc)

def setSize (c : Client) : SizeRequest → Client
  | .terminal (width, height) => { c with width, height, sizeChanged := true }
  | .window id size =>
    { c with windowSizes := setAssoc c.windowSizes id size
             windowSizeChanged := c.windowSizeChanged || size.isSome }

def paneRequest (st : State) (row : Client × List Bytes) (raw : Bytes) : Client × List Bytes := Id.run do
  let (c, notices) := row
  let head := raw.takeWhile (· != 58)
  let rest := raw.drop (head.length + 1)
  let some (id, _) := (consume 37 head).bind scanUInt | return row
  if (paneById st id).isNone then return row
  let entry := c.paneStates.lookup id
  let (off, paused) := entry.getD (false, false)
  let next := fun nextOff nextPaused => { c with paneStates := setAssoc c.paneStates id (some (nextOff, nextPaused)) }
  if rest == bytes "off" then return (next true paused, notices)
  if rest == bytes "on" && off then return (next false paused, notices)
  if rest == bytes "pause" && !paused then
    return (next off true, notices ++ [bytes ("%pause %" ++ toString id)])
  if rest == bytes "continue" && paused then
    return (next off false, notices ++ [bytes ("%continue %" ++ toString id)])
  return row

def subscriptionTarget (what : Bytes) : Bool :=
  what.isEmpty || what == bytes "%*" || what == bytes "@*" ||
    ([37, 64].contains (what.headD 0) &&
      ((scanNumber (what.drop 1)).any fun (id, _) =>
        let n := id % 4294967296
        n < 2147483648))

def parseSubscriptionRequest (raw : Bytes) : Option (Bytes × Bytes × Bytes) := do
  let name := raw.takeWhile (· != 58)
  let rest := raw.drop name.length
  let afterName := rest.drop 1
  let what := afterName.takeWhile (· != 58)
  let afterWhat := afterName.drop what.length
  if rest.isEmpty || afterWhat.isEmpty || !subscriptionTarget what then
    none
  else
    some (name, what, afterWhat.drop 1)

def subscriptionRequest (c : Client) (raw : Bytes) : Client :=
  match parseSubscriptionRequest raw with
  | none => { c with subscriptions := setAssoc c.subscriptions raw none }
  | some (name, what, format) => { c with subscriptions := setAssoc c.subscriptions name (some (what, format)) }

def flagValues (cmd : Parse.Cmd) (key : Char) : List Bytes :=
  (flagUse cmd key).map (·.values) |>.getD []

export Sizes (sizeEligible relevantSizeClients minimumSize sizeFor
  sizedWindow sizedWindow_valid resizeOne ResizePlan planResize manualSize applyResizePlan
  resizeAll readyDeferredSize recordDeferredSizes applyDeferredSizes remainingDeferredSizes)

end Tmuxspec.Server.Clients
