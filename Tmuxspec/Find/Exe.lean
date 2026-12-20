import Tmuxspec.Find.Resolve

namespace Tmuxspec.Find.Exe

open Tmuxspec.Find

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

private def bytesLe : Bytes → Bytes → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else bytesLe as bs

structure Mark where
  session : Nat
  index : Nat
  pane : Nat
  raw : Int

structure Build where
  sessions : List Session := []
  windows : List Window := []
  clients : List Client := []
  marked : Option Mark := none
  client : Option Nat := none
  current : Option Mark := none

private def Build.mapSession (b : Build) (id : Nat) (f : Session → Session) : Build :=
  { b with sessions := b.sessions.map fun s => if s.id == id then f s else s }

private def Build.mapWindow (b : Build) (id : Nat) (f : Window → Window) : Build :=
  { b with windows := b.windows.map fun w => if w.id == id then f w else w }

private def Build.state (b : Build) : Option Mark → FindState
  | none => {}
  | some m =>
    let window := do
      let s ← b.sessions.find? (·.id == m.session)
      let l ← s.links.find? (·.index == m.index)
      some l.window
    { session := some m.session, link := some ⟨m.session, m.index⟩, window := window,
      pane := some m.pane, index := m.raw }

private def Build.server (b : Build) : Server :=
  let sessions := b.sessions.map fun s =>
    { s with links := s.links.mergeSort fun a c => a.index ≤ c.index }
  { sessions := sessions.mergeSort fun a c => bytesLe a.name c.name,
    windows := b.windows.mergeSort fun a c => a.id ≤ c.id,
    clients := b.clients,
    marked := b.state b.marked }

private def Build.context (b : Build) : Context :=
  { client := b.client, current := b.state b.current }

private def flagsOf (n : Nat) : Flags :=
  { preferUnattached := n.testBit 0, quiet := n.testBit 1, windowIndex := n.testBit 2,
    defaultMarked := n.testBit 3, exactSession := n.testBit 4, exactWindow := n.testBit 5,
    canFail := n.testBit 6 }

private def typeOf : String → Option FindType
  | "pane" => some .pane
  | "window" => some .window
  | "session" => some .session
  | _ => none

private def statusOf : String → Option Border
  | "off" => some .off
  | "top" => some .top
  | "bottom" => some .bottom
  | _ => none

private def orNone (text : String) (read : String → Option α) : Option (Option α) :=
  if text == "-" then some none else (read text).map some

private def tagged (tag : String) : Option Nat → String
  | none => "-"
  | some n => s!"{tag}{n}"

private def showState (state : FindState) : String :=
  let link := match state.link with
    | none => "-"
    | some l => s!"{l.session}:{l.index}"
  s!"{tagged "$" state.session} {link} {tagged "@" state.window} {tagged "%" state.pane} {state.index}"

private def showOutcome : Outcome → String
  | .found state => s!"found {showState state}"
  | .failed message reported state =>
    s!"failed {if reported then 1 else 0} {toHex message} {showState state}"
  | .fatal => "fatal"

inductive Request where
  | reset
  | session (value : Session)
  | link (session : Nat) (value : Winlink)
  | current (session index : Nat)
  | lastWindows (session : Nat) (indexes : List Nat)
  | window (value : Window)
  | pane (window : Nat) (value : Pane)
  | active (window pane : Nat)
  | lastPanes (window : Nat) (panes : List Nat)
  | zorder (window : Nat) (panes : List Nat)
  | client (value : Client)
  | marked (value : Option Mark)
  | context (client : Option Nat) (current : Option Mark)
  | resolve (kind : FindType) (flags : Flags) (target : Option Bytes)
  | fnmatch (pattern name : Bytes)

def decode (line : String) : Option Request :=
  let words := line.trimAscii.toString.splitOn " " |>.filter (· ≠ "")
  match words with
  | ["reset"] => some .reset
  | ["session", id, name, attached, sec, usec] => do
    return .session {
      id := ← id.toNat?, name := ← fromHex name, activity := ⟨← sec.toInt?, ← usec.toInt?⟩,
      attached := ← attached.toNat?, links := [], current := none, lastWindows := [] }
  | ["link", session, index, window] => do
    let link : Winlink := { index := ← index.toNat?, window := ← window.toNat? }
    return .link (← session.toNat?) link
  | ["current", session, index] => do return .current (← session.toNat?) (← index.toNat?)
  | "lastw" :: session :: indexes => do
    return .lastWindows (← session.toNat?) (← indexes.mapM (·.toNat?))
  | ["window", id, name, sx, sy, base, status] => do
    return .window {
      id := ← id.toNat?, name := ← fromHex name, sx := ← sx.toNat?, sy := ← sy.toNat?,
      panes := [], active := none, lastPanes := [], zIndex := [], modal := none,
      paneBaseIndex := ← base.toNat?, status := ← statusOf status }
  | ["pane", window, id, x, y, sx, sy, point, tty, pty] => do
    let id ← id.toNat?
    let rect : Rect := { x := ← x.toInt?, y := ← y.toInt?, sx := ← sx.toNat?, sy := ← sy.toNat? }
    return .pane (← window.toNat?) {
      id, tty := ← fromHex tty, hasPty := pty == "1", activePoint := ← point.toNat?,
      raw := rect, full := rect, visible := true, floating := false, borderless := false }
  | ["active", window, pane] => do return .active (← window.toNat?) (← pane.toNat?)
  | "lastp" :: window :: panes => do
    return .lastPanes (← window.toNat?) (← panes.mapM (·.toNat?))
  | "zorder" :: window :: panes => do
    return .zorder (← window.toNat?) (← panes.mapM (·.toNat?))
  | ["client", name, tty, session, sec, usec, pane] => do
    return .client {
      name := ← fromHex name, tty := ← fromHex tty, session := ← orNone session (·.toNat?),
      activity := ⟨← sec.toInt?, ← usec.toInt?⟩,
      tmuxPane := ← (if pane == "none" then some none else (fromHex pane).map some) }
  | ["marked", session, index, pane] => do
    return .marked (some {
      session := ← session.toNat?, index := ← index.toNat?, pane := ← pane.toNat?, raw := -1 })
  | ["unmarked"] => some (.marked none)
  | ["context", client] => do return .context (← orNone client (·.toNat?)) none
  | ["context", client, session, index, pane, raw] => do
    let mark : Mark := {
      session := ← session.toNat?, index := ← index.toNat?, pane := ← pane.toNat?, raw := ← raw.toInt? }
    return .context (← orNone client (·.toNat?)) (some mark)
  | ["resolve", type, flags, target] => do
    let target ← if target == "none" then some none else (fromHex target).map some
    return .resolve (← typeOf type) (flagsOf (← flags.toNat?)) target
  | ["fnmatch", pattern, name] => do return .fnmatch (← fromHex pattern) (← fromHex name)
  | _ => none

def execute (b : Build) : Request → Build × String
  | .reset => ({}, "ok")
  | .session session => ({ b with sessions := b.sessions ++ [session] }, "ok")
  | .link session link =>
    (b.mapSession session fun s => { s with links := s.links ++ [link] }, "ok")
  | .current session index =>
    (b.mapSession session fun s => { s with current := some index }, "ok")
  | .lastWindows session indexes =>
    (b.mapSession session fun s => { s with lastWindows := indexes }, "ok")
  | .window window => ({ b with windows := b.windows ++ [window] }, "ok")
  | .pane window pane =>
    (b.mapWindow window fun w => { w with panes := w.panes ++ [pane], zIndex := w.zIndex ++ [pane.id] }, "ok")
  | .active window pane => (b.mapWindow window fun w => { w with active := some pane }, "ok")
  | .lastPanes window panes => (b.mapWindow window fun w => { w with lastPanes := panes }, "ok")
  | .zorder window panes => (b.mapWindow window fun w => { w with zIndex := panes }, "ok")
  | .client client => ({ b with clients := b.clients ++ [client] }, "ok")
  | .marked marked => ({ b with marked }, "ok")
  | .context client current => ({ b with client, current }, "ok")
  | .resolve kind flags target => (b, showOutcome (resolveTarget b.server b.context target kind flags))
  | .fnmatch pattern name => (b, if fnmatch pattern name then "match" else "nomatch")

def step (state : Build) (line : String) : Build × String :=
  match decode line with
  | some request => execute state request
  | none => (state, "bad")

theorem step_bad_request (state : Build) (line : String) (bad : decode line = none) :
    step state line = (state, "bad") := by
  simp only [step, bad]

end Tmuxspec.Find.Exe
