import Tmuxspec.Find.Types

namespace Tmuxspec.Find

namespace Resolution

def intMax : Int := 2147483647

def uintMax : Int := 4294967295

def ascii (s : String) : Bytes := Tmuxspec.Parse.bytes s

def starts (text : Bytes) (byte : UInt8) : Bool :=
  text.head? == some byte

def hasPrefix (text needle : Bytes) : Bool :=
  text.take needle.length == needle

def decimal (limit : Nat) (value : Nat) : Bytes → Option Nat
  | [] => some value
  | byte :: rest =>
    if byte < 48 || byte > 57 then none
    else
      let next := value * 10 + (byte.toNat - 48)
      if next > limit then none else decimal limit next rest

end Resolution

open Resolution

def strtonum (text : Bytes) (low high : Int) : Option Int := do
  let text := text.dropWhile fun byte => byte == 32 || (byte >= 9 && byte <= 13)
  let negative := starts text 45
  let digits := if negative || starts text 43 then text.drop 1 else text
  if digits.isEmpty then none else
    let limit := if negative then 9223372036854775808 else 9223372036854775807
    let magnitude ← decimal limit 0 digits
    let value := if negative then -(Int.ofNat magnitude) else Int.ofNat magnitude
    if low <= value && value <= high then some value else none

namespace Resolution

def sessionById (srv : Server) (id : Nat) : Option Session :=
  srv.sessions.find? (·.id == id)

def sessionByName (srv : Server) (name : Bytes) : Option Session :=
  srv.sessions.find? (·.name == name)

def windowById (srv : Server) (id : Nat) : Option Window :=
  srv.windows.find? (·.id == id)

def ownedPanes (srv : Server) : List (Window × Pane) :=
  srv.windows.flatMap fun w => w.panes.map fun p => (w, p)

def paneById (srv : Server) (id : Nat) : Option (Window × Pane) :=
  (ownedPanes srv).find? (·.2.id == id)

def idFromText (sigil : UInt8) (text : Bytes) : Option Nat := do
  if starts text sigil then
    return (← strtonum (text.drop 1) 0 uintMax).toNat
  else none

def sessionByIdText (srv : Server) (text : Bytes) : Option Session :=
  (idFromText 36 text).bind (sessionById srv)

def windowByIdText (srv : Server) (text : Bytes) : Option Window :=
  (idFromText 64 text).bind (windowById srv)

def paneByIdText (srv : Server) (text : Bytes) : Option (Window × Pane) :=
  (idFromText 37 text).bind (paneById srv)

def linkAt (s : Session) (index : Nat) : Option Winlink :=
  s.links.find? (·.index == index)

def currentLink (s : Session) : Option Winlink :=
  s.current.bind (linkAt s)

def firstLinkTo (s : Session) (window : Nat) : Option Winlink :=
  s.links.find? (·.window == window)

def sessionHas (s : Session) (window : Nat) : Bool :=
  (firstLinkTo s window).isSome

def windowHasPane (w : Window) (pane : Nat) : Bool :=
  w.panes.any (·.id == pane)

def emptyState (state : FindState) : Bool :=
  state.session.isNone && state.link.isNone && state.window.isNone && state.pane.isNone

end Resolution

def validState (srv : Server) (state : FindState) : Bool :=
  match state.session, state.link, state.window, state.pane with
  | some sid, some ref, some wid, some pid =>
    ref.session == sid &&
      ((sessionById srv sid).bind fun s => linkAt s ref.index).any (·.window == wid) &&
      (windowById srv wid).any (fun w => windowHasPane w pid)
  | _, _, _, _ => false

def checkMarked (srv : Server) : Bool :=
  validState srv srv.marked

def Resolution.rectInRange (r : Rect) : Prop :=
  -intMax - 1 ≤ r.x ∧ r.x ≤ intMax ∧ -intMax - 1 ≤ r.y ∧ r.y ≤ intMax ∧
    r.sx ≤ uintMax.toNat ∧ r.sy ≤ uintMax.toNat

structure WellFormed (srv : Server) : Prop where
  sessionIds : (srv.sessions.map (·.id)).Nodup
  windowIds : (srv.windows.map (·.id)).Nodup
  paneIds : ((ownedPanes srv).map (·.2.id)).Nodup
  sessionOrder : srv.sessions.Pairwise (fun a b => List.Lex (· < ·) a.name b.name)
  linkOrder : ∀ s ∈ srv.sessions, s.links.Pairwise (fun a b => a.index < b.index)
  linkWindows : ∀ s ∈ srv.sessions, ∀ l ∈ s.links, ∃ w ∈ srv.windows, w.id = l.window
  currentLinks : ∀ s ∈ srv.sessions, ∃ l ∈ s.links, s.current = some l.index
  lastWindows : ∀ s ∈ srv.sessions,
    s.lastWindows.Nodup ∧ ∀ i ∈ s.lastWindows, ∃ l ∈ s.links, l.index = i
  activePanes : ∀ w ∈ srv.windows, ∃ p ∈ w.panes, w.active = some p.id
  lastPanes : ∀ w ∈ srv.windows, w.lastPanes.Nodup ∧
    ∀ i ∈ w.lastPanes, i ∈ w.panes.map (·.id)
  modalPanes : ∀ w ∈ srv.windows, ∀ i, w.modal = some i → w.active = some i
  zOrder : ∀ w ∈ srv.windows, w.zIndex.Perm (w.panes.map (·.id))
  clientSessions : ∀ c ∈ srv.clients, ∀ id, c.session = some id →
    ∃ s ∈ srv.sessions, s.id = id
  idBounds : (∀ s ∈ srv.sessions, s.id ≤ uintMax.toNat) ∧
    (∀ w ∈ srv.windows, w.id ≤ uintMax.toNat) ∧
    ∀ wp ∈ ownedPanes srv, wp.2.id ≤ uintMax.toNat
  indexBounds : ∀ s ∈ srv.sessions, ∀ l ∈ s.links, l.index ≤ intMax.toNat
  attachedBounds : ∀ s ∈ srv.sessions, s.attached ≤ uintMax.toNat
  windowBounds : ∀ w ∈ srv.windows,
    w.sx ≤ uintMax.toNat ∧ w.sy ≤ uintMax.toNat ∧ w.paneBaseIndex ≤ 65535
  paneBounds : ∀ wp ∈ ownedPanes srv,
    wp.2.activePoint ≤ uintMax.toNat ∧ rectInRange wp.2.raw ∧ rectInRange wp.2.full
  cStrings :
    (∀ s ∈ srv.sessions, 0 ∉ s.name) ∧
    (∀ w ∈ srv.windows, 0 ∉ w.name) ∧
    (∀ wp ∈ ownedPanes srv, 0 ∉ wp.2.tty) ∧
    (∀ c ∈ srv.clients, 0 ∉ c.name ∧ 0 ∉ c.tty ∧ ∀ text, c.tmuxPane = some text → 0 ∉ text)

namespace Resolution

def clientAt (srv : Server) (client : Option Nat) : Option Client :=
  client.bind fun i => srv.clients[i]?

def newer (a b : Stamp) : Bool :=
  a.sec > b.sec || (a.sec == b.sec && a.usec > b.usec)

def sessionBetter (flags : Flags) (candidate best : Session) : Bool :=
  if flags.preferUnattached && ((candidate.attached == 0) != (best.attached == 0)) then
    candidate.attached == 0
  else newer candidate.activity best.activity

def sessionValid (srv : Server) (s : Session) : Bool :=
  (sessionById srv s.id).isSome &&
    ((currentLink s).bind fun l => windowById srv l.window).any (·.active.isSome)

def bestSession (srv : Server) (flags : Flags) (accept : Session → Bool) : Option Session :=
  srv.sessions.foldl (fun best s =>
    if accept s && sessionValid srv s && (best.all fun b => sessionBetter flags s b)
    then some s else best) none

def bestLinkTo (s : Session) (window : Nat) : Option Winlink :=
  match currentLink s with
  | some link => if link.window == window then some link else firstLinkTo s window
  | none => firstLinkTo s window

def bestSessionWithWindow (srv : Server) (flags : Flags) (window : Nat) : Option Session :=
  bestSession srv flags (fun s => sessionHas s window)

def bestClient (srv : Server) (s : Session) : Option Nat :=
  (srv.clients.zipIdx.foldl (fun best (c, i) =>
    if c.session.isSome && (s.attached == 0 || c.session == some s.id) &&
        (best.all fun (b, _) => newer c.activity b.activity)
    then some (c, i) else best) none).map (·.2)

def insidePane (srv : Server) (c : Client) : Option (Window × Pane) :=
  let ttyMatch := (ownedPanes srv).foldl (fun best wp =>
    if wp.2.hasPty && wp.2.tty == c.tty && (best.all fun b => wp.2.id < b.2.id)
    then some wp else best) none
  ttyMatch.orElse fun () => c.tmuxPane.bind (paneByIdText srv)

def fromWinlinkPane (s : Session) (l : Winlink) (pane : Option Nat) : FindState :=
  { session := some s.id, link := some ⟨s.id, l.index⟩,
    window := some l.window, pane, index := l.index }

def fromWinlink (srv : Server) (s : Session) (l : Winlink) : FindState :=
  { fromWinlinkPane s l ((windowById srv l.window).bind (·.active)) with index := -1 }

def fromSessionWindow (srv : Server) (s : Session) (w : Nat) : Option FindState := do
  let l ← bestLinkTo s w
  return fromWinlinkPane s l ((windowById srv w).bind (·.active))

def fromWindow (srv : Server) (w : Nat) (flags : Flags) : Option FindState := do
  let s ← bestSessionWithWindow srv flags w
  fromSessionWindow srv s w

def fromPane (srv : Server) (p : Nat) (flags : Flags) : Option FindState := do
  let (w, _) ← paneById srv p
  let state ← fromWindow srv w.id flags
  return { state with pane := some p }

def fromMouse : Option FindState := none

def stateFromCurrent (srv : Server) (sid : Nat) (index : Int) : Option FindState := do
  let s ← sessionById srv sid
  let i ← s.current
  let l ← linkAt s i
  let w ← windowById srv l.window
  return {
    session := some sid, link := some ⟨sid, i⟩
    window := some l.window, pane := w.active, index }

def fromSession (srv : Server) (sid : Nat) : Option FindState :=
  stateFromCurrent srv sid (-1)

def defaultSession (srv : Server) (flags : Flags) : Option (Nat × Int) := do
  let s ← bestSession srv flags (fun _ => true)
  let l ← currentLink s
  return (s.id, l.index)

def fromNothing (srv : Server) (flags : Flags) : Option FindState := do
  let (sid, index) ← defaultSession srv flags
  stateFromCurrent srv sid index

def clientDefault (srv : Server) (client : Option Nat) (flags : Flags) :
    Option (Nat × Int) :=
  match clientAt srv client with
  | none => defaultSession srv flags
  | some c =>
    match c.session with
    | some sid => some (sid, -1)
    | none =>
      let inside : Option (Nat × Int) := do
        let (w, _) ← insidePane srv c
        let s ← bestSessionWithWindow srv flags w.id
        let l ← bestLinkTo s w.id
        return (s.id, l.index)
      inside.orElse fun () => defaultSession srv flags

end Resolution

def fromClient (srv : Server) (client : Option Nat) (flags : Flags) : Option FindState := do
  let (sid, index) ← clientDefault srv client flags
  stateFromCurrent srv sid index

namespace Resolution

theorem fromClient_valid (srv : Server) (wf : WellFormed srv)
    (client : Option Nat) (flags : Flags) (state : FindState)
    (h : fromClient srv client flags = some state) : validState srv state = true := by
  cases hd : clientDefault srv client flags with
  | none => simp [fromClient, hd] at h
  | some pair =>
    obtain ⟨sid, index⟩ := pair
    simp [fromClient, hd] at h
    cases hs : sessionById srv sid with
    | none => simp [stateFromCurrent, hs] at h
    | some s =>
      cases hi : s.current with
      | none => simp [stateFromCurrent, hs, hi] at h
      | some i =>
        cases hl : linkAt s i with
        | none => simp [stateFromCurrent, hs, hi, hl] at h
        | some l =>
          cases hw : windowById srv l.window with
          | none => simp [stateFromCurrent, hs, hi, hl, hw] at h
          | some w =>
            have hwMem : w ∈ srv.windows := List.mem_of_find?_eq_some hw
            obtain ⟨p, hp, ha⟩ := wf.activePanes w hwMem
            have hm : windowHasPane w p.id = true :=
              List.any_eq_true.mpr ⟨p, hp, by simp⟩
            simp [stateFromCurrent, hs, hi, hl, hw] at h
            subst state
            simp [validState, ha, hs, hl, hw, hm]

def currentClient (srv : Server) (ctx : Context) : Option Nat :=
  match ctx.client, clientAt srv ctx.client with
  | some i, some c =>
    if c.session.isSome then some i
    else
      match insidePane srv c with
      | some (w, _) => (bestSessionWithWindow srv {} w.id).bind (bestClient srv)
      | none => (bestSession srv {} (fun _ => true)).bind (bestClient srv)
  | _, _ => (bestSession srv {} (fun _ => true)).bind (bestClient srv)

def clientMatches (target : Bytes) (c : Client) : Bool :=
  c.session.isSome &&
    (target == c.name ||
      (!c.tty.isEmpty &&
        (target == c.tty ||
          (hasPrefix c.tty (ascii "/dev/") && target == c.tty.drop 5))))

end Resolution

def findClient (srv : Server) (ctx : Context) (target : Option Bytes) : Option Nat :=
  match target with
  | none => currentClient srv ctx
  | some text =>
    let name := if text.getLast? == some 58 then text.dropLast else text
    (srv.clients.zipIdx.find? fun (c, _) => clientMatches name c).map (·.2)

end Tmuxspec.Find
