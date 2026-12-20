import Tmuxspec.Server.Types
import Tmuxspec.Find.LayoutBridge
import Tmuxspec.Find.Target
import Tmuxspec.Options.Tree

namespace Tmuxspec.Server

def sessionById (st : State) (id : Nat) : Option Session :=
  st.sessions.find? (·.id == id)

def sessionByName (st : State) (name : Bytes) : Option Session :=
  st.sessions.find? (·.name == name)

def windowById (st : State) (id : Nat) : Option Window :=
  st.windows.find? (·.id == id)

def paneIn (w : Window) (id : Nat) : Option Pane :=
  w.panes.find? (·.id == id)

def paneById (st : State) (id : Nat) : Option (Window × Pane) :=
  st.windows.findSome? fun w => (paneIn w id).map (w, ·)

def linkAt (s : Session) (index : Nat) : Option Winlink :=
  s.links.find? (·.index == index)

def sessionsLinking (st : State) (id : Nat) : List Session :=
  st.sessions.filter fun s => s.links.any (·.window == id)

def replaceSession (st : State) (s : Session) : State :=
  { st with sessions := st.sessions.map fun old => if old.id == s.id then s else old }

def replaceWindow (st : State) (w : Window) : State :=
  { st with windows := st.windows.map fun old => if old.id == w.id then w else old }

def insertOrdered (lt : α → α → Prop) [DecidableRel lt] (item : α) : List α → List α
  | [] => [item]
  | head :: tail =>
    if lt item head then item :: head :: tail else head :: insertOrdered lt item tail

def insertSession (st : State) (s : Session) : State :=
  let lt := fun a b : Session => List.Lex (· < ·) a.name b.name
  { st with sessions := insertOrdered lt s st.sessions }

def insertWindow (st : State) (w : Window) : State :=
  { st with windows := insertOrdered (fun a b : Window => a.id < b.id) w st.windows }

def removeSession (st : State) (id : Nat) : State :=
  { st with sessions := st.sessions.filter (·.id != id) }

def removeWindow (st : State) (id : Nat) : State :=
  { st with
    windows := st.windows.filter (·.id != id)
    displacedMark := st.displacedMark.filter fun m =>
      !(windowById st id).any fun w => (paneIn w m.pane).isSome }

def freshSession (st : State) : Nat × State :=
  (st.nextSession, { st with nextSession := st.nextSession + 1 })

def freshWindow (st : State) : Nat × State :=
  (st.nextWindow, { st with nextWindow := st.nextWindow + 1 })

def freshPane (st : State) : Nat × State :=
  (st.nextPane, { st with nextPane := st.nextPane + 1 })

def tick (st : State) : Nat × State :=
  (st.clock + 1, { st with clock := st.clock + 1 })

def freshActivePoint (st : State) : Nat × State :=
  (st.nextActivePoint, { st with nextActivePoint := st.nextActivePoint + 1 })

def paneWithProcess (g : Given) (id : Nat) : Pane :=
  { id, tty := g.paneTty id, pid := g.panePid id }

def initial (g : Given) (startup : Options.Startup) : State :=
  let options := Options.initial g.convert g.catalog startup
  { sessions := [], windows := [], clients := [], marked := none
    nextSession := 0, nextWindow := 0, nextPane := 0, nextActivePoint := 0, clock := 0
    options := { options with sessions := [], windows := [], panes := [] } }

def findWinlink (l : Winlink) : Find.Winlink := ⟨l.index, l.window⟩

def findSession (s : Session) : Find.Session :=
  { id := s.id, name := s.name, activity := ⟨s.activity, 0⟩, attached := s.attached
    links := s.links.map findWinlink
    current := some s.current, lastWindows := s.lastWindows }

def findClient (c : Client) : Find.Client :=
  ⟨c.name, c.tty, c.session, ⟨c.activity, 0⟩, c.tmuxPane⟩

def findWindow (g : Given) (st : State) (w : Window) : Find.Window :=
  let number := fun name =>
    (Options.options_get_number g.catalog st.options (.window w.id) (Parse.bytes name)).toOption.getD 0
  let status : Find.Border :=
    match number "pane-border-status" with
    | 1 => .top
    | 2 => .bottom
    | _ => .off
  let geometry := Find.windowOf w.layout.root
    { id := w.id, name := w.name, active := some w.focus.active, lastPanes := w.focus.last
      paneBaseIndex := (number "pane-base-index").toNat }
  let panes := w.panes.map fun p =>
    let pane := (Find.Geometry.paneById geometry p.id).getD default
    let rect := pane.full
    let rect :=
      if status == .top && rect.y == 0 then
        { rect with y := rect.y + 1, sy := if 1 < rect.sy then rect.sy - 1 else rect.sy }
      else if status == .bottom && rect.y + (rect.sy : Int) == (geometry.sy : Int) then
        { rect with sy := if 1 < rect.sy then rect.sy - 1 else rect.sy }
      else rect
    { pane with
        id := p.id
        tty := p.tty
        hasPty := (p.pid != 0) && !p.dead
        activePoint := p.activePoint
        raw := rect
        full := rect }
  { geometry with panes, status }

def winlinkBirth (s : Session) (index : Nat) : Nat ⊕ Nat :=
  (s.linkBirths.lookup index).getD (.inl index)

def saveDisplacedLink (st : State) (origin : Nat) (ref : Find.LinkRef) (window pane : Nat) :
    Option DisplacedMark := do
  let session ← sessionById st ref.session
  let link ← linkAt session ref.index
  return ⟨origin, session.id, session.linkGeneration, winlinkBirth session link.index, window, pane⟩

def saveDisplacedMark (st : State) (mark : Mark) : Option DisplacedMark := do
  let session ← sessionById st mark.session
  let link ← linkAt session mark.index
  return ⟨mark.session, session.id, session.linkGeneration, winlinkBirth session link.index,
    link.window, mark.pane⟩

def displacedLink (session : Session) (mark : DisplacedMark) : Option Winlink := do
  if session.id != mark.linkSession || session.linkGeneration != mark.generation then none
  else session.links.find? fun link => winlinkBirth session link.index == mark.link

def findDisplacedMark (st : State) : Option Mark := do
  let mark ← st.displacedMark
  let session ← sessionById st mark.session
  let link ← displacedLink session mark
  if link.window != mark.window then none
  else
    let window ← windowById st mark.window
    let _ ← paneIn window mark.pane
    return ⟨session.id, link.index, mark.pane⟩

def findMark (st : State) : Option Find.FindState := do
  let mark ← st.marked.orElse fun () => findDisplacedMark st
  let s ← sessionById st mark.session
  let l ← linkAt s mark.index
  let w ← windowById st l.window
  let _ ← paneIn w mark.pane
  return { session := some s.id
           link := some ⟨s.id, l.index⟩
           window := some w.id
           pane := some mark.pane }

def toFind (g : Given) (st : State) : Find.Server :=
  ⟨st.sessions.map findSession, st.windows.map (findWindow g st), st.clients.map findClient,
    (findMark st).getD {}⟩

def resolveTarget (g : Given) (st : State) (invocation : Invocation) (target : Option Bytes)
    (type : Find.FindType) (flags : Find.Flags) : Find.Outcome :=
  Find.resolve g.find (toFind g st) ⟨invocation.client, invocation.current⟩ target type flags

def targetOf (target : Find.FindState) : Options.Target :=
  ⟨target.session, target.window, target.pane⟩

structure Session.Valid (s : Session) : Prop where
  linkOrder : s.links.Pairwise (fun a b => a.index < b.index)
  currentLink : ∃ l ∈ s.links, l.index = s.current
  lastWindows : s.lastWindows.Nodup ∧ ∀ i ∈ s.lastWindows, ∃ l ∈ s.links, l.index = i

structure Window.Valid (w : Window) : Prop where
  layoutHasPane : w.layout.root.paneIds ≠ []
  paneOrder : w.panes.map Pane.id = w.layout.paneIds
  paneCells : w.layout.paneIds.Perm w.layout.root.paneIds
  activePane : w.focus.active ∈ w.panes.map Pane.id
  lastPanes : w.focus.last.Nodup ∧
    ∀ id ∈ w.focus.last, id ∈ w.panes.map Pane.id

def paneOwners (windows : List Window) : List (Nat × Nat) :=
  windows.flatMap fun w => w.panes.map fun p => (p.id, w.id)

def LinkExists (sessions : List Session) (window : Nat) : Prop :=
  ∃ s ∈ sessions, ∃ l ∈ s.links, l.window = window

def MarkValid (sessions : List Session) (windows : List Window) (m : Mark) : Prop :=
  ∃ s ∈ sessions, ∃ l ∈ s.links, ∃ w ∈ windows,
    s.id = m.session ∧ l.index = m.index ∧ w.id = l.window ∧ m.pane ∈ w.panes.map Pane.id

structure OptionsMatch (st : State) : Prop where
  sessions : (st.options.sessions.map Prod.fst).Perm (st.sessions.map Session.id)
  windows : (st.options.windows.map Prod.fst).Perm (st.windows.map Window.id)
  panes : (st.options.panes.map fun p => (p.id, p.window)).Perm (paneOwners st.windows)

structure RegistryWF (st : State) : Prop where
  sessionIds : (st.sessions.map Session.id).Nodup
  windowIds : (st.windows.map Window.id).Nodup
  paneIds : ((paneOwners st.windows).map Prod.fst).Nodup
  sessionOrder : st.sessions.Pairwise (fun a b => List.Lex (· < ·) a.name b.name)
  windowOrder : st.windows.Pairwise (fun a b => a.id < b.id)
  sessionBound : ∀ s ∈ st.sessions, s.id < st.nextSession
  windowBound : ∀ w ∈ st.windows, w.id < st.nextWindow
  paneBound : ∀ id ∈ (paneOwners st.windows).map Prod.fst, id < st.nextPane
  sessionsValid : ∀ s ∈ st.sessions, s.Valid
  windowsValid : ∀ w ∈ st.windows, w.Valid

structure ReferencesMatch (st : State) : Prop where
  linkWindows : ∀ s ∈ st.sessions, ∀ l ∈ s.links, ∃ w ∈ st.windows, w.id = l.window
  windowLinks : ∀ w ∈ st.windows, LinkExists st.sessions w.id
  clientSessions : ∀ c ∈ st.clients, ∀ id, c.session = some id → ∃ s ∈ st.sessions, s.id = id
  markedPane : ∀ m, st.marked = some m → MarkValid st.sessions st.windows m

structure WellFormed (st : State) : Prop extends RegistryWF st, ReferencesMatch st where
  optionsMatch : OptionsMatch st

end Tmuxspec.Server
