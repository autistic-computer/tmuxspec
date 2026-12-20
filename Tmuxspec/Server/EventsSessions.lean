import Tmuxspec.Server.EventsRender
import Tmuxspec.Server.EventsWinlinks
import Tmuxspec.Server.Clients
import Tmuxspec.Server.Sessions
import Tmuxspec.Server.SessionsGroups
import Tmuxspec.Server.Panes

namespace Tmuxspec.Server.Events

open Parse (bytes)
open Sessions (has flag)

def resolve (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (key : Char) (type : Find.FindType) (flags : Find.Flags := {}) : Option Find.FindState :=
  (Sessions.resolve g st inv (flag cmd key) type flags).toOption

def selected (st : State) (s : Session) (index : Nat) : State × List Occurrence :=
  if s.current == index then (st, []) else
  match linkAt s index with
  | none => (st, [])
  | some link =>
    let (next, _, _) := Sessions.select st s index
    (next, [(next, .sessionWindowChanged s.id link (linkAt s s.current))])

def released (st : State) (window : Nat) (pin : Option Nat := none) : State × List Occurrence :=
  let (next, names) := Sessions.releaseWindow st window pin
  (next, if names.isEmpty then [] else [(st, .windowClosed window)])

def unlink (st : State) (s : Session) (link : Winlink) (pin : Option Nat := none) :
    State × List Occurrence :=
  let next := Sessions.clearLinkMark (replaceSession st (Sessions.eraseLink s link.index)) s.id link.index
  let (next, closed) := released next link.window pin
  (next, (st, .windowUnlinked s.id link) :: closed)

def destroy (st : State) (s : Session) (pin : Option Nat := none)
    (dispose : Option Given := none) : Option (State × List Occurrence) := do
  if dispose.isNone && Sessions.dispositionNeeded st s then none else
  let st := dispose.elim st (fun g => (Clients.disposeSessionClients g st s.id).1)
  let links := Sessions.sessionLinkOrder s
  let gone := { removeSession st s.id with marked := st.marked.filter (·.session != s.id) }
  return (links.zipIdx.foldl (fun (state, events) (link, i) =>
    let preserve := if (links.drop (i + 1)).any (·.window == link.window)
      then some link.window else pin
    let (next, closed) := released state link.window preserve
    (next, events ++ [(state, .windowUnlinked s.id link)] ++ closed))
    (gone, [(gone, .sessionClosed s.id)]))

structure GroupMembership where
  added : Bool
  session : Nat
  sessionName : Bytes
  group : Bytes
  size : Nat
deriving DecidableEq, Repr

abbrev TraceEntry := Occurrence ⊕ (State × GroupMembership)

def traceOccurrences (entries : List TraceEntry) : List Occurrence :=
  entries.map fun
    | .inl occ => occ
    | .inr (snap, m) =>
      (snap, if m.added then .sessionAddedToGroup m.session m.group m.size
        else .sessionRemovedFromGroup m.session m.group m.size)

def selectSlotTrace (st : State) (s : Session) (index : Nat) : State × List TraceEntry :=
  match linkAt s index with
  | some link =>
    if index == s.current then (st, []) else
      let (next, _, _) := Sessions.select st s index
      let next := Groups.clearAlertsOn next link.window
      (next, [.inl (next, .sessionWindowChanged s.id link (linkAt s s.current))])
  | none => (st, [])

def drainLinksTrace (st : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat) :
    List Winlink → State × List TraceEntry
  | [] => (st, [])
  | link :: rest =>
    let removed := if kept.any (·.window == link.window) then [] else [.inl (st, .windowUnlinked sid link)]
    let linkPin := if rest.any (·.window == link.window) then some link.window else pin
    let (next, closed) := released st link.window linkPin
    let (final, emitted) := drainLinksTrace next sid kept pin rest
    (final, removed ++ closed.map Sum.inl ++ emitted)

def rebuildPeerTrace (st : State) (source recipient : Session) (pin : Option Nat) :
    State × List TraceEntry :=
  match source.links.head? with
  | none => (st, [])
  | some first =>
    let init : Session := { recipient with links := [] }
    let (_, linked) := source.links.foldl (fun (acc, evs) link =>
      let updated := Sessions.insertLink acc link
      let snap := replaceSession st updated
      (updated, evs ++ [.inl (snap, .windowLinked recipient.id link)])) (init, [])
    let ready := Groups.bindReplica st source recipient first
    let (after, drained) := drainLinksTrace ready recipient.id source.links pin
      (Sessions.sessionLinkOrder recipient)
    (after, linked ++ drained)

def syncOneTrace (st : State) (src dst : Nat) (pin : Option Nat := none) : State × List TraceEntry :=
  if src == dst then (st, []) else
    match sessionById st src, sessionById st dst with
    | some source, some recipient =>
      if source.links.isEmpty then (st, []) else
        let prepared := (Groups.chooseOldCurrent source recipient).elim (st, []) (selectSlotTrace st recipient)
        match sessionById prepared.1 src, sessionById prepared.1 dst with
        | some source, some recipient =>
          let rebuilt := rebuildPeerTrace prepared.1 source recipient pin
          (rebuilt.1, prepared.2 ++ rebuilt.2)
        | _, _ => prepared
    | _, _ => (st, [])

def syncFromTrace (st : State) (sid : Nat) (pin : Option Nat := none) : State × List TraceEntry :=
  match sessionById st sid with
  | none => (st, [])
  | some s =>
    (Groups.peers st s).foldl (fun (state, events) peer =>
      let (state, emitted) := syncOneTrace state sid peer.id pin
      (state, events ++ emitted)) (st, [])

def syncToTrace (st : State) (sid : Nat) : State × List TraceEntry :=
  match sessionById st sid with
  | none => (st, [])
  | some s =>
    match (Groups.peers st s).find? (·.id != sid) with
    | none => (st, [])
    | some source => syncOneTrace st source.id sid

def appendMemberTrace (st : State) (sid : Nat) (name : Bytes) : State × List TraceEntry :=
  match sessionById st sid with
  | none => (st, [])
  | some s =>
    if s.group.isSome then (st, []) else
      let (next, _) := Groups.appendMember st s name
      let size := (Groups.members next name).length
      (next, [.inr (next, ⟨true, s.id, s.name, name, size⟩)])

structure Sweep (α : Type) where
  doomed : State → Session → Bool
  dispose : State → Nat → Client → Option Client
  moved : State → Nat → Nat → List α
  marker : List α
  close : State → Session → State × List α

def leaveSession (c : Client) : Client :=
  { c with session := none, lastSession := none }

def turnState (st : State) (i : Nat) (c : Client) (next : Option Client) : State :=
  match next.bind Client.session with
  | some id =>
    if (sessionById st id).isSome then
      Clients.touchDispositionSession
        (Clients.recount { st with clients := st.clients.set i (next.getD c) }) id
    else { st with clients := st.clients.set i (leaveSession c) }
  | none => { st with clients := st.clients.set i (leaveSession c) }

def exitAt (st : State) (i : Nat) : State :=
  match st.clients[i]? with
  | some c => { st with clients := st.clients.set i (Clients.sessionExit c) }
  | none => st

def turnExit (st : State) (i : Nat) (next : Option Client) (after : State) : State :=
  match next.bind Client.session with
  | some id => if (sessionById st id).isSome then after else exitAt after i
  | none => exitAt after i

def turnEvents {α : Type} (rules : Sweep α) (st after : State) (i : Nat)
    (next : Option Client) : List α :=
  match next.bind Client.session with
  | some id => if (sessionById st id).isSome then rules.moved after i id else rules.marker
  | none => []

def closeSwept {α : Type} (rules : Sweep α) (st : State) (id : Nat) : State × List α :=
  match sessionById st id with
  | none => (st, [])
  | some live => if Sessions.dispositionNeeded st live then (st, rules.marker) else rules.close st live

def sweepNested {α : Type} (free : List Nat) (frame : Nat) (inner : Nat → State → State × List α)
    (reenter : State → State × List α) (id : Nat) (st : State) : State × List α :=
  if free.contains id then inner id st
  else if id == frame then reenter st
  else (Clients.recount st, [])

def sweepTurns {α : Type} (rules : Sweep α) (free : List Nat) (frame : Nat)
    (inner : Nat → State → State × List α) (reenter : State → State × List α) :
    List Nat → State → State × List α
  | [], st => (st, [])
  | id :: rest, st =>
    match sessionById st id with
    | none => sweepTurns rules free frame inner reenter rest st
    | some s =>
      if rules.doomed st s then
        let (st, nested) := sweepNested free frame inner reenter id st
        let (st, closed) := closeSwept rules st id
        let (st, later) := sweepTurns rules free frame inner reenter rest st
        (st, nested ++ closed ++ later)
      else sweepTurns rules free frame inner reenter rest st

def reenterWith {α : Type} (rules : Sweep α) (sid : Nat)
    (run : (Client → Option Client) → State → State × List α) (st : State) : State × List α :=
  let (after, events) := run (rules.dispose st sid) st
  (Clients.recount after, events)

def frameTurns {α : Type} (rules : Sweep α) (free : List Nat) (sid : Nat)
    (inner : Nat → State → State × List α) :
    List Nat → (Client → Option Client) → State → State × List α
  | [], _, st => (st, [])
  | i :: rest, edit, st =>
    match st.clients[i]? with
    | some c =>
      if c.session == some sid then
        let next := turnState st i c (edit c)
        let (swept, nested) := sweepTurns rules free sid inner
          (reenterWith rules sid (frameTurns rules free sid inner rest)) (next.sessions.map Session.id) next
        let (after, later) := frameTurns rules free sid inner rest edit (turnExit st i (edit c) swept)
        (after, turnEvents rules st next i (edit c) ++ nested ++ later)
      else frameTurns rules free sid inner rest edit st
    | none => frameTurns rules free sid inner rest edit st

def clearLastSession (st : State) (sid : Nat) : State :=
  { st with clients := st.clients.map fun c =>
    { c with lastSession := c.lastSession.filter (· != sid) } }

def visitFrame {α : Type} (rules : Sweep α) (inner : Nat → State → State × List α)
    (free : List Nat) (sid : Nat) (st : State) : State × List α :=
  let (after, events) := frameTurns rules free sid inner (List.range st.clients.length)
    (rules.dispose st sid) (clearLastSession st sid)
  (Clients.recount after, events)

def visitAt {α : Type} (rules : Sweep α) : Nat → List Nat → Nat → State → State × List α
  | 0, _, sid, st => visitFrame rules (fun _ st => (st, [])) [] sid st
  | depth + 1, free, sid, st =>
    visitFrame rules (fun id st => visitAt rules depth (free.erase id) id st) free sid st

def visitFree (st : State) (sid : Nat) : List Nat :=
  (st.sessions.map Session.id).filter (· != sid)

def visitSession {α : Type} (rules : Sweep α) (st : State) (sid : Nat) : State × List α :=
  visitAt rules (visitFree st sid).length (visitFree st sid) sid st

def walkSkipped (doomed : State → Session → Bool) (before after : State) (id : Nat) : Bool :=
  let ids := before.sessions.map Session.id
  ((ids.zip ids.tail).drop 1).any fun (closed, next) =>
    closed == id && (sessionById after next).any (doomed after)

def groupsSweep (g : Given) (pin : Option Nat) : Sweep Groups.Event :=
  { doomed := Clients.destroysUnattached g
    dispose := Clients.sessionDisposer g
    moved := fun _ _ _ => [.hook "client-session-changed"]
    marker := [.hook Groups.reentrySweepFailure]
    close := fun st s =>
      let closed := Groups.destroyMember st s pin
      (closed.1, closed.2 ++ if walkSkipped (Clients.destroysUnattached g) st closed.1 s.id then
        [.hook Clients.walkSkipFailure] else []) }

def strandClients (st : State) (sid : Nat) : State :=
  { st with clients := st.clients.map fun c =>
    if c.session == some sid then Clients.sessionExit c else c }

def retireClients (deferExit : Bool) (before after : List Client) : List Client :=
  if deferExit then after
  else (before.zip after).filterMap fun (old, new) =>
    if old.session.isSome && new.session.isNone then none else some new

def windowDispositionSwept (g : Given) (deferExit : Bool) (st : State) (sid : Nat)
    (pin : Option Nat) : State × List Groups.Event :=
  let (visited, events) := visitSession (groupsSweep g pin) st sid
  let stranded := strandClients visited sid
  ({ stranded with clients := retireClients deferExit st.clients stranded.clients },
    events ++ if visited.clients.any (·.session == some sid) then
      [.hook Groups.reentrySweepFailure] else [])

def destroyMemberTrace (st : State) (s : Session) (pin : Option Nat := none)
    (dispose : Option Given := none) : Option (State × List TraceEntry) := do
  if dispose.isNone && Sessions.dispositionNeeded st s then none else
  let st := dispose.elim st (fun g => (Clients.disposeSessionClients g st s.id).1)
  let gone := Groups.invalidateLinks (removeSession st s.id) s.id
  let gone := { gone with options := Options.options_free gone.options (.session s.id) }
  let membership : List TraceEntry := s.group.toList.map fun name =>
    .inr (gone, ⟨false, s.id, s.name, name, (Groups.members st name).length⟩)
  let (after, events) := drainLinksTrace gone s.id [] pin (Sessions.sessionLinkOrder s)
  return (after, [.inl (gone, .sessionClosed s.id)] ++ membership ++ events)

def unattachedCloseOccurrences (g : Given) (visits : List (State × Session)) : List Occurrence :=
  visits.flatMap fun (st, session) =>
    let disposed := (Clients.disposeSessionClients g st session.id).1
    let moves : List Occurrence := st.clients.filterMap fun old => do
      if old.session != some session.id then none else
      let (client, i) ← disposed.clients.zipIdx.find? fun (c, _) =>
        c.created == old.created && c.name == old.name
      let sid ← client.session
      return (disposed, .clientSessionChanged i sid none)
    let notices := (destroyMemberTrace st session (dispose := some g)).elim []
      (traceOccurrences ∘ Prod.snd)
    moves ++ notices

def hideExiting (st : State) : State :=
  { st with clients := st.clients.map fun c =>
    if Clients.pendingSessionExit c then { c with control := false } else c }

def hideEntry : TraceEntry → TraceEntry
  | .inl (snap, event) => .inl (hideExiting snap, event)
  | .inr (snap, member) => .inr (hideExiting snap, member)

def traceSweep (g : Given) (pin : Option Nat) : Sweep TraceEntry :=
  { doomed := Clients.destroysUnattached g
    dispose := Clients.sessionDisposer g
    moved := fun st i id => [.inl (st, .clientSessionChanged i id none)]
    marker := []
    close := fun st s =>
      (destroyMemberTrace st s pin).getD ((Groups.destroyMember st s pin).1, []) }

def dispositionMemberTrace (g : Given) (st : State) (s : Session) (pin : Option Nat) :
    Option (State × List TraceEntry) :=
  let (visited, before) := visitSession (traceSweep g pin) st s.id
  let stranded := strandClients visited s.id
  let state := Clients.finishDisposition
    { stranded with clients := retireClients false st.clients stranded.clients }
  match sessionById state s.id with
  | none => some (state, before.map hideEntry)
  | some live => (destroyMemberTrace state live pin).map fun (state, emitted) =>
    (state, (before ++ emitted).map hideEntry)

def disposeMemberTrace (st : State) (s : Session) (pin : Option Nat) (dispose : Option Given) :
    Option (State × List TraceEntry) :=
  dispose.elim (destroyMemberTrace st s pin) (fun g => dispositionMemberTrace g st s pin)

def destroyGroupTrace (st : State) (s : Session) (pin : Option Nat := none)
    (dispose : Option Given := none) : Option (State × List TraceEntry) :=
  (Groups.peers st s).foldlM (fun (state, events) victim => do
    let some live := sessionById state victim.id | return (state, events)
    let (state, emitted) ← disposeMemberTrace state live pin dispose
    return (state, events ++ emitted)) (st, [])

def detachGroupedTrace (st : State) (s : Session) (link : Winlink) (pin : Option Nat := none)
    (dispose : Option Given := none) : Option (State × List TraceEntry) := do
  if s.links.length == 1 then destroyGroupTrace st s pin dispose else
  let fallback := ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true)
    |>.filter (· != link.index)
  let (st, selection) := if s.current == link.index then
    fallback.elim (st, []) (selectSlotTrace st s)
    else (st, [])
  let s ← sessionById st s.id
  let (st, removed) := unlink st s link pin
  let st := Groups.eraseSlotAlerts st s.id link.index
  let (st, synced) := syncFromTrace st s.id pin
  return (st, selection ++ removed.map Sum.inl ++ synced)

def killHostedTrace (wid sid : Nat) (pin : Option Nat) (dispose : Option Given := none) :
    Nat → State → Option (State × List TraceEntry)
  | 0, st => some (st, [])
  | fuel + 1, st => do
    let some s := sessionById st sid | return (st, [])
    let some link := s.links.find? (·.window == wid) | return (st, [])
    let (st, events) ← detachGroupedTrace st s link pin dispose
    let (st, later) ← killHostedTrace wid sid pin dispose fuel st
    return (st, events ++ later)

def killWindowGroupedTrace (g : Given) (st : State) (wid : Nat) (rekey : Bool) :
    Option (State × List TraceEntry) := do
  let (st, events) ← st.sessions.foldlM (fun (state, events) candidate => do
    let some s := sessionById state candidate.id | return (state, events)
    if !s.links.any (·.window == wid) then return (state, events)
    let (state, removed) ← killHostedTrace wid s.id (some wid) (some g) s.links.length state
    let state := if rekey then Groups.renumberGroup g state s.id else state
    return (state, events ++ removed)) (st, [])
  let (st, closed) := released st wid
  return (st, events ++ closed.map Sum.inl)

def detach (st : State) (s : Session) (link : Winlink) (pin : Option Nat := none)
    (dispose : Option Given := none) : Option (State × List Occurrence) := do
  if s.links.length == 1 then
    dispose.elim (destroy st s pin) fun g =>
      (dispositionMemberTrace g st s pin).map fun (state, events) => (state, traceOccurrences events)
  else
  if s.group.isSome then none else
  let fallback := ((Sessions.lastIndex s).orElse fun () => Sessions.nextIndex s true)
    |>.filter (· != link.index)
  let (st, selection) := if s.current == link.index then
    fallback.elim (st, []) (selected st s)
    else (st, [])
  let s ← sessionById st s.id
  let (st, removed) := unlink st s link pin
  return (st, selection ++ removed)

def killWindowTrace (g : Given) (st : State) (window : Nat) (renumber : Bool) :
    Option (State × List Occurrence) := do
  if st.sessions.any (·.group.isSome) then
    let (next, entries) ← killWindowGroupedTrace g st window renumber
    return (next, traceOccurrences entries)
  let hosts := sessionsLinking st window
  let (st, events) ← hosts.foldlM (fun (st, events) s => do
    let (st, events) ← (s.links.filter (·.window == window)).foldlM (fun (st, events) link => do
      let some s := sessionById st s.id | return (st, events)
      let (next, removed) ← detach st s link (some window) (some g)
      return (next, events ++ removed)) (st, events)
    return (if renumber then Sessions.renumberIf g st s.id else st, events)) (st, [])
  let (st, closed) := released st window
  return (st, events ++ closed)

def currentChanges (before after : State) : List Occurrence :=
  after.sessions.filterMap fun s => do
    let old ← sessionById before s.id
    if old.current == s.current then none else
    let link ← linkAt s s.current
    return (after, .sessionWindowChanged s.id link (linkAt old old.current))

def newPaneEvent (st : State) (s : Session) (link : Winlink) (pane : Pane)
    (command : Parse.Cmd) (fallbackCommand : Bytes) : Occurrence :=
  let target := { Sessions.fromLink st s link with pane := some pane.id }
  (st, .paneCreated target (if pane.startCommand.isEmpty then fallbackCommand else pane.startCommand)
    pane.startPath (has command 'E' || Sessions.positionals command == [[]]) false)

def initialPaneEvents (g : Given) (st : State) (s : Session) (link : Winlink)
    (w : Window) (pane : Pane) (cmd : Parse.Cmd) : List Occurrence :=
  let unborn := { pane with activePoint := 0 }
  let before := { w with name := [], panes := [unborn], tiledZOrder := none, tiledOrderValid := by simp, focus := ⟨st.nextPane, []⟩ }
  let snapshot := replaceWindow st before
  let size := (w.layout.root.sx, w.layout.root.sy)
  let resize := ((findWindow g snapshot before).panes.head?).elim [] fun p =>
    let fixed := (p.raw.sx, p.raw.sy)
    if size == fixed then [] else [(snapshot, Event.paneResized w.id pane.id size fixed)]
  resize ++ [newPaneEvent snapshot s link unborn cmd (Sessions.defaultShell g st s)]

def newSessionTrace (g : Given) (before after : State) (cmd : Parse.Cmd) :
    Option (List Occurrence) := do
  let s ← after.sessions.find? fun s => (sessionById before s.id).isNone
  let link ← linkAt s s.current
  let w ← windowById after link.window
  let pane ← w.panes.head?
  return initialPaneEvents g after s link w pane cmd ++
    [(after, .windowCreated w.id), (after, .windowLinked s.id link), (after, .sessionCreated s.id)]

def existingSessionAttachTrace (before : State) (inv : Invocation) (step : Step) :
    List Occurrence :=
  let attached : Option Occurrence := do
    let old ← inv.client.bind (before.clients[·]?)
    let (client, index) ← step.state.clients.zipIdx.find? fun (c, _) =>
      c.created == old.created && c.name == old.name
    let sid ← client.session
    return (step.state, .clientSessionChanged index sid old.session)
  attached.toList ++ before.clients.filterMap fun c =>
    if c.session.isSome && !step.state.clients.any (fun row =>
        row.created == c.created && row.name == c.name) then
      some (before, .clientDetached c.name)
    else none

def newWindowTrace (g : Given) (before : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List Occurrence) := do
  let target ← resolve g before inv cmd 't' .window { windowIndex := true }
  let s ← target.session >>= sessionById before
  let name ← (Sessions.useName g before inv (Sessions.fromCurrent before s) (flag cmd 'n') "window").toOption
  let index := Sessions.targetIndex target
  let (existing, scanned) ← (Sessions.existingWindow g before inv cmd s index name).toOption
  if let some link := existing then
    return if has cmd 'd' then [] else (selected before s link.index).2
  let anchor := if scanned then none else target.link.bind (fun l => linkAt s l.index)
  let (before, s, index) := if has cmd 'a' || has cmd 'b' then
    match Sessions.shuffle before s anchor (has cmd 'b') with
    | some (st, s, index, _) => (st, s, some index)
    | none => (before, s, index)
    else (before, s, index)
  let index ← index.orElse fun () => Sessions.vacancy s (Sessions.baseIndex g before s) true
  let victim := linkAt s index
  let (spawning, removed) := victim.elim (before, []) (fun link => unlink before s link)
  if step.status == .error then
    if victim.any (fun old => old.index == s.current) then none else
    let host ← sessionById spawning s.id
    let window := before.nextWindow
    let pane := before.nextPane
    let request : Sessions.SpawnRequest := { name, argv := Sessions.positionals cmd }
    let w := Sessions.makeWindow g spawning host request window pane 0
    let w := { w with name := [], focus := ⟨pane + 1, []⟩ }
    let host := Sessions.insertLink host ⟨index, window⟩
    let failure := Sessions.publishWindow
      { spawning with nextWindow := step.state.nextWindow, nextPane := step.state.nextPane } host w pane false
    let closing := replaceWindow (replaceSession failure (Sessions.eraseLink host index)) { w with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
    return removed ++ [(failure, .windowLayoutChanged window false), (closing, .windowClosed window)]
  let after := step.state
  let s' ← sessionById after s.id
  let link ← linkAt s' index
  let w ← windowById after link.window
  let pane ← w.panes.head?
  let direct := s.links.isEmpty || ((linkAt s index).isSome && s.current == index)
  let prior := { s' with current := if direct then index else s.current, lastWindows := s.lastWindows }
  let beforeActive := replaceWindow (replaceSession after prior) { w with panes := [pane], tiledZOrder := none, tiledOrderValid := by simp }
  let selection := if has cmd 'd' then [] else (selected beforeActive prior index).2
  return removed ++ initialPaneEvents g beforeActive prior link w pane cmd ++ selection ++
    [(after, .windowCreated w.id), (after, .windowLinked s'.id link)]

def relocateTrace (g : Given) (before : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) : Option (List Occurrence) := do
  if move && has cmd 'r' then return []
  let source ← resolve g before inv cmd 's' .window
  let target ← resolve g before inv cmd 't' .window { windowIndex := true }
  let src ← source.session >>= sessionById before
  let dst ← target.session >>= sessionById before
  let link ← source.link >>= fun l => linkAt src l.index
  let (st, dst, index, link) ← if has cmd 'a' || has cmd 'b' then do
    let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    let (st, shifted, index, rekey) ← Sessions.shuffle before dst anchor (has cmd 'b')
    pure (st, shifted, some index, if src.id == dst.id then { link with index := rekey link.index } else link)
    else some (before, dst, Sessions.targetIndex target, link)
  let idx ← index.orElse fun () => Sessions.vacancy dst (Sessions.baseIndex g st dst) true
  let victim := linkAt dst idx
  let (st, removed) := victim.elim (st, []) (fun link => unlink st dst link)
  let dst ← sessionById st dst.id
  let newLink : Winlink := ⟨idx, link.window⟩
  let dst := Sessions.insertLink dst newLink
  let st := replaceSession st dst
  let (st, selection) := if victim.isSome && dst.current == idx then
    (st, [(st, .sessionWindowChanged dst.id newLink none)])
    else if has cmd 'd' then (st, []) else selected st dst idx
  let events := removed ++ [(replaceSession st dst, .windowLinked dst.id newLink)] ++ selection
  if !move then return events
  let src ← sessionById st src.id
  let (_, unlinked) ← detach st src link (dispose := some g)
  return events ++ unlinked

def newGroupedSessionTrace (g : Given) (before after : State) (inv : Invocation)
    (cmd : Parse.Cmd) (targetArg : Bytes) : Option (List TraceEntry) := do
  let target ← (Sessions.resolve g before inv (some targetArg) .session { canFail := true }).toOption
  let group ← (Sessions.newSessionGroupTarget before targetArg target).toOption
  let s ← after.sessions.find? fun s => (sessionById before s.id).isNone
  let (sessionPath, panePath) ← (Sessions.sessionDirectories g before inv cmd
    (target.session.bind (sessionById before))).toOption
  let environment := Sessions.newSessionEnvironment g before inv cmd
  let size ← (Sessions.sessionDimensions g before cmd inv).toOption
  let (st0, session) := Sessions.allocateSession before s.id s.name size sessionPath environment
  let (st1, s1, created, _) ← (Sessions.spawnWindow g st0 session
    (Sessions.initialWindowRequest before inv panePath)).toOption
  let w ← windowById st1 created.window
  let pane ← w.panes.head?
  let spawnEvs : List TraceEntry :=
    (initialPaneEvents g st1 s1 created w pane cmd ++
      [(st1, Event.windowCreated w.id), (st1, Event.windowLinked s1.id created)]).map Sum.inl
  let (st2, first) := group.initialMember.elim (st1, []) fun member =>
    appendMemberTrace st1 member group.name
  let (st3, second) := appendMemberTrace st2 s.id group.name
  let (st4, synced) := syncToTrace st3 s.id
  let (st5, sel) := ((sessionById st4 s.id).bind fun live =>
    live.links.head?.map fun l => selectSlotTrace st4 live l.index).getD (st4, [])
  return spawnEvs ++ first ++ second ++ synced ++ sel ++ [.inl (st5, .sessionCreated s.id)]

def newGroupedWindowTrace (g : Given) (before : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List TraceEntry) := do
  let target ← resolve g before inv cmd 't' .window { windowIndex := true }
  let s ← target.session >>= sessionById before
  let name ← (Sessions.useName g before inv (Sessions.sessionScope s) (flag cmd 'n') "window").toOption
  let (existing, scanned) ← (Sessions.existingWindow g before inv cmd s (Sessions.targetIndex target) name).toOption
  if let some link := existing then
    return if has cmd 'd' then [] else (selectSlotTrace before s link.index).2
  let path ← (Sessions.expandDirectory g before inv (Sessions.sessionScope s) (flag cmd 'c')).toOption
  let (prepared, old, rq) := Sessions.prepareGroupedSpawn g before inv cmd s target name scanned path
  let index ← rq.index.orElse fun () => Sessions.vacancy old (Sessions.baseIndex g prepared old) true
  let victim := linkAt old index
  let (spawning, removed) := victim.elim (prepared, []) (fun link => unlink prepared old link)
  if step.status == .error then
    if victim.any (fun oldLink => oldLink.index == old.current) then none else
    let host ← sessionById spawning old.id
    let window := prepared.nextWindow
    let pane := prepared.nextPane
    let w := Sessions.makeWindow g spawning host rq window pane 0
    let w := { w with name := [], focus := ⟨pane + 1, []⟩ }
    let host := Sessions.insertLink host ⟨index, window⟩
    let failure := Sessions.publishWindow
      { spawning with nextWindow := step.state.nextWindow, nextPane := step.state.nextPane } host w pane false
    let closing := replaceWindow (replaceSession failure (Sessions.eraseLink host index)) { w with panes := [], tiledZOrder := none, tiledOrderValid := by simp }
    return (removed ++ [(failure, Event.windowLayoutChanged window false), (closing, Event.windowClosed window)]).map Sum.inl
  let (preSync, s', link, _) ← (Sessions.spawnWindow g prepared old rq).toOption
  let w ← windowById preSync link.window
  let pane ← w.panes.head?
  let direct := old.links.isEmpty || ((linkAt old index).isSome && old.current == index)
  let prior := { s' with current := if direct then index else old.current, lastWindows := old.lastWindows }
  let beforeActive := replaceWindow (replaceSession preSync prior) { w with panes := [pane], tiledZOrder := none, tiledOrderValid := by simp }
  let selection := if has cmd 'd' then [] else (selectSlotTrace beforeActive prior index).2
  let (_, synced) := syncFromTrace preSync s'.id
  return removed.map Sum.inl ++ (initialPaneEvents g beforeActive prior link w pane cmd).map Sum.inl ++
    selection ++ [.inl (preSync, .windowCreated w.id), .inl (preSync, .windowLinked s'.id link)] ++ synced

def relocateGroupedTrace (g : Given) (before : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) : Option (List TraceEntry) := do
  if move && has cmd 'r' then return []
  let source ← resolve g before inv cmd 's' .window
  let target ← resolve g before inv cmd 't' .window { windowIndex := true }
  let src ← source.session >>= sessionById before
  let dst ← target.session >>= sessionById before
  let link ← source.link >>= fun l => linkAt src l.index
  let (st, dst, index, link) ← if has cmd 'a' || has cmd 'b' then do
    let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    let (st, shifted, index, rekey) ← Groups.shuffleLinks before dst anchor (has cmd 'b')
    pure (st, shifted, some index, if src.id == dst.id then { link with index := rekey link.index } else link)
    else some (before, dst, Sessions.targetIndex target, link)
  let idx ← index.orElse fun () => Sessions.vacancy dst (Sessions.baseIndex g st dst) true
  let victim := linkAt dst idx
  let force := victim.isSome && dst.current == idx
  let (st, removed) := victim.elim (st, []) (fun link => unlink st dst link)
  let dst ← sessionById st dst.id
  let newLink : Winlink := ⟨idx, link.window⟩
  let dst := Sessions.insertLink dst newLink
  let dst := if victim.isSome then { dst with linkAlerts := dst.linkAlerts.filter (·.1 != idx) } else dst
  let st := replaceSession st dst
  let linkedEv : TraceEntry := .inl (st, .windowLinked dst.id newLink)
  let (st, synced) := syncFromTrace st dst.id
  let st := Sessions.transferMark st src link dst idx
  let (st, selection) := if force then
      let st := (tick st).2
      (st, [.inl (st, .sessionWindowChanged dst.id newLink none)])
    else if has cmd 'd' then (st, [])
    else match sessionById st dst.id with
      | none => (st, [])
      | some live => selectSlotTrace st live idx
  let events := removed.map Sum.inl ++ [linkedEv] ++ synced ++ selection
  if !move then return events
  let src ← sessionById st src.id
  let live ← (linkAt src link.index).filter (·.window == link.window)
  let (_, unlinked) ← detachGroupedTrace st src live (dispose := some g)
  return events ++ unlinked

def swapGroupedTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Option (List TraceEntry) := do
  let source ← resolve g st inv cmd 's' .window { defaultMarked := true }
  let target ← resolve g st inv cmd 't' .window
  let src ← source.session >>= sessionById st
  let dst ← target.session >>= sessionById st
  let l ← source.link >>= fun l => linkAt src l.index
  let r ← target.link >>= fun l => linkAt dst l.index
  if l.window == r.window then return []
  let swapped := { Sessions.swapBindings st src l dst r with marked := none }
  let (after, selectedEvs) ← if !has cmd 'd' then some (swapped, []) else (do
    let d ← sessionById swapped dst.id
    let (mid, first) := selectSlotTrace swapped d r.index
    if src.id == dst.id then pure (mid, first)
    else do
      let s ← sessionById mid src.id
      let (final, second) := selectSlotTrace mid s l.index
      pure (final, first ++ second)
    : Option (State × List TraceEntry))
  let mark := (Sessions.trackedMark st).map (Sessions.retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩)
  let after := Sessions.installMark after mark
  let (after, firstSync) := syncFromTrace after src.id
  let (_, secondSync) := if src.id == dst.id then (after, []) else syncFromTrace after dst.id
  return selectedEvs ++ firstSync ++ secondSync

def killSessionsGroupedTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Option (List TraceEntry) := do
  if has cmd 'C' then return []
  let target ← resolve g st inv cmd 't' .session
  let s ← target.session >>= sessionById st
  let candidates :=
    if has cmd 'a' then st.sessions.filter (·.id != s.id)
    else if has cmd 'g' && s.group.isSome then Groups.peers st s
    else [s]
  let (_, events) ← candidates.foldlM (fun (st, events) victim => do
    let some s := sessionById st victim.id | return (st, events)
    let keep ← (Sessions.matchesFilter g st {} (Sessions.sessionScope s) (flag cmd 'f')).toOption
    if !keep then return (st, events)
    let (primary, fallback) := Clients.sessionDisposition g st s.id
    let dispose := Clients.disposeClient s.id (Clients.survivingId st s.id primary)
      (Clients.survivingId st s.id fallback)
    let moved := st.clients.filterMap fun c =>
      if c.session == some s.id then (dispose c).bind (fun next => next.session.map (c, ·)) else none
    let (preDestroy, moves) := st.clients.zipIdx.foldl (fun (state, moves) (client, index) =>
      let next := (dispose client).getD { client with session := none, lastSession := none, control := false }
      let state := { state with clients := state.clients.set index next }
      let changed := if client.session == some s.id then next.session.toList else []
      (state, moves ++ changed.map (fun sid => .inl (state, .clientSessionChanged index sid none))))
      (st, ([] : List TraceEntry))
    let preDestroy := Clients.recount preDestroy
    let (afterDestroy, emitted) ← destroyMemberTrace preDestroy s
    let next := moved.foldl (fun acc (c, destination) =>
      (Clients.updateSession g acc destination c none false true).state) afterDestroy
    return (next, events ++ moves ++ emitted)) (st, [])
  return events

def killOtherWindowsGrouped (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid : Nat) :
    Nat → State → Option (State × List TraceEntry)
  | 0, st => some (st, [])
  | fuel + 1, st => do
    let some s := sessionById st sid | return (st, [])
    let candidates := s.links.filter (·.window != wid)
    let matching ← candidates.findSomeM? fun link => do
      let keep ← (Sessions.matchesFilter g st { inv with client := none } (Sessions.windowScope st s link) (flag cmd 'f')).toOption
      return if keep then some link else none
    let some link := matching | return (st, [])
    let (st, here) ← killWindowGroupedTrace g st link.window false
    let (st, later) ← killOtherWindowsGrouped g inv cmd sid wid fuel st
    return (st, here ++ later)

def killWindowsGroupedTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Option (List TraceEntry) := do
  let target ← resolve g st inv cmd 't' .window
  let wid ← target.window
  if !has cmd 'a' then return (← killWindowGroupedTrace g st wid true).2
  let s ← target.session >>= sessionById st
  if s.links.length == 1 then return []
  let (st, events) ← killOtherWindowsGrouped g inv cmd s.id wid s.links.length st
  let some s := sessionById st s.id | return events
  let candidates := s.links.filter (·.window == wid)
  let matching ← candidates.mapM fun link =>
    (Sessions.matchesFilter g st { inv with client := none } (Sessions.windowScope st s link) (flag cmd 'f')).toOption
  if candidates.length > 1 && matching.contains true then
    return events ++ (← killWindowGroupedTrace g st wid false).2
  return events

def killSessionsTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Option (List Occurrence) :=
  (killSessionsGroupedTrace g st inv cmd).map traceOccurrences

def killOtherWindows (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid : Nat) :
    Nat → State → Option (State × List Occurrence)
  | 0, st => some (st, [])
  | fuel + 1, st => do
    let some s := sessionById st sid | return (st, [])
    let candidates := s.links.filter (·.window != wid)
    let matching ← candidates.findSomeM? fun link => do
      let keep ← (Sessions.matchesFilter g st { inv with client := none } (Sessions.windowScope st s link) (flag cmd 'f')).toOption
      return if keep then some link else none
    let some link := matching | return (st, [])
    let (st, here) ← killWindowTrace g st link.window false
    let (st, later) ← killOtherWindows g inv cmd sid wid fuel st
    return (st, here ++ later)

def killWindowsTrace (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Option (List Occurrence) := do
  if st.sessions.any (·.group.isSome) then
    return traceOccurrences (← killWindowsGroupedTrace g st inv cmd)
  let target ← resolve g st inv cmd 't' .window
  let wid ← target.window
  if !has cmd 'a' then return (← killWindowTrace g st wid true).2
  let s ← target.session >>= sessionById st
  if s.links.length == 1 then return []
  let (st, events) ← killOtherWindows g inv cmd s.id wid s.links.length st
  let some s := sessionById st s.id | return events
  let candidates := s.links.filter (·.window == wid)
  let matching ← candidates.mapM fun link =>
    (Sessions.matchesFilter g st { inv with client := none } (Sessions.windowScope st s link) (flag cmd 'f')).toOption
  if candidates.length > 1 && matching.contains true then
    return events ++ (← killWindowTrace g st wid false).2
  return events

def sessionEvents (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List Occurrence) := do
  let after := step.state
  let name := Panes.textOf (Sessions.entryName cmd)
  if step.status == .error then
    if Sessions.isForkError step then
      if name == "new-session" then none
      else if st.sessions.any (·.group.isSome) then
        (newGroupedWindowTrace g st inv cmd step).map traceOccurrences
      else newWindowTrace g st inv cmd step
    else some []
  else match name with
    | "new-session" =>
      if step.events.contains (bytes "client-session-changed") then
        return existingSessionAttachTrace st inv step
      match flag cmd 't' with
      | some targetArg => (newGroupedSessionTrace g st after inv cmd targetArg).map traceOccurrences
      | none => newSessionTrace g st after cmd
    | "new-window" =>
      if st.sessions.any (·.group.isSome) then
        (newGroupedWindowTrace g st inv cmd step).map traceOccurrences
      else newWindowTrace g st inv cmd step
    | "rename-session" => do
      let target ← resolve g st inv cmd 't' .session
      let old ← target.session >>= sessionById st
      let new ← sessionById after old.id
      return if old.name == new.name then [] else [(after, .sessionRenamed old.id old.name new.name)]
    | "rename-window" => do
      let target ← resolve g st inv cmd 't' .window
      let old ← target.window >>= windowById st
      let new ← windowById after old.id
      return [(after, .windowRenamed old.id old.name new.name)]
    | "select-window" | "next-window" | "previous-window" | "last-window" =>
      some (currentChanges st after)
    | "swap-window" =>
      if st.sessions.any (·.group.isSome) then
        (swapGroupedTrace g st inv cmd).map traceOccurrences
      else do
        let source ← resolve g st inv cmd 's' .window { defaultMarked := true }
        let target ← resolve g st inv cmd 't' .window
        let src ← source.session >>= sessionById st
        let dst ← target.session >>= sessionById st
        let l ← source.link >>= fun l => linkAt src l.index
        let r ← target.link >>= fun l => linkAt dst l.index
        if !has cmd 'd' || l.window == r.window then return []
        let swap := Sessions.swapBindings st src l dst r
        let d ← sessionById swap dst.id
        let (swap, first) := selected swap d r.index
        if src.id == dst.id then return first
        let s ← sessionById swap src.id
        return first ++ (selected swap s l.index).2
    | "kill-session" => killSessionsTrace g st inv cmd
    | "kill-window" => killWindowsTrace g st inv cmd
    | "unlink-window" => do
      let target ← resolve g st inv cmd 't' .window
      let s ← target.session >>= sessionById st
      let link ← target.link >>= fun l => linkAt s l.index
      if s.group.isSome then return traceOccurrences (← detachGroupedTrace st s link (dispose := some g)).2
      else return (← detach st s link (dispose := some g)).2
    | "link-window" =>
      if (resolve g st inv cmd 't' .window { windowIndex := true } >>= fun t =>
          t.session >>= sessionById st).any (·.group.isSome) then
        (relocateGroupedTrace g st inv cmd false).map traceOccurrences
      else relocateTrace g st inv cmd false
    | "move-window" =>
      if st.sessions.any (·.group.isSome) then
        (relocateGroupedTrace g st inv cmd true).map traceOccurrences
      else relocateTrace g st inv cmd true
    | "has-session" | "list-sessions" | "list-windows" => some []
    | _ => none

def sessionEventsWithGroups (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List TraceEntry) := do
  let after := step.state
  let name := Panes.textOf (Sessions.entryName cmd)
  if step.status == .error then
    (sessionEvents g st inv cmd step).map (·.map Sum.inl)
  else match name with
    | "new-session" =>
      if step.events.contains (bytes "client-session-changed") then
        return (existingSessionAttachTrace st inv step).map Sum.inl
      match flag cmd 't' with
      | some targetArg => newGroupedSessionTrace g st after inv cmd targetArg
      | none => (newSessionTrace g st after cmd).map (·.map Sum.inl)
    | "kill-session" => killSessionsGroupedTrace g st inv cmd
    | "kill-window" =>
      if st.sessions.any (·.group.isSome) then killWindowsGroupedTrace g st inv cmd
      else (killWindowsTrace g st inv cmd).map (·.map Sum.inl)
    | "unlink-window" =>
      if st.sessions.any (·.group.isSome) then do
        let target ← resolve g st inv cmd 't' .window
        let s ← target.session >>= sessionById st
        let link ← target.link >>= fun l => linkAt s l.index
        return (← detachGroupedTrace st s link (dispose := some g)).2
      else (sessionEvents g st inv cmd step).map (·.map Sum.inl)
    | "move-window" =>
      if st.sessions.any (·.group.isSome) then relocateGroupedTrace g st inv cmd true
      else (relocateTrace g st inv cmd true).map (·.map Sum.inl)
    | _ => (sessionEvents g st inv cmd step).map (·.map Sum.inl)

end Tmuxspec.Server.Events
