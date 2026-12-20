import Tmuxspec.Server.SessionsCore
import Tmuxspec.Server.EventsWinlinks

namespace Tmuxspec.Server.Groups

open Parse (bytes)
open Sessions

def members (st : State) (name : Bytes) : List Session :=
  (st.sessions.filter (·.group == some name)).foldr
    (insertOrdered fun a b => a.groupPosition ≤ b.groupPosition) []

def peers (st : State) (s : Session) : List Session :=
  s.group.elim [s] (members st)

def groupOf (st : State) (sid : Nat) : Option Bytes :=
  (sessionById st sid).bind Session.group

def linkMap (st : State) (sid : Nat) : Option (List (Nat × Nat)) :=
  (sessionById st sid).map fun s => s.links.map (fun l => (l.index, l.window))

def commaNames (names : List Bytes) : Bytes :=
  names.foldl (fun result name => if result.isEmpty then name else result ++ 44 :: name) []

def memberNames (st : State) (name : Bytes) : Bytes :=
  commaNames ((members st name).map Session.name)

def attachedNames (st : State) (name : Bytes) : Bytes :=
  commaNames (st.clients.filterMap fun c =>
    if c.session.any (fun sid => groupOf st sid == some name) then some c.name else none)

def windowLinkedSessions (st : State) (wid : Nat) : Nat :=
  let hosts (s : Session) := s.links.any (·.window == wid)
  let groups := (st.sessions.filterMap Session.group).eraseDups
  (st.sessions.countP (fun s => s.group.isNone && hosts s)) +
    groups.countP (fun name => (members st name).head?.any hosts)

def linkIdentity (s : Session) (index : Nat) : Option LinkLifetime :=
  (linkAt s index).map fun link => (s.id, s.linkGeneration, linkBirth s link.index)

inductive Event where
  | membership (added : Bool) (session : Nat) (group : Bytes) (size : Nat)
  | linked (session : Nat) (link : Winlink)
  | unlinked (session : Nat) (link : Winlink)
  | selected (session : Nat) (link : Winlink) (previous : Option Winlink)
  | paneCreated (session : Nat) (link : Winlink) (pane : Nat)
  | created (window : Nat)
  | sessionCreated (session : Nat)
  | renamed (session : Bool) (id : Nat) (before after : Bytes)
  | closed (window : Nat)
  | sessionClosed (session : Nat)
  | hook (name : String)
deriving DecidableEq, Repr

def Event.name : Event → String
  | .membership true .. => "session-added-to-group"
  | .membership false .. => "session-removed-from-group"
  | .linked .. => "window-linked"
  | .unlinked .. => "window-unlinked"
  | .selected .. => "session-window-changed"
  | .paneCreated .. => "pane-created"
  | .created .. => "window-created"
  | .sessionCreated .. => "session-created"
  | .renamed true .. => "session-renamed"
  | .renamed false .. => "window-renamed"
  | .closed .. => "window-closed"
  | .sessionClosed .. => "session-closed"
  | .hook name => name

def eventId (key : String) (sigil : UInt8) (id : Nat) : Bytes × Bytes :=
  (Parse.bytes key, sigil :: numbered id)

def eventIndex (key : String) (value : Nat) : Bytes × Bytes :=
  (Parse.bytes key, numbered value)

def linkDetails (sid : Nat) (l : Winlink) : List (Bytes × Bytes) :=
  [eventId "session" 36 sid, eventId "window" 64 l.window, eventIndex "window_index" l.index]

def Event.details : Event → List (Bytes × Bytes)
  | .membership _ sid name size =>
    [eventId "session" 36 sid, (Parse.bytes "group", name), eventIndex "group_size" size]
  | .linked sid l | .unlinked sid l => linkDetails sid l
  | .selected sid l old => linkDetails sid l ++
    [eventId "new_window" 64 l.window, eventIndex "new_window_index" l.index] ++
      (old.toList.flatMap fun l =>
        [eventId "old_window" 64 l.window, eventIndex "old_window_index" l.index])
  | .paneCreated sid l pid => eventId "pane" 37 pid :: linkDetails sid l
  | .created wid | .closed wid => [eventId "window" 64 wid]
  | .sessionCreated sid | .sessionClosed sid => [eventId "session" 36 sid]
  | .renamed session id oldName newName =>
    [(if session then eventId "session" 36 id else eventId "window" 64 id),
      (Parse.bytes "old_name", oldName), (Parse.bytes "new_name", newName)]
  | .hook _ => []

def appendMember (st : State) (s : Session) (name : Bytes) : State × List Event :=
  if s.group.isSome then (st, []) else
    let previous := members st name
    let rank := previous.foldl (fun n s => max n (s.groupPosition + 1)) 0
    (replaceSession st { s with group := some name, groupPosition := rank },
      [.membership true s.id name (previous.length + 1)])

def appendMemberId (st : State) (sid : Nat) (name : Bytes) : State × List Event :=
  (sessionById st sid).elim (st, []) (fun s => appendMember st s name)

def clearAlertsOn (st : State) (wid : Nat) : State :=
  { st with sessions := st.sessions.map fun s => { s with
    linkAlerts := s.linkAlerts.filter fun pair => !(linkAt s pair.1).any (·.window == wid) } }

def selectSlot (st : State) (s : Session) (index : Nat) : State × List Event :=
  match linkAt s index with
  | some link =>
    if index == s.current then (st, []) else
      let (st, _, _) := select st s index
      (clearAlertsOn st link.window, [.selected s.id link (linkAt s s.current)])
  | none => (st, [])

def chooseOldCurrent (source recipient : Session) : Option Nat :=
  if (linkAt recipient recipient.current).isNone || (linkAt source recipient.current).isSome then none
  else (lastIndex recipient).orElse fun () =>
    ((nextIndex recipient true).filter (· != recipient.current)).orElse fun () =>
      (nextIndex recipient false).filter (· != recipient.current)

def rebuildSession (source recipient : Session) (first : Winlink) : Session :=
  let wanted := if (linkAt recipient recipient.current).isSome then recipient.current else source.current
  { recipient with
    links := source.links
    current := ((linkAt source wanted).map Winlink.index).getD first.index
    lastWindows := recipient.lastWindows.filter fun i => (linkAt source i).isSome
    linkAlerts := source.links.filterMap fun l =>
      (source.linkAlerts.lookup l.index).map fun flags => (l.index, flags)
    linkGeneration := recipient.linkGeneration + 1
    winlinkTree := some (WinlinkTree.fromKeys (source.links.map Winlink.index))
    linkBirths := [] }

def invalidateLinks (st : State) (sid : Nat) : State :=
  { st with
    marked := st.marked.filter (·.session != sid)
    sessions := st.sessions.map fun s => { s with
      dormantMark := s.dormantMark.filter fun mark => mark.1.session != sid } }

def bindReplica (st : State) (source recipient : Session) (first : Winlink) : State :=
  invalidateLinks (replaceSession st (rebuildSession source recipient first)) recipient.id

def drainLinks (st : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat) :
    List Winlink → State × List Event
  | [] => (st, [])
  | link :: rest =>
    let removed := if kept.any (·.window == link.window) then [] else [.unlinked sid link]
    let linkPin := if rest.any (·.window == link.window) then some link.window else pin
    let (st, close) := releaseWindow st link.window linkPin
    let (st, emitted) := drainLinks st sid kept pin rest
    (st, removed ++ (if close.isEmpty then [] else [.closed link.window]) ++ emitted)

def rebuildPeer (st : State) (source recipient : Session) (pin : Option Nat) :
    State × List Event :=
  match source.links.head? with
  | none => (st, [])
  | some first =>
    let ready := bindReplica st source recipient first
    let (after, drained) := drainLinks ready recipient.id source.links pin
      (sessionLinkOrder recipient)
    (after, source.links.map (.linked recipient.id) ++ drained)

def syncOne (st : State) (src dst : Nat) (pin : Option Nat := none) : State × List Event :=
  if src == dst then (st, []) else
    match sessionById st src, sessionById st dst with
    | some source, some recipient =>
      if source.links.isEmpty then (st, []) else
        let prepared := (chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)
        match sessionById prepared.1 src, sessionById prepared.1 dst with
        | some source, some recipient =>
          let rebuilt := rebuildPeer prepared.1 source recipient pin
          (rebuilt.1, prepared.2 ++ rebuilt.2)
        | _, _ => prepared
    | _, _ => (st, [])

def syncFrom (st : State) (sid : Nat) (pin : Option Nat := none) : State × List Event :=
  match sessionById st sid with
  | none => (st, [])
  | some s =>
    (peers st s).foldl (fun (state, events) peer =>
      let (state, emitted) := syncOne state sid peer.id pin
      (state, events ++ emitted)) (st, [])

def syncTo (st : State) (sid : Nat) : State × List Event :=
  match sessionById st sid with
  | none => (st, [])
  | some s =>
    match (peers st s).find? (·.id != sid) with
    | none => (st, [])
    | some source => syncOne st source.id sid

def destroyMember (st : State) (s : Session) (pin : Option Nat := none) : State × List Event :=
  let membership := s.group.toList.map fun name =>
    Event.membership false s.id name (members st name).length
  let removed := invalidateLinks (removeSession st s.id) s.id
  let removed := { removed with options := Options.options_free removed.options (.session s.id) }
  let (after, events) := drainLinks removed s.id [] pin (sessionLinkOrder s)
  (after, [.sessionClosed s.id] ++ membership ++ events)

abbrev Dispose := State → Nat → Option Nat → State × List Event

def DispositionRefs (st : State) : Prop :=
  ∀ c ∈ st.clients, ∀ id, c.session = some id → ∃ s ∈ st.sessions, s.id = id

inductive DispositionFrame (pin : Option Nat := none) : State → State → Prop where
  | metadata {before after : State} (edit : Session → Session)
      (state : after = { before with
        sessions := before.sessions.map edit, clients := after.clients, clock := after.clock })
      (fields : ∀ s, edit s = { s with attached := (edit s).attached, activity := (edit s).activity }) :
      DispositionFrame pin before after
  | prune {st : State} {s : Session} (live : s ∈ st.sessions)
      (free : dispositionNeeded st s = false) :
      DispositionFrame pin st (destroyMember st s pin).1
  | trans {a b c : State} :
      DispositionFrame pin a b → DispositionFrame pin b c → DispositionFrame pin a c

def reentrySweepFailure : String := "unattached sweep reentry"

def sweptDestinationFailure : String := "unattached sweep closed destination"

def savedNextFailure : String := "unattached sweep closed saved next session"

def savedNextClosed (before after : State) (sid wid : Nat) : Bool :=
  let group := (sessionById before sid).bind Session.group
  let member := fun s : Session => s.id == sid || (group.isSome && s.group == group)
  let skipped : List Session → Bool := fun
    | x :: rest => x.id != sid && (sessionById after x.id).isNone &&
      rest.any fun s => !member s && (sessionById after s.id).any (·.links.any (·.window == wid))
    | [] => false
  if group.isSome then (List.range before.sessions.length).any fun i => skipped (before.sessions.drop i)
  else skipped ((before.sessions.dropWhile (·.id != sid)).drop 1)

def DisposeContract : Option Dispose → Prop
  | none => True
  | some dispose => ∀ st sid pin,
    let next := (dispose st sid pin).1
    DispositionFrame pin st next ∧
      (DispositionRefs st → DispositionRefs next ∧ ∀ c ∈ next.clients, c.session ≠ some sid)

def completeDisposition (state : State) (moved : List Event) (victim : Nat)
    (pin : Option Nat) : State × List Event :=
  match sessionById state victim with
  | none => (state, moved)
  | some live =>
    let (state, removed) := destroyMember state live pin
    (state, moved ++ removed)

def destroyCandidate (pin : Option Nat) (state : State) (victim : Nat)
    (dispose : Option Dispose := none) :
    CommandM (State × List Event) := do
  let some s := sessionById state victim | return (state, [])
  match dispose with
  | none =>
    if dispositionNeeded state s then throw (outside state "session group client disposition")
    return destroyMember state s pin
  | some dispose =>
    let (state, moved) := dispose state s.id pin
    return completeDisposition state moved victim pin

def destroyGroup (st : State) (s : Session) (pin : Option Nat := none)
    (dispose : Option Dispose := none) : CommandM (State × List Event) :=
  (peers st s).foldlM (fun (state, events) victim => do
    let (state, despawned) ← destroyCandidate pin state victim.id dispose
    return (state, events ++ despawned)) (st, [])

def eraseSlotAlerts (st : State) (sid index : Nat) : State :=
  { st with sessions := st.sessions.map fun s =>
    if s.id == sid then { s with linkAlerts := s.linkAlerts.filter (·.1 != index) } else s }

def detachedSlot (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    State × List Event :=
  let (st, events) := detach st s l pin
  let selected := if events.contains "session-window-changed" then
      (sessionById st s.id).bind fun live => linkAt live live.current
    else none
  let st := eraseSlotAlerts st s.id l.index
  let st := selected.elim st (fun current => clearAlertsOn st current.window)
  (st, selected.toList.map (.selected s.id · (some l)) ++ [.unlinked s.id l] ++
    if events.contains "window-closed" then [.closed l.window] else [])

def detachLink (st : State) (s : Session) (l : Winlink) (pin : Option Nat := none)
    (dispose : Option Dispose := none) : CommandM (State × List Event) := do
  if s.links.length == 1 then destroyGroup st s pin dispose
  else
    let (st, detached) := detachedSlot st s l pin
    let (st, synced) := syncFrom st s.id pin
    return (st, detached ++ synced)

def shuffleLinks (st : State) (s : Session) (anchor : Option Winlink) (before : Bool) :
    Option (State × Session × Nat × (Nat → Nat)) := do
  let (st, shifted, index, rekey) ← shuffle st s anchor before
  let shifted := { shifted with linkAlerts := s.linkAlerts.map fun (i, bits) => (rekey i, bits) }
  return (replaceSession st shifted, shifted, index, rekey)

def renumberOne (g : Given) (st : State) (s : Session) : State :=
  let base := baseIndex g st s
  if s.links.length > maxIndex - base + 1 then st
  else
    let st := renumber g st s
    match sessionById st s.id with
    | none => st
    | some updated =>
      replaceSession st { updated with
        linkAlerts := s.links.zipIdx base |>.filterMap fun (link, index) =>
          (s.linkAlerts.lookup link.index).map (index, ·)
        linkGeneration := s.linkGeneration + 1 }

def renumberLocalIf (g : Given) (st : State) (sid : Nat) : State :=
  match sessionById st sid with
  | none => st
  | some s =>
    if optionNumber g st (.session sid) "renumber-windows" != 0 then renumberOne g st s else st

def renumberConflict (g : Given) (st : State) (s : Session) : Bool :=
  (peers st s).any fun peer =>
    renumberCollision g st peer || baseIndex g st peer != baseIndex g st s

def blockedRenumber (g : Given) (st : State) (sid : Nat) : Bool :=
  g.guardGroupRenumber && optionNumber g st (.session sid) "renumber-windows" != 0 &&
    (sessionById st sid).any (renumberConflict g st)

def renumberFailure : String := "disposition renumber collision"

def renumberGroup (g : Given) (st : State) (sid : Nat) : State :=
  match sessionById st sid with
  | none => st
  | some s =>
    if optionNumber g st (.session sid) "renumber-windows" == 0 ||
        (g.guardGroupRenumber && renumberConflict g st s) then st
    else (peers st s).foldl (renumberOne g) st

def killHosted (wid sid : Nat) (pin : Option Nat) (dispose : Option Dispose := none) :
    Nat → State → CommandM (State × List Event)
  | 0, st => .ok (st, [])
  | fuel + 1, st => do
    let some s := sessionById st sid | return (st, [])
    let some link := s.links.find? (·.window == wid) | return (st, [])
    let (st, events) ← detachLink st s link pin dispose
    let (st, later) ← killHosted wid sid pin dispose fuel st
    return (st, events ++ later)

def killWindowVisit (wid : Nat) (acc : State × List Event) (candidate : Session)
    (dispose : Option Dispose := none) :
    CommandM (State × List Event × Option Nat) := do
  let (state, events) := acc
  let some s := sessionById state candidate.id | return (state, events, none)
  if !s.links.any (·.window == wid) then return (state, events, none)
  let (state, removed) ← killHosted wid s.id (some wid) dispose s.links.length state
  return (state, events ++ removed, some s.id)

def rekeyVisited (g : Given) (rekey : Bool) (stage : State × List Event × Option Nat) :
    State × List Event :=
  (if rekey then stage.2.2.elim stage.1 (renumberGroup g stage.1) else stage.1,
    stage.2.1 ++ if rekey && stage.2.2.any (blockedRenumber g stage.1) then [.hook renumberFailure] else [])

def killWindowId (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (dispose : Option Dispose := none) :
    CommandM (State × List Event) := do
  let (st, events) ← st.sessions.foldlM
    (fun acc s => (killWindowVisit wid acc s dispose).map (rekeyVisited g rekey)) (st, [])
  let (st, close) := releaseWindow st wid
  return (st, events ++ if close.isEmpty then [] else [.closed wid])

def GroupsOK (st : State) : Prop :=
  ∀ a ∈ st.sessions, ∀ b ∈ st.sessions, a.id ≠ b.id →
    a.group.isSome = true → a.group = b.group → a.groupPosition ≠ b.groupPosition

def Synchronized (st : State) : Prop :=
  ∀ a ∈ st.sessions, ∀ b ∈ st.sessions, a.group.isSome = true →
    a.group = b.group → a.links = b.links

end Tmuxspec.Server.Groups
