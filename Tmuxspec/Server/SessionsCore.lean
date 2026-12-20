import Tmuxspec.Server.Base
import Tmuxspec.Parse.Print
import Tmuxspec.Parse.Table

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

def entryName : Parse.Cmd → Bytes
  | .mk index _ _ _ _ => (Parse.table[index]?.map (·.name)).getD []

def flagUse (cmd : Parse.Cmd) (flag : Char) : Option Parse.FlagUse :=
  match cmd with
  | .mk _ _ _ flags _ =>
    (flags.find? (fun entry => entry.1 == Parse.Args.ascii flag)).map Prod.snd

def has (cmd : Parse.Cmd) (flag : Char) : Bool :=
  (flagUse cmd flag).any (·.count != 0)

def flag (cmd : Parse.Cmd) (key : Char) : Option Bytes :=
  (flagUse cmd key).bind (·.values.getLast?)

def positionals : Parse.Cmd → List Bytes
  | .mk _ _ _ _ args => args.map fun
    | .text value => value
    | .block cmds => Parse.printList Parse.table cmds

def ok (st : State) (events : List String := []) : Step :=
  { state := st, events := events.map bytes }

def failure (st : State) (message : Option Bytes) (events : List String := []) : Step :=
  { state := st, status := .error, error := message, events := (events ++ ["command-error"]).map bytes }

def error (st : State) (message : String) : Step := failure st (some (bytes message))

def outside (st : State) (reason : String) : Step :=
  { state := st, status := .outside (bytes reason) }

abbrev CommandM := Except Step

abbrev LinkLifetime := Nat × Nat × (Nat ⊕ Nat)

abbrev SavedTarget := Find.FindState × LinkLifetime

def linkBirth (s : Session) (index : Nat) : Nat ⊕ Nat :=
  winlinkBirth s index

def linkLifetime (st : State) (ref : Find.LinkRef) : Option LinkLifetime := do
  let session ← sessionById st ref.session
  let link ← linkAt session ref.index
  return (session.id, session.linkGeneration, linkBirth session link.index)

def saveTarget (st : State) (target : Find.FindState) : Option SavedTarget := do
  let ref ← target.link
  return (target, ← linkLifetime st ref)

def saveStepTarget (step : Step) : Option SavedTarget :=
  step.current.bind (saveTarget step.state)

def liveTarget (st : State) (saved : SavedTarget) : Option Find.FindState := do
  let (target, sid, generation, birth) := saved
  let session ← sessionById st sid
  if session.linkGeneration != generation then none else do
    let link ← session.links.find? (fun link => linkBirth session link.index == birth)
    if target.window != some link.window then none else do
      let pid ← target.pane
      let window ← windowById st link.window
      let _ ← paneIn window pid
      return { target with link := some ⟨sid, link.index⟩ }

def withLiveTarget (st : State) (inv : Invocation) : Invocation :=
  match inv.savedTarget with
  | none => inv
  | some saved => { inv with current := (liveTarget st saved).getD {} }

def resolve (g : Given) (st : State) (inv : Invocation) (text : Option Bytes)
    (type : Find.FindType) (flags : Find.Flags := {}) : CommandM Find.FindState :=
  match resolveTarget g st (withLiveTarget st inv) text type flags with
  | .found target => .ok target
  | .failed message reported target =>
    if flags.canFail then .ok target
    else .error (failure st (if reported then some message else none))
  | .fatal => .error (outside st "target resolver fatal path")

def require (st : State) (value : Option α) : CommandM α :=
  match value with
  | some value => .ok value
  | none => .error (outside st "resolved target lacks required fields")

def resolvedSession (st : State) (target : Find.FindState) : CommandM Session :=
  require st (target.session.bind (sessionById st))

def resolvedLink (st : State) (s : Session) (target : Find.FindState) : CommandM Winlink :=
  require st (target.link.bind fun link => linkAt s link.index)

def fromLink (st : State) (s : Session) (l : Winlink) : Find.FindState :=
  { session := some s.id, link := some ⟨s.id, l.index⟩, window := some l.window
    pane := (windowById st l.window).map (·.focus.active) }

def fromCurrent (st : State) (s : Session) : Find.FindState :=
  ((linkAt s s.current).map (fromLink st s)).getD { session := some s.id }

def sessionScope (s : Session) : Find.FindState :=
  { session := some s.id }

def windowScope (st : State) (s : Session) (link : Winlink) : Find.FindState :=
  { fromLink st s link with pane := none }

def withTargetClient (g : Given) (st : State) (inv : Invocation) : Invocation :=
  let live := withLiveTarget st inv
  { live with client := Find.Resolution.currentClient (toFind g st) ⟨live.client, live.current⟩ }

def callerTerminalSize (st : State) (inv : Invocation) : Option (Nat × Nat) :=
  (inv.client.bind (st.clients[·]?)).map fun c => (c.width, c.height)

def callerDirectory (st : State) (inv : Invocation) (target : Option Session) : Bytes :=
  let caller := inv.client.bind (st.clients[·]?)
  let attached := caller.bind (fun c => c.session.bind (sessionById st))
  let cwd := if attached.isNone then inv.callerDirectory else none
  let sessionCwd := fun (s : Session) => if s.cwd.isEmpty then none else some s.cwd
  (cwd.orElse (fun () => target.bind sessionCwd)
    |>.orElse (fun () => attached.bind sessionCwd)
    |>.orElse (fun () => inv.callerHome)).getD (bytes "/")

def automaticHook (g : Given) (st : State) (inv : Invocation)
    (target : Find.FindState) (name : String) : List String :=
  let srv := toFind g st
  if Find.validState srv target || Find.validState srv inv.current then [name]
  else
    match resolveTarget g st { inv with current := {} } none .window {} with
    | .found target => if Find.validState srv target then [name] else []
    | _ => []

def printable (name : Bytes) : Bool := name.all fun b => 32 ≤ b && b ≤ 126

def validName (width : UInt32 → Option Nat) (name : Bytes) : Bool :=
  printable name ||
    (String.fromUTF8? ⟨name.toArray⟩).any (fun text => text.toList.all fun c =>
      if c.toNat < 128 then 32 ≤ c.toNat && c.toNat ≤ 126
      else (width c.val).all (· ≤ 255))

def clean (name : Bytes) : Bytes :=
  name.flatMap fun b => if b == 92 then [92, 92] else [b]

def expand (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (text : Bytes) : CommandM Bytes :=
  match g.expand st inv target text with
  | some result => .ok result
  | none => .error (outside st (g.formatFailure st inv target text "format expansion"))

def nameArgument (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (raw : Bytes) (kind : String) : CommandM Bytes := do
  let name := Parse.Lex.cString (← expand g st inv target raw)
  if !validName g.width name then
    throw (failure st (some (bytes ("invalid " ++ kind ++ " name: ") ++ name)))
  return clean name

def optionNumber (g : Given) (st : State) (node : Options.Node) (name : String) : Int :=
  (Options.options_get_number g.catalog st.options node (bytes name)).toOption.getD 0

def maxIndex : Nat := 2147483647

def baseIndex (g : Given) (st : State) (s : Session) : Nat :=
  min maxIndex (optionNumber g st (.session s.id) "base-index").toNat

def numbered (n : Nat) : Bytes := bytes (toString n)

def targetIndex (target : Find.FindState) : Option Nat :=
  if target.index < 0 then none else some target.index.toNat

def vacancy (s : Session) (start : Nat) (wrap : Bool) : Option Nat :=
  (List.range (s.links.length + 1)).findSome? fun offset =>
    let candidate := start + offset
    let idx := if wrap then candidate % (maxIndex + 1) else candidate
    if idx > maxIndex || (linkAt s idx).isSome then none else some idx

def liveWinlinkTree (s : Session) : WinlinkTree :=
  let keys := s.links.map Winlink.index
  match s.winlinkTree with
  | some tree => if tree.inorder == keys then tree else WinlinkTree.fromKeys keys
  | none => WinlinkTree.fromKeys keys

def linksInOrder : List Nat → List Winlink → List Winlink
  | [], links => links
  | key :: keys, links =>
    match links.find? (·.index == key) with
    | none => linksInOrder keys links
    | some link => link :: linksInOrder keys (links.erase link)

theorem linksInOrder_perm (keys : List Nat) (links : List Winlink) :
    (linksInOrder keys links).Perm links := by
  induction keys generalizing links with
  | nil => exact List.Perm.refl _
  | cons key keys ih =>
    unfold linksInOrder
    split
    · exact ih links
    · rename_i link found
      exact ((ih (links.erase link)).cons link).trans
        (List.perm_cons_erase (List.mem_of_find?_eq_some found)).symm

def sessionLinkOrder (s : Session) : List Winlink :=
  linksInOrder ((liveWinlinkTree s).roots s.links.length) s.links

theorem sessionLinkOrder_perm (s : Session) : (sessionLinkOrder s).Perm s.links :=
  linksInOrder_perm _ _

def insertLink (s : Session) (l : Winlink) : Session :=
  { s with
    links := insertOrdered (fun a b : Winlink => a.index < b.index) l s.links
    winlinkTree := some ((liveWinlinkTree s).insert l.index)
    linkBirths := (l.index, .inr s.nextLinkBirth) :: s.linkBirths.filter (·.1 != l.index)
    nextLinkBirth := s.nextLinkBirth + 1 }

def eraseHistory (history : List Nat) (idx : Nat) : List Nat := history.filter (· != idx)

def selectIndex (s : Session) (idx : Nat) (stamp : Option (Nat × Nat) := none) : Session :=
  if idx == s.current then s
  else { s with
    current := idx
    windowActivity := (do
      let time ← stamp
      let link ← linkAt s idx
      return (link.window, time) :: s.windowActivity.filter (·.1 != link.window)
      : Option _).getD s.windowActivity
    lastWindows := s.current :: eraseHistory (eraseHistory s.lastWindows idx) s.current }

def select (st : State) (s : Session) (idx : Nat) : State × Session × List String :=
  if idx == s.current then (st, s, [])
  else
    let selected := selectIndex s idx (some (st.nextWindow, st.clock + 1))
    ((tick (replaceSession st selected)).2, selected, ["session-window-changed"])

def nextIndex (s : Session) (previous : Bool) (alertsOnly : Bool := false) : Option Nat :=
  let links := if previous then s.links.reverse else s.links
  let links := if alertsOnly then links.filter (fun link =>
    ((s.linkAlerts.lookup link.index).getD 0 &&& 7) != 0) else links
  let other := links.find? fun l =>
    if previous then l.index < s.current else s.current < l.index
  (other.orElse fun () => links.head?).map (·.index)

def lastIndex (s : Session) : Option Nat :=
  s.lastWindows.head?.filter (· != s.current)

def rekeyMark (st : State) (sid : Nat) (rekey : Nat → Nat) : State :=
  { st with marked := st.marked.map fun m =>
      if m.session == sid then { m with index := rekey m.index } else m }

def clearLinkMark (st : State) (sid idx : Nat) : State :=
  { st with marked := st.marked.filter fun m => m.session != sid || m.index != idx }

def shuffledTree (s : Session) (rekey : Nat → Nat) : WinlinkTree :=
  s.links.reverse.foldl (fun tree l =>
    let key := rekey l.index
    if key == l.index then tree else (tree.erase l.index).insert key) (liveWinlinkTree s)

def shiftedSession (s : Session) (rekey : Nat → Nat) : Session :=
  { s with
    links := s.links.map fun l => { l with index := rekey l.index }
    current := rekey s.current
    lastWindows := s.lastWindows.map rekey
    winlinkTree := some (shuffledTree s rekey)
    linkBirths := s.links.map (fun l => (rekey l.index, linkBirth s l.index)) }

def shuffle (st : State) (s : Session) (anchor : Option Winlink) (before : Bool) :
    Option (State × Session × Nat × (Nat → Nat)) := do
  let link ← anchor
  if link.index >= maxIndex then none else
  let start := link.index + if before then 0 else 1
  let free ← vacancy s start false
  if free >= maxIndex then none else
  let rekey := fun idx => if start ≤ idx && idx < free then idx + 1 else idx
  let shifted := shiftedSession s rekey
  return (rekeyMark (replaceSession st shifted) s.id rekey, shifted, start, rekey)

def rebuildIndex (s : Session) (links : List Winlink) (current : Nat) (history : List Nat) : Session :=
  { s with
    links, current, lastWindows := history
    winlinkTree := some (WinlinkTree.fromKeys (links.map Winlink.index))
    linkGeneration := s.linkGeneration + 1
    linkBirths := [] }

def renumber (g : Given) (st : State) (s : Session) : State :=
  let base := baseIndex g st s
  if s.links.length > maxIndex - base + 1 then st
  else
    let links := s.links.zipIdx base |>.map fun (link, idx) => { link with index := idx }
    let rekey := fun idx =>
      ((s.links.zip links).find? fun (old, _) => old.index == idx).map (·.2.index) |>.getD idx
    let history := s.lastWindows.filterMap fun idx => do
      let old ← linkAt s idx
      let link ← links.find? (·.window == old.window)
      return link.index
    let session := rebuildIndex s links (rekey s.current) history
    let displacedMark := st.displacedMark.map fun mark =>
      match displacedLink s mark with
      | none => mark
      | some link =>
        { mark with generation := session.linkGeneration, link := linkBirth session (rekey link.index) }
    rekeyMark (replaceSession { st with displacedMark } session) s.id rekey

def renumberIf (g : Given) (st : State) (id : Nat) : State :=
  match sessionById st id with
  | some s => if optionNumber g st (.session id) "renumber-windows" != 0 then renumber g st s else st
  | none => st

def WindowHistory (s : Session) : List Nat :=
  s.lastWindows.filterMap fun i => (linkAt s i).map Winlink.window

def renumberCollision (g : Given) (st : State) (s : Session) : Bool :=
  s.links.length ≤ maxIndex - baseIndex g st s + 1 && !decide (WindowHistory s).Nodup

def putOption (st : State) (node : Options.Node) (name : String) (value : Options.Scalar) : State :=
  { st with options := Options.options_replace st.options node ⟨bytes name, .scalar value⟩ }

def dropWindow (st : State) (wid : Nat) : State :=
  let options := Options.options_free st.options (.window wid)
  let options := (windowById st wid).elim options fun w =>
    w.panes.foldl (fun opts p => Options.options_free opts (.pane p.id)) options
  { removeWindow st wid with options }

def releaseWindow (st : State) (wid : Nat) (pin : Option Nat := none) : State × List String :=
  if pin == some wid || !(sessionsLinking st wid).isEmpty || (windowById st wid).isNone then (st, [])
  else (dropWindow st wid, ["window-closed"])

def destroySession (st : State) (s : Session) (pin : Option Nat := none) : State × List String :=
  let gone := removeSession st s.id
  let gone := { gone with
    options := Options.options_free gone.options (.session s.id)
    marked := gone.marked.filter (·.session != s.id) }
  let links := sessionLinkOrder s
  links.foldl (fun (state, events) link =>
    let linkedLater := (links.dropWhile (·.index != link.index)).drop 1
    let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
    let (state, close) := releaseWindow state link.window linkPin
    (state, events ++ ["window-unlinked"] ++ close)) (gone, ["session-closed"])

def eraseLink (s : Session) (idx : Nat) : Session :=
  { s with
    links := s.links.filter (·.index != idx)
    lastWindows := eraseHistory s.lastWindows idx
    winlinkTree := some ((liveWinlinkTree s).erase idx)
    linkBirths := s.linkBirths.filter (·.1 != idx) }

def dropLink (st : State) (s : Session) (l : Winlink) (pin : Option Nat := none) :
    State × Session × List String :=
  let s := eraseLink s l.index
  let st := clearLinkMark (replaceSession st s) s.id l.index
  let (st, events) := releaseWindow st l.window pin
  (st, s, "window-unlinked" :: events)

def detach (st : State) (s : Session) (l : Winlink) (pin : Option Nat := none) :
    State × List String :=
  if s.links.length == 1 then destroySession st s pin
  else
    let fallback := (lastIndex s).orElse fun () => nextIndex s true
    let fallback := fallback.filter (· != l.index)
    let (st, s, selected) :=
      if s.current == l.index then
        match fallback with
        | some idx => select st s idx
        | none => (st, s, [])
      else (st, s, [])
    let (st, _, removed) := dropLink st s l pin
    (st, selected ++ removed)

def killFromSession (s : Session) (wid : Nat) (acc : State × List String) :
    State × List String :=
  s.links.foldl (fun (st, events) link =>
    if link.window != wid then (st, events)
    else match sessionById st s.id with
      | none => (st, events)
      | some s =>
        let (st, emitted) := detach st s link (some wid)
        (st, events ++ emitted)) acc

def killWindowId (g : Given) (st : State) (wid : Nat) (rekey : Bool) : State × List String :=
  let (st, events) := (sessionsLinking st wid).foldl (fun acc s =>
    let (st, events) := killFromSession s wid acc
    (if rekey then renumberIf g st s.id else st, events)) (st, [])
  let (st, close) := releaseWindow st wid
  (st, events ++ close)

def dispositionNeeded (st : State) (s : Session) : Bool :=
  st.clients.any (·.session == some s.id)

def touchesGroup (sessions : List Session) : Bool :=
  sessions.any (·.group.isSome)

def formatTrue (text : Bytes) : Bool := !text.isEmpty && text != bytes "0"

def matchesFilter (g : Given) (st : State) (inv : Invocation) (target : Find.FindState)
    (format : Option Bytes) : CommandM Bool :=
  match format with
  | none => .ok true
  | some text => (expand g st inv target text).map formatTrue

def finish (result : CommandM Step) : Step :=
  match result with
  | .ok step | .error step => step

def atomicOutside (st : State) (step : Step) : Step :=
  match step.status with
  | .outside reason => { state := st, status := .outside reason }
  | _ => step

end Tmuxspec.Server.Sessions
