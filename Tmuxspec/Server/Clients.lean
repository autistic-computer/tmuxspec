import Tmuxspec.Server.ClientsControl
import Tmuxspec.Parse.Lookup

namespace Tmuxspec.Server.Clients

open Parse (bytes)
open Sessions (entryName has flag positionals)
open Find (FindState)

structure Result (st : State) where
  change : Change st
  status : Status := .ok
  lines : List Bytes := []
  error : Option Bytes := none
  current : Option FindState := none
  events : List Bytes := []
  output : List (Nat × Bytes) := []
  deferredSizes : Option ResizePlan := none
  appliedSizes : List Nat := []
  removals : List (State × Session) := []

def Result.step (r : Result st) (inv : Invocation) : Step :=
  { state := r.change.state, status := r.status, lines := r.lines ++
      (r.output.filterMap fun (i, line) => if inv.client == some i then some line else none)
    error := r.error, current := r.current, events := r.events }

def Result.recordSizes (r : Result st) (pending : ResizePlan) : ResizePlan :=
  recordDeferredSizes r.change.state pending (r.deferredSizes.getD []) r.appliedSizes

def failed (st : State) (step : Step) : Result st :=
  { change := unchanged st, status := step.status, error := step.error, events := step.events }

def fail (st : State) (message : Bytes) : Result st :=
  failed st (Sessions.failure st (some message))

def outside (st : State) (reason : String) : Result st :=
  failed st (Sessions.outside st reason)

def success (change : Change st) : Result st := { change }

def changedError (change : Change st) (message : Bytes) (prior : List Bytes := []) : Result st :=
  { change, status := .error, error := some message, events := prior ++ [bytes "command-error"] }

def failedResolution (st : State) (outcome : Except Step α) : Result st :=
  failed st (Sessions.finish (outcome.map (fun _ => Sessions.outside st "target resolution")))

def failedLookup (st : State) (outcome : Except Bytes α) : Result st :=
  fail st ((Panes.errorValue outcome).getD (bytes "no current client"))

def events (names : List String) : List Bytes := names.map bytes

def callingClient (st : State) (inv : Invocation) : Option Client :=
  inv.client.bind (fun i => st.clients[i]?)

def currentClient (g : Given) (st : State) (inv : Invocation) (raw : Option Bytes := none) :
    Option Nat :=
  Find.findClient (toFind g st) ⟨inv.client, inv.current⟩ (raw.map Parse.Lex.cString)

def queueClient (g : Given) (st : State) (inv : Invocation) : Invocation :=
  if (callingClient st inv).isSome then inv else { inv with client := currentClient g st inv }

def lookupClient (g : Given) (st : State) (inv : Invocation) (raw : Option Bytes) :
    Except Bytes (Nat × Client) :=
  match (currentClient g st inv raw).bind (fun i => st.clients[i]?.map (i, ·)) with
  | some row => .ok row
  | none => .error (match raw with
    | none => bytes "no current client"
    | some raw =>
      let name := Parse.Lex.cString raw
      bytes "can't find client: " ++ (if name.getLast? == some 58 then name.dropLast else name))

def sessionTarget (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (switch : Bool) : Except Step FindState :=
  let raw := flag cmd 't'
  let pane := raw.any (fun name => name.contains 58 || name.contains 46 ||
    (switch && (name.contains 37 || name == [61])))
  Sessions.resolve g st inv raw (if pane then .pane else .session)
    { preferUnattached := !pane }

def selectPane (st : State) (target : FindState) (l : Winlink) : Change st × List Bytes :=
  match h : windowById st l.window, target.pane with
  | some w, some id =>
    match m : paneIn w id with
    | none => (unchanged st, [])
    | some p =>
      if w.floating.any (fun fl => fl.modal.any (· != id)) then (unchanged st, []) else
      have live : id ∈ w.panes.map Pane.id := by
        have key : p.id = id := by simpa [paneIn] using List.find?_some m
        exact List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some m, key⟩
      let step := Panes.selectId st target w id false
      (⟨step.state, fun wf => Panes.selectId_wellFormed wf (List.mem_of_find?_eq_some h) live,
        fun _ cf => by
          have sameSessions : step.state.sessions = st.sessions := by
            by_cases same : id == w.focus.active <;>
              simp [step, Panes.selectId, Panes.success, Panes.activate, same, replaceWindow, freshActivePoint]
          have sameClients : step.state.clients = st.clients := by
            by_cases same : id == w.focus.active <;>
              simp [step, Panes.selectId, Panes.success, Panes.activate, same, replaceWindow, freshActivePoint]
          constructor
          · simpa only [sameSessions, sameClients] using cf.lastSessions
          · simpa only [sameSessions, sameClients] using cf.counts,
        by
          have sameSessions : step.state.sessions = st.sessions := by
            by_cases same : id == w.focus.active <;>
              simp [step, Panes.selectId, Panes.success, Panes.activate, same, replaceWindow, freshActivePoint]
          intro a ha
          exact ⟨a, sameSessions ▸ ha, rfl, rfl, rfl, rfl⟩⟩, step.events)
  | _, _ => (unchanged st, [])

def selectLinkSession (sid : Nat) (ref : Option Find.LinkRef) (s : Session) : Session :=
  if s.id == sid then
    let link := ref.bind (fun r => linkAt s r.index)
    link.elim s (fun l => Sessions.selectIndex s l.index)
  else s

theorem selectLink_proj (sid : Nat) (ref : Option Find.LinkRef) (project : Session → α)
    (same : ∀ s i, project (Sessions.selectIndex s i) = project s) (s : Session) :
    project (selectLinkSession sid ref s) = project s := by
  unfold selectLinkSession
  split
  · cases ref.bind (fun r => linkAt s r.index) <;> simp [same]
  · rfl

theorem selectLink_valid (sid : Nat) (ref : Option Find.LinkRef) (s : Session) (valid : s.Valid) :
    (selectLinkSession sid ref s).Valid := by
  unfold selectLinkSession
  split
  · cases h : ref.bind (fun r => linkAt s r.index) with
    | none => exact valid
    | some l =>
      have linked : l ∈ s.links := by
        cases ref with
        | none => simp at h
        | some r => exact List.mem_of_find?_eq_some h
      exact Sessions.selectIndex_valid valid ⟨l, linked, rfl⟩
  · exact valid

def selectLink (st : State) (sid : Nat) (ref : Option Find.LinkRef) : Change st × List Bytes :=
  let f := selectLinkSession sid ref
  let change := mapSessions st f
    (selectLink_proj sid ref Session.id (by intros; unfold Sessions.selectIndex; split <;> rfl))
    (selectLink_proj sid ref Session.name (by intros; unfold Sessions.selectIndex; split <;> rfl))
    (selectLink_proj sid ref Session.links (by intros; unfold Sessions.selectIndex; split <;> rfl))
    (fun s _ => selectLink_valid sid ref s)
    (selectLink_proj sid ref Session.attached (by intros; unfold Sessions.selectIndex; split <;> rfl))
    (selectLink_proj sid ref Session.group (by intros; unfold Sessions.selectIndex; split <;> rfl))
    (selectLink_proj sid ref Session.groupPosition (by intros; unfold Sessions.selectIndex; split <;> rfl))
  let changed := (sessionById st sid).any (fun s => (f s).current != s.current)
  (change, if changed then [bytes "session-window-changed"] else [])

def selectDestination (st : State) (sid : Nat) (target : FindState) : Change st × List Bytes :=
  let link := (sessionById st sid).bind (fun s => target.link.bind (fun r => linkAt s r.index))
  let (first, paneEvents) := link.elim (unchanged st, []) (selectPane st target)
  let (second, linkEvents) := selectLink first.state sid target.link
  (first.next second, paneEvents ++ linkEvents)

def changeClient (st : State) (i : Nat) (f : Client → Client) : Change st :=
  modifyClient st i (fun c => { f c with session := c.session, lastSession := c.lastSession })
    (fun _ => .inl rfl) (fun _ => .inl rfl)

def touchKeyClient (st : State) (i : Nat) (table : Option Bytes) : Change st :=
  let edit := changeClient st i fun c =>
    { c with activity := st.clock + 1, keyTable := table.getD c.keyTable }
  edit.next ⟨(tick edit.state).2, tick_wellFormed, fun _ cf => ⟨cf.lastSessions, cf.counts⟩,
    GroupsPreserved.refl edit.state⟩

def setSession (g : Given) (st : State) (i destination : Nat) (attach : Bool) : Change st :=
  match h : sessionById st destination with
  | none => unchanged st
  | some s =>
    let f := fun c => { transferred c s.id attach with keyTable := defaultKeyTable g st s }
    modifyClient st i f (fun _ => Or.inr (Or.inr ⟨s, List.mem_of_find?_eq_some h, rfl⟩))
      (by
        intro c
        dsimp [f, transferred]
        split <;> simp)

def importEnvironment (g : Given) (st : State) (s : Session) (c : Client) :
    List (Bytes × Option Bytes × Bool) :=
  let patterns := (Options.options_get g.catalog st.options (.session s.id) (bytes "update-environment")).toList.flatMap
    (fun (_, e) => (Options.options_array_items e).filterMap fun (_, v) =>
      match v with
      | .string name => some (Env.CStringBytes.ofBytes name)
      | _ => none)
  let source : Env.ClientEnvironment := c.environment.foldl
    (fun env (name, value) => env.insert (.ofBytes name) (.ofBytes value)) ∅
  if patterns.isEmpty then s.environment
  else (Env.environ_update patterns g.find.fnmatch source (environmentOf s.environment)).toList.map
    (fun (name, e) => (name.data, e.value.map (·.data), e.hidden))

def updateSession (g : Given) (st : State) (destination : Nat) (c : Client)
    (cwd : Option Bytes) (updateEnv touch : Bool) : Change st :=
  let f := fun s : Session =>
    if s.id == destination then
      { s with cwd := cwd.getD s.cwd
               activity := if touch then st.clock + 1 else s.activity
               environment := if updateEnv then importEnvironment g st s c else s.environment }
    else s
  let edit := mapSessions st f
    (by intro s; simp [f]; split <;> rfl) (by intro s; simp [f]; split <;> rfl)
    (by intro s; simp [f]; split <;> rfl)
    (by intro s _ hs; dsimp [f]; split <;> exact ⟨hs.linkOrder, hs.currentLink, hs.lastWindows⟩)
    (by intro s; simp [f]; split <;> rfl)
    (by intro s; simp [f]; split <;> rfl)
    (by intro s; simp [f]; split <;> rfl)
  if touch then
    edit.next ⟨(tick edit.state).2, tick_wellFormed, fun _ cf => ⟨cf.lastSessions, cf.counts⟩,
      GroupsPreserved.refl edit.state⟩
  else edit

inductive SortOrder where
  | natural | activity | creation | index | modifier | name | order | size | z
deriving DecidableEq

def sortOf (cmd : Parse.Cmd) : Option SortOrder :=
  match flag cmd 'O' with
  | none => some .natural
  | some raw =>
    let name := raw.map (fun b => if 65 ≤ b && b ≤ 90 then b + 32 else b)
    let orders : List (String × SortOrder) :=
      [("activity", .activity), ("creation", .creation), ("index", .index), ("key", .index),
       ("modifier", .modifier), ("name", .name), ("title", .name), ("order", .order),
       ("size", .size), ("z", .z)]
    (orders.find? (fun row => bytes row.1 == name)).map Prod.snd

def sortBy (before : α → α → Bool) (rows : List α) : List α :=
  rows.foldr (insertOrdered (fun a b => before a b = true)) []

def ordered (sort : SortOrder) (reverse : Bool) (cmp : α → α → Ordering) (rows : List α) : List α :=
  match sort with
  | .natural => rows
  | .order => if reverse then rows.reverse else rows
  | _ => sortBy (fun a b => if reverse then cmp a b != .lt else cmp a b != .gt) rows

def compareSession (sort : SortOrder) (a b : Session) : Ordering :=
  let primary := match sort with
    | .activity => compare b.activity a.activity
    | .creation => compare a.created b.created
    | .index => compare a.id b.id
    | _ => .eq
  primary.then (compare a.name b.name)

def compareClient (sort : SortOrder) (a b : Client) : Ordering :=
  let primary := match sort with
    | .activity => compare b.activity a.activity
    | .creation => compare a.created b.created
    | .size => (compare a.width b.width).then (compare a.height b.height)
    | _ => .eq
  primary.then (compare a.name b.name)

def sessionOrder (st : State) (sort : SortOrder) (reverse : Bool) : List Nat :=
  (ordered sort reverse (compareSession sort) st.sessions).map Session.id

def advance (ids : List Nat) (id : Nat) (previous : Bool := false) : Option Nat := do
  let ids := if previous then ids.reverse else ids
  let index ← ids.idxOf? id
  ids[(index + 1) % ids.length]?

def keyTableExists (st : State) (table : Bytes) (registered : Option (List Bytes) := none) : Bool :=
  registered.elim
    (["root", "prefix", "copy-mode", "copy-mode-vi", "move"].any (fun name => bytes name == table) ||
      st.clients.any (·.keyTable == table))
    (·.contains table)

def clientTemplate (c : Client) (s : Session) : Bytes :=
  c.name ++ bytes ": " ++ s.name ++ bytes " [" ++ Formats.natText c.width ++ bytes "x " ++ c.termName ++
    bytes "] " ++ (if c.serverOwner then [] else bytes "[user " ++
      (if c.user.isEmpty then Formats.natText c.uid else c.user) ++ bytes "] ") ++
    bytes "(" ++ displayedFlags c ++ bytes ")"

def listClientLines (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : FindState) (sort : SortOrder) : Except String (List Bytes) := do
  let clients := st.clients.filter (fun c => c.session.isSome && c.accessExit.isNone && !clientHas c "suspended")
  let rows := (ordered sort (has cmd 'r') (compareClient sort) clients).zipIdx
  let mut lines := []
  for (c, i) in rows do
    let some s := c.session.bind (sessionById st) | continue
    if has cmd 't' && target.session.any (· != s.id) then continue
    let scope := Formats.defaults st (callingClient st inv) (some c) none none none
      [(bytes "line", Formats.natText i), (bytes "command", entryName cmd)]
    if let some filter := flag cmd 'f' then
      let expanded ← (expandInResult g st scope filter (some inv)).mapError (formatFailure "format expansion")
      if !Sessions.formatTrue expanded then continue
    let line ← match flag cmd 'F' with
      | some raw => (expandInResult g st scope raw (some inv)).mapError (formatFailure "format expansion")
      | none => if c.control then pure (clientTemplate c s) else throw "list terminal client"
    lines := line :: lines
  return lines.reverse

def listClients (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Result st :=
  match Sessions.resolve g st inv (flag cmd 't') .session with
  | .error step => failed st step
  | .ok target =>
    match sortOf cmd with
    | none => fail st (bytes "invalid sort order")
    | some sort =>
      match listClientLines g st inv cmd target sort with
      | .error cause => outside st cause
      | .ok lines =>
        { change := unchanged st, lines, events :=
            events (Sessions.automaticHook g st inv target "after-list-clients") }

def usageLine (entry : Parse.Entry) : Bytes :=
  entry.name ++ (entry.alias.elim [] (fun alias => bytes " (" ++ alias ++ bytes ")")) ++
    [32] ++ entry.usage

def commandRows (cmd : Parse.Cmd) : Except Bytes (List Parse.Entry) :=
  match (positionals cmd).head? with
  | none => .ok Parse.table.toList
  | some name => (Parse.lookup Parse.table name).map fun index => (Parse.table[index]?).toList

def listCommands (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Result st :=
  match commandRows cmd with
  | .error cause => fail st cause
  | .ok rows =>
    let lines : Except Format.Reason (List Bytes) := match flag cmd 'F' with
      | none => .ok (rows.map usageLine)
      | some template => (rows.mapM (fun row => expandInResult g st
          (Formats.defaults st (callingClient st inv) none none none none
            [(bytes "command_list_name", row.name), (bytes "command_list_alias", row.alias.getD []),
              (bytes "command_list_usage", row.usage), (bytes "command", entryName cmd)]) template (some inv))).map (List.filter (!·.isEmpty))
    match lines with
    | .error reason => outside st (formatFailure "format expansion" reason)
    | .ok lines =>
      { change := unchanged st, lines,
        events := events (Sessions.automaticHook g st inv {} "after-list-commands") }

def refresh (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Result st := Id.run do
  let looked := lookupClient g st inv (flag cmd 't')
  let .ok (i, c) := looked | return failedLookup st looked
  if ['c', 'L', 'R', 'U', 'D'].any (has cmd) then
    match Options.strtonumCause ((positionals cmd).headD (bytes "1")) 1 2147483647 with
    | .error cause => return fail st (bytes "adjustment " ++ cause)
    | .ok _ => return outside st "terminal offsets and redraw"
  if has cmd 'l' then return outside st "terminal clipboard"
  if has cmd 'r' then return outside st "terminal colour report"
  let flags := fun c => (flag cmd 'f').elim ((flag cmd 'F').elim c (applyFlags c))
    (applyFlags ((flag cmd 'F').elim c (applyFlags c)))
  let first := if has cmd 'F' || has cmd 'f' then changeClient st i flags else unchanged st
  let after := events (Sessions.automaticHook g st inv {} "after-refresh-client")
  if !c.control then
    if has cmd 'A' || has cmd 'B' || has cmd 'C' then
      return changedError first (bytes "not a control client")
    return outside st "terminal redraw"
  if has cmd 'A' then
    let requested := fun c => (flagValues cmd 'A').foldl (paneRequest st) (c, [])
    let change := changeClient first.state i (fun c => (requested c).1)
    let notices := (requested (flags c)).2
    return { change := first.next change, events := after, output := notices.map (i, ·) }
  if has cmd 'B' then
    let requests := flagValues cmd 'B'
    if requests.any (fun request => (parseSubscriptionRequest request).isSome) then
      return outside st "subscription timer"
    let change := changeClient first.state i (fun c => requests.foldl subscriptionRequest c)
    return { change := first.next change, events := after }
  if let some raw := flag cmd 'C' then
    let err := fun message => changedError first (bytes message)
    let some request := parseSize raw | return err "bad size argument"
    let size := match request with
      | .terminal s => some s
      | .window _ s => s
    if size.any (!validSize ·) then return err "size too small or too big"
    let change := first.next (changeClient first.state i (fun c => setSize c request))
    match planResize g change.state (change.state.windows.map Window.id) with
    | .error reason => return outside st reason
    | .ok plan =>
      let (last, ev) := applyResizePlan change.state plan (some g)
      return { change := change.next last, events := events ev ++ after, appliedSizes := plan.map Prod.fst }
  if has cmd 'S' || !(has cmd 'F' || has cmd 'f') then return outside st "terminal redraw"
  return { change := first, events := after }


def newest (st : State) (sid : Nat) (unattached : Bool := false) : Option Nat :=
  let candidates := st.sessions.filter (fun s => s.id != sid && (!unattached || s.attached == 0))
  (candidates.foldl (fun best s =>
    if best.any (fun b => b.activity >= s.activity) then best else some s) none).map Session.id

def sessionDisposition (g : Given) (st : State) (sid : Nat) : Option Nat × Option Nat :=
  let mode := Sessions.optionNumber g st (.session sid) "detach-on-destroy"
  let next := if mode == 0 then newest st sid
    else if mode == 2 then newest st sid true
    else if mode == 3 || mode == 4 then advance (st.sessions.map Session.id) sid (mode == 3)
    else none
  let next := next.filter (· != sid)
  (next, if next.isNone && (mode == 1 || mode == 2) then newest st sid else none)

def disposeClient (sid : Nat) (primary fallback : Option Nat) (c : Client) : Option Client :=
  if c.session == some sid then
    (primary.orElse (fun _ => if clientHas c "no-detach-on-destroy" then fallback else none)).map
      (fun id => { c with session := some id, lastSession := none, focused := true })
  else some { c with lastSession := c.lastSession.filter (· != sid) }

theorem dispose_properties {sid : Nat} {primary fallback : Option Nat} {old c : Client}
    (h : disposeClient sid primary fallback old = some c) :
    (c.session = old.session ∧ old.session ≠ some sid ∧ c.lastSession = old.lastSession.filter (· != sid)) ∨
    (c.lastSession = none ∧ ∃ k, c.session = some k ∧ (primary = some k ∨ fallback = some k)) := by
  unfold disposeClient at h
  split at h
  · rename_i attached
    cases hp : primary with
    | some id =>
      simp [hp] at h
      subst c
      exact Or.inr ⟨rfl, id, rfl, Or.inl rfl⟩
    | none =>
      by_cases flag : clientHas old "no-detach-on-destroy" = true
      · cases hf : fallback with
        | none => simp [hp, flag, hf] at h
        | some id =>
          simp [hp, flag, hf] at h
          subst c
          exact Or.inr ⟨rfl, id, rfl, Or.inr rfl⟩
      · simp [hp, flag] at h
  · rename_i detached
    cases h
    exact Or.inl ⟨rfl, by simpa using detached, rfl⟩

def survivingId (st : State) (sid : Nat) (candidate : Option Nat) : Option Nat :=
  candidate.filter (fun id => id != sid && (sessionById st id).isSome)

theorem survivingId_live {st : State} {sid : Nat} {candidate : Option Nat} {k : Nat}
    (h : survivingId st sid candidate = some k) :
    ∃ s ∈ keepSessions st (· != sid), s.id = k := by
  have ok := (Option.filter_eq_some_iff.mp h).2
  have diff : (k != sid) = true := by
    cases h : (k != sid) <;> simp_all
  cases found : sessionById st k with
  | none => simp [found] at ok
  | some s =>
    have same : s.id = k := by simpa [sessionById] using List.find?_some found
    exact ⟨s, List.mem_filter.mpr ⟨List.mem_of_find?_eq_some found, same ▸ diff⟩, same⟩

def sessionDisposer (g : Given) (st : State) (sid : Nat) : Client → Option Client :=
  let (primary, fallback) := sessionDisposition g st sid
  disposeClient sid (survivingId st sid primary) (survivingId st sid fallback)

def pendingSessionExit (c : Client) : Bool :=
  c.accessExit == some [] || (c.accessExit.isSome && c.session.isNone && c.detachNoticePending)

def detachExit (c : Client) : Bool :=
  c.accessExit == some [] && c.exitDetach

def exitLine (c : Client) (message : Bytes) : Bytes :=
  if detachExit c then bytes "detached (from session " ++ c.exitSession ++ bytes ")" else message

def sessionExit (c : Client) : Client :=
  { c with session := none, lastSession := none, accessExit := some (c.accessExit.getD []),
           returnCode := 0, countedExit := true, detachNoticePending := true }

def dispositionClients (g : Given) (st : State) (sid : Nat) (deferExit : Bool) : List Client :=
  st.clients.filterMap fun c =>
    (sessionDisposer g st sid c).orElse fun _ =>
      if deferExit then some (sessionExit c) else none

def exitingClient (after : State) (keepSession : Bool) (c : Client) : Client :=
  { sessionExit c with
    session := c.session.filter (fun id => keepSession && (sessionById after id).isSome)
    detachNoticePending := c.session.isSome
    exitDetach := keepSession || c.exitDetach
    exitSession := if keepSession && !c.exitDetach then
      ((c.session.bind (sessionById after)).map Session.name).getD [] else c.exitSession }

def restoreExitingClients (before after : State) (keepSession : Bool) : Change after :=
  let retained := fun old : Client => after.clients.find? fun c => c.created == old.created && c.name == old.name
  let departing := exitingClient after keepSession
  let restored := putClients after (before.clients.map fun c => (retained c).getD (departing c))
    (by
      intro wf c hc sid attached
      obtain ⟨old, _, rfl⟩ := List.mem_map.mp hc
      cases found : retained old with
      | none =>
        have live : (sessionById after sid).isSome = true := by
          have filtered : old.session.filter
              (fun id => keepSession && (sessionById after id).isSome) = some sid := by
            simpa [found, departing, exitingClient] using attached
          exact (Bool.and_eq_true_iff.mp (Option.filter_eq_some_iff.mp filtered).2).2
        cases foundSession : sessionById after sid with
        | none => simp [foundSession] at live
        | some s => exact ⟨s, List.mem_of_find?_eq_some foundSession, by simpa [sessionById] using List.find?_some foundSession⟩
      | some live =>
        apply wf.clientSessions live (List.mem_of_find?_eq_some found) sid
        simpa [found] using attached)
    (by
      intro _ wf c hc sid last
      obtain ⟨old, _, rfl⟩ := List.mem_map.mp hc
      cases found : retained old with
      | none => simp [found, departing, exitingClient, sessionExit] at last
      | some live =>
        apply wf.lastSessions live (List.mem_of_find?_eq_some found) sid
        simpa [found] using last)
  { restored with
    state := { restored.state with clock := max before.clock after.clock }
    wellFormed := fun wf =>
      let live := restored.wellFormed wf
      { live with optionsMatch := { live.optionsMatch with } }
    clientsWF := fun wf counts =>
      let live := restored.clientsWF wf counts
      ⟨live.lastSessions, live.counts⟩
    groupsPreserved := restored.groupsPreserved }

def scheduleSessionExits (g : Given) (name : Bytes) {st : State} (result : Result st) : Result st :=
  if g.deferWindowSizes && (name == bytes "detach-client" || name == bytes "kill-session") &&
      result.status == .ok && result.change.state.clients.length < st.clients.length then
    let restored := restoreExitingClients st result.change.state (name == bytes "detach-client")
    { result with change := result.change.next restored, output := [] }
  else result

def touchDispositionSession (state : State) (id : Nat) : State :=
  { state with clock := state.clock + 1, sessions := state.sessions.map fun s =>
      if s.id == id then { s with activity := state.clock + 1 } else s }

def finishDisposition (st : State) : State :=
  recount { st with clients := st.clients.map fun c =>
    { c with lastSession := c.lastSession.filter (st.sessions.map Session.id).contains } }

def disposeSessionClients (g : Given) (st : State) (sid : Nat) (deferExit : Bool := false) :
    State × Nat :=
  let dispose := sessionDisposer g st sid
  let moved := st.clients.filterMap fun c =>
    if c.session == some sid then (dispose c).bind Client.session |>.map (c, ·) else none
  let edited := recount { st with clients := dispositionClients g st sid deferExit }
  let next := moved.foldl (fun state (_, id) => touchDispositionSession state id) edited
  (next, moved.length)

def killOne (st : State) (sid : Nat) (primary fallback : Option Nat) : Change st :=
  let p := survivingId st sid primary
  let f := survivingId st sid fallback
  prune st (· != sid) (st.clients.filterMap (disposeClient sid p f))
    (by
      intro wf c hc k hk
      obtain ⟨old, ho, edit⟩ := List.mem_filterMap.mp hc
      rcases dispose_properties edit with ⟨same, diff, _⟩ | ⟨_, j, eq, new⟩
      · have ref := same.symm.trans hk
        obtain ⟨s, hs, hid⟩ := wf.clientSessions old ho k ref
        exact ⟨s, List.mem_filter.mpr ⟨hs, by
          have different : k ≠ sid := fun eq => diff (eq ▸ ref)
          simp [hid, different]⟩, hid⟩
      · have equal : j = k := Option.some.inj (eq.symm.trans hk)
        subst j
        exact new.elim survivingId_live survivingId_live)
    (by
      intro _ wf c hc k hk
      obtain ⟨old, ho, edit⟩ := List.mem_filterMap.mp hc
      rcases dispose_properties edit with ⟨_, _, last⟩ | ⟨last, _⟩
      · have pair := Option.filter_eq_some_iff.mp (last.symm.trans hk)
        obtain ⟨s, hs, equal⟩ := List.mem_map.mp (wf.lastSessions old ho k pair.1)
        exact List.mem_map.mpr ⟨s, List.mem_filter.mpr ⟨hs, equal ▸ pair.2⟩, equal⟩
      · simp [last] at hk)

def killSelected (g : Given) (st : State) (filter : Option Bytes)
    (candidates : List Nat) : List (Nat × Client) → Except String
      (Change st × List Bytes × List (Nat × Bytes))
  | original => go st original candidates
where
  go (state : State) (original : List (Nat × Client)) (ids : List Nat) :
      Except String (Change state × List Bytes × List (Nat × Bytes)) :=
    match ids with
    | [] => .ok (unchanged state, [], [])
    | sid :: rest => do
      let some s := sessionById state sid | go state original rest
      if let some input := filter then
        let target := Sessions.sessionScope s
        let some expanded := expandFor g state {} target input | throw "format expansion"
        if !Sessions.formatTrue expanded then return ← go state original rest
      let (primary, fallback) := sessionDisposition g state sid
      let dispose := sessionDisposer g state sid
      let gone := original.filter fun (_, c) => (dispose c).isNone
      let moved := original.filterMap fun (_, c) =>
        if c.session == some sid then (dispose c).bind (fun next => next.session.map (c, ·)) else none
      let original := original.filterMap fun (i, c) => (dispose c).map (i, ·)
      let dropped := killOne state sid primary fallback
      let change := moved.foldl (fun (acc : Change state) (c, destination) =>
        acc.next (updateSession g acc.state destination c none false true)) dropped
      let (tail, ev, out) ← go change.state original rest
      let killed := (Sessions.destroySession state s).2
      let groupEvent := if s.group.isSome then ["session-removed-from-group"] else []
      return (change.next tail,
        events (moved.map (fun _ => "client-session-changed") ++ killed.take 1 ++ groupEvent ++
          killed.drop 1 ++ gone.map (fun _ => "client-closed")) ++ ev,
        gone.map (fun (i, _) => (i, bytes "%exit")) ++ out)

def destroysUnattached (g : Given) (st : State) (s : Session) : Bool :=
  if s.attached != 0 then false else eligibleUnattached g st s

def autoDestroy (g : Given) (st : State) : Bool :=
  st.sessions.any (destroysUnattached g st)

def sweepUnattached (g : Given) (st : State) (rows : List (Nat × Client)) :
    List Nat → Except String (Change st × List Bytes × List (Nat × Bytes) × List (State × Session))
  | [] => .ok (unchanged st, [], [], [])
  | sid :: rest => do
    let some session := sessionById st sid | sweepUnattached g st rows rest
    if !destroysUnattached g st session then return ← sweepUnattached g st rows rest
    let (removed, notices, exits) ← killSelected g st none [sid] rows
    let kept := rows.filterMap fun (i, c) => (sessionDisposer g st sid c).map (i, ·)
    let (tail, later, laterExits, visits) ← sweepUnattached g removed.state kept rest
    return (removed.next tail, notices ++ later, exits ++ laterExits, (st, session) :: visits)

def walkSkipFailure : String := "unattached sweep walk skips a session"

def walkSkips (visits : List (State × Session)) : Bool :=
  (visits.zip visits.tail).any fun ((before, first), (_, second)) =>
    let ids := before.sessions.map Session.id
    ((ids.zip ids.tail).drop 1).contains (first.id, second.id)

def indexedSurvivors (before after : State) : List (Nat × Client) :=
  after.clients.zipIdx.map fun (c, i) =>
    let old := before.clients.zipIdx.find? (fun row => row.1.created == c.created && row.1.name == c.name)
    ((old.map Prod.snd).getD i, c)

def resizeSettled (g : Given) (first : Change st) (ev : List Bytes) (out : List (Nat × Bytes) := [])
    (current : Option FindState := none) : Result st :=
  if g.deferWindowSizes then { change := first, current, events := ev, output := out }
  else
    match planResize g first.state (first.state.windows.map Window.id) with
    | .error reason => outside st reason
    | .ok plan =>
      let immediate := plan.filter (fun (id, _) => manualSize g first.state id)
      let deferred := plan.filter (fun (id, _) => !manualSize g first.state id)
      let (last, sized) := applyResizePlan first.state immediate (some g)
      { change := first.next last, current, events := ev ++ events sized, output := out
        deferredSizes := some deferred, appliedSizes := immediate.map Prod.fst }

def settle (g : Given) (first : Change st) (ev : List Bytes) (out : List (Nat × Bytes) := [])
    (current : Option FindState := none) : Result st :=
  if autoDestroy g first.state then
    let ids := first.state.sessions.map Session.id
    let rows := indexedSurvivors st first.state
    match sweepUnattached g first.state rows ids with
    | .error reason => outside st reason
    | .ok (removed, notices, exits, visits) =>
      if walkSkips visits then outside st walkSkipFailure else
      let result := resizeSettled g (first.next removed) (ev ++ notices) (out ++ exits) current
      { result with removals := visits }
  else resizeSettled g first ev out current

def settleKill (g : Given) (first : Change st) (ev : List Bytes) (out : List (Nat × Bytes)) :
    Result st :=
  if autoDestroy g first.state then outside st "destroy-unattached"
  else resizeSettled g first ev out

def attach (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Result st := Id.run do
  if st.sessions.isEmpty then return fail st (bytes "no sessions")
  let some i := inv.client |
    let resolved := sessionTarget g st inv cmd false
    let .ok target := resolved | return failedResolution st resolved
    let some sid := target.session | return outside st "target session unavailable"
    if entryName cmd == bytes "new-session" then
      if let some cwd := flag cmd 'c' then
        let some value := expandFor g st inv target cwd | return outside st "format expansion"
        let edit := updateSession g st sid default (some value) false false
        return changedError edit (bytes "open terminal failed: not a terminal")
    return fail st (bytes "open terminal failed: not a terminal")
  let some c := st.clients[i]? | return success (unchanged st)
  if !c.control then return outside st "attach terminal"
  if (c.environment.lookup (bytes "TMUX")).any (!·.isEmpty) &&
      (st.windows.any fun w => w.panes.any (·.tty == c.tty)) then
    return fail st (bytes "sessions should be nested with care, unset $TMUX to force")
  let resolved := sessionTarget g st inv cmd false
  let .ok target := resolved | return failedResolution st resolved
  let some sid := target.session | return outside st "target session unavailable"
  let (selected, selectionEvents) := selectDestination st sid target
  let cwd := flag cmd 'c'
  let cwdValue := cwd.bind (expandFor g selected.state inv target)
  if cwd.isSome && cwdValue.isNone then return outside st "format expansion"
  let cd := updateSession g selected.state sid c cwdValue false false
  let configured := (flag cmd 'f').elim c (applyFlags c)
  let changeFlags := changeClient cd.state i (fun old => (flag cmd 'f').elim old (applyFlags old))
  let first := (selected.next cd).next changeFlags
  if has cmd 'r' && clientHas configured "read-only" && !c.serverOwner then
    return changedError first (bytes "client is read-only") selectionEvents
  let ro := if has cmd 'r' then changeClient first.state i (fun old => setReadonly old true) else unchanged first.state
  let first := first.next ro
  let moved := first.next (setSession g first.state i sid true)
  let touched := moved.next (updateSession g moved.state sid configured none (!has cmd 'E') true)
  let peer := fun (row : Client × Nat) => row.2 != i && row.1.session == some sid &&
    (has cmd 'd' || has cmd 'x')
  let output := (touched.state.clients.zipIdx.filter peer).map (fun (_, j) => (j, bytes "%exit"))
  let detached := touched.next (retainClients touched.state (fun row => !peer row))
  let selectedTarget := if target.link.isSome then some target else none
  settle g detached (selectionEvents ++ events (["client-session-changed"] ++
    (if c.session.isNone then ["client-attached"] else []) ++
    output.flatMap (fun _ => ["client-detached", "client-closed"]))) output selectedTarget

def newSessionAttachCommand (cmd : Parse.Cmd) (destination : Bytes) : Parse.Cmd :=
  match cmd with
  | .mk entry line group _ _ =>
    let flags := [('c', 'c'), ('D', 'd'), ('X', 'x'), ('E', 'E'), ('f', 'f')].filterMap
      fun (old, new) => (Sessions.flagUse cmd old).map (Parse.Args.ascii new, ·)
    .mk entry line group ((Parse.Args.ascii 't', ⟨1, false, [destination]⟩) :: flags) []

def attachExisting (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (destination : Session) : Result st :=
  if has cmd 'X' && (callingClient st inv).any (fun _ => st.clients.any fun c =>
      c.session == some destination.id && !c.control) then outside st "attach terminal parent signal"
  else attach g st inv (newSessionAttachCommand cmd destination.name)

def switch (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (keyTables : Option (List Bytes) := none) : Result st := Id.run do
  let looked := lookupClient g st inv (flag cmd 'c')
  let .ok (i, tc) := looked | return failedLookup st looked
  let resolved := sessionTarget g st inv cmd true
  let .ok target := resolved | return failedResolution st resolved
  let caller := callingClient st inv
  if !tc.control then return outside st "switch terminal client"
  if has cmd 'r' && clientHas tc "read-only" && !(caller.any Client.serverOwner) then
    return fail st (bytes "client is read-only")
  let changed := if has cmd 'r' then changeClient st i (fun old =>
    setReadonly old (!clientHas old "read-only")) else unchanged st
  if let some table := flag cmd 'T' then
    if !keyTableExists st table keyTables then
      return changedError changed (bytes "table " ++ table ++ bytes " doesn't exist")
    return success (changed.next (changeClient changed.state i (fun c => { c with keyTable := table })))
  let some sort := sortOf cmd | return changedError changed (bytes "invalid sort order")
  let next := has cmd 'n'
  let prev := has cmd 'p' && !next
  let last := has cmd 'l' && !next && !prev
  let nav := next || prev || last
  let order := sessionOrder changed.state sort (has cmd 'r')
  let sid := if next || prev then tc.session.bind (fun id => advance order id prev)
    else if last then tc.lastSession.filter (fun id => (sessionById st id).isSome)
    else target.session
  let some sid := sid |
    if nav then
      return changedError changed (bytes (if next then "can't find next session"
        else if prev then "can't find previous session" else "can't find last session"))
    else return outside st "target session unavailable"
  if !nav && caller.isNone then return success changed
  let (selection, selected) := if nav then (unchanged changed.state, []) else selectDestination changed.state sid target
  let first := changed.next selection
  let moved := first.next (setSession g first.state i sid false)
  let touched := moved.next (updateSession g moved.state sid tc none (!has cmd 'E') true)
  let context := if nav || target.link.isNone then none else
    (sessionById touched.state sid).map (Sessions.fromCurrent touched.state)
  settle g touched (selected ++ events ["client-session-changed"]) [] context

def detach (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Result st := Id.run do
  let looked := lookupClient g st inv (flag cmd 't')
  let .ok (i, _) := looked | return failedLookup st looked
  let resolved := if has cmd 's' then
    Sessions.resolve g st inv (flag cmd 's') .session { canFail := true } else .ok {}
  let .ok source := resolved | return failedResolution st resolved
  let source := source.session
  if (callingClient st inv).any (fun c => clientHas c "read-only") &&
      (has cmd 's' || has cmd 'a' || inv.client != some i) then
    return fail st (bytes "client is read-only")
  if has cmd 's' && source.isNone then return success (unchanged st)
  let remove := fun (row : Client × Nat) => row.1.accessExit.isNone &&
    if has cmd 's' then row.1.session == source
    else if has cmd 'a' then row.1.session.isSome && row.2 != i
    else row.2 == i
  let gone := st.clients.zipIdx.filter remove
  if has cmd 'E' then
    if (Parse.Lex.cString ((flag cmd 'E').getD [])).isEmpty then
      return success (unchanged st)
    return outside st "detach shell command"
  if has cmd 'P' && gone.any (!·.1.control) then
    return outside st "detach terminal parent signal"
  let change := retainClients st (fun row => !remove row)
  let ev := events (gone.flatMap (fun _ => ["client-detached", "client-closed"]))
  let out := gone.map fun (_, j) => (j, bytes "%exit")
  if g.deferWindowSizes then resizeSettled g change ev out else settle g change ev out

def killSession (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Result st := Id.run do
  let resolved := Sessions.resolve g st inv (flag cmd 't') .session
  let .ok target := resolved | return failed st (Sessions.finish (resolved.map (fun _ => Sessions.ok st)))
  if has cmd 'f' && (!has cmd 'a' || has cmd 'C') then return fail st (bytes "-f only valid with -a")
  let some s := target.session.bind (sessionById st) | return outside st "target session unavailable"
  if has cmd 'C' then
    let clear := mapSessions st (fun row => if row.id == s.id then { row with linkAlerts := [] } else row)
      (by intro row; split <;> rfl) (by intro row; split <;> rfl) (by intro row; split <;> rfl)
      (by intro row _ v; split; exact ⟨v.linkOrder, v.currentLink, v.lastWindows⟩; exact v)
      (by intro row; split <;> rfl) (by intro row; split <;> rfl) (by intro row; split <;> rfl)
    return success clear
  let ids :=
    if has cmd 'a' then (st.sessions.filter (·.id != s.id)).map Session.id
    else if has cmd 'g' && s.group.isSome then
      (sortBy (fun a b => a.groupPosition ≤ b.groupPosition) (st.sessions.filter (·.group == s.group))).map Session.id
    else [s.id]
  match killSelected g st (flag cmd 'f') ids (st.clients.zipIdx.map Prod.swap) with
  | .error reason => return outside st reason
  | .ok (change, ev, out) => return settleKill g change ev out

def killServer (st : State) : Result st :=
  { change := clear st, events := events ["server-exited"]
    output := st.clients.zipIdx.filterMap fun (c, i) => if c.control then some (i, bytes "%exit") else none }

def terminalCommand (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : String) : Result st :=
  if ["lock-client", "suspend-client", "command-prompt", "confirm-before"].contains name then
    match lookupClient g st inv (flag cmd 't') with
    | .ok _ => outside st name
    | .error error => fail st error
  else if name == "lock-session" then
    match Sessions.resolve g st inv (flag cmd 't') .session with
    | .ok _ => outside st name
    | .error error => failed st error
  else if name == "choose-client" then
    match Sessions.resolve g st inv (flag cmd 't') .pane with
    | .error step => failed st step
    | .ok _ =>
      if (sortOf cmd).isNone then fail st (bytes "invalid sort order")
      else if st.clients.any (·.session.isSome) then outside st name
      else success (unchanged st)
  else outside st name

def handles (name : Bytes) : Bool :=
  ["attach-session", "new-session", "switch-client", "detach-client", "list-clients", "refresh-client",
    "kill-server", "start-server", "list-commands", "kill-session", "suspend-client",
    "lock-client", "lock-session", "lock-server", "choose-client", "show-messages",
    "command-prompt", "confirm-before"].any (fun s => bytes s == name)

def readOnlyCommand (name : Bytes) : Bool :=
  ["attach-session", "switch-client", "detach-client", "list-clients", "list-commands"].any (fun s => bytes s == name)

def runDetailed (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (keyTables : Option (List Bytes) := none) : Option (Result st) :=
  let name := Sessions.entryName cmd
  if !handles name then none
  else if name != bytes "start-server" &&
      ((callingClient st inv).any (fun c => !c.control && clientHas c "read-only") && !readOnlyCommand name) then
    some (fail st (bytes "client is read-only"))
  else
    let queue := queueClient g st inv
    some (match (String.fromUTF8? (ByteArray.mk name.toArray)).getD "" with
    | "attach-session" => attach g st inv cmd
    | "new-session" =>
      (Sessions.newSessionAttachTarget g st inv cmd).elim (outside st "new-session creation")
        (attachExisting g st inv cmd)
    | "switch-client" => switch g st queue cmd keyTables
    | "detach-client" => detach g st queue cmd
    | "list-clients" => listClients g st queue cmd
    | "refresh-client" => refresh g st queue cmd
    | "kill-session" => killSession g st inv cmd
    | "kill-server" => killServer st
    | "start-server" => success (unchanged st)
    | "list-commands" => listCommands g st queue cmd
    | "show-messages" =>
      if has cmd 'J' then outside st "server jobs"
      else if has cmd 'T' && st.clients.all Client.control then success (unchanged st)
      else outside st "server message log or terminals"
    | name => terminalCommand g st queue cmd name)

def run (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option Step :=
  (runDetailed g st inv cmd).map (·.step inv)

end Tmuxspec.Server.Clients
