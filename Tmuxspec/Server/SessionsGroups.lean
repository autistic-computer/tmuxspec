import Tmuxspec.Server.Sessions
import Tmuxspec.Server.Groups

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

abbrev GroupEventRenderer := Groups.Event → Bytes

def groupEventName : GroupEventRenderer := bytes ∘ Groups.Event.name

def groupStep (st : State) (events : List Groups.Event) (render : GroupEventRenderer := groupEventName) : Step :=
  { state := st, events := events.map render }

def replacedLinkEvents (sid : Nat) (victim : Option Winlink) (names : List String) :
    List Groups.Event :=
  victim.toList.flatMap fun link =>
    [.unlinked sid link] ++ if names.contains "window-closed" then [.closed link.window] else []

def spawnEvents (before : Session) (link : Winlink) (pid : Nat) (names : List String) :
    List Groups.Event :=
  replacedLinkEvents before.id (linkAt before link.index) names ++
    [.paneCreated before.id link pid] ++
    (if names.contains "session-window-changed" then
      [.selected before.id link (linkAt before before.current)] else []) ++
    [.created link.window, .linked before.id link]

structure GroupTarget where
  name : Bytes
  stem : Bytes
  initialMember : Option Nat := none

def newSessionGroupTarget (st : State) (arg : Bytes) (target : Find.FindState) :
    CommandM GroupTarget := do
  if let some session := target.session.bind (sessionById st) then
    if let some name := session.group then return ⟨name, name, none⟩
    else return ⟨session.name, session.name, some session.id⟩
  if !(Groups.members st arg).isEmpty then return ⟨arg, arg, none⟩
  if !validName (fun _ => none) arg then
    throw (failure st (some (bytes "invalid session group name: " ++ arg)))
  return ⟨arg, clean arg, none⟩

def prefixedName (st : State) (stem : Bytes) : Nat × Bytes :=
  let candidate (id : Nat) := stem ++ [45] ++ numbered id
  let offset := (List.range (st.sessions.length + 1)).find? fun offset =>
    (sessionByName st (candidate (st.nextSession + offset))).isNone
  let id := st.nextSession + offset.getD st.sessions.length
  (id, candidate id)

def joinSessionGroup (st : State) (sid : Nat) (group : GroupTarget) :
    State × List Groups.Event :=
  let (st, first) := group.initialMember.elim (st, []) fun member =>
    Groups.appendMemberId st member group.name
  let (st, second) := Groups.appendMemberId st sid group.name
  let (st, synced) := Groups.syncTo st sid
  let selected := ((sessionById st sid).bind fun s =>
    s.links.head?.map fun l => Groups.selectSlot st s l.index).getD (st, [])
  (selected.1, first ++ second ++ synced ++ selected.2)

def createGroupedSession (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (group : GroupTarget) (id : Nat) (name : Bytes) (size : Option Bytes)
    (render : GroupEventRenderer := groupEventName) (target : Option Session := none) : CommandM Step := do
  let (sessionPath, panePath) ← sessionDirectories g original inv cmd target
  let environment := newSessionEnvironment g original inv cmd
  let (st, session) := allocateSession original id name size sessionPath environment
  let (st, _, created, events) ← (spawnWindow g st session (newSessionWindowRequest g original inv cmd panePath)).mapError
    fun failed => { failed with state := discardSessionTree failed.state id }
  let (st, joined) := joinSessionGroup st id group
  let s ← require st (sessionById st id)
  let link ← require st (linkAt s s.current)
  let (change, attached) := Clients.attachNewSession g st inv cmd id
  let st := change.state
  let step := groupStep st (spawnEvents session created original.nextPane events ++ joined ++
    [.sessionCreated id] ++ attached.map Groups.Event.hook ++ [.hook "after-new-session"]) render
  let step := { step with current := if has cmd 'd' then none else some (fromLink st s link) }
  printNewSessionResult g original inv cmd (windowScope st s link) step

def checkGroupedSessionName (st : State) (cmd : Parse.Cmd) (target : Find.FindState)
    (name : Option Bytes) : CommandM Unit :=
  let existing := name.elim (target.session.bind (sessionById st)) (sessionByName st)
  if has cmd 'A' && existing.isSome then .error (outside st "new-session -A attach")
  else if let some name := name then
    if existing.isSome then .error (failure st (some (bytes "duplicate session: " ++ name)))
    else .ok ()
  else .ok ()

def groupCreationOptions (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (targetArg : Bytes) (target : Find.FindState) (name : Option Bytes)
    (render : GroupEventRenderer := groupEventName) : CommandM Step := do
  let group ← newSessionGroupTarget st targetArg target
  let client := inv.client.bind (st.clients[·]?)
  if !has cmd 'd' && client.any (!·.control) then throw (outside st "attach terminal")
  let size ← sessionDimensions g st cmd inv
  let (id, name) := name.elim (prefixedName st group.stem) (st.nextSession, ·)
  createGroupedSession g st inv cmd group id name size render (target.session.bind (sessionById st))

def newGroupedSession (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (targetArg : Bytes) (render : GroupEventRenderer := groupEventName) : Step :=
  atomicOutside original (finish (do
    let target ← resolve g original inv (some targetArg) .session { canFail := true }
    if !(positionals cmd).isEmpty || has cmd 'n' then
      throw (error original "command or window name given with target")
    let name ← useName g original inv {} (flag cmd 's') "session"
    checkGroupedSessionName original cmd target name
    groupCreationOptions g original inv cmd targetArg target name render))

def clearSessionAlerts (st : State) (s : Session) : State :=
  replaceSession st { s with linkAlerts := [] }

def killGroupedSession (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (render : GroupEventRenderer := groupEventName) : Step :=
  atomicOutside st (finish (do
    let target ← resolve g st inv (flag cmd 't') .session
    if has cmd 'f' && (!has cmd 'a' || has cmd 'C') then
      throw (error st "-f only valid with -a")
    let s ← resolvedSession st target
    if has cmd 'C' then return ok (clearSessionAlerts st s)
    if !has cmd 'a' && has cmd 'g' then
      let (state, events) ← Groups.destroyGroup st s
      return groupStep state events render
    let candidates := if has cmd 'a' then st.sessions.filter (·.id != s.id) else [s]
    let (state, events) ← candidates.foldlM (fun (state, events) victim => do
      let matching ← matchesFilter g state {} (sessionScope victim) (flag cmd 'f')
      if !matching then return (state, events)
      let (state, emitted) ← Groups.destroyCandidate none state victim.id
      return (state, events ++ emitted)) (st, [])
    return groupStep state events render))

def groupedNewSlot (st : State) (s : Session) (target : Find.FindState) (cmd : Parse.Cmd)
    (scanned : Bool) : State × Session × Option Nat :=
  let idx := targetIndex target
  let anchor := if scanned then none else target.link.bind (fun l => linkAt s l.index)
  if has cmd 'a' || has cmd 'b' then
    match Groups.shuffleLinks st s anchor (has cmd 'b') with
    | some (st, s, index, _) => (st, s, some index)
    | none => (st, s, idx)
  else (st, s, idx)

def groupedSpawnMetadata (st : State) (s : Session) (idx : Option Nat)
    (overwrite : Bool) : State × Session :=
  if overwrite then
    let s := { s with linkAlerts := s.linkAlerts.filter (fun pair => some pair.1 != idx) }
    (replaceSession st s, s)
  else (st, s)

def finishGroupedSpawn (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (st : State) (s : Session) (link : Winlink) (events : List Groups.Event)
    (render : GroupEventRenderer := groupEventName) : CommandM Step := do
  let (st, synced) := Groups.syncFrom st s.id
  let atLink := fromLink st s link
  let step := groupStep st (events ++ synced ++ [.hook "after-new-window"]) render
  let current := if !has cmd 'd' || s.current == link.index then some atLink else none
  printResult g (withTargetClient g original inv) cmd atLink { step with current }
    "#{session_name}:#{window_index}.#{pane_index}"

def prepareGroupedSpawn (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (target : Find.FindState) (name : Option Bytes) (scanned : Bool)
    (path : Option Bytes := none) : State × Session × SpawnRequest :=
  let (st, s, idx) := groupedNewSlot original s target cmd scanned
  let (st, s) := groupedSpawnMetadata st s idx (has cmd 'k')
  let rq := newWindowRequest g original st inv cmd s idx name path
  (st, s, rq)

def spawnGroupedWindow (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (target : Find.FindState) (name : Option Bytes) (scanned : Bool)
    (render : GroupEventRenderer := groupEventName) : CommandM Step := do
  let path ← expandDirectory g original inv (sessionScope s) (flag cmd 'c')
  let (prepared, old, rq) := prepareGroupedSpawn g original inv cmd s target name scanned path
  let (st, s, link, events) ← spawnWindow g prepared old rq
  finishGroupedSpawn g original inv cmd st s link (spawnEvents old link prepared.nextPane events) render

def newGroupedWindowBody (g : Given) (original : State) (inv : Invocation)
    (cmd : Parse.Cmd) (s : Session) (target : Find.FindState)
    (render : GroupEventRenderer := groupEventName) : CommandM Step := do
  let name ← useName g original inv (sessionScope s) (flag cmd 'n') "window"
  let (existing, scanned) ← existingWindow g original inv cmd s (targetIndex target) name
  match existing with
  | some link =>
    if has cmd 'd' then return ok original
    let (st, events) := Groups.selectSlot original s link.index
    return recalculateSizes g (groupStep st events render)
  | none => spawnGroupedWindow g original inv cmd s target name scanned render

def newGroupedWindow (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (render : GroupEventRenderer := groupEventName) : Step :=
  atomicOutside original (finish (do
    let target ← resolve g original inv (flag cmd 't') .window { windowIndex := true }
    let argv := positionals cmd
    if has cmd 'E' && !argv.isEmpty && argv != [[]] then
      throw (error original "command cannot be given for empty pane")
    let s ← resolvedSession original target
    newGroupedWindowBody g original inv cmd s target render))


def unlinkGroupedWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (render : GroupEventRenderer := groupEventName) (dispose : Option Groups.Dispose := none) : Step :=
  recalculateSizes g (atomicOutside st (finish (do
    let target ← resolve g st inv (flag cmd 't') .window
    let s ← resolvedSession st target
    let l ← resolvedLink st s target
    if !has cmd 'k' && linkCount st l.window == (Groups.peers st s).length then
      throw (error st "window only linked to one session")
    let (st, events) ← Groups.detachLink st s l none dispose
    return groupStep st events render)))

def killGroupedOthers (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid : Nat)
    (dispose : Option Groups.Dispose := none) : Nat → State → List Groups.Event → CommandM (State × List Groups.Event)
  | 0, st, events => .ok (st, events)
  | fuel + 1, st, events => do
    let some s := sessionById st sid | return (st, events)
    let first ← (s.links.filter (·.window != wid)).findSomeM? fun link => do
      let matching ← matchesFilter g st { inv with client := none } (windowScope st s link) (flag cmd 'f')
      return if matching then some link else none
    let some link := first | return (st, events)
    let (st, emitted) ← Groups.killWindowId g st link.window false dispose
    killGroupedOthers g inv cmd sid wid dispose fuel st (events ++ emitted)

def killProtectedAliases (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (sid wid : Nat) (events : List Groups.Event)
    (dispose : Option Groups.Dispose := none) : CommandM (State × List Groups.Event) := do
  let some s := sessionById st sid | return (st, events)
  let protectedLinks := s.links.filter (·.window == wid)
  let matching ← protectedLinks.mapM fun link =>
    matchesFilter g st { inv with client := none } (windowScope st s link) (flag cmd 'f')
  if protectedLinks.length > 1 && matching.contains true then
    let (st, emitted) ← Groups.killWindowId g st wid false dispose
    return (st, events ++ emitted)
  return (st, events)

def killGroupedAllPlan (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat) (dispose : Option Groups.Dispose := none) : CommandM (State × List Groups.Event) := do
  let (st, events) ← killGroupedOthers g inv cmd s.id wid dispose s.links.length st []
  killProtectedAliases g st inv cmd s.id wid events dispose

def killGroupedAll (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (s : Session) (wid : Nat)
    (render : GroupEventRenderer := groupEventName) (dispose : Option Groups.Dispose := none) : CommandM Step := do
  if s.links.length == 1 then return ok st
  let (st, events) ← killGroupedAllPlan g st inv cmd s wid dispose
  let events := events ++
    if st.sessions.any (fun s => Groups.blockedRenumber g st s.id) then [.hook Groups.renumberFailure] else []
  let st := st.sessions.foldl (fun state s => Groups.renumberGroup g state s.id) st
  return groupStep st events render

def killGroupedWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (render : GroupEventRenderer := groupEventName) (dispose : Option Groups.Dispose := none) : Step :=
  recalculateSizes g (atomicOutside st (finish (do
    let target ← resolve g st inv (flag cmd 't') .window
    if has cmd 'f' && !has cmd 'a' then throw (error st "-f only valid with -a")
    let wid ← require st target.window
    if !has cmd 'a' then
      let (st, events) ← Groups.killWindowId g st wid true dispose
      return groupStep st events render
    let s ← resolvedSession st target
    killGroupedAll g st inv cmd s wid render dispose)))

def groupLinkSlot (st : State) (src dst : Session) (link : Winlink)
    (target : Find.FindState) (cmd : Parse.Cmd) :
    CommandM (State × Session × Option Nat × Winlink) :=
  if has cmd 'a' || has cmd 'b' then do
    let anchor := (target.link.bind fun l => linkAt dst l.index).orElse fun () => linkAt dst dst.current
    let some (st, dst', idx, rekey) := Groups.shuffleLinks st dst anchor (has cmd 'b')
      | throw (failure st none)
    return (st, dst', some idx, if src.id == dst.id then { link with index := rekey link.index } else link)
  else .ok (st, dst, targetIndex target, link)

def publishGroupedLink (st : State) (dst : Session) (link : Winlink) (idx : Nat) :
    State × List Groups.Event :=
  let victim := linkAt dst idx
  let (st, dst, removed) := victim.elim (st, dst, []) (dropLink st dst)
  let dst := insertLink dst ⟨idx, link.window⟩
  let dst := if victim.isSome then {dst with linkAlerts := dst.linkAlerts.filter (·.1 != idx)} else dst
  (replaceSession st dst, replacedLinkEvents dst.id victim removed)

def selectGroupedLink (st : State) (sid idx : Nat) (force detached : Bool) :
    State × List Groups.Event :=
  if force then ((tick st).2,
    ((sessionById st sid).bind fun s => linkAt s idx).toList.map (.selected sid · none))
  else if detached then (st, [])
  else
    match sessionById st sid with
    | none => (st, [])
    | some s => Groups.selectSlot st s idx

def attachGroupedLink (st : State) (src dst : Session) (link : Winlink) (idx : Nat)
    (detached : Bool) : State × List Groups.Event :=
  let force := (linkAt dst idx).isSome && dst.current == idx
  let (st, removed) := publishGroupedLink st dst link idx
  let (st, synced) := Groups.syncFrom st dst.id
  let st := transferMark st src link dst idx
  let (st, selected) := selectGroupedLink st dst.id idx force detached
  (st, removed ++ [.linked dst.id ⟨idx, link.window⟩] ++ synced ++ selected)

def detachRelocatedLink (st : State) (sid : Nat) (link : Winlink) (move : Bool)
    (dispose : Option Groups.Dispose := none) : CommandM (State × List Groups.Event) := do
  if !move then return (st, [])
  let src ← require st (sessionById st sid)
  let live ← require st ((linkAt src link.index).filter (·.window == link.window))
  Groups.detachLink st src live none dispose

def groupRelocationPlan (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (source : Find.FindState) (move : Bool)
    (dispose : Option Groups.Dispose := none) : CommandM (State × Nat × List Groups.Event) := do
  let src ← resolvedSession original source
  let link ← resolvedLink original src source
  let target ← resolve g original inv (flag cmd 't') .window { windowIndex := true }
  let dst ← resolvedSession original target
  let (st, dst, idx, link) ← groupLinkSlot original src dst link target cmd
  if sameGroup src dst then throw (error st "sessions are grouped")
  let base := baseIndex g st dst
  let some idx := idx.orElse (fun () => vacancy dst base true)
    | throw (failure st (some (bytes "index in use: -" ++ numbered (base + 1))))
  let victim := linkAt dst idx
  if victim.any (·.window == link.window) then
    throw (failure st (some (bytes "same index: " ++ numbered idx)))
  if victim.isSome && !has cmd 'k' then
    throw (failure st (some (bytes "index in use: " ++ numbered idx)))
  let (st, linked) := attachGroupedLink st src dst link idx (has cmd 'd')
  let (st, detached) ← detachRelocatedLink st src.id link move dispose
  return (st, src.id, linked ++ detached)

def relocateGroupedWindow (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) (render : GroupEventRenderer := groupEventName)
    (dispose : Option Groups.Dispose := none) : Step :=
  recalculateSizes g (atomicOutside original (finish (do
    let source ← resolve g original inv (flag cmd 's') .window
    if move && has cmd 'r' then
      let target ← resolve g original inv (flag cmd 't') .session { quiet := true }
      let dst ← resolvedSession original target
      return ok (Groups.renumberOne g original dst)
    let (st, sid, events) ← groupRelocationPlan g original inv cmd source move dispose
    let st := if has cmd 's' then st else Groups.renumberLocalIf g st sid
    return groupStep st events render)))

def groupedSwapSelection (st swapped : State) (src dst : Session) (l r : Winlink)
    (selectBoth : Bool) : CommandM (State × List Groups.Event) := do
  if !selectBoth then return (swapped, [])
  let s ← require st (sessionById swapped dst.id)
  let selected := Groups.selectSlot swapped s r.index
  if src.id == dst.id then return selected
  let s ← require st (sessionById selected.1 src.id)
  let changed := Groups.selectSlot selected.1 s l.index
  return (changed.1, selected.2 ++ changed.2)

def swapGroupedWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (render : GroupEventRenderer := groupEventName) : Step :=
  recalculateSizes g (finish (do
    let source ← resolve g st inv (flag cmd 's') .window { defaultMarked := true }
    let target ← resolve g st inv (flag cmd 't') .window
    let src ← resolvedSession st source
    let dst ← resolvedSession st target
    let l ← resolvedLink st src source
    let r ← resolvedLink st dst target
    if sameGroup src dst then throw (error st "can't move window, sessions are grouped")
    let hooks := automaticHook g st inv target "after-swap-window"
    if l.window == r.window then return ok st hooks
    let swapped := { swapBindings st src l dst r with marked := none }
    let mark := (trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩)
    let (after, selected) ← groupedSwapSelection st swapped src dst l r (has cmd 'd')
    let after := installMark after mark
    let (after, first) := Groups.syncFrom after src.id
    let (after, second) := if src.id == dst.id then (after, []) else Groups.syncFrom after dst.id
    return groupStep after (selected ++ first ++ second ++ hooks.map Groups.Event.hook) render))

def navigateGrouped (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) (render : GroupEventRenderer := groupEventName) : Step :=
  if has cmd 'a' && (name == bytes "next-window" || name == bytes "previous-window") then
    recalculateSizes g (finish (do
      let target ← resolve g st inv (flag cmd 't') .session
      let s ← resolvedSession st target
      let next := name == bytes "next-window"
      let some index := (nextIndex s (!next) true).filter (· != s.current)
        | throw (error st (if next then "no next window" else "no previous window"))
      let (st, selected) := Groups.selectSlot st s index
      let live := (sessionById st s.id).getD s
      return { groupStep st (selected ++ [.hook "after-select-window"]) render with
        current := some (fromCurrent st live) }))
  else
    let step := navigationRaw g st inv cmd name
    let step := if step.events.contains (bytes "session-window-changed") then
      let kind := if name == bytes "select-window" then Find.FindType.window else .session
      let target := (resolve g st inv (flag cmd 't') kind).toOption
      let win := target.bind (fun t => t.session.bind (sessionById step.state)) |>.bind fun s =>
        (linkAt s s.current).map Winlink.window
      let event := do
        let t ← target
        let sid ← t.session
        let before ← sessionById st sid
        let s ← sessionById step.state sid
        let link ← linkAt s s.current
        return Groups.Event.selected sid link (linkAt before before.current)
      { step with
        state := win.elim step.state (Groups.clearAlertsOn step.state)
        events := event.elim step.events (fun evt => render evt :: step.events.drop 1) }
      else step
    recalculateSizes g step

def groupCommand (name : Bytes) (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (render : GroupEventRenderer := groupEventName) : Option Step :=
  if name == bytes "new-session" then
    (flag cmd 't').map (fun target => newGroupedSession g st inv cmd target render)
  else if !st.sessions.any (·.group.isSome) then none
  else if name == bytes "new-window" then some (newGroupedWindow g st inv cmd render)
  else if name == bytes "kill-session" then some (killGroupedSession g st inv cmd render)
  else if name == bytes "kill-window" then some (killGroupedWindow g st inv cmd render)
  else if name == bytes "unlink-window" then some (unlinkGroupedWindow g st inv cmd render)
  else if name == bytes "link-window" then some (relocateGroupedWindow g st inv cmd false render)
  else if name == bytes "move-window" then some (relocateGroupedWindow g st inv cmd true render)
  else if name == bytes "swap-window" then some (swapGroupedWindow g st inv cmd render)
  else if (["select-window", "next-window", "previous-window", "last-window"].map bytes).contains name then
    some (navigateGrouped g st inv cmd name render)
  else none

def rawWithGroups (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option Step :=
  let name := entryName cmd
  (groupCommand name g st inv cmd).orElse fun () => (command name).map (· g st inv cmd)

def renameEvent (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) (session : Bool) : Option Groups.Event := do
  let t ← (resolve g st inv (flag cmd 't') (if session then .session else .window)).toOption
  if session then
    let id ← t.session
    let s ← sessionById st id
    let renamed ← sessionById after id
    return .renamed true id s.name renamed.name
  else
    let id ← t.window
    let w ← windowById st id
    let renamed ← windowById after id
    return .renamed false id w.name renamed.name

def rawWithGroupEvents (render : GroupEventRenderer) (g : Given) (st : State)
    (inv : Invocation) (cmd : Parse.Cmd) : Option Step :=
  let name := entryName cmd
  (groupCommand name g st inv cmd render).orElse fun () =>
    (command name).map fun exec =>
      let step := exec g st inv cmd
      let events := step.events.map fun e =>
        if e == bytes "session-renamed" || e == bytes "window-renamed" then
          (renameEvent g st inv cmd step.state (e == bytes "session-renamed")).elim e render
        else e
      { step with events }

def checkGroupedStep (st : State) (step : Step) : CheckedStep :=
  if boundaryFault step then .error .groupedSession else .ok (atomicOutside st step)

def runWithGroupsChecked (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option CheckedStep :=
  match groupCommand (entryName cmd) g st inv cmd with
  | some step => some (checkGroupedStep st step)
  | none => (command (entryName cmd)).map fun exec => checkStep st cmd (exec g st inv cmd)

def runWithGroups (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option Step :=
  match groupCommand (entryName cmd) g st inv cmd with
  | some step => some (checkedStepValue st (checkGroupedStep st step))
  | none => run g st inv cmd

theorem runWithGroups_eq (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    runWithGroups g st inv cmd =
      match groupCommand (entryName cmd) g st inv cmd with
      | some step => some (if boundaryFault step then outside st "invariant" else atomicOutside st step)
      | none => run g st inv cmd := by
  unfold runWithGroups checkGroupedStep
  split
  · split <;> rfl
  · rfl

theorem runWithGroupsChecked_value (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    (runWithGroupsChecked g st inv cmd).map (checkedStepValue st) = runWithGroups g st inv cmd := by
  unfold runWithGroupsChecked runWithGroups run checkedStep
  split <;> simp [Option.map_map, Function.comp_def]

end Tmuxspec.Server.Sessions
