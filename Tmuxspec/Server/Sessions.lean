import Tmuxspec.Server.SessionsSpawn
import Tmuxspec.Server.SessionsCheck

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

def hasSession (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  finish (do
    let _ ← resolve g st inv (flag cmd 't') .session
    return ok st)

def renameSession (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  finish (do
    let target ← resolve g st inv (flag cmd 't') .session
    let s ← resolvedSession st target
    let name ← nameArgument g st (withTargetClient g st inv) target ((positionals cmd).headD []) "session"
    let hook := automaticHook g st inv target "after-rename-session"
    if name == s.name then return ok st hook
    if (sessionByName st name).isSome then
      throw (failure st (some (bytes "duplicate session: " ++ name)))
    return ok (insertSession (removeSession st s.id) { s with name }) ("session-renamed" :: hook))

def renameWindowState (st : State) (w : Window) (name : Bytes) : State :=
  putOption (replaceWindow st { w with name }) (.window w.id) "automatic-rename" (.number 0)

def renameWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  finish (do
    let target ← resolve g st inv (flag cmd 't') .window
    let w ← require st (target.window.bind (windowById st))
    let name ← nameArgument g st (withTargetClient g st inv) target ((positionals cmd).headD []) "window"
    let hook := automaticHook g st inv target "after-rename-window"
    return ok (renameWindowState st w name) ("window-renamed" :: hook))

def navigationRaw (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (name : Bytes) : Step :=
  finish (do
    let isSelect := name == bytes "select-window"
    let target ← resolve g st inv (flag cmd 't') (if isSelect then .window else .session)
    let s ← resolvedSession st target
    let next := name == bytes "next-window" || has cmd 'n'
    let previous := name == bytes "previous-window" || has cmd 'p'
    let last := name == bytes "last-window" || has cmd 'l'
    if next || previous || last then
      let fail := if next then "no next window" else if previous then "no previous window"
        else "no last window"
      let index := if next || previous then
        nextIndex s (!next) (has cmd 'a')
        else lastIndex s
      let some index := index.filter (· != s.current) | throw (error st fail)
      let (state, s, events) := select st s index
      return { ok state (events ++ ["after-select-window"]) with current := some (fromCurrent state s) }
    let l ← resolvedLink st s target
    let toggle := has cmd 'T' && l.index == s.current
    let index ← if toggle then
        match lastIndex s with
        | some index => pure index
        | none => throw (error st "no last window")
      else pure l.index
    let (state, s, events) := select st s index
    let changed := !events.isEmpty && (!toggle || inv.current.session == some s.id)
    return { ok state (events ++ ["after-select-window"]) with
      current := if changed then some (fromCurrent state s) else none })

def navigationAlerts (cmd : Parse.Cmd) (step : Step) : Step :=
  if step.status == .ok && has cmd 'a' then
    let window := step.current.bind (·.window)
    { step with state := window.elim step.state (Groups.clearAlertsOn step.state) }
  else step

def navigation (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (name : Bytes) : Step :=
  recalculateSizes g (navigationAlerts cmd (navigationRaw g st inv cmd name))

def selectWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  navigation g st inv cmd (bytes "select-window")

def nextWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  navigation g st inv cmd (bytes "next-window")

def previousWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  navigation g st inv cmd (bytes "previous-window")

def lastWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  navigation g st inv cmd (bytes "last-window")

def killSession (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  atomicOutside st (finish (do
    let target ← resolve g st inv (flag cmd 't') .session
    if has cmd 'f' && (!has cmd 'a' || has cmd 'C') then
      throw (error st "-f only valid with -a")
    let s ← resolvedSession st target
    if has cmd 'C' then return ok st
    if has cmd 'g' && !has cmd 'a' && s.group.isSome then
      throw (outside st "kill-session -g session group")
    let candidates := if has cmd 'a' then st.sessions.filter (·.id != s.id) else [s]
    let (state, events) ← candidates.foldlM (fun (state, events) candidate => do
      let matching ← matchesFilter g state {} (sessionScope candidate) (flag cmd 'f')
      if !matching then return (state, events)
      if dispositionNeeded state candidate then
        throw (outside state "kill-session client disposition")
      if candidate.group.isSome then throw (outside state "kill-session session group")
      let (state, emitted) := destroySession state candidate
      return (state, events ++ emitted)) (st, [])
    return ok state events))

def canKill (st : State) (wid : Nat) : CommandM Unit := do
  for s in sessionsLinking st wid do
    if s.group.isSome then throw (outside st "kill-window session group")
    if s.links.all (·.window == wid) && dispositionNeeded st s then
      throw (outside st "kill-window client disposition")

def killOthers (g : Given) (inv : Invocation) (cmd : Parse.Cmd) (sid wid : Nat) :
    Nat → State → List String → CommandM (State × List String)
  | 0, st, events => .ok (st, events)
  | fuel + 1, st, events => do
    let some s := sessionById st sid | return (st, events)
    let candidates := s.links.filter (·.window != wid)
    let firstMatching ← candidates.findSomeM? fun link => do
      let matching ← matchesFilter g st { inv with client := none } (windowScope st s link) (flag cmd 'f')
      return if matching then some link else none
    let some link := firstMatching | return (st, events)
    canKill st link.window
    let (st, emitted) := killWindowId g st link.window false
    killOthers g inv cmd sid wid fuel st (events ++ emitted)

def killWindowRaw (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  atomicOutside st (finish (do
    let target ← resolve g st inv (flag cmd 't') .window
    if has cmd 'f' && !has cmd 'a' then throw (error st "-f only valid with -a")
    if !has cmd 'a' then
      let wid ← require st target.window
      canKill st wid
      let (st, events) := killWindowId g st wid true
      return ok st events
    let s ← resolvedSession st target
    let l ← resolvedLink st s target
    if s.links.length == 1 then return ok st
    let (st, events) ← killOthers g inv cmd s.id l.window s.links.length st []
    let (st, events) ← match sessionById st s.id with
      | none => pure (st, events)
      | some s => do
        let protectedLinks := s.links.filter (·.window == l.window)
        let matching ← protectedLinks.mapM fun link =>
          matchesFilter g st { inv with client := none } (windowScope st s link) (flag cmd 'f')
        if protectedLinks.length > 1 && matching.contains true then
          canKill st l.window
          let (st, emitted) := killWindowId g st l.window false
          pure (st, events ++ emitted)
        else pure (st, events)
    let st := st.sessions.foldl (fun state s => renumberIf g state s.id) st
    return ok st events))

def killWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  recalculateSizes g (killWindowRaw g st inv cmd)

def linkCount (st : State) (wid : Nat) : Nat :=
  (st.sessions.flatMap Session.links).countP (·.window == wid)

def unlinkWindowRaw (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  finish (do
    let target ← resolve g st inv (flag cmd 't') .window
    let s ← resolvedSession st target
    let l ← resolvedLink st s target
    if s.group.isSome then throw (outside st "unlink-window session group")
    if !has cmd 'k' && linkCount st l.window == 1 then
      throw (error st "window only linked to one session")
    if s.links.length == 1 && dispositionNeeded st s then
      throw (outside st "unlink-window client disposition")
    let (st, events) := detach st s l
    return ok st events)

def unlinkWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  recalculateSizes g (unlinkWindowRaw g st inv cmd)

def sameGroup (a b : Session) : Bool := a.id != b.id && a.group.isSome && a.group == b.group

structure TrackedMark where
  origin : Nat
  link : Find.LinkRef
  window : Nat
  pane : Nat

def trackedMark (st : State) : Option TrackedMark :=
  if let some visible := st.marked then do
    let s ← sessionById st visible.session
    let link ← linkAt s visible.index
    return ⟨s.id, ⟨s.id, link.index⟩, link.window, visible.pane⟩
  else if let some mark := st.displacedMark then do
    let holder ← sessionById st mark.linkSession
    let link ← displacedLink holder mark
    return ⟨mark.session, ⟨holder.id, link.index⟩, mark.window, mark.pane⟩
  else st.sessions.findSome? fun s => do
    let (ref, wid, pane) ← s.dormantMark
    let holder ← sessionById st ref.session
    let _ ← linkAt holder ref.index
    let window ← windowById st wid
    let _ ← paneIn window pane
    return ⟨s.id, ref, wid, pane⟩

def retargetMark (source destination : Find.LinkRef) (mark : TrackedMark) : TrackedMark :=
  if mark.link == source then { mark with link := destination } else mark

def rememberMark (st : State) (origin : Nat) (dormant : Option (Find.LinkRef × Nat × Nat)) : State :=
  let displacedMark := dormant.bind fun (ref, wid, pane) => saveDisplacedLink st origin ref wid pane
  let st := { st with displacedMark }
  let dormant := if displacedMark.isSome then none else dormant
  match sessionById st origin with
  | some s => replaceSession st { s with dormantMark := dormant }
  | none => st

def visibleMark (st : State) (mark : TrackedMark) : Option Mark := do
  if mark.origin != mark.link.session then none
  else
    let s ← sessionById st mark.origin
    let link ← linkAt s mark.link.index
    if link.window != mark.window then none
    else
      let win ← windowById st mark.window
      let _ ← paneIn win mark.pane
      return ⟨mark.origin, mark.link.index, mark.pane⟩

def installMark (st : State) (mark : Option TrackedMark) : State :=
  match mark with
  | none => st
  | some mark =>
    let visible := visibleMark st mark
    let dormant := if visible.isNone then some (mark.link, mark.window, mark.pane) else none
    rememberMark { st with marked := visible } mark.origin dormant

def transferMark (st : State) (src : Session) (l : Winlink) (dst : Session) (idx : Nat) : State :=
  let mark := (trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, idx⟩)
  installMark st mark

def attachLink (st : State) (dst : Session) (link : Winlink) (detached force : Bool) :
    State × Session × List String :=
  let dst := insertLink dst link
  let st := replaceSession st dst
  if force then
    let dst := { dst with current := link.index }
    ((tick (replaceSession st dst)).2, dst, ["session-window-changed"])
  else if detached then (st, dst, [])
  else select st dst link.index

def relocateRaw (g : Given) (original : State) (inv : Invocation) (cmd : Parse.Cmd)
    (move : Bool) : Step :=
  atomicOutside original (finish (do
    let source ← resolve g original inv (flag cmd 's') .window
    if move && has cmd 'r' then
      let target ← resolve g original inv (flag cmd 't') .session { quiet := true }
      let dst ← resolvedSession original target
      return ok (renumber g original dst)
    let src ← resolvedSession original source
    let link ← resolvedLink original src source
    let target ← resolve g original inv (flag cmd 't') .window { windowIndex := true }
    let dst ← resolvedSession original target
    let idx := targetIndex target
    let (st, dst, idx, link) ← if has cmd 'a' || has cmd 'b' then
      let anchor := (target.link.bind fun l => linkAt dst l.index).orElse
        fun () => linkAt dst dst.current
      let some (st, dst', idx, rekey) := shuffle original dst anchor (has cmd 'b')
        | throw (failure original none)
      let link := if src.id == dst.id then { link with index := rekey link.index } else link
      pure (st, dst', some idx, link)
      else pure (original, dst, idx, link)
    if sameGroup src dst then throw (error st "sessions are grouped")
    let base := baseIndex g st dst
    let some idx := idx.orElse (fun () => vacancy dst base true)
      | throw (failure st (some (bytes "index in use: -" ++ numbered (base + 1))))
    let victim := linkAt dst idx
    if victim.any (·.window == link.window) then
      throw (failure st (some (bytes "same index: " ++ numbered idx)))
    if victim.isSome && !has cmd 'k' then
      throw (failure st (some (bytes "index in use: " ++ numbered idx)))
    if dst.group.isSome || (move && src.group.isSome) then
      throw (outside st "move/link-window session group")
    let force := victim.isSome && dst.current == idx
    let (st, dst, removed) := victim.elim (st, dst, []) (dropLink st dst)
    let newLink : Winlink := ⟨idx, link.window⟩
    let (st, _, selected) := attachLink st dst newLink (has cmd 'd') force
    let st := transferMark st src link dst idx
    let (st, detached) ← if move then do
      let src ← require st (sessionById st src.id)
      if src.links.length == 1 && dispositionNeeded st src then
        throw (outside st "move-window client disposition")
      pure (detach st src link)
      else pure (st, [])
    let st := if has cmd 's' then st else renumberIf g st src.id
    return ok st (removed ++ ["window-linked"] ++ selected ++ detached)))

def relocate (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) (move : Bool) : Step :=
  recalculateSizes g (relocateRaw g st inv cmd move)

def moveWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  relocate g st inv cmd true

def linkWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  relocate g st inv cmd false

def swapLink (sid source : Nat) (l : Winlink) (destination : Nat) (r : Winlink)
    (link : Winlink) : Winlink :=
  if sid == source && link.index == l.index then { link with window := r.window }
  else if sid == destination && link.index == r.index then { link with window := l.window }
  else link

def swapSessionLinks (source : Nat) (l : Winlink) (destination : Nat) (r : Winlink)
    (s : Session) : Session :=
  { s with links := s.links.map (swapLink s.id source l destination r) }

def swapBindings (st : State) (src : Session) (l : Winlink) (dst : Session) (r : Winlink) : State :=
  { st with sessions := st.sessions.map (swapSessionLinks src.id l dst.id r) }

def swapWindowRaw (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  finish (do
    let source ← resolve g st inv (flag cmd 's') .window { defaultMarked := true }
    let target ← resolve g st inv (flag cmd 't') .window
    let src ← resolvedSession st source
    let dst ← resolvedSession st target
    let l ← resolvedLink st src source
    let r ← resolvedLink st dst target
    if sameGroup src dst then throw (error st "can't move window, sessions are grouped")
    let hooks := automaticHook g st inv target "after-swap-window"
    if l.window == r.window then return ok st hooks
    if touchesGroup [src, dst] then throw (outside st "swap-window session group")
    let swapped := { swapBindings st src l dst r with marked := none }
    let mark := (trackedMark st).map (retargetMark ⟨src.id, l.index⟩ ⟨dst.id, r.index⟩)
    if !has cmd 'd' then return ok (installMark swapped mark) hooks
    let s ← require st (sessionById swapped dst.id)
    let (after, _, selected) := select swapped s r.index
    if src.id == dst.id then return ok (installMark after mark) (selected ++ hooks)
    let s ← require st (sessionById after src.id)
    let (after, _, selectedSrc) := select after s l.index
    return ok (installMark after mark) (selected ++ selectedSrc ++ hooks))

def swapWindow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  recalculateSizes g (swapWindowRaw g st inv cmd)

inductive SortOrder where
  | activity | creation | index | modifier | name | registry | size | z
deriving DecidableEq

def sortOrder (st : State) (cmd : Parse.Cmd) : CommandM (Option SortOrder) :=
  match flag cmd 'O' with
  | none => .ok none
  | some text =>
    let lowercase := text.map fun b => if 65 ≤ b && b ≤ 90 then b + 32 else b
    let choices : List (String × SortOrder) :=
      [("activity", .activity), ("creation", .creation), ("index", .index), ("key", .index),
       ("modifier", .modifier), ("name", .name), ("title", .name), ("order", .registry),
       ("size", .size), ("z", .z)]
    match choices.find? (fun (name, _) => bytes name == lowercase) with
    | some (_, order) => .ok (some order)
    | none => .error (error st "invalid sort order")

def sorted (order : Option SortOrder) (reverse : Bool)
    (cmp : SortOrder → α → α → Ordering) (rows : List α) : List α :=
  match order with
  | none => rows
  | some .registry => if reverse then rows.reverse else rows
  | some order =>
    let before a b := (if reverse then cmp order b a else cmp order a b) != .gt
    match rows with
    | [a, b] => if before a b then rows else [b, a]
    | _ => rows.mergeSort before

def compareSessions (order : SortOrder) (a b : Session) : Ordering :=
  let primary := match order with
    | .activity => compare b.activity a.activity
    | .creation => compare a.created b.created
    | .index => compare a.id b.id
    | _ => .eq
  primary.then (compare a.name b.name)

structure WindowRow where
  session : Session
  link : Winlink
  window : Window
  activity : Nat × Nat

def compareActivity (a b : Nat × Nat) : Ordering :=
  (compare a.1 b.1).then (compare a.2 b.2)

def windowActivity (st : State) (id : Nat) : Nat × Nat :=
  st.sessions.foldl (fun latest s =>
    match s.windowActivity.lookup id with
    | some time => if compareActivity latest time == .lt then time else latest
    | none => latest) (id + 1, 0)

def compareWindows (order : SortOrder) (a b : WindowRow) : Ordering :=
  let primary := match order with
    | .activity => compareActivity b.activity a.activity
    | .creation => compare a.window.id b.window.id
    | .index => compare a.link.index b.link.index
    | .size =>
      let area := fun (w : Window) =>
        let (sx, sy) := match w.floating with
          | some l => (l.width, l.height)
          | none => (w.layout.root.sx, w.layout.root.sy)
        (sx * sy) % 2^32
      compare (area a.window) (area b.window)
    | _ => .eq
  primary.then (compare a.window.name b.window.name)

def withListLine (inv : Invocation) (line : Nat) : Invocation :=
  { inv with formatLocals := inv.formatLocals ++ [(bytes "line", numbered line)] }

def printRow (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (target : Find.FindState) (line : Nat) (template : String) : CommandM (Option Bytes) := do
  let scope : Find.FindState := if entryName cmd == bytes "list-sessions" then
    { session := target.session }
    else { target with pane := none }
  let inv := withListLine inv line
  let matching ← matchesFilter g st inv scope (flag cmd 'f')
  if !matching then return none
  let text := (flag cmd 'F').getD (bytes template)
  (expand g st inv scope text).map some

def listFormatRows (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (scratch : Option Format.LoopKind) (rows : List Find.FindState) (line : Nat → Nat)
    (template : String) (fallback : Unit → CommandM (List Bytes)) : CommandM (List Bytes) :=
  match g.listFormat with
  | none => fallback ()
  | some render =>
    (render st inv ⟨scratch, rows, flag cmd 'f', (flag cmd 'F').getD (bytes template), line⟩).mapError
      (outside st)

def listSessions (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  finish (do
    let order ← sortOrder st cmd
    let sessions := sorted order (has cmd 'r') compareSessions st.sessions
    let template := "#{session_name}: #{session_windows} windows (created #{t:session_created})" ++
      "#{?session_grouped, (group ,}#{session_group}#{?session_grouped,),}#{?session_attached, (attached),}"
    let lines ← listFormatRows g st inv cmd (some .sessions)
      (sessions.map (fun s => { session := some s.id })) id template
      (fun _ => sessions.zipIdx.filterMapM fun (s, i) =>
        printRow g st inv cmd (fromCurrent st s) i template)
    return { ok st (automaticHook g st inv {} "after-list-sessions") with lines })

def listWindows (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Step :=
  finish (do
    let target ← resolve g st inv (flag cmd 't') .session
    let order ← sortOrder st cmd
    let sessions ← if has cmd 'a' then pure st.sessions
      else (resolvedSession st target).map (· :: [])
    let rows := sessions.flatMap fun s => s.links.filterMap fun link =>
      (windowById st link.window).map (fun window => ({ session := s, link, window, activity := windowActivity st window.id } : WindowRow))
    let sortedRows := sorted order (has cmd 'r') compareWindows rows
    let sizes := "#{window_index}: #{window_name}#{window_raw_flags} (#{window_panes} panes) " ++
      "[#{window_width}x#{window_height}]"
    let template := if has cmd 'a' then "#{session_name}:" ++ sizes ++ " "
      else sizes ++ " [layout #{window_layout}] #{window_id}#{?window_active, (active),}"
    let scratch := if has cmd 'a' then none else some .windows
    let lines ← listFormatRows g st inv cmd scratch
      (sortedRows.map (fun row => { fromLink st row.session row.link with pane := none }))
      (fun _ => rows.length) template (fun _ => sortedRows.filterMapM fun row =>
        printRow g st inv cmd (fromLink st row.session row.link) rows.length template)
    return { ok st (automaticHook g st inv target "after-list-windows") with lines })

def command (name : Bytes) : Option (Given → State → Invocation → Parse.Cmd → Step) :=
  let commands := [
    ("new-session", newSession), ("kill-session", killSession), ("rename-session", renameSession),
    ("has-session", hasSession), ("new-window", newWindow), ("kill-window", killWindow),
    ("rename-window", renameWindow), ("select-window", selectWindow), ("next-window", nextWindow),
    ("previous-window", previousWindow), ("last-window", lastWindow), ("move-window", moveWindow),
    ("link-window", linkWindow), ("unlink-window", unlinkWindow), ("swap-window", swapWindow),
    ("list-sessions", listSessions), ("list-windows", listWindows),
    ("attach-session", fun _ st _ _ => outside st "attach-session client changes"),
    ("switch-client", fun _ st _ _ => outside st "switch-client client changes")]
  (commands.find? (fun (key, _) => bytes key == name)).map Prod.snd

def isForkError (step : Step) : Bool :=
  step.status == .error &&
    step.error == some (bytes "create window failed: fork failed: Resource temporarily unavailable")

def boundaryFault (step : Step) : Bool :=
  step.state.sessions.any (fun s => !decide s.lastWindows.Nodup) ||
    (isForkError step && step.state.sessions.any (fun s => (linkAt s s.current).isNone))

def errorChangesState (cmd : Parse.Cmd) (step : Step) : Bool :=
  isForkError step ||
    (step.error == some (bytes "sessions are grouped") && (has cmd 'a' || has cmd 'b'))

def commandBoundary (st : State) (cmd : Parse.Cmd) (step : Step) : Step :=
  match step.status with
  | .outside reason => { state := st, status := .outside reason }
  | .error => if errorChangesState cmd step then step else { step with state := st }
  | .ok => step

def checkStep (st : State) (cmd : Parse.Cmd) (raw : Step) : CheckedStep :=
  let step := commandBoundary st cmd raw
  if boundaryFault step || @decide (WellFormed step.state) (decideState step.state) then .ok step
  else .error .session

def checkedStepValue (st : State) : CheckedStep → Step
  | .ok step => step
  | .error .groupedSession => outside st "invariant"
  | .error check => { state := st, status := .outside check.message }

def checkedStep (st : State) (cmd : Parse.Cmd) (raw : Step) : Step :=
  checkedStepValue st (checkStep st cmd raw)

theorem checkedStep_eq (st : State) (cmd : Parse.Cmd) (raw : Step) :
    let step := commandBoundary st cmd raw
    checkedStep st cmd raw =
      if boundaryFault step || @decide (WellFormed step.state) (decideState step.state) then step
      else outside st "server state invariant check" := by
  simp only [checkedStep, checkStep]
  split <;> rfl

def run (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option Step :=
  (command (entryName cmd)).map fun execute => checkedStep st cmd (execute g st inv cmd)

end Tmuxspec.Server.Sessions
