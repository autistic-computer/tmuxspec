import Tmuxspec.Find.Server

namespace Tmuxspec.Find

open Resolution

namespace Resolution

structure Eval where
  g : Given
  srv : Server
  current : FindState
  flags : Flags

abbrev Trial := Except FindState FindState

def accept (ok : Bool) (state : FindState) : Trial :=
  if ok then .ok state else .error state

inductive Matches (α : Type) where
  | zero
  | one (first : α)
  | many (first : α)

def scanMatches (test : α → Bool) (items : List α) : Matches α :=
  match items.dropWhile (fun item => !test item) with
  | [] => .zero
  | first :: rest => if rest.any test then .many first else .one first

def setSession (state : FindState) (s : Option Session) : FindState :=
  { state with session := s.map (·.id) }

def getSession (ev : Eval) (state : FindState) (text : Bytes) : Trial := do
  if starts text 36 then
    let s := sessionByIdText ev.srv text
    return ← accept s.isSome (setSession state s)
  let exact := (sessionByName ev.srv text).orElse fun () => do
    let c ← clientAt ev.srv (findClient ev.srv {} (some text))
    c.session.bind (sessionById ev.srv)
  if let some s := exact then
    return setSession state (some s)
  let state := setSession state none
  if ev.flags.exactSession then throw state
  match scanMatches (fun s => hasPrefix s.name text) ev.srv.sessions with
  | .one s => return setSession state (some s)
  | .many _ => throw state
  | .zero =>
    match scanMatches (fun s => ev.g.fnmatch text s.name) ev.srv.sessions with
    | .one s => return setSession state (some s)
    | _ => throw state

def setLink (state : FindState) (s : Session) (l : Option Winlink) : FindState :=
  { state with link := l.map (fun l => ⟨s.id, l.index⟩) }

def useCurrentLink (state : FindState) (s : Session) : FindState :=
  let l := currentLink s
  { setLink state s l with window := l.map (·.window) }

def selectLink (state : FindState) (s : Session) (l : Winlink) : FindState :=
  { setLink state s (some l) with window := some l.window, index := l.index }

def tryLink (state : FindState) (s : Session) (l : Option Winlink) : Trial :=
  match l with
  | some l => .ok (selectLink state s l)
  | none => .error (setLink state s none)

def bestLink (state : FindState) (s : Session) (window : Nat) : Trial :=
  match bestLinkTo s window with
  | some l => .ok (selectLink state s l)
  | none => .error state

def bestHost (ev : Eval) (state : FindState) (window : Nat) : Trial :=
  match bestSessionWithWindow ev.srv ev.flags window with
  | some s => bestLink (setSession state (some s)) s window
  | none => .error state

def startsOffset (text : Bytes) : Bool :=
  starts text 43 || starts text 45

def offset (text : Bytes) : Option Int := do
  let suffix := text.drop 1
  let count ← if suffix.isEmpty then some 1 else strtonum suffix 1 intMax
  return if starts text 45 then -count else count

def cycle (items : List α) (isStart : α → Bool) (delta : Int) : Option α := do
  let i ← items.findIdx? isStart
  items[((Int.ofNat i + delta) % Int.ofNat items.length).toNat]?

def windowNames (ev : Eval) (state : FindState) (s : Session) (text : Bytes) : Trial :=
  let scan (test : Bytes → Bool) :=
    scanMatches (fun l => (windowById ev.srv l.window).any fun w => test w.name) s.links
  let exact := scan (· == text)
  let matched : Matches Winlink := match exact with
    | .zero =>
      if ev.flags.exactWindow then .zero
      else
        match scan (fun name => hasPrefix name text) with
        | .zero => scan (ev.g.fnmatch text)
        | nonempty => nonempty
    | nonempty => nonempty
  match matched with
  | .zero => .error (setLink state s none)
  | .one l => .ok (selectLink state s l)
  | .many l => .error (setLink state s (some l))

def getWindowInSession (ev : Eval) (state : FindState) (text : Bytes) : Trial := do
  let some s := state.session.bind (sessionById ev.srv) | throw state
  let state := useCurrentLink state s
  if starts text 64 then
    let w := windowByIdText ev.srv text
    let state := { state with window := w.map (·.id) }
    let some w := w | throw state
    if !sessionHas s w.id then throw state
    return ← bestLink state s w.id
  if !ev.flags.exactWindow && startsOffset text then
    let some delta := offset text | throw state
    let some l := currentLink s | throw state
    if ev.flags.windowIndex then
      let index := Int.ofNat l.index + delta
      if index < 0 || index > intMax then throw state
      return { state with index }
    if let some selected := cycle s.links (·.index == l.index) delta then
      return selectLink state s selected
  if !ev.flags.exactWindow then
    if text == ascii "!" then
      return ← tryLink state s (s.lastWindows.head?.bind (linkAt s))
    if text == ascii "^" then
      return ← tryLink state s s.links.head?
    if text == ascii "$" then
      return ← tryLink state s s.links.getLast?
  if !startsOffset text then
    if let some index := strtonum text 0 intMax then
      if let some l := linkAt s index.toNat then
        return selectLink state s l
      if ev.flags.windowIndex then
        return { setLink state s none with index }
  windowNames ev state s text

def getWindow (ev : Eval) (state : FindState) (text : Bytes) (only : Bool) : Trial := do
  if starts text 64 then
    let w := windowByIdText ev.srv text
    let state := { state with window := w.map (·.id) }
    let some w := w | throw state
    return ← bestHost ev state w.id
  let state := { state with session := ev.current.session }
  match getWindowInSession ev state text with
  | .ok result => return result
  | .error state =>
    if only then throw state
    let state ← getSession ev state text
    let some s := state.session.bind (sessionById ev.srv) | throw state
    let state := useCurrentLink state s
    return if ev.flags.windowIndex then state
      else { state with index := (currentLink s).elim (-1) (fun l => Int.ofNat l.index) }

def positionAliases : List (String × String) :=
  [("{top}", "top"), ("{bottom}", "bottom"), ("{left}", "left"), ("{right}", "right"),
    ("{top-left}", "top-left"), ("{top-right}", "top-right"),
    ("{bottom-left}", "bottom-left"), ("{bottom-right}", "bottom-right")]

def paneDirections : List (String × Direction) :=
  [("{up-of}", .up), ("{down-of}", .down), ("{left-of}", .left), ("{right-of}", .right)]

def paneAtIndex (w : Window) (index : Nat) : Option Nat :=
  let capacity := uintMax.toNat + 1
  let base := w.paneBaseIndex % capacity
  (w.panes[(capacity + index - base) % capacity]?).map (·.id)

def selectPane (state : FindState) (pane : Option Nat) : Trial :=
  accept pane.isSome { state with pane }

def getPaneInWindow (ev : Eval) (state : FindState) (text : Bytes) : Trial := do
  if starts text 37 then
    let found := paneByIdText ev.srv text
    let state := { state with pane := found.map (·.2.id) }
    return ← accept (found.any fun (w, _) => state.window == some w.id) state
  let some w := state.window.bind (windowById ev.srv) | throw state
  if text == ascii "!" then
    return ← selectPane state w.lastPanes.head?
  if let some (_, dir) := paneDirections.find? (fun (key, _) => ascii key == text) then
    return ← selectPane state (w.active.bind fun p => ev.g.neighbor w p dir)
  if startsOffset text then
    let some delta := offset text | throw state
    if let some p := w.active.bind (fun active => cycle w.panes (·.id == active) delta) then
      return { state with pane := some p.id }
  if let some index := strtonum text 0 intMax then
    if let some pane := paneAtIndex w index.toNat then
      return { state with pane := some pane }
  selectPane state (ev.g.position w text)

def getPaneInSession (ev : Eval) (state : FindState) (text : Bytes) : Trial := do
  let some s := state.session.bind (sessionById ev.srv) | throw state
  if starts text 37 then
    let found := paneByIdText ev.srv text
    let state := { state with pane := found.map (·.2.id) }
    let some (w, _) := found | throw state
    return ← bestLink { state with window := some w.id } s w.id
  let state := useCurrentLink state s
  let index := (currentLink s).elim (-1) (fun l => Int.ofNat l.index)
  getPaneInWindow ev { state with index } text

def useActivePane (srv : Server) (state : FindState) : FindState :=
  { state with pane := (state.window.bind (windowById srv)).bind (·.active) }

def getPane (ev : Eval) (state : FindState) (text : Bytes) (only : Bool) : Trial := do
  if starts text 37 then
    let found := paneByIdText ev.srv text
    let state := { state with pane := found.map (·.2.id) }
    let some (w, _) := found | throw state
    return ← bestHost ev { state with window := some w.id } w.id
  let state := { ev.current with pane := state.pane }
  match getPaneInWindow ev state text with
  | .ok result => return result
  | .error state =>
    if only then throw state
    return useActivePane ev.srv (← getWindow ev state text false)

structure Parts where
  session : Option Bytes := none
  window : Option Bytes := none
  pane : Option Bytes := none
  windowOnly : Bool := false
  paneOnly : Bool := false

def splitFirst (text : Bytes) (delimiter : UInt8) : Bytes × Option Bytes :=
  let first := text.takeWhile (· != delimiter)
  match text.drop first.length with
  | [] => (first, none)
  | _ :: rest => (first, some rest)

def splitTarget (text : Bytes) (type : FindType) : Parts :=
  match splitFirst text 58 with
  | (session, some tail) =>
    let (window, pane) := splitFirst tail 46
    {
      session := some session, window := some window, pane
      windowOnly := true, paneOnly := pane.isSome }
  | (text, none) =>
    let (window, pane) := splitFirst text 46
    if pane.isSome then
      { window := some window, pane, paneOnly := true }
    else if starts text 36 then { session := some text }
    else if starts text 64 then { window := some text }
    else if starts text 37 then { pane := some text }
    else
      match type with
      | .session => { session := some text }
      | .window => { window := some text }
      | .pane => { pane := some text }

def windowAliases : List (String × String) :=
  [("{start}", "^"), ("{last}", "!"), ("{end}", "$"), ("{next}", "+"), ("{previous}", "-")]

def paneAliases : List (String × String) :=
  [("{last}", "!"), ("{next}", "+"), ("{previous}", "-")] ++ positionAliases

def applyAliases (aliases : List (String × String)) (text : Bytes) : Bytes :=
  match aliases.find? (fun (key, _) => ascii key == text) with
  | some (_, replacement) => ascii replacement
  | none => text

def hasExactPrefix (part : Option Bytes) : Bool :=
  part.any (fun text => starts text 61)

def preparePart (part : Option Bytes) (stripExact : Bool)
    (aliases : List (String × String)) : Option Bytes := do
  let text ← part
  let text := if stripExact then text.drop 1 else text
  if text.isEmpty then none else some (applyAliases aliases text)

structure FindError where
  message : Bytes
  reported : Bool
  state : FindState

abbrev Result := Except FindError FindState

def diagnostic (flags : Flags) (message : Bytes) (state : FindState) : FindError :=
  ⟨message, !(flags.quiet || flags.canFail), state⟩

def defaultTarget (ev : Eval) : FindState :=
  if ev.flags.windowIndex then { ev.current with index := -1 } else ev.current

def resolveParts (ev : Eval) (parts : Parts) : Result := do
  if parts.pane.isSome && ev.flags.windowIndex then
    throw (diagnostic ev.flags (ascii "can't specify pane here") {})
  let need (label : String) (text : Bytes) (trial : Trial) :=
    trial.mapError (diagnostic ev.flags (ascii label ++ text))
  let state ← match parts.session with
    | some text => need "can't find session: " text (getSession ev {} text)
    | none => pure ({} : FindState)
  let state ← match parts.window with
    | some text =>
      let lookup := if parts.session.isSome then getWindowInSession ev state text
        else getWindow ev state text parts.windowOnly
      need "can't find window: " text lookup
    | none => pure state
  match parts.pane with
  | some text =>
    let lookup := if parts.window.isSome then getPaneInWindow ev state text
      else if parts.session.isSome then getPaneInSession ev state text
      else getPane ev state text parts.paneOnly
    need "can't find pane: " text lookup
  | none =>
    if parts.window.isSome then
      return if state.link.isSome then useActivePane ev.srv state else state
    if let some sid := state.session then
      return (fromSession ev.srv sid).getD state
    return defaultTarget ev

def resolveWithCurrent (ev : Eval) (ctx : Context) (target : Option Bytes)
    (type : FindType) : Result := do
  let text := target.getD []
  if text.isEmpty then return defaultTarget ev
  if text == ascii "@" || text == ascii "{active}" || text == ascii "{current}" then
    let some sid := (clientAt ev.srv ctx.client).bind (·.session)
      | throw ⟨ascii "no current client", true, {}⟩
    let state := (fromSession ev.srv sid).getD {}
    return { state with session := none }
  if text == ascii "=" || text == ascii "{mouse}" then
    match fromMouse with
    | some state => return state
    | none => throw (diagnostic ev.flags (ascii "no mouse target") {})
  if text == ascii "~" || text == ascii "{marked}" then
    if checkMarked ev.srv then return ev.srv.marked
    throw (diagnostic ev.flags (ascii "no marked target") {})
  let parts := splitTarget text type
  let exactSession := hasExactPrefix parts.session
  let exactWindow := hasExactPrefix parts.window
  let flags := { ev.flags with
    exactSession := ev.flags.exactSession || exactSession
    exactWindow := ev.flags.exactWindow || exactWindow }
  resolveParts { ev with flags }
    { parts with
      session := preparePart parts.session exactSession []
      window := preparePart parts.window exactWindow windowAliases
      pane := preparePart parts.pane false paneAliases }

def selectCurrent (srv : Server) (ctx : Context) (flags : Flags) : Option FindState :=
  if flags.defaultMarked && checkMarked srv then some srv.marked
  else if validState srv ctx.current then some ctx.current
  else fromClient srv ctx.client flags

def toOutcome : Result → Outcome
  | .ok state => .found state
  | .error e => .failed e.message e.reported e.state

end Resolution

def resolve (g : Given) (srv : Server) (ctx : Context) (target : Option Bytes)
    (type : FindType) (flags : Flags) : Outcome :=
  match selectCurrent srv ctx flags with
  | none => .failed (ascii "no current target") (!(flags.quiet || flags.canFail)) {}
  | some current =>
    if validState srv current then
      toOutcome (resolveWithCurrent ⟨g, srv, current, flags⟩ ctx target type)
    else .fatal

namespace Resolution

theorem neverFatal (g : Given) (srv : Server) (ctx : Context) (target : Option Bytes)
    (type : FindType) (flags : Flags) (wf : WellFormed srv) :
    resolve g srv ctx target type flags ≠ .fatal := by
  have selected_valid (state : FindState) (h : selectCurrent srv ctx flags = some state) :
      validState srv state = true := by
    unfold selectCurrent at h
    split at h
    next hm =>
      injection h with he
      subst state
      cases hb : flags.defaultMarked <;> simp [hb, checkMarked] at hm
      exact hm
    next =>
      split at h
      next hq =>
        injection h with he
        subst state
        exact hq
      next => exact fromClient_valid srv wf ctx.client flags state h
  unfold resolve
  split
  next => simp
  next state h =>
    simp only [selected_valid state h, ite_true]
    cases resolveWithCurrent ⟨g, srv, state, flags⟩ ctx target type <;> simp [toOutcome]

end Resolution

end Tmuxspec.Find
