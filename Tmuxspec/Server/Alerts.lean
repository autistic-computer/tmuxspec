import Tmuxspec.Server.Hooks

namespace Tmuxspec.Server.Alerts

open Parse (bytes)
open Sessions (optionNumber)

inductive Kind where
  | bell
  | activity
  | silence
deriving DecidableEq, Repr

def Kind.bit : Kind → Nat
  | .bell => 1
  | .activity => 2
  | .silence => 4

def Kind.name : Kind → String
  | .bell => "bell"
  | .activity => "activity"
  | .silence => "silence"

def Kind.title : Kind → String
  | .bell => "Bell"
  | .activity => "Activity"
  | .silence => "Silence"

inductive Input where
  | activity (pane : Nat)
  | bell (pane : Nat)
  | tick (seconds : Nat)
deriving DecidableEq, Repr

structure Timers where
  now : Nat := 0
  deadlines : List (Nat × Nat) := []
  pending : List (Nat × Nat) := []
  scheduled : List Nat := []
  links : List (Nat × Winlink) := []
deriving Inhabited

structure Presentation where
  client : Nat
  bell : Bool
  message : Option Bytes
deriving DecidableEq, Repr

structure Effect where
  state : State
  timers : Timers
  events : List Hooks.Payload := []
  presentation : List Presentation := []

def mask (s : Session) (index : Nat) : Nat :=
  (s.linkAlerts.lookup index).getD 0 &&& 7

def hasBit (mask : Nat) (kind : Kind) : Bool :=
  (mask &&& kind.bit) != 0

def noteLink (s : Session) (index : Nat) (kind : Kind) : Session :=
  { s with linkAlerts := (index, mask s index ||| kind.bit) :: s.linkAlerts.filter (·.1 != index) }

def clearLink (s : Session) (index : Nat) : Session :=
  { s with linkAlerts := s.linkAlerts.filter (·.1 != index) }

def clearWindowLinks (s : Session) (window : Nat) : Session :=
  { s with linkAlerts := s.linkAlerts.filter fun (index, _) =>
      !(linkAt s index).any (·.window == window) }

def clearWindow (st : State) (window : Nat) : State :=
  { st with sessions := st.sessions.map (clearWindowLinks · window) }

def clearSession (effect : Effect) (session : Nat) : Effect :=
  match sessionById effect.state session with
  | none => effect
  | some s =>
    let windows := s.links.map Winlink.window
    { effect with
      state := replaceSession effect.state { s with linkAlerts := [] }
      timers := { effect.timers with pending := effect.timers.pending.filter (!windows.contains ·.1) } }

def resetTimer (g : Given) (st : State) (timers : Timers) (window : Nat) : Timers :=
  let seconds := (optionNumber g st (.window window) "monitor-silence").toNat
  let deadlines := timers.deadlines.filter (·.1 != window)
  let pending := timers.pending.map fun (id, flags) =>
    (id, if id == window then flags &&& 3 else flags)
  let deadlines := if seconds == 0 then deadlines else deadlines ++ [(window, timers.now + seconds)]
  { timers with pending, deadlines }

def resetAllTimers (g : Given) (effect : Effect) : Effect :=
  { effect with timers := effect.state.windows.foldl (fun ts w => resetTimer g effect.state ts w.id) effect.timers }

def refreshLinks (st : State) (timers : Timers) : Timers :=
  let observed := st.sessions.flatMap fun s => s.links.map (s.id, ·)
  let kept := timers.links.filter observed.contains
  { timers with links := kept ++ observed.filter (!kept.contains ·) }

def monitored (g : Given) (st : State) (window : Nat) (kind : Kind) : Bool :=
  optionNumber g st (.window window) ("monitor-" ++ kind.name) != 0

def actionApplies (g : Given) (st : State) (s : Session) (l : Winlink) (kind : Kind) : Bool :=
  match optionNumber g st (.session s.id) (kind.name ++ "-action") with
  | 1 => true
  | 2 => l.index == s.current
  | 3 => l.index != s.current
  | _ => false

def messages (g : Given) (st : State) (s : Session) (l : Winlink) (kind : Kind) :
    List Presentation :=
  let visual := optionNumber g st (.session s.id) ("visual-" ++ kind.name)
  st.clients.zipIdx.filterMap fun (client, id) =>
    if client.control || client.session != some s.id then none
    else
      let location := if l.index == s.current then "current window" else s!"window {l.index}"
      let message := if visual == 0 then none else some (bytes (kind.title ++ " in " ++ location))
      some ⟨id, visual == 0 || visual == 2, message⟩

def checkLink (g : Given) (kind : Kind) (acc : Effect × List Nat)
    (row : Nat × Winlink) : Effect × List Nat := Id.run do
  let (effect, alerted) := acc
  let (id, link) := row
  let some s := sessionById effect.state id | return acc
  if kind != .bell && hasBit (mask s link.index) kind then return acc
  let state := if s.current != link.index || s.attached == 0 then
    { effect.state with sessions := effect.state.sessions.map fun ss =>
        if ss.id == id then noteLink ss link.index kind else ss }
    else effect.state
  if !actionApplies g state s link kind then return ({ effect with state }, alerted)
  let event := Hooks.forLink state (bytes ("alert-" ++ kind.name)) id link
  let effect := { effect with state, events := effect.events ++ [event] }
  if alerted.contains id then return (effect, alerted)
  return ({ effect with presentation := effect.presentation ++ messages g state s link kind }, id :: alerted)

def checkWindow (g : Given) (effect : Effect) (window : Nat) : Effect :=
  let flags := (effect.timers.pending.lookup window).getD 0
  let links := effect.timers.links.filter (fun (_, link) => link.window == window)
  [.bell, .activity, .silence].foldl (fun e kind =>
    if hasBit flags kind && monitored g e.state window kind then
      (links.foldl (checkLink g kind) (e, [])).1 else e) effect

def enqueue (g : Given) (effect : Effect) (window : Nat) (kind : Kind) : Effect :=
  let timers := resetTimer g effect.state effect.timers window
  let flags := (timers.pending.lookup window).getD 0 ||| kind.bit
  let rest := timers.pending.filter (·.1 != window)
  let effect := { effect with timers := { timers with pending := (window, flags) :: rest } }
  if monitored g effect.state window kind then
    let effect := checkWindow g effect window
    let scheduled := effect.timers.scheduled.filter (· != window)
    let timers := { effect.timers with pending := rest, scheduled }
    { effect with timers }
  else effect

def noteActivity (state : State) (window seconds : Nat) : State :=
  { state with sessions := state.sessions.map fun s =>
      if s.links.any (·.window == window) then
        { s with windowActivity := (window, (seconds, 0)) :: s.windowActivity.filter (·.1 != window) }
      else s }

def panePayload (g : Given) (effect : Effect) (pane window : Nat) (name : String) : Effect :=
  { effect with events := effect.events ++ [Hooks.forPane g effect.state (bytes name) window pane] }

def atPane (g : Given) (effect : Effect) (pane : Nat) (kind : Kind) : Option Effect := do
  let (window, _) ← paneById effect.state pane
  let effect := if kind == .activity then
    { effect with state := noteActivity effect.state window.id effect.timers.now } else effect
  let effect := panePayload g effect pane window.id ("pane-" ++ kind.name)
  some (enqueue g effect window.id kind)

def advanceDeadlines (g : Given) (limit : Nat) : Nat → Effect → Effect
  | 0, effect => { effect with timers := { effect.timers with now := limit } }
  | fuel + 1, effect =>
    let due := effect.timers.deadlines.filter (·.2 ≤ limit)
    let due := due.mergeSort (fun a b => a.2 ≤ b.2)
    match due.head? with
    | none => { effect with timers := { effect.timers with now := limit } }
    | some (_, deadline) =>
      let expire := fun e window =>
        if (windowById e.state window).isSome then enqueue g e window .silence
        else { e with timers := { e.timers with deadlines := e.timers.deadlines.filter (·.1 != window) } }
      let windows := (due.takeWhile (·.2 == deadline)).map Prod.fst
      let effect := { effect with timers := { effect.timers with now := max effect.timers.now deadline } }
      advanceDeadlines g limit fuel (windows.foldl expire effect)

def advanceTime (g : Given) (effect : Effect) (seconds : Nat) : Effect :=
  advanceDeadlines g (effect.timers.now + seconds) (seconds + 1) effect

def deliver (g : Given) (state : State) (timers : Timers) (input : Input) : Option Effect :=
  let effect : Effect := ⟨state, refreshLinks state timers, [], []⟩
  match input with
  | .activity pane => atPane g effect pane .activity
  | .bell pane => atPane g effect pane .bell
  | .tick seconds => some (advanceTime g effect seconds)

def selectedWindows (before after : State) : List Nat :=
  after.sessions.filterMap fun s => do
    let selected ← linkAt s s.current
    let prior ← sessionById before s.id
    let old ← linkAt prior prior.current
    let sameLink := old.window == selected.window && prior.linkGeneration == s.linkGeneration &&
      Sessions.linkBirth prior old.index == Sessions.linkBirth s selected.index
    if old.index == selected.index || sameLink then none else some selected.window

def selectWindow (g : Given) (effect : Effect) (window : Nat) : Effect :=
  let timers := { effect.timers with pending := effect.timers.pending.filter (·.1 != window) }
  let state := clearWindow effect.state window
  let state := noteActivity state window timers.now
  let timers := resetTimer g state timers window
  let scheduled := if monitored g state window .activity && !timers.scheduled.contains window then
    timers.scheduled ++ [window] else timers.scheduled
  let timers := { timers with pending := (window, 2) :: timers.pending, scheduled }
  { effect with state, timers }

def scheduleActivity (g : Given) (effect : Effect) (window : Nat) : Effect :=
  let state := noteActivity effect.state window effect.timers.now
  let timers := resetTimer g state effect.timers window
  let pending := (window, (timers.pending.lookup window).getD 0 ||| 2) ::
    timers.pending.filter (·.1 != window)
  let scheduled := if monitored g state window .activity && !timers.scheduled.contains window then
    timers.scheduled ++ [window] else timers.scheduled
  { effect with state, timers := { timers with pending, scheduled } }

def afterSelection (g : Given) (before : State) (effect : Effect) : Effect :=
  let timers := refreshLinks effect.state effect.timers
  let created := effect.state.windows.filter (fun w => (windowById before w.id).isNone)
  let started := created.foldl (fun effect w => scheduleActivity g effect w.id) { effect with timers }
  (selectedWindows before effect.state).foldl (selectWindow g) started

def reconcileMasks (before : State) (after : State) (byIndex reindexed : Bool) : State :=
  { after with sessions := after.sessions.map fun s =>
      match sessionById before s.id with
      | none => s
      | some old =>
        if s.linkGeneration != old.linkGeneration || s.linkAlerts != old.linkAlerts then s else
        let linkAlerts := s.links.filterMap fun link => do
          let birth := Sessions.linkBirth s link.index
          let sameLink := fun l : Winlink =>
            l.window == link.window && Sessions.linkBirth old l.index == birth
          let atIndex := linkAt old link.index
          let exact := if byIndex then atIndex else
            (atIndex.filter sameLink).orElse (fun _ => old.links.find? sameLink)
          let prior ← exact.orElse fun _ =>
            if reindexed then old.links.find? (·.window == link.window) else none
          let flags := mask old prior.index
          if flags == 0 then none else some (link.index, flags)
        { s with linkAlerts } }

def settleSelections (g : Given) (effect : Effect) : Effect :=
  let done := effect.timers.scheduled.foldl (fun e window =>
    let e := checkWindow g e window
    { e with timers := { e.timers with pending := e.timers.pending.filter (·.1 != window) } }) effect
  { done with timers := { done.timers with scheduled := [] } }

def attach (g : Given) (effect : Effect) (id : Nat) : Effect :=
  match sessionById effect.state id with
  | none => effect
  | some s =>
    let effect := { effect with state := replaceSession effect.state (clearLink s s.current) }
    s.links.foldl (fun e link => checkWindow g e link.window) effect

def nextAlert (s : Session) (previous : Bool) : Option Nat :=
  let links := if previous then s.links.reverse else s.links
  let alerted := links.filter (fun link => mask s link.index != 0)
  let later := alerted.find? fun link =>
    if previous then link.index < s.current else s.current < link.index
  ((later.or alerted.head?).map Winlink.index).filter (· != s.current)

def navigation (g : Given) (st : State) (s : Session) (previous : Bool) : Step :=
  match nextAlert s previous with
  | none => Sessions.error st (if previous then "no previous window" else "no next window")
  | some idx =>
    let (next, s, events) := Sessions.select st s idx
    Sessions.recalculateSizes g { Sessions.ok next (events ++ ["after-select-window"]) with
      current := some (Sessions.fromCurrent next s) }

end Tmuxspec.Server.Alerts
