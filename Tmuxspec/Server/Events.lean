import Tmuxspec.Server.EventsPanes

namespace Tmuxspec.Server.Events

open Parse (bytes)
open Sessions (flag has)

def commandTargetType (cmd : Parse.Cmd) : Option Find.FindType :=
  match Panes.textOf (Sessions.entryName cmd) with
  | "new-session" | "kill-session" | "rename-session" | "list-windows" | "has-session"
  | "next-window" | "previous-window" | "last-window" => some .session
  | "new-window" | "kill-window" | "unlink-window" | "link-window" | "move-window"
  | "swap-window" | "rename-window" | "select-window" | "resize-window" | "rotate-window"
  | "list-panes" | "last-pane" | "next-layout" | "previous-layout" | "break-pane" => some .window
  | "split-window" | "kill-pane" | "swap-pane" | "select-pane" | "resize-pane"
  | "select-layout" | "join-pane" | "move-pane" | "display-message" => some .pane
  | _ => none

def queueTarget (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (after : State) (isError : Bool) : Option Find.FindState :=
  let name := Sessions.entryName cmd
  let index := ["new-window", "move-window", "link-window", "break-pane"].any (fun s => bytes s == name)
  let target := (commandTargetType cmd).bind fun kind =>
    resolve g st inv cmd 't' kind { windowIndex := index }
  let server := toFind g after
  let effective := if isError then inv.client else
    Find.Resolution.currentClient server ⟨inv.client, inv.current⟩
  (target.filter (Find.validState server)).orElse fun () =>
    if Find.validState server inv.current then some inv.current else Find.fromClient server effective {}

def commandAfterTarget (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (fired : List Occurrence) (name : Bytes) : Option Find.FindState :=
  if name == bytes "after-new-session" || name == bytes "after-new-window" then
    fired.findSome? fun (snapshot, event) => match event with
      | .windowLinked sid link =>
        (sessionById snapshot sid).map fun s => Sessions.fromLink snapshot s link
      | _ => none
  else if name == bytes "after-split-window" then
    fired.findSome? fun (_, event) => match event with
      | .paneCreated target _ _ _ _ => some target
      | _ => none
  else if name == bytes "after-select-pane" || name == bytes "after-select-window" then
    some (step.current.getD inv.current)
  else queueTarget g st inv cmd step.state false

def afterOccurrence (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (fired : List Occurrence) (name : Bytes) : Option Occurrence :=
  if (bytes "after-").isPrefixOf name then
    (commandAfterTarget g st inv cmd step fired name).map fun target =>
      (step.state, .afterCommand name cmd target)
  else none

def closingEvents (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (fired : List Occurrence) : List Occurrence :=
  if step.status == .error then
    [(step.state, .commandError cmd ((queueTarget g st inv cmd step.state true).getD {}))]
  else step.events.filterMap (afterOccurrence g st inv cmd step fired)

def eventName : Event → Bytes
  | .paneCreated .. => bytes "pane-created"
  | .paneResized .. => bytes "pane-resized"
  | .paneMoved .. => bytes "pane-moved"
  | .paneTitleChanged .. => bytes "pane-title-changed"
  | .markedPaneChanged .. => bytes "marked-pane-changed"
  | .windowCreated .. => bytes "window-created"
  | .windowClosed .. => bytes "window-closed"
  | .windowLinked .. => bytes "window-linked"
  | .windowUnlinked .. => bytes "window-unlinked"
  | .windowRenamed .. => bytes "window-renamed"
  | .windowPaneChanged .. => bytes "window-pane-changed"
  | .windowLayoutChanged .. => bytes "window-layout-changed"
  | .windowResized .. => bytes "window-resized"
  | .windowZoomed .. => bytes "window-zoomed"
  | .windowUnzoomed .. => bytes "window-unzoomed"
  | .sessionCreated .. => bytes "session-created"
  | .sessionClosed .. => bytes "session-closed"
  | .sessionAddedToGroup .. => bytes "session-added-to-group"
  | .sessionRemovedFromGroup .. => bytes "session-removed-from-group"
  | .sessionRenamed .. => bytes "session-renamed"
  | .sessionWindowChanged .. => bytes "session-window-changed"
  | .clientSessionChanged .. => bytes "client-session-changed"
  | .clientDetached .. => bytes "client-detached"
  | .pasteBufferChanged .. => bytes "paste-buffer-changed"
  | .pasteBufferDeleted .. => bytes "paste-buffer-deleted"
  | .paneModeChanged .. => bytes "pane-mode-changed"
  | .afterCommand name .. => name
  | .commandError .. => bytes "command-error"

def optionTrees (world : Options.World) : List Options.Tree :=
  world.globalSession :: world.globalWindow :: (world.sessions.map Prod.snd ++
    world.windows.map Prod.snd ++ world.panes.map Options.PaneTree.tree)

def hookMayRun (st : State) (event : Event) : Bool :=
  let name := eventName event
  (optionTrees st.options).any fun t =>
    t.entries.any fun opt => opt.name == name &&
      match opt.value with
      | .array items => !items.isEmpty
      | .scalar _ => true

def observationSupported (g : Given) (st : State) (cmd : Parse.Cmd) : Bool :=
  let name := Panes.textOf (Sessions.entryName cmd)
  let canResize := ["new-session", "new-window", "kill-session", "kill-window", "unlink-window",
    "move-window", "link-window", "swap-window", "select-window", "next-window", "previous-window",
    "last-window", "kill-pane", "break-pane", "join-pane", "move-pane", "select-layout",
    "next-layout", "previous-layout"].contains name
  let readOnly := ["has-session", "list-sessions", "list-windows", "list-panes",
    "display-message"].contains name
  (readOnly || Sessions.optionNumber g st .server "focus-events" == 0) &&
  (!canResize || !st.clients.any (fun c => !c.control && c.session.isSome)) &&
  !(name == "split-window" && has cmd 'O')

def readOnlyCommand (cmd : Parse.Cmd) : Bool :=
  let name := Panes.textOf (Sessions.entryName cmd)
  ["has-session", "list-sessions", "list-windows", "list-panes"].contains name ||
    (name == "display-message" && has cmd 'p')

def lifecycleEvents (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List Occurrence) :=
  if (Sessions.command (Sessions.entryName cmd)).isSome then
    sessionEvents g st inv cmd step
  else if (Panes.executor (Panes.textOf (Sessions.entryName cmd))).isSome then
    paneEvents g st inv cmd step
  else none

def lifecycleEventsWithGroups (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List TraceEntry) :=
  if (Sessions.command (Sessions.entryName cmd)).isSome then
    sessionEventsWithGroups g st inv cmd step
  else if (Panes.executor (Panes.textOf (Sessions.entryName cmd))).isSome then
    paneEventsWithGroups g st inv cmd step
  else none

def eventsOf (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Option (List Occurrence) := do
  if let .outside _ := step.status then none else
  if !observationSupported g st cmd then none else
  let lifecycle ← lifecycleEvents g st inv cmd step
  let events := lifecycle ++ closingEvents g st inv cmd step lifecycle
  if events.any (fun (snapshot, event) => hookMayRun snapshot event) then none else some events

inductive GuardKind where
  | begin
  | «end»
  | error
deriving DecidableEq, Repr

structure Guard where
  time : Int
  number : UInt32
  fromControlInput : Bool

def encodeGuard (guard : Guard) (kind : GuardKind) : Bytes :=
  let name := match kind with
    | .begin => "begin"
    | .end => "end"
    | .error => "error"
  bytes ("%" ++ name ++ " " ++ toString guard.time ++ " " ++ toString guard.number.toNat ++
    (if guard.fromControlInput then " 1" else " 0"))

structure ControlLines where
  depth : Nat := 0
  deferred : List Bytes := []
  ready : List Bytes := []

def writeNotification (q : ControlLines) (line : Bytes) : ControlLines :=
  if q.depth = 0 then { q with ready := q.ready ++ [line] }
  else { q with deferred := q.deferred ++ [line] }

def writeGuard (q : ControlLines) (guard : Guard) (kind : GuardKind) : ControlLines :=
  let ready := q.ready ++ [encodeGuard guard kind]
  match kind with
  | .begin => { q with ready, depth := q.depth + 1 }
  | .end | .error =>
    match q.depth with
    | 0 => { q with ready }
    | 1 => ⟨0, [], ready ++ q.deferred⟩
    | n + 2 => { q with ready, depth := n + 1 }

structure Control where
  number : UInt32 := 0
  lastReceived : List (Nat × UInt32) := []
  newLayouts : List Nat := []
  fromControlInput : Bool := true
  startup : Bool := false

def commandLines (step : Step) : List Bytes := step.lines ++ step.error.toList

def guardClose (step : Step) : GuardKind :=
  if step.status == .error then .error else .end

def framed (guard : Guard) (step : Step) (notifications : List Bytes) : List Bytes :=
  let openGuard := writeGuard {} guard .begin
  let printed := { openGuard with ready := openGuard.ready ++ commandLines step }
  let queued := notifications.foldl writeNotification printed
  (writeGuard queued guard (guardClose step)).ready

def notificationsFor (events : List Occurrence) (client : Nat) (json : Bool) : List Bytes :=
  events.filterMap fun (state, event) => renderWith state client json event

def startupExits (step : Step) (control : Control) (client : Nat) : Bool :=
  control.startup && step.state.clients[client]?.any (·.session.isNone)

def transcriptFor (st : State) (inv : Invocation) (step : Step) (guard : Guard)
    (control : Control) (events : List Occurrence) (client : Nat) : Option (Nat × List Bytes) := do
  let _ ← recipient st client
  let notifications := notificationsFor events client (control.newLayouts.contains client)
  if inv.client == some client then
    return (client, framed guard step notifications ++
      (if startupExits step control client then [bytes "%exit"] else []))
  return (client, notifications)

def transcript (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) (time : Int) (control : Control) : Option (Control × List (Nat × List Bytes)) := do
  let events ← eventsOf g st inv cmd step
  let itemNumber := control.number + 1
  let issuer := inv.client.filter fun idx => (recipient st idx).isSome
  let sent := issuer.elim control.lastReceived fun idx =>
    (idx, itemNumber) :: control.lastReceived.filter (fun entry => entry.1 != idx)
  let guard := ⟨time, itemNumber, control.fromControlInput⟩
  let lines := (List.range st.clients.length).filterMap (transcriptFor st inv step guard control events)
  let number := if control.startup && inv.client.isSome then itemNumber + 1 else itemNumber
  return ({ control with number, lastReceived := sent, startup := false }, lines)

def wire (lines : List Bytes) : Bytes := lines.flatMap (· ++ [10])

def runCommand (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Option Step :=
  (Sessions.run g st inv cmd).orElse fun () => Panes.run g st inv cmd

end Tmuxspec.Server.Events
