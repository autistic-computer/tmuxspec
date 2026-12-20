import Tmuxspec.Server.Queue

namespace Tmuxspec.Server.Queue

open Parse (bytes)

def submitEvents (p : Params) (q : QState) (events : List Hooks.Payload) : Except Bytes QState := do
  let data ← events.foldlM (fun data event => enqueueEvent p q.state data event) q.queue
  return { q with queue := data }

def runEvents (p : Params) (q : QState) (events : List Hooks.Payload) : Result :=
  match submitEvents p q events with
  | .ok next => run p next
  | .error reason => .outside reason

def presentAlert (data : QueueData) (item : Alerts.Presentation) : QueueData :=
  let client := some item.client
  let data := if item.bell then emit data client .terminal [7] else data
  item.message.elim data (emit data client .status)

def postAlerts (p : Params) (q : QState) (effect : Alerts.Effect) : Except Bytes QState := do
  let data := { q.queue with alerts := effect.timers }
  let data := effect.presentation.foldl presentAlert data
  let data ← effect.events.foldlM (fun data event => enqueueEvent p effect.state data event) data
  return ⟨effect.state, data⟩

def submitInput (p : Params) (q : QState) (input : Alerts.Input) : Except Bytes QState := do
  let initial : Alerts.Effect := ⟨q.state, q.queue.alerts, [], []⟩
  let settled := Alerts.settleSelections p.given initial
  let some delivered := Alerts.deliver p.given settled.state settled.timers input
    | throw (bytes "no such alert pane")
  let state ← postAlerts p q { delivered with
    events := settled.events ++ delivered.events
    presentation := settled.presentation ++ delivered.presentation }
  match input with
  | .tick _ => return { state with queue := ← sampleMonitors p state.state state.queue }
  | _ => return state

def runInput (p : Params) (q : QState) (input : Alerts.Input) : Result :=
  match submitInput p q input with
  | .ok q => run p q
  | .error reason => .outside reason

def alertCommand (p : Params) (st : State) (prep : Prepared) : Option Step := do
  if !prep.command.has 'a' then none else
  let name := prep.command.name
  let next := name == bytes "next-window" ||
    (name == bytes "select-window" && prep.command.has 'n')
  let previous := name == bytes "previous-window" ||
    (name == bytes "select-window" && prep.command.has 'p')
  if !next && !previous then none else
  let s ← prep.target.session.bind (sessionById st)
  some (Alerts.navigation p.given st s (!next))

def commandAlertEffects (p : Params) (before : State) (data : QueueData) (prep : Prepared)
    (step : Step) (occurrences : List Events.Occurrence) : Alerts.Effect :=
  let effect : Alerts.Effect := ⟨step.state, data.alerts, [], []⟩
  if step.status != .ok then effect else
  let cmd := prep.command
  let swap := cmd.name == bytes "swap-window"
  let reindexed := cmd.name == bytes "move-window" && cmd.has 'r' ||
    ([bytes "new-window", bytes "break-pane"].contains cmd.name && (cmd.has 'a' || cmd.has 'b'))
  let state := Alerts.reconcileMasks before effect.state swap reindexed
  let effect := Alerts.afterSelection p.given before { effect with state }
  let effect := if prep.command.name == bytes "kill-session" && prep.command.has 'C' then
    prep.target.session.elim effect (Alerts.clearSession effect) else effect
  let hasSilence := prep.command.args.head?.any (fun arg => valueText arg == bytes "monitor-silence")
  let effect := if [bytes "set-option", bytes "set-window-option"].contains prep.command.name &&
      hasSilence then Alerts.resetAllTimers p.given effect else effect
  occurrences.foldl (fun effect (_, event) =>
    match event with
    | .clientSessionChanged _ session _ => Alerts.attach p.given effect session
    | _ => effect) effect

def stageCommandEvents (p : Params) (before : State) (data : QueueData) (prep : Prepared)
    (step : Step) (occurrences : List Events.Occurrence)
    (extra : List Hooks.Payload := []) : Step × QueueData :=
  let effect := commandAlertEffects p before data prep step occurrences
  let occurrences := eventsFromOccurrences p before occurrences
  let data := effect.presentation.foldl presentAlert
    { data with alerts := effect.timers, pendingHooks := some (effect.events ++ occurrences ++ extra) }
  ({ step with state := effect.state }, data)

end Tmuxspec.Server.Queue
