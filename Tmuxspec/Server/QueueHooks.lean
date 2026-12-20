import Tmuxspec.Server.QueueWait

namespace Tmuxspec.Server.Queue

open Parse (bytes)

def hookOption (st : State) (target : Find.FindState) (name : Bytes) : Option Options.Located :=
  let find := fun node => Options.get Options.catalog st.options node name
  (find (target.session.map Options.Node.session |>.getD .globalSession)).orElse fun _ =>
    (target.pane.bind (find ∘ Options.Node.pane)).orElse fun _ =>
      target.window.bind (find ∘ Options.Node.window)

def countHook (p : Params) (q : QueueData) (owner : Options.Node) (name : Bytes) : QueueData :=
  let old := (get q.hookCounts (owner, name)).getD {}
  { q with hookCounts := put q.hookCounts (owner, name) ⟨old.fires + 1, p.time q.number⟩ }

def trackHook (p : Params) (q : QueueData) (owner : Options.Node) (name : Bytes) : QueueData :=
  if p.literalCaller then countHook p q owner name else q

def hookEntryValues (entry : Options.Entry) : List (Nat × Bytes) :=
  match entry.value with
  | .scalar (.string value) => [(0, value)]
  | .array values => values.filterMap (fun
      | (.index index, .command text) => some (index, text)
      | _ => none) |>.mergeSort (fun a b => a.1 ≤ b.1)
  | _ => []

def enqueueHook (p : Params) (st : State) (q : QueueData) (name : Bytes)
    (target : Find.FindState) (formats : Hooks.Fields) (anchor : Option Item := none)
    (onlyOwner : Option Options.Node := none) (expandText : Bool := false) :
    Except Bytes QueueData := do
  let srv := toFind p.given st
  let current := validCurrent srv (Hooks.recover p.given st target)
  let entry := match onlyOwner with
    | none => hookOption st current name
    | some owner => Options.options_get_only Options.catalog st.options owner name
  let some (owner, entry) := entry | return q
  let q := countHook p q owner name
  let globalHook := anchor.all (fun item => (contextAt q item.context).globalHook)
  let commandLine := anchor.any (fun item => (contextAt q item.context).commandLine)
  let savedTarget := saveContextTarget st current
  let (q, ctx) := freshContext q { current, savedTarget, noHooks := true, formats, globalHook, commandLine }
  let client := anchor.bind Item.client
  let inv : Invocation := { client, current }
  let parseCtx := p.parseContext st inv current
  let flags := if Options.isUser name then { parseCtx.flags with oneGroup := true }
    else { oneGroup := true, noAlias := true, parseOnly := true }
  let parseCtx := { parseCtx with flags }
  let (q, _) ← (hookEntryValues entry).foldlM (fun (q, tail) (index, text) => do
    let text ← if expandText then
      match p.expand p.given st q inv current formats text with
      | none => .error (bytes "hook monitor command expansion")
      | some expanded => .ok expanded
    else .ok text
    let (q, result) : QueueData × Except Bytes (List Command) :=
      match if expandText then none else p.hookCommands st owner name index text with
      | some cmds => (q, .ok cmds)
      | none =>
        let (q, result, _) := parseInto p parseCtx q false text
        (q, result)
    match result with
    | .error _ =>
      if Options.isUser name then return (q, tail)
      else throw (bytes "stored hook command list unavailable")
    | .ok cmds =>
      match tail with
      | none => return (append q none ctx (commandBodies cmds), none)
      | some id =>
        let (q, id) := insertAfter q id client ctx (commandBodies cmds)
        return (q, some id))
    (q, anchor.map Item.id)
  return q

def eventHooksSuppressed (p : Params) (q : QueueData) (item : Item) : Bool :=
  let ctx := contextAt q item.context
  ctx.noHooks && (ctx.globalHook ||
    if p.literalCaller then !ctx.commandLine && (items q none).any (·.id == item.id)
    else item.client.isNone)

def waitForEvent (st : State) (q : QueueData) (prep : Prepared) :
    Except Bytes (QueueData × Disposition) := do
  let cmd := prep.command
  let name := cmd.args.head?.map valueText |>.getD []
  let fail := fun message => (error st q prep.client (some cmd) message, Disposition.error)
  if !Options.isUser name && !(Options.options_search Options.catalog name).any (·.isHook) then
    return fail (bytes "invalid event: " ++ name)
  let namedWaiters := q.eventWaiters.filter (·.name == name)
  if cmd.has 'l' then
    return (namedWaiters.foldl (fun q w => print st q prep.client (waiterName st q w.item)) q, .normal)
  if let some client := cmd.flag 'w' then
    let some waiter := namedWaiters.find? (fun w => waiterMatches st q w.item client)
      | return fail (bytes "waiter " ++ client ++ bytes " not found")
    let q := { q with eventWaiters := q.eventWaiters.filter (·.item != waiter.item) }
    return (continueItems q [waiter.item], .normal)
  if prep.client.isNone && !(contextAt q prep.parent.context).commandLine then
    return fail (bytes "not able to wait")
  let waiter : EventWaiter := ⟨prep.parent.id, name, cmd.flag 'F', cmd.has 'v', none⟩
  return ({ q with eventWaiters := q.eventWaiters ++ [waiter] }, .wait)

def eventFields (payload : Hooks.Payload) : Hooks.Fields :=
  Hooks.field "event" payload.name ++ payload.fields.filter (fun (key, _) => key.head? != some 95)

def eventPrintFields (payload : Hooks.Payload) : Hooks.Fields :=
  let fields := eventFields payload
  let visible := fields.filter fun (key, _) =>
    let suffix := bytes "_name"
    !(suffix.reverse.isPrefixOf key.reverse &&
      (get fields (key.take (key.length - suffix.length))).any
        (fun value => value.head? == some 36 || value.head? == some 64))
  visible.foldr (insertOrdered (fun a b => bytesLE a.1 b.1 = true)) []

def ignoresWaitEvent (st : State) (payload : Hooks.Payload) (waiter : EventWaiter) : Bool :=
  waiter.name != payload.name || waiter.pane.any (fun id => (paneById st id).isSome)

def notifyEventWaiters (p : Params) (st : State) (q : QueueData) (payload : Hooks.Payload) :
    Except Bytes QueueData := do
  let (q, kept) ← q.eventWaiters.foldlM (fun (q, kept) w => do
    if ignoresWaitEvent st payload w then return (q, w :: kept)
    let item := itemAt q w.item
    let client := item.bind Item.client
    let q := if w.verbose then (eventPrintFields payload).foldl (fun q (key, value) =>
      print st q client (key ++ [61] ++ value)) q else q
    let accepted ← match w.filter with
      | none => .ok true
      | some template =>
        let locals := Hooks.field "command" (bytes "wait-for") ++
          (item.map (fun item => (contextAt q item.context).formats)).getD [] ++ eventFields payload
        let expanded := match p.eventFilter with
          | some expand => expand st q client locals template
          | none => p.expand p.given st q {} {} locals template
        match expanded with
        | none => .error (bytes "wait-for event filter expansion")
        | some value => .ok (!value.isEmpty && value != [48])
    if accepted then return (continueItems q [w.item], kept)
    return (q, w :: kept)) (q, [])
  return { q with eventWaiters := kept.reverse }

def enqueueEvent (p : Params) (st : State) (q : QueueData) (payload : Hooks.Payload)
    (hooks : Bool := true) : Except Bytes QueueData := do
  let snapshot := payload.snapshot.getD st
  let q ← if hooks && Hooks.registered p.given.catalog snapshot payload.name then
    enqueueHook p snapshot q payload.name payload.target (Hooks.formats payload)
    else .ok q
  notifyEventWaiters p st q payload

def eventsFromOccurrences (p : Params) (before : State) (rows : List Events.Occurrence) : List Hooks.Payload :=
  rows.filterMap fun (snapshot, event) => Hooks.observed p.given before snapshot event

def monitorScope (prep : Prepared) (name : Option Bytes) : Except Bytes Options.Node :=
  let flags : Options.ScopeFlags := {
    pane := prep.command.has 'p', window := prep.command.has 'w', global := prep.command.has 'g'
    targetText := prep.command.flag 't' }
  let target : Options.Target := ⟨prep.target.session, prep.target.window, prep.target.pane⟩
  let scope := match name with
    | some name => Options.options_scope_from_name Options.catalog flags target name
    | none => Options.options_scope_from_flags flags target
  scope.mapError (·.getD (bytes "invalid scope"))

def monitorLive (st : State) (monitor : Hooks.Monitor) : Bool :=
  (Options.options_get_only Options.catalog st.options monitor.owner monitor.spec.name).isSome

def monitorFilter (st : State) (q : QueueData) : QueueData :=
  let hookMonitors := q.hookMonitors.filter (monitorLive st)
  let hookCounts := q.hookCounts.filter fun ((owner, name), _) =>
    (Options.options_get_only Options.catalog st.options owner name).isSome
  { q with hookMonitors, hookCounts }

def monitorRequest (prep : Prepared) : Except Bytes (Options.Node × Hooks.Subscription) := do
  let raw := (prep.command.flag 'B').getD []
  if prep.command.args.length > 1 then throw (bytes "too many arguments")
  let spec ← match Hooks.parseSubscription raw with
    | some spec => .ok spec
    | none =>
      if prep.command.has 'u' then .ok { name := raw, subject := .session, template := [] }
      else .error (bytes "invalid subscription: " ++ raw)
  if !Options.isUser spec.name then throw (bytes "monitor hook name must start with @")
  let owner ← monitorScope prep (some spec.name)
  return (owner, spec)

def hookErrorStep (st : State) (message : Bytes) : Step :=
  if message == bytes "format expansion unavailable" then
    { state := st, status := .outside message }
  else { state := st, status := .error, error := some message }

def monitorStep (p : Params) (st : State) (q : QueueData) (prep : Prepared) :
    Option (Step × QueueData) := do
  if prep.command.name != bytes "set-hook" || prep.command.has 'E' || !prep.command.has 'B' then
    none else
  let result : Except Bytes (Step × QueueData) := do
    let (owner, spec) ← monitorRequest prep
    let monitors := q.hookMonitors.filter (fun m => m.owner != owner || m.spec.name != spec.name)
    if prep.command.has 'u' then
      return (⟨st, .ok, [], none, none, []⟩, { q with hookMonitors := monitors })
    let localEntry := Options.options_get_only Options.catalog st.options owner spec.name
    let existing := localEntry.map (fun (_, e) => Options.options_to_string p.given.convert
      Options.catalog e none false)
    let value := prep.command.args.head?.map valueText
    let update := !prep.command.has 'o' || localEntry.isNone
    let value ← if update && prep.command.has 'F' then
      value.mapM (expand p st q prep)
      else .ok value
    let value := if !update then existing.getD [] else
      match value with
      | none => existing.getD []
      | some value => (if prep.command.has 'a' then existing.getD [] else []) ++ value
    let options := Options.options_replace st.options owner ⟨spec.name, .scalar (.string value)⟩
    let monitor : Hooks.Monitor :=
      { owner, spec, target := prep.target, truthOnly := prep.command.has 'T'
        session := match owner with
          | .server | .globalSession | .globalWindow => none
          | _ => prep.target.session
        due := q.alerts.now + 1 }
    return (⟨{ st with options }, .ok, [], none, none, []⟩,
      { q with hookMonitors := monitors ++ [monitor] })
  some (match result with
    | .ok result => result
    | .error message => (hookErrorStep st message, q))

def hookFailure (st : State) (q : QueueData) (prep : Prepared) (message : Bytes) :
    QueueData × Disposition :=
  (error st q prep.client (some prep.command) message, .error)

def explicitHook (p : Params) (st : State) (q : QueueData) (prep : Prepared) :
    Except Bytes (QueueData × Disposition) := do
  let args := prep.command.args
  if args.isEmpty then return hookFailure st q prep (bytes "missing argument")
  let fire := prep.command.has 'E'
  if fire && args.length != 1 then return hookFailure st q prep (bytes "too many arguments")
  let name ← expand p st q prep (valueText (args.headD (.text [])))
  if fire then
    if !Options.isUser name then return hookFailure st q prep (bytes "event name must start with @")
    let payload : Hooks.Payload := ⟨name, prep.target,
      Hooks.clientFields st prep.client ++ Hooks.targetFields st prep.target, some st⟩
    return (← enqueueEvent p st q payload (!eventHooksSuppressed p q prep.parent), .normal)
  let anchor := { prep.parent with client := prep.client }
  return (← enqueueHook p st q name prep.target (Hooks.field "hook" name) (some anchor), .normal)

def monitorOptionValue (monitor : Hooks.Monitor) : Bytes :=
  monitor.spec.name ++ [58] ++ monitor.spec.subject.text ++ [58] ++ monitor.spec.template

def monitorFields (monitor : Hooks.Monitor) : Hooks.Fields :=
  let number := fun n : Nat => bytes (toString n)
  [("option_name", monitor.spec.name), ("option_value", monitorOptionValue monitor),
    ("option_value_only", bytes "0"), ("option_is_parent", bytes "0"),
    ("option_is_array", bytes "0"), ("option_is_string", bytes "1"),
    ("option_is_hook", bytes "1"), ("option_is_user", bytes "1"),
    ("option_has_value", bytes "1"), ("option_array_key", []), ("option_has_array_key", bytes "0"),
    ("hook_monitor_target", monitor.spec.subject.text), ("hook_monitor_format", monitor.spec.template),
    ("hook_fire_count", number monitor.count.fires)].map (fun (key, value) => (bytes key, value)) ++
    (if monitor.count.last == 0 then [] else Hooks.field "hook_fire_time" (number monitor.count.last))

def showMonitors (p : Params) (st : State) (q : QueueData) (prep : Prepared) :
    Except Bytes (QueueData × Disposition) := do
  let named ← prep.command.args.head?.mapM (expand p st q prep ∘ valueText)
  let resolved : Except Bytes (Options.Node × Option Bytes) := do
    match named with
    | none => return (← monitorScope prep none, none)
    | some argument =>
      let (name, _) ← (Options.options_match Options.catalog argument).mapError fun
        | .ambiguous => bytes "ambiguous option: " ++ argument
        | _ => bytes "invalid option: " ++ argument
      return (← monitorScope prep (some name), some name)
  match resolved with
  | .error message => return hookFailure st q prep message
  | .ok (owner, name) =>
    if name.any (fun n => Options.isUser n &&
        (Options.options_get_only Options.catalog st.options owner n).isNone) then
      return hookFailure st q prep (bytes "invalid option: " ++ named.getD [])
    let selected := q.hookMonitors.filter (fun m => m.owner == owner && name.all (· == m.spec.name) && monitorLive st m)
    let sort := selected.mergeSort (fun a b => compare a.spec.name b.spec.name != .gt)
    let lines ← sort.mapM fun monitor => match prep.command.flag 'F' with
      | none => .ok (monitorOptionValue monitor)
      | some template => expand p st q prep template (monitorFields monitor)
    return (lines.foldl (fun q line => print st q prep.client line) q, .normal)

def hookTimingFields (q : QueueData) (owner : Options.Node) (name : Bytes) :
    Hooks.Fields :=
  let count := (get q.hookCounts (owner, name)).getD {}
  Hooks.field "hook_fire_count" (bytes (toString count.fires)) ++
    (if count.last == 0 then [] else Hooks.field "hook_fire_time" (bytes (toString count.last)))

def renderHookRows (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (owner : Options.Node) (entry : Options.Entry) (key : Option Options.Key) (template : Bytes)
    (inherited : Bool := false) (named : Bool := false) :
    Except Bytes (List Bytes) :=
  let keys := match key, entry.value with
    | none, .array rows => if rows.isEmpty then [none] else rows.map (some ∘ Prod.fst)
    | _, _ => [key]
  let valueOnly := (prep.command.flags.find? (·.1 == Parse.Args.ascii 'v')).map (·.2.count) |>.getD 0
  let isHook := (Options.options_table_entry Options.catalog entry).any (·.isHook)
  keys.mapM fun key =>
    let value := Options.options_to_string p.given.convert Options.catalog entry key false
    let hasValue := match entry.value with
      | .array _ => key.isSome
      | _ => true
    let isParent := inherited && (!named || hasValue)
    let fields :=
      [("option_name", entry.name), ("option_value", value),
       ("option_value_only", bytes (toString valueOnly)),
       ("option_is_parent", if isParent then bytes "1" else bytes "0"),
       ("option_is_array", if Options.options_is_array Options.catalog entry then bytes "1" else bytes "0"),
       ("option_is_string", if Options.options_is_string Options.catalog entry then bytes "1" else bytes "0"),
       ("option_is_hook", if isHook then bytes "1" else bytes "0"),
       ("option_is_user", if Options.isUser entry.name then bytes "1" else bytes "0"),
       ("option_has_value", if hasValue then bytes "1" else bytes "0"),
       ("option_array_key", (key.map Options.keyBytes).getD []),
       ("option_has_array_key", if key.isSome then bytes "1" else bytes "0")]
    let fields := fields.map (fun (key, value) => (bytes key, value))
    expand p st q prep template (fields ++ hookTimingFields q owner entry.name)

def entriesForHooksWith (st : State) (q : QueueData) (owner : Options.Node) (inherit : Bool) :
    List (Options.Node × Options.Entry × Bool) :=
  let users := (Options.options_entries st.options owner).filterMap fun entry =>
    if entry.name.head? == some 0 || (Options.options_table_entry Options.catalog entry).isSome then none
    else if Options.Command.isEvent st.options entry.name ||
        q.hookMonitors.any (fun m => m.owner == owner && m.spec.name == entry.name) then
      some (owner, entry, false)
    else none
  let builtins := Options.catalog.rows.toList.filterMap fun row =>
    if row.isHook && Options.Command.rowInScope row owner then
      match Options.options_get_only Options.catalog st.options owner row.name with
      | some (node, entry) => some (node, entry, false)
      | none =>
        if inherit then
          (Options.options_get Options.catalog st.options owner row.name).map fun (node, entry) =>
            (node, entry, true)
        else none
    else none
  users ++ builtins

def entriesForHooks (st : State) (q : QueueData) (owner : Options.Node) : List Options.Entry :=
  (entriesForHooksWith st q owner false).map (fun (_, entry, _) => entry)

def quietHookResult (quiet : Bool) (result : Except Bytes (List Bytes)) : Except Bytes (List Bytes) :=
  match result with
  | .ok lines => .ok lines
  | .error msg =>
    if quiet && msg != bytes "format expansion unavailable" then .ok [] else .error msg

def formattedHooks (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (template : Bytes) : Except Bytes (List Bytes) :=
  quietHookResult (prep.command.has 'q') do
    let name ← prep.command.args.head?.mapM (expand p st q prep ∘ valueText)
    let inherit := prep.command.has 'A'
    match name with
    | some argument =>
      let (name, key) ← (Options.options_match Options.catalog argument).mapError fun
        | .ambiguous => bytes "ambiguous option: " ++ argument
        | _ => bytes "invalid option: " ++ argument
      let owner ← monitorScope prep (some name)
      let located := match Options.options_get_only Options.catalog st.options owner name with
        | some (node, entry) => some (node, entry, false)
        | none =>
          if inherit then
            (Options.options_get Options.catalog st.options owner name).map fun (node, entry) =>
              (node, entry, true)
          else none
      match located with
      | none => if Options.isUser name then throw (bytes "invalid option: " ++ argument) else return []
      | some (node, entry, inherited) =>
        renderHookRows p st q prep node entry key template inherited true
    | none =>
      let owner ← monitorScope prep none
      (entriesForHooksWith st q owner inherit).foldlM (fun lines (node, entry, inherited) =>
        (renderHookRows p st q prep node entry none template inherited false).map (lines ++ ·)) []

def hookShowStep (p : Params) (st : State) (q : QueueData) (prep : Prepared) :
    Option (Step × QueueData) := do
  if prep.command.name != bytes "show-hooks" || prep.command.has 'B' then none else
  let lines ← match prep.command.flag 'F' with
    | some template => some (formattedHooks p st q prep template)
    | none =>
      if !prep.command.args.isEmpty || q.hookMonitors.isEmpty then none else
      some (quietHookResult (prep.command.has 'q') do
        let owner ← monitorScope prep none
        let valueOnly := prep.command.has 'v'
        return (entriesForHooksWith st q owner (prep.command.has 'A')).flatMap fun (_, entry, inherited) =>
          Options.Command.printEntry p.given.convert Options.catalog valueOnly entry none inherited)
  let step : Step := match lines with
    | .ok lines => { state := st, lines }
    | .error message => hookErrorStep st message
  some (step, q)

def monitorKey (subject : Hooks.Subject) (target : Find.FindState) : Find.FindState :=
  let link := target.link.map (fun l => { l with session := 0 })
  match subject with
  | .session => {}
  | .window _ | .allWindows => { window := target.window, link }
  | .pane _ | .allPanes => { pane := target.pane, link }

def monitorPayload (monitor : Hooks.Monitor) (st : State) (target : Find.FindState)
    (value old : Bytes) : Hooks.Payload :=
  let fields := Hooks.field "value" value ++ Hooks.field "last" old
  let fields := match monitor.spec.subject with
    | .session => fields ++ target.session.toList.flatMap (Hooks.sessionFields st "session")
    | .window _ | .allWindows => fields ++
        Hooks.targetFields st { target with pane := none }
    | .pane _ | .allPanes => fields ++ Hooks.targetFields st target
  ⟨monitor.spec.name, target, fields, some st⟩

def sampleMonitor (p : Params) (st : State) (q : QueueData) (monitor : Hooks.Monitor) :
    Except Bytes (QueueData × Hooks.Monitor) := do
  let now := q.alerts.now
  if now < monitor.due then return (q, monitor)
  let previous := match monitor.spec.subject with
    | .allPanes | .allWindows => []
    | _ => monitor.previous
  let (q, count, values) ← (Hooks.monitorTargets st monitor).foldlM
    (fun (q, count, values) target => do
      let inv : Invocation := { current := target }
      let some value := p.expand p.given st q inv target [] monitor.spec.template
        | throw (bytes "hook monitor format expansion")
      let key := monitorKey monitor.spec.subject target
      let old := get monitor.previous key
      let values := put values key value
      if Hooks.monitorChange monitor.truthOnly old value then
        let event := monitorPayload monitor st target value (old.getD [])
        let q ← enqueueHook p st q event.name event.target (Hooks.formats event)
          none (some monitor.owner) true
        let q ← notifyEventWaiters p st q event
        return (q, ⟨count.fires + 1, now⟩, values)
      return (q, count, values))
    (q, monitor.count, previous)
  return (q, { monitor with previous := values, count, due := now + 1 })

def sampleMonitors (p : Params) (st : State) (data : QueueData) : Except Bytes QueueData := do
  let (data, monitors) ← (data.hookMonitors.filter (monitorLive st)).foldlM
    (fun (q, samples) monitor => do
      let (q, monitor) ← sampleMonitor p st q monitor
      return (q, monitor :: samples)) (data, [])
  return { data with hookMonitors := monitors.reverse }

end Tmuxspec.Server.Queue
