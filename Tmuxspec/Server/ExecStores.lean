import Tmuxspec.Server.OptionEffects
import Tmuxspec.Server.EventsPanes
import Tmuxspec.Layout.JsonLex

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open Sessions (has flag positionals entryName)

def targetWith (g : Given) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (type : Find.FindType) (canFail : Bool := false) : Except Diagnostic Find.FindState :=
  match resolveTarget g full.state inv (flag cmd 't') type { canFail } with
  | .found target => .ok target
  | .failed error reported target =>
    if reported then .error (.error (some error))
    else if canFail then .ok target else .error (.error none)
  | .fatal => .error (unsupported "target resolution")

def target (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (type : Find.FindType) (canFail : Bool := false) : Except Diagnostic Find.FindState :=
  targetWith (given params full) full inv cmd type canFail

def expand (params : Params) (full : Full) (inv : Invocation)
    (target : Find.FindState) (format : Bytes) : Except Diagnostic Bytes :=
  let context := formatContext params full.environment (some full.buffers)
  match expandScopedResult context full.state inv target params.formatLocals format with
  | .ok line => .ok (Parse.Lex.cString line)
  | .error reason => .error (unsupported (formatFailure "format expansion" reason))

def commandInvocation (inv : Invocation) (name : Bytes) : Invocation :=
  { inv with formatLocals := (bytes "command", name) :: inv.formatLocals }

def expandFromTarget (params : Params) (full : Full) (inv : Invocation)
    (target : Find.FindState) (format : Bytes) : Except Diagnostic Bytes := do
  let st := full.state
  let creator := inv.client.bind (st.clients[·]?)
  let targetInv := Sessions.withTargetClient (given params full) st inv
  let client := targetInv.client.bind (st.clients[·]?)
  let scope := Formats.defaults st creator client (target.session.bind (sessionById st))
    (target.link.bind (Formats.resolveLink st)) (target.pane.bind (paneById st)) []
  let (engine, scope) := scopedFormat (formatContext params full.environment (some full.buffers))
    st inv scope params.formatLocals false false
  let line ← (Format.expand engine scope {} format).mapError fun reason =>
    unsupported (formatFailure "format expansion" reason)
  return Parse.Lex.cString line

def complete (full : Full) (lines : List Bytes) (error : Option Bytes)
    (events : List Bytes := []) (sent : List (Nat × Bytes) := [])
    (fileWrite : Option Buffers.FileWrite := none)
    (bufferEvents : List Buffers.Event := []) (completionError : Option Bytes := none)
    (resizedWindows : List Nat := []) (optionResizes : List Events.Occurrence := []) : Outcome :=
  .step { full, lines, error, status := if error.isSome then .error else .ok,
          events := events ++ if error.isSome then [bytes "command-error"] else [],
          sent, fileWrite, bufferEvents, completionError, resizedWindows, optionResizes }

private def displayJson : Nat → LayoutJson.Value → Bytes
  | 0, _ => []
  | depth + 1, value =>
    let quote := fun text : Bytes => 34 :: text ++ [34]
    match value with
    | .str raw => quote raw
    | .num n => Format.decimal n
    | .bool b => bytes (if b then "true" else "false")
    | .array items => 91 :: List.intercalate [44] (items.map (displayJson depth)) ++ [93]
    | .object fields =>
      let sorted := fields.mergeSort fun a b => Format.byteCompare a.1 b.1 != .gt
      123 :: List.intercalate [44] (sorted.map fun (key, child) =>
        quote key ++ [58] ++ displayJson depth child) ++ [125]

private def displayTrace (engine : Format.Given Formats.Scope) (scope : Formats.Scope) :
    Bytes → Except Diagnostic (Bytes × List Bytes)
  | [] => .ok ([], [])
  | 35 :: 123 :: rest => do
    let key := rest.takeWhile (· != 125)
    if !(rest.drop key.length).head?.isSome ||
        !key.all (fun b => Parse.Args.isAlnum b || [45, 64, 95].contains b) then
      throw (unsupported "display-message format trace")
    let found ← (Format.lookupValue engine scope [] {} key).mapError fun reason =>
      unsupported (formatFailure "display format" reason)
    let value := found.getD []
    let (tail, trace) ← displayTrace engine scope (rest.drop (key.length + 1))
    let lookup := bytes "format '" ++ key ++ (found.elim (bytes "' not found") (bytes "' found: " ++ ·))
    return (value ++ tail,
      [bytes "found #{}: " ++ key, lookup, bytes "replaced '" ++ key ++ bytes "' with '" ++ value ++ [39]] ++ trace)
  | 35 :: _ => .error (unsupported "display-message format trace")
  | first :: rest =>
    (displayTrace engine scope rest).map fun (tail, trace) => (first :: tail, trace)
termination_by input => input.length
decreasing_by all_goals simp <;> omega

private def displayExpand (engine : Format.Given Formats.Scope) (scope : Formats.Scope)
    (cmd : Parse.Cmd) (input : Bytes) : Except Diagnostic (Bytes × List Bytes) := do
  let input := Parse.Lex.cString input
  if has cmd 'l' then return (input, [])
  let timed : Format.Flags := { time := true }
  if has cmd 'v' then
    let timedInput ← (Format.timePass engine timed input).mapError fun _ =>
      unsupported "display-message clock format"
    let (value, steps) ← displayTrace engine scope timedInput
    let trace := if input.isEmpty then [] else
      [bytes "expanding format: " ++ input] ++
      (if !input.contains 37 then []
       else if timedInput.isEmpty then [bytes "format is too long"]
       else if timedInput == input then []
       else [bytes "after time expanded: " ++ timedInput]) ++
      (if input.contains 37 && timedInput.isEmpty then []
       else steps ++ [bytes "result is: " ++ value])
    return (value, trace.map (bytes "# " ++ ·))
  let output ← (Format.expand engine scope timed input).mapError fun reason =>
    unsupported (if reason == .strftime then "display-message clock format"
      else formatFailure "display format" reason)
  return (Parse.Lex.cString output, [])

private def displayTarget (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) :
    Except Diagnostic (Find.FindState × Option Bytes) :=
  match resolveTarget g st inv (flag cmd 't') .pane { canFail := true } with
  | .found target => .ok (target, none)
  | .failed err reported target => .ok (target, if reported then some err else none)
  | .fatal => .error (unsupported "target resolution")

def bufferWidths (params : Params) (data : Bytes) : List (Bytes × UInt8) :=
  params.bufferCharacterWidths ++
    (Buffers.scanUtf8 (fun _ _ => none) (fun unit =>
      match unit with
      | [195, _] => some (unit, (1 : UInt8))
      | _ => none) data).filterMap id

private def displayControl (params : Params) (client : Client) (line : Bytes) :
    Except Diagnostic Bytes := do
  let message := bytes "%message " ++ Buffers.scanVis (fun byte next =>
    if Buffers.graphic byte || byte == 9 || byte == 10 then [byte]
    else Parse.visByte .bare byte next) line
  if Clients.clientHas client "UTF-8" then return message
  let widths := (Format.decode message).filterMap fun unit => do
    let point ← unit.point.filter (128 ≤ ·)
    let width ← (Format.pointWidth params.formatWidths point).toOption
    some (unit.raw, width.toUInt8)
  let some sanitized := Buffers.sanitizeControl (bufferWidths params message ++ widths) message |
    throw (unsupported "control output character width")
  return sanitized

private def displayReply (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    Except Diagnostic (StepStatus × List Bytes × Option Bytes × List Bytes × List (Nat × Bytes)) := do
  let st := full.state
  let g := Panes.floatingTargetGiven (given params full) st cmd
  let (target, targetError) ← displayTarget g st inv cmd
  let json := has cmd 'j'
  if has cmd 'I' && !json then
    let some (_, pane) := target.pane.bind (paneById st) | return (.ok, [], none, [], [])
    if pane.pid != 0 then throw (.error (some (bytes "pane is not empty")))
    if (Clients.callingClient st inv).any (·.session.isSome) then return (.ok, [], none, [], [])
    throw (unsupported "display-message -I pane input")
  let argument := (positionals cmd).head?
  if has cmd 'F' && argument.isSome then
    throw (.error (some (bytes "only one of -F or argument must be given")))
  if has cmd 'd' then
    if let .error err := Panes.numeric (flag cmd 'd') 0 4294967295 then
      throw (.error (some (bytes "delay " ++ err)))
  if has cmd 'a' && !json then throw (unsupported "display-message format enumeration")
  let recipient := Clients.currentClient g st inv (flag cmd 'c')
  let client := recipient >>= (st.clients[·]?)
  let env := reconcileEnvironment st full.environment
  let ctx := formatContext params env (some full.buffers)
  let inv := commandInvocation inv (bytes "display-message")
  let session := target.session.bind (sessionById st)
  let formatClient := session.bind fun s =>
    (client.filter (·.session == some s.id)).orElse fun _ => Formats.bestFormatClient st s
  let scope := Formats.defaults st (Clients.callingClient st inv) formatClient session
    (target.link.bind (Formats.resolveLink st)) (target.pane.bind (paneById st)) []
  let (engine, scope) := scopedFormat ctx st inv scope params.formatLocals false false
  let template := (argument.or (flag cmd 'F')).getD (if json then [] else Panes.displayTemplate)
  let (line, trace) ← displayExpand engine scope cmd template
  let read := if json then (LayoutJson.readValue line).map (displayJson (line.length + 1)) else .ok line
  if let .error err := read then return (.error, trace, some err.message, [bytes "command-error"], [])
  let line := read.toOption.getD []
  let (printed, notices) ←
    if has cmd 'p' then pure ([line], [])
    else match recipient, client with
      | some index, some client => do
        if !client.control then throw (unsupported "terminal status message")
        let line ← displayControl params client line
        if inv.client == some index then pure (line.splitOn 10, [])
        else pure ([], [(index, line)])
      | _, _ => pure ([], [])
  let server := toFind g st
  let hook := Find.validState server target || Find.validState server inv.current ||
    (Find.fromClient server inv.client {}).isSome
  let events := if hook then [bytes "after-display-message"] else []
  return (.ok, trace ++ printed, targetError, events, notices)

def runDisplayMessage (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Outcome :=
  match displayReply params full inv cmd with
  | .ok (status, lines, error, events, controlOutput) =>
    .step { full, status, lines, error, events, controlOutput }
  | .error err => diagnose full err

theorem runDisplayMessage_frame {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (ran : runDisplayMessage params full inv cmd = .step result) :
    result.full = full := by
  cases reply : displayReply params full inv cmd with
  | ok value =>
    obtain ⟨status, lines, error, events, controlOutput⟩ := value
    simp only [runDisplayMessage, reply] at ran
    cases ran
    rfl
  | error diagnostic =>
    cases diagnostic <;> simp [runDisplayMessage, reply, diagnose, report, familyOutside] at ran
    cases ran
    rfl

theorem runDisplayMessage_ne_invariant (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) {rejection : InvariantCheck} :
    runDisplayMessage params full inv cmd ≠ .rejected rejection := by
  cases reply : displayReply params full inv cmd with
  | ok value =>
    obtain ⟨status, lines, error, events, controlOutput⟩ := value
    simp [runDisplayMessage, reply]
  | error diagnostic =>
    cases diagnostic <;> simp [runDisplayMessage, reply, diagnose, report, familyOutside]

theorem runDisplayMessage_literal_total (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (literal : has cmd 'l' = true) (printed : has cmd 'p' = true)
    (noInput : has cmd 'I' = false) (noEnumeration : has cmd 'a' = false)
    (noJson : has cmd 'j' = false) (noDelay : has cmd 'd' = false)
    (noTemplate : has cmd 'F' = false)
    (target : resolveTarget (Panes.floatingTargetGiven (given params full) full.state cmd)
      full.state inv (flag cmd 't') .pane { canFail := true } ≠ .fatal) :
    ∃ result, runDisplayMessage params full inv cmd = .step result := by
  cases resolved : resolveTarget (Panes.floatingTargetGiven (given params full) full.state cmd)
      full.state inv (flag cmd 't') .pane { canFail := true } with
  | fatal => exact (target resolved).elim
  | found _ | failed _ _ _ =>
    simp [runDisplayMessage, displayReply, displayTarget, resolved, displayExpand,
      literal, printed, noInput, noEnumeration, noJson, noDelay, noTemplate,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

def replaceOptions (original next : Options.World) : Options.World :=
  { next with
    sessions := original.sessions.map (fun (id, tree) =>
      (id, (Options.nodeTree next (.session id)).getD tree))
    windows := original.windows.map (fun (id, tree) =>
      (id, (Options.nodeTree next (.window id)).getD tree))
    panes := original.panes.map (fun row =>
      { row with tree := (Options.nodeTree next (.pane row.id)).getD row.tree }) }

def isOptionShow (name : Bytes) : Bool :=
  (["show-options", "show-window-options", "show-hooks"].map bytes).contains name

def isOptions (name : Bytes) : Bool :=
  isOptionShow name || (["set-option", "set-window-option", "set-hook"].map bytes).contains name

def optionNeedsObservation (name : Bytes) : Bool :=
  (["codepoint-widths", "input-buffer-size", "user-keys"].map bytes).contains name

def queueHookName (name : Bytes) : Bool :=
  (bytes "after-").isPrefixOf name ||
  (["command-error",
    "alert-activity", "alert-bell", "alert-silence",
    "pane-activity", "pane-bell",
    "client-active", "client-attached", "client-closed", "client-created",
    "client-detached", "client-session-changed",
    "marked-pane-changed",
    "pane-created", "pane-moved", "pane-resized", "pane-title-changed",
    "session-added-to-group", "session-closed", "session-created",
    "session-removed-from-group", "session-renamed", "session-window-changed",
    "window-closed", "window-created", "window-layout-changed", "window-linked",
    "window-pane-changed", "window-renamed", "window-resized",
    "window-unlinked", "window-unzoomed", "window-zoomed"].map bytes).contains name

def optionEffects : Option Options.Command.SetAction → Bool
  | some (.scalar _ name ..) | some (.unset _ name ..) => optionNeedsObservation name
  | some (.array _ row ..) =>
    optionNeedsObservation row.name || (row.isHook && !queueHookName row.name)
  | _ => false

def optionTarget (st : State) (target : Find.FindState) : Options.Target :=
  let window := target.link.bind fun ref =>
    (sessionById st ref.session).bind fun session => (linkAt session ref.index).map Winlink.window
  { targetOf target with session := (target.link.map (·.session)).or target.session, window }

def optionPaneSweep (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (cv : Options.Convert) (scope : Options.Target) : Option Options.Output := do
  if !has cmd 'U' then none else
  let .ok (some (.unset panes name entry key)) :=
    Options.Command.setPlan cv params.catalog full.state.options scope cmd | none
  if panes.isEmpty then none else
  let raw ← flag cmd 't'
  let tail := (raw.splitOn 58).getLast?.getD raw
  if tail.head? != some 64 then none else
  let .found sweep := resolveTarget (given params full) full.state inv (some tail) .window {} | none
  let id ← sweep.window
  let window ← windowById full.state id
  some (Options.Command.applySet cv params.catalog full.state.options (.unset (window.panes.map Pane.id) name entry key))

def afterStore (params : Params) (full : Full) (inv : Invocation)
    (target : Find.FindState) (name : Bytes) (error : Option Bytes) : List Bytes :=
  if error.isSome then []
  else (Sessions.automaticHook (given params full) full.state inv target
    ("after-" ++ String.fromUTF8! (ByteArray.mk name.toArray))).map bytes

structure OptionRow where
  entry : Options.Entry
  key : Option Options.Key := none
  inherited : Bool := false
  hasValue : Bool := true

def rowsForOption (entry : Options.Entry) (key : Option Options.Key) (inherited : Bool)
    (named : Bool) : List OptionRow :=
  match key, entry.value with
  | none, .array [] => [⟨entry, none, inherited && !named, false⟩]
  | none, .array items => items.map fun (key, _) => ⟨entry, some key, inherited, true⟩
  | _, _ => [⟨entry, key, inherited, true⟩]

def allOptionRows (cat : Options.Catalog) (world : Options.World) (cmd : Parse.Cmd) (node : Options.Node)
    (monitors : List (Options.Node × Bytes) := []) : List OptionRow :=
  let hooks := entryName cmd == bytes "show-hooks"
  let includeHooks := has cmd 'H'
  let users := (Options.options_entries world node).flatMap fun entry =>
    if entry.name.head? == some 0 || (Options.options_table_entry cat entry).isSome then []
    else
      let event := Options.Command.isEvent world entry.name || monitors.contains (node, entry.name)
      if (if hooks then event else !event || includeHooks) then rowsForOption entry none false false
      else []
  let builtins := cat.rows.toList.flatMap fun row =>
    if Options.Command.rowInScope row node && (if hooks then row.isHook else !row.isHook || includeHooks) then
      match Options.Command.picked cat world node row.name (has cmd 'A') with
      | some (entry, inherited) => rowsForOption entry none inherited false
      | none => []
    else []
  users ++ builtins

def showOptionLines (cv : Options.Convert) (cat : Options.Catalog) (world : Options.World)
    (cmd : Parse.Cmd) (node : Options.Node) (monitors : List (Options.Node × Bytes)) : List Bytes :=
  let hooks := entryName cmd == bytes "show-hooks"
  let includeHooks := has cmd 'H'
  let render := Options.Command.printEntry cv cat (has cmd 'v')
  let users := (Options.options_entries world node).flatMap fun entry =>
    if entry.name.head? == some 0 || (Options.options_table_entry cat entry).isSome then []
    else
      let event := Options.Command.isEvent world entry.name || monitors.contains (node, entry.name)
      if (if hooks then event else !event || includeHooks) then render entry none false else []
  let builtins := cat.rows.toList.flatMap fun row =>
    if Options.Command.rowInScope row node && (if hooks then row.isHook else !row.isHook || includeHooks) then
      match Options.Command.picked cat world node row.name (has cmd 'A') with
      | none => []
      | some (entry, inherited) => render entry none inherited
    else []
  users ++ builtins

def optionRows (cat : Options.Catalog) (cv : Options.Convert) (world : Options.World) (cmd : Parse.Cmd)
    (scope : Options.Target) (monitors : List (Options.Node × Bytes) := []) : Except Bytes (List OptionRow) :=
  let result := match (positionals cmd).head? with
    | none =>
      match Options.options_scope_from_flags (Options.Command.scopeFlags cmd) scope with
      | .ok node => .ok (allOptionRows cat world cmd node monitors)
      | .error reason => .error (reason.getD (bytes "invalid scope"))
    | some raw => do
      let argument := cv.expand raw
      let (node, name, key) ← Options.Command.resolve cat cmd scope argument
      match Options.Command.picked cat world node name (has cmd 'A') with
      | some (entry, inherited) => return rowsForOption entry key inherited true
      | none =>
        if Options.isUser name then throw (Options.Command.invalidName argument)
        else return []
  if has cmd 'q' then .ok (result.toOption.getD []) else result

def optionLocals (cat : Options.Catalog) (cv : Options.Convert) (cmd : Parse.Cmd) (row : OptionRow) : Format.Locals :=
  let metadata := Options.options_table_entry cat row.entry
  let value := if row.hasValue then Options.options_to_string cv cat row.entry row.key false else []
  [(bytes "option_name", row.entry.name),
   (bytes "option_value", value),
   (bytes "option_value_only", Formats.natText ((Sessions.flagUse cmd 'v').map (·.count) |>.getD 0)),
   (bytes "option_is_parent", Format.boolean row.inherited),
   (bytes "option_is_array", Format.boolean (Options.options_is_array cat row.entry)),
   (bytes "option_is_string", Format.boolean (Options.options_is_string cat row.entry)),
   (bytes "option_is_hook", Format.boolean (metadata.any (·.isHook))),
   (bytes "option_is_user", Format.boolean metadata.isNone),
   (bytes "option_has_value", Format.boolean row.hasValue),
   (bytes "option_array_key", (row.key.map Options.keyBytes).getD []),
   (bytes "option_has_array_key", Format.boolean row.key.isSome)]

def hookTimingLookup (engine : Format.Given Formats.Scope) : Format.Given Formats.Scope :=
  { engine with lookup := fun scope mode locals name =>
    if name == bytes "hook_fire_count" || name == bytes "hook_fire_time" then
      Format.Value.outside .observation
    else engine.lookup scope mode locals name }

def formatOptions (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (t : Find.FindState) (cv : Options.Convert) (template : Bytes) :
    Except Diagnostic Options.Output := do
  let world := full.state.options
  match optionRows params.catalog cv world cmd (optionTarget full.state t) params.hookMonitors with
  | .error error => return ⟨world, [], some error⟩
  | .ok rows =>
    let context := formatContext params full.environment (some full.buffers)
    let engine := formatEngine context full.state
    let engine := if entryName cmd == bytes "show-hooks" then hookTimingLookup engine else engine
    let lines ← rows.mapM fun row =>
      let locals := optionLocals params.catalog cv cmd row ++ inv.formatLocals ++ params.formatLocals
      let scope := { Formats.scopeOf full.state inv t with names := locals.reverse }
      match Format.expand engine scope {} template with
      | .ok line => pure (Parse.Lex.cString line)
      | .error reason => throw (unsupported (formatFailure "option row format expansion" reason))
    return ⟨world, lines, none⟩

def optionReply (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    Except Diagnostic (Find.FindState × Options.Output × Option Bytes × List (Nat × (Nat × Nat))) := do
    let name := entryName cmd
    let inv := commandInvocation inv name
    let window := name == bytes "set-window-option" || name == bytes "show-window-options"
    let g := given params full
    let got := if window then targetWith g full inv cmd .window true
      else targetWith (Panes.floatingTargetGiven g full.state cmd) full inv cmd .pane true
    let recover := has cmd 'g' && has cmd 'q' && flag cmd 't' == some (bytes "@")
    let (t, diagnostic) ← match got with
      | .ok t => pure (t, none)
      | .error (.error (some msg)) =>
        if recover && msg == bytes "no current client" then pure ({}, some msg)
        else throw (.error (some msg))
      | .error error => throw error
    let opts := full.state.options
    let showOnly := isOptionShow name
    if name == bytes "set-hook" && (['B', 'E', 'R', 'T'].any (has cmd)) then
      throw (unsupported "hook event, monitor or timing")
    if name == bytes "show-hooks" && has cmd 'B' then throw (unsupported "hook monitors")
    let args := positionals cmd
    let nameArg := args.head?
    let valueArg := if !showOnly && has cmd 'F' then args[1]? else none
    let nameValue ← nameArg.mapM (expandFromTarget params full inv t)
    let valueValue ← valueArg.mapM (expandFromTarget params full inv t)
    let convert := conversion params full.environment
    let expandArgument := fun raw =>
      if nameArg == some raw then nameValue.getD raw
      else if valueArg == some raw then valueValue.getD raw else raw
    let cv := { convert with expand := expandArgument }
    let scope := optionTarget full.state t
    let host : Options.Host := { env := Env.toParseEnv full.environment.global }
    let action := if showOnly then none
      else (Options.Command.setPlan cv params.catalog opts scope cmd).toOption.join
    if optionEffects action then throw (unsupported "option runtime effects")
    if !showOnly && Options.changesEnv host opts cmd then
      throw (unsupported "option command changes the parser environment")
    if showOnly then
      if let some template := flag cmd 'F' then
        return (t, ← formatOptions params full inv cmd t cv template, none, full.state.scrollbarStyles)
      if args.isEmpty && !params.hookMonitors.isEmpty && !has cmd 'H' && name != bytes "show-hooks" then
        let out : Options.Output := match Options.options_scope_from_flags (Options.Command.scopeFlags cmd) scope with
          | .ok node => ⟨opts, showOptionLines cv params.catalog opts cmd node params.hookMonitors, none⟩
          | .error cause =>
            if has cmd 'q' then ⟨opts, [], none⟩
            else ⟨opts, [], some (cause.getD (bytes "invalid scope"))⟩
        let diagnostic := if params.targetErrorsReported then none else diagnostic
        return (t, { out with error := out.error.or diagnostic }, none, full.state.scrollbarStyles)
    let some result := (optionPaneSweep params full inv cmd cv scope).orElse
      (fun _ => Options.run cv params.catalog opts scope cmd)
      | throw (unsupported "option command")
    if result.error.any Options.outside then throw (unsupported "option conversion or scope")
    let diagnostic := if params.targetErrorsReported then none else diagnostic
    let pushed := if result.error.isNone then action.bind (·.pushedName) else none
    let after := { full.state with options := replaceOptions opts result.world }
    let styles ← OptionEffects.scrollbarStylesAfter (formatContext params full.environment) after pushed
    return (t, { result with error := result.error.or diagnostic }, pushed, styles)

def manualRestorePlan (params : Params) (before after : State) : Clients.ResizePlan :=
  let g := given params { state := after }
  after.windows.filterMap fun w => do
    if !Clients.manualSize g after w.id || Clients.manualSize g before w.id then none else
    let base ← w.layout.manual.or (params.savedWindowSize w.id)
    let aggressive := Sessions.optionNumber g after (.window w.id) "aggressive-resize" != 0
    let candidates := ((Sizes.relevantSizeClients after w).filter fun (s, _) =>
      !aggressive || (linkAt s s.current).any (·.window == w.id)).map Prod.snd
    let size := candidates.foldl (fun size c =>
      if c.windowSizeChanged then
        (c.windowSizes.lookup w.id).elim size (Sizes.minimumSize size)
      else size) base
    let current := (params.deferredWindowSize w.id).getD (Formats.floatingWindowSize w)
    if current == size then none else some (w.id, size)

def restoreManualWindows (params : Params) (before after : State) : Clients.Change after :=
  let g := given params { state := after }
  (Clients.applyResizePlan after (manualRestorePlan params before after) (some g)).1

def runOptions (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Outcome :=
  match optionReply params full inv cmd with
  | .error error => diagnose full error
  | .ok (t, result, pushed, styles) =>
    let name := entryName cmd
    let afterOpts := { full.state with
      options := replaceOptions full.state.options result.world, scrollbarStyles := styles }
    let restorePlan := if isOptionShow name || result.error.isSome then []
      else manualRestorePlan params full.state afterOpts
    let restoreGiven := given params { full with state := afterOpts }
    if restorePlan.any (fun (id, _) =>
        (windowById afterOpts id).any fun w => (Panes.scrollbarExtraOption restoreGiven afterOpts w).isNone) then
      beyond ScrollbarGeometry.missingReason
    else
    let next := if isOptionShow name then full else
      let restored := (restoreManualWindows params full.state afterOpts).state
      let state := OptionEffects.applyState (given params { full with state := restored }) restored pushed
      { full with state, keys := OptionEffects.applyKeyStore state pushed inv.client full.keys }
    let resized := restorePlan.map Prod.fst
    let paneResizes := if OptionEffects.paneGeometryPush pushed then
        Events.optionPaneResizes (formatContext params full.environment) full.state afterOpts
      else []
    complete next result.lines result.error (afterStore params full inv t name result.error)
      [] none [] none resized paneResizes

def isEnvironment (name : Bytes) : Bool :=
  name == bytes "set-environment" || name == bytes "show-environment"

def environmentReply (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    Except Diagnostic (Find.FindState × Env.Step) := do
    let t ← target params full inv cmd .session true
    let envTarget : Env.Target := ⟨t.session, Env.Command.targetText cmd⟩
    let name := entryName cmd
    let showOnly := name == bytes "show-environment"
    let args := Env.Command.positionals cmd
    let value ← if !showOnly && has cmd 'F' &&
        args.head?.any (fun key => !key.data.isEmpty && !key.data.contains 61) then
      let inv := commandInvocation inv name
      args[1]?.mapM (fun value => expandFromTarget params full inv t value.data)
      else pure none
    let some result := Env.run full.environment cmd envTarget (fun raw => value.getD raw)
      | throw (unsupported "environment command")
    return (t, result)

def runEnvironment (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Outcome :=
  match environmentReply params full inv cmd with
  | .error error => diagnose full error
  | .ok (t, result) =>
    let name := entryName cmd
    let next := if name == bytes "show-environment" then full
      else { full with environment := reconcileEnvironment full.state result.store }
    complete next result.lines result.error (afterStore params full inv t name result.error)

def isBuffer (name : Bytes) : Bool :=
  (["set-buffer", "show-buffer", "delete-buffer", "paste-buffer", "list-buffers", "save-buffer",
    "load-buffer"].map bytes).contains name

def bufferTarget (params : Params) (full : Full) (inv : Invocation) : Find.FindState :=
  let srv := toFind (given params full) full.state
  let client := Find.findClient srv ⟨inv.client, inv.current⟩ none
  (Find.fromClient srv client {}).getD {}

def bufferFormatResult (params : Params) (full : Full) (inv : Invocation)
    (vars : List (Bytes × Bytes)) (input : Bytes) : Format.Result :=
  let context := formatContext params full.environment (some full.buffers)
  let scope : Formats.Scope :=
    { names := (inv.formatLocals ++ params.formatLocals).reverse,
      creator := inv.client.bind (fun i => full.state.clients[i]?),
      buffer := bufferFormatValues vars }
  let engine := formatEngine context full.state
  Format.expand engine scope {} input

def bufferFormat (params : Params) (full : Full) (inv : Invocation)
    (vars : List (Bytes × Bytes)) (input : Bytes) : Option Bytes :=
  (bufferFormatResult params full inv vars input).toOption

def checkBufferFormats (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) : Except Format.Reason Unit := do
  let template := flag cmd 'F'
  let filter := flag cmd 'f'
  if (flag cmd 'O').any (fun sort => (Buffers.parseSort sort).isNone) then return ()
  for record in full.buffers.records do
    let expand := bufferFormatResult params full inv (Buffers.bufferVariables record)
    if let some fmt := filter then
      let keep ← expand fmt
      if !Panes.formatTrue (Parse.Lex.cString keep) then continue
    if let some fmt := template then
      let _ ← expand fmt
      pure ()

def bufferFormatsAvailable (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) : Bool :=
  (checkBufferFormats params full inv cmd).isOk

def bufferLimit (params : Params) (full : Full) : Buffers.BufferLimit :=
  let n := (Options.options_get_number params.catalog full.state.options .server
    (bytes "buffer-limit")).toOption.getD 50
  ⟨max 1 n.toNat, by omega⟩

def pasteContext (params : Params) (full : Full) (cmd : Parse.Cmd)
    (t : Find.FindState) : Except Diagnostic Buffers.PaneInputState := do
  let some (_, pane) := t.pane.bind (paneById full.state)
    | throw (unsupported "resolved paste pane")
  if pane.dead || pane.pid == 0 then return { target := .exited }
  let selected := Buffers.selectBuffer full.buffers (flag cmd 'b')
  let bracketed ←
    if has cmd 'p' && !pane.inputOff && selected.isSome then
      match params.bracketedPaste pane.id with
      | some bracketed => pure bracketed
      | none => throw (unsupported "bracketed paste screen mode")
    else pure false
  return { inputOff := pane.inputOff, bracketed }

def bufferContext (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (t : Find.FindState) : Except Diagnostic Buffers.Context := do
  let name := entryName cmd
  let inv := if name == bytes "list-buffers" then commandInvocation inv name else inv
  let client := inv.client.bind (full.state.clients[·]?)
  let base : Buffers.Context :=
    { limit := bufferLimit params full
      now := full.state.clock
      allowStdio := client.all (fun c => !c.control && c.session.isNone)
      expand := fun vars fmt => (bufferFormat params full inv vars fmt).getD [] }
  if name == bytes "list-buffers" then
    (checkBufferFormats params full inv cmd).mapError fun reason =>
      unsupported (formatFailure "buffer format expansion" reason)
  if name == bytes "paste-buffer" then
    let pane ← pasteContext params full cmd t
    return { base with pane := fun _ => pane }
  if name == bytes "show-buffer" then
    match inv.client with
    | none => return base
    | some index =>
      match full.state.clients[index]? with
      | some client =>
        if !client.control then throw (unsupported "show-buffer client output mode")
        let data := (Buffers.requireForRead full.buffers (flag cmd 'b')).toOption.map Buffers.Buffer.data
        return { base with showSink := if Clients.clientHas client "UTF-8" then .control
          else .controlNonUtf8 (bufferWidths params (data.getD [])) }
      | none => throw (unsupported "show-buffer needs a client")
  if name == bytes "load-buffer" then
    let path ← expand params full inv t ((positionals cmd).headD [])
    if path == bytes "-" && !base.allowStdio then return { base with expandPath := fun _ => path }
    let some data := params.readBufferFile path | throw (unsupported "buffer file read")
    return { base with expandPath := fun _ => path, readFile := fun _ => data }
  if name == bytes "save-buffer" then
    if let .ok buffer := Buffers.requireForRead full.buffers (flag cmd 'b') then
      let path ← expand params full inv t ((positionals cmd).headD [])
      if path == bytes "-" && !base.allowStdio then return { base with expandPath := fun _ => path }
      let some written := params.writeBufferFile ⟨path, has cmd 'a', buffer.data⟩
        | throw (unsupported "buffer file write")
      return { base with expandPath := fun _ => path, writeFile := fun _ => written }
  return base

def isBufferReadOnly (name : Bytes) : Bool :=
  (["show-buffer", "list-buffers", "save-buffer"].map bytes).contains name

def prepareBuffer (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    Except Diagnostic (Find.FindState × Buffers.Context) := do
  let name := entryName cmd
  if (name == bytes "set-buffer" || name == bytes "load-buffer") && has cmd 'w' then
    throw (unsupported "client clipboard")
  let t ← if name == bytes "paste-buffer" then target params full inv cmd .pane
    else if name == bytes "load-buffer" && (flag cmd 't').isSome then
      target params full inv cmd .pane true
    else pure (bufferTarget params full inv)
  let context ← bufferContext params full inv cmd t
  return (t, context)

def runBuffer (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Outcome :=
  match prepareBuffer params full inv cmd with
  | .error error => diagnose full error
  | .ok (t, ctx) =>
    match Buffers.run full.buffers cmd ctx with
    | none => beyond "buffer command"
    | some result =>
      if result.fault.isSome then beyond "buffer store fault"
      else
        let name := entryName cmd
        let next := if isBufferReadOnly name then full else { full with buffers := result.store }
        let sent := if result.pane.isEmpty then [] else t.pane.toList.map (·, result.pane)
        let effects := result.events.map fun event => match event with
          | .changed _ => bytes "paste-buffer-changed"
          | .deleted _ => bytes "paste-buffer-deleted"
        let events := effects ++ afterStore params full inv t name result.error
        let completion := if result.fileCompleted then result.error else none
        let error := if result.fileCompleted then none else result.error
        let write := if result.error.isSome then none else result.fileWrite
        complete next result.lines error events sent write result.events completion

end Tmuxspec.Server.Exec
