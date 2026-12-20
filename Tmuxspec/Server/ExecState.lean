import Tmuxspec.Server.Clients
import Tmuxspec.Server.Access
import Tmuxspec.Server.Locks
import Tmuxspec.Server.PanesFloating
import Tmuxspec.Server.Buffers
import Tmuxspec.Server.Keys
import Tmuxspec.Server.Sessions
import Tmuxspec.Server.EventsRender
import Tmuxspec.Find.Resolve
import Tmuxspec.Options.Model

namespace Tmuxspec.Server.Exec

open Parse (bytes)

structure Full where
  state : State
  environment : Env.Store := {}
  buffers : Buffers.Store := {}
  keys : Keys.Store := {}

def defaultKeys : Keys.Store :=
  { Keys.initial.toOption.getD {} with clientAtRoot := false }

def parserContext (full : Full) : Parse.Ctx :=
  { aliases := (Options.aliases full.state.options).filterMap Options.splitAlias }

structure Params where
  catalog : Options.Catalog := Options.catalog
  keyDefaults : Keys.Store := defaultKeys
  keyEvent : Invocation → Keys.Key := fun _ => Keys.noneKey
  startup : Options.Startup := ⟨bytes "/bin/sh", none⟩
  shells : List Bytes := []
  globalEnvironment : Env.Environment := ∅
  clientEnvironment : Nat → Env.ClientEnvironment := fun _ => ∅
  commandEnvironment : Env.ClientEnvironment := ∅
  targetErrorsReported : Bool := false
  bufferCharacterWidths : List (Bytes × UInt8) := []
  deferWindowSizes : Bool := false
  latestWindowClient : Nat → Option Bytes := fun _ => none
  savedWindowSize : Nat → Option (Nat × Nat) := fun _ => none
  deferredWindowSize : Nat → Option (Nat × Nat) := fun _ => none
  formatLocals : Format.Locals := []
  newLayouts : Client → Bool := fun _ => false
  paneTty : Nat → Bytes := fun _ => []
  panePid : Nat → Nat := fun id => id + 1
  bracketedPaste : Nat → Option Bool := fun _ => none
  readBufferFile : Bytes → Option (Except Buffers.FileError Bytes) := fun _ => none
  writeBufferFile : Buffers.FileWrite → Option (Except Buffers.FileError Unit) := fun _ => none
  serverUid : Nat := 0
  aclUserByName : Bytes → Option (Nat × Bytes) :=
    fun name => if name == bytes "root" then some (0, name) else none
  aclGroupByName : Bytes → Option (Nat × Bytes) := fun _ => none
  aclUserById : Nat → Option Bytes := fun id => if id == 0 then some (bytes "root") else none
  aclGroupById : Nat → Option Bytes := fun _ => none
  hookMonitors : List (Options.Node × Bytes) := []
  formatWidths : Format.Widths := fun _ => none
  initialPromptHistory : PromptHistory := {}
  paneHasMode : Nat → Bool := fun _ => false

inductive StepStatus where
  | ok | error
deriving DecidableEq, Repr

structure Result where
  full : Full
  status : StepStatus := .ok
  lines : List Bytes := []
  error : Option Bytes := none
  current : Option Find.FindState := none
  sent : List (Nat × Bytes) := []
  events : List Bytes := []
  bufferEvents : List Buffers.Event := []
  fileWrite : Option Buffers.FileWrite := none
  controlOutput : List (Nat × Bytes) := []
  resizedWindows : List Nat := []
  deferredSizes : Clients.ResizePlan → Clients.ResizePlan := id
  completionError : Option Bytes := none
  terminal : List (Nat × Locks.TerminalEffect) := []
  accessExits : List (Nat × Nat × Bytes) := []
  rawStdout : Bool := false
  optionResizes : List Events.Occurrence := []

inductive Outcome where
  | step (result : Result)
  | outside (reason : Bytes)
  | rejected (check : InvariantCheck)

inductive Diagnostic where
  | error (message : Option Bytes)
  | outside (reason : Bytes)

def invariantReason : Bytes := bytes "invariant"

def report (full : Full) (error : Option Bytes) : Outcome :=
  .step { full, status := .error, error, events := [bytes "command-error"] }

def fail (full : Full) (error : Bytes) : Outcome := report full (some error)

def familyReason (reason : Bytes) : Bytes :=
  if reason = invariantReason then bytes "command invariant" else reason

def familyOutside (reason : Bytes) : Outcome := .outside (familyReason reason)

def beyond (reason : String) : Outcome := familyOutside (bytes reason)

def unsupported (reason : String) : Diagnostic := .outside (bytes reason)

def diagnose (full : Full) : Diagnostic → Outcome
  | .error error => report full error
  | .outside reason => familyOutside reason

def conversion (params : Params) (environment : Env.Store) : Options.Convert :=
  Options.convert { shells := params.startup.shell :: bytes "/bin/sh" :: params.shells
                    env := Env.toParseEnv environment.global }

private def utcTimestamps (environment : Env.Environment) : Bool :=
  let name := Env.cstr "TZ"
  ((Env.environ_find environment name).bind (Env.processValue name)).any fun value =>
    let tz := if value.data.head? == some 58 then value.data.drop 1 else value.data
    ["UTC", "UTC0", "UTC+0", "UTC-0", "<UTC>0", "Etc/UTC", "UCT", "Etc/UCT",
      "Universal", "Etc/Universal", "Zulu", "Etc/Zulu"].any (fun spelling => tz == bytes spelling)

def bufferFormatValues (vars : Format.Locals) : List (Bytes × Format.Value) :=
  let names := ["buffer_name", "buffer_size", "buffer_sample", "buffer_full"]
  let created := (vars.lookup (bytes "buffer_created")).bind fun value =>
    (Sessions.sizeNumber value).map Prod.fst
  names.map (fun name => (bytes name, Formats.text (vars.lookup (bytes name)))) ++
    [(bytes "buffer_created", Formats.timestamp created),
     (bytes "buffer_mode_format", .text Buffers.bufferModeFormat)]

def formatContext (params : Params) (environment : Env.Store)
    (buffers : Option Buffers.Store := none) : Formats.Context :=
  { catalog := params.catalog, convert := conversion params environment, environment
    newLayouts := fun c => params.newLayouts c || Clients.clientHas c "new-layouts"
    utcTimestamps := utcTimestamps params.globalEnvironment
    width := params.formatWidths
    defaultBuffer := buffers.elim [] fun store =>
      bufferFormatValues ((Buffers.paste_get_top store).elim [] Buffers.bufferVariables) }

def formatEngine (ctx : Formats.Context) (st : State) : Format.Given Formats.Scope :=
  let base := Formats.given ctx st
  { base with lookup := fun scope mode locals name =>
    match Formats.optionValue ctx st scope name with
    | some value => .text value
    | none =>
      match Clients.clientVariables.find? (fun row => bytes row.1 == name) with
      | some (_, get) => get ctx st scope
      | none => base.lookup scope mode locals name }

def paneStyleDimensions (ctx : Formats.Context) (st : State) (w : Window) (p : Pane) :
    Except Diagnostic (Nat × Nat) := do
  let style := ScrollbarGeometry.effectiveStyle ctx st w p
  let text ← (Format.expand (formatEngine ctx st) {} {} style).mapError fun reason =>
    unsupported (formatFailure "scrollbar style expansion" reason)
  return ScrollbarGeometry.dimensions ctx (Parse.Lex.cString text)

def captureStyles (ctx : Formats.Context) (st : State) : State :=
  let fresh := st.windows.flatMap fun w => w.panes.filterMap fun p =>
    if (st.scrollbarStyles.lookup p.id).isSome then none
    else (paneStyleDimensions ctx st w p).toOption.map (p.id, ·)
  if fresh.isEmpty then st else { st with scrollbarStyles := st.scrollbarStyles ++ fresh }

theorem captureStyles_eq (ctx : Formats.Context) (st : State) :
    ∃ styles, captureStyles ctx st = { st with scrollbarStyles := styles } := by
  unfold captureStyles
  dsimp only
  split
  · exact ⟨st.scrollbarStyles, rfl⟩
  · exact ⟨_, rfl⟩

def cliUserEventClientUnknown (locals : Format.Locals) : Bool :=
  (locals.lookup (bytes "hook_event")).any Options.isUser &&
  (locals.lookup (bytes "hook_value")).isNone &&
  (locals.lookup (bytes "hook_client")).isNone

def scopedFormat (ctx : Formats.Context) (st : State) (inv : Invocation)
    (scope : Formats.Scope) (locals : Format.Locals) (callerOnly targetFallback : Bool) :
    Format.Given Formats.Scope × Formats.Scope :=
  let scope := if callerOnly then
    { scope with client := some (scope.creator.getD { name := [], control := false }) }
    else if targetFallback then
      { scope with client := scope.session.bind fun s =>
          (scope.creator.filter (·.session == some s.id)).orElse fun _ =>
            Formats.bestFormatClient st s }
    else scope
  let allLocals := inv.formatLocals ++ locals
  let scope := { scope with names := allLocals.reverse }
  let engine := formatEngine ctx st
  let engine := if cliUserEventClientUnknown allLocals then
    { engine with lookup := fun scope mode fl name =>
      if name == bytes "hook_client" then .outside .observation
      else engine.lookup scope mode fl name }
    else engine
  (engine, scope)

def expandScopedResult (ctx : Formats.Context) (st : State) (inv : Invocation)
    (target : Find.FindState) (locals : Format.Locals) (input : Bytes)
    (flags : Format.Flags := {}) (callerOnly targetFallback : Bool := false) : Format.Result :=
  let (engine, scope) := scopedFormat ctx st inv (Formats.scopeOf st inv target) locals callerOnly
    (targetFallback && target.pane.isNone)
  Format.expand engine scope flags input

def expandScoped (ctx : Formats.Context) (st : State) (inv : Invocation)
    (target : Find.FindState) (locals : Format.Locals) (input : Bytes)
    (flags : Format.Flags := {}) (callerOnly targetFallback : Bool := false) : Option Bytes :=
  (expandScopedResult ctx st inv target locals input flags callerOnly targetFallback).toOption

def expansionError : Format.Result → Option Format.Reason
  | .ok _ => none
  | .error reason => some reason

def listFormatEngine (ctx : Formats.Context) (spec : ListFormat)
    (engine : Format.Given Formats.Scope) : Format.Given Formats.Scope :=
  if ctx.utcTimestamps && spec.scratch == some .sessions then
    { engine with lookup := fun scope mode locals name =>
      match engine.lookup scope mode locals name with
      | .outside .observation =>
        if name == bytes "session_created" then
          Formats.fromObject scope.session (fun s => .text (Formats.natText s.created))
        else .outside .observation
      | value => value }
  else engine

def renderListFormat (params : Params) (ctx : Formats.Context) (st : State)
    (inv : Invocation) (spec : ListFormat) (callerOnly : Bool) : Except String (List Bytes) := do
  let rows : Array (Format.LoopItem Formats.Scope) :=
    spec.rows.toArray.map fun target => { scope := Formats.scopeOf st inv target }
  let mut scratch : Format.Scratch Formats.Scope := spec.scratch.toList.map (·, rows)
  let mut output := #[]
  for i in [:rows.size] do
    let some original := rows[i]? | throw "list format"
    let current := (spec.scratch.bind (scratch.lookup ·)).getD rows
    let some row := current[i]? | throw "list format"
    let scope := if spec.scratch == some .panes then
      Formats.defaults st original.scope.creator original.scope.client original.scope.session
        original.scope.link row.scope.pane []
      else row.scope
    let locals := params.formatLocals ++ [(bytes "line", Formats.natText (spec.line i))]
    let (engine, scope) := scopedFormat ctx st inv scope locals callerOnly false
    let engine := listFormatEngine ctx spec engine
    let expand := fun text => (Format.expandScratchAt engine Format.depthLimit scope [] {}
      spec.scratch.toList text).run
    if let some filter := spec.filter then
      let (value, next) ← (expand filter scratch).mapError
        (formatFailure (if callerOnly then "list filter format" else "format expansion"))
      scratch := next
      if !Panes.formatTrue value then continue
    let (value, next) ← (expand spec.template scratch).mapError
      (formatFailure (if callerOnly then "list format" else "format expansion"))
    scratch := next
    output := output.push value
  return output.toList

def givenWith (params : Params) (environment : State → Env.Store)
    (baseEnvironment : Env.Store) : Given :=
  { find := Find.given, catalog := params.catalog, convert := conversion params baseEnvironment
    expand := fun st inv target => expandScoped (formatContext params (environment st)) st inv target params.formatLocals
    expandError := fun st inv target input =>
      expansionError (expandScopedResult (formatContext params (environment st)) st inv target params.formatLocals input)
    defaultCommand := [], paneTty := params.paneTty, panePid := params.panePid, deferWindowSizes := params.deferWindowSizes
    latestWindowClient := params.latestWindowClient
    aclUserByName := params.aclUserByName, aclGroupByName := params.aclGroupByName
    aclUserById := params.aclUserById, aclGroupById := params.aclGroupById
    width := fun point => params.formatWidths point.toNat
    utcTimestamps := utcTimestamps params.globalEnvironment
    recordStyles := fun st => captureStyles (formatContext params (environment st)) st }

def given (params : Params) (full : Full) : Given :=
  givenWith params (fun _ => full.environment) full.environment

def initial (params : Params) : Full :=
  let environment : Env.Store := { global := params.globalEnvironment }
  ⟨Access.initializeAcl
      { Server.initial (givenWith params (fun _ => environment) environment) params.startup with
        promptHistory := params.initialPromptHistory } params.serverUid,
    environment, {}, params.keyDefaults⟩

def noteAttachment (activity : Nat) (session : Option Nat) (row : Session) : Session :=
  if session == some row.id then { row with attached := row.attached + 1, activity } else row

structure Peer where
  uid : Option Nat := none
  gid : Option Nat := none
  control : Bool := true

def newClient (state : State) (name : Bytes) (session : Option Nat) (utf8 : Bool)
    (peer : Peer) : Client :=
  { (Access.admit state
      { name := Parse.Lex.cString name
        session
        control := peer.control
        uid := peer.uid.getD state.serverUid
        peerGid := peer.gid
        flags := if utf8 then [bytes "UTF-8"] else []
        created := state.clock + 1
        activity := state.clock + 1 }) with session }

def appendClient (full : Full) (name : Bytes) (session : Option Nat) (utf8 : Bool := true)
    (peer : Peer := {}) : Full :=
  let (now, state) := tick full.state
  let client := newClient full.state name session utf8 peer
  { full with
    keys := (Keys.key_bindings_get_table full.keys Keys.rootTable true).1
    state := { state with
      sessions := state.sessions.map (noteAttachment now session)
      clients := state.clients ++ [client] } }

def addClient (full : Full) (name : Bytes) (session : Option Nat) (utf8 : Bool := true)
    (peer : Peer := {}) : Option (Full × Nat) :=
  if (newClient full.state name session utf8 peer).accessExit.isNone &&
      session.all (fun id => (sessionById full.state id).isSome) then
    some (appendClient full name session utf8 peer, full.state.clients.length)
  else none

def sessionEnvironment (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    Env.Environment :=
  let values := (Sessions.flagUse cmd 'e').map (·.values) |>.getD []
  let patterns :=
    (Options.options_get params.catalog full.state.options .globalSession
      (bytes "update-environment")).toList.flatMap fun (_, entry) =>
        (Options.options_array_items entry).filterMap fun (_, value) =>
          match value with
          | .string value => some (Env.CStringBytes.ofBytes value)
          | _ => none
  let source := (inv.client.map params.clientEnvironment).getD params.commandEnvironment
  let base := if Sessions.has cmd 'E' then ∅
    else Env.environ_update patterns Find.fnmatch source ∅
  values.foldl (fun env item => Env.environ_put env (Env.CStringBytes.ofBytes item)) base

def reconcileEnvironment (st : State) (env : Env.Store)
    (fresh : Nat → Env.Environment := fun _ => ∅) : Env.Store :=
  { env with sessions := Std.TreeMap.ofList (st.sessions.map fun session =>
      (session.id, env.sessions[session.id]?.getD (fresh session.id))) }

def sessionBindings (env : Env.Environment) : List (Bytes × Option Bytes × Bool) :=
  env.toList.map fun (name, entry) => (name.data, entry.value.map (·.data), entry.hidden)

def clientSnapshot (full : Full) (params : Params := {}) : Clients.Change full.state :=
  let mirror := fun s : Session => { s with
    environment := sessionBindings (full.environment.sessions[s.id]?.getD ∅) }
  let sessions := Clients.mapSessions full.state mirror (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ valid => ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩) (fun _ => rfl)
  let clients := sessions.state.clients.zipIdx.map fun (c, i) =>
    let environment := (params.clientEnvironment i).toList.map (fun (name, value) => (name.data, value.data))
    { c with environment := if environment.isEmpty then c.environment else environment }
  sessions.next (Clients.putClients sessions.state clients
    (by
      intro wf client member id attached
      obtain ⟨⟨old, i⟩, live, rfl⟩ := List.mem_map.mp member
      exact wf.clientSessions old (List.fst_mem_of_mem_zipIdx live) id attached)
    (by
      intro _ wf client member id last
      obtain ⟨⟨old, i⟩, live, rfl⟩ := List.mem_map.mp member
      exact wf.lastSessions old (List.fst_mem_of_mem_zipIdx live) id last))

def clientEnvironment (st : State) (env : Env.Store) : Env.Store :=
  reconcileEnvironment st { env with sessions := ∅ } fun id =>
    ((sessionById st id).map (Clients.environmentOf ∘ Session.environment)).getD ∅

def familyEnvironment (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (st : State) : Env.Store :=
  if Sessions.entryName cmd == bytes "new-session" then
    reconcileEnvironment st full.environment (fun _ => sessionEnvironment params full inv cmd)
  else reconcileEnvironment st full.environment

def forgetFlag (cmd : Parse.Cmd) (key : Char) : Parse.Cmd :=
  match cmd with
  | .mk index line group flags args =>
    .mk index line group (flags.filter (fun flag => flag.1 != Parse.Args.ascii key)) args

def paneSortKey (g : Given) (st : State) (w : Window) (criterion : Panes.PaneSort) (p : Pane) : Nat :=
  match criterion with
  | .activity => p.activePoint
  | .creation => p.id
  | .index => (w.panes.map Pane.id).idxOf p.id
  | .size =>
    if w.zoom.isSome || w.floating.isSome then
      let context : Formats.Context := { catalog := g.catalog, convert := g.convert, environment := {} }
      ((Formats.paneRect context st w p).map (fun r => r.w * r.h)).getD 0
    else
      let geometry := findWindow g st w
      let rect := ((geometry.panes.find? (fun (candidate : Find.Pane) => candidate.id == p.id)).getD default).raw
      rect.sx * rect.sy
  | .z => Formats.floatingPaneRank w p.id
  | .title | .order => 0

def paneSortHasTitleTie (g : Given) (st : State) (w : Window) (order : Option Panes.PaneSort) : Bool :=
  match order with
  | some .activity | some .size | some .z | some .title =>
    let criterion := order.getD .order
    let keyed := w.panes.map fun p => (p.id, paneSortKey g st w criterion p, p.title.isEmpty)
    keyed.any fun (id1, k1, empty1) =>
      keyed.any fun (id2, k2, empty2) =>
        id1 != id2 && k1 == k2 && (empty1 || empty2)
  | _ => false

def givenForCommand (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Given :=
  let environment := familyEnvironment params full inv cmd
  let context := fun st => formatContext params (environment st) (some full.buffers)
  let callerOnly := Sessions.entryName cmd == bytes "list-panes"
  let listOrder := if callerOnly then Sessions.flag cmd 'O' >>= Panes.sortByName else none
  let rawBase := givenWith params environment full.environment
  let tied := fun st window => listOrder.isSome && window.any (fun w =>
    paneSortHasTitleTie rawBase st w listOrder)
  let expand := fun st inv target input =>
    expandScopedResult (context st) st inv target params.formatLocals input {}
      callerOnly (Sessions.entryName cmd == bytes "display-message")
  let base : Given := { rawBase with
    expand := fun st inv target input =>
      if tied st (target.window.bind (windowById st)) then none
      else (expand st inv target input).toOption
    expandError := fun st inv target input =>
      if tied st (target.window.bind (windowById st)) then none
      else expansionError (expand st inv target input)
    listFormat := some fun st inv spec =>
      if spec.rows.any (fun target => tied st (target.window.bind (windowById st))) then
        .error (if spec.filter.isSome then "list filter format" else "list format")
      else renderListFormat params (context st) st inv spec callerOnly
    defaultCommand :=
      let g := given params full
      let target := resolveTarget g full.state inv (Sessions.flag cmd 't') .pane { canFail := true }
      match target with
      | .found target | .failed _ _ target =>
        let node := target.session.map Options.Node.session |>.getD .globalSession
        (Options.options_get_string params.catalog full.state.options node
          (bytes "default-command")).toOption.getD []
      | .fatal => [] }
  Panes.floatingTargetGiven base full.state cmd

def familyResult (full : Full) (step : Step) : Result :=
  { full, status := if step.status == .ok then .ok else .error
    lines := step.lines, error := step.error, current := step.current, events := step.events }

def publishFamily (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Outcome :=
  match step.status with
  | .outside reason => familyOutside reason
  | .ok | .error =>
    let next := { full with
      state := step.state
      environment := familyEnvironment params full inv cmd step.state }
    .step (familyResult next step)

def checkFamily (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (step : Step) : Outcome :=
  match step.status with
  | .outside reason => familyOutside reason
  | .ok | .error =>
    if @decide (Server.WellFormed step.state) (Sessions.decideState step.state) then
      let next := { full with
        state := step.state
        environment := familyEnvironment params full inv cmd step.state }
      .step (familyResult next step)
    else .rejected .family

end Tmuxspec.Server.Exec
