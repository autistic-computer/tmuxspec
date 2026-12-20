import Tmuxspec.Server.QueueHooks
import Tmuxspec.Server.QueueSource

namespace Tmuxspec.Server.Queue

open Tmuxspec.Parse (bytes)

def targetFor (p : Params) (srv : Find.Server) (inv : Invocation) (tc : Option Nat)
    (cmd : Command) (spec : Option TargetSpec) :
    Except Bytes (Find.FindState × Option Bytes × Bool) :=
  match spec with
  | none => .ok ((Find.fromClient srv tc {}).getD {}, none, false)
  | some spec =>
    match Find.resolve p.given.find srv ⟨inv.client, inv.current⟩ (cmd.flag spec.flag)
        spec.kind spec.flags with
    | .found target => .ok (target, none, false)
    | .failed message reported target =>
      .ok (if spec.flags.canFail then target else {}, if reported then some message else none,
        !spec.flags.canFail)
    | .fatal => .error (bytes "invalid Find state")

def invocationFor (p : Params) (st : State) (q : QueueData) (item : Item) : Invocation :=
  let srv := toFind p.given st
  let current := currentOf srv st (contextAt q item.context)
  let client := if p.literalCaller && (contextAt q item.context).commandLine then item.client
    else item.client.orElse (fun _ => Find.Resolution.currentClient srv ⟨none, current⟩)
  { client := client, current := current }

def prepare (p : Params) (st : State) (q : QueueData) (item : Item) (cmd : Command)
    (metadata : Metadata) : Except Bytes (QueueData × Prepared × Invocation × Bool) := do
  let srv := toFind p.given st
  let inv := invocationFor p st q item
  let client := inv.client
  let current := inv.current
  let selector := metadata.targetClient.bind cmd.flag
  let tc := Find.findClient srv ⟨client, current⟩ selector
  if metadata.targetClient.isSome && tc.isNone && !metadata.clientCanFail then
    let message := selector.elim (bytes "no current client") (fun name =>
      bytes "can't find client: " ++ if name.getLast? == some 58 then name.dropLast else name)
    return (error st q client (some cmd) message, ⟨client, tc, {}, item, cmd⟩, inv, true)
  let (_, message, failed) ← targetFor p srv inv tc cmd metadata.source
  let q := message.elim q (error st q client (some cmd))
  if failed then return (q, ⟨client, tc, {}, item, cmd⟩, inv, true)
  let (target, message, failed) ← targetFor p srv inv tc cmd metadata.target
  let q := message.elim q (error st q client (some cmd))
  return (q, ⟨client, tc, target, item, cmd⟩, inv, failed)

def hookFormats (name : Bytes) (cmd : Command) : List (Bytes × Bytes) :=
  let args := Parse.printFlags cmd.flags ++ Parse.printPositionals Parse.table cmd.args
  let flags := cmd.flags.flatMap fun (key, use) =>
    let flagName :=  bytes "hook_flag_" ++ [key]
    (flagName, use.values.getLast?.getD (bytes "1")) ::
      (use.values.zipIdx.map fun (value, idx) => (flagName ++ bytes s!"_{idx}", value))
  [(bytes "command", cmd.name), (bytes "hook", name), (bytes "hook_event", name),
    (bytes "hook_arguments", (bytes " ").intercalate args)] ++
    (cmd.args.zipIdx.map fun (arg, idx) => (bytes s!"hook_argument_{idx}", valueText arg)) ++ flags

def insertHook (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (client : Option Nat) :
    Except Bytes QueueData := do
  if (contextAt q prep.parent.context).noHooks then return q
  let srv := toFind p.given st
  let current := (target.orElse (fun _ => Find.Resolution.fromNothing srv {})).getD {}
  let some (owner, entry) := hookOption st current name | return q
  let (q, ctx) := freshContext (trackHook p q owner name) {
    current := validCurrent srv current
    savedTarget := if p.literalCaller then saveContextTarget st (validCurrent srv current) else none
    noHooks := true
    formats := hookFormats name prep.command
    commandLine := (contextAt q prep.parent.context).commandLine }
  let key := fun (pair : Options.Key × Options.Scalar) => match pair.1 with
    | .index n => n
    | .text _ => 0
  let values := (Options.options_array_items entry).mergeSort (fun a b => key a ≤ key b)
  let inv : Invocation := { client := client, current := current }
  let parseCtx := { p.parseContext st inv current with
    flags := { oneGroup := true, noAlias := true, parseOnly := true } }
  let (q, _) ← values.foldlM (fun (q, tail) pair => do
    let (.index index, .command text) := pair | return ← .error (bytes "invalid hook option value")
    if let some cmds := p.hookCommands st owner name index text then
      return insertAfter q tail client ctx (commandBodies cmds)
    let (q, result, _) := parseInto p parseCtx q false text
    match result with
    | .error _ => .error (bytes "stored hook command list unavailable")
    | .ok cmds => .ok (insertAfter q tail client ctx (commandBodies cmds)))
    (q, prep.parent.id)
  return q

def commandEvent (name : Bytes) (cmd : Command) : Hooks.Payload :=
  let fields := (hookFormats name cmd).drop 3
  { name, fields := fields.map (fun (key, value) => (key.drop 5, value)) }

def fireCommandHook (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (name : Bytes) (target : Option Find.FindState) (client : Option Nat) :
    Except Bytes QueueData := do
  let data ← insertHook p st q prep name target client
  if !p.literalCaller || (contextAt q prep.parent.context).noHooks then return data
  notifyEventWaiters p st data (commandEvent name prep.command)

def applyHooks (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (metadata : Metadata) (result : Disposition) : Except Bytes QueueData := do
  let parent := prep.parent
  let ctx := contextAt q parent.context
  let client := if result == .error then parent.client else prep.client
  let srv := toFind p.given st
  let target := [prep.target, resolvedCurrent st ctx].find? (Find.validState srv)
  let target := target.orElse (fun _ => Find.fromClient srv client {})
  if result == .error then fireCommandHook p st q prep (bytes "command-error") target client
    else if metadata.afterHook && target.isSome then
      fireCommandHook p st q prep (bytes "after-" ++ prep.command.name) target client
    else .ok q

def finish (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (metadata : Metadata) (result : Disposition) : Except Bytes QueueData := do
  let parent := prep.parent
  let ctx := contextAt q parent.context
  let q ← applyHooks p st q prep metadata result
  let q := guard p st q parent.client (if result == .error then "error" else "end") ctx.control
  let rest := (items q key).drop 1
  return match result with
    | .wait => changePhase q parent.id .waiting
    | .normal => setItems q key rest
    | .error => setItems q key (prune prep.command.group rest)

def withParseFormat (p : Params) (st : State) (q : QueueData) (ctx : Parse.Ctx)
    (client : Option Nat) (current : Find.FindState) (anchor : Option Item) : Parse.Ctx :=
  match p.parseFormat with
  | none => ctx
  | some expand =>
    let srv := toFind p.given st
    let target := if Find.validState srv current then current
      else (Find.fromClient srv client {}).getD {}
    let formats := anchor.elim [] fun item =>
      match item.body with
      | .command cmd => commandFormats q item cmd.name
      | .callback _ => (contextAt q item.context).formats
    { ctx with expand := expand st q { client, current := target } target formats }

def parseBranch (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (value : Parse.Value) (anchor : Option Item := none) : QueueData × Except Bytes (List Command) :=
  match value with
  | .block list => (q, .ok (list.map (commandOf prep.command.file false)))
  | .text text =>
    let ctx := p.parseContext st { client := prep.targetClient, current := prep.target } prep.target
    let ctx := withParseFormat p st q ctx prep.targetClient prep.target anchor
    let ctx := { ctx with
      firstLine := prep.command.line
      file := prep.command.file
      flags := { ctx.flags with oneGroup := true } }
    let (q, result, _) := parseInto p ctx q false text
    (q, result)

def insertBranch (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (branch : Option Parse.Value) (timing : Option Bool) : QueueData × Disposition :=
  match branch with
  | none => (q, .normal)
  | some value =>
    let anchor := if timing == some false then some prep.parent else none
    let (q, result) := parseBranch p st q prep value anchor
    let client := if timing.isNone then prep.client else prep.parent.client
    match result with
    | .error message =>
      if timing == some true then
        (if prep.targetClient.isSome then emit q prep.targetClient .status (capitalize message) else q,
          .normal)
      else
        (error st q client (some prep.command) message, if timing.isNone then .error else .normal)
    | .ok commands =>
      if timing == some true then
        let (q, ctx) := freshContext q {}
        (append q prep.targetClient ctx (commandBodies commands), .normal)
      else
        ((insertAfter q prep.parent.id client prep.parent.context (commandBodies commands)).1,
          .normal)

def enqueueJob (q : QueueData) (prep : Prepared) (background : Bool) (work : Work) :
    QueueData × Disposition :=
  ({ q with nextId := q.nextId + 1, jobs := q.jobs ++ [⟨q.nextId, prep, background, work⟩] },
    if background then .normal else .wait)

def shellResult (p : Params) (command : Bytes) : Except Bytes JobResult :=
  match p.shellSignal command, p.shell command with
  | some (sig, lines), none => .ok (.signaled sig lines)
  | none, some (code, lines) => .ok (.exited code lines)
  | _, _ => .error (bytes "shell outcome unavailable or ambiguous")

def formatBranch (expanded : Bytes) (yes : Parse.Value) (no : Option Parse.Value) :
    Option Parse.Value :=
  if expanded.head?.any (fun byte => byte != 48 && byte != 0) then some yes else no

def ifShell (p : Params) (st : State) (q : QueueData) (prep : Prepared) :
    Except Bytes (QueueData × Disposition) := do
  let cmd := prep.command
  let condition :: yes :: rest := cmd.args | return ← .error (bytes "invalid if-shell arguments")
  let expanded ← expand p st q prep (valueText condition)
  if cmd.has 'F' then
    return insertBranch p st q prep (formatBranch expanded yes rest.head?) none
  let outcome ← shellResult p expanded
  let branch := match outcome with
    | .exited 0 _ => some yes
    | _ => rest.head?
  return enqueueJob q prep (cmd.has 'b') (.commands branch)

def delayCheck (text : Bytes) : Option Bool :=
  let input := text.dropWhile (fun b => b == 32 || (9 ≤ b && b ≤ 13))
  let digits := fun b : UInt8 => 48 ≤ b && b ≤ 57
  let unsigned := if input.head?.any (fun b => b == 43 || b == 45) then input.drop 1 else input
  let whole := unsigned.takeWhile digits
  let tail := unsigned.drop whole.length
  let fracStart := if tail.head? == some 46 then tail.drop 1 else []
  let frac := fracStart.takeWhile digits
  let suffix := if tail.head? == some 46 then fracStart.drop frac.length else tail
  if text.isEmpty then some true
  else if suffix.head?.any (fun b => [69, 101, 88, 120].contains b) ||
      unsigned.head?.any (fun b => [73, 78, 105, 110].contains b) then none
  else if (whole ++ frac).isEmpty || !suffix.isEmpty then some false
  else if input.head? == some 45 || whole.length > 9 then none else some true

def runShell (p : Params) (st : State) (q : QueueData) (prep : Prepared) :
    Except Bytes (QueueData × Disposition) := do
  let cmd := prep.command
  if let some delay := cmd.flag 'd' then
    match delayCheck delay with
    | none => return ← .error (bytes "timer delay outside decimal range")
    | some false =>
      return (error st q prep.client (some cmd) (bytes "invalid delay time: " ++ delay), .error)
    | some true => pure ()
  else if cmd.args.isEmpty then return (q, .normal)
  if let some cwd := cmd.flag 'c' then
    let _ ← expand p st q prep cwd
  let background := cmd.has 'b'
  if cmd.has 'C' then
    let some arg := cmd.args.head? | return ← .error (bytes "run-shell -C without command")
    let value ← match arg with
      | .text text => (expand p st q prep text).map Parse.Value.text
      | .block _ => .ok arg
    return enqueueJob q prep background (.commands (some value))
  match cmd.args with
  | [] => return enqueueJob q prep background (.commands none)
  | template :: args =>
    let formats := args.zipIdx 1 |>.map fun (arg, i) => (bytes (toString i), valueText arg)
    let shellCmd ← expand p st q prep (valueText template) formats
    let result ← shellResult p shellCmd
    return enqueueJob q prep background (.shell shellCmd result)

def sourcePath (p : Params) (st : State) (q : QueueData) (prep : Prepared) (raw : Bytes) :
    Except Bytes (List Bytes × Option Bytes) := do
  let path ← if prep.command.has 'F' then expand p st q prep raw else .ok raw
  let files ← sourceMatches p st prep.client path
  let failure := if files.isEmpty && !prep.command.has 'q' then
    some (bytes "No such file or directory: " ++ path) else none
  return (files, failure)

def sourceCompleted (p : Params) (st : State) (q : QueueData) (prep : Prepared) (tail : Nat)
    (failed : Bool) (client : Option Nat) : QueueData :=
  if !q.cfgFinished then q
  else
    let q := if !failed then q else
      match prep.client with
      | some id => if (clientAt st prep.client).any (·.session.isNone) then setRetval q id 1 else q
      | none => if p.literalCaller then { q with cliSourceFailed := true } else q
    (insertAfter q tail client 0 [.callback (.sourceComplete prep.client)]).1

def sourceFile (p : Params) (st : State) (q : QueueData) (prep : Prepared) :
    Except Bytes (QueueData × Disposition) := do
  let cmd := prep.command
  let depth := (get q.sourceDepth prep.client).getD 0
  if depth ≥ 50 then
    return (error st q prep.client (some cmd) (bytes "too many nested files"), .error)
  let q := { q with sourceDepth := put q.sourceDepth prep.client (depth + 1) }
  let paths ← cmd.args.mapM fun arg => sourcePath p st q prep (valueText arg)
  let files := paths.flatMap Prod.fst
  let errors := paths.filterMap Prod.snd
  let q := errors.foldl (fun q msg => error st q prep.client (some cmd) msg) q
  let failed := !errors.isEmpty
  let verbose := !(clientAt st prep.client).any (·.control) && (cmd.has 'v' || cmd.verbose)
  if files.isEmpty then
    return (sourceCompleted p st q prep prep.parent.id failed prep.client,
      if failed then .error else .normal)
  return enqueueJob q prep false (.source ⟨files, prep.parent.id, cmd.has 'n', verbose, failed⟩)

def completeSourceFile (p : Params) (st : State) (prep : Prepared) (q : QueueData)
    (batch : SourceBatch) (path : Bytes) : Except Bytes (QueueData × SourceBatch) := do
  let client := prep.parent.client
  if path == bytes "-" && !(clientAt st prep.client).any
      (fun c => !c.control && c.session.isNone) then
    return (error st q client (some prep.command) (bytes "Bad file descriptor: -"), batch)
  let some result := readSource p st prep.client path | return ← .error (bytes "source-file read unavailable")
  let .ok text := result | match result with
    | .error cause => return (error st q client (some prep.command) (cause ++ bytes ": " ++ path), batch)
    | .ok _ => return (q, batch)
  if text.isEmpty then return (q, batch)
  let parseCtx := p.parseContext st { client := prep.client, current := prep.target } prep.target
  let anchor := (itemAt q batch.tail).getD prep.parent
  let parseCtx := withParseFormat p st q parseCtx prep.client {} (some anchor)
  let parseCtx := { parseCtx with
    file := some path
    firstLine := 1
    flags := { parseCtx.flags with oneGroup := false, parseOnly := batch.parseOnly } }
  let (q, result, verbose) := parseInto p parseCtx q batch.verbose text
  let q := verbose.foldl (fun q line => print st q client line) q
  match result with
  | .error message => return ({ q with causes := q.causes ++ [message] }, { batch with failed := true })
  | .ok cmds =>
    if batch.parseOnly then return (q, batch)
    let ctx := (itemAt q batch.tail).map (fun item => contextAt q item.context) |>.getD {}
    let current := validCurrent (toFind p.given st) prep.target
    let (q, ctxId) := freshContext q { ctx with
      current, savedTarget := saveContextTarget st current, formats := [(bytes "current_file", path)] }
    let (q, tail) := insertAfter q batch.tail client ctxId (commandBodies cmds)
    return (q, { batch with tail })

def shellOutput (p : Params) (st : State) (q : QueueData) (job : Job)
    (command : Bytes) (result : JobResult) : QueueData :=
  let (code, lines) := match result with
    | .exited code lines => (code, if code == 0 then lines else
        lines ++ [bytes "'" ++ command ++ bytes s!"' returned {code}"])
    | .signaled signal lines =>
        (128 + signal, lines ++ [bytes "'" ++ command ++ bytes s!"' terminated by signal {signal}"])
  let prep := job.prepared
  let client := prep.parent.client
  let srv := toFind p.given st
  let explicit := if prep.command.has 't' then
      prep.target.pane.filter (fun id => (paneById st id).isSome)
    else none
  let q := lines.foldl (fun q line =>
    match explicit with
    | some pane => emit q none (.pane pane) line
    | none =>
      if job.background then
        let client := prep.targetClient.filter (fun id => (clientAt st (some id)).any (·.session.isSome))
        match (Find.fromClient srv client {}).bind (·.pane) with
        | none => q
        | some pane => emit q none (.pane pane) line
      else print st q client line) q
  if !job.background && (clientAt st client).any (·.session.isNone) then
    client.elim q (fun id => setRetval q id code)
  else q

def completeJob (p : Params) (st : State) (q : QueueData) (job : Job) : Except Bytes QueueData := do
  let q := { q with jobs := q.jobs.filter (·.id != job.id) }
  let prep := job.prepared
  let resume := fun q => if job.background then q else changePhase q prep.parent.id .continued
  match job.work with
  | .commands command => return resume (insertBranch p st q prep command (some job.background)).1
  | .shell command result => return resume (shellOutput p st q job command result)
  | .source batch =>
    match batch.files with
    | [] => return resume (sourceCompleted p st q prep batch.tail batch.failed prep.parent.client)
    | path :: rest =>
      let (q, batch) ← completeSourceFile p st prep q batch path
      if rest.isEmpty then
        return resume (sourceCompleted p st q prep batch.tail batch.failed prep.parent.client)
      return { q with jobs := q.jobs ++ [{ job with work := .source { batch with files := rest } }] }

inductive Plan where
  | delegate
  | complete (q : QueueData) (disposition : Disposition)

def plan (p : Params) (st : State) (q : QueueData) (prep : Prepared) : Except Bytes Plan :=
  let completed result := result.map (fun (q, disposition) => Plan.complete q disposition)
  match String.fromUTF8! ⟨prep.command.name.toArray⟩ with
  | "if-shell" => completed (ifShell p st q prep)
  | "run-shell" => completed (runShell p st q prep)
  | "source-file" => completed (sourceFile p st q prep)
  | "wait-for" =>
    completed (if prep.command.has 'E' then waitForEvent st q prep
      else waitFor st q prep (contextAt q prep.parent.context).commandLine)
  | "set-hook" =>
    if prep.command.has 'E' || (!prep.command.has 'B' && prep.command.has 'R') then
      completed (explicitHook p st q prep)
    else .ok .delegate
  | "show-hooks" =>
    if prep.command.has 'B' then completed (showMonitors p st q prep) else .ok .delegate
  | "confirm-before" | "command-prompt" =>
    if p.literalCaller then .ok .delegate else .error (bytes "interactive command")
  | _ => .ok .delegate

def writeCurrent (q : QueueData) (id : Nat) (current : Option Find.FindState)
    (savedTarget : Option Sessions.SavedTarget := none) : QueueData :=
  match current with
  | none => q
  | some current =>
    let ctx := contextAt q id
    { q with contexts := put q.contexts id { ctx with current, savedTarget } }

def recordStep (q : QueueData) (before : State) (prep : Prepared) (step : Step) : QueueData :=
  let q := writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state))
  let q := step.lines.foldl (fun q line => print before q prep.client line) q
  let q := if step.status == .error && step.error.isNone then
    reply q prep.client (.error none) else q
  step.error.elim q (error before q prep.client (some prep.command))

def eventTarget (p : Params) (st : State) (prep : Prepared) (step : Step)
    (name : Bytes) (q : QueueData) : Option Find.FindState :=
  let srv := toFind p.given step.state
  if p.literalCaller && name == bytes "after-select-window" &&
      prep.command.name == bytes "select-window" && prep.command.has 'T' then
    (some (resolvedCurrent step.state (contextAt q prep.parent.context))).filter (Find.validState srv)
  else
  let created : Option Find.FindState := do
    if name != bytes "after-new-window" || prep.command.name != bytes "new-window" ||
        step.state.nextWindow <= st.nextWindow then none else
      let session ← prep.target.session.bind (Find.Resolution.sessionById srv)
      let link ← Find.Resolution.firstLinkTo session st.nextWindow
      some (Find.Resolution.fromWinlink srv session link)
  let current := (step.current.or (some prep.target)).filter (Find.validState srv)
  (created.filter (Find.validState srv)).orElse fun _ =>
    current.orElse fun _ => Find.fromClient srv prep.client {}

def delegatedEvents (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (step : Step) : Except Bytes QueueData := do
  if !p.literalCaller then return q
  let q := monitorFilter step.state q
  let lifecycle := prep.command.parsed.toList.flatMap fun cmd =>
    let inv : Invocation := { client := prep.client, current := resolvedCurrent st (contextAt q prep.parent.context) }
    eventsFromOccurrences p st ((Events.lifecycleEvents p.given st inv cmd step).getD [])
  let events := q.pendingHooks.getD (lifecycle ++
    Hooks.clientEvents p.given st step.state prep.command.name step.events prep.targetClient)
  let q := { q with pendingHooks := none }
  let hooks := !eventHooksSuppressed p q prep.parent
  events.foldlM (fun data event => enqueueEvent p step.state data event hooks) q

def splitWaitPane (st : State) (prep : Prepared) (step : Step) : Option Nat :=
  if prep.command.name == bytes "split-window" && prep.command.has 'W' &&
      step.status == .ok && st.clients.length ≤ step.state.clients.length &&
      st.nextPane < step.state.nextPane &&
      (paneById step.state st.nextPane).isSome then some st.nextPane else none

def registerPaneWait (q : QueueData) (item : Nat) (pane : Option Nat) : QueueData :=
  { q with eventWaiters := pane.elim q.eventWaiters fun pane =>
      q.eventWaiters ++ [splitPaneWaiter pane item] }

@[simp] theorem registerPaneWait_none (q : QueueData) (item : Nat) :
    registerPaneWait q item none = q := rfl

theorem splitWaitPane_error (st : State) (prep : Prepared) (step : Step)
    (status : step.status = .error) : splitWaitPane st prep step = none := by
  simp [splitWaitPane, status]

def finishDelegated (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (metadata : Metadata) (step : Step) : Except Bytes QState := do
  let pane := splitWaitPane st prep step
  let result ← match step.status with
    | .outside reason => .error reason
    | .ok => .ok (if pane.isSome then Disposition.wait else Disposition.normal)
    | .error => .ok Disposition.error
  let q := recordStep q st prep step
  let automatic := bytes "after-" ++ prep.command.name
  let extra := step.events.filter fun name =>
    name != bytes "command-error" && (!metadata.afterHook || name != automatic)
  let extra := if p.literalCaller then extra.filter ((bytes "after-").isPrefixOf ·) else extra
  let q ← delegatedEvents p st q prep step
  let q ← extra.foldlM (fun q name =>
    fireCommandHook p step.state q prep name (eventTarget p st prep step name q) prep.client) q
  let q ← finish p step.state (registerPaneWait q prep.parent.id pane) key prep metadata result
  if !p.literalCaller then return ⟨step.state, q⟩
  let q := if q.capture && (clientAt step.state prep.parent.client).isNone then
    guard p st q prep.parent.client (if result == .error then "error" else "end")
      (contextAt q prep.parent.context).control else q
  return ⟨step.state, if q.pendingNotices.isEmpty then q
    else { q with notices := q.notices ++ q.pendingNotices, pendingNotices := [] }⟩

def delegated (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (inv : Invocation) : Option (Step × QueueData) :=
  match p.execQueued with
  | some exec => exec st q prep inv
  | none => (p.exec st inv prep.command.argv).map (·, q)

def takeCommandDone (p : Params) (q : QueueData) (key : Option Nat) : QueueData × Option Item :=
  if p.literalCaller && key.isNone && p.execQueued.isSome then
    let pending := items q key
    match pending.getLast? with
    | some item =>
      match item.body with
      | .callback .commandDone => (setItems q key pending.dropLast, some item)
      | _ => (q, none)
    | none => (q, none)
  else (q, none)

def runDelegated (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (prep : Prepared) (inv : Invocation) (metadata : Metadata) : Except Bytes QState :=
  let input := takeCommandDone p q key
  match delegated p st input.1 prep inv with
  | none => .error (bytes "command outside model: " ++ prep.command.name)
  | some (step, data) =>
    let data := input.2.elim data (fun item => setItems data key (items data key ++ [item]))
    finishDelegated p st data key prep metadata step

def enact (p : Params) (st : State) (key : Option Nat) (q : QueueData)
    (prep : Prepared) (inv : Invocation) (metadata : Metadata) : Plan → Except Bytes QState
  | .delegate => runDelegated p st q key prep inv metadata
  | .complete data result => (finish p st data key prep metadata result).map (⟨st, ·⟩)

def fireCommand (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (item : Item) (cmd : Command) : Except Bytes QState :=
  let metadata := p.metadata cmd.name
  let q := guard p st q item.client "begin" (contextAt q item.context).control
  (prepare p st q item cmd metadata).bind fun (q, prep, inv, failed) =>
    let choice := if failed then .ok (.complete q .error) else plan p st q prep
    choice.bind (enact p st key q prep inv metadata)

def runCallback (p : Params) (st : State) (q : QueueData) (item : Item) :
    Callback → Except Bytes QueueData
  | .noop => .ok q
  | .print line => .ok (print st q item.client line)
  | .parseError message true =>
    let q := guard p st q item.client "begin" true
    let line := bytes "parse error: " ++ message
    let q := if (clientAt st item.client).any (·.control) then controlLine q item.client line else q
    let q := if q.capture then { q with replies := q.replies ++ [(item.client, .error (some message))] }
      else q
    .ok (guard p st q item.client "error" true)
  | .parseError message false =>
    if q.capture then .ok (reply q item.client (.error (some message)))
    else if item.client.isNone then .error (bytes "clientless error callback")
    else if (clientAt st item.client).isNone then .ok q
    else .ok (error st q item.client none message)
  | .sourceComplete client =>
    let q := q.causes.foldl (fun q cause =>
      if (clientAt st item.client).any (·.control) then
        controlLine q item.client (bytes "%config-error " ++ cause)
      else print st q item.client cause) q
    .ok { q with
      causes := []
      sourceDepth := put q.sourceDepth client ((get q.sourceDepth client).getD 0 - 1) }
  | .commandDone =>
    let diagnosed := q.replies.any (fun
      | (none, .error (some _)) => true
      | _ => false)
    let q := if q.cliSourceFailed && !diagnosed then reply q none (.error (some [])) else q
    .ok { q with cliSourceFailed := false }

def fireItem (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (item : Item) : Except Bytes QState :=
  let remove := fun q => setItems q key ((items q key).drop 1)
  match item.phase with
  | .waiting => .ok ⟨st, q⟩
  | .continued => .ok ⟨st, remove q⟩
  | .fresh =>
    let q := { q with number := q.number + 1 }
    match item.body with
    | .callback cb => (runCallback p st q item cb).map (fun q => ⟨st, remove q⟩)
    | .command cmd =>
      if item.client.isSome && (clientAt st item.client).isNone then
        .ok ⟨st, setItems q key (prune item.group ((items q key).drop 1))⟩
      else fireCommand p st q key item cmd

inductive Result where
  | done (state : QState)
  | blocked (state : QState)
  | outside (reason : Bytes)
  | exhausted

structure Scan where
  keys : List (Option Nat)
  progressed : Bool := false

def startScan (st : State) : Scan :=
  ⟨none :: (st.clients.zipIdx.map fun (_, id) => some id), false⟩

inductive Action where
  | fire (key : Option Nat) (item : Item) (remaining : List (Option Nat))
  | rescan
  | complete (job : Job)
  | outside (reason : Bytes)
  | stop

def action (p : Params) (q : QueueData) (scan : Scan) : Action :=
  let ready := fun key => (items q key).head?.any (·.phase != .waiting)
  match scan.keys.dropWhile (fun key => !ready key) with
  | key :: rest =>
    match (items q key).head? with
    | some item => .fire key item (key :: rest)
    | none => .stop
  | [] =>
    if scan.progressed then .rescan
    else if q.jobs.isEmpty then .stop
    else
      match (p.chooseJob (q.jobs.map (·.id))).bind (fun id => q.jobs.find? (·.id == id)) with
      | some job => .complete job
      | none => .outside (bytes "asynchronous completion order unavailable")

def stopped (q : QState) : Result :=
  if q.queue.queues.any (fun entry => !entry.2.isEmpty) then .blocked q else .done q

def advance (p : Params) (q : QState) (act : Action) (scan : Scan) :
    Except Result (QState × Scan) :=
  match act with
  | .stop => .error (stopped q)
  | .outside reason => .error (.outside reason)
  | .rescan => .ok (q, startScan q.state)
  | .complete job =>
    match completeJob p q.state q.queue job with
    | .ok data => .ok (⟨q.state, data⟩, startScan q.state)
    | .error reason => .error (.outside reason)
  | .fire key item rest =>
    match fireItem p q.state q.queue key item with
    | .error reason => .error (.outside reason)
    | .ok next =>
      let progressed := item.phase == .fresh &&
        !((itemAt next.queue item.id).any (·.phase == .waiting))
      .ok (next, ⟨rest, scan.progressed || progressed⟩)

def drain (p : Params) : Nat → QState → Scan → Result
  | 0, q, scan =>
    match action p q.queue scan with
    | .stop => stopped q
    | _ => .exhausted
  | fuel + 1, q, scan =>
    match advance p q (action p q.queue scan) scan with
    | .ok (next, scan) => drain p fuel next scan
    | .error result => result

def run (p : Params) (q : QState) : Result :=
  drain p p.fuel q (startScan q.state)

def submissionBodies (p : Params) (client : Option Nat) (commands : List Command) : List Body :=
  commandBodies commands ++ if p.literalCaller && client.isNone then [.callback .commandDone] else []

def submissionContext (p : Params) (client : Option Nat) (ctx : Context) : Context :=
  { ctx with commandLine := if ctx.globalHook then false else p.literalCaller && client.isNone }

def submit (p : Params) (q : QState) (client : Option Nat)
    (text : Bytes) (ctx : Context := {}) : QState :=
  let current := validCurrent (toFind p.given q.state) ctx.current
  let parseCtx := p.parseContext q.state { client := client, current := current } current
  let parseCtx := { parseCtx with
    file := none
    firstLine := 0
    flags := { parseCtx.flags with oneGroup := true } }
  let (data, commands, _) := parseInto p parseCtx q.queue false text
  let (data, sid) := freshContext data (submissionContext p client { ctx with
    current, savedTarget := ctx.savedTarget.or (saveContextTarget q.state current) })
  let bodies := match commands with
    | .ok commands => submissionBodies p client commands
    | .error message => [.callback (.parseError message ctx.control)]
  { q with queue := append data client sid bodies }

def runText (p : Params) (q : QState) (client : Option Nat) (text : Bytes) : Result :=
  let control := (clientAt q.state client).any (·.control)
  run p (submit p q client text { control })

def submitArgv (p : Params) (q : QState) (client : Option Nat) (argv : List Bytes) : QState :=
  let ctx := p.parseContext q.state { client := client } {}
  let ctx := { ctx with
    file := none
    firstLine := 0
    flags := { ctx.flags with oneGroup := true } }
  let result := p.build ctx q.queue.env q.queue.nextGroup (Parse.splitArguments 0 argv)
  let control := (clientAt q.state client).any (·.control)
  let done := if p.literalCaller && control && (clientAt q.state client).any (·.session.isNone)
    then [.callback .noop] else []
  let (data, bodies) := match result with
    | .ok (cmds, cursor) =>
      ({ q.queue with env := cursor.env, nextGroup := cursor.nextGroup },
        submissionBodies p client (cmds.map (commandOf none false)) ++ done)
    | .error (error, env) =>
      ({ q.queue with env }, [.callback (.parseError error.message control)])
  let (data, sid) := freshContext data (submissionContext p client {})
  { q with queue := append data client sid bodies }

def runArgv (p : Params) (q : QState) (client : Option Nat) (argv : List Bytes) : Result :=
  run p (submitArgv p q client argv)

end Tmuxspec.Server.Queue
