import Tmuxspec.Server.ExecQueue
import Tmuxspec.Server.ExecByteThm
import Tmuxspec.Server.SessionsWfNewWindow

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open Sessions (flag has positionals)

def coverageRejections : List (String × String × InvariantCheck) :=
  [("move-window", "aliased renumbering history", .family),
   ("new-window", "dangling current link after a failed replacement", .family)]

def outsideOneOf (reasons : List String) : Outcome → Bool
  | .outside reason => reasons.any (fun label => bytes label == reason)
  | _ => false

def outcomeSteps : Outcome → Bool
  | .step _ => true
  | .outside _ | .rejected _ => false

def shellPlanOutside (params : Params) (inv : Invocation) (cmd : Parse.Cmd)
    (queue : Option (QueueInputs × QueueState)) (reason : String) : Bool :=
  queue.any fun (inputs, q) => Id.run do
    let clear := clearOutput q inv.client
    let p := liveQueueParams params inputs (queueParams params inputs (noteState q)) clear
    let command := Queue.commandOf none false cmd
    let (data, ctx) := Queue.freshContext clear.queue (Queue.submissionContext p inv.client {})
    let submitted := Queue.append data inv.client ctx (Queue.submissionBodies p inv.client [command])
    let some item := Queue.itemAt submitted data.nextId | return false
    let data := { submitted with number := submitted.number + 1 }
    let data := Queue.guard p q.state data inv.client "begin" (Queue.contextAt data item.context).control
    let .ok (data, prep, _, false) := Queue.prepare p q.state data item command (p.metadata command.name)
      | return false
    return match Queue.plan p q.state data prep with
    | .error actual => actual == bytes reason
    | _ => false

def listingFailureReasons : String → List String
  | "list-buffers" => ["buffer format expansion", "unspecified time render"]
  | "list-clients" => ["format expansion", "unspecified time render", "list terminal client"]
  | "list-panes" => ["list filter format", "list format", "unspecified time render"]
  | "list-sessions" | "list-windows" => ["format expansion", "unspecified time render"]
  | _ => []

def listingOutcome (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    String → Outcome
  | "list-buffers" => runBuffer params full inv cmd
  | "list-clients" => runClients params full inv cmd
  | _ => runFamily params full inv cmd

def listingFormatFailure (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (name : String) : Bool :=
  outsideOneOf (listingFailureReasons name) (listingOutcome params full inv cmd name)

def listingExclusionLabel (name : String) : String :=
  if name == "list-sessions" then "unavailable listing observations, including wall-clock default"
  else "unavailable listing observations"

def eventFilterFailure (params : Params) (inv : Invocation) (cmd : Parse.Cmd)
    (inputs : QueueInputs) (q : QueueState) (event : Hooks.Payload) : Bool :=
  let clear := clearOutput q none
  let p := liveQueueParams params inputs (queueParams params inputs (noteState q)) clear
  let waiters := clear.queue.eventWaiters.filter fun waiter =>
    waiter.name == event.name && waiter.filter == flag cmd 'F' &&
      (Queue.itemAt clear.queue waiter.item).any (fun item => item.client == inv.client)
  (positionals cmd).head? == some event.name &&
    (match Queue.notifyEventWaiters p clear.state { clear.queue with eventWaiters := waiters } event with
    | .error reason => reason == bytes "wait-for event filter expansion"
    | .ok _ => false)

def exclusionForm (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (name form : String) (queue : Option (QueueInputs × QueueState) := none)
    (event : Option Hooks.Payload := none) : Bool :=
  let st := full.state
  let g := givenForCommand params full inv cmd
  let args := positionals cmd
  let client := Clients.callingClient st inv
  let terminal := client.any (!·.control)
  let target := fun key kind =>
    match resolveTarget g st (Sessions.withLiveTarget st inv) (flag cmd key) kind {} with
    | .found target => some target
    | _ => none
  let selected := target 't' .pane
  let window := selected.bind (fun t => t.window.bind (windowById st))
  let format := fun input : Option Bytes => input.any fun text =>
    Format.containsTemplate text && !(expandScopedResult (formatContext params full.environment) st inv
      (selected.getD {}) params.formatLocals text).isOk
  let listing := format (flag cmd 'F') || format (flag cmd 'f')
  let positional := args.any (fun text => format (some text))
  let buffer := Buffers.selectBuffer full.buffers (flag cmd 'b')
  match name, form with
  | _, "unavailable scrollbar style dimensions" =>
    (target 't' (if name == "resize-window" || name == "next-layout" || name == "previous-layout" then .window else .pane)).any fun t =>
      (t.window.bind (windowById st)).any fun w =>
        (Panes.scrollbarExtraOption g st w).isNone ||
        (t.pane.any fun pid => (Panes.scrollbarExtraOption g st w pid).isNone)
  | _, "client retirement order" =>
    queue.any fun _ =>
      match execute { params with deferWindowSizes := true } full inv cmd with
      | .step result => clientRetirementOrderFor st result.full.state
      | .outside _ | .rejected _ => false
  | _, "lost client's source completion in another queue" =>
    queue.any fun (_, q) => (List.range q.state.clients.length).any fun index => sourceElsewhere index q.queue
  | _, "client loss and pending job order" | _, "exit sweep and pending job order" =>
    queue.any fun (inputs, q) =>
      match runArgv params inputs q inv.client (Queue.commandOf none false cmd).argv with
      | .outside reason => reason == bytes (if form == "client loss and pending job order" then lossJobFailure else exitJobFailure)
      | _ => false
  | _, "unattached sweep reentry" =>
    (windowDispositionStep params full inv cmd).any fun step =>
      step.status == .outside (bytes Groups.reentrySweepFailure)
  | _, "unattached sweep closed destination" =>
    (windowDispositionStep params full inv cmd).any fun step =>
      step.status == .outside (bytes Groups.sweptDestinationFailure)
  | _, "unattached sweep closed saved next session" =>
    (windowDispositionStep params full inv cmd).any fun step =>
      step.status == .outside (bytes Groups.savedNextFailure)
  | _, "unattached sweep walk skips a session" =>
    if windowDispositionCommand (bytes name) then
      (windowDispositionStep params full inv cmd).any fun step =>
        step.status == .outside (bytes Clients.walkSkipFailure)
    else outsideOneOf [Clients.walkSkipFailure] (runClients params full inv cmd)
  | "attach-session", "-x parent signal" => has cmd 'x'
  | _, "terminal clients" => terminal
  | "attach-session", "unsupported formats" => format (flag cmd 'c')
  | _, "four-byte key spellings" =>
    let keys := if name == "send-keys" then
        if has cmd 'l' || has cmd 'H' then [] else args
      else args.take 1
    keys.any fun key =>
      match Options.keyFromString Options.keyNames key with
      | .outside => true
      | _ => false
  | "break-pane", "unsupported formats" => has cmd 'P' && format (flag cmd 'F')
  | "clear-history", "-H screen hyperlinks" => has cmd 'H'
  | "detach-client", "-E needs a shell process" =>
    (flag cmd 'E').any (fun command => !(Parse.Lex.cString command).isEmpty)
  | "detach-client", "-P terminal parent signal" =>
    has cmd 'P' && (flag cmd 'E').isNone &&
      match Clients.lookupClient g st (Clients.queueClient g st inv) (flag cmd 't') with
      | .ok (i, _) =>
        match (if has cmd 's' then
            Sessions.resolve g st (Clients.queueClient g st inv) (flag cmd 's') .session { canFail := true }
          else .ok {}) with
        | .ok source =>
          !(has cmd 's' && source.session.isNone) &&
            (st.clients.zipIdx.filter fun row => row.1.accessExit.isNone &&
              if has cmd 's' then row.1.session == source.session
              else if has cmd 'a' then row.1.session.isSome && row.2 != i
              else row.2 == i).any (!·.1.control)
        | .error _ => false
      | .error _ => false
  | _, "pending client work" | "kill-server", "server restart and pending client work" =>
    let pendingClient := fun c : Client =>
      if name == "detach-client" then (flag cmd 't').any (· == c.name)
      else if name == "kill-session" then (target 't' .session).any fun t => t.session == c.session
      else true
    queue.any fun (_, q) => q.queue.queues.any fun (client, items) =>
      !items.isEmpty && (client.bind (st.clients[·]?)).any pendingClient
  | "display-message", "terminal status message" =>
    !has cmd 'p' && (Clients.currentClient g st inv (flag cmd 'c') >>= (st.clients[·]?)).any (!·.control)
  | "display-message", "-a process and terminal format enumeration" => has cmd 'a' && !has cmd 'j'
  | "display-message", "-I stdin to an empty pane" =>
    has cmd 'I' && !has cmd 'j' && !client.any (·.session.isSome) &&
      (selected.bind (fun t => t.pane.bind (paneById st))).any (fun (_, pane) => pane.pid == 0)
  | "display-message", "-v hash expansion trace" =>
    has cmd 'v' && !has cmd 'l' && (args.head?.or (flag cmd 'F')).any (·.contains 35)
  | "display-message", "wall-clock format" =>
    !has cmd 'l' && Format.needsTime ((args.head?.or (flag cmd 'F')).getD Panes.displayTemplate)
  | "display-message", "unavailable format observations or evaluator limits" =>
    !has cmd 'l' && (listing || positional)
  | "if-shell", "unavailable shell outcome" |
    "run-shell", "unavailable shell outcome" =>
    shellPlanOutside params inv cmd queue "shell outcome unavailable or ambiguous"
  | "if-shell", "unavailable format expansion" | "run-shell", "unavailable format expansion" =>
    shellPlanOutside params inv cmd queue "format expansion unavailable"
  | "run-shell", "delay outside the supported decimal range" =>
    shellPlanOutside params inv cmd queue "timer delay outside decimal range"
  | "run-shell", "delayed -C without a command" =>
    shellPlanOutside params inv cmd queue "run-shell -C without command"
  | _, "unsupported size formats, layout result undefined in the model, or grouped renumber collision" | "split-window", "unsupported formats or layout result undefined in the model" =>
    format (flag cmd 'l') || format (flag cmd 'p')
  | "kill-pane", "unavailable pane filter observations or grouped renumber collision" =>
    outsideOneOf ["kill-pane filter format", "grouped floating kill with renumber collision",
      Groups.renumberFailure] (execute params full inv cmd)
  | "kill-session", "unavailable session filter observations" =>
    has cmd 'a' && (flag cmd 'f').isSome &&
      outsideOneOf ["format expansion", "unspecified time render"] (runClients params full inv cmd)
  | "kill-window", "unavailable window filter observations" =>
    has cmd 'a' && (flag cmd 'f').isSome &&
      outsideOneOf ["format expansion", "unspecified time render"] (execute params full inv cmd)
  | _, "active target without a session" =>
    let key := if has cmd 's' then 's' else 't'
    let kind := if ["last-window", "next-window", "previous-window"].contains name then
      Find.FindType.session else .window
    flag cmd key == some (bytes "@") && (target key kind).any (·.session.isNone)
  | _, "unavailable listing observations"
  | "list-sessions", "unavailable listing observations, including wall-clock default" =>
    listingFormatFailure params full inv cmd name
  | "list-keys", "missing notes tables" =>
    has cmd 'N' && !(full.keys.tables.any (fun t => t.1 == bytes "prefix") &&
      full.keys.tables.any (fun t => t.1 == Keys.rootTable))
  | "list-keys", "-1 terminal status" => has cmd '1' && terminal
  | _, "unsupported path formats" => positional
  | "load-buffer", "unavailable CLI stdin" => args.head? == some (bytes "-") &&
      (params.readBufferFile (bytes "-")).isNone
  | _, "-w clipboard" => has cmd 'w'
  | "lock-session", "terminal lock without session" =>
      (target 't' .session).any (·.session.isNone) && st.clients.any fun c =>
        !c.control && c.session.isNone && !Clients.clientHas c "suspended"
  | "move-pane", "-M" => has cmd 'M'
  | "move-window", "aliased renumbering history" => has cmd 'r' &&
      (target 't' .session).any fun t => t.session.any fun id =>
        (sessionById st id).any (Sessions.renumberCollision g st)
  | _, "unavailable caller directory" => queue.any fun (inputs, _) =>
      let inv := callerInvocation inputs st inv
      inputs.requireCallerDirectory && inv.callerDirectory.isNone && inv.callerHome.isNone &&
        st.sessions.all (·.cwd.isEmpty)
  | "new-pane", "unsupported formats or layout result undefined in the model" => ['x', 'y', 'X', 'Y'].any (format ∘ flag cmd)
  | "new-session", "terminal attachment" =>
      terminal && (!has cmd 'd' || (Sessions.newSessionAttachTarget g st inv cmd).isSome)
  | "new-session", "destroy-unattached sweep on fresh attachment" =>
      (runSessionUnchecked g st inv cmd).any (·.status == .outside (bytes form))
  | "new-session", "unsupported formats" => format (flag cmd 's')
  | "new-window", "unsupported formats" => format (flag cmd 'n')
  | "new-window", "dangling current link after a failed replacement" =>
      Sessions.currentReplacementFork g st inv cmd
  | "paste-buffer", "unavailable screen for -p" => has cmd 'p' && buffer.isSome &&
      selected.any fun t => t.pane.any fun id => (params.bracketedPaste id).isNone
  | "paste-buffer", "unavailable pane input" => buffer.isSome && window.any fun w =>
      Sessions.optionNumber g st (.window w.id) "monitor-activity" != 0
  | "refresh-client", "terminal clipboard" => has cmd 'l'
  | "resize-pane", "-M" => has cmd 'M'
  | "resize-pane", "-T" => has cmd 'T'
  | "next-layout", "layout selection undefined in the model"
  | "previous-layout", "layout selection undefined in the model"
  | "select-layout", "layout selection undefined in the model" =>
    outsideOneOf ["undefined layout selection"] (execute params full inv cmd)
  | "select-layout", "saved floating JSON on a tiled window" =>
    outsideOneOf ["floating JSON layout"] (execute params full inv cmd)
  | "select-layout", "floating JSON with a target found only by the tiled resolver" =>
    outsideOneOf ["not yet modelled"] (execute params full inv cmd)
  | "respawn-pane", "unsupported directory format" |
    "respawn-window", "unsupported directory format" => format (flag cmd 'c')
  | "respawn-window", "zoomed or floating layout with modal pane" =>
    (target 't' .window >>= fun t => t.window >>= windowById st).any fun w =>
      (has cmd 'k' || !w.panes.any Maintenance.liveProcess) &&
        (w.zoom.isSome || w.floating.any (·.modal.isSome))
  | "save-buffer", "unavailable file output" => buffer.any fun b => args.head?.any fun path =>
      (params.writeBufferFile { path, data := b.data, append := has cmd 'a' }).isNone
  | "select-pane", "unavailable format observations or evaluator limits" => format (flag cmd 'T')
  | "send-keys", "-K timed or terminal client input" => has cmd 'K' &&
      queue.any fun (inputs, q) =>
        match runArgv params inputs q inv.client (Queue.commandOf none false cmd).argv with
        | .outside reason =>
          ["client key repeat-time", "client key prefix-timeout", "client key mouse event",
            "client key pane mode", "client key pane exit prompt", "client key overlay"].any
            (fun name => bytes name == reason)
        | _ => false
  | "send-keys", "-M" => has cmd 'M'
  | "send-keys", "-R screen reset" => has cmd 'R'
  | "send-keys", "-X in an interactive mode" =>
      has cmd 'X' && selected.any (fun target => target.pane.any params.paneHasMode)
  | "send-keys", "repeat formats" => format (flag cmd 'N')
  | _, "interactive pane input" => selected.any (fun target => target.pane.any params.paneHasMode)
  | _, "queued pane writes" => queue.any fun (inputs, q) =>
      if name == "send-keys" && has cmd 'K' then
        match runArgv params inputs q inv.client (Queue.commandOf none false cmd).argv with
        | .outside reason => reason == bytes "pane output affects alerts or hooks"
        | _ => false
      else
        match runKeys params full inv cmd with
        | .step result => sentTriggersAlert g result.full.state result.sent
            (q.queue.hookMonitors.isEmpty && q.queue.eventWaiters.all (·.pane.isSome))
        | _ => false
  | _, "pane key encoding or screen mode" | _, "oversized repeated writes" =>
      selected.any fun target =>
        let ctx := keyContext params full inv cmd target
        (Keys.run (keyStoreFor full inv) ctx cmd).any fun reply =>
          match reply.result with
          | .error _ => false
          | .ok output =>
            match keyPaneWrites params full target output with
            | .error (.outside reason) => reason == bytes
                (if form == "oversized repeated writes" then "pane key write size" else "pane key encoding or mode")
            | _ => false
  | "set-buffer", "buffer index exhaustion" =>
      let kept := (Buffers.prune ((bufferLimit params full).value - 1) (Buffers.paste_walk full.buffers)).1
      (flag cmd 'b').isNone && (flag cmd 'n').isNone && args.head?.any (!·.isEmpty) &&
        (Buffers.probeName (kept.map Buffers.Buffer.name) (bytes "buffer")
          (min (kept.length + 1) UInt32.size) full.buffers.nextIndex).isNone
  | "set-environment", "-F needs unavailable observations or exceeds evaluator limits" => has cmd 'F' && format args[1]?
  | "set-hook", "terminal/screen/mode/process/focus hooks" => args.head? == some (bytes "pane-focus-in")
  | "set-option", "four-byte or locale-sensitive key spellings" |
    "set-window-option", "four-byte or locale-sensitive key spellings" =>
      args.head?.any (fun name => (Options.options_search params.catalog name).any (·.type == .key)) &&
        args[1]?.any fun value =>
          match Options.keyOf value with
          | .outside => true
          | _ => false
  | "set-option", "option runtime effects" | "set-window-option", "option runtime effects" =>
    outsideOneOf ["option runtime effects"] (runOptions params full inv cmd)
  | "set-option", "unavailable format observations or evaluator limits"
  | "set-window-option", "unavailable format observations or evaluator limits" =>
    has cmd 'F' && positional
  | "show-buffer", "missing registered client" => inv.client.isSome && client.isNone && buffer.isSome
  | "show-buffer", "attached non-control output" => terminal && client.any (·.session.isSome) && buffer.isSome
  | "show-buffer", "unavailable character widths" => client.any (fun c => !Clients.clientHas c "UTF-8") &&
      buffer.any fun b => b.data.any (· >= 128)
  | "show-hooks", "hook fire wall-clock time" => flag cmd 'F' == some (bytes "#{hook_fire_time}")
  | "show-messages", "-J" => has cmd 'J'
  | "show-messages", "without -T" => !has cmd 'T'
  | "show-messages", "non-control terminals" => has cmd 'T' && terminal
  | "show-prompt-history", "attached non-control output" =>
    client.any (fun c => !c.control && c.session.isSome)
  | "source-file", "locale-dependent character classes" =>
      args.any (fun path => (bytes "/[[:").isPrefixOf path) &&
        queue.any fun (inputs, _) => inputs.files.any fun (path, _) => path.any (· >= 128)
  | "source-file", "unavailable relative cwd or formats" =>
      args.head?.any (fun path => path.head? != some 47) && queue.any fun (inputs, _) =>
        (callerInvocation inputs st inv).callerDirectory.isNone
  | "source-file", "hook behind a command-line job" =>
      inv.client.isNone && queue.any fun (inputs, q) =>
        match runArgv params inputs q none (Queue.commandOf none false cmd).argv with
        | .outside reason => reason == bytes jobHoldFailure
        | _ => false
  | "source-file", "relative source-file in a hook with no client" =>
      inv.client.isNone && queue.any fun (inputs, q) =>
        match runArgv params inputs q none (Queue.commandOf none false cmd).argv with
        | .outside reason => reason == bytes hookSourceFailure
        | _ => false
  | "split-window", "-I" => has cmd 'I'
  | "split-window", "-W outside a command queue" => queue.isNone && has cmd 'W'
  | "split-window", "-c" => has cmd 'c'
  | "split-window", "-e" => has cmd 'e'
  | "suspend-client", "live client signal" =>
    ((Clients.lookupClient g st inv (flag cmd 't')).toOption.map Prod.snd).any fun c =>
      c.session.isSome && c.accessExit.isNone && !(["dead", "suspended", "exit"].any (Clients.clientHas c))
  | "wait-for", "unavailable event filter observations" =>
    has cmd 'E' && (flag cmd 'F').isSome &&
      queue.any (fun (inputs, q) => event.any (eventFilterFailure params inv cmd inputs q))
  | "wait-for", "command-line commands behind a waiting hook" =>
    inv.client.isNone && queue.any fun (_, q) => globalHookWaits q.queue
  | "wait-for", "command-line waiter name unavailable" =>
    queue.any fun (_, q) => waitNeedsCliName q.state q.queue (Queue.commandOf none false cmd)
  | _, "unsupported formats" | _, "unavailable format observations or evaluator limits" |
    "set-hook", "unavailable format observations, evaluator limits or command values changing parser environment" => listing || positional
  | _, _ => false

private theorem outsideOneOf_iff (reasons : List String) (out : Outcome) :
    outsideOneOf reasons out = true ↔
      ∃ reason, out = .outside reason ∧ reason ∈ reasons.map bytes := by
  cases out with
  | outside reason => simp [outsideOneOf, List.any_eq_true, List.mem_map, beq_iff_eq]
  | step result => simp [outsideOneOf]
  | rejected check => simp [outsideOneOf]

private theorem outsideOneOf_validate (reasons : List String) (out : Outcome) :
    outsideOneOf reasons (validate out) = outsideOneOf reasons out := by
  cases out with
  | outside reason => rfl
  | rejected check => rfl
  | step result =>
    change outsideOneOf reasons
      (if @decide (Server.WellFormed result.full.state) (Sessions.decideState result.full.state)
       then .step result else .rejected .publication) = false
    split <;> rfl

theorem listing_exclusion_outside_iff (params : Params) (full : Full) (inv : Invocation)
    (argv : List Bytes) (cmd : Parse.Cmd) (name : String)
    (parsed : prepare full argv = .ok cmd) (entry : Sessions.entryName cmd = bytes name)
    (listed : name = "list-buffers" ∨ name = "list-clients" ∨ name = "list-panes" ∨
      name = "list-sessions" ∨ name = "list-windows") :
    exclusionForm params full inv cmd name (listingExclusionLabel name) = true ↔
      ∃ reason, dispatch params full inv argv = .outside reason ∧
        reason ∈ (listingFailureReasons name).map bytes := by
  rw [← outsideOneOf_iff, dispatch, dispatchCandidate, parsed, outsideOneOf_validate]
  rcases listed with h | h | h | h | h <;> subst name
  all_goals
    change listingFormatFailure params full inv cmd _ = true ↔ _
    rw [listingFormatFailure]
    have row : ∃ forms, coverageFor (Sessions.entryName cmd) = some (.partly forms) := by
      rw [entry]
      first
      | exact ⟨["unavailable listing observations"], by decide +kernel⟩
      | exact ⟨["unavailable listing observations, including wall-clock default"], by decide +kernel⟩
    obtain ⟨forms, row⟩ := row
    have still : settles cmd = false := by
      simp [settles, isReadOnly, entry, Maintenance.handled, isEnvironment, isBuffer, isKeys,
        isFamilyReadOnly, isOptionShow, isBufferReadOnly, isClientReadOnly, isKeyReadOnly,
        bytes_beq, bytes_eq_iff]
    simp only [execute_of_not_settles still, executeCommand, row]
    simp [entry, listingOutcome, Maintenance.handled, isOptions, isOptionShow, isEnvironment,
      isBuffer, routesToClients, isClientCommand, isKeys, Keys.isSend, windowDispositionStep,
      windowDispositionTarget, windowDispositionCommand, checkedPaneStep, floatingStep,
      isFamilyReadOnly, jsonLayout, bytes_beq, bytes_eq_iff]

end Tmuxspec.Server.Exec
