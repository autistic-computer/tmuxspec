import Tmuxspec.Server.ExecQueue

namespace Tmuxspec.Server.Exec

inductive Request where
  | reset (shell : Bytes) (editor : Option Bytes) (owner : Nat := 0) (environment : List Bytes := [])
  | client (name : Bytes) (session : Option Nat) (utf8 : Bool := true) (peer : Peer := {})
  | account (group : Bool) (id : Nat) (name : Bytes)
  | lockEvent (event : LockEvent)
  | alert (input : Alerts.Input)
  | submitEvents (events : List Hooks.Payload)
  | disconnect (client : Nat)
  | caller (client : Option Nat) (directory home : Option Bytes)
  | callerEnv (client : Option Nat) (assignments : List Bytes)
  | run (client : Option Nat) (argv : List Bytes)
  | text (client : Option Nat) (input : Bytes)
  | file (path contents : Bytes)
  | shell (command : Bytes) (status : Nat) (output : List Bytes)
  | notes (enabled : Bool)
  | state
  | coverage
  | bad

inductive Reply where
  | ok
  | client (id : Nat)
  | command (result : Result) (notices : List (Nat × Bytes))
  | outside (reason : Bytes)
  | rejected (check : InvariantCheck)
  | state (full : Full)
  | coverage
  | bad

def rejectionTag : InvariantCheck → String
  | .session => "session"
  | .groupedSession => "groupedSession"
  | .family => "family"
  | .json => "json"
  | .disposition => "disposition"
  | .publication => "publication"
  | .bufferStore => "bufferStore"

structure Exe where
  params : Params
  queue : QueueState
  inputs : QueueInputs := {}

def boot (params : Params) : Exe := ⟨params, queued (initial params), { requireCallerDirectory := true }⟩

def Exe.full (exe : Exe) : Full := noteState exe.queue

def commandStatus (client : Option Nat) (queue : QueueState) (result : Result) : Result :=
  if client.isNone && result.error.isNone then
    let error := queue.queue.replies.findSome? fun
      | (none, .error message) => message
      | _ => none
    { result with status := if error.isSome then .error else .ok, error }
  else result

def commandReply (exe : Exe) (client : Option Nat) : QueueResult → Exe × Reply
  | .outside reason => (exe, .outside reason)
  | .rejected check => (exe, .rejected check)
  | .exhausted => (exe, .outside (Parse.bytes "command queue exhausted"))
  | .done queue | .blocked queue =>
    let notes := if exe.inputs.notes then queue.queue.notices
      else queue.queue.notices.filter (fun (_, line) => (Parse.bytes "%message ").isPrefixOf line)
    if client.isNone && (Queue.hasCliChannelWait queue.queue || Queue.hasCliEventWait queue.queue) then
      (exe, .outside (Parse.bytes "CLI caller waits"))
    else if client.isNone && queue.queue.cliRawStdout.isSome &&
        (queue.queue.cliRawReuse || cliStderrAfterRaw queue.queue) then
      (exe, .outside (Parse.bytes "CLI output descriptor reuse"))
    else ({ exe with queue }, .command (commandStatus client queue (queueReply queue client)) notes)

def validCaller (exe : Exe) (client : Option Nat) : Bool :=
  client.all (fun i => exe.queue.state.clients[i]?.isSome)

def updateCaller (exe : Exe) (client : Option Nat) (f : Caller → Caller) : Exe × Reply :=
  if validCaller exe client then
    let key := callerKey exe.queue.state client
    let callers := Queue.put exe.inputs.callers key (f (caller exe.inputs exe.queue.state client))
    ({ exe with inputs := { exe.inputs with callers } }, .ok)
  else (exe, .bad)

def callerAssignments (assignments : List Bytes) : Env.ClientEnvironment :=
  assignments.foldl (fun env assignment =>
    let name := assignment.takeWhile (· != 61)
    match assignment.drop name.length with
    | [] => env
    | _ :: value => env.insert (Env.CStringBytes.ofBytes name) (Env.CStringBytes.ofBytes value)) ∅

def step (exe : Exe) (request : Request)
    (publish : QueueResult → QueueResult := checkQueueStores) (omitProved : Bool := false) : Exe × Reply :=
  match request with
  | .reset shell editor owner environment =>
    let globalEnvironment := environment.foldl (fun env entry => Env.environ_put env (.ofBytes entry)) ∅
    let params : Params := {
      startup := ⟨shell, editor⟩
      serverUid := owner
      globalEnvironment := globalEnvironment
      formatWidths := exe.params.formatWidths }
    (boot params, .ok)
  | .client name session utf8 peer =>
    match addClient exe.full name session utf8 peer with
    | none =>
      let denied := newClient exe.full.state name session utf8 peer
      match denied.accessExit with
      | none => (exe, .bad)
      | some error =>
        (exe, .command { full := exe.full, status := .error, error := some error } [])
    | some (full, id) =>
      let latest := (full.state.clients[id]?).elim exe.queue.queue.latestWindowClients
        (markLatest full.state exe.queue.queue.latestWindowClients)
      let nextQ : QueueState := { exe.queue with
        state := full.state, keys := full.keys
        queue := { exe.queue.queue with latestWindowClients := latest } }
      let event := Hooks.forClient (given exe.params full) full.state (Parse.bytes "client-created") id
      match runExternalEvents exe.params exe.inputs nextQ [event] publish omitProved with
      | .done q' | .blocked q' => ({ exe with queue := q' }, .client id)
      | .outside reason => (exe, .outside reason)
      | .rejected check => (exe, .rejected check)
      | .exhausted => (exe, .outside (Parse.bytes "command queue exhausted"))
  | .account group id name =>
    let accounts := exe.inputs.accounts.filter fun (kind, key, canonical) =>
      kind != group || (key != id && canonical != name)
    ({ exe with inputs := { exe.inputs with accounts := (group, id, name) :: accounts } }, .ok)
  | .lockEvent event => commandReply exe none (runLockEvent exe.params exe.inputs exe.queue event publish omitProved)
  | .alert input => commandReply exe none (runAlertInput exe.params exe.inputs exe.queue input publish omitProved)
  | .submitEvents events => commandReply exe none (runExternalEvents exe.params exe.inputs exe.queue events publish omitProved)
  | .disconnect client =>
    if validCaller exe (some client) then
      commandReply exe none (disconnectClient exe.params exe.inputs exe.queue client publish omitProved)
    else (exe, .bad)
  | .caller client directory home => updateCaller exe client (fun c => { c with directory, home })
  | .callerEnv client assignments => updateCaller exe client
      (fun c => { c with environment := callerAssignments assignments })
  | .run client argv =>
    if validCaller exe client then
      commandReply exe client (runArgv exe.params exe.inputs exe.queue client argv publish omitProved)
    else (exe, .bad)
  | .text client text =>
    if validCaller exe client then
      commandReply exe client (runText exe.params exe.inputs exe.queue client text publish omitProved)
    else (exe, .bad)
  | .file path contents =>
    let files := Queue.put exe.inputs.files path contents
    ({ exe with inputs := { exe.inputs with files } }, .ok)
  | .shell command status output =>
    let shells := Queue.put exe.inputs.shells command (status, output)
    ({ exe with inputs := { exe.inputs with shells } }, .ok)
  | .notes enabled => ({ exe with inputs := { exe.inputs with notes := enabled } }, .ok)
  | .state => (exe, .state exe.full)
  | .coverage => (exe, .coverage)
  | .bad => (exe, .bad)

def executableStep (exe : Exe) (request : Request) : Exe × Reply :=
  step exe request id true

end Tmuxspec.Server.Exec
