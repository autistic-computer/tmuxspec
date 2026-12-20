import Tmuxspec.Server.Alerts
import Tmuxspec.Server.Base
import Tmuxspec.Server.Env
import Tmuxspec.Server.Buffers
import Tmuxspec.Server.Locks
import Tmuxspec.Parse.Parser
import Tmuxspec.Options.Table

namespace Tmuxspec.Server.Queue

open Tmuxspec.Parse (bytes)

structure Command where
  argv : List Bytes
  group : Nat
  line : Nat
  flags : Parse.Args.Flags := []
  args : List Parse.Value := []
  file : Option Bytes := none
  verbose : Bool := false
  parsed : Option Parse.Cmd := none

def Command.name (cmd : Command) : Bytes := cmd.argv.head?.getD []

def Command.has (cmd : Command) (flag : Char) : Bool :=
  cmd.flags.any (fun entry => entry.1 == Parse.Args.ascii flag)

def Command.flag (cmd : Command) (flag : Char) : Option Bytes :=
  (cmd.flags.find? (fun entry => entry.1 == Parse.Args.ascii flag)).bind (·.2.values.getLast?)

def valueText : Parse.Value → Bytes
  | .text text => text
  | .block list => Parse.printList Parse.table list

def commandOf (file : Option Bytes) (verbose : Bool) : Parse.Cmd → Command
  | cmd@(.mk index line group flags args) =>
    let name := (Parse.table[index]?).map (·.name) |>.getD []
    let flagArgs := flags.flatMap fun (key, use) =>
      let flag := [45, key]
      if use.values.isEmpty then List.replicate use.count flag
      else use.values.flatMap fun value => [flag, value]
    let positional := args.map valueText
    let separator := if positional.head?.any (fun arg => arg.head? == some 45 && arg != [45])
      then [[45, 45]] else []
    ⟨name :: flagArgs ++ separator ++ positional, group, line, flags, args, file, verbose, some cmd⟩

structure Parsed where
  result : Except Bytes (List Command)
  env : Parse.Env
  nextGroup : Nat
  verboseLines : List Bytes

def groupRuns (cmds : List Parse.Cmd) : List (List Parse.Cmd) :=
  let groups := cmds.foldl (fun groups cmd => match groups with
    | (previous :: rest) :: groups =>
      if Parse.commandGroup previous == Parse.commandGroup cmd then
        (cmd :: previous :: rest) :: groups
      else [cmd] :: (previous :: rest) :: groups
    | _ => [[cmd]]) []
  groups.reverse.map List.reverse

abbrev Builder := Parse.Ctx → Parse.Env → Nat → List Parse.RawCommand →
  Parse.Build.Result (List Parse.Cmd × Parse.Build.Cursor)

def buildParsed : Builder :=
  fun ctx env firstGroup raw => Parse.Build.commands (Parse.buildOps ctx) ctx ctx.flags.noAlias
    ⟨env, ctx.firstLine, firstGroup⟩ none raw

def parseText (ctx : Parse.Ctx) (env : Parse.Env) (firstGroup : Nat)
    (verbose : Bool) (text : Bytes) (build : Builder := buildParsed) : Parsed :=
  let input := if ctx.flags.oneGroup then Parse.Lex.cString text else text
  let parsed := Parse.parseText ctx env input
  match parsed.error with
  | some error =>
    ⟨.error (Parse.Build.atLine ctx error.line error.message).message, parsed.env, firstGroup, []⟩
  | none =>
    match build ctx parsed.env firstGroup parsed.commands with
    | .error (error, env) => ⟨.error error.message, env, firstGroup, []⟩
    | .ok (cmds, cursor) =>
      let lines := if verbose then
        (groupRuns cmds).map fun group =>
          let (.mk _ line _ _ _) := group.headD default
          ctx.file.getD [] ++ bytes s!":{line}: " ++ Parse.printList Parse.table group
        else []
      ⟨.ok (cmds.map (commandOf ctx.file verbose)), cursor.env, cursor.nextGroup, lines⟩

structure TargetSpec where
  flag : Char
  kind : Find.FindType
  flags : Find.Flags := {}

structure Metadata where
  afterHook : Bool := false
  targetClient : Option Char := none
  clientCanFail : Bool := false
  source : Option TargetSpec := none
  target : Option TargetSpec := none

def pinnedMetadata (name : Bytes) : Metadata :=
  match String.fromUTF8! ⟨name.toArray⟩ with
  | "bind-key" | "list-buffers" | "list-commands" | "list-keys" | "list-sessions" | "lock-server" | "save-buffer" | "show-buffer" | "delete-buffer" | "show-prompt-history" | "clear-prompt-history" | "unbind-key" =>
    { afterHook := true }
  | "break-pane" =>
    { source := some ⟨'s', .pane, {}⟩, target := some ⟨'t', .window, { windowIndex := true }⟩ }
  | "capture-pane" | "clear-history" | "clock-mode" | "kill-pane" | "paste-buffer" | "pipe-pane" | "resize-pane" | "select-layout" | "send-prefix" =>
    { afterHook := true, target := some ⟨'t', .pane, {}⟩ }
  | "choose-tree" | "choose-client" | "choose-buffer" | "customize-mode" | "switch-mode" | "find-window" | "respawn-pane" | "select-pane" | "new-pane" | "split-window" =>
    { target := some ⟨'t', .pane, {}⟩ }
  | "display-panes" =>
    { afterHook := true, source := some ⟨'s', .window, {}⟩, target := some ⟨'t', .pane, {}⟩ }
  | "command-prompt" | "confirm-before" | "suspend-client" =>
    { targetClient := some 't' }
  | "copy-mode" =>
    { afterHook := true, source := some ⟨'s', .pane, {}⟩, target := some ⟨'t', .pane, {}⟩ }
  | "detach-client" =>
    { targetClient := some 't', source := some ⟨'s', .session, { canFail := true }⟩ }
  | "display-menu" | "display-popup" =>
    { afterHook := true, targetClient := some 'c', target := some ⟨'t', .pane, {}⟩ }
  | "display-message" =>
    { afterHook := true, targetClient := some 'c', clientCanFail := true, target := some ⟨'t', .pane, { canFail := true }⟩ }
  | "if-shell" | "run-shell" | "source-file" =>
    { target := some ⟨'t', .pane, { canFail := true }⟩ }
  | "join-pane" | "move-pane" | "swap-pane" =>
    { source := some ⟨'s', .pane, { defaultMarked := true }⟩, target := some ⟨'t', .pane, {}⟩ }
  | "kill-session" | "has-session" | "next-window" | "previous-window" | "last-window" =>
    { target := some ⟨'t', .session, {}⟩ }
  | "kill-window" | "unlink-window" | "respawn-window" | "rotate-window" | "last-pane" | "select-window" =>
    { target := some ⟨'t', .window, {}⟩ }
  | "list-clients" | "list-windows" | "lock-session" | "rename-session" =>
    { afterHook := true, target := some ⟨'t', .session, {}⟩ }
  | "list-panes" | "rename-window" | "resize-window" | "next-layout" | "previous-layout" =>
    { afterHook := true, target := some ⟨'t', .window, {}⟩ }
  | "load-buffer" | "set-buffer" | "show-messages" =>
    { afterHook := true, targetClient := some 't', clientCanFail := true }
  | "lock-client" | "refresh-client" =>
    { afterHook := true, targetClient := some 't' }
  | "move-window" | "link-window" =>
    { source := some ⟨'s', .window, {}⟩ }
  | "new-session" =>
    { target := some ⟨'t', .session, { canFail := true }⟩ }
  | "new-window" =>
    { target := some ⟨'t', .window, { windowIndex := true }⟩ }
  | "send-keys" =>
    { afterHook := true, targetClient := some 'c', clientCanFail := true, target := some ⟨'t', .pane, {}⟩ }
  | "server-access" =>
    { clientCanFail := true }
  | "set-environment" | "show-environment" =>
    { afterHook := true, target := some ⟨'t', .session, { canFail := true }⟩ }
  | "set-option" | "set-hook" | "show-options" | "show-hooks" =>
    { afterHook := true, target := some ⟨'t', .pane, { canFail := true }⟩ }
  | "set-window-option" | "show-window-options" =>
    { afterHook := true, target := some ⟨'t', .window, { canFail := true }⟩ }
  | "swap-window" =>
    { afterHook := true, source := some ⟨'s', .window, { defaultMarked := true }⟩, target := some ⟨'t', .window, {}⟩ }
  | "switch-client" =>
    { targetClient := some 'c' }
  | _ => {}

structure Context where
  current : Find.FindState := {}
  savedTarget : Option Sessions.SavedTarget := none
  noHooks : Bool := false
  control : Bool := false
  formats : List (Bytes × Bytes) := []
  globalHook : Bool := false
  commandLine : Bool := false

inductive Callback where
  | noop
  | print (line : Bytes)
  | parseError (message : Bytes) (control : Bool)
  | sourceComplete (client : Option Nat)
  | commandDone
deriving Inhabited

inductive Body where
  | command (cmd : Command)
  | callback (cb : Callback)

inductive Phase where
  | fresh
  | waiting
  | continued
deriving DecidableEq, Repr, Inhabited

structure Item where
  id : Nat
  body : Body
  context : Nat
  client : Option Nat
  phase : Phase := .fresh

def Item.group (item : Item) : Nat :=
  match item.body with
  | .command cmd => cmd.group
  | .callback _ => 0

inductive Stream where
  | stdout
  | stderr
  | control
  | status
  | terminal
  | pane (id : Nat)
  | server
deriving DecidableEq, Repr, Inhabited

structure Output where
  client : Option Nat
  stream : Stream
  line : Bytes
deriving DecidableEq, Repr, Inhabited

structure Channel where
  locked : Bool := false
  woken : Bool := false
  waiters : List Nat := []
  lockers : List Nat := []
deriving DecidableEq, Repr, Inhabited

structure EventWaiter where
  item : Nat
  name : Bytes
  filter : Option Bytes := none
  verbose : Bool := false
  pane : Option Nat := none
deriving DecidableEq, Repr

def paneWaitName (pane : Nat) : Bytes := 0 :: bytes (toString pane)

def splitPaneWaiter (pane item : Nat) : EventWaiter :=
  { item, name := paneWaitName pane, pane := some pane }

structure SourceTree where
  files : List (Bytes × Except Bytes Bytes) := []
  directories : List Bytes := []
  classify : Option (Find.PrimClass → Nat → Bool) := none

structure Prepared where
  client : Option Nat
  targetClient : Option Nat
  target : Find.FindState
  parent : Item
  command : Command

inductive JobResult where
  | exited (code : Nat) (lines : List Bytes)
  | signaled (signal : Nat) (lines : List Bytes)

structure SourceBatch where
  files : List Bytes
  tail : Nat
  parseOnly : Bool
  verbose : Bool
  failed : Bool

inductive Work where
  | commands (command : Option Parse.Value)
  | shell (command : Bytes) (outcome : JobResult)
  | source (batch : SourceBatch)

structure Job where
  id : Nat
  prepared : Prepared
  background : Bool
  work : Work

structure QueueData where
  queues : List (Option Nat × List Item) := []
  contexts : List (Nat × Context) := []
  channels : List (Bytes × Channel) := []
  jobs : List Job := []
  nextId : Nat := 1
  nextGroup : Nat := 1
  number : Nat := 0
  env : Parse.Env := Parse.Env.empty
  output : List Output := []
  retval : List (Nat × Nat) := []
  sourceDepth : List (Option Nat × Nat) := []
  causes : List Bytes := []
  cfgFinished : Bool := true
  wakeOrder : List Nat := []
  environment : Env.Store := {}
  buffers : Buffers.Store := {}
  capture : Bool := false
  caller : Option Nat := none
  replies : List (Option Nat × Except (Option Bytes) Bytes) := []
  notices : List (Nat × Bytes) := []
  pendingNotices : List (Nat × Bytes) := []
  sent : List (Nat × Bytes) := []
  cliSourceFailed : Bool := false
  deferredSizes : List (Nat × (Nat × Nat)) := []
  manualRefits : List Nat := []
  bufferFiles : List (Bytes × Bytes) := []
  savedWindowSizes : List (Nat × (Nat × Nat)) := []
  latestWindowClients : List (Nat × Bytes) := []
  hookCounts : List ((Options.Node × Bytes) × Hooks.Count) := []
  hookMonitors : List Hooks.Monitor := []
  pendingHooks : Option (List Hooks.Payload) := none
  alerts : Alerts.Timers := {}
  terminalEffects : List (Nat × Locks.TerminalEffect) := []
  accessExits : List (Nat × Nat × Bytes) := []
  eventWaiters : List EventWaiter := []
  exitJobRan : Bool := false
  cliRawStdout : Option Bytes := none
  cliRawReuse : Bool := false
  cliLive : Bool := false
  cliJobAfterLoss : Bool := false
  exitRecount : Option Bool := some false

def QueueData.paneWaits (q : QueueData) : List (Nat × Nat) :=
  q.eventWaiters.filterMap fun waiter => waiter.pane.map (·, waiter.item)

structure QState where
  state : State
  queue : QueueData := {}

structure Params where
  exec : State → Invocation → List Bytes → Option Step := fun _ _ _ => none
  execQueued : Option (State → QueueData → Prepared → Invocation → Option (Step × QueueData)) := none
  literalCaller : Bool := false
  shell : Bytes → Option (Nat × List Bytes) := fun _ => none
  file : Bytes → Option Bytes := fun _ => none
  metadata : Bytes → Metadata := pinnedMetadata
  hookCommands : State → Options.Node → Bytes → Nat → Bytes → Option (List Command) :=
    fun _ _ _ _ _ => none
  given : Given
  build : Builder := buildParsed
  parseContext : State → Invocation → Find.FindState → Parse.Ctx := fun _ _ _ => {}
  parseFormat : Option
      (State → QueueData → Invocation → Find.FindState → List (Bytes × Bytes) → Bytes → Bytes) :=
    none
  expand : Given → State → QueueData → Invocation → Find.FindState → List (Bytes × Bytes) → Bytes → Option Bytes :=
    fun g st _ inv target formats text =>
      if formats.isEmpty || !(text.contains 35) ||
          (formats.map Prod.fst == [bytes "command"] &&
            (String.fromUTF8? ⟨text.toArray⟩).any (fun s => !(s.contains "command"))) then
        g.expand st inv target text
      else none
  cwd : State → Option Nat → Option Bytes := fun st client => do
    let c ← client.bind (st.clients[·]?)
    let s ← c.session.bind (sessionById st)
    some s.cwd
  shellSignal : Bytes → Option (Nat × List Bytes) := fun _ => none
  chooseJob : List Nat → Option Nat := fun
    | [id] => some id
    | _ => none
  time : Nat → Nat := fun _ => 0
  fuel : Nat := 1000
  sourceTree : Option SourceTree := none
  eventFilter : Option (State → QueueData → Option Nat → Hooks.Fields → Bytes → Option Bytes) := none

def bytesLE : Bytes → Bytes → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: rest, b :: next => if a == b then bytesLE rest next else a < b

def get [BEq α] (entries : List (α × β)) (key : α) : Option β :=
  (entries.find? (·.1 == key)).map Prod.snd

def put [BEq α] : List (α × β) → α → β → List (α × β)
  | [], key, value => [(key, value)]
  | (old, previous) :: rest, key, value =>
    if old == key then (key, value) :: rest
    else (old, previous) :: put rest key value

def items (q : QueueData) (key : Option Nat) : List Item :=
  (get q.queues key).getD []

def setItems (q : QueueData) (key : Option Nat) (list : List Item) : QueueData :=
  { q with queues := put q.queues key list }

def contextAt (q : QueueData) (id : Nat) : Context := (get q.contexts id).getD {}

def freshContext (q : QueueData) (ctx : Context) : QueueData × Nat :=
  ({ q with nextId := q.nextId + 1, contexts := put q.contexts q.nextId ctx }, q.nextId)

def mkItems (q : QueueData) (client : Option Nat) (ctx : Nat) (bodies : List Body) :
    QueueData × List Item :=
  ({ q with nextId := q.nextId + bodies.length },
    bodies.zipIdx q.nextId |>.map fun (body, id) => ⟨id, body, ctx, client, .fresh⟩)

def commandBodies : List Command → List Body
  | [] => [.callback .noop]
  | cmds => cmds.map .command

def append (q : QueueData) (key : Option Nat) (ctx : Nat) (bodies : List Body) : QueueData :=
  let (q, newItems) := mkItems q key ctx bodies
  setItems q key (items q key ++ newItems)

def insertAfter (q : QueueData) (anchor : Nat) (client : Option Nat) (ctx : Nat)
    (bodies : List Body) : QueueData × Nat :=
  match q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none => (q, anchor)
  | some (key, list) =>
    let (q, newItems) := mkItems q client ctx bodies
    let (before, after) := list.span (·.id != anchor)
    (setItems q key (before ++ after.take 1 ++ newItems ++ after.drop 1),
      (newItems.getLast?).map (·.id) |>.getD anchor)

def changePhase (q : QueueData) (id : Nat) (phase : Phase) : QueueData :=
  { q with queues := q.queues.map fun (key, list) =>
      (key, list.map fun item => if item.id == id then { item with phase } else item) }

def continueItems (q : QueueData) (ids : List Nat) : QueueData :=
  { (ids.foldl (fun q id => changePhase q id .continued) q) with
    wakeOrder := q.wakeOrder ++ ids }

def prune (group : Nat) (items : List Item) : List Item :=
  if group == 0 then items else items.filter (·.group != group)

def clientAt (st : State) (client : Option Nat) : Option Client :=
  client.bind (st.clients[·]?)

def emit (q : QueueData) (client : Option Nat) (stream : Stream) (line : Bytes) : QueueData :=
  { q with output := q.output ++ [⟨client, stream, line⟩] }

def controlLine (q : QueueData) (client : Option Nat) (line : Bytes) : QueueData :=
  let q := emit q client .control line
  match client with
  | some id => if q.capture then { q with notices := q.notices ++ [(id, line)] } else q
  | none => q

def setRetval (q : QueueData) (client : Nat) (code : Nat) : QueueData :=
  { q with retval := put q.retval client code }

def printStream (st : State) (c : Client) : Option Stream :=
  if c.control then some .control
  else match c.session with
    | none => some .stdout
    | some id => do
      let session ← sessionById st id
      let link ← linkAt session session.current
      let window ← windowById st link.window
      return .pane window.focus.active

def reply (q : QueueData) (client : Option Nat) (line : Except (Option Bytes) Bytes) :
    QueueData :=
  if !q.capture then q else
    let data := { q with replies := q.replies ++ [(client, line)] }
    match client with
    | some id =>
      let bytes := match line with
        | .ok line => some line
        | .error message => message
      if client == q.caller then data else
        { data with notices := data.notices ++ bytes.toList.map (id, ·) }
    | none => data

def print (st : State) (q : QueueData) (client : Option Nat) (line : Bytes) : QueueData :=
  let q := reply q client (.ok line)
  match (clientAt st client).bind (printStream st) with
  | none => q
  | some stream => emit q client stream line

def capitalize : Bytes → Bytes
  | [] => []
  | x :: xs => (if 97 ≤ x && x ≤ 122 then x - 32 else x) :: xs

def error (st : State) (q : QueueData) (client : Option Nat) (cmd : Option Command)
    (message : Bytes) : QueueData :=
  let q := reply q client (.error (some message))
  match client, clientAt st client with
  | some id, some c =>
    if c.control || c.session.isNone then
      emit (setRetval q id 1) client (if c.control then .control else .stderr) message
    else emit q client .status (capitalize message)
  | _, _ =>
    let location :=  (cmd.bind (fun cmd => cmd.file.map fun file =>
      file ++ bytes s!":{cmd.line}: ")).getD []
    let cause := location ++ message
    if q.cfgFinished then emit q none .server (bytes "message: " ++ cause)
    else { q with causes := q.causes ++ [cause] }

def guard (p : Params) (st : State) (q : QueueData) (client : Option Nat)
    (kind : String) (control : Bool) : QueueData :=
  match client with
  | some id =>
    if (clientAt st client).any (·.control) then
      let line := bytes s!"%{kind} {p.time q.number} {q.number} {if control then 1 else 0}"
      let data := emit q client .control line
      if q.capture then { data with notices := data.notices ++ [(id, line)] } else data
    else q
  | none => q

def validCurrent (srv : Find.Server) (current : Find.FindState) : Find.FindState :=
  if Find.validState srv current then current else {}

def saveContextTarget (st : State) (target : Find.FindState) : Option Sessions.SavedTarget :=
  (Sessions.saveTarget st target).filter fun saved => Sessions.liveTarget st saved == some target

def resolvedCurrent (st : State) (ctx : Context) : Find.FindState :=
  match ctx.savedTarget with
  | some saved => (Sessions.liveTarget st saved).getD {}
  | none => ctx.current

def currentOf (srv : Find.Server) (st : State) (ctx : Context) : Find.FindState :=
  validCurrent srv (resolvedCurrent st ctx)

def commandFormats (q : QueueData) (item : Item) (name : Bytes) : List (Bytes × Bytes) :=
  (bytes "command", name) :: (contextAt q item.context).formats

def expand (p : Params) (st : State) (q : QueueData) (prep : Prepared) (text : Bytes)
    (extras : List (Bytes × Bytes) := []) : Except Bytes Bytes :=
  let ctx := contextAt q prep.parent.context
  let formats := commandFormats q prep.parent prep.command.name ++ extras
  match p.expand p.given st q { client := prep.targetClient, current := resolvedCurrent st ctx } prep.target formats text with
  | some expanded => .ok (Parse.Lex.cString expanded)
  | none => .error (bytes "format expansion unavailable")

def parseInto (p : Params) (ctx : Parse.Ctx) (q : QueueData) (verbose : Bool) (text : Bytes) :
    QueueData × Except Bytes (List Command) × List Bytes :=
  let parsed := parseText ctx q.env q.nextGroup verbose text p.build
  ({ q with env := parsed.env, nextGroup := parsed.nextGroup }, parsed.result, parsed.verboseLines)

end Tmuxspec.Server.Queue
