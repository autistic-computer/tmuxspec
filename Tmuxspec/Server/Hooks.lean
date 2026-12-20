import Tmuxspec.Server.Events
import Tmuxspec.Options.Commands

namespace Tmuxspec.Server.Hooks

open Parse (bytes)

abbrev Fields := List (Bytes × Bytes)

structure Payload where
  name : Bytes
  target : Find.FindState := {}
  fields : Fields := []
  snapshot : Option State := none

def field (key : String) (value : Bytes) : Fields := [(bytes key, value)]

def object (tag : String) (id : Nat) : Bytes := bytes (tag ++ toString id)

def sessionFields (st : State) (key : String) (id : Nat) : Fields :=
  field key (object "$" id) ++ (sessionById st id).toList.flatMap (field (key ++ "_name") ∘ Session.name)

def windowFields (st : State) (key : String) (id : Nat) : Fields :=
  field key (object "@" id) ++ (windowById st id).toList.flatMap (field (key ++ "_name") ∘ Window.name)

def paneFields (id : Nat) : Fields := field "pane" (object "%" id)

def indexFields (key : String) (index : Nat) : Fields := field key (object "" index)

def targetFields (st : State) (target : Find.FindState) : Fields :=
  target.session.toList.flatMap (sessionFields st "session") ++
    target.window.toList.flatMap (windowFields st "window") ++
    ((target.link.map (·.index)).or
      (if target.index < 0 then none else some target.index.toNat)).toList.flatMap
        (indexFields "window_index") ++
    target.pane.toList.flatMap paneFields

def clientFields (st : State) (client : Option Nat) : Fields :=
  (client.bind (st.clients[·]?)).toList.flatMap (field "client" ∘ Client.name)

def formats (payload : Payload) : Fields :=
  field "hook" payload.name ++ field "hook_event" payload.name ++
    payload.fields.map (fun (key, value) => (bytes "hook_" ++ key, value))

def forSession (g : Given) (st : State) (name : Bytes) (sid : Nat) : Payload :=
  ⟨name, (Find.Resolution.fromSession (toFind g st) sid).getD {},
    sessionFields st "session" sid, some st⟩

def forWindow (g : Given) (st : State) (name : Bytes) (wid : Nat) : Payload :=
  ⟨name, (Find.Resolution.fromWindow (toFind g st) wid {}).getD {},
    windowFields st "window" wid, some st⟩

def forPane (g : Given) (st : State) (name : Bytes) (wid pid : Nat) : Payload :=
  ⟨name, (Find.Resolution.fromPane (toFind g st) pid {}).getD {},
    windowFields st "window" wid ++ paneFields pid, some st⟩

def forLink (st : State) (name : Bytes) (sid : Nat) (link : Winlink) : Payload :=
  ⟨name, ((sessionById st sid).map fun s => Sessions.fromLink st s link).getD {},
    sessionFields st "session" sid ++ windowFields st "window" link.window ++
      indexFields "window_index" link.index, some st⟩

def sizeFields (oldSize newSize : Nat × Nat) : Fields :=
  indexFields "width" newSize.1 ++ indexFields "height" newSize.2 ++
    indexFields "old_width" oldSize.1 ++ indexFields "old_height" oldSize.2

def forClient (g : Given) (st : State) (name : Bytes) (client : Nat) : Payload :=
  let target := (Find.fromClient (toFind g st) (some client) {}).getD {}
  ⟨name, target, clientFields st (some client) ++ targetFields st target, some st⟩

def onClientSession (g : Given) (st : State) (client : Nat) (old : Option Nat) : Payload :=
  let payload := forClient g st (bytes "client-session-changed") client
  let fields := payload.fields ++
    payload.target.session.toList.flatMap (sessionFields st "new_session") ++
    old.toList.flatMap (sessionFields st "old_session")
  { payload with fields }

inductive Exit where
  | code (status : Nat)
  | signal (name : Bytes)
deriving DecidableEq, Repr

def paneExit (g : Given) (st : State) (pane : Nat) (result : Exit) (retained : Bool) :
    Option Payload := do
  let (window, _) ← paneById st pane
  let name := if retained then "pane-died" else "pane-exited"
  let payload := forPane g st (bytes name) window.id pane
  let outcome := match result with
    | .code status => indexFields "exit_status" status ++
        field "exit_success" (if status == 0 then bytes "1" else bytes "0")
    | .signal signal => field "exit_signal" signal ++ field "exit_success" (bytes "0")
  some { payload with fields := payload.fields ++ outcome }

def clientResize (g : Given) (st : State) (client : Nat) (oldSize newSize : Nat × Nat) : Payload :=
  let payload := forClient g st (bytes "client-resized") client
  { payload with fields := payload.fields ++ sizeFields oldSize newSize }

def clientEvents (g : Given) (before after : State) (name : Bytes) (events : List Bytes)
    (issuer : Option Nat) : List Payload :=
  let live := after.clients.zipIdx.filterMap fun (client, idx) => do
    let (old, previous) ← before.clients.zipIdx.find? (fun (c, _) => c.name == client.name)
    let _ ← client.session
    some (old, previous, client, idx)
  let removed := before.clients.zipIdx.filter (fun (old, _) =>
    !after.clients.any (fun c => c.name == old.name))
  let same := name == bytes "attach-session" || name == bytes "switch-client"
  events.eraseDups.flatMap fun event =>
    if event == bytes "client-session-changed" then
      live.filterMap fun (old, prev, client, idx) =>
        if old.session != client.session || (same && issuer == some prev) then
          some (onClientSession g after idx old.session) else none
    else if event == bytes "client-attached" then
      live.filterMap fun (old, _, _, idx) =>
        if old.session.isNone then some (forClient g after event idx) else none
    else if event == bytes "client-detached" || event == bytes "client-closed" then
      removed.map fun (_, idx) => forClient g before event idx
    else []

def occurrence (g : Given) (st : State) (event : Events.Event) : Option Payload := do
  let name := Events.eventName event
  let window := forWindow g st name
  let pane := forPane g st name
  let session := forSession g st name
  match event with
  | .sessionCreated s | .sessionClosed s => some (session s)
  | .sessionAddedToGroup s group size | .sessionRemovedFromGroup s group size =>
    let p := session s
    some { p with fields := p.fields ++ field "group" group ++ indexFields "group_size" size }
  | .sessionRenamed s old new =>
    let p := session s
    some { p with fields := p.fields ++ field "old_name" old ++ field "new_name" new }
  | .windowCreated w | .windowClosed w | .windowLayoutChanged w ..
  | .windowZoomed w | .windowUnzoomed w => some (window w)
  | .windowRenamed w old new =>
    let p := window w
    some { p with fields := p.fields ++ field "old_name" old ++ field "new_name" new }
  | .windowPaneChanged w p old =>
    let data := pane w p
    let fields := data.fields ++ field "new_pane" (object "%" p) ++
      old.toList.flatMap (field "old_pane" ∘ object "%")
    some { data with fields }
  | .windowLinked s l | .windowUnlinked s l => some (forLink st name s l)
  | .sessionWindowChanged s l old =>
    let p := forLink st name s l
    let fields := p.fields ++ windowFields st "new_window" l.window ++
      indexFields "new_window_index" l.index ++ old.toList.flatMap (fun link =>
        windowFields st "old_window" link.window ++ indexFields "old_window_index" link.index)
    some { p with fields }
  | .windowResized w old size =>
    let p := window w
    some { p with fields := p.fields ++ sizeFields old size }
  | .paneResized w p old size =>
    let p := pane w p
    some { p with fields := p.fields ++ sizeFields old size }
  | .paneTitleChanged w p title =>
    let data := pane w p
    some { data with fields := data.fields ++ field "new_title" title }
  | .markedPaneChanged w p old new =>
    let p := pane w p
    let fields := p.fields ++ old.toList.flatMap (field "old_pane" ∘ object "%") ++
      new.toList.flatMap (field "new_pane" ∘ object "%") ++
      field "marked" (if new.isSome then bytes "1" else bytes "0")
    some { p with fields }
  | .paneMoved p old new oldIndex newIndex =>
    let data := pane new p
    let fields := data.fields ++ windowFields st "old_window" old ++
      windowFields st "new_window" new ++ oldIndex.toList.flatMap (indexFields "old_window_index") ++
      newIndex.toList.flatMap (fun index =>
        indexFields "window_index" index ++ indexFields "new_window_index" index)
    some { data with fields }
  | .paneCreated target command cwd empty respawn =>
    let link := target.link.bind fun ref => (sessionById st ref.session).bind (linkAt · ref.index)
    let fields := match target.session, link with
      | some sid, some l => (forLink st name sid l).fields
      | _, _ => targetFields st target
    some ⟨name, target, fields ++ (if link.isSome then target.pane.toList.flatMap paneFields else []) ++
      (if command.isEmpty then [] else field "pane_command" command) ++
      (if cwd.isEmpty then [] else field "pane_current_path" cwd) ++
      field "created_empty" (if empty then bytes "1" else bytes "0") ++
      field "created_respawn" (if respawn then bytes "1" else bytes "0"), some st⟩
  | .clientSessionChanged c _ old => some (onClientSession g st c old)
  | .clientDetached client =>
    let index := (st.clients.zipIdx.find? (fun (c, _) => c.name == client)).map Prod.snd
    let target := (index.bind fun c => Find.fromClient (toFind g st) (some c) {}).getD {}
    some ⟨name, target, field "client" client ++ targetFields st target, some st⟩
  | .pasteBufferChanged buffer | .pasteBufferDeleted buffer =>
    some { name, fields := field "paste_buffer" buffer, snapshot := some st }
  | .paneModeChanged id =>
    let pid ← Find.Resolution.idFromText 37 id
    let (window, _) ← paneById st pid
    some (pane window.id pid)
  | .afterCommand .. | .commandError .. => none

def observed (g : Given) (before snapshot : State) (event : Events.Event) : Option Payload := do
  let p ← occurrence g snapshot event
  let missingSessionName := fun sid =>
    if (sessionById snapshot sid).isSome then [] else
      (sessionById before sid).toList.flatMap (field "session_name" ∘ Session.name)
  let missingWindowName := fun wid =>
    if (windowById snapshot wid).isSome then [] else
      (windowById before wid).toList.flatMap (field "window_name" ∘ Window.name)
  let missing := match event with
    | .sessionClosed sid | .sessionRemovedFromGroup sid _ _ => missingSessionName sid
    | .windowClosed wid => missingWindowName wid
    | .windowUnlinked sid link => missingSessionName sid ++ missingWindowName link.window
    | _ => []
  some { p with fields := p.fields ++ missing }

def recover (g : Given) (st : State) (target : Find.FindState) : Find.FindState :=
  let srv := toFind g st
  let held := target.link.bind fun ref => do
    let s ← sessionById st ref.session
    let l ← linkAt s ref.index
    if some l.window == target.window then some (Sessions.fromLink st s l) else none
  ([some target, held.map (fun l => { l with pane := target.pane }),
    target.pane.bind (fun pane => Find.Resolution.fromPane srv pane {}), held,
    (do
      let s ← target.session.bind (Find.Resolution.sessionById srv)
      let w ← target.window
      Find.Resolution.fromSessionWindow srv s w),
    target.session.bind (Find.Resolution.fromSession srv)].findSome? fun candidate =>
      candidate.filter (Find.validState srv)).orElse (fun _ => Find.Resolution.fromNothing srv {}) |>.getD {}

def registered (catalog : Options.Catalog) (st : State) (name : Bytes) : Bool :=
  (Options.options_search catalog name).any (·.isHook) ||
    Options.Command.isEvent st.options name

structure Count where
  fires : Nat := 0
  last : Nat := 0
deriving Inhabited

inductive Subject where
  | session
  | pane (id : Nat)
  | allPanes
  | window (id : Nat)
  | allWindows
deriving DecidableEq, Repr, Inhabited

def Subject.text : Subject → Bytes
  | .session => []
  | .pane id => object "%" id
  | .allPanes => bytes "%*"
  | .window id => object "@" id
  | .allWindows => bytes "@*"

structure Subscription where
  name : Bytes
  subject : Subject
  template : Bytes
deriving DecidableEq, Repr, Inhabited

def decimalPrefix (text : Bytes) : Option Nat :=
  let text := text.dropWhile (fun b => b == 32 || (9 ≤ b && b ≤ 13))
  let negative := text.head? == some 45
  let signed := negative || text.head? == some 43
  let digits := (if signed then text.drop 1 else text)
    |>.takeWhile (fun b => 48 ≤ b && b ≤ 57)
  let n := digits.foldl (fun n b => 10 * n + b.toNat - 48) 0
  if digits.isEmpty || (negative && n != 0) || n > 2147483647 then none else some n

def parseSubject : Bytes → Option Subject
  | [] => some .session
  | [37, 42] => some .allPanes
  | [64, 42] => some .allWindows
  | 37 :: rest => (decimalPrefix rest).map .pane
  | 64 :: rest => (decimalPrefix rest).map .window
  | _ => none

def parseSubscription (raw : Bytes) : Option Subscription := do
  let (name, tail) := raw.span (· != 58)
  let 58 :: tail := tail | none
  let (target, tail) := tail.span (· != 58)
  let 58 :: template := tail | none
  let subject ← parseSubject target
  some ⟨name, subject, template⟩

structure Monitor where
  owner : Options.Node
  spec : Subscription
  target : Find.FindState
  session : Option Nat
  truthOnly : Bool := false
  previous : List (Find.FindState × Bytes) := []
  count : Count := {}
  due : Nat := 0

def monitorTargets (st : State) (monitor : Monitor) : List Find.FindState :=
  let sessions := match monitor.session with
    | none => st.sessions.take 1
    | some id => (sessionById st id).toList
  let links := sessions.flatMap fun s => s.links.map (s, ·)
  match monitor.spec.subject with
  | .session =>
    ((sessions.find? (fun s => some s.id == monitor.session)).or sessions.head?).toList.map
      (Sessions.fromCurrent st)
  | .pane _ | .allPanes =>
    links.flatMap fun (s, link) =>
      ((windowById st link.window).map (·.panes)).getD [] |>.filterMap fun p =>
        if !p.dead && (match monitor.spec.subject with | .pane id => id == p.id | _ => true) then
          some { Sessions.fromLink st s link with pane := some p.id }
        else none
  | .window _ | .allWindows =>
    links.filterMap fun (s, link) =>
      if (match monitor.spec.subject with | .window id => id == link.window | _ => true) then
        some (Sessions.fromLink st s link)
      else none

def monitorChange (truthOnly : Bool) (old : Option Bytes) (value : Bytes) : Bool :=
  old.any (· != value) && (!truthOnly || (!value.isEmpty && value != bytes "0"))

end Tmuxspec.Server.Hooks
