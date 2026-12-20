import Tmuxspec.Server.ExecStores

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open Sessions (entryName flag has)

abbrev KeyStoreWellFormed (_ : Keys.Store) : Prop := True

def isKeys (name : Bytes) : Bool :=
  (["bind-key", "unbind-key", "list-keys"].map bytes).contains name || Keys.isSend name

def isKeyReadOnly (name : Bytes) : Bool :=
  name == bytes "list-keys"

def clientKeyTables (full : Full) (state : State) : Keys.Store :=
  state.clients.foldl (fun store c =>
    let old := (full.state.clients.find? (·.name == c.name)).map Client.keyTable
    if old == some c.keyTable then store
    else (Keys.key_bindings_get_table store c.keyTable true).1) full.keys

def keyRootPinned (st : State) (inv : Invocation) : Bool :=
  inv.client.isNone || st.clients.any (·.keyTable == Keys.rootTable)

def keyStoreFor (full : Full) (inv : Invocation) : Keys.Store :=
  if keyRootPinned full.state inv then Keys.withCommandClient full.keys
  else { full.keys with clientAtRoot := false }

def keyOption (params : Params) (full : Full) (node : Options.Node)
    (name : String) (fallback : Keys.Key) : Keys.Key :=
  ((Options.options_get_number params.catalog full.state.options node (bytes name)).toOption.map
    (fun n => UInt64.ofNat n.toNat)).getD fallback

def keyTargetClient (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Option Nat :=
  Clients.currentClient (given params full) full.state inv
    (if entryName cmd == bytes "send-keys" then flag cmd 'c' else none)

def keyContext (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd)
    (paneTarget : Find.FindState) : Keys.Context :=
  let g := given params full
  let tc := keyTargetClient params full inv cmd
  let client := tc.bind (full.state.clients[·]?)
  let send := Keys.isSend (entryName cmd)
  let target := if send then paneTarget else
    (Find.fromClient (toFind g full.state) tc {}).getD {}
  let formatInv := commandInvocation (if send then inv else { inv with client := tc }) (entryName cmd)
  let expansion := fun fmt locals =>
    expandScoped (formatContext params full.environment) full.state formatInv target
      (params.formatLocals ++ locals) fmt
  let node := paneTarget.session.elim Options.Node.globalSession Options.Node.session
  { parser := { parserContext full with
      home := inv.callerHome
      expand := fun fmt => (expansion fmt []).getD [] }
    env := Env.toParseEnv full.environment.global
    expand := expansion
    control := client.all Client.control
    readOnly := client.any (fun c => Clients.clientHas c "read-only")
    eventKey := params.keyEvent inv
    attachedClient := client.any (·.session.isSome)
    paneHasMode := paneTarget.pane.any params.paneHasMode
    globalPrefix := keyOption params full .globalSession "prefix" Keys.prefixKey
    prefixValue := keyOption params full node "prefix" Keys.prefixKey
    prefix2 := keyOption params full node "prefix2" Keys.noneKey }

def fixedKeyBytes (base : Nat) : Option Bytes :=
  let fkeys := ["OP", "OQ", "OR", "OS", "[15~", "[17~", "[18~", "[19~",
    "[20~", "[21~", "[23~", "[24~", "[2~", "[3~", "[1~", "[4~", "[6~", "[5~"]
  if base < Options.KeyCode.f1 then none
  else fkeys[base - Options.KeyCode.f1]?.map (fun text => 27 :: bytes text)

def modifiedKeyBytes (base modifier : Nat) : Option Bytes := do
  let keys := [("1", "P"), ("1", "Q"), ("1", "R"), ("1", "S"), ("15", "~"), ("17", "~"),
    ("18", "~"), ("19", "~"), ("20", "~"), ("21", "~"), ("23", "~"), ("24", "~"),
    ("2", "~"), ("3", "~"), ("1", "H"), ("1", "F"), ("6", "~"), ("5", "~"),
    ("", ""), ("1", "A"), ("1", "B"), ("1", "D"), ("1", "C")]
  if base < Options.KeyCode.f1 then return ← none
  let (number, suffix) ← keys[base - Options.KeyCode.f1]?
  if number.isEmpty then return ← none
  return [27, 91] ++ bytes number ++ [59, UInt8.ofNat (49 + modifier)] ++ bytes suffix

def controlByte (base : Nat) : Option UInt8 :=
  let names := (bytes "1!9(0)=+;:'\",<.>/-8? 2").map UInt8.toNat
  let values : Bytes := bytes "119900=+;;'',,.." ++ [31, 31, 127, 127, 0, 0, 0]
  if [0, 9, 10, 13].contains base then some (UInt8.ofNat base)
  else match names.idxOf? base with
    | some i => values[i]?
    | none =>
      if 51 ≤ base && base ≤ 55 then some (UInt8.ofNat (base - 24))
      else if 64 ≤ base && base ≤ 126 then some (UInt8.ofNat (base &&& 31))
      else none

def keyBytes (backspace : Keys.Key) (extended : Bool) (key : Keys.Key) : Option Bytes := do
  let code := key.toNat
  let base := code &&& Options.KeyCode.maskKey
  let ctrl := code &&& Options.KeyCode.ctrl != 0
  let alt := code &&& Options.KeyCode.metaBit != 0
  let shift := code &&& Options.KeyCode.shift != 0
  let escape : Bytes := if alt then [27] else []
  if code &&& Options.KeyCode.literal != 0 then return [UInt8.ofNat code]
  if base == Options.KeyCode.none || base &&& Options.KeyCode.maskType == Options.KeyCode.user then
    return []
  if base == Options.KeyCode.bspace then
    if ctrl || alt || shift then return ← none
    let value := backspace.toNat
    let modifiers := value &&& Options.KeyCode.maskModifiers
    if modifiers == 0 then
      let byte := UInt8.ofNat value
      return if byte == 255 then [] else [byte]
    if modifiers == Options.KeyCode.ctrl then
      let ascii := value &&& Options.KeyCode.maskKey
      if ascii == 63 then return [127]
      else if 64 ≤ ascii && ascii ≤ 95 then return [UInt8.ofNat (ascii - 64)]
      else if 97 ≤ ascii && ascii ≤ 122 then return [UInt8.ofNat (ascii - 96)]
    return []
  if base < 128 then
    if extended && (ctrl || alt || shift) then return ← none
    if ctrl then
      return escape ++ (controlByte base).toList
    return escape ++ [UInt8.ofNat base]
  if Options.KeyConversion.isUnicodeKey base then
    if extended && (ctrl || alt || shift) then return ← none
    return escape ++ (← Options.KeyConversion.unicodeKeyBytes base)
  if base &&& Options.KeyCode.maskType == Options.KeyCode.none &&
      (base < Options.KeyCode.f1 || base ≥ Options.KeyCode.reportDarkTheme) &&
      base != Options.KeyCode.pasteStart && base != Options.KeyCode.pasteEnd then
    return []
  if base == Options.KeyCode.up - 1 && !extended then return [27, 91, 90]
  if alt && code &&& Options.KeyCode.impliedMeta == 0 then
    if ctrl || shift then return ← none
    return escape ++ (← fixedKeyBytes base)
  if ctrl || alt || shift then
    modifiedKeyBytes base ((if shift then 1 else 0) + (if alt then 2 else 0) + (if ctrl then 4 else 0))
  else fixedKeyBytes base

def keyInputBytes (backspace : Keys.Key) (extended : Bool) : Keys.PaneInput → Except Diagnostic Bytes
  | .text text => .ok text
  | .key key => (keyBytes backspace extended key).elim
      (.error (unsupported "pane key encoding or mode")) .ok

def keySyncPanes (params : Params) (full : Full) (window : Window) (pane : Pane) : List Pane :=
  let g := given params full
  let sync := fun id => Sessions.optionNumber g full.state (.pane id) "synchronize-panes" != 0
  if !sync pane.id then []
  else window.panes.filter fun other =>
    other.id != pane.id && !other.dead && other.pid != 0 && !other.inputOff &&
      !params.paneHasMode other.id &&
      (window.zoom.isNone || window.floating.elim (other.id == window.focus.active) (fun layout =>
        ((Formats.floatingWindowRoot window layout true).lookup other.id).isSome)) &&
      sync other.id

def keyPaneWrites (params : Params) (full : Full) (target : Find.FindState)
    (output : Keys.Output) : Except Diagnostic (List (Nat × Bytes)) := do
  if output.resetInput then throw (unsupported "pane input reset")
  if output.paneBatch.items.isEmpty then return []
  let some (window, pane) := target.pane.bind (paneById full.state)
    | throw (unsupported "resolved key pane")
  if pane.dead || pane.pid == 0 || pane.inputOff then return []
  let g := given params full
  let backspace := keyOption params full .server "backspace" 127
  let extended := Sessions.optionNumber g full.state .server "extended-keys" != 0
  let chunks ← output.paneBatch.items.mapM (keyInputBytes backspace extended)
  let once := chunks.flatten
  if once.isEmpty then return []
  let repetitions := output.paneBatch.repetitions
  if repetitions > 1 && repetitions * once.length > 1048576 then
    throw (unsupported "pane key write size")
  let repeated := fun data => if repetitions == 1 then data else (List.replicate repetitions data).flatten
  let peers := keySyncPanes params full window pane
  if peers.isEmpty then return [(pane.id, repeated once)]
  let copied := ((output.paneBatch.items.zip chunks).filterMap fun (input, chunk) =>
    match input with
    | .text _ => some chunk
    | .key key => if Keys.acceptsStandardKey key then some chunk else none).flatten
  return (pane.id, repeated once) ::
    (if copied.isEmpty then [] else peers.map (·.id, repeated copied))

def boundEnvironment (full : Full) (env : Parse.Env) : Env.Store :=
  if env.vars == (Env.toParseEnv full.environment.global).vars then full.environment
  else { full.environment with global := Env.environ_copy (Env.fromParseEnv env) full.environment.global }

def resetKeyClients (params : Params) (full : Full) (removed : Bytes) : Clients.Change full.state :=
  let st := full.state
  let g := given params full
  let reset := fun c : Client =>
    if c.keyTable != removed then c
    else
      let table := (c.session.bind (sessionById st)).elim Keys.rootTable (Clients.defaultKeyTable g st)
      { c with keyTable := table }
  have session (c : Client) : (reset c).session = c.session := by simp [reset]; split <;> rfl
  have last (c : Client) : (reset c).lastSession = c.lastSession := by simp [reset]; split <;> rfl
  Clients.putClients st (st.clients.map reset) (by
    intro wf c hc k h
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hc
    exact wf.clientSessions old mem k ((session old).symm.trans h)) (by
    intro _ wf c hc k h
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp hc
    exact wf.lastSessions old mem k ((last old).symm.trans h))

def finishKeys (params : Params) (full : Full) (cmd : Parse.Cmd) (reply : Keys.Reply) : Full :=
  let name := entryName cmd
  if name == bytes "bind-key" then
    { full with keys := { reply.store with clientAtRoot := false }, environment := boundEnvironment full reply.env }
  else if name == bytes "unbind-key" then
    let keys := { reply.store with clientAtRoot := false }
    if has cmd 'a' && reply.result.isOk then
      let table := (flag cmd 'T').getD (if has cmd 'n' then Keys.rootTable else bytes "prefix")
      let state := (resetKeyClients params full table).state
      let keys := clientKeyTables { full with keys } state
      { full with keys, state }
    else { full with keys }
  else full

def prepareKeys (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    Except Diagnostic Find.FindState :=
  if Keys.isSend (entryName cmd) then target params full inv cmd .pane
  else .ok {}

def runKeys (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Outcome :=
  match prepareKeys params full inv cmd with
  | .error issue => diagnose full issue
  | .ok target =>
    match Keys.run (keyStoreFor full inv) (keyContext params full inv cmd target) cmd with
    | none => beyond "key command"
    | some reply =>
      let next := finishKeys params full cmd reply
      match reply.result with
      | .error (.outside reason) => familyOutside reason
      | .error (.error message) => report next message
      | .ok output =>
        if !output.status.isEmpty then beyond "key listing status line"
        else if Keys.isSend (entryName cmd) then
          match keyPaneWrites params full target output with
          | .error issue => diagnose full issue
          | .ok sent => complete next output.lines none [] sent
        else complete next output.lines none

end Tmuxspec.Server.Exec
