import Tmuxspec.Parse.Parser
import Tmuxspec.Options.Key
import Tmuxspec.Options.KeyNames
import Tmuxspec.Server.DefaultBindings

namespace Tmuxspec.Server.Keys

open Tmuxspec.Parse
open Tmuxspec.Options (keyFromString keyToString keyNames)

abbrev Key := UInt64

def keyMask : Key := 0x00ffffffffffff
def modifierMask : Key := 0x00ff0000000000

def normalize (key : Key) : Key := key &&& keyMask

abbrev Entries (α β : Type) := List (α × β)

def lookup [BEq α] (key : α) (entries : Entries α β) : Option β :=
  (entries.find? (fun entry => entry.1 == key)).map Prod.snd

def erase [BEq α] (key : α) (entries : Entries α β) : Entries α β :=
  entries.filter (fun entry => entry.1 != key)

def put [BEq α] [Ord α] (key : α) (value : β) : Entries α β → Entries α β
  | [] => [(key, value)]
  | entry :: rest =>
    if entry.1 == key || compare key entry.1 == .lt then
      (key, value) :: erase key (entry :: rest)
    else entry :: put key value rest

structure Binding where
  commands : List Cmd
  note : Option Bytes
  repeats : Bool

structure KeyTable where
  active : Entries Key Binding := []
  defaults : Entries Key Binding := []

structure Store where
  tables : Entries Bytes KeyTable := []
  clientAtRoot : Bool := false

def rootTable : Bytes := bytes "root"

def key_bindings_get_table (store : Store) (name : Bytes)
    (create : Bool := false) : Store × Option KeyTable :=
  match lookup name store.tables with
  | some current => (store, some current)
  | none =>
    if create then ({ store with tables := put name {} store.tables }, some {})
    else (store, none)

def withCommandClient (store : Store) : Store :=
  { (key_bindings_get_table store rootTable true).1 with clientAtRoot := true }

def findBinding (store : Store) (name : Bytes) (key : Key) : Option Binding := do
  let current ← lookup name store.tables
  lookup key current.active

def updateBinding (current : KeyTable) (key : Key) (binding : Binding) : KeyTable :=
  { current with active := put key binding current.active }

def editBinding (note : Option Bytes) (repeats : Bool) (binding : Binding) : Binding :=
  { binding with note := note.orElse (fun _ => binding.note), repeats := repeats || binding.repeats }

def key_bindings_add (store : Store) (name : Bytes) (key : Key)
    (note : Option Bytes) (repeats : Bool) (commands : Option (List Cmd)) : Store :=
  let key := normalize key
  let current := (lookup name store.tables).getD {}
  let next := match commands with
    | some commands => updateBinding current key ⟨commands, note, repeats⟩
    | none =>
      match lookup key current.active with
      | none => current
      | some binding => updateBinding current key (editBinding note repeats binding)
  { store with tables := put name next store.tables }

def unlinkTable (store : Store) (name : Bytes) : Store :=
  { tables := erase name store.tables, clientAtRoot := store.clientAtRoot && name != rootTable }

def key_bindings_remove_table (store : Store) (name : Bytes) : Store :=
  if store.clientAtRoot && name == rootTable && (lookup name store.tables).isSome then
    { store with tables := put name {} (erase name store.tables) }
  else unlinkTable store name

def key_bindings_remove (store : Store) (name : Bytes) (key : Key) : Store :=
  let key := normalize key
  match lookup name store.tables with
  | none => store
  | some current =>
    if (lookup key current.active).isNone then store
    else
      let active := erase key current.active
      if active.isEmpty && current.defaults.isEmpty then unlinkTable store name
      else { store with tables := put name { current with active } store.tables }

def key_bindings_reset (store : Store) (name : Bytes) (key : Key) : Store :=
  let normalized := normalize key
  match lookup name store.tables with
  | none => store
  | some current =>
    if (lookup normalized current.active).isNone then store
    else
      match lookup normalized current.defaults with
      | none => key_bindings_remove store name key
      | some binding =>
        { store with tables := put name (updateBinding current normalized binding) store.tables }

def key_bindings_reset_table (store : Store) (name : Bytes) : Store :=
  match lookup name store.tables with
  | none => store
  | some current =>
    if current.defaults.isEmpty then key_bindings_remove_table store name
    else
      let active := current.active.filterMap fun (key, _) =>
        (lookup key current.defaults).map (key, ·)
      { store with tables := put name { current with active } store.tables }

inductive Failure where
  | error (message : Option Bytes)
  | outside (reason : Bytes)

inductive PaneInput where
  | key (code : Key)
  | text (value : Bytes)
deriving DecidableEq, Repr

structure PaneBatch where
  items : List PaneInput := []
  repetitions : Nat := 1

structure ClientBatch where
  keys : List Key
  repetitions : Nat := 1

structure Output where
  lines : List Bytes := []
  status : List Bytes := []
  paneBatch : PaneBatch := {}
  resetInput : Bool := false
  clientBatch : Option ClientBatch := none

structure Reply where
  store : Store
  result : Except Failure Output
  env : Env

abbrev Variables := List (Bytes × Bytes)
abbrev Expand := Bytes → Variables → Option Bytes

def defaultParseContext : Ctx :=
  { aliases := [
      (bytes "split-pane", bytes "split-window"), (bytes "splitp", bytes "split-window"),
      (bytes "server-info", bytes "show-messages -JT"), (bytes "info", bytes "show-messages -JT"),
      (bytes "choose-window", bytes "choose-tree -w"), (bytes "choose-session", bytes "choose-tree -s")] }

def displayWidth (text : Bytes) : Option Nat :=
  let asciiPrint := fun n => decide (32 ≤ n ∧ n < 127)
  if text.all (· < 128) then some (text.countP (asciiPrint ∘ UInt8.toNat))
  else
    (String.fromUTF8? ⟨text.toArray⟩).map fun decoded =>
      decoded.toList.foldl (fun width ch =>
        width + if ch.toNat < 128 then (if asciiPrint ch.toNat then 1 else 0)
          else Format.referenceWidth ch.toNat) 0

def expandVariables (vars : Variables) : Nat → Bytes → Option Bytes
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, 35 :: 35 :: rest => (expandVariables vars fuel rest).map (35 :: ·)
  | fuel + 1, 35 :: 123 :: rest => do
    let name := rest.takeWhile (· != 125)
    match rest.drop name.length with
    | 125 :: tail => return (← lookup name vars) ++ (← expandVariables vars fuel tail)
    | _ => none
  | _, 35 :: _ => none
  | fuel + 1, byte :: rest => (expandVariables vars fuel rest).map (byte :: ·)

def defaultExpand : Expand := fun format vars => expandVariables vars format.length format

def prefixKey : Key := UInt64.ofNat (Options.KeyCode.ctrl ||| 98)
def noneKey : Key := UInt64.ofNat Options.KeyCode.none

def acceptsStandardKey (key : Key) : Bool :=
  let base := key &&& UInt64.ofNat Options.KeyCode.maskKey
  let base := if base == UInt64.ofNat Options.KeyCode.bspace then 127 else base
  (key &&& UInt64.ofNat Options.KeyCode.ctrl) == 0 || 127 < base ||
    ([0, 9, 10, 13] : List Key).contains base ||
    (bytes "1!9(0)=+;:'\",<.>/-8? 2").any (fun byte => base == UInt64.ofNat byte.toNat) ||
    (51 ≤ base && base ≤ 55) || (64 ≤ base && base ≤ 126)

structure Context where
  parser : Ctx := defaultParseContext
  env : Env := Env.empty
  expand : Expand := defaultExpand
  width : Bytes → Option Nat := displayWidth
  sortTie : Bytes → Bytes → Ordering := fun _ _ => .eq
  globalPrefix : Key := prefixKey
  prefixValue : Key := prefixKey
  prefix2 : Key := noneKey
  control : Bool := true
  readOnly : Bool := false
  eventKey : Key := noneKey
  accepts : Key → Bool := acceptsStandardKey
  attachedClient : Bool := true
  paneHasMode : Bool := false

def flagCount (flags : Args.Flags) (flag : Char) : Nat :=
  ((lookup (Args.ascii flag) flags).map FlagUse.count).getD 0

def present (flags : Args.Flags) (flag : Char) : Bool :=
  flagCount flags flag != 0

def flagValue (flags : Args.Flags) (flag : Char) : Option Bytes := do
  let flag ← lookup (Args.ascii flag) flags
  flag.values.getLast?.map Lex.cString

def valueText : Value → Bytes
  | .text value => Lex.cString value
  | .block commands => printList table commands

def targetTable (flags : Args.Flags) : Bytes :=
  (flagValue flags 'T').getD (if present flags 'n' then rootTable else bytes "prefix")

def failure (text : Bytes) : Failure := .error (some text)

def outside (reason : String) : Failure := .outside (bytes reason)

def noTable (name : Bytes) : Failure := failure (bytes "table " ++ name ++ bytes " doesn't exist")

def unknownKey (spelling : Bytes) : Failure := failure (bytes "unknown key: " ++ spelling)

def parseKey (bad : Bytes → Failure) (spelling : Bytes) : Except Failure Key :=
  match keyFromString keyNames spelling with
  | .key code => .ok (UInt64.ofNat code)
  | .unknown => .error (bad spelling)
  | .outside => .error (outside "key")

def bindableKey (spelling : Bytes) : Except Failure Key := do
  let key ← parseKey unknownKey spelling
  if key == noneKey then .error (unknownKey spelling) else .ok key

def splitValues (reversed : List Value) : List Value → List (List Value)
  | [] => if reversed.isEmpty then [] else [reversed.reverse]
  | .block commands :: rest => splitValues (.block commands :: reversed) rest
  | .text word :: rest =>
    let (ends, text) := Build.argumentEnd word
    let reversed := match text with
      | none => reversed
      | some text => .text text :: reversed
    if ends then reversed.reverse :: splitValues [] rest
    else splitValues reversed rest

def parseTypedCommand (ctx : Ctx) (env : Env) (args : List Value) :
    Build.Result (List Cmd × Env) := do
  let buildOne := fun env values =>
    (parseCmd table 0 0 values).mapError (fun message => (Build.atLine ctx 0 message, env))
  match args with
  | .text name :: suffix =>
    if let some alias := if ctx.flags.noAlias then none else Build.aliasFor ctx name then
      let parsed := parseText ctx env alias
      if let some problem := parsed.error then throw (problem, parsed.env)
      let raw := parsed.commands
      let prior := build (buildOps ctx) { ctx with flags.noAlias := true } parsed.env 0
        (raw.take (raw.length - 1))
      let commands ← prior.result.mapError (fun problem => (problem, prior.env))
      match raw.getLast? with
      | none => return (commands, prior.env)
      | some (line, last) =>
        let (values, cursor) ← Build.arguments (buildOps ctx) ctx true ⟨prior.env, line, 1⟩ last
        return (commands.map (Build.setGroup 0) ++ [← buildOne cursor.env (values ++ suffix)],
          cursor.env)
    else
      return ([← buildOne env args], env)
  | _ => return ([], env)

def parseTypedCommands (ctx : Ctx) (env : Env) : List (List Value) → Build.Result (List Cmd × Env)
  | [] => .ok ([], env)
  | first :: rest => do
    let (commands, env) ← parseTypedCommand ctx env first
    let (remaining, env) ← parseTypedCommands ctx env rest
    return (commands ++ remaining, env)

abbrev ParseBody := Ctx → Env → Bytes → Outcome

def bindingCommands (ctx : Context) (args : List Value) (parseBody : ParseBody := parseString) :
    Except ParseError (Option (List Cmd)) × Env :=
  match args with
  | [] => (.ok none, ctx.env)
  | [.block commands] => (.ok (some commands), ctx.env)
  | [.text text] =>
    let parsed := parseBody ctx.parser ctx.env text
    (parsed.result.map some, parsed.env)
  | _ =>
    match parseTypedCommands (argumentsCtx ctx.parser) ctx.env (splitValues [] args) with
    | .ok (commands, env) => (.ok (some commands), env)
    | .error (problem, env) => (.error problem, env)

def bindKey (store : Store) (ctx : Context) (flags : Args.Flags) (args : List Value)
    (parseBody : ParseBody := parseString) : Reply :=
  match args with
  | [] => ⟨store, .error (failure (bytes "missing key")), ctx.env⟩
  | first :: rest =>
    match bindableKey (valueText first) with
    | .error reason => ⟨store, .error reason, ctx.env⟩
    | .ok key =>
      let (commands, env) := bindingCommands ctx rest parseBody
      match commands with
      | .error error => ⟨store, .error (failure error.message), env⟩
      | .ok commands =>
        let next := key_bindings_add store (targetTable flags) key
          (flagValue flags 'N') (present flags 'r') commands
        ⟨next, .ok {}, env⟩

def unbindTable (store : Store) (name : Bytes) (args : List Value) : Except Failure Store :=
  if !args.isEmpty then .error (failure (bytes "key given with -a"))
  else if (lookup name store.tables).isNone then .error (noTable name)
  else .ok (key_bindings_remove_table store name)

def unbindOne (store : Store) (name : Bytes) (explicit : Bool)
    (args : List Value) : Except Failure Store := do
  let some first := args.head? | throw (failure (bytes "missing key"))
  let key ← bindableKey (valueText first)
  if explicit && (lookup name store.tables).isNone then throw (noTable name)
  return key_bindings_remove store name key

def unbindKey (store : Store) (ctx : Context) (flags : Args.Flags) (args : List Value) : Reply :=
  let name := targetTable flags
  let result := if present flags 'a' then unbindTable store name args
    else unbindOne store name (present flags 'T') args
  match result with
  | .ok next => ⟨next, .ok {}, ctx.env⟩
  | .error (.error message) =>
    ⟨store, .error (.error (if present flags 'q' then none else message)), ctx.env⟩
  | .error (.outside reason) => ⟨store, .error (.outside reason), ctx.env⟩

inductive SortOrder where
  | enumeration
  | reverseEnumeration
  | key
  | modifier
  | table
  | other

def parseSort (text : Option Bytes) : Except Failure SortOrder :=
  match text with
  | none => .ok .enumeration
  | some text =>
    let name := text.map Tmuxspec.Options.KeyConversion.asciiLower
    if name == bytes "order" then .ok .reverseEnumeration
    else if name == bytes "index" || name == bytes "key" then .ok .key
    else if name == bytes "modifier" then .ok .modifier
    else if name == bytes "name" || name == bytes "title" then .ok .table
    else if ["activity", "creation", "size", "z"].any (fun value => name == bytes value) then .ok .other
    else .error (failure (bytes "invalid sort order"))

structure Row where
  tableName : Bytes
  key : Key
  binding : Binding

def tableRows (name : Bytes) (current : KeyTable) : List Row :=
  current.active.map fun (key, binding) => ⟨name, key, binding⟩

def compareRows (order : SortOrder) (left right : Row) : Ordering :=
  let byTable := fun _ : Unit =>
    compare (left.tableName.map Tmuxspec.Options.KeyConversion.asciiLower)
      (right.tableName.map Tmuxspec.Options.KeyConversion.asciiLower)
  let byKey := fun _ : Unit => compare left.key right.key
  let primary := match order with
    | .key => byKey ()
    | .modifier => compare (left.key &&& modifierMask) (right.key &&& modifierMask)
    | .table | .enumeration | .reverseEnumeration | .other => .eq
  (primary.then (byTable ())).then (byKey ())

def sortRows (ctx : Context) (order : SortOrder) (reverse : Bool) (rows : List Row) : List Row :=
  match order with
  | .enumeration => rows
  | .reverseEnumeration => if reverse then rows.reverse else rows
  | .key | .modifier | .table | .other =>
    let precedes := fun a b =>
      match compareRows order a b with
      | .eq => ctx.sortTie a.tableName b.tableName != .gt
      | .lt => !reverse
      | .gt => reverse
    match rows with
    | [] | [_] => rows
    | [first, second] => if precedes first second then rows else [second, first]
    | _ => rows.mergeSort precedes

def selectRows (store : Store) (tableName : Option Bytes) (only : Option Key)
    (notes : Bool) (sort : List Row → List Row) : Except Failure (List Row) := do
  if let some name := tableName then
    let some current := lookup name store.tables | throw (noTable name)
    match only with
    | none => return sort (tableRows name current)
    | some key => return (lookup key current.active).toList.map (Row.mk name key)
  else if notes then
    let some prefixValue := lookup (bytes "prefix") store.tables | throw (outside "missing notes table")
    let some root := lookup rootTable store.tables | throw (outside "missing notes table")
    return sort (tableRows (bytes "prefix") prefixValue) ++ sort (tableRows rootTable root)
  else
    return sort (store.tables.flatMap fun (name, current) => tableRows name current)

structure ListRequest where
  key : Option (Bytes × Key) := none
  tableName : Option Bytes := none
  notes : Nat := 0
  all : Bool := false
  single : Bool := false
  order : SortOrder := .enumeration
  reverse : Bool := false
  format : Option Bytes := none
  prefixValue : Option Bytes := none

def filterRows (request : ListRequest) (rows : List Row) : List Row :=
  rows.filter fun row =>
    (request.key.all (fun (_, key) => key == row.key)) &&
    (request.notes == 0 || request.all || row.binding.note.isSome)

def keyText (key : Key) : Except Failure Bytes :=
  match keyToString keyNames key.toNat with
  | .text text => .ok text
  | .outside => .error (outside "key rendering")

def getWidth (ctx : Context) (text : Bytes) : Except Failure Nat :=
  match ctx.width text with
  | some width => .ok width
  | none => .error (outside "display width")

def pad (ctx : Context) (width : Nat) (text : Bytes) : Except Failure Bytes := do
  return text ++ List.replicate (width - (← getWidth ctx text)) 32

structure Listing where
  notes : Nat
  hasRepeat : Bool
  keyWidth : Nat
  tableWidth : Nat
  prefixValue : Bytes

def bitText (value : Bool) : Bytes := if value then [49] else [48]

def rowVariables (listing : Listing) (row : Row) (key : Bytes) : Variables :=
  [(bytes "notes_only", bytes (toString listing.notes)),
   (bytes "key_has_repeat", bitText listing.hasRepeat),
   (bytes "key_string_width", bytes (toString listing.keyWidth)),
   (bytes "key_table_width", bytes (toString listing.tableWidth)),
   (bytes "key_repeat", bitText row.binding.repeats),
   (bytes "key_note", row.binding.note.getD []),
   (bytes "key_prefix", listing.prefixValue),
   (bytes "key_table", row.tableName),
   (bytes "key_string", key),
   (bytes "key_command", printEscaped table row.binding.commands)]

def defaultRow (ctx : Context) (listing : Listing) (row : Row) (key : Bytes) :
    Except Failure Bytes := do
  let command := printEscaped table row.binding.commands
  if listing.notes != 0 then
    let note := row.binding.note.getD []
    let description := if note.isEmpty || note == [48] then command else note
    return listing.prefixValue ++ [32] ++ (← pad ctx listing.keyWidth key) ++ [32] ++ description
  else
    let repeats := if listing.hasRepeat then
      if row.binding.repeats then bytes "-r" else [32, 32]
      else []
    let name ← pad ctx listing.tableWidth row.tableName
    let key ← pad ctx listing.keyWidth (escape key)
    return bytes "bind-key " ++ repeats ++ bytes " -T " ++ name ++ [32] ++ key ++ [32] ++ command

def listingPrefix (ctx : Context) (request : ListRequest) : Except Failure Bytes :=
  match request.prefixValue with
  | some text => .ok text
  | none => if ctx.globalPrefix == noneKey then .ok [] else keyText ctx.globalPrefix

def maximumWidth (ctx : Context) (values : List Bytes) : Except Failure Nat :=
  values.foldlM (fun width value => (getWidth ctx value).map (max width)) 0

def renderRows (ctx : Context) (request : ListRequest) (rows : List Row) :
    Except Failure Output := do
  let prefixValue ← listingPrefix ctx request
  let keys ← rows.mapM (fun row => keyText row.key)
  let keyWidth ← maximumWidth ctx keys
  let tableWidth ← maximumWidth ctx (rows.map Row.tableName)
  let listing := ⟨request.notes, rows.any (·.binding.repeats), keyWidth, tableWidth, prefixValue⟩
  let lines ← (rows.zip keys).mapM fun (row, key) =>
    match request.format with
    | none => defaultRow ctx listing row key
    | some format =>
      match ctx.expand format (rowVariables listing row key) with
      | some line => .ok (Lex.cString line)
      | none => .error (outside "format")
  if request.single && !ctx.control then return { status := lines }
  else return { lines := lines.filter (!·.isEmpty) }

def listRows (store : Store) (ctx : Context) (request : ListRequest) : Except Failure Output := do
  let rows ← selectRows store request.tableName (request.key.map Prod.snd)
    (request.notes != 0) (sortRows ctx request.order request.reverse)
  let rows := filterRows request rows
  if let some (spelling, _) := request.key then
    if rows.isEmpty then throw (unknownKey spelling)
  renderRows ctx request (if request.single then rows.take 1 else rows)

def readListRequest (flags : Args.Flags) (args : List Value) : Except Failure ListRequest := do
  let key ← args.head?.mapM fun value => do
    let spelling := valueText value
    let key ← parseKey (fun text => failure (bytes "invalid key: " ++ text)) spelling
    return (spelling, normalize key)
  let order ← parseSort (flagValue flags 'O')
  return {
    key
    order
    tableName := flagValue flags 'T'
    notes := flagCount flags 'N'
    all := present flags 'a'
    single := present flags '1'
    reverse := present flags 'r'
    format := flagValue flags 'F'
    prefixValue := flagValue flags 'P'
  }

def listKeys (store : Store) (ctx : Context) (flags : Args.Flags) (args : List Value) : Reply :=
  ⟨store, (readListRequest flags args).bind (listRows store ctx), ctx.env⟩

def signedDigits (value : Bytes) : Bool × Bytes :=
  match value.dropWhile (fun byte => byte == 32 || (9 ≤ byte && byte ≤ 13)) with
  | 45 :: rest => (true, rest)
  | 43 :: rest => (false, rest)
  | rest => (false, rest)

def hexLiteral (value : Bytes) : Option Key := do
  let (negative, digits) := signedDigits value
  let digits := match digits with
    | 48 :: 120 :: rest | 48 :: 88 :: rest => rest
    | _ => digits
  if digits.isEmpty then none else do
    let magnitude ← digits.foldlM (fun n digit => do
      let next ← Lex.hex digit
      let value := n * 16 + next
      if value < 256 then some value else none) 0
    if negative && magnitude != 0 then none
    else some (UInt64.ofNat (Options.KeyCode.literal ||| magnitude))

def mouseKey (key : Key) : Bool :=
  let kind := key &&& UInt64.ofNat Options.KeyCode.maskType
  (key &&& UInt64.ofNat Options.KeyCode.maskKey) == UInt64.ofNat Options.KeyCode.mouse ||
    (0x0300000000 ≤ kind && kind ≤ 0x0c00000000)

def Output.pane (output : Output) : List PaneInput :=
  let batch := output.paneBatch
  if batch.items.isEmpty then [] else (List.replicate batch.repetitions batch.items).flatten

def literalUnits : Nat → Bytes → List PaneInput → List PaneInput
  | 0, _, acc | _, [], acc => acc.reverse
  | fuel + 1, a :: rest, acc =>
    let (unit, remaining) :=
      match rest with
      | b :: c :: d :: tail =>
        if utf8Four a b c d then ([a, b, c, d], tail)
        else if utf8Three a b c then ([a, b, c], d :: tail)
        else if utf8Two a b then ([a, b], c :: d :: tail)
        else ([a], rest)
      | [b, c] =>
        if utf8Three a b c then ([a, b, c], [])
        else if utf8Two a b then ([a, b], [c])
        else ([a], rest)
      | [b] => if utf8Two a b then ([a, b], []) else ([a], rest)
      | [] => ([a], [])
    literalUnits fuel remaining (.text unit :: acc)

def literalText (text : Bytes) : List PaneInput :=
  literalUnits text.length text []

def namedInput (ctx : Context) (text : Bytes) : Except Failure (List PaneInput) :=
  match keyFromString keyNames text with
  | .outside => .error (outside "key")
  | .unknown => .ok (literalText text)
  | .key code =>
    let key := UInt64.ofNat code
    if key == noneKey || mouseKey key then .ok (literalText text)
    else .ok (.key key :: if ctx.accepts key then [] else literalText text)

def maxRepeat : Nat := 4294967295

def readRepeat (text : Bytes) : Except Failure Nat := do
  let (negative, digits) := signedDigits text
  let invalid := failure (bytes "repeat count invalid")
  if digits.isEmpty then throw invalid
  let count ← digits.foldlM (fun n digit =>
    if Lex.digit digit then .ok (min (maxRepeat + 1) (n * 10 + (digit.toNat - 48)))
    else .error invalid) 0
  if negative || count == 0 then throw (failure (bytes "repeat count too small"))
  if maxRepeat < count then throw (failure (bytes "repeat count too large"))
  return count

def sendCount (ctx : Context) (flags : Args.Flags) : Except Failure Nat := do
  if !present flags 'N' then return 1
  let some count := flagValue flags 'N' | throw (failure (bytes "repeat count missing"))
  let some expanded := ctx.expand count [] | throw (outside "repeat count format")
  readRepeat (Lex.cString expanded)

def sendArgument (ctx : Context) (flags : Args.Flags) (value : Value) :
    Except Failure (List PaneInput) :=
  let text := valueText value
  if present flags 'H' then .ok ((hexLiteral text).toList.map PaneInput.key)
  else if present flags 'l' then .ok (literalText text)
  else namedInput ctx text

def clientLiteralKey : PaneInput → Except Failure (Option Key)
  | .key key => .ok (some key)
  | .text [byte] => .ok (if byte < 128 then some (UInt64.ofNat byte.toNat) else none)
  | .text text =>
    match Options.KeyConversion.utf8Codepoint text with
    | none => .ok none
    | some code =>
      if text.length > 3 then .error (outside "key")
      else .ok (some (UInt64.ofNat (Options.KeyConversion.packUtf8Key text
        (Format.referenceWidth code))))

def clientArgument (flags : Args.Flags) (value : Value) : Except Failure (List Key) := do
  let text := valueText value
  if present flags 'H' then return (hexLiteral text).toList
  if !present flags 'l' then
    match keyFromString keyNames text with
    | .outside => throw (outside "key")
    | .key code => if UInt64.ofNat code != noneKey then return [UInt64.ofNat code]
    | .unknown => pure ()
  return (← (literalText text).mapM clientLiteralKey).filterMap id

inductive ClientKeyAction where
  | enterPrefix
  | binding (commands : List Cmd)
  | forward
  | discard

def clientBinding (store : Store) (table : Bytes) (key : Key) : Option Binding :=
  (findBinding store table key).orElse
    (fun _ => findBinding store table (UInt64.ofNat Options.KeyCode.any))

def dispatchClientKey (store : Store) (table root : Bytes) (key primary secondary : Key)
    (prefixTimeout repeatTime : Int) : Except Failure ClientKeyAction := do
  if mouseKey key then throw (outside "client key mouse event")
  let key := normalize key
  let prefixTable := bytes "prefix"
  let isPrefix := key == normalize primary || key == normalize secondary
  if isPrefix && table != prefixTable then return .enterPrefix
  if table == prefixTable && prefixTimeout > 0 then throw (outside "client key prefix-timeout")
  let binding := clientBinding store table key
  if binding.isNone && table != root then
    if isPrefix && root != prefixTable then return .enterPrefix
    if root == prefixTable && prefixTimeout > 0 then throw (outside "client key prefix-timeout")
  let binding := binding.orElse (fun _ => if table == root then none else clientBinding store root key)
  if let some binding := binding then
    if binding.repeats && repeatTime != 0 then throw (outside "client key repeat-time")
    return .binding binding.commands
  return if table == root then .forward else .discard

def directKey (key : Key) : List PaneInput :=
  if mouseKey key then [] else [.key key]

def send (ctx : Context) (flags : Args.Flags) (args : List Value) : Except Failure Output := do
  let modeCommand := present flags 'X'
  if ctx.readOnly && !modeCommand then throw (failure (bytes "client is read-only"))
  let count ← sendCount ctx flags
  if modeCommand then
    if ctx.paneHasMode then throw (outside "mode command")
    else throw (failure (bytes "not in a mode"))
  if present flags 'M' then throw (outside "mouse event")
  let resetInput := present flags 'R'
  if present flags 'K' && (args.isEmpty && !present flags 'N' && !resetInput || !args.isEmpty) then
    if !ctx.attachedClient then return { resetInput }
    let keys ← if args.isEmpty then pure [ctx.eventKey] else
      (args.mapM (clientArgument flags)).map List.flatten
    return { clientBatch := some ⟨keys, count⟩, resetInput }
  if ctx.paneHasMode then throw (outside "pane input mode")
  if args.isEmpty then
    let pane := if present flags 'N' || resetInput then [] else directKey ctx.eventKey
    return { paneBatch := { items := pane }, resetInput }
  let once := (← args.mapM (sendArgument ctx flags)).flatten
  return { paneBatch := { items := once, repetitions := count }, resetInput }

def sendKeys (store : Store) (ctx : Context) (flags : Args.Flags) (args : List Value) : Reply :=
  ⟨store, send ctx flags args, ctx.env⟩

def sendPrefix (store : Store) (ctx : Context) (flags : Args.Flags) : Reply :=
  let output := if ctx.readOnly then .error (failure (bytes "client is read-only"))
    else if ctx.paneHasMode then .error (outside "pane input mode")
    else .ok { paneBatch := { items := directKey (if present flags '2' then ctx.prefix2 else ctx.prefixValue) } }
  ⟨store, output, ctx.env⟩

def entryName (index : Nat) : Bytes := ((table[index]?).map Entry.name).getD []

def run (store : Store) (ctx : Context) : Cmd → Option Reply
  | .mk index _ _ flags args =>
    let name := entryName index
    if name == bytes "bind-key" then some (bindKey store ctx flags args)
    else if name == bytes "unbind-key" then some (unbindKey store ctx flags args)
    else if name == bytes "list-keys" then some (listKeys store ctx flags args)
    else if name == bytes "send-keys" then some (sendKeys store ctx flags args)
    else if name == bytes "send-prefix" then some (sendPrefix store ctx flags)
    else none

structure CommandReply where
  store : Store
  env : Env
  lines : List Bytes := []
  batches : Option (List PaneBatch) := none
  error : Option Failure := none

def isSend (name : Bytes) : Bool := name == bytes "send-keys" || name == bytes "send-prefix"

def runCommands (ctx : Context) (state : CommandReply) : List Cmd → CommandReply
  | [] => state
  | command@(.mk index _ _ flags _) :: rest =>
    let name := entryName index
    let sending := isSend name
    if sending && (present flags 'c' || present flags 't') then
      { state with error := some (outside "send target") }
    else
      match run state.store { ctx with env := state.env } command with
      | none => { state with error := some (outside "command") }
      | some reply =>
        let next := { state with store := reply.store, env := reply.env }
        match reply.result with
        | .error reason =>
          let batches := if sending then some (state.batches.getD []) else state.batches
          { next with batches, error := some reason }
        | .ok output =>
          if output.clientBatch.isSome then
            { next with batches := some (state.batches.getD []), error := some (outside "client key queue") }
          else
            let batches :=
              if sending then some (state.batches.getD [] ++ [output.paneBatch]) else state.batches
            runCommands ctx { next with lines := next.lines ++ output.lines, batches } rest

def runArguments (store : Store) (ctx : Context) (argv : List Bytes) : CommandReply :=
  let parsed := parseArguments ctx.parser ctx.env argv
  let state : CommandReply := { store := withCommandClient store, env := parsed.env }
  match parsed.result with
  | .error problem =>
    let reason := if problem.message.take 17 == bytes "unknown command: " then outside "command"
      else failure problem.message
    { state with error := some reason }
  | .ok commands => runCommands ctx state commands

def installParsedDefault (store : Store) (text : Bytes) (parsed : Outcome)
    (parseBody : ParseBody := parseString) : Except Failure Store := do
  let ctx : Context := {}
  match parsed.result with
  | .ok [.mk index _ _ flags args] =>
    if entryName index != bytes "bind-key" || args.length < 2 then
      throw (failure (bytes "bad default key: " ++ text))
    let reply := bindKey store { ctx with env := parsed.env } flags args parseBody
    match reply.result with
    | .ok _ => return reply.store
    | .error reason => throw reason
  | .error problem => throw (failure problem.message)
  | .ok _ => throw (failure (bytes "bad default key: " ++ text))

def installDefault (store : Store) (text : Bytes) : Except Failure Store :=
  let ctx : Context := {}
  installParsedDefault store text (parseString ctx.parser ctx.env text)

def snapshot (store : Store) : Store :=
  { store with tables :=
      store.tables.map fun (name, current) => (name, { current with defaults := current.active }) }

def initial : Except Failure Store :=
  (defaultBindings.foldlM installDefault {}).map (withCommandClient ∘ snapshot)

end Tmuxspec.Server.Keys
