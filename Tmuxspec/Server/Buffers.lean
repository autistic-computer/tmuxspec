import Tmuxspec.Parse.Parser

namespace Tmuxspec.Server.Buffers

open Tmuxspec.Parse (Bytes bytes)

inductive BufferKind where
  | automatic
  | named
deriving DecidableEq, Repr

structure Buffer where
  name : Bytes
  data : Bytes
  kind : BufferKind
  created : Nat
  order : UInt32
deriving DecidableEq, Repr

def Buffer.isAutomatic (buffer : Buffer) : Bool :=
  buffer.kind == .automatic

structure Store where
  records : List Buffer := []
  nextIndex : UInt32 := 0
  nextOrder : UInt32 := 0
deriving DecidableEq, Repr, Inhabited

def Store.namesDistinct (store : Store) : Prop :=
  (store.records.map Buffer.name).Nodup

def Store.liveOrdersDistinct (store : Store) : Prop :=
  (store.records.map Buffer.order).Nodup

def mergeWithin (before : Buffer → Buffer → Bool) : Nat → List Buffer → List Buffer → List Buffer
  | _, [], right => right
  | _, left, [] => left
  | 0, left, right => left ++ right
  | fuel + 1, a :: left, b :: right =>
    if before a b then a :: mergeWithin before fuel left (b :: right)
    else b :: mergeWithin before fuel (a :: left) right

def mergeBuffers (before : Buffer → Buffer → Bool) (left right : List Buffer) : List Buffer :=
  mergeWithin before (left.length + right.length) left right

def mergePass (before : Buffer → Buffer → Bool) : List (List Buffer) → List (List Buffer)
  | left :: right :: rest => mergeBuffers before left right :: mergePass before rest
  | runs => runs

def mergeRuns (before : Buffer → Buffer → Bool) : Nat → List (List Buffer) → List Buffer
  | _, [] => []
  | _, [run] => run
  | 0, runs => runs.flatten
  | fuel + 1, runs => mergeRuns before fuel (mergePass before runs)

def orderBuffers (records : List Buffer) (before : Buffer → Buffer → Bool) : List Buffer :=
  mergeRuns before records.length (records.map (fun buffer => [buffer]))

def Store.byName (store : Store) : List Buffer :=
  orderBuffers store.records (fun a b => compare a.name b.name != .gt)

def paste_walk (store : Store) : List Buffer :=
  orderBuffers store.records (fun a b => a.order ≥ b.order)

def Store.automaticCount (store : Store) : Nat :=
  (store.records.filter Buffer.isAutomatic).length

def paste_get_top (store : Store) : Option Buffer :=
  (paste_walk store).find? Buffer.isAutomatic

def paste_get_name (store : Store) (name : Bytes) : Option Buffer :=
  let name := Tmuxspec.Parse.Lex.cString name
  if name.isEmpty then none else store.records.find? (fun buffer => buffer.name == name)

inductive Event where
  | deleted (name : Bytes)
  | changed (name : Bytes)
deriving DecidableEq, Repr

inductive Fault where
  | automaticNamesExhausted
  | liveOrderCollision
  | showWithoutClient
  | controlCharacterWidthUnavailable
deriving DecidableEq, Repr

inductive Failure where
  | error (message : Bytes)
  | fault (cause : Fault)
deriving DecidableEq, Repr

structure Mutation where
  store : Store
  events : List Event := []
deriving DecidableEq, Repr

def eraseName (store : Store) (name : Bytes) : Store :=
  { store with records := store.records.filter (fun buffer => buffer.name != name) }

def paste_free (store : Store) (buffer : Buffer) : Mutation :=
  ⟨eraseName store buffer.name, [.deleted buffer.name]⟩

structure BufferLimit where
  value : Nat
  positive : 0 < value

def defaultLimit : BufferLimit := ⟨50, by decide⟩

def prune (quota : Nat) : List Buffer → List Buffer × List Buffer
  | [] => ([], [])
  | buffer :: rest =>
    if buffer.isAutomatic then
      match quota with
      | 0 =>
        let (kept, evicted) := prune 0 rest
        (kept, buffer :: evicted)
      | remaining + 1 =>
        let (kept, evicted) := prune remaining rest
        (buffer :: kept, evicted)
    else
      let (kept, evicted) := prune quota rest
      (buffer :: kept, evicted)

def probeName (names : List Bytes) (namePrefix : Bytes) : Nat → UInt32 → Option (Bytes × UInt32)
  | 0, _ => none
  | fuel + 1, index =>
    let name := namePrefix ++ bytes (toString index.toNat)
    if name ∈ names then probeName names namePrefix fuel (index + 1)
    else some (name, index + 1)

def insertBuffer (store : Store) (buffer : Buffer) (events : List Event) :
    Except Failure Mutation :=
  if store.records.any (fun other => other.order == buffer.order) then
    .error (.fault .liveOrderCollision)
  else
    .ok ⟨{ store with records := buffer :: store.records, nextOrder := store.nextOrder + 1 },
      events ++ [.changed buffer.name]⟩

def paste_add (store : Store) (limit : BufferLimit) (now : Nat) (namePrefix : Option Bytes)
    (data : Bytes) : Except Failure Mutation := do
  if data.isEmpty then
    return ⟨store, []⟩
  let (kept, evicted) := prune (limit.value - 1) (paste_walk store)
  let namePrefix := Tmuxspec.Parse.Lex.cString (namePrefix.getD (bytes "buffer"))
  let some (name, nextIndex) :=
    probeName (kept.map Buffer.name) namePrefix (min (kept.length + 1) UInt32.size)
      store.nextIndex
    | .error (.fault .automaticNamesExhausted)
  insertBuffer { store with records := kept, nextIndex }
    ⟨name, data, .automatic, now, store.nextOrder⟩
    (evicted.reverse.map (fun buffer => .deleted buffer.name))

def graphic (byte : UInt8) : Bool :=
  0x20 ≤ byte && byte ≤ 0x7e

def scanUtf8 (encodeByte : UInt8 → Option UInt8 → α) (encodeChar : Bytes → α) :
    Bytes → List α
  | [] => []
  | a :: b :: c :: d :: rest =>
    if Tmuxspec.Parse.utf8Four a b c d then encodeChar [a, b, c, d] :: scanUtf8 encodeByte encodeChar rest
    else if Tmuxspec.Parse.utf8Three a b c then
      encodeChar [a, b, c] :: scanUtf8 encodeByte encodeChar (d :: rest)
    else if Tmuxspec.Parse.utf8Two a b then
      encodeChar [a, b] :: scanUtf8 encodeByte encodeChar (c :: d :: rest)
    else encodeByte a (some b) :: scanUtf8 encodeByte encodeChar (b :: c :: d :: rest)
  | [a, b, c] =>
    if Tmuxspec.Parse.utf8Three a b c then [encodeChar [a, b, c]]
    else if Tmuxspec.Parse.utf8Two a b then [encodeChar [a, b], encodeByte c none]
    else encodeByte a (some b) :: scanUtf8 encodeByte encodeChar [b, c]
  | [a, b] =>
    if Tmuxspec.Parse.utf8Two a b then [encodeChar [a, b]]
    else [encodeByte a (some b), encodeByte b none]
  | [a] => [encodeByte a none]

def scanVis (encode : UInt8 → Option UInt8 → Bytes) (data : Bytes) : Bytes :=
  (scanUtf8 encode id data).flatten

def sanitizeControl (widths : List (Bytes × UInt8)) (data : Bytes) : Option Bytes :=
  let encodeByte := fun (byte : UInt8) (_ : Option UInt8) =>
    some [if graphic byte then byte else 95]
  let encodeChar := fun unit =>
    (widths.lookup unit).map fun width => List.replicate width.toNat (95 : UInt8)
  ((scanUtf8 encodeByte encodeChar data).mapM id).map List.flatten

def validName : Bytes → Bool
  | [] => true
  | a :: b :: c :: d :: rest =>
    if Tmuxspec.Parse.utf8Four a b c d then validName rest
    else if Tmuxspec.Parse.utf8Three a b c then validName (d :: rest)
    else if Tmuxspec.Parse.utf8Two a b then validName (c :: d :: rest)
    else graphic a && validName (b :: c :: d :: rest)
  | [a, b, c] =>
    Tmuxspec.Parse.utf8Three a b c ||
      (Tmuxspec.Parse.utf8Two a b && graphic c) ||
      (graphic a && validName [b, c])
  | [a, b] => Tmuxspec.Parse.utf8Two a b || (graphic a && graphic b)
  | [a] => graphic a

def sampleByte (byte : UInt8) (next : Option UInt8) : Bytes :=
  if byte == 0 then
    if next.any (fun b => 0x30 ≤ b && b ≤ 0x37) then bytes "\\000" else bytes "\\0"
  else Tmuxspec.Parse.visByte .bare byte next

def sampleWidth : Nat := 200

def paste_make_sample (data : Bytes) : Bytes :=
  let sample := scanVis sampleByte (data.take sampleWidth)
  if sampleWidth < data.length || sampleWidth < sample.length then
    sample.take sampleWidth ++ bytes "..."
  else sample

def escapeName : Bytes → Bytes
  | [] => []
  | byte :: rest =>
    if byte == 92 then 92 :: 92 :: escapeName rest else byte :: escapeName rest

def cleanName (name : Bytes) : Except Failure Bytes :=
  if validName name then .ok (escapeName name)
  else .error (.error (bytes "invalid buffer name: " ++ name))

def setNamed (store : Store) (now : Nat) (name data : Bytes) : Except Failure Mutation :=
  let old := paste_get_name store name
  let erased := eraseName store name
  insertBuffer erased ⟨name, data, .named, now, store.nextOrder⟩
    (old.toList.map (fun buffer => .deleted buffer.name))

def paste_set (store : Store) (limit : BufferLimit) (now : Nat) (name : Option Bytes)
    (data : Bytes) : Except Failure Mutation := do
  if data.isEmpty then return ⟨store, []⟩
  match name.map Tmuxspec.Parse.Lex.cString with
  | none => paste_add store limit now none data
  | some raw =>
    if raw.isEmpty then .error (.error (bytes "empty buffer name"))
    else
      let cleaned ← cleanName raw
      setNamed store now cleaned data

def renameRecord (store : Store) (source : Buffer) (name : Bytes) : Mutation :=
  if name == source.name then ⟨store, []⟩
  else
    let destination := paste_get_name store name
    let remaining := eraseName (eraseName store name) source.name
    let renamed := { source with name, kind := .named }
    ⟨{ remaining with records := renamed :: remaining.records },
      destination.toList.map (fun buffer => .deleted buffer.name) ++
        [.deleted source.name, .changed name]⟩

def paste_rename (store : Store) (oldName newName : Option Bytes) : Except Failure Mutation := do
  let old := Tmuxspec.Parse.Lex.cString (oldName.getD [])
  let new := Tmuxspec.Parse.Lex.cString (newName.getD [])
  if old.isEmpty then .error (.error (bytes "no buffer"))
  else if new.isEmpty then .error (.error (bytes "new name is empty"))
  else
    let name ← cleanName new
    let some source := paste_get_name store old
      | .error (.error (bytes "no buffer " ++ old))
    return renameRecord store source name

def safeByte (byte : UInt8) (_ : Option UInt8) : Bytes :=
  if graphic byte || [7, 8, 9, 10, 13].contains byte then [byte]
  else
    let low := byte % 128
    if low == 32 then Tmuxspec.Parse.visByte .bare byte none
    else
      let metaMarker := if byte ≥ 128 then bytes "M" else []
      metaMarker ++
        if low == 127 then bytes "^?"
        else if low < 32 then 94 :: [low + 64]
        else 45 :: [low]

inductive PaneTarget where
  | live
  | exited
  | missing (error : Bytes)
deriving DecidableEq, Repr

structure PaneInputState where
  target : PaneTarget := .live
  inputOff : Bool := false
  bracketed : Bool := false
deriving DecidableEq, Repr

structure PasteOptions where
  raw : Bool := false
  bracketed : Bool := false
  separator : Bytes := [13]
deriving DecidableEq, Repr

def splitLines (data : Bytes) : List Bytes :=
  let (segments, current) := data.foldl (fun (segments, current) byte =>
    if byte == 10 then (current.reverse :: segments, []) else (segments, byte :: current))
    (([], []) : List Bytes × Bytes)
  (current.reverse :: segments).reverse

def pasteBytes (data : Bytes) (options : PasteOptions) (pane : PaneInputState) : Bytes :=
  if pane.inputOff then []
  else
    let encode := if options.raw then id else scanVis safeByte
    let payload := options.separator.intercalate ((splitLines data).map encode)
    if options.bracketed && pane.bracketed then
      27 :: bytes "[200~" ++ payload ++ (27 :: bytes "[201~")
    else payload

abbrev Format := List (Bytes × Bytes) → Bytes → Bytes

def bufferModeFormat : Bytes := bytes "#{t/p:buffer_created}: #{buffer_sample}"

def bufferVariables (buffer : Buffer) : List (Bytes × Bytes) :=
  [(bytes "buffer_name", buffer.name),
   (bytes "buffer_size", bytes (toString buffer.data.length)),
   (bytes "buffer_sample", paste_make_sample buffer.data),
   (bytes "buffer_full", Tmuxspec.Parse.Lex.cString buffer.data),
   (bytes "buffer_created", if buffer.created == 0 then [] else bytes (toString buffer.created)),
   (bytes "buffer_mode_format", bufferModeFormat)]

def defaultLine (buffer : Buffer) : Bytes :=
  buffer.name ++ bytes s!": {buffer.data.length} bytes: \"" ++
    paste_make_sample buffer.data ++ bytes "\""

inductive BufferSort where
  | order
  | creation
  | size
  | name
deriving DecidableEq, Repr

def lowerAscii (byte : UInt8) : UInt8 :=
  if 65 ≤ byte && byte ≤ 90 then byte + 32 else byte

def parseSort (value : Bytes) : Option BufferSort :=
  let name := value.map lowerAscii
  if name == bytes "order" then some .order
  else if name == bytes "creation" then some .creation
  else if name == bytes "size" then some .size
  else if (["activity", "index", "key", "modifier", "name", "title", "z"].map bytes).contains name then
    some .name
  else none

def compareBuffers (sort : BufferSort) (a b : Buffer) : Ordering :=
  let primary := match sort with
    | .creation => compare b.order a.order
    | .size => compare a.data.length b.data.length
    | .name | .order => .eq
  if primary == .eq then compare a.name b.name else primary

def sortedBuffers (store : Store) (sort : BufferSort) (reverse : Bool) : List Buffer :=
  let ordered := paste_walk store
  let sorted := if sort == .order then ordered else
    orderBuffers ordered (fun a b => compareBuffers sort a b != .gt)
  if reverse then sorted.reverse else sorted

structure FileError where
  reason : Bytes
  path : Bytes
deriving DecidableEq, Repr

def FileError.message (error : FileError) : Bytes :=
  error.reason ++ bytes ": " ++ error.path

structure FileWrite where
  path : Bytes
  append : Bool
  data : Bytes
deriving DecidableEq, Repr

inductive ShowSink where
  | raw
  | control
  | controlNonUtf8 (widths : List (Bytes × UInt8))
  | attached
  | missingClient
deriving DecidableEq, Repr

structure Context where
  limit : BufferLimit := defaultLimit
  now : Nat := 1
  pane : Option Bytes → PaneInputState := fun _ => {}
  showSink : ShowSink := .raw
  expand : Format := fun _ value => value
  expandPath : Bytes → Bytes := id
  allowStdio : Bool := true
  readFile : Bytes → Except FileError Bytes := fun _ => .ok []
  writeFile : FileWrite → Except FileError Unit := fun _ => .ok ()
  clipboardClient : Option Bytes → Option Bytes := fun _ => none

def Context.fileResult (context : Context) (path : Bytes)
    (perform : Unit → Except FileError α) : Except FileError α :=
  if path == bytes "-" && !context.allowStdio then .error ⟨bytes "Bad file descriptor", path⟩
  else perform ()

def Context.readResult (context : Context) (path : Bytes) : Except FileError Bytes :=
  context.fileResult path (fun _ => context.readFile path)

def Context.writeResult (context : Context) (write : FileWrite) : Except FileError Unit :=
  context.fileResult write.path (fun _ => context.writeFile write)

structure Reply where
  store : Store
  lines : List Bytes := []
  pane : Bytes := []
  error : Option Bytes := none
  fault : Option Fault := none
  events : List Event := []
  fileWrite : Option FileWrite := none
  clipboard : Option (Bytes × Bytes) := none
  view : List Bytes := []
  fileCompleted : Bool := false
deriving DecidableEq, Repr

def Reply.abortsGroup (reply : Reply) : Bool :=
  reply.error.isSome && !reply.fileCompleted

def failure (store : Store) (cause : Failure) : Reply :=
  match cause with
  | .error message => { store, error := some message }
  | .fault fault => { store, fault := some fault }

def finish (store : Store) (result : Except Failure Mutation) : Reply :=
  match result with
  | .ok mutation => { store := mutation.store, events := mutation.events }
  | .error cause => failure store cause

def selectBuffer (store : Store) (name : Option Bytes) : Option Buffer :=
  match name with
  | none => paste_get_top store
  | some name => paste_get_name store name

def requireBuffer (store : Store) (name : Option Bytes) (absent unknown : Bytes) :
    Except Failure Buffer :=
  match selectBuffer store name with
  | some buffer => .ok buffer
  | none => .error (.error (name.map (fun raw => unknown ++ Tmuxspec.Parse.Lex.cString raw) |>.getD absent))

def requireForChange (store : Store) (name : Option Bytes) : Except Failure Buffer :=
  requireBuffer store name (bytes "no buffer") (bytes "unknown buffer: ")

def requireForRead (store : Store) (name : Option Bytes) : Except Failure Buffer :=
  requireBuffer store name (bytes "no buffers") (bytes "no buffer ")

def delete_buffer (store : Store) (name : Option Bytes) : Reply :=
  finish store ((requireForChange store name).map (paste_free store))

def show_buffer (store : Store) (name : Option Bytes) (sink : ShowSink := .raw) : Reply :=
  match requireForRead store name with
  | .error cause => failure store cause
  | .ok buffer =>
    match sink with
    | .raw => { store, lines := [buffer.data] }
    | .control => { store, lines := [Tmuxspec.Parse.Lex.cString buffer.data] }
    | .controlNonUtf8 widths =>
      match sanitizeControl widths (Tmuxspec.Parse.Lex.cString buffer.data) with
      | some line => { store, lines := [line] }
      | none => failure store (.fault .controlCharacterWidthUnavailable)
    | .attached =>
      { store, view := if buffer.data.isEmpty then [] else
          (splitLines buffer.data).map Tmuxspec.Parse.Lex.cString }
    | .missingClient => failure store (.fault .showWithoutClient)

def save_buffer (store : Store) (name : Option Bytes) (path : Bytes) (append : Bool)
    (context : Context) : Reply :=
  match requireForRead store name with
  | .error cause => failure store cause
  | .ok buffer =>
    let write := ⟨context.expandPath path, append, buffer.data⟩
    match context.writeResult write with
    | .error error => { store, fileWrite := some write, error := some error.message, fileCompleted := true }
    | .ok () =>
      { store, fileWrite := some write, fileCompleted := true,
        lines := if write.path == bytes "-" then [write.data] else [] }

def writeBuffer (store : Store) (name : Option Bytes) (data : Bytes) (clipboard : Option Bytes)
    (context : Context) : Reply :=
  match paste_set store context.limit context.now name data with
  | .error cause => failure store cause
  | .ok mutation =>
    { store := mutation.store, events := mutation.events,
      clipboard := if data.isEmpty then none else clipboard.map (·, data) }

def load_buffer (store : Store) (name : Option Bytes) (path : Bytes) (clipboard : Option Bytes)
    (context : Context) : Reply :=
  let reply := match context.readResult (context.expandPath path) with
    | .error error => failure store (.error error.message)
    | .ok data => writeBuffer store name data clipboard context
  { reply with fileCompleted := true }

structure SetOptions where
  name : Option Bytes := none
  rename : Option Bytes := none
  data : Option Bytes := none
  append : Bool := false
  clipboard : Option Bytes := none

def set_buffer (store : Store) (options : SetOptions) (context : Context) : Reply :=
  let result := do
    let buffer ← requireForChange store options.name
    paste_rename store (some buffer.name) options.rename
  match options.rename, options.data with
  | some _, _ => finish store result
  | none, none => failure store (.error (bytes "no data specified"))
  | none, some argument =>
    let data := Tmuxspec.Parse.Lex.cString argument
    if data.isEmpty then { store }
    else
      let prior := if options.append then options.name.bind (paste_get_name store) else none
      let payload := (prior.map Buffer.data).getD [] ++ data
      writeBuffer store options.name payload options.clipboard context

def paste_buffer (store : Store) (name : Option Bytes) (delete : Bool) (options : PasteOptions)
    (pane : PaneInputState) : Reply :=
  match pane.target with
  | .missing error => failure store (.error error)
  | .exited => failure store (.error (bytes "target pane has exited"))
  | .live =>
    match selectBuffer store name with
    | none =>
      match name with
      | none => { store }
      | some name => failure store (.error (bytes "no buffer " ++ Tmuxspec.Parse.Lex.cString name))
    | some buffer =>
      let mutation := if delete then paste_free store buffer else ⟨store, []⟩
      { store := mutation.store, events := mutation.events, pane := pasteBytes buffer.data options pane }

structure ListOptions where
  template : Option Bytes := none
  filter : Option Bytes := none
  sort : Option Bytes := none
  reverse : Bool := false

def list_buffers (store : Store) (options : ListOptions) (expand : Format) : Reply :=
  let ordered := match options.sort with
    | none => some (paste_walk store)
    | some order => (parseSort order).map (fun key => sortedBuffers store key options.reverse)
  match ordered with
  | none => failure store (.error (bytes "invalid sort order"))
  | some buffers =>
    let lines :=
      if options.template.isNone && options.filter.isNone then buffers.map defaultLine
      else buffers.filterMap fun buffer =>
        let variables := bufferVariables buffer
        let keep := options.filter.all fun filter =>
          let value := Tmuxspec.Parse.Lex.cString (expand variables filter)
          !value.isEmpty && value != bytes "0"
        if keep then
          some (match options.template with
            | none => defaultLine buffer
            | some template => Tmuxspec.Parse.Lex.cString (expand variables template))
        else none
    { store, lines }

def entryName : Tmuxspec.Parse.Cmd → Bytes
  | .mk index _ _ _ _ => (Tmuxspec.Parse.table[index]?.map (·.name)).getD []

def flagUse (command : Tmuxspec.Parse.Cmd) (flag : Char) : Option Tmuxspec.Parse.FlagUse :=
  match command with
  | .mk _ _ _ flags _ =>
    (flags.find? (fun (key, _) => key == flag.toNat.toUInt8)).map Prod.snd

def has (command : Tmuxspec.Parse.Cmd) (flag : Char) : Bool :=
  (flagUse command flag).any (·.count != 0)

def flagValue (command : Tmuxspec.Parse.Cmd) (flag : Char) : Option Bytes :=
  (flagUse command flag).bind (·.values.getLast?) |>.map Tmuxspec.Parse.Lex.cString

def argument (command : Tmuxspec.Parse.Cmd) : Option Bytes :=
  match command with
  | .mk _ _ _ _ (.text arg :: _) => some (Tmuxspec.Parse.Lex.cString arg)
  | _ => none

def run (store : Store) (command : Tmuxspec.Parse.Cmd) (context : Context) : Option Reply :=
  let entry := entryName command
  let name := flagValue command 'b'
  let target := flagValue command 't'
  let clipboard := if has command 'w' then context.clipboardClient target else none
  if entry == bytes "set-buffer" then
    let options : SetOptions :=
      { name
        rename := flagValue command 'n'
        data := argument command
        append := has command 'a'
        clipboard }
    some (set_buffer store options context)
  else if entry == bytes "delete-buffer" then some (delete_buffer store name)
  else if entry == bytes "show-buffer" then some (show_buffer store name context.showSink)
  else if entry == bytes "save-buffer" then
    some (save_buffer store name ((argument command).getD []) (has command 'a') context)
  else if entry == bytes "load-buffer" then
    some (load_buffer store name ((argument command).getD []) clipboard context)
  else if entry == bytes "list-buffers" then
    some (list_buffers store
      { template := flagValue command 'F', filter := flagValue command 'f',
        sort := flagValue command 'O', reverse := has command 'r' } context.expand)
  else if entry == bytes "paste-buffer" then
    let separator := (flagValue command 's').getD (if has command 'r' then [10] else [13])
    some (paste_buffer store name (has command 'd')
      { raw := has command 'S', bracketed := has command 'p', separator } (context.pane target))
  else none

end Tmuxspec.Server.Buffers
