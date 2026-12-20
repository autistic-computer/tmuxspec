import Tmuxspec.Options.Types

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

def isUser (name : Bytes) : Bool :=
  name.head? == some 64

private def decimal (n : Int) : Bytes :=
  bytes (toString n)

private def unsignedMax : Nat := 4294967295

private def signedWidth (modulus : Int) (n : Int) : Int :=
  (n + modulus / 2) % modulus - modulus / 2

private def insertBy (cmp : α → α → Ordering) (item : α) : List α → List α
  | [] => [item]
  | head :: rest =>
    match cmp item head with
    | .lt => item :: head :: rest
    | .eq => item :: rest
    | .gt => head :: insertBy cmp item rest

def options_map_name (c : Catalog) (name : Bytes) : Bytes :=
  ((c.renames.find? fun pair => pair.1 == name).map Prod.snd).getD name

def options_search (c : Catalog) (name : Bytes) : Option Row :=
  c.rows.toList.find? fun row => row.name == name

def rowForName (c : Catalog) (name : Bytes) : Option Row :=
  if isUser name then none else options_search c (options_map_name c name)

def options_table_entry (c : Catalog) (entry : Entry) : Option Row :=
  if isUser entry.name then none else options_search c entry.name

def paneRecord (w : World) (id : Nat) : Option PaneTree :=
  w.panes.find? fun pane => pane.id == id

def nodeTree (w : World) : Node → Option Tree
  | .server => some w.server
  | .globalSession => some w.globalSession
  | .globalWindow => some w.globalWindow
  | .session id => (w.sessions.find? fun pair => pair.1 == id).map Prod.snd
  | .window id => (w.windows.find? fun pair => pair.1 == id).map Prod.snd
  | .pane id => (paneRecord w id).map PaneTree.tree

def parent (w : World) : Node → Option Node
  | .session _ => some .globalSession
  | .window _ => some .globalWindow
  | .pane id => (paneRecord w id).map fun pane => .window pane.window
  | _ => none

def chain (w : World) (node : Node) : List Node :=
  node :: (parent w node).toList.flatMap (fun p => p :: (parent w p).toList)

def options_entries (w : World) (node : Node) : List Entry :=
  ((nodeTree w node).map Tree.entries).getD []

def lookupEntries (c : Catalog) (name : Bytes) (entries : List Entry) : Option Entry :=
  (entries.find? fun entry => entry.name == name).orElse fun _ =>
    entries.find? fun entry => entry.name == options_map_name c name

abbrev Located := Node × Entry

def options_get_only (c : Catalog) (w : World) (node : Node) (name : Bytes) : Option Located :=
  (lookupEntries c name (options_entries w node)).map (node, ·)

def get (c : Catalog) (w : World) (node : Node) (name : Bytes) : Option Located :=
  (chain w node).findSome? fun owner => options_get_only c w owner name

abbrev options_get := get

def modifyTree (w : World) (node : Node) (f : Tree → Tree) : World :=
  match node with
  | .server => { w with server := f w.server }
  | .globalSession => { w with globalSession := f w.globalSession }
  | .globalWindow => { w with globalWindow := f w.globalWindow }
  | .session id => { w with sessions := w.sessions.map fun pair =>
      if pair.1 == id then (pair.1, f pair.2) else pair }
  | .window id => { w with windows := w.windows.map fun pair =>
      if pair.1 == id then (pair.1, f pair.2) else pair }
  | .pane id => { w with panes := w.panes.map fun pane =>
      if pane.id == id then { pane with tree := f pane.tree } else pane }

def options_remove (w : World) (node : Node) (name : Bytes) : World :=
  modifyTree w node fun tree => ⟨tree.entries.filter fun entry => entry.name != name⟩

def options_replace (w : World) (node : Node) (entry : Entry) : World :=
  modifyTree w node fun tree =>
    ⟨insertBy (fun a b => compare a.name b.name) entry tree.entries⟩

def options_add (c : Catalog) (w : World) (node : Node) (entry : Entry) : World :=
  let w := match options_get_only c w node entry.name with
    | none => w
    | some (_, old) => options_remove w node old.name
  options_replace w node entry

def addSession (w : World) (id : Nat) : World :=
  if (nodeTree w (.session id)).isSome then w
  else { w with sessions := (id, ⟨[]⟩) :: w.sessions }

def addWindow (w : World) (id : Nat) : World :=
  if (nodeTree w (.window id)).isSome then w
  else { w with windows := (id, ⟨[]⟩) :: w.windows }

def addPane (w : World) (id window : Nat) : World :=
  if (paneRecord w id).isSome then w
  else { w with panes := ⟨id, window, ⟨[]⟩⟩ :: w.panes }

def reparentPane (w : World) (id window : Nat) : World :=
  { w with panes := w.panes.map fun pane =>
      if pane.id == id then { pane with window := window } else pane }

def options_free (w : World) : Node → World
  | .session id => { w with sessions := w.sessions.filter (·.1 != id) }
  | .window id => { w with windows := w.windows.filter (·.1 != id) }
  | .pane id => { w with panes := w.panes.filter (·.id != id) }
  | node => modifyTree w node fun _ => ⟨[]⟩

private def digit (byte : UInt8) : Bool :=
  byte >= 48 && byte <= 57

private def digits (text : Bytes) : Option Nat :=
  if text.isEmpty then none
  else text.foldlM (fun n b =>
    if digit b then some (min 9223372036854775809 (10 * n + (b.toNat - 48))) else none) 0

def strtonumCause (text : Bytes) (lo hi : Int) : Except Bytes Int := do
  if lo > hi then throw (bytes "invalid")
  let text := text.dropWhile fun b => b == 32 || (b >= 9 && b <= 13)
  let (sign, body) : Int × Bytes := match text with
    | 45 :: body => (-1, body)
    | 43 :: body => (1, body)
    | _ => (1, text)
  let some n := digits body | throw (bytes "invalid")
  let n := sign * Int.ofNat n
  if n < lo || n < -9223372036854775808 then throw (bytes "too small")
  if n > hi || n > 9223372036854775807 then throw (bytes "too large")
  return n

def options_array_correct_key (raw : Bytes) : Option Key :=
  if raw.isEmpty then none
  else match digits raw with
    | some n => if n ≤ unsignedMax then some (.index n) else none
    | none => some (.text raw)

def keyBytes : Key → Bytes
  | .index n => decimal (Int.ofNat n)
  | .text text => text

private def compareKey : Key → Key → Ordering
  | .index a, .index b => compare a b
  | .index _, .text _ => .lt
  | .text _, .index _ => .gt
  | .text a, .text b => compare a b

abbrev ParsedName := Bytes × Option Key

def options_parse (input : Bytes) : Option ParsedName := do
  if input.isEmpty then none
  else
    let name := input.takeWhile (· != 91)
    match input.dropWhile (· != 91) with
    | [] => some (name, none)
    | _ :: suffix =>
      if suffix.dropWhile (· != 93) != [93] then none
      else
        let key ← options_array_correct_key (suffix.takeWhile (· != 93))
        some (name, some key)

inductive MatchError where
  | invalid
  | ambiguous
  | unknown
deriving DecidableEq, Repr

def prefixRows (name : Bytes) (rows : List Row) : List Row :=
  rows.filter fun row => decide (name <+: row.name)

def matchRows (name : Bytes) (rows : List Row) : Except MatchError Bytes :=
  match prefixRows name rows with
  | [] => .error .unknown
  | [row] => .ok row.name
  | first :: second :: _ =>
    if first.name = name then .ok first.name
    else if second.name = name then .ok second.name
    else .error .ambiguous

def options_match (c : Catalog) (input : Bytes) : Except MatchError ParsedName := do
  let some (name, key) := options_parse input | throw .invalid
  if isUser name then return (name, key)
  let matched ← matchRows (options_map_name c name) c.rows.toList
  return (matched, key)

private def getParsed (c : Catalog) (w : World) (node : Node) (only : Bool)
    (parsed : ParsedName) : Option (Located × Option Key) :=
  let found := if only then options_get_only c w node parsed.1 else get c w node parsed.1
  found.map (·, parsed.2)

def options_parse_get (c : Catalog) (w : World) (node : Node) (input : Bytes)
    (only : Bool) : Option (Located × Option Key) :=
  (options_parse input).bind (getParsed c w node only)

def options_match_get (c : Catalog) (w : World) (node : Node) (input : Bytes)
    (only : Bool) : Except MatchError (Option (Located × Option Key)) :=
  (options_match c input).map (getParsed c w node only)

structure NameWrites where
  key : Option (Option Key)
  ambiguous : Option Bool
deriving DecidableEq, Repr

def parseKeyWrite (input : Bytes) (result : Option (α × Option Key)) : Option (Option Key) :=
  if input.isEmpty then none else some (result.bind Prod.snd)

private def matchErrorWrites (input : Bytes) (error : MatchError) : NameWrites :=
  ⟨parseKeyWrite (α := Bytes) input none,
    match error with
    | .invalid => none
    | .ambiguous => some true
    | .unknown => some false⟩

def matchWrites (input : Bytes) : Except MatchError ParsedName → NameWrites
  | .error error => matchErrorWrites input error
  | .ok (_, key) => ⟨some key, if isUser input then some false else none⟩

def matchGetWrites (input : Bytes) : Except MatchError (Option (Located × Option Key)) → NameWrites
  | .error error => matchErrorWrites input error
  | .ok result => ⟨some (result.bind Prod.snd), some false⟩

def options_is_array (c : Catalog) (entry : Entry) : Bool :=
  (options_table_entry c entry).any (·.isArray)

def options_is_string (c : Catalog) (entry : Entry) : Bool :=
  ((options_table_entry c entry).map Row.type).getD .string == .string

def options_array_items (entry : Entry) : List (Key × Scalar) :=
  match entry.value with
  | .array items => items
  | .scalar _ => []

def options_array_get (entry : Entry) (raw : Bytes) : Option Scalar := do
  let key ← options_array_correct_key raw
  ((options_array_items entry).find? (·.1 == key)).map Prod.snd

def options_array_clear (entry : Entry) : Entry :=
  match entry.value with
  | .array _ => { entry with value := .array [] }
  | .scalar _ => entry

private def commandAliases (c : Catalog) (w : World) : List Bytes :=
  match options_get_only c w .server (bytes "command-alias") with
  | none => []
  | some (_, entry) => (options_array_items entry).filterMap fun
    | (_, .string text) => some text
    | _ => none

private def colourFromString (cv : Convert) (text : Bytes) : Except Bytes Int :=
  match cv.colourFromString text with
  | some colour => .ok colour
  | none => .error (bytes "bad colour: " ++ text)

private def setItem (cv : Convert) (c : Catalog) (w : World) (row : Row)
    (entry : Entry) (key : Key) (value : Option Bytes) (append : Bool) : Except Bytes Entry := do
  let items := options_array_items entry
  let some text := value
    | return { entry with value := .array (items.filter (·.1 != key)) }
  let item ← match row.type with
    | .string =>
      let text := match items.find? (·.1 == key) with
        | some (_, .string old) => if append then old ++ text else text
        | _ => text
      pure (.string text)
    | .command => (cv.parseCommand (commandAliases c w) text).map Scalar.command
    | .colour => (colourFromString cv text).map Scalar.number
    | _ => throw (bytes "wrong array type")
  let items := insertBy (fun a b => compareKey a.1 b.1) (key, item) items
  return { entry with value := .array items }

def options_array_set (cv : Convert) (c : Catalog) (w : World) (entry : Entry) (raw : Bytes)
    (value : Option Bytes) (append : Bool) : Except Bytes Entry := do
  let some row := options_table_entry c entry | throw (bytes "not an array")
  if !row.isArray then throw (bytes "not an array")
  let some key := options_array_correct_key raw | throw (bytes "bad array key: " ++ raw)
  setItem cv c w row entry key value append

private def firstGap (next : Nat) : List (Key × Scalar) → Nat
  | (.index n, _) :: rest =>
    if n == next && next < unsignedMax then firstGap (next + 1) rest else next
  | _ => next

private def splitParts (separator text : Bytes) : List Bytes :=
  let (part, parts) := text.foldl (fun (part, parts) b =>
    if separator.contains b then ([], part.reverse :: parts) else (b :: part, parts)) ([], [])
  (part.reverse :: parts).reverse.filter (! ·.isEmpty)

private def assignParts (cv : Convert) (c : Catalog) (w : World) (row : Row) (entry : Entry) :
    List Bytes → Entry × Option Bytes
  | [] => (entry, none)
  | part :: parts =>
    let i := firstGap 0 (options_array_items entry)
    if i == unsignedMax then (entry, none)
    else match setItem cv c w row entry (.index i) (some part) false with
      | .ok next => assignParts cv c w row next parts
      | .error error => (entry, some error)

private def assign (cv : Convert) (c : Catalog) (w : World) (row : Row)
    (entry : Entry) (text : Bytes) : Entry × Option Bytes :=
  if text.isEmpty then (entry, none)
  else
    let separator := row.separator.getD (bytes " ,")
    if separator.isEmpty then
      match setItem cv c w row entry (.index (firstGap 0 (options_array_items entry)))
          (some text) false with
      | .ok next => (next, none)
      | .error error => (entry, some error)
    else assignParts cv c w row entry (splitParts separator text)

def options_array_assign (cv : Convert) (c : Catalog) (w : World) (entry : Entry) (text : Bytes) :
    Entry × Option Bytes :=
  match options_table_entry c entry with
  | some row => if row.isArray then assign cv c w row entry text
                else (entry, some (bytes "not an array"))
  | none => (entry, some (bytes "not an array"))

private def emptyEntry (row : Row) : Entry :=
  ⟨row.name, if row.isArray then .array [] else .scalar
    (match row.type with
     | .string => .string []
     | .command => .command []
     | _ => .number 0)⟩

def options_empty (c : Catalog) (w : World) (node : Node) (row : Row) : World :=
  options_add c w node (emptyEntry row)

def options_default (cv : Convert) (c : Catalog) (w : World) (node : Node) (row : Row) : World :=
  let entry := emptyEntry row
  let w := options_add c w node entry
  let defaultText := row.defaultStr.getD []
  let filled :=
    if row.isArray then
      match row.defaultArr with
      | none => (assign cv c w row entry defaultText).1
      | some parts =>
        parts.zipIdx.foldl (fun entry (part, i) =>
          match setItem cv c w row entry (.index (i % (unsignedMax + 1))) (some part) false with
          | .ok next => next
          | .error _ => entry) entry
    else
      let scalar := match row.type with
        | .string => Scalar.string defaultText
        | .command => .command ((cv.parseCommand (commandAliases c w) defaultText).toOption.getD [])
        | _ => .number row.defaultNum
      { entry with value := .scalar scalar }
  options_replace w node filled

def options_remove_or_default (cv : Convert) (c : Catalog) (w : World)
    (located : Located) (key : Option Key) : Except Bytes World :=
  let (owner, entry) := located
  match key with
  | some key =>
    (options_array_set cv c w entry (keyBytes key) none false).map (options_replace w owner)
  | none =>
    match owner, options_table_entry c entry with
    | .server, some row | .globalSession, some row | .globalWindow, some row =>
      .ok (options_default cv c w owner row)
    | _, _ => .ok (options_remove w owner entry.name)

private def printNumber (cv : Convert) (type : OptType) (choices : List Bytes)
    (number : Int) (numeric : Bool) : Bytes :=
  match type with
  | .number => decimal number
  | .key => cv.keyToString (number % 18446744073709551616)
  | .colour => cv.colourToString (signedWidth 4294967296 number)
  | .flag => if numeric then decimal number
             else if number == 0 then bytes "off" else bytes "on"
  | .choice => if number < 0 then [] else choices[number.toNat]?.getD []
  | _ => []

def options_default_to_string (cv : Convert) (row : Row) : Bytes :=
  match row.type with
  | .string | .command => row.defaultStr.getD []
  | type => printNumber cv type row.choices row.defaultNum false

def options_value_to_string (cv : Convert) (c : Catalog) (entry : Entry)
    (scalar : Scalar) (numeric : Bool) : Bytes :=
  let row := options_table_entry c entry
  let type := (row.map Row.type).getD .string
  match type, scalar with
  | .string, .string text | .command, .command text => text
  | _, .number n => printNumber cv type ((row.map Row.choices).getD []) n numeric
  | _, _ => []

def options_to_string (cv : Convert) (c : Catalog) (entry : Entry) (key : Option Key)
    (numeric : Bool) : Bytes :=
  let print := fun scalar => options_value_to_string cv c entry scalar numeric
  match entry.value with
  | .scalar scalar => print scalar
  | .array items =>
    match key with
    | some key => ((options_array_get entry (keyBytes key)).map print).getD []
    | none => List.intercalate [32] (items.map fun item => print item.2)

private def missing (name : Bytes) : Bytes :=
  bytes "missing option " ++ name

private def wrongType (name type : Bytes) : Bytes :=
  bytes "option " ++ name ++ bytes " is not a " ++ type

private def numberType : OptType → Bool
  | .number | .key | .colour | .flag | .choice => true
  | _ => false

private def entryType (c : Catalog) (entry : Entry) : OptType :=
  ((options_table_entry c entry).map Row.type).getD .string

def options_get_string (c : Catalog) (w : World) (node : Node) (name : Bytes) : Except Bytes Bytes := do
  let some (_, entry) := get c w node name | throw (missing name)
  if !options_is_string c entry then throw (wrongType name (bytes "string"))
  let .scalar (.string value) := entry.value | throw (wrongType name (bytes "string"))
  return value

def options_get_number (c : Catalog) (w : World) (node : Node) (name : Bytes) : Except Bytes Int := do
  let some (_, entry) := get c w node name | throw (missing name)
  if !numberType (entryType c entry) then throw (wrongType name (bytes "number"))
  let .scalar (.number value) := entry.value | throw (wrongType name (bytes "number"))
  return value

def options_get_command (c : Catalog) (w : World) (node : Node) (name : Bytes) : Except Bytes Bytes := do
  let some (_, entry) := get c w node name | throw (missing name)
  if entryType c entry != .command then throw (wrongType name (bytes "command"))
  let .scalar (.command value) := entry.value | throw (wrongType name (bytes "command"))
  return value

def options_parent_table_entry (c : Catalog) (w : World) (node : Node) (name : Bytes) :
    Except Bytes (Option Row) := do
  let some p := parent w node | throw (bytes "no parent options for " ++ name)
  let some (_, entry) := get c w p name | throw (name ++ bytes " not in parent options")
  return options_table_entry c entry

private def setScalar (cv : Convert) (c : Catalog) (w : World) (node : Node) (name : Bytes)
    (type : Bytes) (valid : OptType → Bool) (value : Scalar) : Except Bytes World := do
  let (w, entry) ← match options_get_only c w node name with
    | some (_, entry) => pure (w, entry)
    | none =>
      if isUser name then
        let entry : Entry := ⟨name, .scalar (.string [])⟩
        pure (options_add c w node entry, entry)
      else do
        let some row ← options_parent_table_entry c w node name
          | throw (wrongType name type)
        let w := options_default cv c w node row
        let some (_, entry) := options_get_only c w node row.name | throw (missing name)
        pure (w, entry)
  if !valid (entryType c entry) || options_is_array c entry then throw (wrongType name type)
  return options_replace w node { entry with value := .scalar value }

def options_set_string (cv : Convert) (c : Catalog) (w : World) (node : Node) (name value : Bytes)
    (append : Bool) : Except Bytes World :=
  let value := match options_get_only c w node name with
    | some (_, entry@⟨_, .scalar (.string old)⟩) =>
      if append && options_is_string c entry then
        let separator := ((options_table_entry c entry).bind Row.separator).getD []
        old ++ (if isUser name then [] else separator) ++ value
      else value
    | _ => value
  setScalar cv c w node name (bytes "string") (· == .string) (.string value)

private def rejectUser (name : Bytes) : Except Bytes Unit :=
  if isUser name then throw (bytes "user option " ++ name ++ bytes " must be a string") else pure ()

def options_set_number (cv : Convert) (c : Catalog) (w : World) (node : Node) (name : Bytes)
    (value : Int) : Except Bytes World := do
  rejectUser name
  setScalar cv c w node name (bytes "number") numberType (.number (signedWidth 18446744073709551616 value))

def options_set_command (cv : Convert) (c : Catalog) (w : World) (node : Node) (name value : Bytes) :
    Except Bytes World := do
  rejectUser name
  setScalar cv c w node name (bytes "command") (· == .command) (.command value)

private def containsBytes (needle : Bytes) : Bytes → Bool
  | [] => needle.isEmpty
  | b :: rest => decide (needle <+: b :: rest) || containsBytes needle rest

def options_from_string_check (cv : Convert) (row : Option Row) (value : Bytes) : Except Bytes Unit := do
  let some row := row | return ()
  if row.name == bytes "default-shell" && !cv.shellValid value then
    throw (bytes "not a suitable shell: " ++ value)
  if row.pattern.any (fun pattern => !cv.fnmatch pattern value) then
    throw (bytes "value is invalid: " ++ value)
  if !containsBytes (bytes "#{") value then
    if row.isStyle && !cv.styleValid value then throw (bytes "invalid style: " ++ value)
    if row.isColour && !value.isEmpty && (cv.colourFromString value).isNone then
      throw (bytes "invalid colour: " ++ value)

def options_string_to_style (cv : Convert) (c : Catalog) (w : World) (node : Node)
    (name : Bytes) (expand : Bool) : Option Bytes := do
  let (_, entry) ← get c w node name
  if !options_is_string c entry then none else
  let .scalar (.string text) := entry.value | none
  let text := if expand && containsBytes (bytes "#{") text then cv.expand text else text
  if (options_table_entry c entry).any (·.isColour) then
    if text.isEmpty || (cv.colourFromString text).isSome then some text else none
  else if cv.styleValid text then some text else none

private def lowerByte (b : UInt8) : UInt8 :=
  if b >= 65 && b <= 90 then b + 32 else b

def options_from_string_flag (cv : Convert) (c : Catalog) (w : World) (node : Node)
    (name : Bytes) (value : Option Bytes) : Except Bytes World := do
  let text := value.getD []
  let flag ← if text.isEmpty then
    (options_get_number c w node name).map (fun n => if n == 0 then 1 else 0)
  else
    let lower := text.map lowerByte
    if [bytes "1", bytes "on", bytes "yes"].contains lower then pure 1
    else if [bytes "0", bytes "off", bytes "no"].contains lower then pure 0
    else throw (bytes "bad value: " ++ text)
  options_set_number cv c w node name flag

def options_find_choice (row : Row) (value : Bytes) : Except Bytes Int :=
  let candidates := row.choices.zipIdx.filter (·.1 == value)
  match candidates.getLast? with
  | some (_, i) => .ok (Int.ofNat i)
  | none => .error (bytes "unknown value: " ++ value)

def options_from_string_choice (cv : Convert) (c : Catalog) (w : World) (node : Node)
    (row : Row) (name : Bytes) (value : Option Bytes) : Except Bytes World := do
  let choice ← match value with
    | some text => options_find_choice row text
    | none => (options_get_number c w node name).map fun n =>
      let n := signedWidth 4294967296 n
      if n < 2 then (if n == 0 then 1 else 0) else n
  options_set_number cv c w node name choice

private def storeString (cv : Convert) (c : Catalog) (w : World) (node : Node)
    (row : Option Row) (name : Bytes) (text : Option Bytes) (append : Bool) : World × Option Bytes :=
  match options_get_string c w node name with
  | .error error => (w, some error)
  | .ok old =>
    match options_set_string cv c w node name (text.getD (bytes "(null)")) append with
    | .error error => (w, some error)
    | .ok updated =>
      match (options_get_string c updated node name).bind (options_from_string_check cv row) with
      | .ok () => (updated, none)
      | .error error =>
        ((options_set_string cv c updated node name old false).toOption.getD updated, some error)

private def storeNonString (cv : Convert) (c : Catalog) (w : World) (node : Node)
    (row : Row) (name : Bytes) (value : Option Bytes) : Except Bytes World := do
  match row.type with
  | .flag => options_from_string_flag cv c w node name value
  | .choice => options_from_string_choice cv c w node row name value
  | type =>
    let some text := value | throw (bytes "empty value")
    match type with
    | .number =>
      match strtonumCause text (Int.ofNat row.minimum) (Int.ofNat row.maximum) with
      | .error cause => throw (bytes "value is " ++ cause ++ bytes ": " ++ text)
      | .ok n => options_set_number cv c w node name n
    | .key =>
      let some key := cv.keyFromString text | throw (bytes "bad key: " ++ text)
      options_set_number cv c w node name key
    | .colour =>
      let colour ← colourFromString cv text
      options_set_number cv c w node name colour
    | .command =>
      let printed ← cv.parseCommand (commandAliases c w) text
      options_set_command cv c w node name printed
    | _ => throw (wrongType name (bytes "string"))

def options_from_string (cv : Convert) (c : Catalog) (w : World) (node : Node)
    (row : Option Row) (name : Bytes) (value : Option Bytes) (append : Bool) : World × Option Bytes :=
  match row with
  | none =>
    if isUser name then storeString cv c w node none name value append
    else (w, some (bytes "bad option name"))
  | some row =>
    if row.type == .string then
      if value.isNone then (w, some (bytes "empty value"))
      else storeString cv c w node (some row) name value append
    else
      match storeNonString cv c w node row name value with
      | .ok next => (next, none)
      | .error error => (w, some error)

structure ScopeFlags where
  server : Bool := false
  pane : Bool := false
  window : Bool := false
  global : Bool := false
  windowCommand : Bool := false
  targetText : Option Bytes := none
deriving Inhabited, Repr

private def localScope (flags : ScopeFlags) (id : Option Nat) (node : Nat → Node)
    (kind : Bytes) : Except (Option Bytes) Node :=
  match id, flags.targetText with
  | some id, _ => .ok (node id)
  | none, some text => .error (some (bytes "no such " ++ kind ++ bytes ": " ++ text))
  | none, none => .error (some (bytes "no current " ++ kind))

private def sessionScope (flags : ScopeFlags) (target : Target) : Except (Option Bytes) Node :=
  if flags.global then .ok .globalSession
  else localScope flags target.session .session (bytes "session")

private def windowScope (flags : ScopeFlags) (target : Target) : Except (Option Bytes) Node :=
  if flags.global then .ok .globalWindow
  else localScope flags target.window .window (bytes "window")

def options_scope_from_flags (flags : ScopeFlags) (target : Target) : Except (Option Bytes) Node :=
  if flags.server then .ok .server
  else if flags.pane then localScope flags target.pane .pane (bytes "pane")
  else if flags.window || flags.windowCommand then windowScope flags target
  else sessionScope flags target

def options_scope_from_name (c : Catalog) (flags : ScopeFlags) (target : Target) (name : Bytes) :
    Except (Option Bytes) Node :=
  if isUser name then options_scope_from_flags flags target
  else match options_search c name with
    | none => .error (some (bytes "unknown option: " ++ name))
    | some row =>
      match row.server, row.session, row.window, row.pane with
      | true, false, false, false => .ok .server
      | false, true, false, false => sessionScope flags target
      | false, false, true, pane =>
        if pane && flags.pane then localScope flags target.pane .pane (bytes "pane")
        else windowScope flags target
      | _, _, _, _ => .error none

def initial (cv : Convert) (c : Catalog) (startup : Startup) : World :=
  let w := c.rows.foldl (fun w row =>
    let w := if row.server then options_default cv c w .server row else w
    let w := if row.session then options_default cv c w .globalSession row else w
    if row.window then options_default cv c w .globalWindow row else w)
    ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩
  let w := (options_set_string cv c w .globalSession (bytes "default-shell") startup.shell false).toOption.getD w
  match startup.editor with
  | none => w
  | some editor =>
    let w := (options_set_string cv c w .server (bytes "editor") editor false).toOption.getD w
    let basename := (editor.reverse.takeWhile (· != 47)).reverse
    let mode : Int := if containsBytes (bytes "vi") basename then 1 else 0
    let w := (options_set_number cv c w .globalSession (bytes "status-keys") mode).toOption.getD w
    (options_set_number cv c w .globalWindow (bytes "mode-keys") mode).toOption.getD w

end Tmuxspec.Options
