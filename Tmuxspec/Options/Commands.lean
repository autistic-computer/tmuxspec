import Tmuxspec.Options.Tree
import Tmuxspec.Parse.Print
import Tmuxspec.Parse.Table

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

namespace Command

def entryName : Tmuxspec.Parse.Cmd → Bytes
  | .mk index _ _ _ _ => (Tmuxspec.Parse.table[index]?.map (·.name)).getD []

def positionals : Tmuxspec.Parse.Cmd → List Bytes
  | .mk _ _ _ _ args => args.map fun
    | .text value => value
    | .block cmds => Tmuxspec.Parse.printList Tmuxspec.Parse.table cmds

def flagUse (cmd : Tmuxspec.Parse.Cmd) (flag : Char) : Option Tmuxspec.Parse.FlagUse :=
  match cmd with
  | .mk _ _ _ flags _ =>
    (flags.find? (fun entry => entry.1 == Tmuxspec.Parse.Args.ascii flag)).map Prod.snd

def has (cmd : Tmuxspec.Parse.Cmd) (flag : Char) : Bool :=
  (flagUse cmd flag).any (·.count != 0)

def scopeFlags (cmd : Tmuxspec.Parse.Cmd) : ScopeFlags :=
  { server := has cmd 's', pane := has cmd 'p', window := has cmd 'w', global := has cmd 'g',
    windowCommand := [bytes "set-window-option", bytes "show-window-options"].contains (entryName cmd),
    targetText := (flagUse cmd 't').bind (·.values.getLast?) }

def invalidName (argument : Bytes) : Bytes :=
  bytes "invalid option: " ++ argument

def resolve (cat : Catalog) (cmd : Tmuxspec.Parse.Cmd) (target : Target) (argument : Bytes) :
    Except Bytes (Node × ParsedName) := do
  let parsed ← (options_match cat argument).mapError fun
    | .ambiguous => bytes "ambiguous option: " ++ argument
    | _ => invalidName argument
  let node ← (options_scope_from_name cat (scopeFlags cmd) target parsed.1).mapError
    (·.getD (invalidName argument))
  return (node, parsed)

def success (w : World) : Output := ⟨w, [], none⟩

def failure (w : World) (error : Bytes) : Output := ⟨w, [], some error⟩

def outside : Bytes := bytes "outside the model"

def eventMarker (name : Bytes) : Bytes := 0 :: name

def registerEvent (w : World) (name : Bytes) : World :=
  options_replace w .server ⟨eventMarker name, .scalar (.string [])⟩

def isEvent (w : World) (name : Bytes) : Bool :=
  isUser name && w.server.entries.any (·.name == eventMarker name)

def windowScope : Node → Bool
  | .globalWindow | .window _ => true
  | _ => false

def alreadySet (localEntry : Option Located) (key : Option Key) : Bool :=
  localEntry.any fun (_, entry) =>
    key.all fun k => (options_array_get entry (keyBytes k)).isSome

inductive SetAction where
  | user (node : Node) (name value : Bytes) (append register : Bool)
  | scalar (node : Node) (name : Bytes) (row : Row) (value : Option Bytes) (append : Bool)
  | array (node : Node) (row : Row) (localEntry : Option Entry) (key : Option Key)
      (value : Bytes) (append : Bool)
  | unset (panes : List Nat) (name : Bytes) (localEntry : Option Located) (key : Option Key)

def SetAction.pushedName : SetAction → Option Bytes
  | .user _ name .. | .scalar _ name .. => some name
  | .array _ row .. => some row.name
  | .unset _ name entry _ => entry.map fun _ => name

def requireValue (value : Option Bytes) : Except Bytes Bytes :=
  match value with
  | some text => .ok text
  | none => .error (bytes "empty value")

def setAt (cat : Catalog) (w : World) (target : Target) (cmd : Tmuxspec.Parse.Cmd)
    (argument : Bytes) (value : Option Bytes) : Except Bytes (Option SetAction) := do
  let some (node, name, key) ← match resolve cat cmd target argument with
    | .ok resolved => pure (some resolved)
    | .error error => if has cmd 'q' then pure none else throw error
  | return none
  let localEntry := options_get_only cat w node name
  let effective := options_get cat w node name
  let array := effective.any (fun (_, entry) => options_is_array cat entry)
  if key.isSome && (isUser name || !array) then
    throw (bytes "not an array: " ++ argument)
  if !has cmd 'u' && has cmd 'o' && alreadySet localEntry key then
    if has cmd 'q' then return none
    else throw (bytes "already set: " ++ argument)
  if has cmd 'u' || has cmd 'U' then
    let panes ← if has cmd 'U' && windowScope node then
      match target.window with
      | none => throw (bytes "server exited unexpectedly")
      | some window => pure ((w.panes.filter (·.window == window)).map (·.id))
    else pure []
    return some (.unset panes name localEntry key)
  let append := has cmd 'a'
  if isUser name then
    let value ← requireValue value
    return some (.user node name value append (entryName cmd == bytes "set-hook"))
  let some row := effective.bind (fun (_, entry) => options_table_entry cat entry)
    | throw (bytes "missing option " ++ name)
  if array then
    let value ← requireValue value
    return some (.array node row (localEntry.map Prod.snd) key value append)
  return some (.scalar node row.name row value append)

def setPlan (cv : Convert) (cat : Catalog) (w : World) (target : Target)
    (cmd : Tmuxspec.Parse.Cmd) : Except Bytes (Option SetAction) := do
  let hook := entryName cmd == bytes "set-hook"
  let args := positionals cmd
  if hook && has cmd 'E' then
    match args with
    | [] => throw (bytes "missing argument")
    | [name] => if isUser (cv.expand name) then return none
                else throw (bytes "event name must start with @")
    | _ => throw (bytes "too many arguments")
  else if hook && has cmd 'B' then
    throw outside
  else
    let argument :: rest := args | throw (bytes "missing argument")
    if hook && has cmd 'R' then return none
    let value := if has cmd 'F' then rest.head?.map cv.expand else rest.head?
    setAt cat w target cmd (cv.expand argument) value

def changeResult (w : World) (change : Except Bytes World) : Output :=
  match change with
  | .ok next => success next
  | .error error => failure w error

def unsetPanes (cv : Convert) (cat : Catalog) (name : Bytes) (key : Option Key)
    (w : World) : List Nat → Output
  | [] => success w
  | id :: ids =>
    match options_get_only cat w (.pane id) name with
    | none => unsetPanes cv cat name key w ids
    | some located =>
      match options_remove_or_default cv cat w located key with
      | .ok next => unsetPanes cv cat name key next ids
      | .error error => failure w error

def arrayBase (cat : Catalog) (w : World) (node : Node) (row : Row)
    (localEntry : Option Entry) : World × Entry :=
  match localEntry with
  | some entry => (w, entry)
  | none => (options_empty cat w node row, ⟨row.name, .array []⟩)

def setArray (cv : Convert) (cat : Catalog) (w : World) (node : Node) (entry : Entry)
    (key : Option Key) (value : Bytes) (append : Bool) : Output :=
  match key with
  | some key =>
    changeResult w ((options_array_set cv cat w entry (keyBytes key) (some value) append).map
      (options_replace w node))
  | none =>
    let base := if append then entry else options_array_clear entry
    let (updated, error) := options_array_assign cv cat w base value
    ⟨options_replace w node updated, [], error⟩

def applySet (cv : Convert) (cat : Catalog) (w : World) : SetAction → Output
  | .user node name value append register =>
    changeResult w ((options_set_string cv cat w node name value append).map fun next =>
      if register then registerEvent next name else next)
  | .scalar node name row value append =>
    let (next, error) := options_from_string cv cat w node (some row) name value append
    ⟨next, [], error⟩
  | .array node row localEntry key value append =>
    let (base, entry) := arrayBase cat w node row localEntry
    setArray cv cat base node entry key value append
  | .unset panes name localEntry key =>
    let result := unsetPanes cv cat name key w panes
    if result.error.isSome then result
    else
      match localEntry with
      | none => result
      | some located => changeResult result.world
          (options_remove_or_default cv cat result.world located key)

def picked (cat : Catalog) (w : World) (node : Node) (name : Bytes)
    (inherit : Bool) : Option (Entry × Bool) :=
  match options_get_only cat w node name with
  | some (_, entry) => some (entry, false)
  | none =>
    if inherit then (options_get cat w node name).map (fun (_, entry) => (entry, true))
    else none

def printLine (cv : Convert) (cat : Catalog) (valueOnly : Bool) (entry : Entry)
    (key : Option Key) (inherited hasValue : Bool) : Bytes :=
  let value := options_to_string cv cat entry key false
  if valueOnly then value
  else
    entry.name ++ (key.map (fun k => bytes "[" ++ keyBytes k ++ bytes "]")).getD [] ++
      (if inherited then bytes "*" else []) ++
      (if hasValue then bytes " " ++ (if options_is_string cat entry then Tmuxspec.Parse.escape value
                                     else value)
       else [])

def printEntry (cv : Convert) (cat : Catalog) (valueOnly : Bool) (entry : Entry)
    (key : Option Key) (inherited : Bool) : List Bytes :=
  match key with
  | some _ => [printLine cv cat valueOnly entry key inherited true]
  | none =>
    if options_is_array cat entry then
      match options_array_items entry with
      | [] => if valueOnly then [] else [printLine cv cat false entry none inherited false]
      | items => items.map fun (key, _) => printLine cv cat valueOnly entry (some key) inherited true
    else [printLine cv cat valueOnly entry none inherited true]

def showNamed (cv : Convert) (cat : Catalog) (w : World) (cmd : Tmuxspec.Parse.Cmd)
    (argument : Bytes) (node : Node) (name : Bytes) (key : Option Key) : Except Bytes (List Bytes) :=
  match picked cat w node name (has cmd 'A') with
  | none =>
    if isUser name && !has cmd 'q' then .error (invalidName argument) else .ok []
  | some (entry, inherited) =>
    let emptyArray := key.isNone && options_is_array cat entry && (options_array_items entry).isEmpty
    .ok (printEntry cv cat (has cmd 'v') entry key (inherited && !emptyArray))

def rowInScope (row : Row) : Node → Bool
  | .server => row.server
  | .globalSession | .session _ => row.session
  | .globalWindow | .window _ => row.window
  | .pane _ => row.pane

def showAll (cv : Convert) (cat : Catalog) (w : World) (cmd : Tmuxspec.Parse.Cmd)
    (node : Node) : List Bytes :=
  let hooks := entryName cmd == bytes "show-hooks"
  let includeHooks := has cmd 'H'
  let render := printEntry cv cat (has cmd 'v')
  let users := (options_entries w node).flatMap fun entry =>
    if entry.name.head? == some 0 || (options_table_entry cat entry).isSome then []
    else
      let event := isEvent w entry.name
      if (if hooks then event else !event || includeHooks) then render entry none false else []
  let builtins := cat.rows.toList.flatMap fun row =>
    if rowInScope row node && (if hooks then row.isHook else !row.isHook || includeHooks) then
      match picked cat w node row.name (has cmd 'A') with
      | none => []
      | some (entry, inherited) => render entry none inherited
    else []
  users ++ builtins

def showLines (cv : Convert) (cat : Catalog) (w : World) (target : Target)
    (cmd : Tmuxspec.Parse.Cmd) : Except Bytes (List Bytes) :=
  if has cmd 'F' || (entryName cmd == bytes "show-hooks" && has cmd 'B') then .error outside
  else
    match (positionals cmd).head? with
    | none =>
      match options_scope_from_flags (scopeFlags cmd) target with
      | .ok node => .ok (showAll cv cat w cmd node)
      | .error cause => if has cmd 'q' then .ok [] else .error (cause.getD (bytes "invalid scope"))
    | some raw =>
      let argument := cv.expand raw
      match resolve cat cmd target argument with
      | .ok (node, name, key) => showNamed cv cat w cmd argument node name key
      | .error error => if has cmd 'q' then .ok [] else .error error

end Command

open Command

def setOption (cv : Convert) (cat : Catalog) (w : World) (target : Target)
    (cmd : Tmuxspec.Parse.Cmd) : Output :=
  match setPlan cv cat w target cmd with
  | .ok none => success w
  | .ok (some action) => applySet cv cat w action
  | .error error => failure w error

def showOptions (cv : Convert) (cat : Catalog) (w : World) (target : Target)
    (cmd : Tmuxspec.Parse.Cmd) : Output :=
  match showLines cv cat w target cmd with
  | .ok lines => ⟨w, lines, none⟩
  | .error error => failure w error

def run (cv : Convert) (cat : Catalog) (w : World) (target : Target)
    (cmd : Tmuxspec.Parse.Cmd) : Option Output :=
  let name := entryName cmd
  if [bytes "set-option", bytes "set-window-option", bytes "set-hook"].contains name then
    some (setOption cv cat w target cmd)
  else if [bytes "show-options", bytes "show-window-options", bytes "show-hooks"].contains name then
    some (showOptions cv cat w target cmd)
  else none

end Tmuxspec.Options
