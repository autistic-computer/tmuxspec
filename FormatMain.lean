import Tmuxspec.Format.Expand
import Tmuxspec.Format.OptionLookup
import Tmuxspec.Format.WidthTable

open Tmuxspec.Parse (bytes)
open Tmuxspec.Format

def toHex (input : Bytes) : String :=
  if input.isEmpty then "-"
  else
    let digit := fun n => Char.ofNat (if n < 10 then 48 + n else 87 + n)
    String.ofList (input.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

def hexValue (char : Char) : Option Nat :=
  if '0' ≤ char && char ≤ '9' then some (char.toNat - 48)
  else if 'a' ≤ char && char ≤ 'f' then some (char.toNat - 87)
  else if 'A' ≤ char && char ≤ 'F' then some (char.toNat - 55)
  else none

def hexPairs : List Char → Option Bytes
  | [] => some []
  | high :: low :: rest => do
    let value := (← hexValue high) * 16 + (← hexValue low)
    if value == 0 then none else (hexPairs rest).map (value.toUInt8 :: ·)
  | [_] => none

def fromHex (input : String) : Option Bytes :=
  if input == "-" then some [] else hexPairs input.toList

def readBool : String → Option Bool
  | "0" => some false
  | "1" => some true
  | _ => none

def objectKind : String → Option ObjectKind
  | "session" => some .session
  | "window" => some .window
  | "pane" => some .pane
  | _ => none

def clientKind : String → Option ClientQuery
  | "capability" => some .capability
  | "feature" => some .feature
  | "environment" => some .environment
  | _ => none

def loopKind : String → Option LoopKind
  | "sessions" => some .sessions
  | "windows" => some .windows
  | "panes" => some .panes
  | "clients" => some .clients
  | "options-server" => some (.options .server)
  | "options-session" => some (.options .session)
  | "options-window" => some (.options .window)
  | "options-pane" => some (.options .pane)
  | "options-global-session" => some (.options .globalSession)
  | "options-global-window" => some (.options .globalWindow)
  | "environment-session" => some (.environment .session)
  | "environment-global" => some (.environment .global)
  | "environment-client" => some (.environment .client)
  | _ => none

def readOrder : String → Option Order
  | "natural" => some .natural
  | "index" => some .index
  | "name" => some .name
  | "activity" => some .activity
  | "creation" => some .creation
  | "z" => some .zIndex
  | _ => none

def readNat (text : String) : Option Nat :=
  match text.toList with
  | '0' :: 'x' :: digits@(_ :: _) => digits.foldlM (fun n digit => (hexValue digit).map (n * 16 + ·)) 0
  | _ => text.toNat?

def signedSeconds (text : String) : Option Int := do
  let seconds ← text.toInt?
  if timeDifferenceFits seconds then some seconds else none

structure RequestScope where
  values : List (Bytes × Tmuxspec.Format.Value) := []
  environ : Locals := []
  objects : List ObjectKind := []
  names : List (ObjectKind × Bytes) := []
  terminal : Bool := false
  client : List ((ClientQuery × Bytes) × Bytes) := []
  theme : List (Nat × Int) := []
  index : Nat := 0
  options : Locals := []
  rows : List (LoopKind × List (Nat × Bool)) := []
  sorted : List ((LoopKind × SortCriteria) × List (Nat × Bool)) := []
deriving Inhabited

structure RequestState where
  scopes : List (Nat × RequestScope) := []
  glob : List ((Bool × Bytes × Bytes) × Bool) := []
  flags : Flags := {}
  now : Int := 0
  zone : Option TimeZone := none
  origin : Nat := 0
  widths : List (Nat × Nat × Nat) := []
  characters : List (Nat × Tmuxspec.Find.CharacterInfo) := []
  rebases : List ((LoopKind × Nat × Nat) × Nat) := []
deriving Inhabited

def RequestState.get (state : RequestState) (id : Nat) : RequestScope :=
  (state.scopes.lookup id).getD {}

def RequestState.sources (state : RequestState) : Given Nat where
  now := state.now
  zone := state.zone
  originMs := state.origin
  sortScratchEnabled := true
  characters point := state.characters.lookup point
  width point :=
    let supplied := state.widths.find? (fun (first, last, _) => first ≤ point && point ≤ last)
    (supplied.map (·.2.2)).orElse fun _ => referenceWidths point
  lookup id mode locals key :=
    if let some value := locals.lookup key then .text value
    else
      let scope := state.get id
      if let some value := lookupScopeValue scope.values key then value
      else if mode == .ordinary then
        ((scope.environ.lookup key).map .text).getD .missing
      else .missing
  loopRows id kind sort :=
    let scope := state.get id
    let defaultRows := (scope.rows.lookup kind).getD []
    let rows := (scope.sorted.lookup (kind, sort)).getD (if sort.reversed then defaultRows.reverse else defaultRows)
    rows.map fun (rowId, current) =>
      let child := state.get rowId
      loopRowItem id rowId kind current child.index child.options child.values
  hasObject id kind := (state.get id).objects.contains kind
  nameExists id kind name := (state.get id).names.contains (kind, name)
  clientQuery id query key :=
    let scope := state.get id
    if !scope.terminal then []
    else (scope.client.lookup (query, key)).getD (if query == .environment then [] else [48])
  themeColour id index := (state.get id).theme.lookup index
  glob fold pattern input := state.glob.lookup (fold, pattern, input)
  loopRebase kind caller row := state.rebases.lookup (kind, caller, row)

def readItem (state : RequestState) (input : String) : Option (Nat × Bool) := do
  let current := input.toList.getLast? == some '*'
  let id ← (if current then String.ofList (input.toList.take (input.length - 1)) else input).toNat?
  let _ ← state.scopes.lookup id
  return (id, current)

def change (state : RequestState) (key : String) (update : RequestScope → RequestScope) :
    Option (RequestState × String) := do
  let id ← key.toNat?
  let scope ← state.scopes.lookup id
  return ({ state with scopes := (id, update scope) :: state.scopes.filter (fun (other, _) => other != id) }, "ok")

def showResult : Result → String
  | .ok value => "ok " ++ toHex value
  | .error why => "outside " ++ toHex (bytes why.message)

def handle (state : RequestState) : List String → Option (RequestState × String)
  | ["reset"] => some ({}, "ok")
  | ["scope", key] => do
    let id ← key.toNat?
    if (state.scopes.lookup id).isSome then none
    else some ({ state with scopes := (id, {}) :: state.scopes }, "ok")
  | ["var", key, name, value] => do
    let entry := (← fromHex name, Tmuxspec.Format.Value.text (← fromHex value))
    change state key fun scope => { scope with values := entry :: scope.values }
  | ["time", key, name, seconds] => do
    let entry := (← fromHex name, Tmuxspec.Format.Value.time (← signedSeconds seconds))
    change state key fun scope => { scope with values := entry :: scope.values }
  | ["env", key, name, value] => do
    let entry := (← fromHex name, ← fromHex value)
    change state key fun scope => { scope with environ := entry :: scope.environ }
  | "loop" :: key :: kind :: items => do
    let entry := (← loopKind kind, ← items.mapM (readItem state))
    change state key fun scope => { scope with rows := entry :: scope.rows }
  | "loop-sort" :: key :: kind :: order :: reversed :: items => do
    let sort : SortCriteria := ⟨← readOrder order, ← readBool reversed⟩
    let entry := ((← loopKind kind, sort), ← items.mapM (readItem state))
    change state key fun scope => { scope with sorted := entry :: scope.sorted }
  | ["loop-rebase", kind, caller, row, combined] => do
    let kind ← loopKind kind
    let caller ← caller.toNat?
    let row ← row.toNat?
    let combined ← combined.toNat?
    let _ ← state.scopes.lookup caller
    let _ ← state.scopes.lookup row
    let _ ← state.scopes.lookup combined
    return ({ state with rebases := ((kind, caller, row), combined) :: state.rebases }, "ok")
  | ["objects", key, session, window, pane] => do
    let flags ← [session, window, pane].mapM readBool
    let objects := ([ObjectKind.session, .window, .pane].zip flags).filterMap fun (kind, present) =>
      if present then some kind else none
    change state key fun scope => { scope with objects }
  | ["exists", key, kind, name] => do
    let entry := (← objectKind kind, ← fromHex name)
    change state key fun scope => { scope with names := entry :: scope.names }
  | ["index", key, index] => do
    let index ← index.toNat?
    change state key fun scope => { scope with index }
  | ["window-option", key, name, value] => do
    let entry := (← fromHex name, ← fromHex value)
    change state key fun scope => { scope with options := entry :: scope.options }
  | ["terminal", key, ready] => do
    let terminal ← readBool ready
    change state key fun scope => { scope with terminal }
  | ["client", key, kind, name, value] => do
    let entry := ((← clientKind kind, ← fromHex name), ← fromHex value)
    change state key fun scope => { scope with client := entry :: scope.client }
  | ["theme", key, index, colour] => do
    let entry := (← index.toNat?, ← colour.toInt?)
    change state key fun scope => { scope with theme := entry :: scope.theme }
  | ["glob", fold, pattern, input, found] => do
    let entry := ((← readBool fold, ← fromHex pattern, ← fromHex input), ← readBool found)
    return ({ state with glob := entry :: state.glob }, "ok")
  | ["flags", mask] => do
    let mask ← mask.toNat?
    if mask ≥ 16 then none else
    let flags := ⟨mask.testBit 0, mask.testBit 1, mask.testBit 2, mask.testBit 3⟩
    some ({ state with flags }, "ok")
  | ["now", seconds] => do
    let now ← signedSeconds seconds
    return ({ state with now }, "ok")
  | ["zone", offset, name] => do
    let offset ← offset.toInt?
    let name ← fromHex name
    return ({ state with zone := some ⟨offset, name⟩ }, "ok")
  | ["origin", millis] => do
    let origin ← millis.toNat?
    return ({ state with origin }, "ok")
  | ["width", start, stop, amount] => do
    let first ← readNat start
    let last ← readNat stop
    let columns ← readNat amount
    if first > last || columns > 255 then none
    else some ({ state with widths := (first, last, columns) :: state.widths }, "ok")
  | ["character", point, lower, upper, classes] => do
    let point ← readNat point
    let lower ← readNat lower
    let upper ← readNat upper
    let classes ← readNat classes
    return ({ state with characters := (point, ⟨lower, upper, classes⟩) :: state.characters }, "ok")
  | ["expand", key, format] => do
    let id ← key.toNat?
    let _ ← state.scopes.lookup id
    let format ← fromHex format
    return (state, showResult (expand state.sources id state.flags format))
  | _ => none

partial def readLoop (input output : IO.FS.Stream) (state : RequestState) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let fields := line.trimAscii.toString.splitOn " " |>.filter (· != "")
  let (next, reply) := (handle state fields).getD (state, "bad")
  output.putStrLn reply
  output.flush
  readLoop input output next

def main : IO Unit := do
  readLoop (← IO.getStdin) (← IO.getStdout) {}
