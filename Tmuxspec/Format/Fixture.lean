import Tmuxspec.Format.Expand

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

inductive Fixture where
  | root | noContext | zed | alpha | main | alt | activePane | floatingPane | zoe | ann
deriving DecidableEq, Repr

def entries (values : List (String × String)) : Locals :=
  values.map fun (key, value) => (bytes key, bytes value)

def fixtureTexts : Locals := entries
  [("yes", "1"), ("no", "0"), ("empty", ""), ("word", "Ababa"), ("path", "/one/two/file.txt"),
   ("shell", "a b#c]"), ("apost", "O'Reilly"), ("sigil", "#{yes}"), ("subpat", "#{l:b}"),
   ("clockfmt", "%Y %%"), ("datefmt", "%Y##,%m#"), ("wide", "A界éZ"), ("comb", "éx"),
   ("sty", "#[fg=red]AB#[default]C"), ("escsty", "##[x]"), ("badsty", "A#[bad"), ("hash3", "###x"),
   ("future", "1704067322"), ("self", "pre#{E:self}post")] ++
  [(bytes "badutf8", [194, 65, 33])]

def fixtureBuiltins : Fixture → Locals
  | .root => entries [("pane_id", "%3"), ("window_flags", "*"), ("host", "box.example"),
      ("window_index", "2"), ("pane_index", "0"), ("session_name", "zed"), ("pane_title", "sh"),
      ("window_name", "main"), ("host_short", "box")]
  | .zed => entries [("session_name", "zed"), ("window_index", "2")]
  | .alpha => entries [("session_name", "alpha")]
  | .main => entries [("window_name", "main"), ("window_index", "2")]
  | .alt => entries [("window_name", "alt"), ("window_index", "7")]
  | .activePane => entries [("pane_id", "%3"), ("pane_index", "0")]
  | .floatingPane => entries [("pane_id", "%1"), ("pane_index", "1")]
  | .zoe => entries [("client_name", "zoe")]
  | .ann => entries [("client_name", "ann")]
  | .noContext => []

def fixtureOptions : Locals := entries
  [("@shadow", "server"), ("status", "on"), ("status[x]", "on"), ("user-keys", "two ten letter"),
   ("user-keys[002]", "two"), ("user-keys[aa]", "letter"), ("user-keys[3]", "")]

def fixtureLookup (scope : Fixture) (mode : LookupMode) (locals : Locals) (key : Bytes) : Value :=
  if let some value := (fixtureOptions ++ fixtureBuiltins scope ++ locals).lookup key then .text value
  else if scope == .root || scope == .noContext then
    if key == bytes "stamp" then .time 1704067200
    else if let some value := fixtureTexts.lookup key then .text value
    else if mode == .withoutEnvironment then .missing
    else if key == bytes "SECRET" && scope == .root then .text (bytes "hidden")
    else if key == bytes "VISIBLE" && scope == .root then .text (bytes "visible")
    else if key == bytes "WALL" then .text (bytes "1704067200")
    else if key == bytes "FOO" && scope == .noContext then .text (bytes "global")
    else .missing
  else .missing

def optionEntry (scope : Fixture) (key value index : String) (count : Nat := 0) (first last : Bool := false) :
    LoopItem Fixture :=
  let array := count != 0
  { scope, entries := entries [
    ("option_name", key), ("option_value", value), ("option_array_key", index),
    ("option_array_index", index), ("option_array_count", toString count),
    ("option_is_array", if array then "1" else "0"), ("option_is_hook", "0"),
    ("option_is_user", if key.startsWith "@" then "1" else "0"),
    ("option_array_first", if first then "1" else "0"),
    ("option_array_last", if last then "1" else "0")] }

def environmentEntry (scope : Fixture) (name value : String) (hidden removed : Bool) : LoopItem Fixture :=
  { scope, entries := entries [("environ_name", name), ("environ_value", value),
      ("environ_hidden", if hidden then "1" else "0"), ("environ_removed", if removed then "1" else "0")] }

def fixtureRows (scope : Fixture) (kind : LoopKind) (sort : SortCriteria) : List (LoopItem Fixture) :=
  let rows : List (LoopItem Fixture) := match kind with
    | .sessions =>
      let zed : LoopItem Fixture := { scope := .zed, current := scope != .noContext }
      let alpha : LoopItem Fixture := { scope := .alpha }
      if sort.order == .name then [alpha, zed] else [zed, alpha]
    | .windows =>
      let main : LoopItem Fixture := { scope := .main, current := true, index := 2, userOptions := entries [("@tag", "A")] }
      let alt : LoopItem Fixture := { scope := .alt, index := 7, userOptions := entries [("@tag", "B")] }
      if sort.order == .name then [alt, main] else [main, alt]
    | .panes =>
      let active : LoopItem Fixture := { scope := .activePane, current := true, index := 0 }
      let floating : LoopItem Fixture := { scope := .floatingPane, index := 1 }
      if sort.order == .index then [active, floating] else [floating, active]
    | .clients =>
      let ann : LoopItem Fixture := { scope := .ann }
      let zoe : LoopItem Fixture := { scope := .zoe }
      if sort.order == .name then [ann, zoe] else [zoe, ann]
    | .options .session => [optionEntry scope "@local" "local" ""]
    | .options .server =>
      [optionEntry scope "@shadow" "server" "", optionEntry scope "user-keys" "two" "2" 3 true false,
       optionEntry scope "user-keys" "ten" "10" 3, optionEntry scope "user-keys" "letter" "aa" 3 false true]
    | .options .globalSession => [optionEntry scope "status" "on" ""]
    | .options .window => [optionEntry scope "@shadow" "window" "", optionEntry scope "@tag" "A" ""]
    | .options .pane | .options .globalWindow => []
    | .environment .session =>
      [environmentEntry scope "FOO" "" false true, environmentEntry scope "SECRET" "hidden" true false,
        environmentEntry scope "VISIBLE" "visible" false false]
    | .environment .global => [environmentEntry scope "FOO" "global" false false,
        environmentEntry scope "WALL" "1704067200" false false]
    | .environment .client => [environmentEntry scope "JOB" "origin" false false]
  if kind.sortScratch && sort.reversed then rows.reverse else rows

def fixture : Given Fixture where
  sortScratchEnabled := true
  lookup := fixtureLookup
  hasObject scope _ := scope != .noContext && scope != .alpha
  nameExists scope kind name :=
    match kind with
    | .session => (entries [("zed", ""), ("alpha", "")]).any (fun e => e.1 == name)
    | .window => scope != .noContext && (name == bytes "main" || name == bytes "alt")
    | .pane => false
  loopRows := fixtureRows
  clientQuery scope query name :=
    if scope == .noContext then []
    else match query with
    | .capability => boolean (name == bytes "cup")
    | .feature => boolean (name == bytes "utf8")
    | .environment => if name == bytes "TERM" then bytes "xterm-test" else []
  now := 1704067261
  zone := some .utc
  originMs := 250

def fixed (input : String) : Result :=
  expand fixture .root { noJobs := true } (bytes input)

def noContext (input : String) : Result :=
  expand fixture .noContext { noJobs := true } (bytes input)

def status (input : String) : Result :=
  expand fixture .root { noJobs := true, status := true } (bytes input)

def timeEntry (input : String) : Result :=
  expand fixture .root { noJobs := true, time := true } (bytes input)

end Tmuxspec.Format
