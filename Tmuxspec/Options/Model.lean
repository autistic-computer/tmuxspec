import Tmuxspec.Options.Commands
import Tmuxspec.Options.Colour
import Tmuxspec.Options.Style
import Tmuxspec.Options.Key
import Tmuxspec.Options.Table
import Tmuxspec.Options.ColourNames
import Tmuxspec.Options.KeyNames
import Tmuxspec.Find.Fnmatch
import Tmuxspec.Parse.Parser

namespace Tmuxspec.Options

structure Host where
  shells : List Bytes := []
  env : Tmuxspec.Parse.Env := Tmuxspec.Parse.Env.empty

def splitAlias (value : Bytes) : Option (Bytes × Bytes) :=
  if value.contains 61 then
    some (value.takeWhile (· != 61), (value.dropWhile (· != 61)).drop 1)
  else none

def parseCommand (env : Tmuxspec.Parse.Env) (aliases : List Bytes) (text : Bytes) :
    Except Bytes Bytes :=
  let ctx : Tmuxspec.Parse.Ctx := { aliases := aliases.filterMap splitAlias }
  match (Tmuxspec.Parse.parseString ctx env text).result with
  | .ok commands => .ok (Tmuxspec.Parse.printList Tmuxspec.Parse.table commands)
  | .error error => .error error.message

def keyOf (text : Bytes) : KeyParse :=
  match text with
  | [94, byte] => if byte ≥ 128 then .outside else keyFromString keyNames text
  | _ => keyFromString keyNames text

def convert (host : Host) : Convert where
  colourFromString := colourFromString colourNames
  colourToString := colourToString
  keyFromString := fun text =>
    match keyOf text with
    | .key code => some (Int.ofNat code)
    | _ => none
  keyToString := fun code =>
    match keyToString keyNames code.toNat with
    | .text value => value
    | .outside => []
  styleValid := styleValid colourNames
  fnmatch := Tmuxspec.Find.fnmatch
  shellValid := fun path => host.shells.contains path
  expand := id
  parseCommand := parseCommand host.env

def aliases (w : World) : List Bytes :=
  match options_get catalog w .server (Tmuxspec.Parse.bytes "command-alias") with
  | none => []
  | some (_, entry) => (options_array_items entry).filterMap fun item =>
    match item.2 with
    | .string text => some text
    | _ => none

def outside (error : Bytes) : Bool :=
  let marker := Tmuxspec.Parse.bytes "bad key: "
  error == Tmuxspec.Parse.bytes "outside the model" ||
    error == Tmuxspec.Parse.bytes "server exited unexpectedly" ||
    (error.take marker.length == marker &&
      match keyOf (error.drop marker.length) with
      | .outside => true
      | _ => false)

structure Reply where
  world : World
  env : Tmuxspec.Parse.Env
  lines : List Bytes
  error : Option Bytes

def firesHook (cmd : Tmuxspec.Parse.Cmd) : Bool :=
  Command.entryName cmd == Tmuxspec.Parse.bytes "set-hook" &&
    (Command.has cmd 'E' || Command.has cmd 'R')

def usesFormat (cmd : Tmuxspec.Parse.Cmd) : Bool :=
  let args := Command.positionals cmd
  args.head?.any (·.contains 35) || (Command.has cmd 'F' && (args.drop 1).any (·.contains 35))

def armedHooks : List Bytes :=
  ["after-set-option", "after-set-hook", "after-show-options", "after-show-hooks",
    "command-error", "pane-resized", "window-layout-changed", "window-resized",
    "window-renamed", "alert-activity", "alert-bell", "alert-silence"].map Tmuxspec.Parse.bytes

def treeArmed (tree : Tree) : Bool :=
  tree.entries.any fun entry =>
    armedHooks.contains entry.name &&
      match entry.value with
      | .array items => !items.isEmpty
      | .scalar _ => true

def armed (w : World) : Bool :=
  treeArmed w.server || treeArmed w.globalSession || treeArmed w.globalWindow ||
    w.sessions.any (treeArmed ·.2) || w.windows.any (treeArmed ·.2) ||
    w.panes.any (treeArmed ·.tree)

def holdsCommand (cmd : Tmuxspec.Parse.Cmd) (name : Bytes) : Bool :=
  Command.entryName cmd == Tmuxspec.Parse.bytes "set-hook" ||
    match options_match catalog name with
    | .ok parsed => (options_search catalog parsed.1).any (·.type == .command)
    | .error _ => false

def changesEnv (host : Host) (w : World) (cmd : Tmuxspec.Parse.Cmd) : Bool :=
  match Command.positionals cmd with
  | name :: values =>
    holdsCommand cmd name && values.any fun text =>
      let ctx : Tmuxspec.Parse.Ctx := { aliases := (aliases w).filterMap splitAlias }
      (Tmuxspec.Parse.parseString ctx host.env text).env.vars != host.env.vars
  | [] => false

def runCommands (host : Host) (target : Target) :
    World → List Bytes → List Tmuxspec.Parse.Cmd → World × List Bytes × Option Bytes
  | w, lines, [] => (w, lines, none)
  | w, lines, cmd :: rest =>
    let beyond := some (Tmuxspec.Parse.bytes "outside the model")
    if usesFormat cmd || changesEnv host w cmd then (w, lines, beyond)
    else match run (convert host) catalog w target cmd with
    | none => (w, lines, beyond)
    | some out =>
      if armed out.world || (firesHook cmd && out.error.isNone) then
        (out.world, lines ++ out.lines, beyond)
      else match out.error with
      | some error => (out.world, lines ++ out.lines, some error)
      | none => runCommands host target out.world (lines ++ out.lines) rest

def runArguments (host : Host) (w : World) (target : Target) (argv : List Bytes) : Reply :=
  let ctx : Tmuxspec.Parse.Ctx := { aliases := (aliases w).filterMap splitAlias }
  let parsed := Tmuxspec.Parse.parseArguments ctx host.env argv
  match parsed.result with
  | .error error => { world := w, env := parsed.env, lines := [], error := some error.message }
  | .ok commands =>
    let (world, lines, error) := runCommands { host with env := parsed.env } target w [] commands
    { world := world, env := parsed.env, lines := lines, error := error }

end Tmuxspec.Options
