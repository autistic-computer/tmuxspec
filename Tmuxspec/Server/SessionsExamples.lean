import Tmuxspec.Server.Sessions
import Tmuxspec.Server.BaseExample
import Tmuxspec.Server.Formats
import Tmuxspec.Parse.Parser

namespace Tmuxspec.Server.Sessions

open Parse (bytes)

local instance (st : State) : Decidable (WellFormed st) := decideState st

private def replaceFormatToken (token replacement text : Bytes) : Bytes :=
  scan text.length text
where
  scan : Nat → Bytes → Bytes
    | 0, rest => rest
    | _ + 1, [] => []
    | fuel + 1, 35 :: 35 :: rest => 35 :: 35 :: scan fuel rest
    | fuel + 1, c :: rest =>
      if token.isPrefixOf (c :: rest) then replacement ++ scan fuel (rest.drop (token.length - 1))
      else c :: scan fuel rest

def standInFormat (st : State) (inv : Invocation) (target : Find.FindState) (text : Bytes) : Option Bytes :=
  let session := target.session.bind (sessionById st)
  let w := target.window.bind (windowById st)
  let idx := (target.link.map (·.index)).getD 0
  let active := session.any (·.current == idx)
  let values := [("session_name", (session.map (·.name)).getD []),
    ("session_id", bytes "$" ++ numbered (target.session.getD 0)),
    ("window_name", (w.map (·.name)).getD []),
    ("window_id", bytes "@" ++ numbered (target.window.getD 0)),
    ("window_index", numbered idx), ("pane_index", bytes "0"),
    ("pane_id", bytes "%" ++ numbered (target.pane.getD 0)),
    ("window_active", bytes (if active then "1" else "0"))] ++
    (inv.formatLocals.reverse.lookup (bytes "line")).toList.map ("line", ·)
  some (values.foldl (fun value (key, replacement) =>
    replaceFormatToken (bytes ("#{" ++ key ++ "}")) replacement value) text)

def standInCatalog : Options.Catalog :=
  let session : Options.Row := { (default : Options.Row) with session := true }
  let window : Options.Row := { (default : Options.Row) with window := true }
  ⟨#[{ session with name := bytes "default-shell", defaultStr := some (bytes "/bin/sh") },
     { session with name := bytes "default-size", defaultStr := some (bytes "80x24") },
     { session with name := bytes "base-index", type := .number, maximum := maxIndex },
     { session with name := bytes "renumber-windows", type := .flag },
     { window with name := bytes "automatic-rename", type := .flag, defaultNum := 1 }], []⟩

def standIn : Given := { workedGiven with catalog := standInCatalog, expand := standInFormat }

def executeArgv (st : State) (g : Given) (inv : Invocation)
    (parsed : Except Parse.ParseError (List Parse.Cmd)) : Step :=
  match parsed with
  | .ok [cmd] => (run g st inv cmd).getD (outside st "fixture command missing")
  | _ => outside st "fixture parse failed"

def argvStep (st : State) (args : List String) (g : Given := standIn) (inv : Invocation := {}) : Step :=
  executeArgv st g inv (Parse.parseArguments {} Parse.Env.empty (args.map bytes)).result

def flatArgv (args : List Bytes) : Except Parse.ParseError (List Parse.Cmd) :=
  match Parse.parseCmd Parse.table 0 0 (args.map Parse.Value.text) with
  | .ok cmd => .ok [Parse.Build.setGroup 0 cmd]
  | .error message => .error ⟨0, message⟩

theorem buildTextArguments (ctx : Parse.Ctx) (cursor : Parse.Build.Cursor) (args : List Bytes) :
    Parse.Build.arguments (Parse.buildOps ctx) ctx ctx.flags.noAlias cursor
      (args.map Parse.RawArg.text) = .ok (args.map Parse.Value.text, cursor) := by
  induction args with
  | nil => rw [List.map_nil, Parse.Build.arguments]; rfl
  | cons arg rest ih =>
    simp [Parse.Build.arguments, ih, bind, Except.bind, pure, Except.pure]

theorem parseArguments_flat (argv : List Bytes) (arg : Bytes) (args : List Bytes)
    (split : Parse.splitArguments 0 argv = [(0, (arg :: args).map Parse.RawArg.text)]) :
    (Parse.parseArguments {} Parse.Env.empty argv).result = flatArgv (arg :: args) := by
  let ctx := Parse.argumentsCtx {}
  let cursor : Parse.Build.Cursor := ⟨Parse.Env.empty, 0, 1⟩
  have head : Parse.Build.command (Parse.buildOps ctx) ctx ctx.flags.noAlias cursor 0
      ((arg :: args).map Parse.RawArg.text) =
        match Parse.parseCmd Parse.table 0 0 ((arg :: args).map Parse.Value.text) with
        | .ok cmd => .ok ([Parse.Build.setGroup 0 cmd], Parse.Build.allocate cursor)
        | .error message => .error (⟨0, message⟩, Parse.Env.empty) := by
    have argsEq := buildTextArguments ctx cursor (arg :: args)
    have alias : Parse.Build.aliasFor ctx arg = none := rfl
    have enabled : ctx.flags.noAlias = false := rfl
    have parseOp : (Parse.buildOps ctx).parseCmd = Parse.parseCmd Parse.table := rfl
    have line : cursor.line = 0 := rfl
    simp only [List.map_cons, enabled] at argsEq
    simp only [List.map_cons]
    simp only [Parse.Build.command, enabled, dite_true, alias, argsEq, bind, Except.bind, parseOp, line]
    cases Parse.parseCmd Parse.table 0 0 (Parse.Value.text arg :: args.map Parse.Value.text) <;> rfl
  unfold Parse.parseArguments Parse.build
  change (Parse.Build.commands (Parse.buildOps ctx) ctx ctx.flags.noAlias
    ⟨Parse.Env.empty, 0, 0⟩ none (Parse.splitArguments 0 argv)).toOutcome.result = _
  rw [split, Parse.Build.commands.eq_def]
  change ((do
    let (first, cursor) ← Parse.Build.command (Parse.buildOps ctx) ctx ctx.flags.noAlias
      cursor 0 ((arg :: args).map Parse.RawArg.text)
    let (rest, done) ← Parse.Build.commands (Parse.buildOps ctx) ctx ctx.flags.noAlias
      cursor (some ⟨0, 0⟩) []
    return (first ++ rest, done) :
      Parse.Build.Result (List Parse.Cmd × Parse.Build.Cursor)).toOutcome).result = _
  rw [head]
  simp only [flatArgv]
  cases Parse.parseCmd Parse.table 0 0 ((arg :: args).map Parse.Value.text) <;>
    simp [Parse.Build.commands, bind, Except.bind, pure, Except.pure]

def flatWords (argv : List Bytes) : Bool :=
  argv.all fun text => Parse.Build.argumentEnd text == (false, some text)

theorem splitFlatWords (line : Nat) (rev : List Parse.RawArg) (argv : List Bytes)
    (plain : flatWords argv = true) :
    Parse.Build.split line rev argv =
      if rev.isEmpty && argv.isEmpty then []
      else [(line, rev.reverse ++ argv.map Parse.RawArg.text)] := by
  induction argv generalizing rev with
  | nil => simp [Parse.Build.split]
  | cons first rest ih =>
    have parts : Parse.Build.argumentEnd first = (false, some first) ∧ flatWords rest = true := by
      simpa [flatWords] using plain
    simp [Parse.Build.split, parts.1, ih _ parts.2, List.reverse_cons, List.append_assoc]

theorem argvStep_flat (st : State) (arg : String) (args : List String) (g : Given) (inv : Invocation)
    (plain : flatWords ((arg :: args).map bytes) = true) :
    argvStep st (arg :: args) g inv = executeArgv st g inv (flatArgv ((arg :: args).map bytes)) := by
  have split := splitFlatWords 0 [] ((arg :: args).map bytes) plain
  have split : Parse.splitArguments 0 ((arg :: args).map bytes) =
      [(0, ((arg :: args).map bytes).map Parse.RawArg.text)] := by
    simpa [Parse.splitArguments] using split
  unfold argvStep
  rw [parseArguments_flat _ (bytes arg) (args.map bytes) split]
  rfl

def fixtureReplay (args : List (List String)) : State :=
  args.foldl (fun st argv => (argvStep st argv).state) (initial standIn workedStartup)

def fixtureF : State := fixtureReplay []
def setupA : List (List String) := [["new", "-d", "-s", "a", "-n", "A0"]]
def setupB : List String := ["new", "-d", "-s", "b", "-n", "B0"]
def setupH : List (List String) := setupA ++
  [["neww", "-d", "-t", "a:2", "-n", "A2"], ["neww", "-t", "a:5", "-n", "A5"], ["selectw", "-t", "a:2"]]
def fixtureA : State := fixtureReplay setupA
def fixtureAB : State := fixtureReplay (setupA ++ [setupB])
def fixtureH : State := fixtureReplay setupH
def fixtureJ : State := fixtureReplay (setupH ++ [setupB])
def fixtureD : State := fixtureReplay (setupA ++
  [["linkw", "-d", "-s", "a:0", "-t", "a:3"], ["selectw", "-t", "a:3"],
    ["neww", "-t", "a:5", "-n", "A5"]])

def ids (st : State) : Nat × Nat × Nat × Nat :=
  (st.nextSession, st.nextWindow, st.nextPane, st.nextActivePoint)

def shape (st : State) (name : String := "a") : Option (List (Nat × Nat) × Nat × List Nat) :=
  (sessionByName st (bytes name)).map fun s => (s.links.map fun l => (l.index, l.window),
    s.current, s.lastWindows)

def names (st : State) : List Bytes := st.windows.map (·.name)

def withBase (st : State) (base : Int) : State := putOption st (.session 0) "base-index" (.number base)
def withRenumber (st : State) : State := putOption st (.session 0) "renumber-windows" (.number 1)

def forkFailure (pid : Nat) : Given :=
  { standIn with panePid := fun id => if id == pid then 0 else standIn.panePid id }

def probe (st : State) (args : List String) : Option (List (Nat × Nat) × Nat × List Nat) :=
  let step := argvStep st args
  if step.status == .ok then shape step.state else none

def output (st : State) (args : List String) : Option (List Bytes) :=
  let step := argvStep st args
  if step.status == .ok then some step.lines else none

def diagnostic (st : State) (args : List String) : Option Bytes :=
  (argvStep st args).error

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

local macro "check_replay" : tactic =>
  `(tactic|
    (simp (discharger := decide +kernel) only [probe, output, diagnostic, fixtureF, fixtureA, fixtureAB,
      fixtureH, fixtureJ, fixtureD, fixtureReplay, setupA, setupB, setupH, List.cons_append,
      List.append_nil, List.nil_append, List.foldl_cons, List.foldl_nil, argvStep_flat]
     decide +kernel))

example :
    let step := argvStep fixtureF ["new", "-s", "a", "-n", "A0", "-P"]
    step.status = .ok ∧ step.lines = [bytes "a:"] ∧ step.current.isSome = true := by check_replay

example :
    let step := argvStep fixtureF ["new", "-d", "-s", "a", "-n", "A0", "-P", "-F", "#{session_id}:#{window_id}:#{pane_id}"]
    step.lines = [bytes "$0:@0:%0"] ∧ step.current = none := by check_replay

example :
    diagnostic fixtureA ["new", "-d", "-s", "a", "-n", "OTHER"] = some (bytes "duplicate session: a") := by check_replay

example :
    let step := argvStep fixtureA ["new", "-A", "-d", "-s", "a", "-c", "/tmp", "-x", "0", "-P"]
    step.status = .outside (bytes "new-session -A attach") := by check_replay

example :
    let st := fixtureReplay [["new", "-d", "-s", "1", "-n", "A0"], ["new", "-d", "-n", "B0"]]
    st.sessions.map (fun s => (s.id, s.name)) = [(0, bytes "1"), (2, bytes "2")] ∧ ids st = (3, 2, 2, 2) := by check_replay

example :
    let step := argvStep fixtureF ["new", "-d", "-s", "", "-n", ""]
    shape step.state "" = some ([(0, 0)], 0, []) ∧ names step.state = [[]] := by check_replay

example :
    let step := argvStep fixtureF ["new", "-d", "-s", "bad\t", "-n", "A0"]
    step.status = .error ∧ step.error = some (bytes "invalid session name: bad\t") := by check_replay

example :
    diagnostic fixtureF ["new", "-d", "-t", "g", "-n", "N"] = some (bytes "command or window name given with target") := by check_replay

example :
    diagnostic fixtureF ["new", "-d", "-x", "0", "-y", "bogus"] = some (bytes "width too small") := by check_replay

example :
    diagnostic fixtureF ["new", "-d", "-x", "65536"] = some (bytes "width too large") := by check_replay

example :
    diagnostic fixtureF ["new", "-d", "-x", "-", "-y", "bogus"] = some (bytes "height invalid") := by check_replay

example :
    let step := argvStep fixtureF ["new", "-d", "-s", "a", "-n", "A0", "-x", "65535", "-y", "-"]
    (step.state.windows.map fun w => (w.layout.root.sx, w.layout.root.sy)) = [(10000, 24)] := by check_replay

example :
    let step := argvStep fixtureF ["new", "-d", "-s", "a", "-n", "A0"] (forkFailure 0)
    step.status = .error ∧ ids step.state = (1, 1, 1, 0) ∧ step.state.sessions = [] ∧
    step.error = some (bytes "create window failed: fork failed: Resource temporarily unavailable") := by check_replay

example :
    let step := argvStep fixtureA ["has", "-t", "a"]
    step.status = .ok ∧ step.events = [] := by check_replay

example :
    diagnostic fixtureA ["has", "-t", "missing"] = some (bytes "can't find session: missing") := by check_replay

example :
    diagnostic fixtureF ["has"] = some (bytes "no current target") := by check_replay

example :
    diagnostic fixtureH ["neww", "-t", "a:2", "-n", "N"] = some (bytes "create window failed: index 2 in use") := by check_replay

example :
    probe fixtureH ["neww", "-k", "-d", "-t", "a:2", "-n", "N"] =
      some ([(0, 0), (2, 3), (5, 2)], 2, [5, 0]) := by check_replay

example :
    probe fixtureH ["neww", "-k", "-d", "-t", "a:5", "-n", "N"] =
      some ([(0, 0), (2, 1), (5, 3)], 2, [0]) := by check_replay

example :
    probe fixtureH ["neww", "-k", "-t", "a:0", "-n", "N"] =
      some ([(0, 3), (2, 1), (5, 2)], 0, [2, 5]) := by check_replay

example :
    output fixtureH ["neww", "-d", "-t", "a:", "-n", "N", "-P"] = some (["a:1.0"].map bytes) := by check_replay

example :
    probe fixtureH ["neww", "-b", "-t", "a:2", "-n", "N"] =
      some ([(0, 0), (2, 3), (3, 1), (5, 2)], 2, [3, 5, 0]) := by check_replay

example :
    probe fixtureH ["neww", "-a", "-t", "a:2", "-n", "N"] =
      some ([(0, 0), (2, 1), (3, 3), (5, 2)], 3, [2, 5, 0]) := by check_replay

example :
    probe fixtureH ["neww", "-a", "-b", "-d", "-t", "a:2", "-n", "N"] =
      some ([(0, 0), (2, 3), (3, 1), (5, 2)], 3, [5, 0]) := by check_replay

example :
    let step := argvStep fixtureH ["neww", "-S", "-k", "-P", "-t", "a:5", "-n", "Different"]
    shape step.state = some ([(0, 0), (2, 1), (5, 2)], 5, [2, 0]) ∧ step.lines = [] := by check_replay

example :
    output fixtureH ["neww", "-S", "-d", "-P", "-t", "a:", "-n", "A5"] = some ([].map bytes) := by check_replay

example :
    probe fixtureH ["neww", "-S", "-t", "a:1", "-n", "A5"] =
      some ([(0, 0), (1, 3), (2, 1), (5, 2)], 1, [2, 5, 0]) := by check_replay

example :
    diagnostic fixtureD ["neww", "-S", "-t", "a:", "-n", "A0"] = some (bytes "multiple windows named A0") := by check_replay

example :
    probe fixtureH ["neww", "-S", "-b", "-t", "a:", "-n", "N"] =
      some ([(0, 0), (1, 3), (2, 1), (5, 2)], 1, [2, 5, 0]) := by check_replay

example :
    diagnostic fixtureA ["neww", "-E", "-n", "N", "echo"] = some (bytes "command cannot be given for empty pane") := by check_replay

example :
    let step := argvStep fixtureA ["neww", "-d", "-t", "a:1", "-n", "N", ""]
    (paneById step.state 1).any (fun pair => pair.2.pid == 0) = true ∧ ids step.state = (1, 2, 2, 2) := by check_replay

example :
    let step := argvStep fixtureH ["neww", "-k", "-t", "a:5", "-n", "N"] (forkFailure 3)
    shape step.state = some ([(0, 0), (2, 1)], 2, [0]) ∧ ids step.state = (1, 4, 4, 3) := by check_replay

example :
    let step := argvStep fixtureH ["neww", "-k", "-t", "a:2", "-n", "N"] (forkFailure 3)
    shape step.state = some ([(0, 0), (5, 2)], 2, [5, 0]) ∧ boundaryFault step = true ∧
    ¬ WellFormed step.state := by check_replay

example :
    let step := argvStep fixtureH ["selectw", "-t", "a:2"]
    step.events = [bytes "after-select-window"] ∧ step.current = none := by check_replay

example :
    probe fixtureH ["selectw", "-T", "-t", "a:2"] =
      some ([(0, 0), (2, 1), (5, 2)], 5, [2, 0]) := by check_replay

example :
    probe fixtureH ["selectw", "-n", "-p", "-l", "-T", "-t", "a:0"] =
      some ([(0, 0), (2, 1), (5, 2)], 5, [2, 0]) := by check_replay

example :
    probe (argvStep fixtureH ["selectw", "-t", "a:5"]).state ["next", "-t", "a"] =
      some ([(0, 0), (2, 1), (5, 2)], 0, [5, 2]) := by check_replay

example :
    probe (argvStep fixtureH ["selectw", "-t", "a:0"]).state ["prev", "-t", "a"] =
      some ([(0, 0), (2, 1), (5, 2)], 5, [0, 2]) := by check_replay

example :
    diagnostic fixtureA ["next", "-t", "a"] = some (bytes "no next window") := by check_replay

example :
    diagnostic fixtureA ["prev", "-t", "a"] = some (bytes "no previous window") := by check_replay

example :
    diagnostic fixtureA ["last", "-t", "a"] = some (bytes "no last window") := by check_replay

example :
    diagnostic fixtureA ["selectw", "-T", "-t", "a:0"] = some (bytes "no last window") := by check_replay

example :
    probe fixtureH ["killw", "-t", "a:2"] =
      some ([(0, 0), (5, 2)], 5, [0]) := by check_replay

example :
    probe fixtureH ["killw", "-a", "-t", "a:0"] =
      some ([(0, 0)], 0, []) := by check_replay

example :
    let step := argvStep fixtureD ["killw", "-a", "-t", "a:0"]
    step.status = .ok ∧ step.state.sessions = [] ∧ names step.state = [] := by check_replay

example :
    probe fixtureD ["killw", "-a", "-t", "a:0", "-f", "0"] =
      some ([(0, 0), (3, 0), (5, 1)], 5, [3, 0]) := by check_replay

example :
    diagnostic fixtureA ["unlinkw", "-t", "a:0"] = some (bytes "window only linked to one session") := by check_replay

example :
    let step := argvStep fixtureA ["unlinkw", "-k", "-t", "a:0"]
    step.status = .ok ∧ step.state.sessions = [] ∧ names step.state = [] := by check_replay

example :
    probe fixtureD ["unlinkw", "-t", "a:0"] =
      some ([(3, 0), (5, 1)], 5, [3]) := by check_replay

example :
    diagnostic fixtureJ ["linkw", "-d", "-s", "a:2", "-t", "b:0"] = some (bytes "index in use: 0") := by check_replay

example :
    let step := argvStep fixtureJ ["linkw", "-d", "-k", "-s", "a:2", "-t", "b:0"]
    shape step.state "b" = some ([(0, 1)], 0, []) ∧ names step.state = [bytes "A0", bytes "A2", bytes "A5"] := by check_replay

example :
    diagnostic fixtureH ["movew", "-k", "-s", "a:2", "-t", "a:2"] = some (bytes "same index: 2") := by check_replay

example :
    diagnostic fixtureD ["movew", "-k", "-s", "a:0", "-t", "a:3"] = some (bytes "same index: 3") := by check_replay

example :
    probe fixtureH ["movew", "-s", "a:2", "-t", "a:4"] =
      some ([(0, 0), (4, 1), (5, 2)], 4, [5, 0]) := by check_replay

example :
    probe fixtureH ["movew", "-d", "-s", "a:2", "-t", "a:4"] =
      some ([(0, 0), (4, 1), (5, 2)], 5, [0]) := by check_replay

example :
    probe fixtureA ["linkw", "-b", "-s", "a:0", "-t", "a:0"] =
      some ([(0, 0), (1, 0)], 0, [1]) := by check_replay

example :
    probe fixtureH ["movew", "-b", "-s", "a:2", "-t", "a:2"] =
      some ([(0, 0), (2, 1), (5, 2)], 2, [5, 0]) := by check_replay

example :
    let step := argvStep fixtureAB ["movew", "-d", "-s", "a:0", "-t", "b:4"]
    shape step.state = none ∧ shape step.state "b" = some ([(0, 1), (4, 0)], 0, []) := by check_replay

example :
    let st := (argvStep fixtureJ ["linkw", "-s", "a:2", "-t", "b:4"]).state
    names (argvStep st ["renamew", "-t", "b:4", "N"]).state = [bytes "A0", bytes "N", bytes "A5", bytes "B0"] := by check_replay

example :
    probe fixtureH ["swapw", "-s", "a:0", "-t", "a:5"] =
      some ([(0, 2), (2, 1), (5, 0)], 2, [5, 0]) := by check_replay

example :
    probe fixtureH ["swapw", "-d", "-s", "a:0", "-t", "a:5"] =
      some ([(0, 2), (2, 1), (5, 0)], 5, [2, 0]) := by check_replay

example :
    let step := argvStep fixtureJ ["swapw", "-d", "-s", "a:5", "-t", "b:0"]
    shape step.state = some ([(0, 0), (2, 1), (5, 3)], 5, [2, 0]) ∧ shape step.state "b" = some ([(0, 2)], 0, []) := by check_replay

example :
    probe fixtureD ["swapw", "-d", "-s", "a:0", "-t", "a:3"] =
      some ([(0, 0), (3, 0), (5, 1)], 5, [3, 0]) := by check_replay

example :
    probe (withBase fixtureH 4) ["movew", "-r", "-t", "a"] =
      some ([(4, 0), (5, 1), (6, 2)], 5, [6, 4]) := by check_replay

example :
    probe (withBase fixtureH maxIndex) ["movew", "-r", "-t", "a"] =
      some ([(0, 0), (2, 1), (5, 2)], 2, [5, 0]) := by check_replay

example :
    let step := argvStep fixtureH ["movew", "-r", "-t", "missing"]
    step.status = .error ∧ step.error = none := by check_replay

example :
    diagnostic fixtureH ["movew", "-r", "-s", "a:99", "-t", "a"] = some (bytes "can't find window: 99") := by check_replay

example :
    let step := argvStep fixtureD ["movew", "-r", "-t", "a"]
    shape step.state = some ([(0, 0), (1, 0), (2, 1)], 2, [0, 0]) ∧
    boundaryFault step = true ∧ ¬ WellFormed step.state := by check_replay

example :
    let st := fixtureReplay [
      ["new-session", "-d", "-s", "s0", "-n", "w0", "cat", "-"],
      ["new-window", "-d", "-t", "s0:1", "-n", "w1", "cat", "-"],
      ["link-window", "-d", "-s", "s0:0", "-t", "s0:2"],
      ["select-window", "-t", "s0:2"],
      ["select-window", "-t", "s0:1"]]
    let step := argvStep st ["move-window", "-r", "-t", "s0"]
    step.status = .ok ∧ step.lines = [] ∧ step.error = none ∧
      shape step.state "s0" = some ([(0, 0), (1, 1), (2, 0)], 1, [0, 0]) ∧
      boundaryFault step = true := by check_replay

example :
    let st := fixtureReplay (setupA ++ [["linkw", "-d", "-s", "a:0", "-t", "a:3"],
      ["selectw", "-t", "a:3"], ["selectw", "-t", "a:0"], ["movew", "-r", "-t", "a"]])
    shape st = some ([(0, 0), (1, 0)], 0, [0]) ∧
    diagnostic st ["last", "-t", "a"] = some (bytes "no last window") := by check_replay

example :
    probe (withRenumber (withBase fixtureH 4)) ["killw", "-t", "a:2"] =
      some ([(4, 0), (5, 2)], 5, [4]) := by check_replay

example :
    let step := argvStep (withRenumber fixtureJ) ["movew", "-t", "b:4"] standIn
      { current := { session := some 0, link := some ⟨0, 2⟩, window := some 1, pane := some 1 } }
    shape step.state = some ([(0, 0), (1, 2)], 1, [0]) ∧ shape step.state "b" = some ([(0, 3), (4, 1)], 4, [0]) := by check_replay

example :
    probe (withRenumber fixtureJ) ["movew", "-s", "a:2", "-t", "b:4"] =
      some ([(0, 0), (5, 2)], 5, [0]) := by check_replay

example :
    let st := withBase fixtureH maxIndex
    let st := (argvStep st ["neww", "-d", "-t", "a:", "-n", "N"]).state
    probe st ["neww", "-d", "-t", "a:", "-n", "M2"] =
      some ([(0, 0), (1, 4), (2, 1), (5, 2), (2147483647, 3)], 2, [5, 0]) := by check_replay

example :
    let st := (argvStep fixtureH ["neww", "-d", "-t", "a:2147483646", "-n", "N"]).state
    let step := argvStep st ["linkw", "-a", "-s", "a:0", "-t", "a:2147483646"]
    step.status = .error ∧ step.error = none ∧ shape step.state = shape st := by check_replay

example :
    diagnostic fixtureA ["kill-session", "-C", "-f", "1", "-t", "a"] = some (bytes "-f only valid with -a") := by check_replay

example :
    diagnostic fixtureAB ["rename", "-t", "a", "b"] = some (bytes "duplicate session: b") := by check_replay

example :
    let step := argvStep fixtureA ["rename", "-t", "a", "a.\\x"]
    step.state.sessions.map (·.name) = [bytes "a." ++ [92, 92] ++ bytes "x"] := by check_replay

example :
    let step := argvStep fixtureA ["renamew", "-t", "a:0", "A0"]
    step.events = [bytes "window-renamed", bytes "after-rename-window"] := by check_replay

example :
    let step := argvStep fixtureA ["renamew", "-t", "a:0", "x#(cmd)\\"]
    names step.state = [bytes "x#(cmd)" ++ [92, 92]] := by check_replay

example :
    let step := argvStep fixtureF ["new", "-d", "-s", "a", "/bin/bash -l"]
    names step.state = [bytes "bash"] := by check_replay

example :
    let step := argvStep fixtureF ["new", "-d", "-s", "a"]
    names step.state = [bytes "sh"] := by check_replay

example :
    output fixtureAB ["list-sessions", "-r", "-F", "#{line}:#{session_name}"] = some (["0:a", "1:b"].map bytes) := by check_replay

example :
    output fixtureAB ["list-sessions", "-O", "order", "-r", "-F", "#{line}:#{session_name}"] = some (["0:b", "1:a"].map bytes) := by check_replay

example :
    let step := argvStep fixtureF ["list-sessions"]
    step.status = .ok ∧ step.lines = [] ∧ step.events = [] := by check_replay

example :
    let ctx : Formats.Context := {
      catalog := standIn.catalog, convert := standIn.convert, environment := {} }
    let g := { standIn with expand := Formats.expandFor ctx }
    let st := fixtureReplay [["new-session", "-d", "-s", "s0", "-n", "w0", "cat", "-"]]
    let format := "#{session_format}:#{window_format}:#{pane_format}"
    let sessions := argvStep st ["list-sessions", "-F", format] g
    let windows := argvStep st ["list-windows", "-t", "s0", "-F", format] g
    sessions.status = .ok ∧ sessions.lines = [bytes "1:0:0"] ∧
      windows.status = .ok ∧ windows.lines = [bytes "0:1:0"] := by check_replay

example :
    diagnostic fixtureF ["list-windows", "-a"] = some (bytes "no current target") := by check_replay

example :
    diagnostic fixtureA ["list-windows", "-t", "a", "-O", "bogus"] = some (bytes "invalid sort order") := by check_replay

example :
    let step := argvStep fixtureH ["kill-session", "-t", "a"]
    step.state.sessions = [] ∧ names step.state = [] ∧ ids step.state = (1, 3, 3, 3) := by check_replay

example :
    let st := { withBase fixtureH 4 with marked := some ⟨0, 0, 0⟩ }
    let step := argvStep st ["movew", "-r", "-t", "a"]
    step.status = .ok ∧ step.state.marked = some ⟨0, 4, 0⟩ := by check_replay

example :
    let st := { fixtureJ with marked := some ⟨0, 2, 1⟩ }
    let step := argvStep st ["linkw", "-d", "-s", "a:2", "-t", "b:4"]
    step.status = .ok ∧ shape step.state "b" = some ([(0, 3), (4, 1)], 0, []) ∧
    step.state.marked = none := by check_replay

example :
    let st := { fixtureH with marked := some ⟨0, 2, 1⟩ }
    let step := argvStep st ["movew", "-s", "a:2", "-t", "a:4"]
    step.status = .ok ∧ step.state.marked = some ⟨0, 4, 1⟩ := by check_replay

example :
    output fixtureJ ["list-windows", "-a", "-O", "order", "-r", "-f", "#{window_active}",
      "-F", "#{line}:#{session_name}:#{window_index}"] =
      some [bytes "4:b:0", bytes "4:a:2"] := by check_replay

example :
    let linked := argvStep fixtureJ ["linkw", "-d", "-s", "a:2", "-t", "b:4"]
    let unlinked := argvStep linked.state ["unlinkw", "-t", "b:4"]
    let visible (s : Session) := { s with nextLinkBirth := 0 }
    unlinked.status = .ok ∧ unlinked.state.sessions.map visible = fixtureJ.sessions.map visible ∧
      unlinked.state.clock = fixtureJ.clock ∧ unlinked.state.options = fixtureJ.options := by check_replay

example :
    let linked := argvStep fixtureJ ["linkw", "-s", "a:2", "-t", "b:4"]
    let unlinked := argvStep linked.state ["unlinkw", "-t", "b:4"]
    unlinked.status = .ok ∧
      unlinked.state.sessions.map (fun s => { s with windowActivity := [], nextLinkBirth := 0 }) =
        fixtureJ.sessions.map (fun s => { s with windowActivity := [], nextLinkBirth := 0 }) ∧
      unlinked.state.clock = fixtureJ.clock + 2 := by check_replay

example :
    let argv := ["swapw", "-d", "-s", "a:0", "-t", "a:5"]
    let step := argvStep (argvStep fixtureH argv).state argv
    shape step.state = some ([(0, 0), (2, 1), (5, 2)], 5, [2, 0]) := by check_replay

example :
    let before := (argvStep fixtureF ["new", "-d", "-s", "a"]).state
    let step := argvStep before ["renamew", "-t", "a:0", "N"]
    names step.state = [bytes "N"] ∧
      optionNumber standIn step.state (.window 0) "automatic-rename" = 0 ∧
      optionNumber standIn before (.window 0) "automatic-rename" = 1 := by check_replay

def replayGiven : Given :=
  let context : Formats.Context := {
    catalog := standIn.catalog, convert := standIn.convert, environment := {} }
  { standIn with expand := fun st inv target text =>
    Formats.expandForWith context st inv target inv.formatLocals text }

def replaySessions (commands : List (List String)) : State :=
  commands.foldl (fun st argv => (argvStep st argv replayGiven).state) fixtureF

def replayOutput (st : State) (argv : List String) (inv : Invocation := {}) :
    Option (List Bytes) :=
  let step := argvStep st argv replayGiven inv
  if step.status == .ok then some step.lines else none

def auditSession : State :=
  replaySessions [["new-session", "-d", "-s", "0", "-x", "80", "-y", "24", "cat", "-"]]

def markedOutput (st : State) : Option Bytes :=
  let target := (sessionById st 0).map (fromCurrent st) |>.getD {}
  replayGiven.expand st {} target (bytes "#{pane_marked_set}")

local macro "check_audit" : tactic =>
  `(tactic|
    (simp (discharger := decide +kernel) only [output, replayOutput, markedOutput, auditSession, replaySessions,
      fixtureF, fixtureReplay, List.foldl_cons, List.foldl_nil, argvStep_flat]
     decide +kernel))

example :
    let st := [
      ["rename-window", "-t", "0:0", "b"],
      ["new-window", "-t", "0:", "-n", "a", "cat", "-"],
      ["select-window", "-t", "0:0"]].foldl
        (fun st argv => (argvStep st argv).state) (fixtureReplay
          [["new-session", "-d", "-s", "0", "-n", "cat"]])
    output st ["list-windows", "-t", "0", "-O", "activity", "-F", "#{window_name}"] =
      some (["b", "a"].map bytes) := by check_audit

example :
    let st := [
      ["new-session", "-d", "-s", "1", "cat", "-"],
      ["new-window", "-d", "-t", "0:", "-n", "w1", "cat", "-"]].foldl
        (fun st argv => (argvStep st argv replayGiven).state) auditSession
    let template := "#{line}:#{?line,Y,N}"
    replayOutput st ["list-sessions", "-f", "#{l:#{line}}", "-F", template] =
      some (["0:N", "1:Y"].map bytes) ∧
      replayOutput st ["list-windows", "-t", "0", "-F", template] =
        some (["2:Y", "2:Y"].map bytes) := by check_audit

example :
    let template := "s#{session_format}w#{window_format}p#{pane_format}"
    replayOutput auditSession ["new-window", "-d", "-t", "0:", "-n", template, "-P", "-F",
        "#{window_name}", "cat", "-"] = some [bytes "s1w0p0"] ∧
      replayOutput auditSession ["new-session", "-d", "-s", "s2", "-x", "80", "-y", "24", "-P",
        "-F", template, "cat", "-"] = some [bytes "s0w1p0"] := by check_audit

example :
    let st := (argvStep auditSession ["new-window", "-d", "-t", "0:", "-n", "w1", "cat", "-"]
      replayGiven).state
    let st := (argvStep st ["kill-window", "-a", "-t", "0:0", "-f", "#{window_format}"]
      replayGiven).state
    replayOutput st ["list-windows", "-t", "0", "-F", "#{window_index}"] =
      some [bytes "0"] := by check_audit

example :
    let inv : Invocation := { callerDirectory := some (bytes "/tmp") }
    let st := (argvStep fixtureF ["new-session", "-d", "-s", "0", "-x", "80", "-y", "24",
      "cat", "-"] replayGiven inv).state
    replayOutput st ["list-sessions", "-F", "#{session_path}"] = some [bytes "/tmp"] ∧
      replayOutput st ["new-window", "-d", "-P", "-F", "#{pane_start_path}", "cat", "-"] inv =
        some [bytes "/tmp"] := by check_audit

def auditAttached (st : State) (sid : Nat) (width height : Nat) : State :=
  { st with
    clients := [{ name := bytes "control", session := some sid, width, height, sizeChanged := true }]
    sessions := st.sessions.map fun s => if s.id == sid then { s with attached := 1 } else s }

example :
    let st := auditAttached auditSession 0 120 40
    replayOutput st ["new-window", "-d", "-P", "-F", "#{window_width}x#{window_height}",
        "cat", "-"] {client := some 0} = some [bytes "120x40"] ∧
      replayOutput st ["new-session", "-d", "-s", "s2", "-x", "-", "-y", "-", "-P", "-F",
        "#{window_width}x#{window_height}", "cat", "-"] {client := some 0} =
        some [bytes "120x40"] := by check_audit

example :
    let st := (argvStep auditSession ["new-session", "-d", "-s", "1", "-x", "80", "-y", "24",
      "cat", "-"] replayGiven).state
    let st := (argvStep (auditAttached st 1 120 40) ["link-window", "-s", "0:0", "-t", "1:1"]
      replayGiven).state
    replayOutput st ["list-windows", "-t", "1", "-F", "#{window_width}"] =
      some (["120", "120"].map bytes) := by check_audit

example :
    let attached := auditAttached auditSession 0 80 24
    let w := argvStep attached ["rename-window", "-t", "0:0", "x#{client_session}"] replayGiven
    let s := argvStep w.state ["rename-session", "-t", "0", "s#{client_session}"] replayGiven
    replayOutput attached ["new-window", "-d", "-P", "-F", "#{client_session}", "cat", "-"] =
      some [bytes "0"] ∧
      replayOutput w.state ["list-windows", "-t", "0", "-F", "#{window_name}"] = some [bytes "x0"] ∧
      replayOutput s.state ["list-sessions", "-F", "#{session_name}"] = some [bytes "s0"] := by check_audit

example :
    replayOutput auditSession ["new-window", "-d", "-P", "-F", "#{window_name}", "aéx"] =
      some [bytes "aéx"] ∧
      replayOutput auditSession ["new-session", "-d", "-s", "1", "-x", "80", "-y", "24", "-P",
        "-F", "#{window_name}", "aéx"] = some [bytes "aéx"] := by check_audit

example :
    let st := (argvStep auditSession ["new-session", "-d", "-s", "1", "cat", "-"] replayGiven).state
    let killed := argvStep st ["kill-session", "-a", "-t", "0", "-f", "#{session_format}"] replayGiven
    replayOutput killed.state ["list-sessions", "-F", "#{session_name}"] = some [bytes "0"] := by check_audit

example :
    let two := (argvStep auditSession ["new-window", "-d", "-t", "0:", "-n", "w1", "cat", "-"]
      replayGiven).state
    let marked := { two with marked := some ⟨0, 1, 1⟩ }
    let swap := ["swap-window", "-s", "0:0", "-t", "0:1"]
    let once := (argvStep marked swap replayGiven).state
    let twice := (argvStep once swap replayGiven).state
    markedOutput marked = some (bytes "1") ∧ markedOutput once = some (bytes "0") ∧
      markedOutput twice = some (bytes "1") := by check_audit

example :
    let two := (argvStep auditSession ["new-session", "-d", "-s", "1", "cat", "-"]
      replayGiven).state
    let marked := { two with marked := some ⟨0, 0, 0⟩ }
    let away := (argvStep marked ["link-window", "-s", "0:0", "-t", "1:1"] replayGiven).state
    let back := (argvStep away ["link-window", "-s", "1:1", "-t", "0:2"] replayGiven).state
    markedOutput away = some (bytes "0") ∧ markedOutput back = some (bytes "1") := by check_audit

end Tmuxspec.Server.Sessions
