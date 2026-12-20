import Tmuxspec.Server.GroupsFixtures
import Tmuxspec.Server.SessionsSpawnCases

namespace Tmuxspec.Server.Groups.Replay

open Sessions.SpawnCases (observed caller newSessionArgs newWindowArgs windowObservation pickedEnvironment nameSteps invalidNames)

def lines (text : String) : List String :=
  let parts := text.splitOn "\n"
  if text.endsWith "\n" then parts.dropLast else if text.isEmpty then [] else parts

def tmuxProcess (dir : System.FilePath) (socket : String) (argv : List String) :
    IO IO.Process.SpawnArgs := do
  let path ← IO.getEnv "PATH"
  return {
    cmd := "timeout"
    args := (#["5", "tmux", "-v", "-S", (dir / socket).toString, "-f", "/dev/null"] ++ argv.toArray)
    cwd := some dir
    inheritEnv := false
    env := #[("HOME", some dir.toString), ("TMUX_TMPDIR", some dir.toString),
      ("SHELL", some "/bin/sh"), ("TERM", some "xterm-256color"),
      ("LC_ALL", some "C.UTF-8"), ("PATH", path)] }

def tmux (dir : System.FilePath) (socket : String) (argv : List String) : IO IO.Process.Output := do
  IO.Process.output (← tmuxProcess dir socket argv)

def setupArgs : List String :=
  ["start-server", ";", "set-option", "-s", "exit-empty", "off", ";",
   "set-option", "-g", "default-command", "exec /bin/sh -c 'exec sleep 86400'", ";",
   "set-option", "-gw", "automatic-rename", "off"]

def outputReply (output : IO.Process.Output) : Reply :=
  result output.exitCode.toNat (lines output.stdout) (lines output.stderr)

def payloadKeys : List String :=
  ["group", "group_size", "new_name", "new_window", "new_window_index", "old_name",
    "old_window", "old_window_index", "pane", "session", "window", "window_index"]

def sortedDetails (pairs : List (String × String)) : List (String × String) :=
  pairs.mergeSort (fun a b => compare a.1 b.1 != .gt)

def loggedEvents (log : String) : List (String × List (String × String)) :=
  (lines log).filterMap fun line =>
    match line.splitOn "events_fire: " with
    | [_stamp, emitted] =>
      match emitted.splitOn ": " with
      | name :: details :: extra =>
        let fields := (": ".intercalate (details :: extra)).splitOn ", "
        let payload := fields.filterMap fun field => do
          let key :: value ← pure (field.splitOn "=") | none
          if payloadKeys.contains key then some (key, "=".intercalate value) else none
        some (name, sortedDetails payload)
      | _ => none
    | _ => none

def packEvent (event : Event) : Bytes :=
  ([0] : Bytes).intercalate (Parse.bytes event.name :: event.details.flatMap (fun (key, value) => [key, value]))

def packedFields : List String → List (String × String)
  | key :: value :: rest => (key, value.replace "\\" "\\\\") :: packedFields rest
  | _ => []

def modelEvents (step : Step) : List (String × List (String × String)) :=
  step.events.filterMap fun event =>
    match (String.fromUTF8! ⟨event.toArray⟩).splitOn (String.singleton (Char.ofNat 0)) with
    | name :: details => some (name, sortedDetails (packedFields details))
    | [] => none

def executeTraced : State → List String → Step :=
  executeUsing (Sessions.rawWithGroupEvents packEvent)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example :
    (executeTraced initial ["new-session", "-d", "-t", "g"]).events[3]? =
      some (([0] : Bytes).intercalate
        (["session-added-to-group", "session", "$0", "group", "g", "group_size", "1"].map Parse.bytes)) := by
  decide +kernel

def runCase (scene : Case) : IO Bool := IO.FS.withTempDir fun dir => do
  let socket := "g-" ++ dir.fileName.getD (toString scene.number)
  let run := tmux dir socket
  try
    let ready ← run setupArgs
    if ready.exitCode != 0 then throw (IO.userError ready.stderr)
    let mut st := initial
    for argv in scene.setup do
      let step := execute st argv
      let output ← run argv
      if step.status != .ok || output.exitCode != 0 then
        throw (IO.userError s!"scene {scene.number}, setup {argv}: {output.stderr}")
      st := step.state
    let files ← dir.readDir
    let some log := files.find? (fun e => e.fileName.startsWith "tmux-server-")
      | throw (IO.userError "server log missing")
    let already := (← IO.FS.readFile log.path).length
    let real ← run scene.argv
    let trace := ((← IO.FS.readFile log.path).drop already).toString
    let step := execute st scene.argv
    let traced := executeTraced st scene.argv
    let formats := observations ++ [["list-windows", "-a", "-F", windowDetailsFormat]]
    let output ← formats.mapM run
    let matched := outputReply real == reply step &&
      output.map outputReply == formats.map (reply ∘ execute step.state) &&
      loggedEvents trace == modelEvents traced
    unless matched do
      IO.println s!"scene {scene.number}: {scene.argv}"
      IO.println s!"tmux {repr (outputReply real, output.map outputReply, loggedEvents trace)}"
      IO.println s!"Lean {repr (reply step, formats.map (reply ∘ execute step.state), modelEvents traced)}"
    return matched
  finally
    discard (run ["kill-server"])

def storedTargetScene : List String :=
  ["new-window", "-E", "-t", "b:1", ";", "new-session", "-ds", "x", ";",
    "new-window", "-dE", "-t", "a:2", ";", "display-message", "-p", "#{session_name}:#{window_index}"]

def storedTargetModel : Option (Nat × Nat) := do
  let start := setup16.foldl (fun st argv => (execute st argv).state) initial
  let saved := execute start ["new-window", "-E", "-t", "b:1"]
  let other := execute saved.state ["new-session", "-ds", "x"]
  let rebuilt := execute other.state ["new-window", "-dE", "-t", "a:2"]
  let t ← (Sessions.resolve given rebuilt.state { savedTarget := Sessions.saveStepTarget saved } none .window).toOption
  let sid ← t.session
  let link ← t.link
  return (sid, link.index)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
example : storedTargetModel = some (2, 0) := by decide +kernel

def treeScenes : List (List Nat × List Nat) :=
  [([8, 5, 2], [5, 2, 8, 0]),
   ([2, 5, 8], [2, 5, 8, 0]),
   ([8, 2, 5], [2, 5, 8, 0]),
   ([5, 8, 2], [5, 2, 8, 0]),
   ([8, 3, 2, 9, 6, 4, 1, 7], [3, 4, 6, 7, 8, 1, 2, 9, 0]),
   ([8, 6, 4, 2, 10, 3, 5, 7, 1, 9], [6, 7, 8, 9, 2, 3, 4, 5, 1, 10, 0])]

def treeOrderSetup (inserts : List Nat) : List (List String) :=
  ["new-session", "-ds", "a", "-t", "g"] ::
    inserts.map (fun index => ["new-window", "-dE", "-t", "a:" ++ toString index])

example : treeScenes.all (fun (inserts, expected) =>
    (WinlinkTree.fromKeys (0 :: inserts)).roots (inserts.length + 1) == expected) = true := by
  decide

def unlinkIndexes (events : List (String × List (String × String))) : List String :=
  events.filterMap fun (name, fields) => if name == "window-unlinked" then fields.lookup "window_index" else none

def runIdentityWitness : IO Bool := IO.FS.withTempDir fun dir => do
  let run := tmux dir ("g-" ++ dir.fileName.getD "target")
  try
    let ready ← run setupArgs
    let setup ← setup16.mapM run
    let actual ← run storedTargetScene
    return ready.exitCode == 0 && setup.all (·.exitCode == 0) && actual.exitCode == 0 &&
      lines actual.stdout == ["x:0"] && storedTargetModel == some (2, 0)
  finally
    discard (run ["kill-server"])

def controlNotifications (dir : System.FilePath) (socket target command : String)
    (prefixes : List String) : IO (List String) := do
  let args ← tmuxProcess dir socket ["-C", "attach-session", "-t", target, "-f", "no-output"]
  let client ← IO.Process.spawn { args with stdin := .piped, stdout := .piped, stderr := .null }
  try
    client.stdin.putStr (command ++ "\ndisplay-message -p -l done\n")
    client.stdin.flush
    let mut closed := []
    for _ in [0:100] do
      let raw ← client.stdout.getLine
      if raw == "done\n" then return closed.reverse
      if raw.isEmpty then break
      if prefixes.any (fun tag => raw.startsWith tag) then
        closed := raw.trimAsciiEnd.toString :: closed
    throw (IO.userError "control client did not reach the marker")
  finally
    client.kill
    discard client.wait

def runTreeWitness (scene : List Nat × List Nat) : IO Bool := IO.FS.withTempDir fun dir => do
  let socket := "tree"
  let run := tmux dir socket
  let argv := ["kill-session", "-t", "a"]
  let commands := treeOrderSetup scene.1
  let expected := scene.2.map toString
  try
    let ready ← run setupArgs
    let setup ← commands.mapM run
    let st := commands.foldl (fun st args => (execute st args).state) initial
    let watch ← run ["new-session", "-ds", "watch"]
    let actual ← controlNotifications dir socket "watch" "kill-session -t a"
      ["%unlinked-window-close ", "%window-close "]
    let trace := modelEvents (executeTraced st argv)
    let modeled := trace.filterMap fun (name, fields) =>
      if name == "window-unlinked" then fields.lookup "window" |>.map ("%unlinked-window-close " ++ ·)
      else none
    unless actual == modeled do
      IO.println s!"tree {scene.1}: tmux {actual}, model {modeled}"
    return ready.exitCode == 0 && setup.all (·.exitCode == 0) && watch.exitCode == 0 &&
      actual == modeled && unlinkIndexes trace == expected
  finally
    discard (run ["kill-server"])

def hexBytes (value : Bytes) : String :=
  let digits := "0123456789abcdef".toList.toArray
  if value.isEmpty then "-" else
    String.ofList (value.flatMap fun byte => [digits[byte.toNat / 16]!, digits[byte.toNat % 16]!])

def modelCommand (argv : List String) : String :=
  " ".intercalate ("run" :: "-" :: argv.map (hexBytes ∘ Parse.bytes))

def modelCaller (dir : String) : String :=
  " ".intercalate ["caller", "-", hexBytes (Parse.bytes (dir ++ "/work")), hexBytes (Parse.bytes dir)]

def modelTranscript (requests : List String) : IO String := do
  let model ← IO.Process.spawn {
    cmd := "timeout", args := #["10", ".lake/build/bin/tmuxspec-server"],
    stdin := .piped, stdout := .piped, stderr := .null }
  let (_, model) ← model.takeStdin >>= fun (input, child) => do
    input.putStr ("\n".intercalate requests ++ "\n")
    input.flush
    return ((), child)
  let actual ← model.stdout.readToEnd
  if (← model.wait) != 0 then throw (IO.userError "server executable failed")
  return actual

def targetExecutableWitness : IO Bool := do
  let commands := setup16 ++ [storedTargetScene]
  let transcript ← modelTranscript (modelCaller "/tmp" :: commands.map modelCommand)
  let replies := lines transcript
  return replies.contains (hexBytes (Parse.bytes "x:0")) &&
    !replies.any (fun line => line.startsWith ("outside " : String) || line.startsWith ("error " : String))

def treeExecutableWitness (scene : List Nat × List Nat) : IO Bool := do
  let inserts := (treeOrderSetup scene.1).drop 1
  let commands := ["new-session", "-ds", "a"] :: inserts ++ [["new-session", "-ds", "watch"]]
  let transcript ← modelTranscript
    (modelCaller "/tmp" :: commands.map modelCommand ++
      ["client 7761746368 1", "notes on", modelCommand ["kill-session", "-t", "a"]])
  let windows := (0 :: scene.1).zipIdx
  let expected := scene.2.filterMap fun key =>
    (windows.lookup key).map fun id => "note 0 " ++ hexBytes (Parse.bytes s!"%unlinked-window-close @{id}")
  let head := "note 0 " ++ hexBytes (Parse.bytes "%unlinked-window-close ")
  return (lines transcript).filter (fun line => line.startsWith head) == expected

def resultProtocol (reply : Reply) : List String :=
  let payload := reply.lines.map hexBytes ++ ["."]
  match reply.status with
  | .ok => s!"ok {reply.lines.length}" :: payload
  | .error => s!"error {reply.lines.length} {hexBytes (reply.error.getD [])}" :: payload
  | .outside reason => ["outside " ++ String.fromUTF8! ⟨reason.toArray⟩]

def runNameWitness : IO Bool := IO.FS.withTempDir fun dir => do
  let socket := "names"
  let names := Sessions.SpawnCases.names
  let run := tmux (dir / "work") "../names"
  IO.FS.createDir (dir / "work")
  try
    let ready ← run setupArgs
    let g := observed ((dir / socket).toString) 1 dir.toString
    let steps := nameSteps g dir.toString
    let actual ← names.mapM run
    let invalid ← invalidNames.mapM (run ∘ Prod.fst)
    let valid := actual.map outputReply == steps.map reply
    let failures := (invalid.zip invalidNames).all fun (real, (_, expected)) =>
      real.exitCode == 1 && real.stderr == expected ++ "\n"
    let requests := names ++ invalidNames.map Prod.fst
    let expected := steps.map reply ++
      invalidNames.map (fun (_, message) => ⟨.error, [], some (Parse.bytes message)⟩)
    let transcript ← modelTranscript (modelCaller dir.toString :: requests.map modelCommand)
    let comparable := lines transcript == "ok" :: expected.flatMap resultProtocol
    let notices ← controlNotifications (dir / "work") "../names" "$0"
      "rename-session '新しい'; rename-window 'φx'" ["%session-renamed ", "%window-renamed "]
    let modelNotices ← modelTranscript
      (modelCaller dir.toString :: names.map modelCommand ++
        ["client 7761746368 0", "notes on", modelCommand ["rename-session", "新しい"],
          modelCommand ["rename-window", "φx"]])
    let comparableNotices := (lines modelNotices).filter (·.startsWith ("note 0 " : String)) ==
      notices.map (fun line => "note 0 " ++ hexBytes (Parse.bytes line))
    unless comparable do IO.println s!"names executable: {transcript}"
    unless comparableNotices do IO.println s!"rename notifications executable: {modelNotices}"
    return ready.exitCode == 0 && valid && failures && comparable && comparableNotices &&
      notices == ["%session-renamed $0 新しい", "%window-renamed @0 φx"]
  finally
    discard (run ["kill-server"])

def readEnvironment (path : System.FilePath) : IO String := do
  for _ in [0:50] do
    if ← path.pathExists then
      let contents ← IO.FS.readFile path
      if contents.endsWith "\n" then return contents
    IO.sleep 20
  throw (IO.userError "pane did not print its environment")

def runSpawnWitness : IO Bool := IO.FS.withTempDir fun dir => do
  let home := dir.toString
  let work := dir / "work"
  let child := work / "child"
  let envPath := dir / "pane-environment"
  IO.FS.createDirAll child
  let run argv := do
    let args ← tmuxProcess work "../spawn" argv
    IO.Process.output { args with env := args.env ++
      #[("HOME", some home), ("TMUX_TMPDIR", some home), ("DISPLAY", some ":9")] }
  try
    let ready ← run setupArgs
    let pid ← run ["display-message", "-p", "-F", "#{pid}"]
    let some serverPid := pid.stdout.trimAscii.toString.toInt? | throw (IO.userError "server pid missing")
    let socket ← run ["display-message", "-p", "-F", "#{socket_path}"]
    discard (run ["set-environment", "-g", "DISPLAY", ":old"])
    discard (run ["set-environment", "-g", "SHARED", "global"])
    let sessionArgs := newSessionArgs home
    let windowArgs := newWindowArgs "#{session_path}/child"
      ["/bin/sh", "-c", "env > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"; exec sleep 30", "env", envPath.toString]
    let first ← run sessionArgs
    let second ← run windowArgs
    let pathArgs := ["list-panes", "-t", "a:1", "-F", "#{session_path}|#{pane_start_path}"]
    let current ← run ["display-message", "-p", "-t", "a:1", "-F", "#{pane_current_path}"]
    let paths ← run pathArgs
    let showArgs := ["show-environment", "-t", "a"]
    let shown ← run showArgs
    let pathEnv ← IO.getEnv "PATH"
    let inv := { caller home with
      callerEnvironment := some [
        (Parse.bytes "DISPLAY", Parse.bytes ":9"),
        (Parse.bytes "PATH", Parse.bytes (pathEnv.getD ""))] }
    let g := observed socket.stdout.trimAsciiEnd.toString serverPid home
    let st := Server.initial g workedStartup
    let firstModel := Sessions.SpawnCases.run g st inv sessionArgs
    let secondModel := Sessions.SpawnCases.run g firstModel.state inv windowArgs
    let process := windowObservation g firstModel.state inv windowArgs secondModel 1
    let childEnv := (lines (← readEnvironment envPath)).filterMap fun entry =>
      match entry.splitOn "=" with
      | key :: value => some (Parse.bytes key, Parse.bytes ("=".intercalate value))
      | [] => none
    let different := (pickedEnvironment process).filterMap fun (key, value) =>
      if childEnv.lookup key == value then none else String.fromUTF8? ⟨key.toArray⟩
    let callerEnv := "caller-env - " ++ hexBytes (Parse.bytes "DISPLAY=:9")
    let transcript ← modelTranscript
      (modelCaller home :: callerEnv :: [sessionArgs, windowArgs, pathArgs, showArgs].map modelCommand)
    let comparable := lines transcript == ["ok", "ok"] ++
      ([first, second, paths, shown].map outputReply).flatMap resultProtocol
    unless comparable do
      IO.println s!"spawn executable {transcript}"
    unless different.isEmpty do
      IO.println s!"pane environment differences: {different}"
    return ready.exitCode == 0 && first.exitCode == 0 && second.exitCode == 0 &&
      different.isEmpty && comparable && current.exitCode == 0 &&
      process.map Sessions.SpawnObservation.path == some (Parse.bytes current.stdout.trimAsciiEnd.toString)
  finally
    discard (run ["kill-server"])

def runGroupedSpawnWitness : IO Bool := IO.FS.withTempDir fun dir => do
  let home := dir.toString
  let work := dir / "work"
  let child := work / "child"
  let envPath := dir / "grouped-pane-environment"
  IO.FS.createDirAll child
  let run argv := do
    let args ← tmuxProcess work "../gspawn" argv
    IO.Process.output { args with env := args.env ++
      #[("HOME", some home), ("TMUX_TMPDIR", some home), ("DISPLAY", some ":9")] }
  try
    let ready ← run setupArgs
    let pid ← run ["display-message", "-p", "-F", "#{pid}"]
    let some serverPid := pid.stdout.trimAscii.toString.toInt? | throw (IO.userError "server pid missing")
    let socket ← run ["display-message", "-p", "-F", "#{socket_path}"]
    discard (run ["set-environment", "-g", "DISPLAY", ":old"])
    discard (run ["set-environment", "-g", "SHARED", "global"])
    let sessionA := ["new-session", "-ds", "a", "-c", work.toString, "-e", "SHARED=sessionA", "-e", "LOCAL_A=yes"]
    let sessionB := ["new-session", "-ds", "b", "-t", "a", "-c", child.toString, "-e", "SHARED=sessionB", "-e", "LOCAL_B=yes"]
    let winArgs := ["new-window", "-d", "-t", "b:1", "-c", "#{session_path}",
      "-e", "SHARED=window", "-e", "TMUX_PANE=%99", "-e", "TERM=vt100", "-e", "SHELL=/fake", "-e", "PATH=/fake",
      "/bin/sh", "-c", "env > \"$1.tmp\" && mv \"$1.tmp\" \"$1\"; exec sleep 30", "env", envPath.toString]
    let rA ← run sessionA
    let rB ← run sessionB
    let rW ← run winArgs
    let sessOut ← run ["list-sessions", "-F", "#{session_name}|#{session_group}|#{session_path}"]
    let winsOut ← run ["list-windows", "-a", "-F", "#{session_name}:#{window_index}:#{window_id}"]
    let paneOut ← run ["list-panes", "-t", "b:1", "-F", "#{pane_id}|#{session_path}|#{pane_start_path}|#{pane_current_path}"]
    let envAOut ← run ["show-environment", "-t", "a"]
    let envBOut ← run ["show-environment", "-t", "b"]
    let pathEnv ← IO.getEnv "PATH"
    let inv := { caller home with
      callerEnvironment := some [
        (Parse.bytes "DISPLAY", Parse.bytes ":9"),
        (Parse.bytes "PATH", Parse.bytes (pathEnv.getD ""))] }
    let g := observed socket.stdout.trimAsciiEnd.toString serverPid home
    let st0 := Server.initial g workedStartup
    let runModel (st : State) (argv : List String) : Step :=
      match Parse.parseCmd Parse.table 0 0 (argv.map (Parse.Value.text ∘ Parse.bytes)) with
      | .ok cmd => (Sessions.rawWithGroups g st inv cmd).getD (Sessions.outside st "unsupported")
      | .error msg => Sessions.failure st (some msg)
    let mA := runModel st0 sessionA
    let mB := runModel mA.state sessionB
    let mW := runModel mB.state winArgs
    let obs : Option Sessions.SpawnObservation := do
      let cmd ← (Parse.parseCmd Parse.table 0 0 (winArgs.map (Parse.Value.text ∘ Parse.bytes))).toOption
      let sB ← sessionByName mB.state (Parse.bytes "b")
      let (_, pn) ← paneById mW.state 2
      let rq := Sessions.newWindowRequest g mB.state mB.state inv cmd sB (some 1) none (some pn.startPath)
      Sessions.observeSpawn g mB.state sB rq 2
    let childEnv := (lines (← readEnvironment envPath)).filterMap fun entry =>
      match entry.splitOn "=" with
      | key :: value => some (Parse.bytes key, Parse.bytes ("=".intercalate value))
      | [] => none
    let keys := ["DISPLAY", "LOCAL_A", "LOCAL_B", "PATH", "PWD", "SHARED", "SHELL", "TERM", "TMUX", "TMUX_PANE"]
    let picked := keys.map fun k => (Parse.bytes k, obs.bind (fun o => o.environment.lookup (Parse.bytes k)))
    let diff := picked.filterMap fun (k, v) =>
      if childEnv.lookup k == v then none else String.fromUTF8? ⟨k.toArray⟩
    let modelSess := mW.state.sessions.map fun s =>
      (String.fromUTF8! ⟨s.name.toArray⟩) ++ "|" ++
      (s.group.map (fun gn => String.fromUTF8! ⟨gn.toArray⟩) |>.getD "") ++ "|" ++
      (String.fromUTF8! ⟨s.cwd.toArray⟩)
    let modelWins := mW.state.sessions.flatMap fun s => s.links.map fun l =>
      (String.fromUTF8! ⟨s.name.toArray⟩) ++ ":" ++ toString l.index ++ ":@" ++ toString l.window
    let modelPane := (paneById mW.state 2).map fun (_, p) => String.fromUTF8! ⟨p.startPath.toArray⟩
    let sessEnvOk :=
      (lines envAOut.stdout).contains "SHARED=sessionA" &&
      (lines envAOut.stdout).contains "LOCAL_A=yes" &&
      !(lines envAOut.stdout).contains "LOCAL_B=yes" &&
      (lines envBOut.stdout).contains "SHARED=sessionB" &&
      (lines envBOut.stdout).contains "LOCAL_B=yes" &&
      !(lines envBOut.stdout).contains "LOCAL_A=yes"
    let okAll := ready.exitCode == 0 && rA.exitCode == 0 && rB.exitCode == 0 && rW.exitCode == 0 &&
      mA.status == .ok && mB.status == .ok && mW.status == .ok &&
      lines sessOut.stdout == modelSess &&
      lines winsOut.stdout == modelWins &&
      lines paneOut.stdout == [s!"%2|{child}|{child}|{child}"] &&
      modelPane == some child.toString &&
      obs.map Sessions.SpawnObservation.path == some (Parse.bytes child.toString) &&
      sessEnvOk && diff.isEmpty
    unless okAll do
      IO.println s!"grouped spawn witness failed: diff={diff} sess={lines sessOut.stdout} vs {modelSess} wins={lines winsOut.stdout} vs {modelWins} pane={lines paneOut.stdout} modelPane={modelPane}"
    return okAll
  finally
    discard (run ["kill-server"])

def main : IO UInt32 := do
  let results ← scenes.mapM runCase
  let identity ← runIdentityWitness
  let trees ← treeScenes.mapM runTreeWitness
  let names ← runNameWitness
  let spawn ← runSpawnWitness
  let executableTarget ← targetExecutableWitness
  let executableTrees ← treeScenes.mapM treeExecutableWitness
  let groupedSpawn ← runGroupedSpawnWitness
  let mismatched := results.count false
  IO.println s!"groups: {results.length} scenes, {mismatched} mismatched"
  IO.println s!"saved target agreement: {identity}, tree orders matched: {trees.count true}/{trees.length}"
  IO.println s!"names: {names}, spawn: {spawn}, grouped spawn: {groupedSpawn}"
  IO.println s!"executable saved target: {executableTarget}, tree orders: {executableTrees.count true}/{trees.length}"
  return if mismatched == 0 && identity && trees.all id && names && spawn && groupedSpawn &&
    executableTarget && executableTrees.all id then 0 else 1

end Tmuxspec.Server.Groups.Replay
