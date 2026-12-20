import Tmuxspec.Server.Sessions
import Tmuxspec.Server.Formats
import Tmuxspec.Server.BaseExample

namespace Tmuxspec.Server.Sessions.SpawnCases

open Parse (bytes)

def baseStore : Env.Store :=
  { global := Env.setValues ∅ [(Env.cstr "DISPLAY", Env.cstr ":old"), (Env.cstr "SHARED", Env.cstr "global")] }

def optionsFixture : Options.Catalog :=
  let row : Options.Row := default
  ⟨#[
    { row with
      name := bytes "default-shell", type := .string, session := true,
      defaultStr := some (bytes "/bin/sh") },
    { row with
      name := bytes "default-size", type := .string, session := true,
      defaultStr := some (bytes "80x24") },
    { row with name := bytes "base-index", type := .number, session := true },
    { row with
      name := bytes "update-environment", type := .string, session := true, isArray := true,
      defaultArr := some [bytes "DISPLAY"] },
    { row with name := bytes "automatic-rename", type := .flag, window := true, defaultNum := 1 }
  ], []⟩

def observed (socket : String) (pid : Int) (home : String) : Given :=
  let base := {workedGiven with catalog := optionsFixture}
  let server : Env.SessionEnvArgs := ⟨Env.cstr "tmux-256color", Env.cstr tmuxVersion, Env.cstr socket, pid, false, false⟩
  let args : Env.PaneEnvArgs := {
    server, defaultPath := Env.cstr "/usr/bin:/bin",
    defaultShell := Env.cstr "/bin/sh", fallbackShell := Env.cstr "/bin/sh",
    executableShell := (· == bytes "/bin/sh") }
  { base with
    spawnEnvironment := some (baseStore, args)
    directoryExists := fun path => ["/", home, home ++ "/work", home ++ "/work/child"].any (fun d => bytes d == path)
    expand := fun st inv target text => Formats.expandForWith
      { catalog := optionsFixture, convert := base.convert, environment := baseStore }
      st inv target inv.formatLocals text }

def caller (home : String) : Invocation :=
  { callerDirectory := some (bytes (home ++ "/work")), callerHome := some (bytes home),
    callerEnvironment := some ([("DISPLAY", ":9"), ("PATH", "/bin:/usr/bin")].map (fun (k, v) => (bytes k, bytes v))) }

def run (g : Given) (st : State) (inv : Invocation) (argv : List String) : Step :=
  match Parse.parseCmd Parse.table 0 0 (argv.map (Parse.Value.text ∘ bytes)) with
  | .ok cmd =>
    ((command (entryName cmd)).map (fun run => run g st inv cmd)).getD (outside st "session command")
  | .error error => failure st (some error)

def newSessionArgs (home : String) : List String :=
  ["new-session", "-ds", "a", "-c", home ++ "/work", "-e", "SHARED=session", "-e", "LOCAL=yes"]

def newWindowArgs (directory : String) (argv : List String := []) : List String :=
  ["new-window", "-d", "-t", "a:1", "-c", directory, "-e", "SHARED=window",
    "-e", "TMUX_PANE=%99", "-e", "TERM=vt100", "-e", "SHELL=/fake", "-e", "PATH=/fake"] ++ argv

def names : List (List String) :=
  [["new-session", "-ds", "café\\a", "-n", "東京", "-P", "-F", "#{session_name}|#{window_name}"],
    ["new-window", "-dn", "snow☃", "-t", ":1", "-P", "-F", "#{window_name}"],
    ["rename-session", "åb.c:d"],
    ["rename-window", "é🤍"],
    ["list-sessions", "-F", "#{session_name}"],
    ["list-windows", "-a", "-F", "#{session_name}|#{window_name}"]]

def invalidNames : List (List String × String) :=
  [(["new-session", "-ds", "bad\n"], "invalid session name: bad\n"),
   (["new-window", "-dn", "bad\x07"], "invalid window name: bad\x07"),
   (["rename-session", "bad\x7f"], "invalid session name: bad\x7f"),
   (["rename-window", "bad\t"], "invalid window name: bad\t")]

def nameSteps (g : Given) (home : String) : List Step :=
  let start := Server.initial g workedStartup
  (names.scanl (fun step argv => run g step.state (caller home) argv) (ok start)).drop 1

def pickedEnvironment (spawn : Option SpawnObservation) : List (Bytes × Option Bytes) :=
  ["DISPLAY", "LOCAL", "PATH", "PWD", "SHARED", "SHELL", "TERM", "TMUX", "TMUX_PANE"].map fun key =>
    (bytes key, spawn.bind (fun observation => observation.environment.lookup (bytes key)))

def createdPane (step : Step) (id : Nat) : Pane :=
  ((paneById step.state id).map Prod.snd).getD default

def windowObservation (g : Given) (st : State) (inv : Invocation) (argv : List String)
    (step : Step) (id : Nat) : Option SpawnObservation := do
  let cmd ← (Parse.parseCmd Parse.table 0 0 (argv.map (Parse.Value.text ∘ bytes))).toOption
  let s ← sessionByName st (bytes "a")
  let (_, pane) ← paneById step.state id
  let request := newWindowRequest g st st inv cmd s (some 1) none (some pane.startPath)
  observeSpawn g st s request id

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
example :
    let g := observed "/test/socket" 17 "/test"
    let inv := caller "/test"
    let start := Server.initial g workedStartup
    let first := run g start inv (newSessionArgs "/test")
    let windowArgs := newWindowArgs "#{session_path}/child"
    let fallbackArgs := newWindowArgs "/missing"
    let second := run g first.state inv windowArgs
    let fallback := run g first.state inv fallbackArgs
    let pane := createdPane second 1
    let process := windowObservation g first.state inv windowArgs second 1
    first.state.sessions.map Session.cwd = [bytes "/test/work"] ∧
    (first.state.sessions.head?.bind (fun s => s.environment.lookup (bytes "DISPLAY"))) =
      some (some (bytes ":9"), false) ∧
    second.state.sessions.map Session.environment = first.state.sessions.map Session.environment ∧
    pane.startPath = bytes "/test/work/child" ∧
    process.map SpawnObservation.path = some (bytes "/test/work/child") ∧
    (createdPane fallback 1).startPath = bytes "/missing" ∧
    (windowObservation g first.state inv fallbackArgs fallback 1).map SpawnObservation.path =
      some (bytes "/test") ∧
    pickedEnvironment process =
      [("DISPLAY", ":9"), ("LOCAL", "yes"), ("PATH", "/bin:/usr/bin"),
       ("PWD", "/test/work/child"), ("SHARED", "window"), ("SHELL", "/bin/sh"),
       ("TERM", "vt100"), ("TMUX", "/test/socket,17,0"), ("TMUX_PANE", "%1")].map
        (fun (k, v) => (bytes k, some (bytes v))) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
example :
    let g := observed "/test/socket" 17 "/test"
    let inv := caller "/test"
    let start := Server.initial g workedStartup
    let alpha := run g start inv ["new-session", "-ds", "alpha"]
    let beta := run g alpha.state inv ["new-session", "-ds", "beta", "-c", "/#{?session_name,tmp,usr}"]
    (sessionByName beta.state (bytes "beta")).map Session.cwd = some (bytes "/usr") ∧
    (paneById beta.state 1).map (fun (_, pane) => pane.startPath) = some (bytes "/tmp") := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
example :
    let g := observed "/test/socket" 17 "/test"
    let steps := nameSteps g "/test"
    steps.map Step.lines = [[bytes "café\\\\a|東京"], [bytes "snow☃"], [], [], [bytes "åb.c:d"],
      [bytes "åb.c:d|é🤍", bytes "åb.c:d|snow☃"]] ∧
    steps.all (fun s => s.status == .ok) = true ∧
    let st := (steps.getLast?.getD (ok (Server.initial g workedStartup))).state
    invalidNames.all (fun (argv, diagnostic) =>
      let step := run g st (caller "/test") argv
      step.status == .error && step.error == some (bytes diagnostic)) = true := by decide +kernel

end Tmuxspec.Server.Sessions.SpawnCases
