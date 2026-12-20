import Tmuxspec.Server.ExecNetThm
import Tmuxspec.Server.HooksThm

namespace Tmuxspec.Server.Witness

open Parse (bytes)
open Tmuxspec.Server

mutual
  def fastCommands (ops : Parse.BuildOps) (ctx : Parse.Ctx) (noAlias : Bool)
      (cursor : Parse.Build.Cursor) (current : Option Parse.Build.Group)
      (raw : List Parse.RawCommand) : Nat → Parse.Build.Result (List Parse.Cmd × Parse.Build.Cursor)
    | 0 => Parse.Build.commands ops ctx noAlias cursor current raw
    | fuel + 1 =>
      match raw with
      | [] => .ok ([], if current.isSome then Parse.Build.allocate cursor else cursor)
      | (line, args) :: rest => do
        let (group, cursor) :=
          match current with
          | some group =>
            if ctx.flags.oneGroup || group.line == line then (group, cursor)
            else
              let cursor := Parse.Build.allocate cursor
              (⟨line, cursor.nextGroup⟩, Parse.Build.allocate cursor)
          | none => (⟨line, cursor.nextGroup⟩, Parse.Build.allocate cursor)
        let (first, cursor) ← fastCommand ops ctx noAlias { cursor with line } group.id args fuel
        let (rest, cursor) ← fastCommands ops ctx noAlias cursor (some group) rest fuel
        return (first ++ rest, cursor)

  def fastCommand (ops : Parse.BuildOps) (ctx : Parse.Ctx) (noAlias : Bool)
      (cursor : Parse.Build.Cursor) (group : Nat) (args : List Parse.RawArg) :
      Nat → Parse.Build.Result (List Parse.Cmd × Parse.Build.Cursor)
    | 0 => Parse.Build.command ops ctx noAlias cursor group args
    | fuel + 1 => do
      if _enabled : noAlias = false then
        match args with
        | .text name :: suffix =>
          if let some rhs := Parse.Build.aliasFor ctx name then
            let parsed := ops.parseText cursor.env rhs
            if let some error := parsed.error then
              return ← .error
                (Parse.Build.atLine ctx (Parse.Build.aliasLine ctx cursor.line error.line) error.message,
                  parsed.env)
            let raw := Parse.Build.appendSuffix suffix (Parse.Build.rebaseCommands ctx cursor.line parsed.commands)
            let (built, cursor) ← fastCommands ops ctx true (Parse.Build.allocate { cursor with env := parsed.env })
              none raw fuel
            return (built.map (Parse.Build.setGroup group), cursor)
        | _ => return ([], Parse.Build.allocate cursor)
      let (values, cursor) ← fastArguments ops ctx noAlias cursor args fuel
      match ops.parseCmd cursor.line group values with
      | .error message => .error (Parse.Build.atLine ctx cursor.line message, cursor.env)
      | .ok cmd => .ok ([Parse.Build.setGroup group cmd], Parse.Build.allocate cursor)

  def fastArguments (ops : Parse.BuildOps) (ctx : Parse.Ctx) (noAlias : Bool)
      (cursor : Parse.Build.Cursor) (args : List Parse.RawArg) :
      Nat → Parse.Build.Result (List Parse.Value × Parse.Build.Cursor)
    | 0 => Parse.Build.arguments ops ctx noAlias cursor args
    | fuel + 1 =>
      match args with
      | [] => .ok ([], cursor)
      | .text text :: rest => do
        let (values, cursor) ← fastArguments ops ctx noAlias cursor rest fuel
        return (.text text :: values, cursor)
      | .block raw :: rest => do
        let (nested, cursor) ← fastCommands ops ctx noAlias (Parse.Build.allocate cursor) none raw fuel
        let (values, cursor) ← fastArguments ops ctx noAlias cursor rest fuel
        return (.block nested :: values, cursor)
end

def fastBuilder (fuel : Nat) : Queue.Builder :=
  fun ctx env firstGroup raw =>
    fastCommands (Parse.buildOps ctx) ctx ctx.flags.noAlias ⟨env, ctx.firstLine, firstGroup⟩ none raw fuel

def witnessCatalog : Options.Catalog :=
  let rows : List (String × Nat) :=
    [ ("after-split-window", 218), ("alert-bell", 222), ("automatic-rename", 114),
      ("base-index", 55), ("bell-action", 56), ("default-shell", 58), ("default-size", 59),
      ("monitor-bell", 139), ("monitor-silence", 140), ("pane-base-index", 144),
      ("pane-border-status", 148), ("renumber-windows", 76), ("status", 81),
      ("update-environment", 104), ("visual-bell", 106), ("window-size", 171) ]
  let selected := rows.filterMap fun (name, index) =>
    Options.catalog.rows[index]?.filter (fun row => row.name == bytes name)
  { rows := selected.toArray, renames := [] }

def witnessParams : Exec.Params :=
  { catalog := witnessCatalog, keyDefaults := {} }

def splitHookEntry : Options.Entry :=
  ⟨bytes "after-split-window",
    .array [(.index 0, .command (bytes "set-environment -g SPLIT_HOOK fired"))]⟩

def alertBellHookEntry : Options.Entry :=
  ⟨bytes "alert-bell",
    .array [(.index 0, .command (bytes "set-environment -g ALERT_BELL fired; source-file /rc"))]⟩

def editorLayout : Layout :=
  { Layout.init 80 24 with
    root := .node .lr 80 24 [.pane 0 40 24, .pane 1 39 24]
    next := 2 }

def sharedLayout : Layout :=
  { Layout.init 80 24 with
    root := .pane 2 80 24
    next := 3 }

def editorWindow : Window :=
  { id := 0
    name := bytes "editor"
    layout := editorLayout
    focus := ⟨0, [1]⟩
    panes := [{ id := 0, pid := 1, activePoint := 1 }, { id := 1, pid := 2, activePoint := 0 }] }

def sharedWindow : Window :=
  { id := 1
    name := bytes "shared"
    layout := sharedLayout
    focus := ⟨2, []⟩
    panes := [{ id := 2, pid := 3, activePoint := 0 }] }

def devSession : Session :=
  { id := 0
    name := bytes "dev"
    links := [⟨0, 0⟩, ⟨1, 1⟩, ⟨3, 1⟩]
    current := 0
    lastWindows := [1, 3]
    attached := 1
    created := 1
    activity := 1
    cwd := bytes "/work" }

def opsSession : Session :=
  { id := 1
    name := bytes "ops"
    links := [⟨0, 1⟩]
    current := 0
    lastWindows := []
    attached := 0
    created := 2
    activity := 2
    cwd := bytes "/work" }

def ctlClient : Client :=
  { name := bytes "ctl"
    session := some 0
    control := true
    flags := [bytes "UTF-8"]
    created := 3
    activity := 3
    uid := 0 }

def witnessOptions : Options.World :=
  { server := ⟨[]⟩
    globalSession := ⟨[
      ⟨bytes "base-index", .scalar (.number 0)⟩,
      ⟨bytes "bell-action", .scalar (.number 1)⟩,
      ⟨bytes "default-shell", .scalar (.string (bytes "/bin/sh"))⟩,
      ⟨bytes "default-size", .scalar (.string (bytes "80x24"))⟩,
      ⟨bytes "renumber-windows", .scalar (.number 0)⟩,
      ⟨bytes "status", .scalar (.number 1)⟩,
      ⟨bytes "visual-bell", .scalar (.number 0)⟩,
      ⟨bytes "@role", .scalar (.string (bytes "api"))⟩,
      splitHookEntry]⟩
    globalWindow := ⟨[
      ⟨bytes "automatic-rename", .scalar (.number 0)⟩,
      ⟨bytes "monitor-bell", .scalar (.number 1)⟩,
      ⟨bytes "monitor-silence", .scalar (.number 0)⟩,
      ⟨bytes "pane-base-index", .scalar (.number 0)⟩,
      ⟨bytes "pane-border-status", .scalar (.number 0)⟩,
      ⟨bytes "window-size", .scalar (.number 0)⟩]⟩
    sessions := [(0, ⟨[⟨bytes "status", .scalar (.number 0)⟩]⟩), (1, ⟨[alertBellHookEntry]⟩)]
    windows := [(0, ⟨[]⟩), (1, ⟨[]⟩)]
    panes := [⟨0, 0, ⟨[]⟩⟩, ⟨1, 0, ⟨[]⟩⟩, ⟨2, 1, ⟨[]⟩⟩] }

def witnessEnvironment : Env.Store :=
  { global := Env.environ_set ∅ (Env.cstr "EDITOR") (Env.cstr "nvim")
    sessions := Std.TreeMap.ofList
      [(0, Env.environ_set ∅ (Env.cstr "ENV") (Env.cstr "staging")), (1, ∅)] }

def witnessState : State :=
  { sessions := [devSession, opsSession]
    windows := [editorWindow, sharedWindow]
    clients := [ctlClient]
    marked := some ⟨0, 0, 0⟩
    nextSession := 2
    nextWindow := 2
    nextPane := 3
    nextActivePoint := 2
    clock := 3
    options := witnessOptions }

def witnessFull : Exec.Full :=
  { state := witnessState
    environment := witnessEnvironment
    buffers := {}
    keys := {} }

def witnessGiven : Given := Exec.given witnessParams witnessFull

def witnessInv : Invocation :=
  { client := some 0
    callerDirectory := some (bytes "/work")
    callerHome := some (bytes "/home/dev") }

def sourceFilePath : Bytes := bytes "/rc"

def sourceFileBody : Bytes := bytes "set-environment -g SOURCED yes\n"

def witnessQueueInputs : Exec.QueueInputs :=
  { files := [(sourceFilePath, sourceFileBody)]
    callers :=
      [(none, { directory := some (bytes "/work"), home := some (bytes "/home/dev") }),
       (some (bytes "ctl"), { directory := some (bytes "/work"), home := some (bytes "/home/dev") })] }

def witnessQueueState : Exec.QueueState := Exec.queued witnessFull

def witnessQState : Queue.QState := witnessQueueState.toQState

def witnessQueueParams : Queue.Params :=
  Exec.queueParams witnessParams witnessQueueInputs witnessFull

def directCmd (argv : List Bytes) : Parse.Cmd :=
  (Parse.parseCmd Parse.table 0 0 (argv.map Parse.Value.text)).toOption.getD default

def splitArgv : List Bytes := ["split-window", "-v", "-d", "-t", "%1"].map bytes
def splitText : Bytes := bytes "split-window -v -d -t %1"
def splitCmd : Parse.Cmd := directCmd splitArgv

def selectLayoutArgv : List Bytes := ["select-layout", "-t", "dev:0", "even-vertical"].map bytes
def selectLayoutText : Bytes := bytes "select-layout -t dev:0 even-vertical"
def selectLayoutCmd : Parse.Cmd := directCmd selectLayoutArgv

def killPaneArgv : List Bytes := ["kill-pane", "-t", "%1"].map bytes
def killPaneText : Bytes := bytes "kill-pane -t %1"
def killPaneCmd : Parse.Cmd := directCmd killPaneArgv

def newWindowArgv : List Bytes := ["new-window", "-d", "-t", "dev:2", "-n", "logs"].map bytes
def newWindowText : Bytes := bytes "new-window -d -t dev:2 -n logs"
def newWindowCmd : Parse.Cmd := directCmd newWindowArgv

def swapSameArgv : List Bytes := ["swap-pane", "-s", "%0", "-t", "%1"].map bytes
def swapSameText : Bytes := bytes "swap-pane -s %0 -t %1"
def swapSameCmd : Parse.Cmd := directCmd swapSameArgv

def swapAcrossArgv : List Bytes := ["swap-pane", "-s", "%0", "-t", "%2"].map bytes
def swapAcrossText : Bytes := bytes "swap-pane -s %0 -t %2"
def swapAcrossCmd : Parse.Cmd := directCmd swapAcrossArgv

def newSessionArgv : List Bytes :=
  ["new-session", "-d", "-s", "qa", "-n", "main", "-x", "80", "-y", "24"].map bytes
def newSessionCmd : Parse.Cmd := directCmd newSessionArgv

def moveWindowArgv : List Bytes := ["move-window", "-d", "-s", "dev:3", "-t", "dev:4"].map bytes
def moveWindowCmd : Parse.Cmd := directCmd moveWindowArgv

def moveWindowRenumberArgv : List Bytes := ["move-window", "-r", "-t", "dev"].map bytes
def moveWindowRenumberCmd : Parse.Cmd := directCmd moveWindowRenumberArgv

def killWindowArgv : List Bytes := ["kill-window", "-t", "dev:0"].map bytes
def killWindowCmd : Parse.Cmd := directCmd killWindowArgv

def alertBellInput : Alerts.Input := .bell 2

def waitForLockText : Bytes := bytes "wait-for -L gate; wait-for -L gate"

def waitForUnlockText : Bytes := bytes "wait-for -U gate"

def sourceFileText : Bytes := bytes "source-file /rc"

def userHookText : Bytes := bytes "set-hook -R @ping"

def exeScriptText : Bytes :=
  bytes "select-pane -m -t %0 ; set-option -g @ping \"set-environment -g PING_HOOK fired\" ; set-hook -R @ping ; source-file /rc ; wait-for -L gate ; wait-for -L gate"

def witnessExeRequests : List Exec.Request :=
  [ .caller none (some (bytes "/work")) (some (bytes "/home/dev")),
    .file sourceFilePath sourceFileBody,
    .run none (["new-session", "-d", "-s", "dev", "-n", "editor", "-x", "80", "-y", "24"].map bytes),
    .run none (["split-window", "-h", "-d", "-t", "dev:0"].map bytes),
    .run none (["new-window", "-d", "-t", "dev:1", "-n", "shared"].map bytes),
    .run none (["new-session", "-d", "-s", "ops", "-n", "tmp", "-x", "80", "-y", "24"].map bytes),
    .run none (["link-window", "-s", "dev:1", "-t", "ops:0", "-k"].map bytes),
    .client (bytes "ctl") (some 0),
    .caller (some 0) (some (bytes "/work")) (some (bytes "/home/dev")),
    .text (some 0) exeScriptText,
    .alert alertBellInput ]

def witnessExe : Exec.Exe :=
  witnessExeRequests.foldl (fun exe req => (Exec.step exe req).1) (Exec.boot witnessParams)

def displayText : Bytes := bytes "display-message -p hi"

def deadClientItem : Queue.Item :=
  { id := 0, context := 0, client := some 1, body := .callback .noop, phase := .fresh }

def deadClientQueueState : Exec.QueueState :=
  { witnessQueueState with
    queue := { witnessQueueState.queue with
      queues := [(some 1, [deadClientItem])]
      nextId := 1 } }

def termHookAEntry : Options.Entry :=
  ⟨bytes "@hook-a", .array [(.index 0, .command (bytes "set-hook -R @hook-b"))]⟩

def termHookBEntry : Options.Entry :=
  ⟨bytes "@hook-b", .array [(.index 0, .command (bytes "source-file /rc"))]⟩

def witnessTermOptions : Options.World :=
  { witnessOptions with
    globalSession := ⟨witnessOptions.globalSession.entries ++ [termHookAEntry, termHookBEntry]⟩ }

def witnessTermState : State :=
  { witnessState with options := witnessTermOptions }

def witnessTermFull : Exec.Full :=
  { witnessFull with state := witnessTermState }

def witnessTermGiven : Given :=
  Exec.given witnessParams witnessTermFull

def witnessTermHooks : List Bytes :=
  [bytes "@hook-a", bytes "@hook-b"]

def witnessTermCalls (a b : Bytes) : Prop :=
  a = bytes "@hook-a" ∧ b = bytes "@hook-b"

def witnessTermSourceTree : Queue.SourceTree :=
  { directories := [bytes "/", bytes "/work"]
    files := [(sourceFilePath, .ok sourceFileBody), (bytes "-", .ok [])] }

def witnessTermExecQueued (st : State) (q : Queue.QueueData) (prep : Queue.Prepared) (_ : Invocation) :
    Option (Step × Queue.QueueData) :=
  if prep.command.name == bytes "set-environment" && prep.command.has 'g' then
    match prep.command.args with
    | [.text name, .text val] =>
      let env' := { q.environment with
        global := Env.environ_set q.environment.global
          (Env.CStringBytes.ofBytes name) (Env.CStringBytes.ofBytes val) }
      some ({ state := st, status := .ok }, { q with environment := env', pendingHooks := some [] })
    | _ =>
      some ({ state := st, status := .error, error := some (bytes "usage") }, { q with pendingHooks := some [] })
  else
    some ({ state := st, status := .error, error := some (bytes "unsupported") }, { q with pendingHooks := some [] })

def witnessTermParams : Queue.Params :=
  { given := witnessTermGiven
    metadata := Queue.pinnedMetadata
    build := Queue.buildParsed
    sourceTree := some witnessTermSourceTree
    expand := fun _ _ _ _ _ _ text => some text
    cwd := fun _ _ => some (bytes "/work")
    shell := fun _ => some (0, [])
    chooseJob := fun ids => ids.head?
    literalCaller := true
    exec := fun _ _ _ => none
    execQueued := some witnessTermExecQueued }

def witnessTermItem : Queue.Item :=
  { id := 0
    client := some 0
    context := 0
    phase := .fresh
    body := .command (Queue.setHookRCmd (bytes "@hook-a")) }

def witnessTermQState : Queue.QState :=
  let base := (Exec.queued witnessTermFull).toQState
  { base with
    queue := { base.queue with
      queues := [(some 0, [witnessTermItem])]
      contexts := [(0, { control := true })]
      nextId := 1
      cfgFinished := true } }

def sigClient1 : Client :=
  { name := bytes "c1"
    session := none
    control := false
    flags := [bytes "UTF-8"]
    created := 4
    activity := 4
    uid := 0 }

def sigClient2 : Client :=
  { name := bytes "c2"
    session := none
    control := false
    flags := [bytes "UTF-8"]
    created := 5
    activity := 5
    uid := 0 }

def sigCyclicState : State :=
  { witnessState with clients := [ctlClient, sigClient1, sigClient2] }

def sigWaitCmd : Queue.Command :=
  { argv := [bytes "wait-for", bytes "gate"]
    group := 1
    line := 0
    args := [.text (bytes "gate")] }

def sigSignalCmd : Queue.Command :=
  { argv := [bytes "wait-for", bytes "-S", bytes "gate"]
    group := 2
    line := 0
    flags := [(Parse.Args.ascii 'S', { count := 1, values := [], missingFirst := false })]
    args := [.text (bytes "gate")] }

def sigFollow0Cmd : Queue.Command :=
  { argv := [bytes "display-message", bytes "-p", bytes "c0"]
    group := 1
    line := 0
    flags := [(Parse.Args.ascii 'p', { count := 1, values := [], missingFirst := false })]
    args := [.text (bytes "c0")] }

def sigFollow2Cmd : Queue.Command :=
  { argv := [bytes "display-message", bytes "-p", bytes "c2"]
    group := 3
    line := 0
    flags := [(Parse.Args.ascii 'p', { count := 1, values := [], missingFirst := false })]
    args := [.text (bytes "c2")] }

def sigW0 : Queue.Item :=
  { id := 1, client := some 0, context := 0, phase := .waiting, body := .command sigWaitCmd }

def sigF0 : Queue.Item :=
  { id := 2, client := some 0, context := 0, phase := .fresh, body := .command sigFollow0Cmd }

def sigItem : Queue.Item :=
  { id := 3, client := some 1, context := 1, phase := .fresh, body := .command sigSignalCmd }

def sigW2 : Queue.Item :=
  { id := 4, client := some 2, context := 2, phase := .waiting, body := .command sigWaitCmd }

def sigF2 : Queue.Item :=
  { id := 5, client := some 2, context := 2, phase := .fresh, body := .command sigFollow2Cmd }

def sigCyclicQState : Queue.QState :=
  let base := (Exec.queued { witnessFull with state := sigCyclicState }).toQState
  { base with
    queue := { base.queue with
      queues := [(some 0, [sigW0, sigF0]), (some 1, [sigItem]), (some 2, [sigW2, sigF2])]
      contexts := [(0, { control := true }), (1, {}), (2, {})]
      channels := [(bytes "gate", { waiters := [1, 4] })]
      nextId := 6
      cfgFinished := true } }

def sigCyclicParams : Queue.Params :=
  { given := Exec.given witnessParams { witnessFull with state := sigCyclicState }
    metadata := fun _ => {}
    time := fun _ => 3
    fuel := 10
    exec := fun st _ argv =>
      match argv with
      | [_, _, msg] => some { state := st, status := .ok, lines := [msg] }
      | _ => some { state := st, status := .ok } }

end Tmuxspec.Server.Witness
