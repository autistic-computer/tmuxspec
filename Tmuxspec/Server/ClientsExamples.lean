import Tmuxspec.Server.Clients
import Tmuxspec.Server.BaseExample
import Tmuxspec.Parse.Args

namespace Tmuxspec.Server.Clients

open Parse (bytes)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

def clientFixtureGiven : Given :=
  let session : Options.Row := { (default : Options.Row) with session := true, type := .number }
  let window : Options.Row := { (default : Options.Row) with window := true, type := .number }
  { workedGiven with
    catalog := ⟨#[
      { session with name := bytes "detach-on-destroy", defaultNum := 1 },
      { session with name := bytes "destroy-unattached" },
      { window with name := bytes "window-size", defaultNum := 3 }
    ], []⟩
    latestWindowClient := fun id => if id == 0 then some (bytes "ada") else none }

def ada : Client := { name := bytes "ada", session := some 0, activity := 3 }

def bea : Client := { name := bytes "bea", session := some 1, activity := 1, created := 2 }

def cam : Client := { name := bytes "cam", session := some 0, activity := 2, created := 1 }

def jade : Client := { name := bytes "jade" }

def movedAda : Client := { ada with session := some 1, lastSession := some 0 }

def fixture (clients : List Client := [bea, ada, cam]) : State :=
  recount { workedState with clients }

def two : State := fixture [ada, bea]

def three : State := fixture

def command (args : List String) : Option Parse.Cmd :=
  (Parse.parseCmd Parse.table 0 0 (args.map (Parse.Value.text ∘ bytes))).toOption

def invoke (st : State) (i : Option Nat) (args : List String) : Option Step := do
  let cmd ← command args
  run clientFixtureGiven st { client := i } cmd

def view (st : State) (i : Option Nat) (args : List String) :
    Option (Status × List Bytes × Option Bytes × List Client) :=
  (invoke st i args).map (fun step => (step.status, step.lines, step.error, step.state.clients))

def yes (clients : List Client) (lines : List String := []) :
    Option (Status × List Bytes × Option Bytes × List Client) :=
  some (.ok, lines.map bytes, none, clients)

def no (clients : List Client) (message : String) :
    Option (Status × List Bytes × Option Bytes × List Client) :=
  some (.error, [], some (bytes message), clients)

def beyond (clients : List Client) (reason : String) :
    Option (Status × List Bytes × Option Bytes × List Client) :=
  some (.outside (bytes reason), [], none, clients)

example : view two (some 0) ["switch-client", "-t", "peer", "-E"] = yes [movedAda, bea] := by decide +kernel
example :
    let st := Sessions.putOption two (.session 0) "destroy-unattached" (.number 1)
    let step := invoke st (some 0) ["switch-client", "-t", "peer", "-E"]
    step.map Step.status = some .ok ∧
      step.map (fun r => r.state.clients) = some [{ movedAda with lastSession := none }, bea] ∧
      step.map (fun r => r.state.sessions.map (fun s => (s.id, s.attached))) = some [(1, 2)] ∧
      step.map Step.events = some (["client-session-changed", "session-closed", "window-unlinked"].map bytes) :=
  by decide +kernel

def unattachedGrouped (mode : Int) : State :=
  let group := some (bytes "group")
  let peer := { workedPeer with group := group }
  let (id, st) := freshSession two
  let st := replaceSession st peer
  let st := insertSession st { peer with id, name := bytes "peer-idle", groupPosition := 1 }
  let st := recount { st with options := Options.addSession st.options id }
  Sessions.putOption st .globalSession "destroy-unattached" (.number mode)

example :
    let args := ["switch-client", "-t", "peer", "-E"]
    let kept := invoke (unattachedGrouped 2) (some 0) args
    let removed := invoke (unattachedGrouped 3) (some 0) args
    kept.map (fun r => (r.status, r.state.sessions.map Session.id, r.state.clients)) =
      some (.ok, [0, 1], [movedAda, bea]) ∧
    removed.map (fun r => (r.status, r.state.sessions.map Session.id, r.state.clients)) =
      some (.ok, [1], [{ movedAda with lastSession := none }, bea]) := by decide +kernel

example :
    let row : Options.Row := { (default : Options.Row) with
      name := bytes "renumber-windows", session := true, type := .number }
    let g := { workedGiven with catalog := ⟨#[row], []⟩ }
    let st := Sessions.putOption workedState (.session 0) "renumber-windows" (.number 1)
    let session := Sessions.insertLink (Sessions.insertLink (workedSession 0 "name" 0 0 0) ⟨1, 1⟩) ⟨2, 2⟩
    let dropped := Panes.dropLinks session (·.index != 2)
    let order := fun s => (Sessions.sessionLinkOrder s).map Winlink.window
    dropped.map order = some [1, 0] ∧
      (dropped.map fun s => order (Panes.renumberLinks g st s).1) = some [0, 1] := by decide +kernel

example : view two (some 0) ["switch-client", "-t", "name"] = yes [ada, bea] := by decide +kernel
example : view two (some 0) ["switch-client", "-n"] = yes [movedAda, bea] := by decide +kernel
example : view two (some 0) ["switch-client", "-p"] = yes [movedAda, bea] := by decide +kernel
example : view two (some 0) ["switch-client", "-l"] = no [ada, bea] "can't find last session" := by decide +kernel
example : view (fixture [movedAda, bea]) (some 0) ["switch-client", "-l"] =
    yes [{ ada with lastSession := some 1 }, bea] := by decide +kernel
example : view two (some 0) ["switch-client", "-T", "prefix"] =
    yes [{ ada with keyTable := bytes "prefix" }, bea] := by decide +kernel
example : view two (some 0) ["switch-client", "-T", "bad"] =
    no [ada, bea] "table bad doesn't exist" := by decide +kernel
example : view two (some 0) ["switch-client", "-T", "prefix", "-O", "bad"] =
    yes [{ ada with keyTable := bytes "prefix" }, bea] := by decide +kernel
example : view two (some 0) ["switch-client", "-O", "bad"] =
    no [ada, bea] "invalid sort order" := by decide +kernel
example : view two (some 0) ["switch-client", "-r", "-t", "peer"] =
    yes [{ movedAda with flags := [bytes "read-only", bytes "ignore-size"] }, bea] := by decide +kernel
example : view two (some 0) ["switch-client", "-r", "-T", "bad"] =
    no [{ ada with flags := [bytes "read-only", bytes "ignore-size"] }, bea] "table bad doesn't exist" := by decide +kernel
example : view two (some 0) ["switch-client", "-c", "bea:", "-t", "name"] =
    yes [ada, { bea with session := some 0, lastSession := some 1 }] := by decide +kernel
example : view two (some 0) ["switch-client", "-c", "missing:", "-n"] =
    no [ada, bea] "can't find client: missing" := by decide +kernel
example : view two (some 0) ["switch-client", "-t", "peer:3.0", "-Z"] = yes [movedAda, bea] := by decide +kernel
example : view (fixture [jade]) none ["switch-client", "-n"] = no [jade] "no current client" := by decide +kernel
example : view (fixture [jade]) (some 0) ["attach-session", "-t", "peer"] =
    yes [{ jade with session := some 1 }] := by decide +kernel
example : view (fixture [jade]) none ["attach-session", "-t", "missing"] =
    no [jade] "can't find session: missing" := by decide +kernel
example : view (fixture [jade]) (some 0) ["attach-session", "-t", "peer", "-f", "ignore-size,wait-exit"] =
    yes [{ jade with session := some 1, flags := [bytes "ignore-size", bytes "wait-exit"] }] := by decide +kernel
example : view two (some 0) ["attach-session", "-t", "name"] =
    yes [{ ada with lastSession := some 0 }, bea] := by decide +kernel
example : view two (some 0) ["attach-session", "-t", "peer", "-d"] = yes [movedAda] := by decide +kernel
example : view two (some 0) ["attach-session", "-t", "peer", "-x"] = yes [movedAda] := by decide +kernel
example :
    let step := invoke two (some 0)
      ["new-session", "-A", "-s", "peer", "-c", "/newdir", "-e", "FOO=ignored", "-E", "-D", "-d", "-P"]
    step.map Step.status = some .ok ∧ step.map Step.lines = some [] ∧
      (step.map (·.state.clients)) = some [movedAda] ∧
      (step.bind (fun s => sessionById s.state 1)).map Session.cwd = some (bytes "/newdir") ∧
      (step.bind (fun s => sessionById s.state 1)).map Session.environment = some [] := by decide +kernel
example :
    view two none ["new-session", "-A", "-s", "peer", "-d"] =
      no [ada, bea] "open terminal failed: not a terminal" := by decide +kernel
example :
    let st := fixture [{ jade with environment := [(bytes "DISPLAY", bytes ":9")] }]
    let update : Options.Entry :=
      ⟨bytes "update-environment", .array [(.index 0, .string (bytes "DISPLAY"))]⟩
    let st := { st with options := Options.options_replace st.options .globalSession update }
    let args := ["new-session", "-A", "-s", "peer", "-c", "/newdir", "-e", "FOO=ignored"]
    let step := (command args).bind (run clientFixtureGiven st { client := some 0 })
    step.map Step.status = some .ok ∧
      (step.bind (fun s => s.state.clients[0]?.bind Client.session)) = some 1 ∧
      (step.bind (fun s => sessionById s.state 1)).map Session.environment =
        some [(bytes "DISPLAY", some (bytes ":9"), false)] := by decide +kernel
example : view two (some 0) ["attach-session", "-t", "peer", "-r"] =
    yes [{ movedAda with flags := [bytes "read-only", bytes "ignore-size"] }, bea] := by decide +kernel
example : view (fixture [{ jade with control := false }]) (some 0) ["attach-session", "-t", "peer"] =
    beyond [{ jade with control := false }] "attach terminal" := by decide +kernel
example : view two (some 0) ["detach-client"] = yes [bea] ["%exit"] := by decide +kernel
example : view two (some 0) ["detach-client", "-P"] = yes [bea] ["%exit"] := by decide +kernel
example : view two (some 0) ["detach-client", "-t", "bea"] = yes [ada] := by decide +kernel
example : view three (some 1) ["detach-client", "-a"] = yes [ada] := by decide +kernel
example : view three (some 1) ["detach-client", "-a", "-t", "bea"] = yes [bea] ["%exit"] := by decide +kernel
example : view three (some 1) ["detach-client", "-s", "name"] = yes [bea] ["%exit"] := by decide +kernel
example : view two (some 0) ["detach-client", "-s", "missing"] = yes [ada, bea] := by decide +kernel
example : view two (some 0) ["detach-client", "-E", "exit 0"] =
    beyond [ada, bea] "detach shell command" := by decide +kernel
example : view two (some 0) ["detach-client", "-E", ""] =
    yes [ada, bea] := by decide +kernel
example : view (fixture [jade]) none ["detach-client", "-t", "no"] =
    no [jade] "can't find client: no" := by decide +kernel
example : view three (some 1) ["list-clients", "-F", "#{client_name}:#{client_session}:#{line}"] =
    yes [bea, ada, cam] ["bea:peer:0", "ada:name:1", "cam:name:2"] := by decide +kernel
example : view three (some 1) ["list-clients", "-r", "-F", "#{client_name}"] =
    yes [bea, ada, cam] ["bea", "ada", "cam"] := by decide +kernel
example : view three (some 1) ["list-clients", "-O", "name", "-r", "-F", "#{client_name}"] =
    yes [bea, ada, cam] ["cam", "bea", "ada"] := by decide +kernel
example : view three (some 1) ["list-clients", "-O", "activity", "-F", "#{client_name}"] =
    yes [bea, ada, cam] ["ada", "cam", "bea"] := by decide +kernel
example : view three (some 1) ["list-clients", "-O", "creation", "-F", "#{client_name}"] =
    yes [bea, ada, cam] ["ada", "cam", "bea"] := by decide +kernel
example : view three (some 1) ["list-clients", "-t", "name", "-F", "#{line}:#{client_name}"] =
    yes [bea, ada, cam] ["1:ada", "2:cam"] := by decide +kernel
example : view three (some 1) ["list-clients", "-f", "#{==:#{client_name},bea}", "-F", "#{client_name}"] =
    yes [bea, ada, cam] ["bea"] := by decide +kernel
example : view two (some 0) ["list-clients", "-f", "0"] = yes [ada, bea] := by decide +kernel
example : view two (some 0) ["list-clients", "-O", "bad"] = no [ada, bea] "invalid sort order" := by decide +kernel
example : view two (some 0) ["list-clients", "-t", "peer"] =
    yes [ada, bea] ["bea: peer [80x unknown] (attached,focused,control-mode)"] := by decide +kernel
example : view two (some 0) ["refresh-client", "-C", "100x30"] =
    yes [{ ada with width := 100, height := 30, sizeChanged := true }, bea] := by decide +kernel
example : view two (some 0) ["refresh-client", "-C", "100,30"] =
    yes [{ ada with width := 100, height := 30, sizeChanged := true }, bea] := by decide +kernel
example : view two (some 0) ["refresh-client", "-C", "bad"] = no [ada, bea] "bad size argument" := by decide +kernel
example : view two (some 0) ["refresh-client", "-C", "0x30"] =
    no [ada, bea] "size too small or too big" := by decide +kernel
example : view two (some 0) ["refresh-client", "-C", "@0:91x31"] =
    yes [{ ada with windowSizeChanged := true, windowSizes := [(0, (91, 31))] }, bea] := by decide +kernel
example : view two (some 0) ["refresh-client", "-C", "@0:"] = yes [ada, bea] := by decide +kernel
example : view two (some 0) ["refresh-client", "-F", "wait-exit", "-f", "!wait-exit,no-output"] =
    yes [{ ada with flags := [bytes "no-output"] }, bea] := by decide +kernel
example : view two (some 0) ["refresh-client", "-f", "pause-after=4,new-layouts"] =
    yes [{ ada with flags := [bytes "pause-after", bytes "new-layouts"], pauseAge := 4000 }, bea] := by decide +kernel
example : view two (some 0) ["refresh-client", "-A", "%1:off", "-A", "%1:pause"] =
    yes [{ ada with paneStates := [(1, (true, true))] }, bea] ["%pause %1"] := by decide +kernel
example : view two (some 0) ["refresh-client", "-A", "%999:pause"] = yes [ada, bea] := by decide +kernel
example : view two (some 0) ["refresh-client", "-B", "view:%*:#{pane_id}"] =
    beyond [ada, bea] "subscription timer" := by decide +kernel
example : view two (some 0) ["refresh-client", "-B", "view:%*:#{pane_id}", "-B", "view"] =
    beyond [ada, bea] "subscription timer" := by decide +kernel
example : view (fixture [{ ada with subscriptions := [(bytes "view", (bytes "%*", bytes "#{pane_id}"))] }, bea])
    (some 0) ["refresh-client", "-B", "view"] = yes [ada, bea] := by decide +kernel
example : view two (some 0) ["refresh-client", "-S"] = beyond [ada, bea] "terminal redraw" := by decide +kernel
example : view two (some 0) ["refresh-client", "-L", "0"] =
    no [ada, bea] "adjustment too small" := by decide +kernel
example : view two (some 0) ["refresh-client", "-l"] = beyond [ada, bea] "terminal clipboard" := by decide +kernel
example : view two (some 0) ["list-commands", "-F", "#{command_list_name}/#{command_list_alias}", "detach"] =
    yes [ada, bea] ["detach-client/detach"] := by decide +kernel
example : view (fixture [{ ada with flags := [bytes "read-only"] }, bea]) (some 0)
    ["list-commands", "-F", "#{command_list_name}", "detach"] =
    yes [{ ada with flags := [bytes "read-only"] }, bea] ["detach-client"] := by decide +kernel
example : view two (some 0) ["list-commands", "-F", "", "detach"] = yes [ada, bea] := by decide +kernel
example : view two (some 0) ["list-commands", "nonesuch"] =
    no [ada, bea] "unknown command: nonesuch" := by decide +kernel
example : view two (some 0) ["start-server"] = yes [ada, bea] := by decide +kernel
example : view two (some 0) ["kill-server"] = yes [] ["%exit"] := by decide +kernel
def detachOnDestroy (st : State) : State :=
  Sessions.putOption st (.session 0) "detach-on-destroy" (.number 1)

example : view (detachOnDestroy two) (some 0) ["kill-session", "-t", "name"] =
    yes [bea] ["%exit"] := by decide +kernel
example : view (detachOnDestroy (fixture [{ ada with flags := [bytes "no-detach-on-destroy"] }, bea]))
    (some 0) ["kill-session", "-t", "name"] =
      yes [{ ada with session := some 1, flags := [bytes "no-detach-on-destroy"] }, bea] := by decide +kernel
example : view two (some 0) ["kill-session", "-C", "-f", "1"] =
    no [ada, bea] "-f only valid with -a" := by decide +kernel
example : view two (some 0) ["show-messages", "-T"] = yes [ada, bea] := by decide +kernel
example : view two (some 0) ["show-messages", "-J"] = beyond [ada, bea] "server jobs" := by decide +kernel
example : view two (some 0) ["lock-client"] = beyond [ada, bea] "lock-client" := by decide +kernel
example : view two (some 0) ["suspend-client"] = beyond [ada, bea] "suspend-client" := by decide +kernel


def fourthScene : State :=
  let st := fixture [ada, bea, cam]
  let alpha := { workedName with activity := 3 }
  let beta := { workedPeer with activity := 2 }
  let gamma := workedSession 2 "third" 4 0 1
  recount { st with sessions := [alpha, beta, gamma], clock := 3, nextSession := 3,
                    options := Options.addSession st.options 2 }

def nextRounds (st : State) (sort : String) (rounds : Nat) : State :=
  (List.range rounds).foldl (fun s _ =>
    ((invoke s (some 0) ["switch-client", "-n", "-O", sort]).map Step.state).getD s) st

example : (nextRounds fourthScene "activity" 3).clients.head?.bind Client.session = some 1 := by decide +kernel
example : (nextRounds fourthScene "name" 3).clients.head?.bind Client.session = some 0 := by decide +kernel

example : ((invoke two (some 0) ["refresh-client", "-C", "100x30"]).bind fun step =>
    step.state.windows.head?.map fun w => (w.layout.root.sx, w.layout.root.sy)) = some (100, 30) := by decide +kernel

example :
    let c := { ada with lastSession := some 1 }
    let st := fixture [c]
    let after := (Sessions.killSession clientFixtureGiven st { client := some 0 }
      ((command ["kill-session", "-t", "peer"]).getD default)).state
    after.clients = [c] ∧ (sessionById after 1).isNone = true := by decide +kernel


def twoSized : State :=
  fixture [ada, { bea with width := 90, height := 30, sizeChanged := true }]

def refreshSize (st : State) (mode : Int) (arg : String) : Option (Nat × Nat) := do
  let result ← invoke (Sessions.putOption st (.window 0) "window-size" (.number mode))
    (some 0) ["refresh-client", "-C", arg]
  if result.status != .ok then none
  else result.state.windows.head?.map fun w => (w.layout.root.sx, w.layout.root.sy)

example : refreshSize twoSized 0 "110x20" = some (110, 30) := by decide +kernel
example : refreshSize twoSized 1 "110x20" = some (90, 20) := by decide +kernel
example : refreshSize twoSized 0 "@0:85x22" = some (85, 22) := by decide +kernel
example : refreshSize twoSized 3 "110x20" = some (110, 20) := by decide +kernel

example :
    let c := { ada with session := none, lastSession := some 1 }
    let st := fixture [c]
    let after := (Sessions.killWindow clientFixtureGiven st {}
      ((command ["kill-window", "-t", "@0"]).getD default)).state
    after.clients = [c] ∧ (sessionById after 1).isNone = true := by decide +kernel

def replayWindow (id pane : Nat) : Window :=
  let layout := { Layout.init 80 24 with root := .pane pane 80 24 }
  { id := id, name := bytes "cat", layout := layout, focus := Focus.init layout, panes := [paneWithProcess workedGiven pane] }

def replayState (clients : List Client) : State :=
  recount { (fixture clients) with
    sessions := [workedSession 0 "s1" 0 0 1, workedSession 1 "s2" 0 1 2]
    windows := [replayWindow 0 0, replayWindow 1 1]
    clock := 3
    marked := none
    options := Options.addWindow workedState.options 1 }

example : view (replayState [ada]) none ["attach-session", "-t", "s2"] =
    no [ada] "open terminal failed: not a terminal" := by decide +kernel

example : view (replayState [ada]) (some 0) ["switch-client", "-T", "search"] =
    no [ada] "table search doesn't exist" := by decide +kernel

example :
    let st := recount { (replayState [ada, cam]) with sessions := [workedSession 0 "s" 0 0 1] }
    view st (some 0) ["list-clients", "-t", "@", "-F", "#{client_session}"] =
      yes [ada, cam] ["s", "s"] := by decide +kernel

def withHookName (name : String) : Given :=
  let hookToken := bytes "#{hook}"
  { clientFixtureGiven with
    expand := fun _ _ _ input => if input = hookToken then some (bytes name) else some input }

def hookLines (name : String) (args : List String) : Option (List Bytes) := do
  let cmd ← command args
  let result ← run (withHookName name) two { client := some 0 } cmd
  if result.status = .ok then some result.lines else none

example : hookLines "after-list-clients" ["list-commands", "-F", "X#{hook}X", "list-clients"] =
    some [bytes "Xafter-list-clientsX"] := by decide +kernel

example : hookLines "after-display-message" ["list-clients", "-t", "name", "-F", "X#{hook}X"] =
    some [bytes "Xafter-display-messageX"] := by decide +kernel

def callerFormat (st : State) (input : String) : Option Bytes :=
  let target := (sessionById st 0).map (Sessions.fromCurrent st)
  expandFor clientFixtureGiven st { client := some 0 } { target.getD default with pane := none } (bytes input)

example : callerFormat (fixture [{ jade with flags := [bytes "UTF-8"] }]) "#{client_flags}" =
    some (bytes "focused,control-mode,UTF-8") := by decide +kernel

example : (do
    let ro ← invoke (replayState [ada]) (some 0) ["attach-session", "-r"]
    let refreshed ← invoke ro.state (some 0) ["refresh-client", "-C", "90x30"]
    if refreshed.status = .ok then
      callerFormat refreshed.state "#{window_width}x#{window_height}|#{client_readonly}"
    else none) = some (bytes "90x30|1") := by decide +kernel

example : (do
    let st := replayState [ada]
    let ro ← invoke st (some 0) ["attach-session", "-r"]
    let killed ← invoke ro.state (some 0) ["kill-session", "-t", "s2"]
    return (killed.status, killed.lines, killed.state.sessions.map Session.id)) =
      some (.ok, [], [0]) := by decide +kernel

example : (do
    let st := replayState [{ ada with width := 100, height := 30, sizeChanged := true }]
    let cmd ← command ["switch-client", "-t", "s2"]
    let out ← runDetailed clientFixtureGiven st { client := some 0 } cmd
    let settled := (applyDeferredSizes out.change.state (out.recordSizes [])).1.state
    let width := fun state => (windowById state 1).map (·.layout.root.sx)
    return (out.status, width out.change.state, width settled)) =
      some (.ok, some 80, some 100) := by decide +kernel

end Tmuxspec.Server.Clients
