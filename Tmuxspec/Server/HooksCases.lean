import Tmuxspec.Server.AlertsThm
import Tmuxspec.Server.HooksThm
import Tmuxspec.Server.Formats

namespace Tmuxspec.Server.Queue.HookCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def given : Given := { Cases.given with catalog := Options.catalog }

def formatContext : Formats.Context :=
  { catalog := Options.catalog, convert := given.convert, environment := {} }

def base : Params :=
  { Cases.params with
    given := given
    literalCaller := true
    expand := fun _ st _ inv t vars input =>
      Formats.expandForWith formatContext st inv t vars input }

def putValue (st : State) (node : Options.Node) (name : String) (value : Options.Value) : State :=
  { st with options := Options.options_replace st.options node ⟨bytes name, value⟩ }

def defaultNumber (st : State) (node : Options.Node) (name : String) (n : Nat) : State :=
  putValue st node name (.scalar (.number n))

def optionFixture (st : State) : State :=
  let st := defaultNumber st .globalWindow "monitor-bell" 1
  let st := defaultNumber st .globalWindow "monitor-activity" 0
  let st := defaultNumber st .globalWindow "monitor-silence" 0
  let st := defaultNumber st .globalSession "bell-action" 1
  let st := defaultNumber st .globalSession "activity-action" 3
  let st := defaultNumber st .globalSession "silence-action" 3
  let st := putValue st .globalSession "after-rename-session" (.array [])
  let st := putValue st .globalSession "session-renamed" (.array [])
  let st := putValue st .globalSession "alert-bell" (.array [])
  let st := putValue st .globalSession "alert-activity" (.array [])
  putValue st .globalSession "alert-silence" (.array [])

def fixture : QState :=
  let original := Cases.state
  let window := original.windows.head!
  let first : Window :=
    { window with panes := window.panes.take 1, tiledZOrder := none, tiledOrderValid := by simp, focus := ⟨0, []⟩ }
  let second : Window :=
    { window with id := 1, name := bytes "noisy", panes := window.panes.drop 1, tiledZOrder := none, tiledOrderValid := by simp, focus := ⟨1, []⟩ }
  let session := original.sessions.head!
  let clients := [{ (Cases.client "A" (some 0)) with control := true }]
  let sessions := [{ session with name := bytes "main", attached := 1, links := [⟨0, 0⟩, ⟨1, 1⟩] }]
  let st := { original with clients, windows := [first, second], nextWindow := 2, sessions }
  ⟨optionFixture st, { capture := true, caller := some 0 }⟩

def fixtureExec (st : State) (data : QueueData) (prep : Prepared) (inv : Invocation) :
    Option (Step × QueueData) := do
  if let some result := monitorStep base st data prep then
    return result
  if let some result := hookShowStep base st data prep then
    return result
  let cmd ← prep.command.parsed
  let target : Options.Target := ⟨prep.target.session, prep.target.window, prep.target.pane⟩
  let step ← match prep.command.name with
    | name =>
      if [bytes "set-hook", bytes "set-option", bytes "set-window-option"].contains name then
        let result := Options.setOption given.convert given.catalog st.options target cmd
        some {
          state := { st with options := result.world }
          error := result.error
          status := if result.error.isSome then .error else .ok }
      else if [bytes "show-hooks", bytes "show-options"].contains name then
        let result := Options.showOptions given.convert given.catalog st.options target cmd
        some {
          state := st
          lines := result.lines
          error := result.error
          status := if result.error.isSome then .error else .ok }
      else if name == bytes "display-message" then
        let vars := (contextAt data prep.parent.context).formats
        let text := prep.command.args.head?.map valueText |>.getD []
        (Formats.expandForWith formatContext st inv prep.target vars text).map fun line =>
          { state := st, lines := [line] }
      else if name == bytes "rename-session" then some (Sessions.renameSession given st inv cmd)
      else if let some step := alertCommand base st prep then some step
      else if name == bytes "select-window" then some (Sessions.navigationRaw given st inv cmd name)
      else if name == bytes "kill-session" && prep.command.has 'C' then some { state := st }
      else none
  let occurrences := (Events.lifecycleEvents given st inv cmd step).getD []
  return stageCommandEvents base st data prep step occurrences

def params : Params :=
  { base with execQueued := some fixtureExec }

def drive (q : QState) (text : String) : Result :=
  let q := { q with queue := { q.queue with replies := [], output := [], notices := [] } }
  runText params q (some 0) (bytes text)

def lines (r : Result) : List Bytes :=
  (Cases.queueOf r).replies.filterMap fun (_, reply) =>
    match reply with
    | .ok line => some line
    | .error message => message

def continueWith (r : Result) (text : String) : Result :=
  match r with
  | .done q | .blocked q => drive q text
  | other => other

def input (r : Result) (event : Alerts.Input) : Result :=
  match r with
  | .done q =>
    let q := { q with queue := { q.queue with replies := [], output := [], notices := [] } }
    runInput params q event
  | other => other

def namedEvent : Result :=
  drive fixture
    "set-hook -g @x 'display -p \"E:#{hook}:#{hook_event}:#{hook_session}:#{hook_window}:#{hook_window_index}:#{hook_pane}\"'"

example : lines (continueWith namedEvent "set-hook -E @x") =
    [bytes "E:@x:@x:$0:@0:0:%0"] := by decide +kernel
example : lines (continueWith namedEvent "set-hook -R @x") =
    [bytes "E:@x:::::"] := by decide +kernel
example : lines (drive fixture "set-option -g @plain 'display -p unexpected'; set-hook -E @plain") =
    [] := by decide +kernel
example : lines (drive fixture "set-hook -E session-renamed") =
    [bytes "event name must start with @"] := by decide +kernel
example : lines (drive fixture "set-hook -E @x extra") =
    [bytes "too many arguments"] := by decide +kernel
example : lines (drive fixture "set-hook -E") =
    [bytes "missing argument"] := by decide +kernel
example : lines (drive fixture "set-hook -R @unknown") = [] := by decide +kernel
example : lines (drive fixture "set-hook -g @self 'display -p once; set-hook -E @self'; set-hook -E @self") =
    [bytes "once"] := by decide +kernel
example : lines (drive fixture
    "set-hook -g @cycle 'display -p first; set-hook -g @cycle \"display-message -p second\"; set-hook -R @cycle'; set-hook -R @cycle") =
    ["first", "second"].map bytes := by decide +kernel

example : (Cases.queueOf (drive fixture "set-hook -U session-renamed")).notices.any
    (fun (_, line) => line == bytes "parse error: command set-hook: unknown flag -U") =
    true := by decide +kernel

def loop : Result :=
  runText { params with fuel := 18 } fixture (some 0)
    (bytes "set-hook -g @cycle 'set-hook -R @cycle'; set-hook -R @cycle")

example : Cases.isExhausted loop = true := by decide +kernel

def hookCommandField : Result :=
  drive fixture "set-hook -g after-rename-session 'display -p \"#{command}|#{hook}|#{hook_flag_t}\"'; rename-session -t main renamed"

example : lines hookCommandField = [bytes "rename-session|after-rename-session|main"] := by decide +kernel

def renamed : Result :=
  drive fixture
    "set-hook -g after-rename-session[4] 'display -p array4'; set-hook -g after-rename-session[1] 'display -p array1'; set-hook -g session-renamed 'display -p \"renamed:#{hook_session_name}\"'; rename-session fresh; display -p tail"

def monitored : Result :=
  drive fixture
    "set-hook -g -B '@watch::#{session_name}' 'display -p \"watch:#{hook_last}:#{hook_value}\"'"

example : lines (continueWith monitored "show-hooks -gB @watch") =
    [bytes "@watch::#{session_name}"] := by decide +kernel
example : lines (input monitored (.tick 1)) = [] := by decide +kernel
def watchChanged : Result :=
  input (continueWith (input monitored (.tick 1)) "rename-session fresh") (.tick 1)
example : lines watchChanged = [bytes "watch:main:fresh"] := by decide +kernel
example : lines (continueWith watchChanged "show-hooks -gB -F '#{hook_fire_count}' @watch") =
    [bytes "1"] := by decide +kernel
example : lines (input watchChanged (.tick 1)) = [] := by decide +kernel
example : lines (continueWith monitored "set-hook -guB @watch; show-hooks -gB @watch") =
    [] := by decide +kernel
example : lines (continueWith monitored "set-hook -guB @watch; show-options -gv @watch") =
    [bytes "display -p \"watch:#{hook_last}:#{hook_value}\""] := by decide +kernel
example : lines (drive fixture "set-hook -g -B bad") =
    [bytes "invalid subscription: bad"] := by decide +kernel
example : lines (drive fixture "set-hook -g -B 'watch::foo'") =
    [bytes "monitor hook name must start with @"] := by decide +kernel
example : lines (drive fixture "set-hook -g -B '@watch::foo' x y") =
    [bytes "too many arguments"] := by decide +kernel
example : lines (drive fixture "show-hooks -gB @watch") =
    [bytes "invalid option: @watch"] := by decide +kernel

def flags : String :=
  "display -pt :1 '#{window_activity_flag}:#{window_bell_flag}:#{window_silence_flag}:#{session_alerts}:#{window_flags}:#{window_raw_flags}'"

def armed : Result :=
  drive fixture
    "set-option -gw monitor-activity on; set-hook -g alert-activity 'display -p \"active:#{hook_session}:#{hook_window}:#{hook_window_index}\"'; set-hook -g alert-bell 'display -p \"bell:#{hook_window}:#{hook_window_index}\"'; set-hook -g alert-silence 'display -p \"silent:#{hook_window}\"'"

def didActivity : Result := input armed (.activity 1)
def didBell : Result := input didActivity (.bell 1)
def didSilence : Result :=
  input (continueWith didBell "set-option -gw monitor-silence 1") (.tick 1)

example : lines didActivity = [bytes "active:$0:@1:1"] := by decide +kernel
example : lines (continueWith didActivity flags) = [bytes "1:0:0:1#:##:#"] := by decide +kernel
example : lines (input didActivity (.activity 1)) = [] := by decide +kernel
example : lines didBell = [bytes "bell:@1:1"] := by decide +kernel
example : lines (continueWith didBell flags) = [bytes "1:1:0:1#!:##!:#!"] := by decide +kernel
example : lines (input didBell (.bell 1)) = [bytes "bell:@1:1"] := by decide +kernel
example : lines (continueWith (continueWith didBell "kill-session -C") flags) =
    [bytes "0:0:0:::"] := by decide +kernel
example : lines (continueWith (continueWith didBell "set-option -gw monitor-activity off; next-window -a") flags) =
    [bytes "0:0:0::*:*"] := by decide +kernel
example : lines (drive fixture "next-window -a") =
    [bytes "no next window"] := by decide +kernel
example : lines (input (continueWith armed "set-option -g bell-action none") (.bell 1)) =
    [] := by decide +kernel
example : lines (continueWith
    (input (continueWith armed "set-option -g bell-action none") (.bell 1)) flags) =
    [bytes "0:1:0:1!:!:!"] := by decide +kernel
example : lines (input (continueWith armed "set-option -gw monitor-activity off") (.activity 1)) =
    [] := by decide +kernel

def exitRun (pid status : Nat) (retained : Bool) : Result :=
  let q := fixture
  let second := q.state.windows[1]!
  let pane := { second.panes.head! with id := pid }
  let second := { second with panes := [pane], tiledZOrder := none, tiledOrderValid := by simp, focus := ⟨pid, []⟩ }
  let st := replaceWindow q.state second
  let key := if retained then "pane-died" else "pane-exited"
  let label := if retained then "died" else "exited"
  let text := bytes ("display -p \"" ++ label ++ ":#{hook_pane}:#{hook_exit_status}:#{hook_exit_success}\"")
  let st := putValue st .globalWindow key (.array [(.index 0, .command text)])
  let event := Hooks.paneExit given st pid (.code status) retained
  let next := if retained then st else
    { (removeWindow st second.id) with sessions := st.sessions.map fun s =>
        { s with links := s.links.filter (·.window != second.id) } }
  runEvents params { q with state := next } event.toList

example : lines (exitRun 3 7 true) = [bytes "died:%3:7:0"] := by decide +kernel
example : lines (exitRun 4 0 false) = [bytes "exited:%4:0:1"] := by decide +kernel

def historyBell : Result :=
  input (drive fixture
    "select-window -t :1; select-window -t :0; set-option -g bell-action none") (.bell 1)

example : lines historyBell = [] := by decide +kernel
example : lines (continueWith historyBell flags) = [bytes "0:1:0:1!:!-:!-"] := by decide +kernel
example : lines (continueWith (continueWith historyBell "kill-session -C") flags) =
    [bytes "0:0:0::-:-"] := by decide +kernel

def shared : Result :=
  let st := fixture.state
  let peer : Session := { id := 1, name := bytes "peer", current := 0, links := [⟨0, 0⟩, ⟨5, 1⟩] }
  let state := { st with sessions := st.sessions ++ [peer], nextSession := 2 }
  runInput params { fixture with state } (.bell 1)

def sharedFlags : String :=
  "display -pt main:1 '#{window_bell_flag}'; display -pt peer:5 '#{window_bell_flag}'"

example : lines (continueWith shared sharedFlags) = ["1", "1"].map bytes := by decide +kernel
example : lines (continueWith (continueWith shared "select-window -t main:1") sharedFlags) =
    ["0", "0"].map bytes := by decide +kernel

end Tmuxspec.Server.Queue.HookCases
