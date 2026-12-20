import Tmuxspec.Server.PaneNotesFixture
import Tmuxspec.Server.SessionsSpawnCases

namespace Tmuxspec.Server.Exec.PaneNotesCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem case_new_window_keeps_spawn_size :
    let exe := notesSizedClients (notesCmds notesStart [
      notesSession, ["new-session", "-d", "-s", "s1", "-t", "s0"],
      ["set-window-option", "-g", "window-size", "largest"]
    ])
    let reply := (notesRun exe ["new-window", "-t", "s1", "-n", "w1", "cat", "-"] (some 1)).2
    noticesFor reply 0 = [
      bytes "%session-window-changed $1 @2", bytes "%unlinked-window-add @2",
      bytes "%window-add @0", bytes "%window-add @2"
    ] ∧ noticesFor reply 1 = [
      bytes "%session-window-changed $1 @2", bytes "%window-add @2",
      bytes "%window-add @0", bytes "%window-add @2"
    ] := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

theorem case_link_window_keeps_size_without_latest :
    let exe := notesSizedClients (notesCmds notesStart [
      notesSession, notesSession1, notesWindow1,
      ["set-window-option", "-g", "window-size", "latest"]
    ])
    let exe := (notesRun exe ["select-window", "-t", "s0:1"]).1
    let reply := (notesRun exe ["link-window", "-d", "-s", "s0:1", "-t", "s1:1"] (some 1)).2
    noticesFor reply 0 = [bytes "%window-add @2"] ∧ noticesFor reply 1 = [bytes "%window-add @2"] := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

theorem case_select_window_toggle_uses_queue_current :
    let exe := notesCmds notesStart [
      notesSession, notesSession1, ["new-window", "-d", "-t", "s1", "-n", "u1", "cat", "-"]
    ]
    let state := exe.queue.state
    let options := Options.options_replace state.options (.window 2)
      ⟨bytes "after-select-window", .array [(.index 0, .command (bytes "display-message -p fired"))]⟩
    let exe := notesAttach { exe with queue := { exe.queue with state := { state with options } } }
    let (exe, selected) := notesRun exe ["select-window", "-t", "s1:1"] (some 0)
    let reply := (notesRun exe ["select-window", "-T", "-t", "s1:1"] (some 0)).2
    notesView selected = some (.ok, [bytes "fired"], none) ∧ notesView reply = some (.ok, [], none) ∧
      asyncNotes reply = [(0, bytes "%session-window-changed $1 @1")] := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

def splitSpawnArgs : List String :=
  ["split-window", "-d", "-t", "s0:1.0", "-c", "#{window_index}", "-e", "BAR=first",
    "-e", "BAR=pane", "-P", "-F", "#{pane_start_path}", "cat", "-"]

theorem case_split_spawn_scope_and_environment :
    let exe := notesAttach (notesCmds notesStart [
      ["new-session", "-dEs", "s0", "-c", "/tmp/a"],
      ["new-window", "-dEt", "s0:1"]
    ])
    let (after, reply) := notesRun exe splitSpawnArgs (some 0)
    let given := { Sessions.SpawnCases.observed "/tmp/s" 1 "/tmp" with
      directoryExists := fun path => path == bytes "/tmp/a/0" }
    let observed := (Parse.parseCmd Parse.table 0 0 (splitSpawnArgs.map (Parse.Value.text ∘ bytes))).toOption.bind
      fun cmd => Panes.splitSpawnObservation given exe.full.state { client := some 0 } cmd
        { session := some 0 } exe.full.state.nextPane
    notesView reply = some (.ok, [bytes "/tmp/a/0"], none) ∧
    after.full.state.sessions.map Session.environment = exe.full.state.sessions.map Session.environment ∧
    observed.map Sessions.SpawnObservation.path = some (bytes "/tmp/a/0") ∧
    (observed.bind fun spawn => spawn.environment.lookup (bytes "BAR")) = some (bytes "pane") := by
  simp only [notesStart, notesParams_checked]
  decide +kernel

theorem case_split_absolute_directory_without_caller :
    let start : Exe := { boot notesParams with inputs := {
      build := Queue.Cases.fixtureBuilder, callers := [(none, { directory := some [] })] } }
    let exe := (notesRun start ["new-session", "-dEs", "s0"]).1
    let exe := { exe with inputs := { exe.inputs with callers := [], requireCallerDirectory := true } }
    notesView (notesRun exe ["split-window", "-dEP", "-c", "/tmp", "-F", "#{pane_start_path}"]).2 =
      some (.ok, [bytes "/tmp"], none) := by
  simp only [notesParams_checked]
  decide +kernel

end Tmuxspec.Server.Exec.PaneNotesCases
