import Tmuxspec.Server.ExecAuditCases
import Tmuxspec.Server.FixtureCatalogThm

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def wideSessionStart : Exe :=
  let names := ["allow-set-title", "client-closed", "client-detached", "detach-on-destroy",
    "monitor-activity", "session-created"].map bytes
  let rows := Options.catalog.rows.filter (fun row => names.contains row.name)
  let params := { start.params with
    catalog := { start.params.catalog with rows := start.params.catalog.rows ++ rows }
    keyDefaults := {} }
  auditCaller { start with params, queue := queued (initial params) }

def attachWideClient (exe : Exe) (name : String) (session : Nat) : Exe :=
  (step exe (.client (bytes name) (some session))).1

def withWideHook (exe : Exe) (owner : Options.Node) (name command : String) : Exe :=
  let state := exe.queue.state
  let entry : Options.Entry := ⟨bytes name, .array [(.index 0, .command (bytes command))]⟩
  let options := Options.options_replace state.options owner entry
  { exe with queue := { exe.queue with state := { state with options } } }

private def rows := Options.catalog.rows

private def wideSessionOption (row : Options.Row) : Bool :=
  (["allow-set-title", "client-closed", "client-detached", "detach-on-destroy",
    "monitor-activity", "session-created"].map bytes).contains row.name

private def wideSessionOptionRows : Array Options.Row := #[rows[61]!, rows[112]!, rows[138]!, rows[227]!, rows[228]!, rows[257]!]

private theorem wideSessionOptionRows_checked :
    Options.catalog.rows.filter wideSessionOption = wideSessionOptionRows :=
  catalog_filter_indices rows wideSessionOption [61, 112, 138, 227, 228, 257] (by decide +kernel)

private theorem baseParams_checked :
    params = { catalog := { rows := serverDiffRows, renames := [] } } :=
  congrArg (fun rows => ({ catalog := { rows, renames := [] } } : Params)) serverDiffRows_checked

private theorem wideOptionFilter_checked :
    Options.catalog.rows.filter (fun row =>
      (["allow-set-title", "client-closed", "client-detached", "detach-on-destroy",
        "monitor-activity", "session-created"].map bytes).contains row.name) = wideSessionOptionRows :=
  wideSessionOptionRows_checked

example :
    let exe := commands wideSessionStart [session "victim" "gone", session "other" "kept"]
    let exe := withWideHook exe (.session 1) "client-closed"
      "set-option -gF @closed '#{hook_client}:#{hook_session_name}'"
    let exe := attachWideClient exe "A" 0
    let exe := commands exe [["kill-window", "-t", "victim:0"]]
    replyView (run exe ["show-options", "-gv", "@closed"]).2 =
      some (.ok, [bytes "A:other"], none) := by
  simp only [wideSessionStart, start, baseParams_checked, wideOptionFilter_checked]
  decide +kernel

example :
    let exe := commands wideSessionStart [session "victim" "gone", session "other" "kept",
      ["set-option", "-g", "@detached", "no"]]
    let exe := withWideHook exe (.session 0) "client-detached" "set-option -g @detached yes"
    let exe := attachWideClient exe "A" 0
    let installed := replyView (run exe
      ["show-hooks", "-t", "victim", "-F", "#{option_name}", "client-detached"]).2
    let result := run exe ["kill-window", "-t", "victim:0"]
    ((installed == some (.ok, [bytes "client-detached"], none)) &&
      (replyView result.2 == some (.ok, [], none)) &&
      (replyView (run result.1 ["show-options", "-gv", "@detached"]).2 ==
        some (.ok, [bytes "no"], none))) = true := by
  simp only [wideSessionStart, start, baseParams_checked, wideOptionFilter_checked]
  decide +kernel

example :
    let exe := withWideHook wideSessionStart .globalSession "session-created"
      "rename-window -t '#{hook_window}' wrong"
    let result := run exe (session "edit" "w1")
    let fired := (Queue.get result.1.queue.queue.hookCounts (.globalSession, bytes "session-created")).map
      Hooks.Count.fires
    ((replyView result.2 == some (.ok, [], none)) && (fired == some 1) &&
      (replyView (run result.1 ["list-windows", "-t", "edit", "-F", "#{window_name}"]).2 ==
        some (.ok, [bytes "w1"], none))) = true := by
  simp only [wideSessionStart, start, baseParams_checked, wideOptionFilter_checked]
  decide +kernel

example :
    let exe := commands wideSessionStart [session "s2" "first",
      ["new-window", "-d", "-t", "s2:7", "-n", "last", "cat", "-"],
      ["new-session", "-d", "-s", "ed", "-t", "s2"],
      ["select-window", "-t", "ed:7"],
      ["set-window-option", "-t", "s2:0", "monitor-activity", "on"],
      ["new-window", "-d", "-b", "-k", "-t", "s2:", "cat", "-"]]
    replyView (run exe ["list-sessions", "-F", "#{session_name}:#{active_window_index}:#{session_alerts}"]).2 =
      some (.ok, [bytes "ed:7:", bytes "s2:1:"], none) := by
  simp only [wideSessionStart, start, baseParams_checked, wideOptionFilter_checked]
  decide +kernel

def floatingOnly (exe : Exe) : Exe := commands exe
  [["new-pane", "-d", "-t", "%0", "-x", "20", "-y", "5", "-X", "4", "-Y", "2", "cat", "-"],
    ["new-pane", "-d", "-t", "%0", "-x", "25", "-y", "8", "-X", "8", "-Y", "6", "cat", "-"],
    ["kill-pane", "-t", "%0"]]

example :
    let exe := floatingOnly (commands wideSessionStart [session "ed" "floats"])
    replyView (run exe ["set-option", "-p", "-t", "ed:0.{left}", "allow-set-title", "on"]).2 =
      some (.error, [], some (bytes "no such pane: ed:0.{left}")) := by
  simp only [wideSessionStart, start, baseParams_checked, wideOptionFilter_checked]
  decide +kernel

example :
    let exe := commands wideSessionStart [session "s" "floats",
      ["set-window-option", "-g", "window-size", "largest"]]
    let exe := attachWideClient (attachWideClient exe "A" 0) "B" 0
    let exe := (run exe ["refresh-client", "-C", "120x36"] (some 0)).1
    let exe := (run exe ["refresh-client", "-C", "70x22"] (some 1)).1
    let exe := (step (floatingOnly exe) (.notes true)).1
    let (exe, reply) := run exe ["set-window-option", "-g", "window-size", "smallest"]
    let changes := (auditNotes reply).filter (fun (i, line) =>
      i == 0 && (bytes "%layout-change @0 ").isPrefixOf line)
    (changes.length, replyView (run exe ["display-message", "-p", "-t", "s:0",
      "#{window_width}x#{window_height}"]).2) =
      (2, some (.ok, [bytes "120x36"], none)) := by
  simp only [wideSessionStart, start, baseParams_checked, wideOptionFilter_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
