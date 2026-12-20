import Tmuxspec.Server.FixtureCatalogThm
import Tmuxspec.Server.ExecStoreFirstCases

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def sceneRows :=
  let rows := Options.catalog.rows
  #[rows[114]!, rows[55]!, rows[1]!, rows[3]!, rows[57]!,
    rows[58]!, rows[59]!, rows[10]!, rows[12]!, rows[134]!,
    rows[135]!, rows[144]!, rows[147]!, rows[148]!, rows[151]!,
    rows[76]!, rows[158]!, rows[81]!, rows[104]!, rows[171]!, rows[172]!]

private theorem sceneCatalog_checked :
    sceneCatalog = { Options.catalog with rows := sceneRows } := by
  unfold sceneCatalog sceneRows
  with_unfolding_all rfl

private def stringRow (name value : String) : Options.Entry :=
  ⟨bytes name, .scalar (.string (bytes value))⟩

private def numberRow (name : String) (value : Int) : Options.Entry :=
  ⟨bytes name, .scalar (.number value)⟩

private def arrayRow (name : String) (values : List String) : Options.Entry :=
  ⟨bytes name, .array (values.zipIdx.map fun (value, i) => (.index i, .string (bytes value)))⟩

private def sceneRoots : Options.World :=
  { server := ⟨[
      numberRow "buffer-limit" 50,
      arrayRow "command-alias" [
        "split-pane=split-window", "splitp=split-window", "server-info=show-messages -JT",
        "info=show-messages -JT", "choose-window=choose-tree -w", "choose-session=choose-tree -s"],
      stringRow "editor" "/usr/bin/vi", numberRow "exit-empty" 1]⟩,
    globalSession := ⟨[
      numberRow "base-index" 0, stringRow "default-command" "", stringRow "default-shell" "/bin/sh",
      stringRow "default-size" "80x24", numberRow "renumber-windows" 0, numberRow "status" 1,
      arrayRow "update-environment" [
        "DISPLAY", "KRB5CCNAME", "MSYSTEM", "SSH_ASKPASS", "SSH_AUTH_SOCK", "SSH_AGENT_PID",
        "SSH_CONNECTION", "WAYLAND_DISPLAY", "WINDOWID", "XAUTHORITY", "XDG_CURRENT_DESKTOP",
        "XDG_SESSION_DESKTOP", "XDG_SESSION_TYPE"]]⟩,
    globalWindow := ⟨[
      numberRow "automatic-rename" 1, stringRow "main-pane-height" "24", stringRow "main-pane-width" "80",
      numberRow "pane-base-index" 0, numberRow "pane-border-lines" 0, numberRow "pane-border-status" 0,
      numberRow "pane-scrollbars" 0, numberRow "remain-on-exit" 0, numberRow "window-size" 3,
      stringRow "window-style" "default"]⟩,
    sessions := [], windows := [], panes := [] }

private def seededStoreInitial (params : Params) (options : Options.World) : Full :=
  let full := initial params
  { full with state := { full.state with options := { options with sessions := [], windows := [], panes := [] } } }

private theorem initial_eq_seed (p : Params) :
    initial p =
      seededStoreInitial p (Options.initial (conversion p { global := p.globalEnvironment }) p.catalog p.startup) :=
  rfl

private theorem sceneRoots_checked :
    Options.initial (conversion sceneParams { global := sceneParams.globalEnvironment })
      sceneParams.catalog sceneParams.startup = sceneRoots := by
  simp only [sceneParams, sceneCatalog_checked]
  decide +kernel

private theorem sceneInitial_checked : initial sceneParams = seededStoreInitial sceneParams sceneRoots :=
  (initial_eq_seed sceneParams).trans (congrArg (seededStoreInitial sceneParams) sceneRoots_checked)

private def borderResizes (setup : List (List String)) : Option (List (Nat × (Nat × Nat) × (Nat × Nat))) := do
  let full ← sceneState sceneParams (initial sceneParams) setup
  let command := (["set-option", "-w", "-t", "a:0", "pane-border-status", "top"] : List String).map bytes
  let .step result := dispatchUnchecked sceneParams full {} command | none
  return result.optionResizes.filterMap fun (_, event) => match event with
    | .paneResized _ pane oldSize newSize => some (pane, oldSize, newSize)
    | _ => none

example : borderResizes a = some [(0, (80, 24), (80, 23))] := by decide +kernel

example : borderResizes (a ++ [["set-option", "-w", "-t", "a:0", "pane-border-status", "top"]]) =
    some [] := by decide +kernel

example : sees (a ++
    [["new-pane", "-d", "-E", "-t", "%0", "-x", "20", "-y", "5", "-X", "4", "-Y", "2"],
     ["setw", "-t", "a:0", "pane-border-status", "bottom"]])
    (showPane "#{pane_height}:#{pane_at_bottom}" "%0") ["23:1"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

private def scrollbarParams : Params :=
  let names := [bytes "pane-scrollbars-position", bytes "pane-scrollbars-style"]
  let extra := Options.catalog.rows.filter (fun row => names.contains row.name)
  { catalog := { sceneCatalog with rows := sceneCatalog.rows ++ extra } }

private def scrollbarRows := Options.catalog.rows

private theorem scrollbarParams_checked :
    scrollbarParams = { catalog := { sceneCatalog with rows :=
      sceneCatalog.rows ++ #[scrollbarRows[153]!, scrollbarRows[154]!] } } := by
  let used := fun row : Options.Row =>
    [bytes "pane-scrollbars-position", bytes "pane-scrollbars-style"].contains row.name
  have rows := catalog_filter_indices scrollbarRows used [153, 154] (by decide +kernel)
  exact congrArg (fun rows => ({ catalog := { sceneCatalog with rows :=
    sceneCatalog.rows ++ rows } } : Params)) rows

private def scrollbarSetup : List (List String) := a ++
  [["setw", "-t", "a:0", "pane-scrollbars", "on"],
   ["set", "-p", "-t", "%0", "pane-scrollbars-style", "width=3,pad=2"]]

example : sees (scrollbarSetup ++ [["set", "-wU", "-t", "a:0", "pane-scrollbars-style"]])
    (showPane "#{pane_width}:#{pane_left}") ["75:0"] scrollbarParams := by
  simp only [scrollbarParams_checked, sceneCatalog_checked]
  decide +kernel

example : sees (scrollbarSetup ++
    [["setw", "-t", "a:0", "pane-scrollbars-style", "width=2"],
     ["set", "-wU", "-t", "a:0", "pane-scrollbars-style"]])
    (showPane "#{pane_width}:#{pane_left}") ["79:0"] scrollbarParams := by
  simp only [scrollbarParams_checked, sceneCatalog_checked]
  decide +kernel

example : PaneHistory.setLimit { limit := 17, size := 17, scrolled := 17, collected := 2 } 17 =
    { limit := 17, size := 16, scrolled := 16, collected := 3 } := by decide +kernel

example : (PaneHistory.setLimit { size := 23, scrolled := 12 } 11).setLimit 17 =
    { limit := 17, size := 11, scrolled := 11, collected := 12 } := by decide +kernel

example : sees [["setenv", "-g", "b", "2"], ["setenv", "-g", "A", "1"], ["setenv", "-g", "a", "3"]] ["showenv", "-g"]
    ["A=1", "a=3", "b=2"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees [["setenv", "-gh", "H", "secret"], ["setenv", "-gr", "H"]] ["showenv", "-ghs", "H"]
    ["unset H;"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees [["setb", "-a", "x"], ["setb", "-a", "y"]] bufferRows
    ["buffer1=y", "buffer0=x"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees [["setb", "-b", "buffer0", "old"], ["setb", "x"]] bufferRows
    ["buffer1=x", "buffer0=old"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees [["set", "-s", "buffer-limit", "2"], ["setb", "old"], ["setb", "-b", "n", "named"], ["setb", "second"], ["setb", "z"]] bufferRows
    ["buffer2=z", "buffer1=second", "n=named"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees [["setb", "-b", "b", "x"], ["setb", "-b", "a", "y"]] ["lsb", "-O", "order", "-r", "-F", "#{buffer_name}"]
    ["b", "a"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees [["setb", "-b", "b", "x"], ["setb", "-b", "a", "y"]] ["lsb", "-r", "-F", "#{buffer_name}"]
    ["a", "b"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees (a ++ [["setb", "auto"], ["setb", "-b", "named", "value"]])
    ["lsb", "-F", "#{command}:#{buffer_name}:#{buffer_full}:#{S:#{session_name}:#{buffer_name}:#{buffer_full}}"]
    ["list-buffers:named:value:a:buffer0:auto", "list-buffers:buffer0:auto:a:buffer0:auto"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees (a ++ [["setb", "-b", "named", "value"]])
    ["lsb", "-F", "#{buffer_name}:#{S:#{buffer_name}}"] ["named:"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees (a ++ [["setb", "auto"], ["setb", "-b", "named", "value"]])
    ["ls", "-F", "#{session_name}:#{buffer_name}:#{buffer_full}"] ["a:buffer0:auto"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees [["setb", "x"]] ["lsb", "-F", "", "-f", "0"]
    [] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees (a ++ [["setenv", "-g", "command", "env"]])
    ["display-message", "-p", "#{command}:#{S:#{command}}:#{W:#{command}}:#{P:#{command}}"]
    ["display-message:display-message:display-message:display-message"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees (a ++ [["set", "-g", "@probe", "value"], ["setb", "auto"]])
    ["show", "-g", "-F", "#{option_name}:#{buffer_name}:#{buffer_size}:#{S:#{command}:#{option_name}:#{buffer_name}:#{buffer_size}}", "@probe"]
    ["@probe:buffer0:4:show-options::buffer0:4"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees alphaBeta (layout "beta") ["0:work:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":100,\"h\":30,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"}}"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees (alpha ++ [["resizew", "-t", "alpha:0", "-x", "120", "-y", "40"]])
    (layout "alpha") ["0:main:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":120,\"h\":40,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%0\"}}"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees (a ++ [["set", "-t", "a", "base-index", "4"]])
    ["show", "-v", "-t", "a", "-F", "#{option_name}:#{option_value}:#{option_value_only}", "base-index"]
    ["base-index:4:1"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example : sees (a ++ [["setenv", "-t", "a", "LABEL", "name"], ["set", "-t", "a", "-F", "@name", "#{LABEL}"]])
    ["show", "-v", "-t", "a", "@#{LABEL}"] ["name"] := by
  simp only [sees, observeScene, sceneInitial_checked]
  decide +kernel

example :
    (do
      let full ← sceneState sceneParams (initial sceneParams) ab
      let (full, _) ← addClient full (bytes "client-a") (some 0)
      let (full, client) ← addClient full (bytes "client-b") (some 1)
      let text := "#{client_session}|#{session_name}|#{pane_id}|" ++
        "#{S:[#{client_session}|#{session_name}|#{pane_id}]}"
      let .step written := dispatch sceneParams full { client := some client }
        (["set-option", "-gF", "-t", "%0", "@#{client_session}", text].map bytes) | none
      if written.status != .ok then none else
      let .step read := dispatch sceneParams written.full {}
        (["show-options", "-gv", "@b"].map bytes) | none
      if read.status != .ok then none else some read.lines) =
      some [bytes "b|a|%0|[b|a|%0][b|b|%1]"] := by
  simp only [sceneInitial_checked]
  decide +kernel

example : errors a ["not-a-tmux-command"]
    (some "unknown command: not-a-tmux-command") := by
  simp only [errors, observeScene, sceneInitial_checked]
  decide +kernel

example : errors a ["new", "-d", "-s", "a", "-n", "OTHER"]
    (some "duplicate session: a") := by
  simp only [errors, observeScene, sceneInitial_checked]
  decide +kernel

example : errors a ["has", "-t", "missing"]
    (some "can't find session: missing") := by
  simp only [errors, observeScene, sceneInitial_checked]
  decide +kernel

example : errors h ["movew", "-r", "-t", "missing"]
    none := by
  simp only [errors, observeScene, sceneInitial_checked]
  decide +kernel

example : errors [] ["setenv", "-g", "A=B", "v"]
    (some "variable name contains =") := by
  simp only [errors, observeScene, sceneInitial_checked]
  decide +kernel

example : observeScene [] ["ls", "-F", "#{session_name}"] = some (.ok, [], none) := by
  decide +kernel

example : !(coverage.any (fun row => row.1 == "ls")) &&
    ((Parse.lookup Parse.table (bytes "ls")).toOption.bind
      (fun index => Parse.table[index]?.map Parse.Entry.name)) == some (bytes "list-sessions") := by
  decide +kernel

example : outsideScene d ["movew", "-r", "-t", "a"] = some invariantReason := by
  decide +kernel

example : clientProbe =
    some ([bytes "first\nsecond"], [(0, [27] ++ bytes "[200~first\rsecond" ++ [27] ++ bytes "[201~")], []) := by
  decide +kernel

example :
    let full := initial sceneParams
    let full := { full with state := { full.state with
      clients := [{ name := bytes "dangling", session := some 0 }] } }
    (match dispatch sceneParams full {} [bytes "not-a-tmux-command"] with
    | .rejected .publication => true
    | _ => false) = true := by decide +kernel

end Tmuxspec.Server.Exec
