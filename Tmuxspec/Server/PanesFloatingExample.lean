import Tmuxspec.Server.PanesFloating
import Tmuxspec.Server.BaseExample
import Tmuxspec.Options.Table
import Tmuxspec.Server.PanesFixtureOptionsThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192

def floatingFixtureGiven : Given :=
  let formats : Formats.Context := { catalog := Options.catalog, convert := workedGiven.convert, environment := {} }
  { workedGiven with catalog := formats.catalog, expand := Formats.expandFor formats }

def floatingFixture : State := initial floatingFixtureGiven workedStartup

def floatingFixtureCommand (argv : List String) : Option Command :=
  (Parse.parseCmd Parse.table 0 0 (argv.map (Parse.Value.text ∘ bytes))).toOption

def floatingFixtureAfter (commands : List (List String)) : Option State :=
  commands.foldlM (fun st argv => do
    let cmd ← floatingFixtureCommand argv
    let step ← (Sessions.run floatingFixtureGiven st {} cmd).orElse fun _ =>
      runWithFloating floatingFixtureGiven st {} cmd
    if step.status == .ok then some step.state else none) floatingFixture

def rotatedStackScene : List (List String) :=
  [["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
    ["new-pane", "-E", "-t", "%0"], ["rotate-window", "-D", "-t", "z:0"]]

#guard (do
  let st ← floatingFixtureAfter rotatedStackScene
  let w ← windowById st 0
  let l ← w.floating
  return l.zOrder.map l.root.isFloat) == some [false, true]

def floatingTranscript (st : State) (commands : List (List String)) :
    Option (List (Status × List Bytes × Option Bytes)) :=
  match commands with
  | [] => some []
  | argv :: rest => do
    let cmd ← floatingFixtureCommand argv
    let step ← (Sessions.run floatingFixtureGiven st {} cmd).orElse fun _ =>
      runWithFloating floatingFixtureGiven st {} cmd
    let following ← floatingTranscript step.state rest
    return (step.status, step.lines, step.error) :: following

def floatingClassicTranscript (st : State) (commands : List (List String)) :
    Option (List (Status × List Bytes × Option Bytes)) :=
  match commands with
  | [] => some []
  | [argv] => do
    let session ← st.sessions.head?
    let client : Client := { name := bytes "classic", session := some session.id, control := true }
    let inv : Invocation := { client := some st.clients.length }
    let cmd ← floatingFixtureCommand argv
    let step ← runWithFloating floatingFixtureGiven { st with clients := st.clients ++ [client] } inv cmd
    return [(step.status, step.lines, step.error)]
  | argv :: rest => do
    let cmd ← floatingFixtureCommand argv
    let step ← (Sessions.run floatingFixtureGiven st {} cmd).orElse fun _ =>
      runWithFloating floatingFixtureGiven st {} cmd
    let following ← floatingClassicTranscript step.state rest
    return (step.status, step.lines, step.error) :: following

#guard floatingClassicTranscript floatingFixture
    [["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["list-panes", "-F", "#{pane_id}:#{window_layout}:#{window_visible_layout}"]] ==
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:b25d,80x24,0,0,0:b25d,80x24,0,0,0", bytes "%1:b25d,80x24,0,0,0:b25d,80x24,0,0,0"], none)]

#guard floatingTranscript floatingFixture
    (rotatedStackScene ++ [["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_floating_flag}:#{pane_z}"]]) ==
  some [(.ok, [], none), (.ok, [], none), (.ok, [], none), (.ok, [bytes "%1:0:1", bytes "%0:1:0"], none)]

#guard floatingClassicTranscript floatingFixture
    [["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["break-pane", "-W", "-s", "%0"],
     ["list-panes", "-F", "#{pane_id}:#{window_layout}:#{window_visible_layout}"]] ==
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0000,:0000,"], none)]

#guard floatingTranscript floatingFixture
    [["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-d", "-E", "-x", "20", "-y", "10", "-X", "0", "-Y", "0", "-t", "%0"],
     ["list-panes", "-O", "z", "-F", "#{pane_id}:#{pane_left}:#{pane_top}:#{pane_right}:#{pane_bottom}:#{pane_at_left}#{pane_at_top}#{pane_at_right}#{pane_at_bottom}:#{pane_z}"]] ==
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%1:1:1:18:8:0000:0", bytes "%0:0:0:79:23:1111:2"], none)]

#guard floatingTranscript floatingFixture
    [["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["select-layout", "-t", "%0", "{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"i\":0},{\"t\":\"p\",\"w\":9,\"h\":3,\"x\":-2,\"y\":2,\"a\":true,\"i\":1,\"z\":0},{\"t\":\"p\",\"w\":9,\"h\":3,\"x\":4,\"y\":2,\"i\":2,\"z\":1}]}}"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":9,\"h\":3,\"x\":-2,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:0:0,0:2:0",
         bytes "%1:-2,2:9x3:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":9,\"h\":3,\"x\":-2,\"y\":2,\"a\":true,\"i\":1,\"z\":0,\"I\":\"%1\"}]}}:1:-2,2:0:0"], none)]

#guard floatingTranscript floatingFixture
    [["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["break-pane", "-dP", "-F", "#{window_width}x#{window_height}:#{pane_id}", "-s", "%1", "-t", "z:1"],
     ["list-panes", "-t", "z:1", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "80x24:%1"], none),
      (.ok, [bytes "%1:0,0:80x24:1:0:{\"V\":2,\"L\":{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"a\":true,\"i\":0,\"I\":\"%1\"}}:0:0,0:1:0"], none)]

#guard floatingTranscript floatingFixture
    [["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-E", "-t", "%0"],
     ["new-pane", "-E", "-t", "%0"],
     ["select-layout", "-t", "%0", "b25d,80x24,0,0,0"],
     ["list-panes", "-t", "z:0", "-F", "#{pane_id}:#{pane_left},#{pane_top}:#{pane_width}x#{pane_height}:#{pane_active}:#{window_zoomed_flag}:#{window_layout}:#{pane_floating_flag}:#{pane_x},#{pane_y}:#{pane_z}:#{pane_modal_flag}"]] ==
    some [(.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [], none),
      (.ok, [bytes "%0:0,0:80x24:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":1,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"}]}}:0:0,0:3:0",
         bytes "%1:4,2:40x6:0:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":1,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"}]}}:1:4,2:1:0",
         bytes "%2:8,4:40x6:1:0:{\"V\":2,\"L\":{\"t\":\"v\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":0,\"I\":\"%0\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":4,\"y\":2,\"l\":0,\"i\":1,\"z\":1,\"I\":\"%1\"},{\"t\":\"p\",\"w\":40,\"h\":6,\"x\":8,\"y\":4,\"a\":true,\"i\":2,\"z\":0,\"I\":\"%2\"}]}}:1:8,4:0:0"], none)]

#guard floatingTranscript floatingFixture
    [["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["new-pane", "-O", "-d", "-E", "-t", "%0"],
     ["list-panes", "-F", "#{pane_id}:#{pane_flags}:#{pane_floating_flag}:#{pane_modal_flag}"]] ==
    some [(.ok, [], none), (.ok, [], none),
      (.ok, [bytes "%0:-:0:0", bytes "%1:*FAO:1:1"], none)]

#guard floatingTranscript floatingFixture
    [["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
     ["split-window", "-h", "-E", "-t", "%0"],
     ["resize-pane", "-Z", "-t", "%1"],
     ["new-pane", "-A", "-E", "-t", "%1"],
     ["list-panes", "-F", "#{pane_id}:#{pane_flags}:#{pane_floating_flag}:#{pane_modal_flag}"]] ==
    some [(.ok, [], none), (.ok, [], none), (.ok, [], none), (.ok, [], none),
      (.ok, [bytes "%0::0:0", bytes "%1:-Z:0:0", bytes "%2:*FA:1:0"], none)]

private theorem initialFixture_checked : floatingFixture = checkedPaneFixture :=
  initial_checkedPaneFixture floatingFixtureGiven rfl rfl

set_option maxHeartbeats 8000000 in
theorem tiled_swap_stack_survives_first_float_and_rotation :
    (do
      let st ← floatingFixtureAfter [
        ["new-session", "-d", "-x", "80", "-y", "24", "-s", "z", "exec sleep 3600"],
        ["split-window", "-hdE", "-t", "%0"],
        ["swap-pane", "-d", "-s", "%0", "-t", "%1"],
        ["new-pane", "-dE", "-t", "%1"],
        ["rotate-window", "-D", "-t", "z:0"]]
      let w ← windowById st 0
      let layout ← w.floating
      pure (layout.zOrder == [2, 1, 0] &&
        w.panes.map (fun pane => (pane.id, Formats.floatingPaneRank w pane.id)) == [(2, 1), (1, 1), (0, 0)])
    ) = some true := by
  simp only [floatingFixtureAfter, initialFixture_checked]
  decide +kernel

set_option maxHeartbeats 8000000 in
theorem resize_float_child_resets_root_origin :
    let scene := [
      ["new-session", "-d", "-x", "80", "-y", "24", "-s", "f", "exec sleep 3600"],
      ["break-pane", "-W", "-s", "%0"],
      ["split-window", "-hdE", "-t", "%0"]]
    (do
      let before ← floatingFixtureAfter scene
      let after ← floatingFixtureAfter (scene ++ [["resize-pane", "-R", "2", "-t", "%0"]])
      let old ← windowById before 0 >>= (·.floating)
      let new ← windowById after 0 >>= (·.floating)
      pure (old.root.geometry == ⟨4, 2, 35, 6⟩ &&
        new.root.geometry == ⟨0, 0, 35, 6⟩ &&
        new.root.lookup 0 == some (⟨4, 2, 37, 6⟩, true) &&
        new.root.lookup 1 == some (⟨41, 2, 35, 6⟩, true))
    ) = some true := by
  dsimp only
  unfold floatingFixtureAfter
  rewrite [foldlM_observe_prefix, initialFixture_checked]
  decide +kernel

end Tmuxspec.Server.Panes
