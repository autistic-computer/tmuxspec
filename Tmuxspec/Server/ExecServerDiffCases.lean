import Tmuxspec.Server.ExecServerDiffFixtureThm
import Tmuxspec.Server.ExecServerDiffFirstCases

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem diffStart_checked : start = checkedServerDiffBoot :=
  serverDiffBoot_checked

example :
    replyView (run duplicateWindows ["show-options", "-w", "-t", "@0", "-F", "@0:#{option_value}", "window-size"]).2 =
      some (.ok, [bytes "@0:smallest"], none) := by
  simp only [duplicateWindows, diffStart_checked]
  decide +kernel

example :
    replyView (run duplicateWindows ["show-options", "-w", "-t", "@1", "-F", "@1:#{option_value}", "window-size"]).2 =
      some (.ok, [], none) := by
  simp only [duplicateWindows, diffStart_checked]
  decide +kernel

example :
    let exe := commands start [session "s0" "w0"]
    replyView (run exe ["move-window", "-r", "-t", "nosuch"]).2 =
      some (.ok, [], none) := by
  simp only [diffStart_checked]
  decide +kernel

example :
    let exe := commands start [session "s0" "w0"]
    replyView (step exe (.text none (bytes "move-window -r -t nosuch; display-message -p skipped"))).2 =
      some (.ok, [], none) := by
  simp only [diffStart_checked]
  decide +kernel

example :
    let exe := commands start [session "s0" "w0"]
    let exe := (step exe (.client (bytes "client-40001") (some 0))).1
    replyView (run exe ["move-window", "-r", "-t", "nosuch"] (some 0)).2 =
      some (.error, [], none) := by
  simp only [diffStart_checked]
  decide +kernel

example :
    let exe := commands start [session "s0" "custom"]
    outsideReason (run exe ["set-window-option", "-t", "s0:0", "automatic-rename", "on"]).2 =
      some (bytes "automatic rename needs the pane's running program") := by
  simp only [diffStart_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
