import Tmuxspec.Server.ExecQueueCases

namespace Tmuxspec.Server.Exec.QueueCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example : sees main "" [] := by decide +kernel

example : sees main "   " [] := by decide +kernel

example : sees main "display-message -p one; display-message -p two" ["one", "two"] := by decide +kernel

example : inspect main none "display-message -p first; has-session -t missing; display-message -p skipped" =
    some (.error, [bytes "first"], some (bytes "can't find session: missing")) := by decide +kernel

example : inspect main none "display-message -p first; set-environment -g X; display-message -p skipped" =
    some (.error, [bytes "first"], some (bytes "no value specified")) := by decide +kernel

example : sees main "rename-session -t main work; display-message -p '#{session_name}'" ["work"] := by
  decide +kernel

example : sees main "set-environment -g X yes; display-message -p '#{X}'" ["yes"] := by decide +kernel

example : sees main "X=parsed; display-message -p '#{X}'" ["parsed"] := by decide +kernel

example : sees main "if-shell -F '#{session_name}' 'display-message -p yes' 'display-message -p no'" ["yes"] := by
  decide +kernel

example : sees main "if-shell -F 0 'display-message -p yes' 'display-message -p no'" ["no"] := by decide +kernel

end Tmuxspec.Server.Exec.QueueCases
