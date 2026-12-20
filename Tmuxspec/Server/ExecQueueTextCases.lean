import Tmuxspec.Server.ExecQueueTextFirstCases

namespace Tmuxspec.Server.Exec.QueueCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example : sees main "set-environment -g PASS 1; if-shell -F '#{PASS}' 'display-message -p yes'" ["yes"] := by
  decide +kernel

example : sees main "set-environment -g PASS 0; if-shell -F '#{PASS}' 'display-message -p yes'" [] := by
  decide +kernel

example : sees main "run-shell -C 'display-message -p one'; display-message -p two" ["one", "two"] := by
  decide +kernel

example : sees main "run-shell ok-job" ["one", "two"] none fixtureShells := by decide +kernel

example : sees main "if-shell bad-job 'display-message -p yes' 'display-message -p no'" ["no"] none fixtureShells := by
  decide +kernel

example : sees main "source-file /fixture" ["from-file"] none fixtureFiles := by decide +kernel

example : sees main "source-file -n /fixture; display-message -p '#{NAME}'" [""] none fixtureFiles := by
  decide +kernel

example : sees main "source-file /fixture; display-message -p '#{NAME}'" ["from-file", "from-file"] none fixtureFiles := by
  decide +kernel

example : sees main "wait-for -S ready; display-message -p done" ["done"] := by decide +kernel

example : sees main "set-buffer x; list-buffers -F '#{buffer_full}'" ["x"] := by decide +kernel

example :
    (do
      let window ← main.state.windows.head?
      let json ← printV2 window.layout window.focus 0
      let q ← fromResult (runArgv params inputs (queued main) none
        [bytes "select-layout", bytes "-t", bytes "main:0", bytes json])
      if (queueReply q none).status != .ok then none else
        inspect (noteState q) none "list-panes -a -F '#{pane_id}:#{pane_width}'") =
      some (.ok, [bytes "%0:80"], none) := by decide +kernel

end Tmuxspec.Server.Exec.QueueCases
