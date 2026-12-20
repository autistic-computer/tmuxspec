import Tmuxspec.Server.ExecQueueCases

namespace Tmuxspec.Server.Exec.QueueCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example : sees control "display-message -p '#{client_name}'" ["client-40001"] (some 0) := by decide +kernel

example : sees peers "switch-client -t other; display-message -p '#{client_session}'" ["other"] (some 0) := by
  decide +kernel

example :
    (do
      let q ← fromResult (runText params inputs (queued peers) (some 0) (bytes "kill-session -t other"))
      inspect (noteState q) (some 0) "list-sessions -F '#{session_name}'") =
      some (.ok, [bytes "main"], none) := by decide +kernel

example : sees peers "list-clients -F '#{client_name}:#{client_session}'"
    ["client-40001:main", "client-40002:other"] (some 0) := by decide +kernel

example : sees armed "rename-session -t main work" ["hooked"] (some 0) := by decide +kernel

example : notes "rename-session -t main work" = some (guarded ["%session-renamed $0 work"]) := by decide +kernel

example : notes "rename-session -t main main" = some (guarded []) := by decide +kernel

example : notes "new-window -d -E -t main:1 -n spare" = some (guarded ["%window-add @1"]) := by decide +kernel

example : notes "set-buffer one" = some (guarded ["%paste-buffer-changed buffer0"]) := by decide +kernel

example : notes "new-session -d -s main" = some (guarded [] "error") := by decide +kernel

example :
    let result := runArgv params { inputs with notes := true } (queued control) (some 0)
      (["rename-session", "-t", "main", "work"].map bytes)
    (fromResult result).map (·.queue.notices) =
      some [(0, bytes "%begin 0 1 0"), (0, bytes "%end 0 1 0"), (0, bytes "%session-renamed $0 work")] := by
  decide +kernel

end Tmuxspec.Server.Exec.QueueCases
