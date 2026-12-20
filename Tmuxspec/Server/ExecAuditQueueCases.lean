import Tmuxspec.Server.ExecServerDiffFixtureThm
import Tmuxspec.Server.ExecAuditCases

namespace Tmuxspec.Server.Exec.ServerDiffCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

private theorem diffStart_checked : start = checkedServerDiffBoot :=
  serverDiffBoot_checked

def auditControl : Exe :=
  let exe := commands (auditCaller auditStart) [session "s0" "w0"]
  (step (step exe (.client (bytes "A") (some 0))).1 (.notes true)).1

set_option maxHeartbeats 8000000 in
theorem case_cli_wait_channels :
    let start := auditControl
    let locked := run start ["wait-for", "-L", "held"]
    let held := auditText locked.1 "wait-for -L held"
    let released := run held.1 ["wait-for", "-U", "held"]
    let pending := auditText released.1 "wait-for pending"
    let signaled := run pending.1 ["wait-for", "-S", "ready"]
    let ready := auditText signaled.1 "wait-for ready"
    replyView locked.2 = some (.ok, [], none) ∧
    outsideReason held.2 = some (bytes "CLI caller waits") ∧
    replyView released.2 = some (.ok, [], none) ∧
    outsideReason pending.2 = some (bytes "CLI caller waits") ∧
    replyView signaled.2 = some (.ok, [], none) ∧
    replyView ready.2 = some (.ok, [], none) := by
  simp only [auditControl, auditStart, diffStart_checked]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

set_option maxHeartbeats 8000000 in
theorem case_refresh_client_subscription_timer :
    let added := run auditControl ["refresh-client", "-B", "probe::#{session_name}"] (some 0)
    let removed := run added.1 ["refresh-client", "-B", "probe"] (some 0)
    outsideReason added.2 = some (bytes "subscription timer") ∧
    replyView removed.2 = some (.ok, [], none) ∧
    (auditNotes removed.2).any (fun (_, line) =>
      (bytes "%subscription-changed").isPrefixOf line) = false := by
  simp only [auditControl, auditStart, diffStart_checked]
  decide +kernel

example :
    let exe := (auditText auditControl "refresh-client -C 120x40" (some 0)).1
    replyView (run exe ["new-session", "-d", "-s", "s1", "-x", "-", "-y", "-", "-P", "-F",
      "#{window_width}x#{window_height}", "cat", "-"] (some 0)).2 =
      some (.ok, [bytes "120x40"], none) := by
  simp only [auditControl, auditStart, diffStart_checked]
  decide +kernel

example :
    let exe := (auditText auditControl "refresh-client -C 100x30" (some 0)).1
    let exe := (auditText exe "set-option -w window-size manual" (some 0)).1
    replyView (auditText exe "display-message -p '#{window_width}'" (some 0)).2 =
      some (.ok, [bytes "80"], none) := by
  simp only [auditControl, auditStart, diffStart_checked]
  decide +kernel

def manualRefitReplies :=
  let exe := commands (auditCaller auditStart)
    [session "s0" "w0", ["split-window", "-hE"], ["resize-window", "-x", "1"]]
  let chained := auditText exe "kill-pane; display-message -p '#{window_width}'"
  (replyView chained.2, replyView (auditText chained.1 "display-message -p '#{window_width}'").2)

example : manualRefitReplies = (some (.ok, [bytes "3"], none), some (.ok, [bytes "1"], none)) := by
  simp only [manualRefitReplies, auditStart, diffStart_checked]
  apply Prod.ext <;> decide +kernel

example :
    let exe := (run auditControl ["set-buffer", "x"] (some 0)).1
    let reply := (run exe ["save-buffer", "-"] (some 0)).2
    (replyView reply, (auditNotes reply).getLast?) =
      (some (.ok, [], none), some (0, bytes "Bad file descriptor: -")) := by
  simp only [auditControl, auditStart, diffStart_checked]
  decide +kernel

example :
    let exe := (step auditControl (.file (bytes "/conditional")
      (bytes "%if \"#{==:1,2}\"\ndisplay-message -p yes\n%else\ndisplay-message -p no\n%endif\n"))).1
    replyView (auditText exe "source-file /conditional" (some 0)).2 =
      some (.ok, [bytes "no"], none) := by
  simp only [auditControl, auditStart, diffStart_checked]
  decide +kernel

example :
    replyView (auditText auditControl
      "%if \"#{==:1,2}\"\ndisplay-message -p yes\n%else\ndisplay-message -p no\n%endif\n"
      (some 0)).2 = some (.ok, [bytes "no"], none) := by
  simp only [auditControl, auditStart, diffStart_checked]
  decide +kernel

example :
    let exe := (run auditControl ["set-environment", "-F", "X", "#{client_session}"]).1
    replyView (run exe ["show-environment", "X"]).2 = some (.ok, [bytes "X=s0"], none) := by
  simp only [auditControl, auditStart, diffStart_checked]
  decide +kernel

def globalWriteReplies :=
  let exe := commands (auditCaller auditStart) [session "s0" "w0"]
  let changed := run exe ["set-option", "-gq", "-t", "@", "@x", "yes"]
  (replyView changed.2, replyView (run changed.1 ["show-options", "-gv", "@x"]).2)

example : globalWriteReplies =
    (some (.error, [], some (bytes "no current client")), some (.ok, [bytes "yes"], none)) := by
  simp only [globalWriteReplies, auditStart, diffStart_checked]
  apply Prod.ext <;> decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0", ["set-buffer", "x"],
      ["save-buffer", "/tmp/#{session_name}.buf"], ["delete-buffer"], ["load-buffer", "/tmp/s0.buf"]]
    replyView (run exe ["show-buffer"]).2 = some (.ok, [bytes "x"], none) := by
  simp only [auditStart, diffStart_checked]
  decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0", session "s1" "w1",
      ["set-option", "-p", "-t", "%1", "@x", "B"], ["set-option", "-wU", "-t", "s0:@1", "@x"]]
    replyView (run exe ["show-options", "-pv", "-t", "%1", "@x"]).2 =
      some (.error, [], some (bytes "invalid option: @x")) := by
  simp only [auditStart, diffStart_checked]
  decide +kernel

example :
    let exe := commands (auditCaller auditStart) [session "s0" "w0"]
    let exe := (step exe (.client (bytes "A") (some 0) false)).1
    replyView (run exe ["list-clients", "-F", "#{client_flags}"] (some 0)).2 =
      some (.ok, [bytes "attached,focused,control-mode"], none) := by
  simp only [auditStart, diffStart_checked]
  decide +kernel

example :
    let exe := commands auditControl [session "s1" "w1"]
    let exe := (auditText exe "refresh-client -C 100x30" (some 0)).1
    let reply := (auditText exe "switch-client -t s1; display-message -p '#{window_width}'" (some 0)).2
    (replyView reply, (auditNotes reply).getLast?) =
      (some (.ok, [bytes "80"], none),
        some (0, bytes "%layout-change @1 a87e,100x30,0,0,1 a87e,100x30,0,0,1 *")) := by
  simp only [auditControl, auditStart, diffStart_checked]
  decide +kernel

end Tmuxspec.Server.Exec.ServerDiffCases
