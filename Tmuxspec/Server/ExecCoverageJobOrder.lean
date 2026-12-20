import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def jobOrderInputs : QueueInputs :=
  { baseQInputs with
    shells := [(bytes "true", (0, []))]
    files := [(bytes "/loss.conf", bytes "kill-session -t spare\nsource-file /empty.conf\n"),
      (bytes "/sweep.conf",
        bytes "run-shell -b -C 'set-option -t main destroy-unattached on ; source-file /empty.conf'\n"),
      (bytes "/empty.conf", [])] }

def qSpareClient : QueueState :=
  let spare := qStep exclParams jobOrderInputs qSingle none ["new-session", "-d", "-s", "spare"]
  qAddClient spare "client-40001" (some 1)

theorem qSpareClient_reach : Reachable exclParams (noteState qSpareClient) :=
  qAddClient_reachable (qStep_reachable qSingle_reach rfl) _ _

theorem excl_run_shell_loss_job :
    ExclusionWitness "run-shell" "client loss and pending job order" :=
  queued_of_check qSpareClient_reach
    (inputs := jobOrderInputs)
    (client := none)
    (argv := ["run-shell", "-C", "kill-session -t spare ; run-shell -d 1"].map bytes)
    (by decide +kernel)

theorem excl_if_shell_loss_job :
    ExclusionWitness "if-shell" "client loss and pending job order" :=
  queued_of_check qSpareClient_reach
    (inputs := jobOrderInputs)
    (client := none)
    (argv := ["if-shell", "true", "kill-session -t spare ; if-shell true 'display-message -p x'"].map bytes)
    (by decide +kernel)

theorem excl_source_file_loss_job :
    ExclusionWitness "source-file" "client loss and pending job order" :=
  queued_of_check qSpareClient_reach
    (inputs := jobOrderInputs)
    (client := none)
    (argv := ["source-file", "/loss.conf"].map bytes)
    (by decide +kernel)

theorem excl_run_shell_exit_job :
    ExclusionWitness "run-shell" "exit sweep and pending job order" :=
  queued_of_check qSingle_reach
    (inputs := jobOrderInputs)
    (client := none)
    (argv := ["run-shell", "-C", "-b", "set-option -t main destroy-unattached on"].map bytes)
    (by decide +kernel)

theorem excl_if_shell_exit_job :
    ExclusionWitness "if-shell" "exit sweep and pending job order" :=
  queued_of_check qSingle_reach
    (inputs := jobOrderInputs)
    (client := none)
    (argv := ["if-shell", "-b", "true", "set-option -t main destroy-unattached on"].map bytes)
    (by decide +kernel)

theorem excl_source_file_exit_job :
    ExclusionWitness "source-file" "exit sweep and pending job order" :=
  queued_of_check qSingle_reach
    (inputs := jobOrderInputs)
    (client := none)
    (argv := ["source-file", "/sweep.conf"].map bytes)
    (by decide +kernel)

end Tmuxspec.Server.Exec
