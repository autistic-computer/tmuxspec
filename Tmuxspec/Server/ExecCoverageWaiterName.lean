import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace ExclusionFixtures

def cliWaiting : QueueState :=
  qStep exclParams baseQInputs qClientOnlyMain none ["wait-for", "ch"]

theorem cliWaiting_reach : Reachable exclParams (noteState cliWaiting) :=
  qStep_reachable qClientOnlyMain_reach rfl

end ExclusionFixtures

open ExclusionFixtures

theorem excl_wait_for_cli_waiter_name :
    ExclusionWitness "wait-for" "command-line waiter name unavailable" :=
  queued_of_check cliWaiting_reach
    (inputs := baseQInputs)
    (client := some 0)
    (argv := ["wait-for", "-l", "ch"].map bytes)
    (by decide +kernel)

theorem wakeHitsCliWaiter_empty (st : State) (q : Queue.QueueData) (ids : List Nat) :
    wakeHitsCliWaiter st q ids [] = false := by
  cases ids <;> simp [wakeHitsCliWaiter]

theorem wakeHitsCliWaiter_registered_first (st : State) (q : Queue.QueueData)
    (id : Nat) (rest : List Nat) (client : Bytes)
    (nonCli : Queue.isCliWaiter q id = false) (matchName : Queue.waiterName st q id = client) :
    wakeHitsCliWaiter st q (id :: rest) client = false := by
  unfold wakeHitsCliWaiter
  split
  · rfl
  · simp [nonCli, matchName]

end Tmuxspec.Server.Exec
