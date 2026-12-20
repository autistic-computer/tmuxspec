import Tmuxspec.Server.ExecKeysCases
import Tmuxspec.Server.ExecExe
import Tmuxspec.Server.QueueThm

namespace Tmuxspec.Server.Exec.KeysCases

open Parse (bytes)

def queueExe : Exe :=
  { params
    queue := queued mainSession
    inputs := { build := Queue.Cases.fixtureBuilder } }

def chain : Exe × Reply :=
  step queueExe (.text none (bytes
    "bind-key -T queue z display-message -p chained; list-keys -T queue -F '#{key_command}' z"))

def observedReply : Reply → Option (StepStatus × List Bytes × Option Bytes)
  | .command result _ => observe (.step result)
  | _ => none

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

example : observedReply chain.2 = some (.ok, [bytes "display-message -p chained"], none) := by
  decide +kernel

example : observedReply (step chain.1 (.run none
    (["list-keys", "-T", "queue", "-F", "#{key_string}", "z"].map bytes))).2 =
    some (.ok, [bytes "z"], none) := by decide +kernel

end Tmuxspec.Server.Exec.KeysCases
