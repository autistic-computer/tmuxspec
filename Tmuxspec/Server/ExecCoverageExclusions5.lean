import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def lostSourceParams : Params :=
  let renamed : Options.Row :=
    { name := bytes "session-renamed", type := .string, server := false, session := true,
      window := false, pane := false, isArray := false, isHook := true, isStyle := false,
      isColour := false, minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes "source-file /held.conf"), defaultNum := 0,
      defaultArr := none, separator := some [], pattern := none, unit := none }
  { exclParams with
    catalog := { rows := exclRows ++ #[Options.catalog.rows[60]!, Options.catalog.rows[61]!, renamed], renames := [] } }

def lostSourceInputs : QueueInputs :=
  { baseQInputs with files := [(bytes "/held.conf", bytes "wait-for held\n")] }

def qLostSource : QueueState :=
  let start := queued (initial lostSourceParams)
  let main := qStep lostSourceParams lostSourceInputs start none ["new-session", "-d", "-s", "main"]
  let other := qStep lostSourceParams lostSourceInputs main none ["new-session", "-d", "-s", "other"]
  let first := qAddClient other "client-40001" (some 0)
  let second := qAddClient first "client-40002" (some 1)
  qStep lostSourceParams lostSourceInputs second (some 1) ["rename-session", "renamed"]

theorem qLostSource_reach : Reachable lostSourceParams (noteState qLostSource) :=
  qStep_reachable (qAddClient_reachable (qAddClient_reachable
    (qStep_reachable (qStep_reachable Reachable.boot rfl) rfl) _ _) _ _) (by decide +kernel)

theorem excl_detach_client_lost_source :
    ExclusionWitness "detach-client" "lost client's source completion in another queue" :=
  queued_of_check qLostSource_reach
    (inputs := lostSourceInputs)
    (client := some 0)
    (argv := ["detach-client", "-s", "renamed"].map bytes)
    (by decide +kernel)

theorem excl_kill_session_lost_source :
    ExclusionWitness "kill-session" "lost client's source completion in another queue" :=
  queued_of_check qLostSource_reach
    (inputs := lostSourceInputs)
    (client := some 0)
    (argv := ["kill-session", "-t", "renamed"].map bytes)
    (by decide +kernel)

theorem excl_kill_window_lost_source :
    ExclusionWitness "kill-window" "lost client's source completion in another queue" :=
  queued_of_check qLostSource_reach
    (inputs := lostSourceInputs)
    (client := some 0)
    (argv := ["kill-window", "-t", "renamed:0"].map bytes)
    (by decide +kernel)

theorem excl_kill_pane_lost_source :
    ExclusionWitness "kill-pane" "lost client's source completion in another queue" :=
  queued_of_check qLostSource_reach
    (inputs := lostSourceInputs)
    (client := some 0)
    (argv := ["kill-pane", "-t", "renamed:0.0"].map bytes)
    (by decide +kernel)

theorem excl_unlink_window_lost_source :
    ExclusionWitness "unlink-window" "lost client's source completion in another queue" :=
  queued_of_check qLostSource_reach
    (inputs := lostSourceInputs)
    (client := some 0)
    (argv := ["unlink-window", "-k", "-t", "renamed:0"].map bytes)
    (by decide +kernel)

theorem excl_break_pane_lost_source :
    ExclusionWitness "break-pane" "lost client's source completion in another queue" :=
  queued_of_check qLostSource_reach
    (inputs := lostSourceInputs)
    (client := some 0)
    (argv := ["break-pane", "-d", "-s", "renamed:0.0", "-t", "main:1"].map bytes)
    (by decide +kernel)

theorem excl_join_pane_lost_source :
    ExclusionWitness "join-pane" "lost client's source completion in another queue" :=
  queued_of_check qLostSource_reach
    (inputs := lostSourceInputs)
    (client := some 0)
    (argv := ["join-pane", "-d", "-s", "renamed:0.0", "-t", "main:0.0"].map bytes)
    (by decide +kernel)

theorem excl_move_pane_lost_source :
    ExclusionWitness "move-pane" "lost client's source completion in another queue" :=
  queued_of_check qLostSource_reach
    (inputs := lostSourceInputs)
    (client := some 0)
    (argv := ["move-pane", "-d", "-s", "renamed:0.0", "-t", "main:0.0"].map bytes)
    (by decide +kernel)

theorem excl_move_window_lost_source :
    ExclusionWitness "move-window" "lost client's source completion in another queue" :=
  queued_of_check qLostSource_reach
    (inputs := lostSourceInputs)
    (client := some 0)
    (argv := ["move-window", "-d", "-s", "renamed:0", "-t", "main:1"].map bytes)
    (by decide +kernel)

def lostSourceGuestInputs : QueueInputs :=
  { lostSourceInputs with accounts := [(false, 1001, bytes "guest")] }

def qLostSourceGuest : QueueState :=
  let start := queued (initial lostSourceParams)
  let main := qStep lostSourceParams lostSourceGuestInputs start none ["new-session", "-d", "-s", "main"]
  let other := qStep lostSourceParams lostSourceGuestInputs main none ["new-session", "-d", "-s", "other"]
  let acl := qStep lostSourceParams lostSourceGuestInputs other none ["server-access", "-a", "guest"]
  let first := qAddClient acl "client-40001" (some 0)
  let second := qAddClient first "client-40002" (some 1) true { uid := some 1001 }
  qStep lostSourceParams lostSourceGuestInputs second (some 1) ["rename-session", "renamed"]

theorem qLostSourceGuest_reach : Reachable lostSourceParams (noteState qLostSourceGuest) :=
  qStep_reachable (qAddClient_reachable (qAddClient_reachable
    (qStep_reachable (qStep_reachable (qStep_reachable Reachable.boot rfl) rfl) rfl) _ _)
    "client-40002" (some 1) true { uid := some 1001 }) (by decide +kernel)

theorem excl_server_access_lost_source :
    ExclusionWitness "server-access" "lost client's source completion in another queue" :=
  queued_of_check qLostSourceGuest_reach
    (inputs := lostSourceGuestInputs)
    (client := some 0)
    (argv := ["server-access", "-d", "guest"].map bytes)
    (by decide +kernel)

theorem disconnect_lost_source :
    (match disconnectClient lostSourceParams lostSourceInputs qLostSource 1 with
      | .outside reason => reason == bytes lostSourceFailure
      | _ => false) = true := by
  decide +kernel

end Tmuxspec.Server.Exec
