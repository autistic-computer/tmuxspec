import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace ExclusionFixtures

def renamedParams (hook : String) : Params :=
  let renamed : Options.Row :=
    { name := bytes "session-renamed", type := .string, server := false, session := true,
      window := false, pane := false, isArray := false, isHook := true, isStyle := false,
      isColour := false, minimum := 0, maximum := 0, choices := [],
      defaultStr := some (bytes hook), defaultNum := 0,
      defaultArr := none, separator := some [], pattern := none, unit := none }
  { exclParams with catalog := { exclParams.catalog with rows := exclParams.catalog.rows.push renamed } }

def heldFiles : QueueInputs :=
  { build := Queue.Cases.fixtureBuilder
    files := [(bytes "/a.conf", bytes "rename-session -t main renamed\nsource-file /b.conf\n"),
      (bytes "/b.conf", bytes "display-message -p b\n")] }

def hookHomeFiles : QueueInputs :=
  { build := Queue.Cases.fixtureBuilder
    files := [(bytes "/a.conf", bytes "rename-session -t main renamed\n")]
    callers := [(none, { directory := some (bytes "/") })] }

def hookMain (hook : String) : QueueState :=
  qStep (renamedParams hook) baseQInputs (queued (initial (renamedParams hook))) none
    ["new-session", "-d", "-s", "main"]

def heldWaiting : QueueState :=
  qStep (renamedParams "wait-for held") baseQInputs
    (qAddClient (hookMain "wait-for held") "client-40001" (some 0)) (some 0)
    ["rename-session", "-t", "main", "renamed"]

theorem hookMain_reach (hook : String) : Reachable (renamedParams hook) (noteState (hookMain hook)) :=
  qStep_reachable Reachable.boot rfl

theorem heldWaiting_reach : Reachable (renamedParams "wait-for held") (noteState heldWaiting) :=
  qStep_reachable (qAddClient_reachable (hookMain_reach _) _ _) (by decide +kernel)

end ExclusionFixtures

open ExclusionFixtures

theorem excl_wait_for_behind_hook :
    ExclusionWitness "wait-for" "command-line commands behind a waiting hook" :=
  queued_of_check heldWaiting_reach
    (inputs := baseQInputs)
    (client := none)
    (argv := ["wait-for", "-S", "held"].map bytes)
    (by decide +kernel)

theorem excl_source_file_behind_job :
    ExclusionWitness "source-file" "hook behind a command-line job" :=
  queued_of_check (hookMain_reach "display-message -p hook")
    (inputs := heldFiles)
    (client := none)
    (argv := ["source-file", "/a.conf"].map bytes)
    (by decide +kernel)

theorem excl_source_file_hook_home :
    ExclusionWitness "source-file" "relative source-file in a hook with no client" :=
  queued_of_check (hookMain_reach "source-file b.conf")
    (inputs := hookHomeFiles)
    (client := none)
    (argv := ["source-file", "/a.conf"].map bytes)
    (by decide +kernel)

end Tmuxspec.Server.Exec
