import Tmuxspec.Server.ExecDispositionRenumberFixtureThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures
open DispositionCases

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private def visitWalkFrom (params : Params) (boot : Full) : Full :=
  let alpha := stepWith params boot ["new-session", "-d", "-s", "alpha"]
  let bravo := stepWith params alpha ["new-session", "-d", "-s", "bravo"]
  let charlie := stepWith params bravo ["new-session", "-d", "-s", "charlie"]
  let zulu := stepWith params charlie ["new-session", "-d", "-s", "zulu"]
  let live := addClientWith (addClientWith zulu "keeper" (some 0)) "leaver" (some 3)
  let bravoSwept := stepWith params live ["set-option", "-t", "bravo", "destroy-unattached", "on"]
  stepWith params bravoSwept ["set-option", "-t", "charlie", "destroy-unattached", "on"]

private def visitWalkSweep : Full := visitWalkFrom exclParams (initial exclParams)

private theorem visitWalkSweep_reachable : Reachable exclParams visitWalkSweep := by
  unfold visitWalkSweep visitWalkFrom
  apply stepWith_reachable
  apply stepWith_reachable
  apply addClientWith_reachable
  apply addClientWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  exact .initial

private theorem visitWalkSweep_checked (inv : Invocation) (argv : List Bytes) (name form : String) :
    checkDirect exclParams visitWalkSweep inv argv name form =
      checkDirect renumberParams (visitWalkFrom renumberParams renumberBoot) inv argv name form := by
  unfold visitWalkSweep
  rw [exclParams_rows, renumberBoot_checked]

private def visitWalkArgs : String → List String
  | "break-pane" => ["-d", "-s", "zulu:0.0", "-t", "alpha:1"]
  | "join-pane" | "move-pane" => ["-d", "-s", "zulu:0.0", "-t", "alpha:0.0"]
  | "kill-pane" => ["-t", "zulu:0.0"]
  | "kill-window" => ["-t", "zulu:0"]
  | "move-window" => ["-d", "-s", "zulu:0", "-t", "alpha:1"]
  | "unlink-window" => ["-k", "-t", "zulu:0"]
  | _ => []

theorem excl_unattached_sweep_visit_walk_skip (name : String)
    (command : name ∈ ["break-pane", "join-pane", "kill-pane", "kill-window", "move-pane",
      "move-window", "unlink-window"]) :
    ExclusionWitness name "unattached sweep walk skips a session" := by
  refine direct_of_check visitWalkSweep_reachable (inv := { client := some 0 })
    (argv := (name :: visitWalkArgs name).map bytes) ?_
  rw [visitWalkSweep_checked]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at command
  rcases command with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end Tmuxspec.Server.Exec
