import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

private def savedNextSweep : Full :=
  let alpha := stepWith exclParams (initial exclParams) ["new-session", "-d", "-s", "alpha"]
  let bravo := stepWith exclParams alpha ["new-session", "-d", "-s", "bravo"]
  let charlie := stepWith exclParams bravo ["new-session", "-d", "-s", "charlie"]
  let linked := stepWith exclParams charlie ["link-window", "-d", "-s", "alpha:0", "-t", "charlie:1"]
  let live := addClientWith linked "walker" (some 0)
  stepWith exclParams live ["set-option", "-t", "bravo", "destroy-unattached", "on"]

private theorem savedNextSweep_reachable : Reachable exclParams savedNextSweep := by
  unfold savedNextSweep
  apply stepWith_reachable
  apply addClientWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  exact .initial

private def savedNextArgs : String → List String
  | "join-pane" | "move-pane" => ["-d", "-s", "alpha:0.0", "-t", "charlie:0.0"]
  | "kill-pane" => ["-t", "alpha:0.0"]
  | _ => ["-t", "alpha:0"]

theorem excl_unattached_sweep_saved_next (name : String)
    (command : name ∈ ["join-pane", "kill-pane", "kill-window", "move-pane"]) :
    ExclusionWitness name "unattached sweep closed saved next session" := by
  refine direct_of_check savedNextSweep_reachable (inv := { client := some 0 })
    (argv := (name :: savedNextArgs name).map bytes) ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at command
  rcases command with rfl | rfl | rfl | rfl <;> decide +kernel

private def groupedSavedNext : Full :=
  let alpha := stepWith exclParams (initial exclParams) ["new-session", "-d", "-s", "alpha"]
  let bravo := stepWith exclParams alpha ["new-session", "-d", "-s", "bravo", "-t", "alpha"]
  let charlie := stepWith exclParams bravo ["new-session", "-d", "-s", "charlie"]
  let linked := stepWith exclParams charlie ["link-window", "-d", "-s", "alpha:0", "-t", "charlie:1"]
  let live := addClientWith linked "walker" (some 0)
  stepWith exclParams live ["set-option", "-t", "bravo", "destroy-unattached", "on"]

private theorem groupedSavedNext_reachable : Reachable exclParams groupedSavedNext := by
  unfold groupedSavedNext
  apply stepWith_reachable
  apply addClientWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  apply stepWith_reachable
  exact .initial

theorem excl_unattached_sweep_saved_next_grouped :
    ExclusionWitness "kill-window" "unattached sweep closed saved next session" :=
  direct_of_check groupedSavedNext_reachable (inv := { client := some 0 })
    (argv := ["kill-window", "-t", "alpha:0"].map bytes) (by decide +kernel)

end Tmuxspec.Server.Exec
