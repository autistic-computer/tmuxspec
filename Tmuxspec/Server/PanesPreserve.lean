import Tmuxspec.Server.PanesZoomThm
import Tmuxspec.Server.PanesZoomOutputExamples
import Tmuxspec.Server.PanesZoomReviewExamples
import Tmuxspec.Server.PanesZoomCommands

namespace Tmuxspec.Server.Panes

theorem panesPreserve :
    ∀ g st inv cmd step, WellFormed st → Ungrouped st → PaneCountsFit st →
      ¬ Exceptional g st inv cmd → run g st inv cmd = some step → WellFormed step.state := by
  intro g st inv cmd step wf ungrouped counts ordinary ran
  exact run_wellFormed_all wf ungrouped counts ran ordinary

theorem panesPreserveZoom :
    ∀ g st inv cmd step, ZoomOKState g st → WellFormed st → Ungrouped st → PaneCountsFit st →
      AllTiled st → TileBounds g st inv cmd → ¬ Exceptional g st inv cmd →
      runUnchecked g st inv cmd = some step → WellFormed step.state ∧ ZoomOKState g step.state := by
  intro g st inv cmd step zoomOK wf ungrouped counts tiles bounds ordinary ran
  exact ⟨runUnchecked_wellFormed wf ungrouped counts ran ordinary,
    run_zoomOK zoomOK wf ungrouped counts tiles bounds ran ordinary⟩

theorem panesPreserveUngrouped :
    ∀ g st inv cmd step, Ungrouped st → run g st inv cmd = some step → Ungrouped step.state := by
  intro g st inv cmd step ungrouped ran
  exact run_ungrouped ungrouped ran

theorem paneCount_le_registry {st : State} {w : Window} (live : w ∈ st.windows) :
    w.panes.length ≤ (paneRegistry st).length := by
  have h := (flatMap_has_sublist live (fun w => w.panes.map Pane.id)).length_le
  simpa only [List.length_map, paneRegistry, paneOwners_ids] using h

theorem run_paneCountsFit_of_registry_room {g : Given} {st : State} {inv : Invocation}
    {cmd : Command} {step : Step} (wf : WellFormed st)
    (ran : run g st inv cmd = some step) (room : (paneRegistry st).length + 1 < 4294967296) :
    PaneCountsFit step.state := by
  have delta := (run_panes_changed wf ran).1
  have bound : (paneRegistry step.state).length ≤ (paneRegistry st).length + 1 := by
    rcases delta with same | ⟨_, added⟩ | ⟨_, removed⟩
    · have h := same.length_eq
      omega
    · have h := added.length_eq
      simp only [List.length_cons] at h
      omega
    · rcases removed with ⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩
      all_goals
        rw [h]
        exact Nat.le_succ_of_le (List.length_filter_le _ _)
  exact fun _ live => Nat.lt_of_le_of_lt (Nat.le_trans (paneCount_le_registry live) bound) room

theorem paneCountsFit_lost_at_boundary {out : State} {before after : Window}
    (boundary : before.panes.length = 4294967295) (live : after ∈ out.windows)
    (growth : after.panes.length = before.panes.length + 1) :
    ¬ PaneCountsFit out :=
  paneCountsFit_split_boundary boundary live growth

end Tmuxspec.Server.Panes
