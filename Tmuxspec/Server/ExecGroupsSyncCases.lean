import Tmuxspec.Server.ExecSyncFixtureThm

namespace Tmuxspec.Server.Exec

theorem exe_fold_group_collision_desync :
    let exe := groupCollisionTrace.foldl (fun exe req => (step exe req).1) syncFixtureBoot
    Server.WellFormed exe.full.state ∧
      Groups.GroupsOK exe.full.state ∧
      ¬ Groups.Synchronized exe.full.state ∧
      TraceSyncException syncFixtureBoot groupCollisionTrace := by
  have reached := exe_fold_reachable syncFixtureBoot_reachable groupCollisionTrace
  have isFalse : Groups.isSynchronized
      (groupCollisionTrace.foldl (fun exe req => (step exe req).1) syncFixtureBoot).full.state = false := by
    rw [syncFixtureBoot_eq]
    exact groupCollisionTrace_rows_not_synchronized
  have notSync : ¬ Groups.Synchronized
      (groupCollisionTrace.foldl (fun exe req => (step exe req).1) syncFixtureBoot).full.state :=
    Groups.isSynchronized_false_not_synchronized isFalse
  have exc : TraceSyncException syncFixtureBoot groupCollisionTrace :=
    Classical.byContradiction fun noExc =>
      notSync (exe_fold_synchronized_from syncFixtureBoot groupCollisionTrace
        syncFixtureBoot_reachable (initial_synchronized syncFixtureParams) noExc)
  exact ⟨reached.wellFormed.server, reached.groupsOK, notSync, exc⟩

theorem exe_fold_grouped_new_session_sync :
    let exe := groupedNewSessionTrace.foldl (fun exe req => (step exe req).1) syncFixtureBoot
    exe.full.state.sessions.any (·.group.isSome) = true ∧
      Groups.GroupsOK exe.full.state ∧
      Groups.Synchronized exe.full.state := by
  have reached := exe_fold_reachable syncFixtureBoot_reachable groupedNewSessionTrace
  have checks :
      let st := (groupedNewSessionTrace.foldl (fun exe req => (step exe req).1) syncFixtureBoot).full.state
      (st.sessions.any (·.group.isSome) && Groups.isSynchronized st) = true := by
    rw [syncFixtureBoot_eq]
    exact groupedNewSessionTrace_rows_checks
  have ⟨hasGrp, isSync⟩ := Bool.and_eq_true_iff.mp checks
  exact ⟨hasGrp, reached.groupsOK, synchronized_of_isSynchronized isSync⟩

end Tmuxspec.Server.Exec
