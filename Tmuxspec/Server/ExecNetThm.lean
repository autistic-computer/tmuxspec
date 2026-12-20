import Tmuxspec.Server.ExecExeThm
import Tmuxspec.Server.ExecDispositionThm
import Tmuxspec.Server.ExecGroupsSyncThm
import Tmuxspec.Server.PanesPreserve
import Tmuxspec.Server.PanesGroupsThm
import Tmuxspec.Server.PanesFloatingGroupsThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

abbrev PaneException := Given → State → Invocation → Parse.Cmd → Prop

def PanesPreserve (exception : PaneException) (st : State) : Prop :=
  ∀ g inv cmd result, Server.WellFormed st → Groups.GroupsOK st → Groups.Synchronized st →
    ¬ exception g st inv cmd → Panes.runWithGroups g st inv cmd = some result →
    Server.WellFormed result.state ∧ Groups.GroupsOK result.state ∧ Groups.Synchronized result.state

def ExceptionalCommand (exception : PaneException) (params : Params) (full : Full)
    (inv : Invocation) (cmd : Parse.Cmd) : Prop :=
  let g := givenForCommand params full inv cmd
  Groups.GroupedInputException g full.state inv cmd ∨ exception g full.state inv cmd

def InputSafe (exception : PaneException) (params : Params) (full : Full)
    (inv : Invocation) (argv : List Bytes) : Prop :=
  ∀ cmd, prepare full argv = .ok cmd → ¬ ExceptionalCommand exception params full inv cmd

theorem familyStep_sound {exception : PaneException}
    {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (panes : PanesPreserve exception full.state)
    (ok : FullInvariant full)
    (safe : ¬ ExceptionalCommand exception params full inv cmd) :
    familyStep params full inv cmd = familyStep params full inv cmd false ∧
      familyStepChecked params full inv cmd = (familyStep params full inv cmd false).map Except.ok ∧
      ∀ result, familyStep params full inv cmd false = some result →
        Server.WellFormed result.state ∧ Groups.GroupsOK result.state ∧ Groups.Synchronized result.state := by
  let g := givenForCommand params full inv cmd
  have sess := session_runWithGroups_sound (g := g) (inv := inv) (cmd := cmd)
    ok.1.server ok.2.1 ok.2.2 (fun h => safe (.inl h))
  refine ⟨?_, ?_, ?_⟩
  · simp [familyStep, g, sess.1]
  · unfold familyStepChecked familyStep
    simp only [ite_false, Bool.false_eq_true]
    change ((Sessions.runWithGroupsChecked g full.state inv cmd).orElse fun _ =>
      (Panes.runWithGroups g full.state inv cmd).map Except.ok) =
      ((runSessionUnchecked g full.state inv cmd).orElse fun _ => Panes.runWithGroups g full.state inv cmd).map Except.ok
    rw [sess.2.1]
    cases runSessionUnchecked g full.state inv cmd <;> rfl
  · intro result ran
    unfold familyStep at ran
    dsimp only at ran
    cases chosen : runSessionUnchecked g full.state inv cmd with
    | some raw =>
      have eq : raw = result := by simpa [g, chosen, Option.orElse] using ran
      exact eq ▸ sess.2.2 raw chosen
    | none =>
      exact panes g inv cmd result ok.1.server ok.2.1 ok.2.2 (fun h => safe (.inr h))
        (by simpa [g, chosen, Option.orElse] using ran)

theorem publishFamily_fullInvariant {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {raw : Step} (ok : FullInvariant full)
    (sound : Server.WellFormed raw.state ∧ Groups.GroupsOK raw.state ∧ Groups.Synchronized raw.state) :
    ValidFullOutcome (publishFamily params full inv cmd raw) := by
  intro result ran
  cases status : raw.status <;> simp only [publishFamily, status] at ran <;> cases ran
  all_goals exact ⟨⟨sound.1, familyEnvironment_matches _ _ _ _ _, ok.1.buffers, trivial⟩, sound.2.1, sound.2.2⟩

theorem publishFamily_valid {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {raw : Step} (wf : WellFormed full) (sound : Server.WellFormed raw.state) :
    ValidOutcome (publishFamily params full inv cmd raw) := by
  intro result ran
  cases status : raw.status <;> simp only [publishFamily, status] at ran <;> cases ran
  all_goals exact ⟨sound, familyEnvironment_matches _ _ _ _ _, wf.buffers, trivial⟩

theorem checkFamily_eq_publish {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    {raw : Step} :
    checkFamily params full inv cmd raw = publishFamily params full inv cmd raw ↔
      (∃ reason, raw.status = .outside reason) ∨ Server.WellFormed raw.state := by
  cases status : raw.status
  case outside reason => simp [checkFamily, publishFamily, status]
  all_goals
    by_cases sound : Server.WellFormed raw.state <;>
      simp [checkFamily, publishFamily, status, sound]

theorem family_without_net_full {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (ok : FullInvariant full)
    (sameStep : familyStepChecked params full inv cmd = (familyStep params full inv cmd false).map Except.ok)
    (sound : ∀ raw, familyStep params full inv cmd false = some raw →
      Server.WellFormed raw.state ∧ Groups.GroupsOK raw.state ∧ Groups.Synchronized raw.state) :
    runFamily params full inv cmd = runFamily params full inv cmd false ∧
      ValidFullOutcome (runFamily params full inv cmd false) := by
  simp only [runFamily, ite_true, Bool.false_eq_true, ite_false, sameStep]
  split
  · exact ⟨rfl, by intro _ h; cases h⟩
  · cases ran : familyStep params full inv cmd false with
    | none => simp only [Option.map_none]; exact ⟨trivial, by intro _ h; cases h⟩
    | some raw =>
      simp only [Option.map_some]
      split
      · refine ⟨rfl, ?_⟩
        intro result h
        split at h <;> cases h
        all_goals exact ok
      · exact ⟨checkFamily_eq_publish.mpr (.inr (sound raw ran).1),
          publishFamily_fullInvariant ok (sound raw ran)⟩

theorem family_without_net {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (wf : WellFormed full)
    (sameStep : familyStepChecked params full inv cmd = (familyStep params full inv cmd false).map Except.ok)
    (sound : ∀ raw, familyStep params full inv cmd false = some raw → Server.WellFormed raw.state) :
    runFamily params full inv cmd = runFamily params full inv cmd false ∧
      ValidOutcome (runFamily params full inv cmd false) := by
  simp only [runFamily, ite_true, Bool.false_eq_true, ite_false, sameStep]
  split
  · exact ⟨rfl, by intro _ h; cases h⟩
  · cases ran : familyStep params full inv cmd false with
    | none => simp only [Option.map_none]; exact ⟨trivial, by intro _ h; cases h⟩
    | some raw =>
      simp only [Option.map_some]
      split
      · refine ⟨rfl, ?_⟩
        intro result h
        split at h <;> cases h
        all_goals exact wf
      · exact ⟨checkFamily_eq_publish.mpr (.inr (sound raw ran)), publishFamily_valid wf (sound raw ran)⟩

theorem command_without_net {exception : PaneException}
    {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (panes : PanesPreserve exception full.state)
    (ok : FullInvariant full)
    (safe : ¬ ExceptionalCommand exception params full inv cmd) :
    executeCommand params full inv cmd = executeCommand params full inv cmd false ∧
      ValidOutcome (executeCommand params full inv cmd false) := by
  have stepSound := familyStep_sound panes ok safe
  unfold executeCommand
  dsimp only
  split
  · exact ⟨rfl, by intro _ h; cases h⟩
  · exact ⟨rfl, by intro _ h; cases h⟩
  all_goals
    split
    · exact ⟨rfl, runMaintenance_wellFormed ok.1⟩
    split
    · exact ⟨rfl, preserves_valid ok.1 (fun _ ran => runDisplayMessage_frame ran)⟩
    split
    · exact ⟨rfl, runOptions_wellFormed ok.1⟩
    · split
      · exact ⟨rfl, runEnvironment_wellFormed ok.1⟩
      · split
        · exact ⟨rfl, runBuffer_wellFormed ok.1⟩
        · split
          · exact ⟨rfl, runClients_wellFormed ok.1⟩
          · split
            · exact ⟨rfl, runKeys_wellFormed ok.1⟩
            · cases hDispose : windowDispositionStep params full inv cmd with
              | some step =>
                have sound := windowDispositionStep_preserves ⟨ok.1.server, ok.2.1, ok.2.2⟩ hDispose
                have checked := publishDisposition_without_net ok.1 sound
                exact ⟨checked.1, fun result ran => (checked.2 result ran).1⟩
              | none =>
                cases hChk : checkedPaneStep params full inv cmd with
                  | some step =>
                    have hWf := (checkedPaneStep_wellFormed ok.1.server ok.2.1 hChk).1
                    exact ⟨runJson_eq_publishJson hWf, publishJson_valid ok.1 hWf⟩
                  | none => exact family_without_net ok.1 stepSound.2.1 (fun _ h => (stepSound.2.2 _ h).1)

theorem execute_without_net {exception : PaneException}
    {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (panes : PanesPreserve exception full.state)
    (ok : FullInvariant full)
    (safe : ¬ ExceptionalCommand exception params full inv cmd) :
    execute params full inv cmd = execute params full inv cmd false ∧
      ValidOutcome (execute params full inv cmd false) :=
  execute_of_command (fun _ => settle_valid) (command_without_net panes ok safe)

theorem net_redundant {exception : PaneException}
    {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    (panes : PanesPreserve exception full.state)
    (ok : FullInvariant full)
    (safe : InputSafe exception params full inv argv) :
    ValidOutcome (dispatchUnchecked params full inv argv) ∧
      dispatch params full inv argv = dispatchUnchecked params full inv argv := by
  have candidate :
      dispatchCandidate params full inv argv = dispatchUnchecked params full inv argv ∧
        ValidOutcome (dispatchUnchecked params full inv argv) := by
    unfold dispatchUnchecked dispatchCandidate
    split
    · exact ⟨rfl, preserves_valid ok.1 (preserves_diagnose _ _)⟩
    · next cmd parsed =>
      exact execute_without_net panes ok (safe cmd parsed)
  refine ⟨candidate.2, ?_⟩
  unfold dispatch
  rw [candidate.1]
  cases ran : dispatchUnchecked params full inv argv with
  | outside reason | rejected _ => rfl
  | step result => exact validate_step (candidate.2 _ ran).server

theorem dispatch_wellFormed_proved {exception : PaneException}
    {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    (panes : PanesPreserve exception full.state)
    (ok : FullInvariant full)
    (safe : InputSafe exception params full inv argv) :
    ValidOutcome (dispatch params full inv argv) := by
  obtain ⟨valid, same⟩ := net_redundant panes ok safe
  rw [same]
  exact valid

theorem dispatchUnchecked_ne_invariant (params : Params) (full : Full) (inv : Invocation) (argv : List Bytes)
    {rejection : InvariantCheck} :
    dispatchUnchecked params full inv argv ≠ .rejected rejection := by
  unfold dispatchUnchecked dispatchCandidate
  split
  · exact diagnose_ne_invariant _ _
  · next cmd _ =>
    refine execute_ne_invariant (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad) ?_
    simp only [runFamily, Bool.false_eq_true, ite_false]
    split
    · exact beyond_ne_invariant _
    · cases ran : familyStep params full inv cmd false with
      | none => exact beyond_ne_invariant _
      | some raw =>
        simp only [Option.map_some]
        split
        · cases raw.status <;> intro h <;> cases h
        · cases status : raw.status <;> simp [publishFamily, status, familyOutside]

theorem invariant_net_unused {exception : PaneException}
    {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    (panes : PanesPreserve exception full.state)
    (ok : FullInvariant full)
    {rejection : InvariantCheck}
    (fault : dispatch params full inv argv = .rejected rejection) :
    ∃ cmd, prepare full argv = .ok cmd ∧ ExceptionalCommand exception params full inv cmd := by
  apply Classical.byContradiction
  intro absent
  have safe : InputSafe exception params full inv argv := fun cmd parsed bad => absent ⟨cmd, parsed, bad⟩
  exact dispatchUnchecked_ne_invariant _ _ _ _
    ((net_redundant panes ok safe).2.symm.trans fault)

theorem familyStep_sound_ungrouped_plain {exception : PaneException}
    {params : Params} {full : Full} {inv : Invocation} {cmd : Parse.Cmd}
    (panes : PanesPreserve exception full.state)
    (wf : WellFormed full) (ungrouped : Ungrouped full.state)
    (plain : Sessions.Plain (givenForCommand params full inv cmd) full.state cmd)
    (safePane : ¬ exception (givenForCommand params full inv cmd) full.state inv cmd) :
    familyStep params full inv cmd = familyStep params full inv cmd false ∧
      familyStepChecked params full inv cmd = (familyStep params full inv cmd false).map Except.ok ∧
      ∀ result, familyStep params full inv cmd false = some result →
        Server.WellFormed result.state ∧ Groups.GroupsOK result.state ∧ Groups.Synchronized result.state := by
  let g := givenForCommand params full inv cmd
  have sess := session_runWithGroups_ungrouped_plain (g := g) (inv := inv) (cmd := cmd)
    wf.server ungrouped plain
  have groups := Groups.allUngrouped_groupsOK ungrouped
  have sync := Groups.allUngrouped_synchronized ungrouped
  refine ⟨?_, ?_, ?_⟩
  · simp [familyStep, g, sess.1]
  · unfold familyStepChecked familyStep
    simp only [ite_false, Bool.false_eq_true]
    change ((Sessions.runWithGroupsChecked g full.state inv cmd).orElse fun _ =>
      (Panes.runWithGroups g full.state inv cmd).map Except.ok) =
      ((runSessionUnchecked g full.state inv cmd).orElse fun _ => Panes.runWithGroups g full.state inv cmd).map Except.ok
    rw [sess.2.1]
    cases runSessionUnchecked g full.state inv cmd <;> rfl
  · intro result ran
    unfold familyStep at ran
    dsimp only at ran
    cases chosen : runSessionUnchecked g full.state inv cmd with
    | some raw =>
      have eq : raw = result := by simpa [g, chosen, Option.orElse] using ran
      exact eq ▸ sess.2.2 raw chosen
    | none =>
      exact panes g inv cmd result wf.server groups sync safePane
        (by simpa [g, chosen, Option.orElse] using ran)

theorem net_redundant_plain {exception : PaneException}
    {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    (panes : PanesPreserve exception full.state)
    (wf : WellFormed full) (ungrouped : Ungrouped full.state)
    (plain : ∀ cmd, prepare full argv = .ok cmd →
      Sessions.Plain (givenForCommand params full inv cmd) full.state cmd)
    (safePane : ∀ cmd, prepare full argv = .ok cmd →
      ¬ exception (givenForCommand params full inv cmd) full.state inv cmd) :
    ValidOutcome (dispatchUnchecked params full inv argv) ∧
      dispatch params full inv argv = dispatchUnchecked params full inv argv := by
  have candidate :
      dispatchCandidate params full inv argv = dispatchUnchecked params full inv argv ∧
        ValidOutcome (dispatchUnchecked params full inv argv) := by
    unfold dispatchUnchecked dispatchCandidate
    split
    · exact ⟨rfl, preserves_valid wf (preserves_diagnose _ _)⟩
    · next cmd parsed =>
      have stepSound := familyStep_sound_ungrouped_plain panes wf ungrouped (plain cmd parsed) (safePane cmd parsed)
      have cmdEq : executeCommand params full inv cmd = executeCommand params full inv cmd false ∧
          ValidOutcome (executeCommand params full inv cmd false) := by
        unfold executeCommand
        dsimp only
        split
        · exact ⟨rfl, by intro _ h; cases h⟩
        · exact ⟨rfl, by intro _ h; cases h⟩
        all_goals
          split
          · exact ⟨rfl, runMaintenance_wellFormed wf⟩
          split
          · exact ⟨rfl, preserves_valid wf (fun _ ran => runDisplayMessage_frame ran)⟩
          split
          · exact ⟨rfl, runOptions_wellFormed wf⟩
          · split
            · exact ⟨rfl, runEnvironment_wellFormed wf⟩
            · split
              · exact ⟨rfl, runBuffer_wellFormed wf⟩
              · split
                · exact ⟨rfl, runClients_wellFormed wf⟩
                · split
                  · exact ⟨rfl, runKeys_wellFormed wf⟩
                  · cases hDispose : windowDispositionStep params full inv cmd with
                    | some step =>
                      have sound := windowDispositionStep_preserves
                        ⟨wf.server, Groups.allUngrouped_groupsOK ungrouped,
                          Groups.allUngrouped_synchronized ungrouped⟩ hDispose
                      have checked := publishDisposition_without_net wf sound
                      exact ⟨checked.1, fun result ran => (checked.2 result ran).1⟩
                    | none =>
                      cases hChk : checkedPaneStep params full inv cmd with
                        | some step =>
                          have hWf := (checkedPaneStep_wellFormed wf.server
                            (Groups.allUngrouped_groupsOK ungrouped) hChk).1
                          exact ⟨runJson_eq_publishJson hWf, publishJson_valid wf hWf⟩
                        | none => exact family_without_net wf stepSound.2.1 (fun _ h => (stepSound.2.2 _ h).1)
      exact execute_of_command (fun _ => settle_valid) cmdEq
  refine ⟨candidate.2, ?_⟩
  unfold dispatch
  rw [candidate.1]
  cases ran : dispatchUnchecked params full inv argv with
  | outside reason | rejected _ => rfl
  | step result => exact validate_step (candidate.2 _ ran).server

theorem invariant_net_unused_plain {exception : PaneException}
    {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    (panes : PanesPreserve exception full.state)
    (wf : WellFormed full) (ungrouped : Ungrouped full.state)
    (plain : ∀ cmd, prepare full argv = .ok cmd →
      Sessions.Plain (givenForCommand params full inv cmd) full.state cmd) :
    (∃ cmd, prepare full argv = .ok cmd ∧ exception (givenForCommand params full inv cmd) full.state inv cmd) ∨
      ∀ rejection, dispatch params full inv argv ≠ .rejected rejection := by
  classical
  by_cases exc : ∃ cmd, prepare full argv = .ok cmd ∧
      exception (givenForCommand params full inv cmd) full.state inv cmd
  · exact Or.inl exc
  · refine Or.inr fun rejection fault => ?_
    have safePane : ∀ cmd, prepare full argv = .ok cmd →
        ¬ exception (givenForCommand params full inv cmd) full.state inv cmd :=
      fun cmd parsed bad => exc ⟨cmd, parsed, bad⟩
    exact dispatchUnchecked_ne_invariant _ _ _ _
      ((net_redundant_plain panes wf ungrouped plain safePane).2.symm.trans fault)

theorem panesPreserve_of_counts {st : State} (counts : Panes.PaneCountsFit st) :
    PanesPreserve Panes.GroupedExceptional st := by
  intro g inv cmd result wf groups sync ordinary ran
  exact Panes.runWithGroups_preserves ⟨wf, groups, sync⟩ counts ran ordinary

theorem net_redundant_closed {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    (ok : FullInvariant full) (counts : Panes.PaneCountsFit full.state)
    (safe : InputSafe Panes.GroupedExceptional params full inv argv) :
    ValidOutcome (dispatchUnchecked params full inv argv) ∧
      dispatch params full inv argv = dispatchUnchecked params full inv argv :=
  net_redundant (panesPreserve_of_counts counts) ok safe

theorem checkedPaneStep_groups {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (ok : FullInvariant full)
    (ordinary : ¬ Panes.GroupedExceptional (givenForCommand params full inv cmd) full.state inv cmd)
    (noBreak : ¬ Panes.FloatingBreakSameGroup (givenForCommand params full inv cmd) full.state inv cmd)
    (ran : checkedPaneStep params full inv cmd = some step) :
    Groups.GroupsOK step.state ∧ Groups.Synchronized step.state :=
  checkedPaneStep_groups_of_safe ok ordinary noBreak ran

theorem checkedPaneStep_preserves {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (ok : FullInvariant full)
    (ordinary : ¬ Panes.GroupedExceptional (givenForCommand params full inv cmd) full.state inv cmd)
    (noBreak : ¬ Panes.FloatingBreakSameGroup (givenForCommand params full inv cmd) full.state inv cmd)
    (ran : checkedPaneStep params full inv cmd = some step) : Panes.GroupStateWF step.state :=
  ⟨(checkedPaneStep_wellFormed ok.1.server ok.2.1 ran).1, checkedPaneStep_groups ok ordinary noBreak ran⟩

theorem runJson_fullInvariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (ok : FullInvariant full)
    (ordinary : ¬ Panes.GroupedExceptional (givenForCommand params full inv cmd) full.state inv cmd)
    (noBreak : ¬ Panes.FloatingBreakSameGroup (givenForCommand params full inv cmd) full.state inv cmd)
    (ran : checkedPaneStep params full inv cmd = some step) :
    runJson full step = publishJson full step ∧ ValidFullOutcome (runJson full step) := by
  have sound := checkedPaneStep_preserves ok ordinary noBreak ran
  have same := runJson_eq_publishJson (full := full) sound.1
  refine ⟨same, ?_⟩
  rw [same]
  exact publishJson_fullInvariant ok sound.1 sound.2

theorem publishDisposition_fullInvariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (ok : FullInvariant full)
    (ran : windowDispositionStep params full inv cmd = some raw) :
    publishDisposition full raw = publishDisposition full raw false ∧
      ValidFullOutcome (publishDisposition full raw) := by
  have sound := windowDispositionStep_preserves ⟨ok.1.server, ok.2.1, ok.2.2⟩ ran
  obtain ⟨same, valid⟩ := publishDisposition_without_net ok.1 sound
  refine ⟨same, ?_⟩
  rw [same]
  exact valid

def ClosedPaneException (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd) : Prop :=
  Panes.GroupedExceptional g st inv cmd ∨ Panes.FloatingBreakSameGroup g st inv cmd

theorem command_without_net_full {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (ok : FullInvariant full) (counts : Panes.PaneCountsFit full.state)
    (safe : ¬ ExceptionalCommand ClosedPaneException params full inv cmd) :
    executeCommand params full inv cmd = executeCommand params full inv cmd false ∧
      ValidFullOutcome (executeCommand params full inv cmd false) := by
  have safePane : ¬ ExceptionalCommand Panes.GroupedExceptional params full inv cmd := by
    intro bad
    exact safe (bad.elim Or.inl (fun h => Or.inr (Or.inl h)))
  have stepSound := familyStep_sound (panesPreserve_of_counts counts) ok safePane
  unfold executeCommand
  dsimp only
  split
  · exact ⟨rfl, by intro _ h; cases h⟩
  · exact ⟨rfl, by intro _ h; cases h⟩
  all_goals
    split
    · exact ⟨rfl, runMaintenance_fullInvariant ok⟩
    split
    · exact ⟨rfl, preserves_fullInvariant ok (fun _ ran => runDisplayMessage_frame ran)⟩
    split
    · exact ⟨rfl, runOptions_fullInvariant ok⟩
    · split
      · exact ⟨rfl, runEnvironment_fullInvariant ok⟩
      · split
        · exact ⟨rfl, runBuffer_fullInvariant ok⟩
        · split
          · exact ⟨rfl, runClients_fullInvariant ok⟩
          · split
            · exact ⟨rfl, runKeys_fullInvariant ok⟩
            · cases hDispose : windowDispositionStep params full inv cmd with
              | some step =>
                exact publishDisposition_without_net ok.1
                  (windowDispositionStep_preserves ⟨ok.1.server, ok.2.1, ok.2.2⟩ hDispose)
              | none =>
                cases hChk : checkedPaneStep params full inv cmd with
                  | some step =>
                    obtain ⟨same, valid⟩ := runJson_fullInvariant ok
                      (fun h => safe (.inr (.inl h))) (fun h => safe (.inr (.inr h))) hChk
                    have unchecked : ValidFullOutcome (publishJson full step) := by rw [← same]; exact valid
                    exact ⟨same, unchecked⟩
                  | none =>
                    exact family_without_net_full ok stepSound.2.1 stepSound.2.2

theorem execute_without_net_full {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (ok : FullInvariant full) (counts : Panes.PaneCountsFit full.state)
    (safe : ¬ ExceptionalCommand ClosedPaneException params full inv cmd) :
    execute params full inv cmd = execute params full inv cmd false ∧
      ValidFullOutcome (execute params full inv cmd false) :=
  execute_of_command (fun _ => settle_validFull) (command_without_net_full ok counts safe)

theorem net_redundant_full {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} (ok : FullInvariant full) (counts : Panes.PaneCountsFit full.state)
    (safe : InputSafe ClosedPaneException params full inv argv) :
    ValidFullOutcome (dispatchUnchecked params full inv argv) ∧
      dispatch params full inv argv = dispatchUnchecked params full inv argv := by
  have candidate :
      dispatchCandidate params full inv argv = dispatchUnchecked params full inv argv ∧
        ValidFullOutcome (dispatchUnchecked params full inv argv) := by
    unfold dispatchUnchecked dispatchCandidate
    split
    · exact ⟨rfl, preserves_fullInvariant ok (preserves_diagnose _ _)⟩
    · next cmd parsed =>
      exact execute_without_net_full ok counts (safe cmd parsed)
  refine ⟨candidate.2, ?_⟩
  unfold dispatch
  rw [candidate.1]
  cases ran : dispatchUnchecked params full inv argv with
  | outside reason | rejected _ => rfl
  | step result => exact validate_step (candidate.2 _ ran).1.server

theorem dispatch_preserves_or_exceptional {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} (ok : FullInvariant full) (counts : Panes.PaneCountsFit full.state) :
    (ValidFullOutcome (dispatchUnchecked params full inv argv) ∧
      dispatch params full inv argv = dispatchUnchecked params full inv argv) ∨
      ∃ cmd, prepare full argv = .ok cmd ∧
        ExceptionalCommand ClosedPaneException params full inv cmd := by
  by_cases safe : InputSafe ClosedPaneException params full inv argv
  · exact Or.inl (net_redundant_full ok counts safe)
  · apply Or.inr
    apply Classical.byContradiction
    intro absent
    exact safe (fun cmd parsed bad => absent ⟨cmd, parsed, bad⟩)

theorem queuedCommand_candidate_without_net {params : Params} {st : State}
    {data : Queue.QueueData} {prep : Queue.Prepared} {inv : Invocation}
    {inputs : QueueInputs} {keys : Keys.Store}
    (ok : FullInvariant (queueFull st data keys)) (counts : Panes.PaneCountsFit st)
    (safe : ¬ QueuedSyncException params st data prep inv inputs keys) :
    queuedCommandWith id params st data prep inv inputs keys =
      queuedCommandWith id params st data prep inv inputs keys false ∧
      ValidFullOutcome (queuedCommandWith id params st data prep inv inputs keys false) := by
  let full := queueFull st data keys
  let givenParams := queuedCommandParams params st data prep inputs
  let caller := callerInvocation inputs st inv
  change (match prep.command.parsed with
      | some cmd => execute givenParams full caller (queuedPaneCommand cmd)
      | none => dispatchCandidate givenParams full caller prep.command.argv) =
    (match prep.command.parsed with
      | some cmd => execute givenParams full caller (queuedPaneCommand cmd) false
      | none => dispatchUnchecked givenParams full caller prep.command.argv) ∧
    ValidFullOutcome (match prep.command.parsed with
      | some cmd => execute givenParams full caller (queuedPaneCommand cmd) false
      | none => dispatchUnchecked givenParams full caller prep.command.argv)
  unfold QueuedSyncException at safe
  cases parsed : prep.command.parsed with
  | some cmd =>
    rw [parsed] at safe
    exact execute_without_net_full ok counts safe
  | none =>
    rw [parsed] at safe
    have input : InputSafe ClosedPaneException givenParams full caller prep.command.argv :=
      fun cmd ran bad => safe ⟨cmd, ran, bad⟩
    obtain ⟨valid, same⟩ := net_redundant_full ok counts input
    rw [dispatch_eq_candidate ok.1] at same
    exact ⟨same, valid⟩

theorem dispatch_preserves_or_exceptional_nonFloating {params : Params} {full : Full}
    {inv : Invocation} {argv : List Bytes} (ok : FullInvariant full)
    (counts : Panes.PaneCountsFit full.state)
    (noFloat : ∀ w ∈ full.state.windows, w.floating = none) :
    (ValidFullOutcome (dispatchUnchecked params full inv argv) ∧
      dispatch params full inv argv = dispatchUnchecked params full inv argv) ∨
      ∃ cmd, prepare full argv = .ok cmd ∧
        ExceptionalCommand Panes.GroupedExceptional params full inv cmd := by
  rcases dispatch_preserves_or_exceptional (params := params) (inv := inv) (argv := argv) ok counts with good | exc
  · exact Or.inl good
  · obtain ⟨cmd, parsed, bad⟩ := exc
    apply Or.inr
    refine ⟨cmd, parsed, ?_⟩
    rcases bad with sess | pane
    · exact Or.inl sess
    · rcases pane with grp | fl
      · exact Or.inr grp
      · exfalso
        obtain ⟨w, hw, hFl⟩ := List.any_eq_true.mp fl.1
        simp [noFloat w hw] at hFl

theorem family_pane_zoomOK {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Step}
    (zoom : Panes.ZoomOKState (givenForCommand params full inv cmd) full.state)
    (wf : WellFormed full) (ungrouped : Ungrouped full.state) (counts : Panes.PaneCountsFit full.state)
    (tiles : Panes.AllTiled full.state)
    (bounds : Panes.TileBounds (givenForCommand params full inv cmd) full.state inv cmd)
    (safe : ¬ ExceptionalCommand Panes.GroupedExceptional params full inv cmd)
    (pane : runSessionUnchecked (givenForCommand params full inv cmd) full.state inv cmd = none)
    (ran : familyStep params full inv cmd = some result) :
    Server.WellFormed result.state ∧
      Panes.ZoomOKState (givenForCommand params full inv cmd) result.state := by
  let g := givenForCommand params full inv cmd
  have sess := session_runWithGroups_sound (g := g) (inv := inv) (cmd := cmd)
    wf.server (Groups.allUngrouped_groupsOK ungrouped) (Groups.allUngrouped_synchronized ungrouped)
    (fun h => safe (.inl h))
  have ordinary : ¬ Panes.Exceptional g full.state inv cmd :=
    fun h => safe (.inr ((Panes.groupedExceptional_ungrouped ungrouped).mpr h))
  apply Panes.panesPreserveZoom _ _ _ _ _ zoom wf.server ungrouped counts tiles bounds ordinary
  rw [← Panes.run_eq_unchecked_of_tiled wf.server tiles bounds]
  rw [← Panes.runWithGroups_ungrouped ungrouped]
  have stepEq : familyStep params full inv cmd = familyStep params full inv cmd false := by
    simp [familyStep, g, sess.1]
  rw [stepEq] at ran
  simpa only [familyStep, g, pane, Bool.false_eq_true, ite_false, Option.orElse] using ran

theorem resizeOne_zoomOK (g : Given) (st : State) (w : Window) (live : w ∈ st.windows)
    (size : Nat × Nat) (wf : Server.WellFormed st) (zoom : Panes.ZoomOKState g st) :
    Panes.ZoomOKState g (Sizes.resizeOne st w live size (some g)).state := by
  let change := Sizes.resizeOne st w live size (some g)
  let resized := Sizes.sizedWindow w size (some (g, st))
  have valid := change.wellFormed wf
  intro out member
  change out ∈ (replaceWindow st resized).windows at member
  obtain ⟨old, prior, same⟩ := List.mem_map.mp member
  change (if old.id == w.id then resized else old) = out at same
  by_cases hit : old.id == w.id
  · simp only [hit, ite_true] at same
    subst out
    intro cache present
    have wasZoomed := Sizes.sizedWindow_zoomed w size (some (g, st))
      (Option.isSome_iff_exists.mpr ⟨cache, present⟩)
    obtain ⟨oldCache, oldPresent⟩ := Option.isSome_iff_exists.mp wasZoomed
    have before := zoom w live oldCache oldPresent
    have tiled : WF resized.layout.root :=
      (Sizes.resizeLayout_from w size (some (g, st))).geometry before.1
    have many : 1 < resized.panes.length := before.2.1
    let next := Sizes.sizedWindowBase w size (some (g, st))
    have made : resized.zoom =
        some (Panes.zoomRects g st next none (Panes.zoomBars (Panes.zoomContext g) st next)) := by
      change (if w.zoom.isSome then (Panes.zoom g st (Panes.unzoom next)).zoom else none) = _
      have room : ¬ (Sizes.sizedWindowBase w size (some (g, st))).panes.length ≤ 1 :=
        Nat.not_le.mpr before.2.1
      simp [wasZoomed, Panes.zoom, Panes.unzoom, room, next] <;> rfl
    have frame := Panes.zoomRects_frame g g st change.state next resized.zoom none
      (bars := Panes.zoomBars (Panes.zoomContext g) st next) (kept := []) rfl rfl
    have entries := (Option.some.inj (present.symm.trans made)).trans frame
    exact Panes.zoomOK_from_rectangles (valid.windowsValid resized member) tiled many present
      (Panes.windowPaneIds_unique valid member) (fun _ impossible => by cases impossible) entries cache present
  · simp only [hit, Bool.false_eq_true, ite_false] at same
    subst out
    exact Panes.zoomOK_options_frame rfl rfl (zoom old prior)

theorem applyResizePlan_zoomOK (g : Given) (st : State) (plan : Sizes.ResizePlan)
    (wf : Server.WellFormed st) (zoom : Panes.ZoomOKState g st) :
    Panes.ZoomOKState g (Sizes.applyResizePlan st plan (some g)).1.state := by
  induction plan generalizing st with
  | nil => exact zoom
  | cons request rest ih =>
    obtain ⟨id, size⟩ := request
    unfold Sizes.applyResizePlan
    split
    · exact ih st wf zoom
    · rename_i w found
      have live := List.mem_of_find?_eq_some found
      exact ih _ ((Sizes.resizeOne st w live size (some g)).wellFormed wf)
        (resizeOne_zoomOK g st w live size wf zoom)

theorem recalculate_zoomOK (g : Given) (st : State) (plan : Sizes.ResizePlan)
    (wf : Server.WellFormed st) (zoom : Panes.ZoomOKState g st) :
    Panes.ZoomOKState g (Sizes.recalculate g st plan).change.state :=
  applyResizePlan_zoomOK g st (Sizes.dueSizes st plan) wf zoom

theorem net_redundant_closed_plain {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    (wf : WellFormed full) (ungrouped : Ungrouped full.state) (counts : Panes.PaneCountsFit full.state)
    (plain : ∀ cmd, prepare full argv = .ok cmd →
      Sessions.Plain (givenForCommand params full inv cmd) full.state cmd) :
    ValidOutcome (dispatchUnchecked params full inv argv) ∧
      dispatch params full inv argv = dispatchUnchecked params full inv argv :=
  net_redundant_plain (panesPreserve_of_counts counts) wf ungrouped plain
    (fun _ _ h => (Panes.groupedExceptional_ungrouped ungrouped).mp h)

theorem dispatchParsed_net_redundant_closed {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (ok : FullInvariant full)
    (counts : Panes.PaneCountsFit full.state)
    (safe : ¬ ExceptionalCommand Panes.GroupedExceptional params full inv cmd) :
    ValidOutcome (execute params full inv cmd false) ∧
      dispatchParsed params full inv cmd = execute params full inv cmd false := by
  obtain ⟨same, valid⟩ := execute_without_net (panesPreserve_of_counts counts) ok safe
  refine ⟨valid, ?_⟩
  unfold dispatchParsed
  rw [same]
  cases ran : execute params full inv cmd false with
  | outside reason | rejected _ => rfl
  | step result => exact validate_step (valid _ ran).server

theorem exe_fold_net_redundant_closed (params : Params) (requests : List Request)
    (inv : Invocation) (argv : List Bytes)
    (noSyncExc : ¬ TraceSyncException (boot params) requests)
    (counts : let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
      Panes.PaneCountsFit exe.full.state)
    (safe : let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
      InputSafe Panes.GroupedExceptional exe.params exe.full inv argv) :
    let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
    ValidOutcome (dispatchUnchecked exe.params exe.full inv argv) ∧
      dispatch exe.params exe.full inv argv = dispatchUnchecked exe.params exe.full inv argv :=
  let reached := exe_reachable params requests
  net_redundant_closed
    ⟨reached.wellFormed, reached.groupsOK, exe_fold_synchronized params requests noSyncExc⟩
    counts safe

theorem exe_fold_net_redundant_full (params : Params) (requests : List Request)
    (inv : Invocation) (argv : List Bytes)
    (noSyncExc : ¬ TraceSyncException (boot params) requests)
    (counts : let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
      Panes.PaneCountsFit exe.full.state)
    (safe : let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
      InputSafe ClosedPaneException exe.params exe.full inv argv) :
    let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
    ValidFullOutcome (dispatchUnchecked exe.params exe.full inv argv) ∧
      dispatch exe.params exe.full inv argv = dispatchUnchecked exe.params exe.full inv argv :=
  let reached := exe_reachable params requests
  net_redundant_full
    ⟨reached.wellFormed, reached.groupsOK, exe_fold_synchronized params requests noSyncExc⟩
    counts safe

theorem exe_fold_net_redundant_or_exception (params : Params) (requests : List Request)
    (inv : Invocation) (argv : List Bytes)
    (counts : let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
      Panes.PaneCountsFit exe.full.state)
    (safe : let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
      InputSafe Panes.GroupedExceptional exe.params exe.full inv argv) :
    let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
    TraceSyncException (boot params) requests ∨
      (ValidOutcome (dispatchUnchecked exe.params exe.full inv argv) ∧
        dispatch exe.params exe.full inv argv = dispatchUnchecked exe.params exe.full inv argv) := by
  by_cases exc : TraceSyncException (boot params) requests
  · exact Or.inl exc
  · exact Or.inr (exe_fold_net_redundant_closed params requests inv argv exc counts safe)

theorem exe_fold_net_redundant_of_registry_bound (params : Params) (requests : List Request)
    (inv : Invocation) (argv : List Bytes)
    (noSyncExc : ¬ TraceSyncException (boot params) requests)
    (bound : let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
      (Panes.paneRegistry exe.full.state).length < 4294967296)
    (safe : let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
      InputSafe Panes.GroupedExceptional exe.params exe.full inv argv) :
    let exe := requests.foldl (fun exe req => (step exe req).1) (boot params)
    ValidOutcome (dispatchUnchecked exe.params exe.full inv argv) ∧
      dispatch exe.params exe.full inv argv = dispatchUnchecked exe.params exe.full inv argv :=
  exe_fold_net_redundant_closed params requests inv argv noSyncExc
    (fun _ live => Nat.lt_of_le_of_lt (Panes.paneCount_le_registry live) bound) safe

end Tmuxspec.Server.Exec
