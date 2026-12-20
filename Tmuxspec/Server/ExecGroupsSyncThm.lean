import Tmuxspec.Server.ExecGroupsOKThm
import Tmuxspec.Server.ExecGroupsSyncChecks

namespace Tmuxspec.Server.Exec

open Parse (bytes)

def CommandSyncException (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) : Prop :=
  let g := givenForCommand params full inv cmd
  Groups.GroupedInputException g full.state inv cmd ∨
    Panes.GroupedExceptional g full.state inv cmd ∨
    Panes.FloatingBreakSameGroup g full.state inv cmd

def ArgvSyncException (params : Params) (full : Full) (inv : Invocation) (argv : List Bytes) : Prop :=
  ∃ cmd, prepare full argv = .ok cmd ∧ CommandSyncException params full inv cmd

theorem checkedPaneStep_sync {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step}
    (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (sync : Groups.Synchronized full.state)
    (ordinary : ¬ Panes.GroupedExceptional (givenForCommand params full inv cmd) full.state inv cmd)
    (noBreak : ¬ Panes.FloatingBreakSameGroup (givenForCommand params full inv cmd) full.state inv cmd)
    (ran : checkedPaneStep params full inv cmd = some step) :
    Groups.Synchronized step.state := by
  unfold checkedPaneStep at ran
  cases hf : floatingStep params full inv cmd with
  | none =>
    simp only [hf, Option.orElse] at ran
    exact Groups.synchronized_of_sessions (jsonLayout_sessions ran) sync
  | some fl =>
    simp only [hf, Option.orElse, Option.some.injEq] at ran
    rw [← ran]
    unfold floatingStep at hf
    dsimp only at hf
    split at hf
    · cases hf
    · split at hf
      · cases hSafe : floatingUnsafeReason (givenForCommand params full inv cmd) full.state inv cmd with
        | some reason =>
          simp only [hSafe, Option.some.injEq] at hf
          rw [← hf]; exact sync
        | none =>
          simp only [hSafe] at hf
          exact (Panes.runFloatingUnchecked_groups ⟨wf, groups, sync⟩ ordinary noBreak (ran := hf)).2
      · cases hf

set_option maxHeartbeats 800000 in
theorem panes_runWithGroups_sync {g : Given} {st : State} {inv : Invocation} {cmd : Parse.Cmd}
    {step : Step} (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (sync : Groups.Synchronized st)
    (ordinary : ¬ Panes.GroupedExceptional g st inv cmd)
    (ran : Panes.runWithGroups g st inv cmd = some step) :
    Groups.Synchronized step.state := by
  by_cases hasGrp : st.sessions.any (·.group.isSome) = true
  · unfold Panes.runWithGroups at ran
    obtain ⟨exec, chosen, rfl⟩ := Option.map_eq_some_iff.mp ran
    unfold Panes.paneTransition
    split
    · exact Panes.finish_property (P := Groups.Synchronized) sync
        (Groups.synchronized_of_sessions (runZoomToggle_sessions (Panes.zoomTargetGiven g st cmd) st inv cmd) sync)
    · have hExec : Groups.Synchronized (exec (Panes.paneRunArgs g st inv cmd).1 st inv (Panes.paneRunArgs g st inv cmd).2).state := by
        unfold Panes.groupedExecutor at chosen
        simp only [hasGrp, Bool.not_true, Bool.false_eq_true, ite_false] at chosen
        have ordinaryRaw : ¬ Panes.GroupedExceptionalRaw (Panes.paneRunArgs g st inv cmd).1 st inv
            (Panes.paneRunArgs g st inv cmd).2 := ordinary
        have nameEq : Panes.textOf (Panes.entryName (Panes.paneRunArgs g st inv cmd).2) =
            Panes.textOf (Panes.entryName cmd) := by
          unfold Panes.paneRunArgs
          split
          · rfl
          · split
            · rfl
            · unfold Panes.zoomArguments
              split
              · cases cmd; rfl
              · rfl
        by_cases hKill : Panes.textOf (Panes.entryName cmd) = "kill-pane"
        · rw [hKill] at chosen; cases chosen
          have safe : Groups.SafeGroupedKill (Panes.paneRunArgs g st inv cmd).1 st :=
            Classical.byContradiction fun bad =>
              ordinaryRaw (Or.inr ⟨hasGrp, Or.inl ⟨Or.inl (nameEq.trans hKill), bad⟩⟩)
          exact (Panes.killPaneGrouped_preserves _ inv _ ⟨wf, groups, sync⟩ safe).2.2
        · by_cases hBreak : Panes.textOf (Panes.entryName cmd) = "break-pane"
          · rw [hBreak] at chosen; cases chosen
            have safe : ¬ ((Panes.has (Panes.paneRunArgs g st inv cmd).2 'a' = true ∨
                Panes.has (Panes.paneRunArgs g st inv cmd).2 'b' = true) ∧
                Panes.BreakSameGroup (Panes.paneRunArgs g st inv cmd).1 st inv (Panes.paneRunArgs g st inv cmd).2) :=
              fun bad => ordinaryRaw (Or.inr ⟨hasGrp, Or.inr ⟨nameEq.trans hBreak, bad.1, bad.2⟩⟩)
            exact (Panes.breakPaneGrouped_preserves _ inv _ ⟨wf, groups, sync⟩ safe).2.2
          · by_cases hJoin : Panes.textOf (Panes.entryName cmd) = "join-pane"
            · rw [hJoin] at chosen; cases chosen
              have safe : Groups.SafeGroupedKill (Panes.paneRunArgs g st inv cmd).1 st :=
                Classical.byContradiction fun bad =>
                  ordinaryRaw (Or.inr ⟨hasGrp, Or.inl ⟨Or.inr (Or.inl (nameEq.trans hJoin)), bad⟩⟩)
              exact (Panes.joinOrMoveGrouped_preserves false _ inv _ ⟨wf, groups, sync⟩ safe).2.2
            · by_cases hMove : Panes.textOf (Panes.entryName cmd) = "move-pane"
              · rw [hMove] at chosen; cases chosen
                have safe : Groups.SafeGroupedKill (Panes.paneRunArgs g st inv cmd).1 st :=
                  Classical.byContradiction fun bad =>
                    ordinaryRaw (Or.inr ⟨hasGrp, Or.inl ⟨Or.inr (Or.inr (nameEq.trans hMove)), bad⟩⟩)
                exact (Panes.joinOrMoveGrouped_preserves true _ inv _ ⟨wf, groups, sync⟩ safe).2.2
              · have fallback : Panes.executor (Panes.textOf (Panes.entryName cmd)) = some exec := by
                  split at chosen
                  · exact (hKill ‹_›).elim
                  · exact (hBreak ‹_›).elim
                  · exact (hJoin ‹_›).elim
                  · exact (hMove ‹_›).elim
                  · exact chosen
                have sessEq : (exec (Panes.paneRunArgs g st inv cmd).1 st inv (Panes.paneRunArgs g st inv cmd).2).state.sessions = st.sessions := by
                  rcases Panes.executorName_cases fallback with kept | splitW | killP | arrange | breakP | swapP | joinP | moveP
                  · unfold Panes.KeepsPanesCommand Panes.MetadataCommand at kept
                    rcases kept with (h | h | h | h | h | h | h | h) | h | h | h
                    all_goals simp only [h, Panes.executor] at fallback; cases fallback
                    · exact Panes.selectPane_sessions _ inv _
                    · exact Panes.lastPane_sessions _ inv _
                    · exact Panes.listPanes_sessions _ inv _
                    · exact Panes.displayMessage_sessions _ inv _
                    · rfl
                    · rfl
                    · rfl
                    · exact Panes.resizePane_sessions _ inv _
                    · exact Panes.resizeWindow_sessions _ inv _
                    · exact Panes.rotateWindow_sessions _ inv _
                  · simp only [splitW, Panes.executor] at fallback; injection fallback with fallback; subst exec
                    exact Panes.splitWindow_sessions _ inv _
                  · exact (hKill killP).elim
                  · unfold Panes.LayoutCommand at arrange
                    rcases arrange with h | h | h
                    all_goals simp only [h, Panes.executor] at fallback; injection fallback with fallback; subst exec
                    · exact Panes.arrangeLayout_sessions .select _ inv _
                    · exact Panes.arrangeLayout_sessions .next _ inv _
                    · exact Panes.arrangeLayout_sessions .previous _ inv _
                  · exact (hBreak breakP).elim
                  · simp only [swapP, Panes.executor] at fallback; injection fallback with fallback; subst exec
                    exact Panes.swapPane_sessions _ inv _
                  · exact (hJoin joinP).elim
                  · exact (hMove moveP).elim
                exact Groups.synchronized_of_sessions sessEq sync
      let finStep := Panes.finish st (Panes.textOf (Panes.entryName cmd))
        (exec (Panes.paneRunArgs g st inv cmd).1 st inv (Panes.paneRunArgs g st inv cmd).2)
      have hFin : Groups.Synchronized finStep.state :=
        Panes.finish_property (name := Panes.textOf (Panes.entryName cmd)) (P := Groups.Synchronized) sync hExec
      have hDec : Groups.Synchronized (Panes.decoratePaneStep g st inv cmd finStep).state := by
        rcases Panes.decoratePaneStep_sessions g st inv cmd finStep with hD | hD
        · exact Groups.synchronized_of_sessions hD hFin
        · exact Groups.synchronized_of_sessions hD sync
      exact Groups.synchronized_of_sessions (Panes.completePaneStep_sessions g cmd _) hDec
  · have un : Panes.Ungrouped st := by
      intro s hs
      cases hsg : s.group with
      | none => rfl
      | some _ => exact (hasGrp (List.any_eq_true.mpr ⟨s, hs, by simp [hsg]⟩)).elim
    rw [Panes.runWithGroups_ungrouped un] at ran
    exact Groups.allUngrouped_synchronized (Panes.run_ungrouped un ran)

theorem executeCommand_sync {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result}
    (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (sync : Groups.Synchronized full.state)
    (safe : ¬ CommandSyncException params full inv cmd)
    (h : executeCommand params full inv cmd true = .step result) :
    Groups.Synchronized result.full.state := by
  unfold executeCommand at h
  simp only [Bool.false_and, Bool.not_false, Bool.true_and] at h
  cases hCov : coverageFor (Sessions.entryName cmd) with
  | none => simp [hCov, beyond, familyOutside] at h
  | some cov =>
    rw [hCov] at h
    cases cov with
    | outside _ => simp [beyond, familyOutside] at h
    | modelled | partly _ =>
      dsimp only at h
      split at h
      · exact (runMaintenance_effect h).sync wf sync
      split at h
      · rw [runDisplayMessage_frame h]
        exact sync
      split at h
      · exact synchronized_of_groupsPreserved (runOptions_groupsPreserved h) sync
      · split at h
        · exact synchronized_of_groupsPreserved (runEnvironment_groupsPreserved h) sync
        · split at h
          · exact synchronized_of_groupsPreserved (runBuffer_groupsPreserved h) sync
          · split at h
            · exact synchronized_of_groupsPreserved (runClients_groupsPreserved h) sync
            · split at h
              · exact synchronized_of_groupsPreserved (runKeys_groupsPreserved h) sync
              · cases hDispose : windowDispositionStep params full inv cmd with
                | some step =>
                  simp only [hDispose] at h
                  exact (publishDisposition_checked_invariants h).2.2.1 sync
                | none =>
                  simp only [hDispose] at h
                  cases hChk : checkedPaneStep params full inv cmd with
                    | some step =>
                      simp only [hChk, ite_true] at h
                      have hGood := checkedPaneStep_sync wf groups sync
                        (fun e => safe (Or.inr (Or.inl e)))
                        (fun e => safe (Or.inr (Or.inr e))) hChk
                      unfold runJson at h
                      cases hs : step.status with
                      | outside _ => simp [hs, familyOutside] at h
                      | ok | error =>
                        simp only [hs] at h
                        split at h
                        · cases h; exact hGood
                        · simp [beyond, familyOutside] at h
                    | none =>
                      simp only [hChk] at h
                      simp only [runFamily, ite_true] at h
                      split at h
                      · simp [beyond, familyOutside] at h
                      · cases picked : familyStepChecked params full inv cmd with
                        | none => simp [picked, beyond, familyOutside] at h
                        | some outcome =>
                          cases outcome with
                          | error check => simp [picked] at h
                          | ok step =>
                            simp only [picked] at h
                            have hFam := familyStepChecked_legacy picked
                            have hStepSync : Groups.Synchronized step.state := by
                              unfold familyStep at hFam
                              cases hSess : Sessions.runWithGroups (givenForCommand params full inv cmd) full.state inv cmd with
                              | some s =>
                                simp only [hSess, ite_true, Option.orElse, Option.some.injEq] at hFam
                                rw [← hFam]
                                exact (Groups.groups_runWithGroups_never_faults wf groups sync
                                  (fun e => safe (Or.inl e)) hSess).2.2.2
                              | none =>
                                simp only [hSess, ite_true, Option.orElse] at hFam
                                exact panes_runWithGroups_sync wf groups sync
                                  (fun e => safe (Or.inr (Or.inl e))) hFam
                            split at h
                            · cases hs : step.status with
                              | outside _ => simp [hs, familyOutside] at h
                              | ok | error =>
                                simp only [hs, Outcome.step.injEq] at h
                                rw [← h]; exact sync
                            · unfold checkFamily at h
                              cases hs : step.status with
                              | outside _ => simp [hs, familyOutside] at h
                              | ok | error =>
                                simp only [hs] at h
                                split at h
                                · cases h; exact hStepSync
                                · cases h

theorem execute_sync {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result}
    (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (sync : Groups.Synchronized full.state)
    (safe : ¬ CommandSyncException params full inv cmd)
    (h : execute params full inv cmd true = .step result) :
    Groups.Synchronized result.full.state := by
  obtain ⟨raw, hraw, settled⟩ := execute_step h
  have ok := executeCommand_sync wf groups sync safe hraw
  rcases settled with rfl | rfl
  · exact ok
  · unfold Groups.Synchronized at ok ⊢
    simpa only [settleState_sessions] using ok

theorem dispatchParsed_sync {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result}
    (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (sync : Groups.Synchronized full.state)
    (safe : ¬ CommandSyncException params full inv cmd)
    (h : dispatchParsed params full inv cmd = .step result) :
    Groups.Synchronized result.full.state := by
  unfold dispatchParsed validate at h
  cases hE : execute params full inv cmd true with
  | outside _ | rejected _ => simp [hE] at h
  | step r =>
    simp only [hE] at h
    split at h
    · cases h; exact execute_sync wf groups sync safe hE
    · cases h

theorem dispatch_sync {params : Params} {full : Full} {inv : Invocation}
    {argv : List Bytes} {result : Result}
    (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (sync : Groups.Synchronized full.state)
    (safe : ¬ ArgvSyncException params full inv argv)
    (h : dispatch params full inv argv = .step result) :
    Groups.Synchronized result.full.state := by
  unfold dispatch dispatchCandidate validate at h
  cases hP : prepare full argv with
  | error e =>
    simp only [hP] at h
    cases hD : diagnose full e with
    | outside _ | rejected _ => simp [hD] at h
    | step res =>
      simp only [hD] at h
      split at h
      · have hEq := preserves_diagnose full e res hD
        cases h
        exact Groups.synchronized_of_sessions (congrArg (fun f : Full => f.state.sessions) hEq) sync
      · cases h
  | ok cmd =>
    simp only [hP] at h
    cases hE : execute params full inv cmd true with
    | outside _ | rejected _ => simp [hE] at h
    | step r =>
      simp only [hE] at h
      split at h
      · cases h; exact execute_sync wf groups sync (fun bad => safe ⟨cmd, hP, bad⟩) hE
      · cases h

def QueuedSyncException (params : Params) (st : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (inv : Invocation) (inputs : QueueInputs) (keys : Keys.Store) : Prop :=
  let full := queueFull st data keys
  let inv' := callerInvocation inputs st inv
  let params' := queuedCommandParams params st data prep inputs
  match prep.command.parsed with
  | some cmd => CommandSyncException params' full inv' (queuedPaneCommand cmd)
  | none => ArgvSyncException params' full inv' prep.command.argv

theorem queuedCommand_sync {params : Params} {st : State} {data : Queue.QueueData}
    {prep : Queue.Prepared} {inv : Invocation} {inputs : QueueInputs} {keys : Keys.Store}
    {result : Result} (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (sync : Groups.Synchronized st)
    (safe : ¬ QueuedSyncException params st data prep inv inputs keys)
    (h : queuedCommand params st data prep inv inputs keys = .step result) :
    Groups.Synchronized result.full.state := by
  unfold queuedCommand queuedCommandWith at h
  unfold QueuedSyncException queuedCommandParams at safe
  dsimp only at h safe
  cases hP : prep.command.parsed with
  | some cmd =>
    rw [hP] at h safe
    exact dispatchParsed_sync wf groups sync safe h
  | none =>
    rw [hP] at h safe
    exact dispatch_sync wf groups sync safe h

theorem finalizeDelegateResult_sync (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    (st : State) (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation) (result : Result)
    (sBefore : Groups.Synchronized st) (sRes : Groups.Synchronized result.full.state) :
    Groups.Synchronized (finalizeDelegateResult params inputs keys st data prep inv result).1.state := by
  unfold finalizeDelegateResult
  dsimp only
  split
  · exact sBefore
  · split
    · exact sBefore
    · cases controlOutputs params st inv result with
      | none => exact sBefore
      | some out =>
        rcases out with ⟨lines, errLine, comp⟩
        dsimp only
        let inv' := callerInvocation inputs st inv
        let latest := latestAfterCommand (queueFull st data keys) prep inv' result data.latestWindowClients
        let sizing := { params with latestWindowClient := fun id => latest.lookup id }
        split
        · exact sBefore
        · have hRes : Groups.Synchronized (resizeCommand sizing st inv' prep.command.parsed { result with lines, error := errLine }).full.state :=
            Groups.synchronized_of_sessions (resizeCommand_sessions sizing st inv' prep.command.parsed { result with lines, error := errLine }) sRes
          exact synchronized_of_groupsPreserved (stageCommandEvents_groupsPreserved _ st _ prep _ _ _) hRes

theorem queueDelegate_sync (params : Params) (inputs : QueueInputs) (keys : Keys.Store)
    {st : State} {data next : Queue.QueueData} {prep : Queue.Prepared} {inv : Invocation} {step : Step}
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) (sync : Groups.Synchronized st)
    (safe : ¬ QueuedSyncException params st data prep inv inputs keys)
    (ran : queueDelegate params inputs keys st data prep inv = some (step, next)) :
    Groups.Synchronized step.state := by
  unfold queueDelegate queueDelegateWithCheck at ran
  dsimp only at ran
  cases hCmd : queuedCommandWith id params st data prep inv inputs keys with
  | rejected check =>
    simp only [hCmd, Option.some.injEq, Prod.mk.injEq] at ran
    rw [← ran.1]
    exact sync
  | outside reason =>
    simp only [hCmd] at ran
    cases hMon : Queue.monitorStep (delegateParams params inputs keys st data) st data prep with
    | some p =>
      simp only [hMon, Option.some.injEq] at ran
      have hEq : (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv p.1 p.2).1 = step :=
        congrArg Prod.fst ran
      rw [← hEq]
      exact synchronized_of_groupsPreserved (finishSpecialStep_groupsPreserved params st data _ prep inv p.1 p.2
        (groupsPreserved_of_sessions (monitorStep_sessions hMon))) sync
    | none =>
      simp only [hMon] at ran
      cases hShow : Queue.hookShowStep (delegateParams params inputs keys st data) st data prep with
      | some p =>
        simp only [hShow, Option.some.injEq] at ran
        have hEq : (finishSpecialStep params st data (delegateParams params inputs keys st data) prep inv p.1 p.2).1 = step :=
          congrArg Prod.fst ran
        rw [← hEq]
        exact synchronized_of_groupsPreserved (finishSpecialStep_groupsPreserved params st data _ prep inv p.1 p.2
          (groupsPreserved_of_sessions (congrArg State.sessions (hookShowStep_state hShow)))) sync
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | none =>
          simp only [hNav, Option.some.injEq, Prod.mk.injEq] at ran
          rw [← ran.1]; exact sync
        | some ns =>
          simp only [hNav] at ran
          have hNavSync := synchronized_of_groupsPreserved (alertNavigateStep_groupsPreserved hNav) sync
          cases hSt : ns.status with
          | outside _ => simp only [hSt, Option.some.injEq, Prod.mk.injEq] at ran; rw [← ran.1]; exact hNavSync
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            have hEq := congrArg Prod.fst ran
            dsimp only at hEq
            rw [← hEq]
            exact finalizeDelegateResult_sync _ _ _ _ _ _ _ _ sync hNavSync
  | step result =>
    simp only [hCmd] at ran
    have hResSync := queuedCommand_sync wf groups sync safe ((queuedCommand_eq_without_validate wf).trans hCmd)
    split at ran
    · simp only [Option.some.injEq, Prod.mk.injEq] at ran; rw [← ran.1]; exact sync
    · cases hShow : (if result.status == .ok then Queue.hookShowStep (delegateParams params inputs keys st data) st data prep else none) with
      | some p =>
        simp only [hShow, Option.some.injEq] at ran
        have hEq := congrArg Prod.fst ran
        dsimp only at hEq
        rw [← hEq]
        split at hShow
        · exact synchronized_of_groupsPreserved (finishSpecialStep_groupsPreserved params st data _ prep inv p.1 p.2
            (groupsPreserved_of_sessions (congrArg State.sessions (hookShowStep_state hShow)))) sync
        · cases hShow
      | none =>
        simp only [hShow] at ran
        cases hNav : alertNavigateStep (delegateParams params inputs keys st data) st data prep inv with
        | some ns =>
          simp only [hNav] at ran
          have hNavSync := synchronized_of_groupsPreserved (alertNavigateStep_groupsPreserved hNav) sync
          cases hSt : ns.status with
          | outside _ => simp only [hSt, Option.some.injEq, Prod.mk.injEq] at ran; rw [← ran.1]; exact hNavSync
          | ok | error =>
            simp only [hSt, Option.some.injEq] at ran
            have hEq := congrArg Prod.fst ran
            dsimp only at hEq
            rw [← hEq]
            exact finalizeDelegateResult_sync _ _ _ _ _ _ _ _ sync hNavSync
        | none =>
          simp only [hNav, Option.some.injEq] at ran
          have hEq := congrArg Prod.fst ran
          dsimp only at hEq
          rw [← hEq]
          exact finalizeDelegateResult_sync _ _ _ _ _ _ _ _ sync hResSync

theorem finishDelegated_state {p : Queue.Params} {st : State} {q : Queue.QueueData}
    {key : Option Nat} {prep : Queue.Prepared} {metadata : Queue.Metadata} {step : Step}
    {out : Queue.QState}
    (h : Queue.finishDelegated p st q key prep metadata step = .ok out) :
    out.state = step.state := by
  unfold Queue.finishDelegated at h
  cases hs : step.status with
  | outside _ => simp [hs, bind, Except.bind] at h
  | ok | error =>
    simp only [hs, bind, Except.bind] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h <;> (simp only [pure, Except.pure, Except.ok.injEq] at h; rw [← h])

def CoreActionSyncException (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) : Queue.Action → Prop
  | .fire key item _ =>
    item.phase = .fresh ∧
    match item.body with
    | .command cmd =>
      (item.client.isSome && (Queue.clientAt q.state item.client).isNone) = false ∧
      let live := liveQueueParams params inputs p q
      let metadata := live.metadata cmd.name
      let q0 := { q.queue with number := q.queue.number + 1 }
      let q1 := Queue.guard live q.state q0 item.client "begin" (Queue.contextAt q0 item.context).control
      ∃ q2 prep inv,
        Queue.prepare live q.state q1 item cmd metadata = .ok (q2, prep, inv, false) ∧
        Queue.plan live q.state q2 prep = .ok .delegate ∧
        QueuedSyncException params q.state (Queue.takeCommandDone live q2 key).1 prep inv inputs q.keys
    | .callback _ => False
  | _ => False

private theorem advanceQueueCore_sync (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (act : Queue.Action) (scan : Queue.Scan)
    (before : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ CoreActionSyncException params inputs p q act) :
    match advanceQueueCore params inputs p q act scan with
    | .ok (next, _) =>
      Server.WellFormed next.state ∧ Groups.GroupsOK next.state ∧ Groups.Synchronized next.state
    | .error res =>
      res.Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  have hWfGrp :
      match advanceQueueCore params inputs p q act scan with
      | .ok (next, _) => Server.WellFormed next.state ∧ Groups.GroupsOK next.state
      | .error res => res.Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
    unfold advanceQueueCore
    dsimp only
    have hPres : Queue.Preserves (liveQueueParams params inputs p q)
        (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) := by
      intro st data prep inv step next hB ran
      simp only [Queue.delegated, liveQueueParams] at ran
      exact ⟨queueDelegate_preserves params inputs q.keys hB.1 ran,
        queueDelegate_groupsOK params inputs q.keys hB.1 hB.2 ran⟩
    have hAdv := Queue.advance_preserves (liveQueueParams params inputs p q)
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s) hPres q.toQState act scan ⟨before.1, before.2.1⟩
    cases hEq : Queue.advance (liveQueueParams params inputs p q) q.toQState act scan with
    | ok pair => rw [hEq] at hAdv; exact hAdv
    | error res =>
      rw [hEq] at hAdv
      exact advancingFailure_holds hAdv _ _ _ _ _ _ _
  have hSync :
      match Queue.advance (liveQueueParams params inputs p q) q.toQState act scan with
      | .ok (next, _) => Groups.Synchronized next.state
      | .error res =>
        match res with
        | .done r | .blocked r => Groups.Synchronized r.state
        | .outside _ | .exhausted => True := by
    unfold Queue.advance
    cases act with
    | stop =>
      dsimp only
      by_cases hEmp : q.queue.queues.any (fun entry => !entry.2.isEmpty) = true <;>
        simp [Queue.stopped, hEmp, before.2.2]
    | outside _ => trivial
    | rescan => exact before.2.2
    | complete job =>
      dsimp only
      cases Queue.completeJob (liveQueueParams params inputs p q) q.state q.queue job with
      | ok _ => exact before.2.2
      | error _ => trivial
    | fire key item rest =>
      dsimp only
      cases hFI : Queue.fireItem (liveQueueParams params inputs p q) q.state q.queue key item with
      | error _ => trivial
      | ok next =>
        dsimp only
        unfold Queue.fireItem at hFI
        cases hPh : item.phase with
        | waiting => simp [hPh] at hFI; cases hFI; exact before.2.2
        | continued => simp [hPh] at hFI; cases hFI; exact before.2.2
        | fresh =>
          simp only [hPh] at hFI
          cases hBody : item.body with
          | callback cb =>
            simp only [hBody] at hFI
            let q0 := { q.queue with number := q.queue.number + 1 }
            cases hCb : Queue.runCallback (liveQueueParams params inputs p q) q.state q0 item cb with
            | error _ => simp [q0, hCb, Except.map] at hFI
            | ok _ => simp [q0, hCb, Except.map] at hFI; rw [← hFI]; exact before.2.2
          | command cmd =>
            simp only [hBody] at hFI
            cases hDead : (item.client.isSome && (Queue.clientAt q.state item.client).isNone) with
            | true => simp [hDead] at hFI; cases hFI; exact before.2.2
            | false =>
              simp only [hDead, Bool.false_eq_true, ite_false] at hFI
              unfold Queue.fireCommand at hFI
              let live := liveQueueParams params inputs p q
              let metadata := live.metadata cmd.name
              let q0 := { q.queue with number := q.queue.number + 1 }
              let q1 := Queue.guard live q.state q0 item.client "begin" (Queue.contextAt q0 item.context).control
              cases hPrep : Queue.prepare live q.state q1 item cmd metadata with
              | error _ => simp [live, metadata, q0, q1, hPrep, Except.bind] at hFI
              | ok prepRes =>
                rcases prepRes with ⟨q2, prep, inv, failed⟩
                simp only [live, metadata, q0, q1, hPrep, Except.bind] at hFI
                cases failed with
                | true =>
                  simp only [ite_true, Queue.enact] at hFI
                  cases hF : Queue.finish live q.state q2 key prep metadata .error with
                  | error _ => simp [live, metadata, hF, Except.map] at hFI
                  | ok _ => simp [live, metadata, hF, Except.map] at hFI; rw [← hFI]; exact before.2.2
                | false =>
                  simp only [Bool.false_eq_true, ite_false] at hFI
                  cases hPlan : Queue.plan live q.state q2 prep with
                  | error _ => simp [live, hPlan, Except.bind] at hFI
                  | ok pl =>
                    simp only [live, hPlan, Except.bind] at hFI
                    cases pl with
                    | complete data disp =>
                      unfold Queue.enact at hFI
                      cases hF : Queue.finish live q.state data key prep metadata disp with
                      | error _ => simp [live, metadata, hF, Except.map] at hFI
                      | ok _ => simp [live, metadata, hF, Except.map] at hFI; rw [← hFI]; exact before.2.2
                    | delegate =>
                      unfold Queue.enact Queue.runDelegated at hFI
                      dsimp only at hFI
                      cases hDel : Queue.delegated live q.state
                          (Queue.takeCommandDone live q2 key).1 prep inv with
                      | none => simp [live, hDel] at hFI
                      | some pair =>
                        simp only [live, hDel] at hFI
                        have hStateEq := finishDelegated_state hFI
                        rw [hStateEq]
                        have hNotQ : ¬ QueuedSyncException params q.state
                            (Queue.takeCommandDone live q2 key).1
                            prep inv inputs q.keys := by
                          intro bad
                          apply noExc
                          refine ⟨hPh, ?_⟩
                          rw [hBody]
                          exact ⟨hDead, q2, prep, inv, hPrep, hPlan, bad⟩
                        simp only [Queue.delegated, live, liveQueueParams] at hDel
                        exact queueDelegate_sync params inputs q.keys before.1 before.2.1 before.2.2 hNotQ hDel
  unfold advanceQueueCore at hWfGrp ⊢
  dsimp only at hWfGrp ⊢
  cases hEq : Queue.advance (liveQueueParams params inputs p q) q.toQState act scan with
  | ok pair =>
    rw [hEq] at hWfGrp hSync
    exact ⟨hWfGrp.1, hWfGrp.2, hSync⟩
  | error res =>
    rw [hEq] at hWfGrp hSync
    cases res with
    | done r | blocked r => exact ⟨hWfGrp.1, hWfGrp.2, hSync⟩
    | outside _ => simp only [advancingFailure]; split <;> trivial
    | exhausted => trivial

def ActionSyncException (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) : Prop :=
  let localParams := clientKeyParams params q action
  match stageClientKeys localParams inputs (liveQueueParams localParams inputs p q) q action with
  | .ok staged => CoreActionSyncException localParams inputs p staged action
  | .error _ => False

theorem advanceQueue_sync (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (act : Queue.Action) (scan : Queue.Scan)
    (before : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ ActionSyncException params inputs p q act) :
    match advanceQueue params inputs p q act scan with
    | .ok (next, _) =>
      Server.WellFormed next.state ∧ Groups.GroupsOK next.state ∧ Groups.Synchronized next.state
    | .error res =>
      res.Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  let localParams := clientKeyParams params q act
  let live := liveQueueParams localParams inputs p q
  unfold advanceQueue
  cases ran : stageClientKeys localParams inputs live q act with
  | error _ => simp [localParams, live, ran, Except.mapError, Except.bind, Bind.bind, QueueResult.Holds]
  | ok staged =>
    have kept := stageClientKeys_preserves
      (P := fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) (fun g i plan => by
      let change := applyClientKey g q.state i plan
      exact ⟨change.wellFormed before.1,
        groupsOK_of_groupsPreserved change.groupsPreserved before.2.1,
        synchronized_of_groupsPreserved change.groupsPreserved before.2.2⟩) before ran
    have coreNoExc : ¬ CoreActionSyncException localParams inputs p staged act := by
      simpa only [ActionSyncException, localParams, live, ran] using noExc
    simpa only [localParams, live, ran, Except.mapError, Except.bind, Bind.bind] using
      advanceQueueCore_sync localParams inputs p staged act scan kept coreNoExc

def DrainSyncException (params : Params) (inputs : QueueInputs) (p : Queue.Params) :
    Nat → QueueState → Queue.Scan → Prop
  | 0, _, _ => False
  | fuel + 1, q, scan =>
    let act := Queue.action p q.queue scan
    ActionSyncException params inputs p q act ∨
      match advanceQueue params inputs p q act scan with
      | .ok (next, nextScan) => DrainSyncException params inputs p fuel next nextScan
      | .error _ => False

theorem drainCommands_sync (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan)
    (before : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ DrainSyncException params inputs p fuel q scan) :
    (drainCommands params inputs p fuel q scan).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  induction fuel generalizing q scan with
  | zero =>
    unfold drainCommands
    split
    · unfold Queue.stopped
      split <;> exact before
    · trivial
  | succ fuel ih =>
    unfold drainCommands
    have hAct : ¬ ActionSyncException params inputs p q (Queue.action p q.queue scan) :=
      fun e => noExc (Or.inl e)
    have hStep := advanceQueue_sync params inputs p q (Queue.action p q.queue scan) scan before hAct
    cases hEq : advanceQueue params inputs p q (Queue.action p q.queue scan) scan with
    | ok pair =>
      rw [hEq] at hStep
      have hRest : ¬ DrainSyncException params inputs p fuel pair.1 pair.2 := by
        intro bad
        apply noExc
        apply Or.inr
        simpa only [hEq] using bad
      exact ih pair.1 pair.2 hStep hRest
    | error res =>
      rw [hEq] at hStep
      exact hStep

def DeadDrainSyncException (params : Params) (inputs : QueueInputs) (p : Queue.Params) (dead : Nat) :
    Nat → QueueState → Prop
  | 0, _ => False
  | fuel + 1, q =>
    match (Queue.items q.queue (some dead)).head? with
    | none => False
    | some item =>
      if item.phase == .waiting then False
      else
        CoreActionSyncException params inputs p q (.fire (some dead) item [some dead]) ∨
          match advanceQueueCore params inputs p q (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ with
          | .ok (next, _) => DeadDrainSyncException params inputs p dead fuel (silenced q next)
          | .error _ => False

theorem drainDeadClient_sync (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (dead fuel : Nat) (q : QueueState)
    (before : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ DeadDrainSyncException params inputs p dead fuel q) :
    (drainDeadClient params inputs p dead fuel q).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  induction fuel generalizing q with
  | zero =>
    unfold drainDeadClient
    cases (Queue.items q.queue (some dead)).head? with
    | none => exact before
    | some item =>
      dsimp only
      split
      · exact before
      · trivial
  | succ fuel ih =>
    unfold drainDeadClient
    unfold DeadDrainSyncException at noExc
    cases hHead : (Queue.items q.queue (some dead)).head? with
    | none => exact before
    | some item =>
      rw [hHead] at noExc
      dsimp only at noExc ⊢
      split
      · exact before
      · next hNot =>
        rw [if_neg hNot] at noExc
        have hAct : ¬ CoreActionSyncException params inputs p q (.fire (some dead) item [some dead]) :=
          fun e => noExc (Or.inl e)
        have hStep := advanceQueueCore_sync params inputs p q (.fire (some dead) item [some dead])
          ⟨[some dead], false⟩ before hAct
        cases hEq : advanceQueueCore params inputs p q (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ with
        | ok pair =>
          rw [hEq] at hStep
          have hRest : ¬ DeadDrainSyncException params inputs p dead fuel (silenced q pair.1) := by
            intro bad
            apply noExc
            apply Or.inr
            simpa only [hEq] using bad
          exact ih (silenced q pair.1) hStep hRest
        | error res =>
          rw [hEq] at hStep
          exact hStep

def SubmittedSyncException (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (submitted : Queue.QState) (keys : Keys.Store) (first : Nat)
    (clientKeys : ClientKeyQueue := {}) : Prop :=
  let authorized := authorizeSubmission submitted first
  DrainSyncException params inputs p p.fuel ⟨authorized, keys, clientKeys⟩ (Queue.startScan authorized.state)

theorem runSubmitted_sync (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (submitted : Queue.QState) (keys : Keys.Store) (first : Nat)
    {clientKeys : ClientKeyQueue}
    (before : Server.WellFormed submitted.state ∧ Groups.GroupsOK submitted.state ∧ Groups.Synchronized submitted.state)
    (noExc : ¬ SubmittedSyncException params inputs p submitted keys first clientKeys) :
    (runSubmitted params inputs p submitted keys first false clientKeys).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  unfold runSubmitted
  dsimp only
  apply drainCommands_sync
  · simpa [authorizeSubmission_state] using before
  · exact noExc

def SettleAndDrainSyncException (params : Params) (inputs : QueueInputs) (before : Option State) :
    Nat → QueueState → Bool → Prop
  | 0, _, _ => False
  | fuel + 1, q, _ =>
    let exiting := settlementLosses q
    let lostQueue := exiting.foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
    let beforeResize := (finishAccessExits q).state
    let latest := latestAfterRemoval beforeResize lostQueue.latestWindowClients
    let baseQueue := { lostQueue with latestWindowClients := latest }
    let resizeBase := { q with state := beforeResize, queue := baseQueue }
    let gResize := queueSizing params resizeBase
    let accessCtrl := accessControlLoss q
    let recalc := settleRecalc gResize q resizeBase
    let swept := exitSweep gResize (exitLost q) recalc.change.state
    let manual := drainResizePlan params { q with state := swept.1.state, queue := baseQueue }
    let sized := settleQueue params inputs q before
    match OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state with
    | .error _ => False
    | .ok renames =>
    let settled := rekeyAfter before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }
    let g := queueSizing params sized
    let sweptEvents := Events.unattachedCloseOccurrences gResize swept.2
    let afterDetach := quietDetach q || accessCtrl
    let resizeEvents := resizedOccurrences g beforeResize sized.state (recalc.layouts ++ manual.map Prod.fst) ++
      resizedOccurrences g sized.state sized.state recalc.repeatedLayouts ++
      sweptEvents.filter (fun _ => !afterDetach)
    let base := queueParams params inputs (noteState settled)
    let p := liveQueueParams params inputs base settled
    let exitPayloads := if accessFinished q then
        retiredSessionClientPayloads p.given q beforeResize settled.state lostQueue.latestWindowClients latest
      else []
    let resizePayloads := Queue.eventsFromOccurrences p beforeResize (resizeEvents ++ renames.events) ++ exitPayloads ++
      Queue.eventsFromOccurrences p beforeResize (sweptEvents.filter fun _ => afterDetach)
    let alertEffect := Alerts.settleSelections p.given ⟨settled.state, settled.queue.alerts, [], []⟩
    let moreResize := accessCtrl && !(Sizes.dueSizes settled.state settled.queue.deferredSizes).isEmpty
    let needsPost := !alertEffect.events.isEmpty || !alertEffect.presentation.isEmpty ||
      !settled.queue.alerts.scheduled.isEmpty || !resizePayloads.isEmpty || !(pendingSessionWaits q).isEmpty || moreResize
    if !needsPost then False
    else
      match Queue.postAlerts p settled.toQState alertEffect with
      | .error _ => False
      | .ok afterAlerts =>
        match Queue.submitEvents p afterAlerts resizePayloads with
        | .error _ => False
        | .ok afterEvents =>
          let next : QueueState := ⟨afterEvents, settled.keys, settled.clientKeys⟩
          if !queueHasPending next.queue && !moreResize then False
          else
            DrainSyncException params inputs p p.fuel next (Queue.startScan next.state) ∨
              match drainCommands params inputs p p.fuel next (Queue.startScan next.state) with
              | .done drained => SettleAndDrainSyncException params inputs before fuel (quietNotices (rekeyAfter before settled drained)) false
              | .blocked drained => SettleAndDrainSyncException params inputs before fuel (quietNotices (rekeyAfter before settled drained)) true
              | .outside _ | .rejected _ | .exhausted => False

theorem settleAndDrain_post_sync (params : Params) (inputs : QueueInputs)
    (before : Option State) (fuel : Nat) (settled : QueueState) (blocked : Bool)
    (p : Queue.Params) (resizePayloads : List Hooks.Payload) (alertEffect : Alerts.Effect)
    (moreResize needsPost : Bool)
    (hB : Server.WellFormed settled.state ∧ Groups.GroupsOK settled.state ∧ Groups.Synchronized settled.state)
    (hShape : Alerts.shape alertEffect.state = Alerts.shape settled.state)
    (noExc : ¬ (if !needsPost then False
      else
        match Queue.postAlerts p settled.toQState alertEffect with
        | .error _ => False
        | .ok afterAlerts =>
          match Queue.submitEvents p afterAlerts resizePayloads with
          | .error _ => False
          | .ok afterEvents =>
            let next : QueueState := ⟨afterEvents, settled.keys, settled.clientKeys⟩
            if !queueHasPending next.queue && !moreResize then False
            else
              DrainSyncException params inputs p p.fuel next (Queue.startScan next.state) ∨
                match drainCommands params inputs p p.fuel next (Queue.startScan next.state) with
                | .done drained => SettleAndDrainSyncException params inputs before fuel (quietNotices (rekeyAfter before settled drained)) false
                | .blocked drained => SettleAndDrainSyncException params inputs before fuel (quietNotices (rekeyAfter before settled drained)) true
                | .outside _ | .rejected _ | .exhausted => False))
    (ih : ∀ q' b', Server.WellFormed q'.state ∧ Groups.GroupsOK q'.state ∧ Groups.Synchronized q'.state →
      ¬ SettleAndDrainSyncException params inputs before fuel q' b' →
      (settleAndDrain params inputs before fuel q' b').Holds
        (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s)) :
    (if !needsPost then
        if blocked then QueueResult.blocked settled else QueueResult.done settled
      else
        match Queue.postAlerts p settled.toQState alertEffect with
        | .error reason => .outside reason
        | .ok afterAlerts =>
          match Queue.submitEvents p afterAlerts resizePayloads with
          | .error reason => .outside reason
          | .ok afterEvents =>
            let next : QueueState := ⟨afterEvents, settled.keys, settled.clientKeys⟩
            if !queueHasPending next.queue && !moreResize then .done next
            else
              match drainCommands params inputs p p.fuel next (Queue.startScan next.state) with
              | .done drained =>
                let rekeyed := rekeyAfter before settled drained
                withNotices rekeyed.queue.notices
                  (settleAndDrain params inputs before fuel (quietNotices rekeyed) false)
              | .blocked drained =>
                let rekeyed := rekeyAfter before settled drained
                withNotices rekeyed.queue.notices
                  (settleAndDrain params inputs before fuel (quietNotices rekeyed) true)
              | .outside reason => .outside reason
              | .rejected check => .rejected check
              | .exhausted => .exhausted).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  by_cases hNP : (!needsPost) = true
  · simp only [hNP, ite_true]
    cases blocked <;> exact hB
  · simp only [hNP, ite_false] at noExc ⊢
    cases hPA : Queue.postAlerts p settled.toQState alertEffect with
    | error _ => trivial
    | ok afterAlerts =>
      simp only [hPA] at noExc
      dsimp only
      have hEqA := postAlerts_state hPA
      have hWfA : Server.WellFormed afterAlerts.state := by
        rw [hEqA, ← Alerts.shape_wellFormed, hShape, Alerts.shape_wellFormed]; exact hB.1
      have hGrpA : Groups.GroupsOK afterAlerts.state :=
        groupsOK_of_groupsPreserved (alertsShape_groupsPreserved (hEqA.symm ▸ hShape)) hB.2.1
      have hSyncA : Groups.Synchronized afterAlerts.state :=
        synchronized_of_groupsPreserved (alertsShape_groupsPreserved (hEqA.symm ▸ hShape)) hB.2.2
      cases hSE : Queue.submitEvents p afterAlerts resizePayloads with
      | error _ => trivial
      | ok afterEvents =>
        simp only [hSE] at noExc
        dsimp only at noExc ⊢
        have hEqE := submitEvents_state hSE
        have hBNext : Server.WellFormed afterEvents.state ∧ Groups.GroupsOK afterEvents.state ∧ Groups.Synchronized afterEvents.state :=
          ⟨hEqE ▸ hWfA, hEqE ▸ hGrpA, hEqE ▸ hSyncA⟩
        by_cases hPend : (!queueHasPending afterEvents.queue && !moreResize) = true
        · simp only [hPend, ite_true]
          cases blocked <;> exact hBNext
        · simp only [hPend, ite_false] at noExc ⊢
          have hDr := drainCommands_sync params inputs p p.fuel ⟨afterEvents, settled.keys, settled.clientKeys⟩
            (Queue.startScan afterEvents.state) hBNext (fun bad => noExc (Or.inl bad))
          cases hD : drainCommands params inputs p p.fuel ⟨afterEvents, settled.keys, settled.clientKeys⟩
              (Queue.startScan afterEvents.state) with
          | done drained =>
            rw [hD] at hDr
            exact withNotices_holds _ (ih _ false hDr (fun bad => noExc (Or.inr (by simpa only [hD] using bad))))
          | blocked drained =>
            rw [hD] at hDr
            exact withNotices_holds _ (ih _ true hDr (fun bad => noExc (Or.inr (by simpa only [hD] using bad))))
          | outside _ => trivial
          | rejected _ => trivial
          | exhausted => trivial

set_option maxHeartbeats 1000000 in
theorem settleAndDrain_sync (params : Params) (inputs : QueueInputs) (before : Option State)
    (fuel : Nat) (q : QueueState) (blocked : Bool)
    (hB : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ SettleAndDrainSyncException params inputs before fuel q blocked) :
    (settleAndDrain params inputs before fuel q blocked).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  induction fuel generalizing q blocked with
  | zero =>
    unfold settleAndDrain
    dsimp only
    by_cases held : exitHeld params q = true
    · simp only [held, ↓reduceIte] <;> trivial
    simp only [held, Bool.false_eq_true, ↓reduceIte]
    have hWf := settleQueue_preserves params inputs q hB.1 before
    have hGrp := groupsOK_of_groupsPreserved (settleQueue_groupsPreserved params inputs q before) hB.2.1
    have hSync := synchronized_of_groupsPreserved (settleQueue_groupsPreserved params inputs q before) hB.2.2
    cases blocked <;> exact ⟨hWf, hGrp, hSync⟩
  | succ fuel ih =>
    unfold settleAndDrain
    unfold SettleAndDrainSyncException at noExc
    dsimp only at noExc ⊢
    by_cases order : (clientRetirementOrder q || exitHeld params q) = true
    · simp only [order, ↓reduceIte] <;> trivial
    simp only [order, Bool.false_eq_true, ↓reduceIte]
    split
    · trivial
    let sized := settleQueue params inputs q before
    cases result : OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state with
    | error _ => trivial
    | ok renames =>
      try rw [result] at noExc
      dsimp only at noExc ⊢
      exact settleAndDrain_post_sync params inputs before fuel
        (rekeyAfter before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }) blocked _ _ _ _ _
        ⟨renames.wellFormed (settleQueue_preserves params inputs q hB.1 before),
          Groups.groupsOK_of_sessions renames.sessions
            (groupsOK_of_groupsPreserved (settleQueue_groupsPreserved params inputs q before) hB.2.1),
          Groups.synchronized_of_sessions renames.sessions
            (synchronized_of_groupsPreserved (settleQueue_groupsPreserved params inputs q before) hB.2.2)⟩
        (Alerts.settleSelections_shape _ _)
        noExc
        ih

def SettleResultSyncException (params : Params) (inputs : QueueInputs) (before : Option State) :
    QueueResult → Prop
  | .done q => SettleAndDrainSyncException params inputs before 16 q false
  | .blocked q => SettleAndDrainSyncException params inputs before 16 q true
  | .outside _ | .rejected _ | .exhausted => False

theorem settleResult_sync (params : Params) (inputs : QueueInputs) (before : Option State)
    (res : QueueResult)
    (hB : res.Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s))
    (noExc : ¬ SettleResultSyncException params inputs before res) :
    (settleResult params inputs before res).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  cases res with
  | done q => exact settleAndDrain_sync params inputs before 16 q false hB noExc
  | blocked q => exact settleAndDrain_sync params inputs before 16 q true hB noExc
  | outside _ | rejected _ | exhausted => trivial

def LockEventSyncException (params : Params) (inputs : QueueInputs) (q : QueueState)
    (event : LockEvent) : Prop :=
  let g := queueSizing params q
  let result := lockEventResult g q.state event
  match result.reply.status with
  | .outside _ => False
  | .ok | .error =>
    let next := result.reply.change.state
    let clear := clearOutput q none
    let notices := if inputs.notes then
      let layouts := q.state.clients.zipIdx.filterMap fun (c, i) =>
        if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none
      (renderAdditional q.state next layouts
        (resizedOccurrences g q.state next result.reply.appliedSizes)).flatMap
        fun (i, lines) => lines.map (i, ·)
    else []
    SettleResultSyncException params inputs (some q.state) (.done { clear with
      state := next
      queue := { clear.queue with
        notices
        terminalEffects := result.terminal
        deferredSizes := result.reply.recordSizes q.queue.deferredSizes } })

theorem runLockEvent_sync (params : Params) (inputs : QueueInputs) (q : QueueState)
    (event : LockEvent)
    (hB : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ LockEventSyncException params inputs q event) :
    (runLockEvent params inputs q event).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  unfold runLockEvent
  unfold LockEventSyncException at noExc
  dsimp only at noExc ⊢
  cases hSt : (lockEventResult (queueSizing params q) q.state event).reply.status with
  | outside _ => trivial
  | ok | error =>
    rw [hSt] at noExc
    dsimp only at noExc ⊢
    apply checkQueueStores_holds
    apply settleResult_sync _ _ _ _ _ noExc
    exact ⟨(lockEventResult (queueSizing params q) q.state event).reply.change.wellFormed hB.1,
      groupsOK_of_groupsPreserved (lockEventResult (queueSizing params q) q.state event).reply.change.groupsPreserved hB.2.1,
      synchronized_of_groupsPreserved (lockEventResult (queueSizing params q) q.state event).reply.change.groupsPreserved hB.2.2⟩

def TextSyncException (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (text : Bytes) : Prop :=
  let p := queueParams params inputs (noteState q)
  let control := (Queue.clientAt q.state client).any Client.control
  let submitted := Queue.submit p (clearOutput q client client.isNone).toQState client text { control }
  SubmittedSyncException params inputs p submitted q.keys q.queue.nextId q.clientKeys ∨
    SettleResultSyncException params inputs (some q.state)
      (runSubmitted params inputs p submitted q.keys q.queue.nextId false q.clientKeys)

theorem runText_sync (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (text : Bytes)
    (hB : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ TextSyncException params inputs q client text) :
    (runText params inputs q client text).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  unfold runText
  unfold TextSyncException at noExc
  dsimp only at noExc ⊢
  apply checkQueueStores_holds
  apply settleResult_sync _ _ _ _ _ (fun bad => noExc (Or.inr bad))
  exact runSubmitted_sync _ _ _ _ _ _ hB (fun bad => noExc (Or.inl bad))

def ArgvQueueSyncException (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (argv : List Bytes) : Prop :=
  let p := queueParams params inputs (noteState q)
  let submitted := Queue.submitArgv p (clearOutput q client client.isNone).toQState client argv
  SubmittedSyncException params inputs p submitted q.keys q.queue.nextId q.clientKeys ∨
    SettleResultSyncException params inputs (some q.state)
      (runSubmitted params inputs p submitted q.keys q.queue.nextId false q.clientKeys)

theorem runArgv_sync (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Option Nat) (argv : List Bytes)
    (hB : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ ArgvQueueSyncException params inputs q client argv) :
    (runArgv params inputs q client argv).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  unfold runArgv
  unfold ArgvQueueSyncException at noExc
  dsimp only at noExc ⊢
  apply checkQueueStores_holds
  apply settleResult_sync _ _ _ _ _ (fun bad => noExc (Or.inr bad))
  exact runSubmitted_sync _ _ _ _ _ _ hB (fun bad => noExc (Or.inl bad))

def AlertSyncException (params : Params) (inputs : QueueInputs) (q : QueueState)
    (input : Alerts.Input) : Prop :=
  let base := queueParams params inputs (noteState q)
  let clear := clearOutput q none
  let p := liveQueueParams params inputs base clear
  match Queue.submitInput p clear.toQState input with
  | .error _ => False
  | .ok submitted =>
    SubmittedSyncException params inputs p submitted q.keys q.queue.nextId q.clientKeys ∨
      SettleResultSyncException params inputs (some q.state)
        (runSubmitted params inputs p submitted q.keys q.queue.nextId false q.clientKeys)

theorem runAlertInput_sync (params : Params) (inputs : QueueInputs) (q : QueueState)
    (input : Alerts.Input)
    (hB : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ AlertSyncException params inputs q input) :
    (runAlertInput params inputs q input).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  unfold runAlertInput
  unfold AlertSyncException at noExc
  dsimp only at noExc ⊢
  cases hSub : Queue.submitInput _ (clearOutput q none).toQState input with
  | error _ => trivial
  | ok submitted =>
    rw [hSub] at noExc
    have hShape := Queue.submitInput_shape _ (clearOutput q none).toQState input submitted hSub
    apply checkQueueStores_holds
    apply settleResult_sync _ _ _ _ _ (fun bad => noExc (Or.inr bad))
    apply runSubmitted_sync _ _ _ _ _ _ _ (fun bad => noExc (Or.inl bad))
    exact ⟨by rw [← Alerts.shape_wellFormed, hShape, Alerts.shape_wellFormed]; exact hB.1,
      groupsOK_of_groupsPreserved (alertsShape_groupsPreserved hShape) hB.2.1,
      synchronized_of_groupsPreserved (alertsShape_groupsPreserved hShape) hB.2.2⟩

def ExternalEventsSyncException (params : Params) (inputs : QueueInputs) (q : QueueState)
    (events : List Hooks.Payload) : Prop :=
  let base := queueParams params inputs (noteState q)
  let clear := clearOutput q none
  let p := liveQueueParams params inputs base clear
  match Queue.submitEvents p clear.toQState events with
  | .error _ => False
  | .ok submitted =>
    SubmittedSyncException params inputs p submitted q.keys q.queue.nextId q.clientKeys ∨
      SettleResultSyncException params inputs (some q.state)
        (runSubmitted params inputs p submitted q.keys q.queue.nextId false q.clientKeys)

theorem runExternalEvents_sync (params : Params) (inputs : QueueInputs) (q : QueueState)
    (events : List Hooks.Payload)
    (hB : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ ExternalEventsSyncException params inputs q events) :
    (runExternalEvents params inputs q events).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  unfold runExternalEvents
  unfold ExternalEventsSyncException at noExc
  dsimp only at noExc ⊢
  cases hSub : Queue.submitEvents _ (clearOutput q none).toQState events with
  | error _ => trivial
  | ok submitted =>
    rw [hSub] at noExc
    have hEq := submitEvents_state hSub
    apply checkQueueStores_holds
    apply settleResult_sync _ _ _ _ _ (fun bad => noExc (Or.inr bad))
    apply runSubmitted_sync _ _ _ _ _ _ _ (fun bad => noExc (Or.inl bad))
    exact ⟨hEq ▸ hB.1, hEq ▸ hB.2.1, hEq ▸ hB.2.2⟩

def DisconnectSyncException (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat) : Prop :=
  match q.state.clients[client]? with
  | none => False
  | some old =>
    let clear := clearOutput q none
    let lost := Queue.clientLost clear.queue client
    let before := q.state
    let len := before.clients.length
    let after := (dropClientAt before client).state
    let latest := latestAfterRemoval after lost.latestWindowClients
    let g := queueSizing params q
    let activePayloads := clientActivePayloads g before after lost.latestWindowClients latest
    let detachedPayloads := if old.session.isSome then
        [Hooks.forClient g before (bytes "client-detached") client] else []
    let closedPayloads := if !old.name.isEmpty then
        [Hooks.forClient g before (bytes "client-closed") client] else []
    let detachNotices := if inputs.notes && old.session.isSome then
        let layouts := before.clients.zipIdx.filterMap fun (c, i) =>
          if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none
        (renderAdditional before after layouts [(before, .clientDetached old.name)]).flatMap
          fun (i, lines) => lines.map (i, ·)
      else []
    let reindexed := { reindexQueue client len lost with
      latestWindowClients := latest
      notices := lost.notices ++ detachNotices }
    let detached : QueueState := ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩
    let base := queueParams params inputs (noteState detached)
    let p := liveQueueParams params inputs base detached
    DeadDrainSyncException params inputs p (len - 1) p.fuel detached ∨
      match drainDeadClient params inputs p (len - 1) p.fuel detached with
      | .outside _ | .rejected _ | .exhausted => False
      | .done mid | .blocked mid =>
        let cleaned : QueueState := { mid with queue := purgeDeadClient (len - 1) mid.queue }
        if (lossHold (queueSizing params cleaned) cleaned.state).isSome || sourceElsewhere client lost then False else
        let swept := lossSweep params inputs before cleaned
        let quiet := quietNotices swept.1
        let p2 := liveQueueParams params inputs (queueParams params inputs (noteState quiet)) quiet
        let events := activePayloads ++ detachedPayloads ++ closedPayloads ++
          Queue.eventsFromOccurrences p2 cleaned.state swept.2
        match Queue.submitEvents p2 quiet.toQState events with
        | .error _ => False
        | .ok submitted =>
          SubmittedSyncException params inputs p2 submitted quiet.keys quiet.queue.nextId quiet.clientKeys ∨
            SettleResultSyncException params inputs (some before)
              (rekeyResult (some before) quiet
                (runSubmitted params inputs p2 submitted quiet.keys quiet.queue.nextId false quiet.clientKeys))

theorem disconnectClient_sync (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat)
    (hB : Server.WellFormed q.state ∧ Groups.GroupsOK q.state ∧ Groups.Synchronized q.state)
    (noExc : ¬ DisconnectSyncException params inputs q client) :
    (disconnectClient params inputs q client).Holds
      (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s) := by
  unfold disconnectClient
  unfold DisconnectSyncException at noExc
  cases hC : q.state.clients[client]? with
  | none => trivial
  | some old =>
    rw [hC] at noExc
    dsimp only at noExc ⊢
    let clear := clearOutput q none
    let lost := Queue.clientLost clear.queue client
    let before := q.state
    let len := before.clients.length
    let after := (dropClientAt before client).state
    let latest := latestAfterRemoval after lost.latestWindowClients
    let g := queueSizing params q
    let activePayloads := clientActivePayloads g before after lost.latestWindowClients latest
    let detachedPayloads := if old.session.isSome then
        [Hooks.forClient g before (bytes "client-detached") client] else []
    let closedPayloads := if !old.name.isEmpty then
        [Hooks.forClient g before (bytes "client-closed") client] else []
    let detachNotices := if inputs.notes && old.session.isSome then
        let layouts := before.clients.zipIdx.filterMap fun (c, i) =>
          if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none
        (renderAdditional before after layouts [(before, .clientDetached old.name)]).flatMap
          fun (i, lines) => lines.map (i, ·)
      else []
    let reindexed := { reindexQueue client len lost with
      latestWindowClients := latest
      notices := lost.notices ++ detachNotices }
    let detached : QueueState := ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩
    let base := queueParams params inputs (noteState detached)
    let p := liveQueueParams params inputs base detached
    have hDrop : Server.WellFormed detached.state ∧ Groups.GroupsOK detached.state ∧ Groups.Synchronized detached.state :=
      ⟨(dropClientAt before client).wellFormed hB.1,
        groupsOK_of_groupsPreserved (dropClientAt before client).groupsPreserved hB.2.1,
        synchronized_of_groupsPreserved (dropClientAt before client).groupsPreserved hB.2.2⟩
    have hDr := drainDeadClient_sync params inputs p (len - 1) p.fuel detached hDrop (fun bad => noExc (Or.inl bad))
    cases hD : drainDeadClient params inputs p (len - 1) p.fuel detached with
    | outside _ | rejected _ | exhausted => trivial
    | done mid | blocked mid =>
      rw [hD] at hDr noExc
      have noTail := fun bad => noExc (Or.inr bad)
      dsimp only at noTail ⊢
      split
      · trivial
      rename_i held
      simp only [held, Bool.false_eq_true, ↓reduceIte] at noTail
      let cleaned : QueueState := { mid with queue := purgeDeadClient (len - 1) mid.queue }
      let swept := lossSweep params inputs before cleaned
      let quiet := quietNotices swept.1
      let p2 := liveQueueParams params inputs (queueParams params inputs (noteState quiet)) quiet
      let events := activePayloads ++ detachedPayloads ++ closedPayloads ++
        Queue.eventsFromOccurrences p2 cleaned.state swept.2
      have hSw : Server.WellFormed quiet.state ∧ Groups.GroupsOK quiet.state ∧
          Groups.Synchronized quiet.state :=
        ⟨lossSweep_wellFormed params inputs before cleaned hDr.1,
          groupsOK_of_groupsPreserved (lossSweep_groupsPreserved params inputs before cleaned) hDr.2.1,
          synchronized_of_groupsPreserved (lossSweep_groupsPreserved params inputs before cleaned) hDr.2.2⟩
      apply withNotices_holds
      cases hSub : Queue.submitEvents p2 quiet.toQState events with
      | error _ => trivial
      | ok submitted =>
        rw [hSub] at noTail
        have hEq := submitEvents_state hSub
        apply checkQueueStores_holds
        apply settleResult_sync _ _ _ _ _ (fun bad => noTail (Or.inr bad))
        apply (rekeyResult_holds (some before) quiet).mpr
        apply runSubmitted_sync _ _ _ _ _ _ _ (fun bad => noTail (Or.inl bad))
        exact ⟨hEq ▸ hSw.1, hEq ▸ hSw.2.1, hEq ▸ hSw.2.2⟩

def RequestSyncException (exe : Exe) : Request → Prop
  | .client name session utf8 peer =>
    match addClient exe.full name session utf8 peer with
    | none => False
    | some (full, id) =>
      let latest := (full.state.clients[id]?).elim exe.queue.queue.latestWindowClients
        (markLatest full.state exe.queue.queue.latestWindowClients)
      let nextQ : QueueState := { exe.queue with
        state := full.state, keys := full.keys
        queue := { exe.queue.queue with latestWindowClients := latest } }
      let event := Hooks.forClient (given exe.params full) full.state (bytes "client-created") id
      ExternalEventsSyncException exe.params exe.inputs nextQ [event]
  | .lockEvent event => LockEventSyncException exe.params exe.inputs exe.queue event
  | .alert input => AlertSyncException exe.params exe.inputs exe.queue input
  | .submitEvents events => ExternalEventsSyncException exe.params exe.inputs exe.queue events
  | .disconnect client =>
    if validCaller exe (some client) then DisconnectSyncException exe.params exe.inputs exe.queue client
    else False
  | .run client argv =>
    if validCaller exe client then ArgvQueueSyncException exe.params exe.inputs exe.queue client argv
    else False
  | .text client text =>
    if validCaller exe client then TextSyncException exe.params exe.inputs exe.queue client text
    else False
  | _ => False

def TraceSyncException : Exe → List Request → Prop
  | _, [] => False
  | exe, req :: rest =>
    RequestSyncException exe req ∨ TraceSyncException (step exe req).1 rest

theorem initial_synchronized (params : Params) : Groups.Synchronized (Exec.initial params).state := by
  intro a ha
  simp [Exec.initial, Server.initial, Access.initializeAcl] at ha

theorem commandReply_sync {exe : Exe} {client : Option Nat} {res : QueueResult}
    (hBefore : Groups.Synchronized exe.full.state)
    (hRes : res.Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s ∧ Groups.Synchronized s)) :
    Groups.Synchronized (commandReply exe client res).1.full.state := by
  cases res with
  | done q | blocked q =>
    simp only [commandReply]
    split
    · exact hBefore
    · split
      · exact hBefore
      · exact hRes.2.2
  | outside _ => exact hBefore
  | rejected _ => exact hBefore
  | exhausted => exact hBefore

theorem exe_step_synchronized (exe : Exe) (req : Request)
    (reached : exe.Reachable) (sync : Groups.Synchronized exe.full.state)
    (noExc : ¬ RequestSyncException exe req) :
    Groups.Synchronized (step exe req).1.full.state := by
  have hB : Server.WellFormed exe.queue.state ∧ Groups.GroupsOK exe.queue.state ∧ Groups.Synchronized exe.queue.state :=
    ⟨reached.wellFormed.server, reached.groupsOK, sync⟩
  cases req with
  | reset shell editor owner => exact initial_synchronized _
  | client name session utf8 peer =>
    unfold step
    unfold RequestSyncException at noExc
    cases hAdd : addClient exe.full name session utf8 peer with
    | none =>
      simp only [hAdd]
      split <;> exact sync
    | some pair =>
      rcases pair with ⟨full, id⟩
      simp only [hAdd] at noExc ⊢
      have gp := addClient_groupsPreserved hAdd
      have hWfFull := addClient_wellFormed reached.wellFormed hAdd
      have hBNext : Server.WellFormed full.state ∧ Groups.GroupsOK full.state ∧ Groups.Synchronized full.state :=
        ⟨hWfFull.server, groupsOK_of_groupsPreserved gp reached.groupsOK,
          synchronized_of_groupsPreserved gp sync⟩
      have hExt := runExternalEvents_sync exe.params exe.inputs _ _ hBNext noExc
      cases hRun : runExternalEvents exe.params exe.inputs _ _ with
      | done q' => rw [hRun] at hExt; exact hExt.2.2
      | blocked q' => rw [hRun] at hExt; exact hExt.2.2
      | outside _ => exact sync
      | rejected _ => exact sync
      | exhausted => exact sync
  | account _ _ _ => exact sync
  | lockEvent event =>
    exact commandReply_sync sync (runLockEvent_sync exe.params exe.inputs exe.queue event hB noExc)
  | alert input =>
    exact commandReply_sync sync (runAlertInput_sync exe.params exe.inputs exe.queue input hB noExc)
  | submitEvents events =>
    exact commandReply_sync sync (runExternalEvents_sync exe.params exe.inputs exe.queue events hB noExc)
  | disconnect client =>
    unfold step
    unfold RequestSyncException at noExc
    dsimp only at noExc ⊢
    split
    · next ok =>
      simp only [ok, ite_true] at noExc
      exact commandReply_sync sync (disconnectClient_sync exe.params exe.inputs exe.queue client hB noExc)
    · exact sync
  | caller _ _ _ =>
    unfold step updateCaller
    dsimp only
    split <;> exact sync
  | callerEnv _ _ =>
    unfold step updateCaller
    dsimp only
    split <;> exact sync
  | run client argv =>
    unfold step
    unfold RequestSyncException at noExc
    dsimp only at noExc ⊢
    split
    · next ok =>
      simp only [ok, ite_true] at noExc
      exact commandReply_sync sync (runArgv_sync exe.params exe.inputs exe.queue client argv hB noExc)
    · exact sync
  | text client line =>
    unfold step
    unfold RequestSyncException at noExc
    dsimp only at noExc ⊢
    split
    · next ok =>
      simp only [ok, ite_true] at noExc
      exact commandReply_sync sync (runText_sync exe.params exe.inputs exe.queue client line hB noExc)
    · exact sync
  | file _ _ => exact sync
  | shell _ _ _ => exact sync
  | notes _ => exact sync
  | state => exact sync
  | coverage => exact sync
  | bad => exact sync

theorem exe_fold_synchronized_from (exe : Exe) (requests : List Request)
    (reached : exe.Reachable) (sync : Groups.Synchronized exe.full.state)
    (noExc : ¬ TraceSyncException exe requests) :
    Groups.Synchronized (requests.foldl (fun e req => (step e req).1) exe).full.state := by
  induction requests generalizing exe with
  | nil => exact sync
  | cons req rest ih =>
    exact ih (step exe req).1 (exe_step_reachable reached req)
      (exe_step_synchronized exe req reached sync (fun bad => noExc (Or.inl bad)))
      (fun bad => noExc (Or.inr bad))

theorem exe_fold_synchronized (params : Params) (requests : List Request)
    (noExc : ¬ TraceSyncException (boot params) requests) :
    Groups.Synchronized (requests.foldl (fun exe req => (step exe req).1) (boot params)).full.state :=
  exe_fold_synchronized_from (boot params) requests
    (by change Reachable params (noteState (queued (Exec.initial params))); exact Reachable.boot)
    (initial_synchronized params) noExc

theorem exe_fold_synchronized_or_exception (params : Params) (requests : List Request) :
    Groups.Synchronized (requests.foldl (fun exe req => (step exe req).1) (boot params)).full.state ∨
      TraceSyncException (boot params) requests := by
  by_cases exc : TraceSyncException (boot params) requests
  · exact Or.inr exc
  · exact Or.inl (exe_fold_synchronized params requests exc)

theorem synchronized_of_isSynchronized {st : State} (h : Groups.isSynchronized st = true) :
    Groups.Synchronized st := by
  intro a ha b hb named same
  have hAll := List.all_eq_true.mp (List.all_eq_true.mp h a ha) b hb
  simp only [same, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_self_eq_true,
    Bool.and_true, beq_iff_eq, Option.isSome_eq_false_iff] at hAll
  rcases hAll with hNone | hEq
  · rw [← same] at hNone
    cases hG : a.group <;> simp [hG] at named hNone
  · exact hEq

def syncFixtureParams : Params :=
  let rows := Options.catalog.rows.filter fun row =>
    (["base-index", "default-shell", "default-size", "key-table", "renumber-windows"].map bytes).contains row.name
  { catalog := { rows, renames := [] }
    keyDefaults := {} }

def syncFixtureBoot : Exe :=
  { boot syncFixtureParams with
    inputs := { (boot syncFixtureParams).inputs with build := Queue.Cases.fixtureBuilder } }

theorem syncFixtureBoot_reachable : syncFixtureBoot.Reachable := by
  change Reachable syncFixtureParams (noteState (queued (Exec.initial syncFixtureParams)))
  exact Reachable.boot

end Tmuxspec.Server.Exec
