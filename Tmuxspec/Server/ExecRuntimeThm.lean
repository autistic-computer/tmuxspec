import Tmuxspec.Server.ExecNetThm
import Tmuxspec.Server.ExecDispositionPublicationThm
import Tmuxspec.Server.ExecExeDispositionCaseThm
import Tmuxspec.Server.ExecDesyncCaseThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxHeartbeats 8000000
set_option maxRecDepth 16384

private theorem familyChecksProved_sound {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state)
    (proved : familyChecksProved cmd = true) :
    runFamily params full inv cmd = runFamily params full inv cmd false := by
  rcases Bool.or_eq_true_iff.mp proved with readOnly | grouped
  · simp only [runFamily, ite_true, Bool.false_eq_true, ite_false, familyStepChecked_readonly_sound readOnly wf,
      readOnly]
  · obtain ⟨name, target⟩ := Bool.and_eq_true_iff.mp grouped
    have named := beq_iff_eq.mp name
    cases hTarget : Sessions.flag cmd 't' with
    | none => simp [hTarget] at target
    | some text =>
      let g := givenForCommand params full inv cmd
      let raw := Sessions.newGroupedSession g full.state inv cmd text
      have chosen : Sessions.groupCommand (Sessions.entryName cmd) g full.state inv cmd = some raw := by
        simp [Sessions.groupCommand, named, hTarget, raw]
      have sound := (newGroupedSession_wf_groupsOK g inv cmd text wf groups).1
      have safe : Sessions.boundaryFault raw = false := Groups.boundaryFault_of_wellFormed sound
      let result := Sessions.atomicOutside full.state raw
      have good : Server.WellFormed result.state := by
        unfold result Sessions.atomicOutside
        cases raw.status <;> first | exact sound | exact wf
      have checked : familyStepChecked params full inv cmd = some (.ok result) := by
        simp [familyStepChecked, g, chosen, Sessions.runWithGroupsChecked, Sessions.checkGroupedStep, safe, result]
      have unchecked : familyStep params full inv cmd false = some result := by
        simp [familyStep, g, runSessionUnchecked, chosen, result]
      simp only [runFamily, ite_true, Bool.false_eq_true, ite_false, checked, unchecked, Option.map_some]
      rw [checkFamily_eq_publish.mpr (.inr good)]

private theorem executeCommand_omit_proved {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state) :
    executeCommand params full inv cmd true true = executeCommand params full inv cmd := by
  unfold executeCommand
  dsimp only
  split
  · rfl
  · rfl
  all_goals
    split
    · rfl
    split
    · rfl
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · split
              · rename_i raw ran
                exact (windowDispositionStep_publish_without_check wf groups ran).symm
              · split
                · rename_i raw ran
                  exact (runJson_eq_publishJson (checkedPaneStep_wellFormed wf groups ran).1).symm
                · cases proved : familyChecksProved cmd with
                  | false => rfl
                  | true => exact (familyChecksProved_sound wf groups proved).symm

private theorem execute_omit_proved {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : Server.WellFormed full.state) (groups : Groups.GroupsOK full.state) :
    execute params full inv cmd true true = execute params full inv cmd := by
  unfold execute
  rw [executeCommand_omit_proved wf groups]

private theorem queuedCommand_omit_proved (params : Params) (st : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (inv : Invocation) (inputs : QueueInputs) (keys : Keys.Store)
    (wf : Server.WellFormed st) (groups : Groups.GroupsOK st) :
    queuedCommandWith id params st data prep inv inputs keys true true =
      queuedCommandWith id params st data prep inv inputs keys := by
  unfold queuedCommandWith
  dsimp only
  cases parsed : prep.command.parsed with
  | some cmd =>
    simp only [parsed, id_eq]
    exact execute_omit_proved wf groups
  | none =>
    simp only [parsed, id_eq, dispatchCandidate]
    cases prepared : prepare (queueFull st data keys) prep.command.argv with
    | error _ => rfl
    | ok cmd => exact execute_omit_proved wf groups

private theorem queueAdvance_omit_proved (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    Queue.advance (liveQueueParams params inputs p q true true) q.toQState action scan =
      Queue.advance (liveQueueParams params inputs p q) q.toQState action scan := by
  let proved := liveQueueParams params inputs p q true true
  let checked := liveQueueParams params inputs p q
  cases action with
  | stop | rescan | outside _ | complete _ => rfl
  | fire key item rest =>
    have fire : Queue.fireItem proved q.state q.queue key item =
        Queue.fireItem checked q.state q.queue key item := by
      unfold Queue.fireItem
      cases phase : item.phase with
      | continued | waiting => rfl
      | fresh =>
        cases body : item.body with
        | callback _ => rfl
        | command cmd =>
          simp only [phase, body]
          split
          · rfl
          · unfold Queue.fireCommand
            let data := { q.queue with number := q.queue.number + 1 }
            let metadata := checked.metadata cmd.name
            let guarded := Queue.guard checked q.state data item.client "begin"
              (Queue.contextAt data item.context).control
            change (Queue.prepare proved q.state guarded item cmd metadata).bind _ =
              (Queue.prepare checked q.state guarded item cmd metadata).bind _
            rw [show Queue.prepare proved q.state guarded item cmd metadata =
              Queue.prepare checked q.state guarded item cmd metadata from rfl]
            cases prepared : Queue.prepare checked q.state guarded item cmd metadata with
            | error _ => rfl
            | ok result =>
              obtain ⟨data, prep, inv, failed⟩ := result
              simp only [Except.bind]
              change ((if failed then .ok (.complete data .error) else Queue.plan proved q.state data prep) :
                Except Bytes Queue.Plan).bind _ = _
              rw [show Queue.plan proved q.state data prep = Queue.plan checked q.state data prep from rfl]
              cases passed : (if failed then .ok (.complete data .error) else Queue.plan checked q.state data prep) with
              | error _ => rfl
              | ok plan =>
                cases plan with
                | complete _ _ => rfl
                | delegate =>
                  simp only [Except.bind, Queue.enact, Queue.runDelegated]
                  have same : Queue.delegated proved q.state (Queue.takeCommandDone checked data key).1 prep inv =
                      Queue.delegated checked q.state (Queue.takeCommandDone checked data key).1 prep inv := by
                    unfold Queue.delegated proved checked liveQueueParams
                    dsimp only
                    unfold queueDelegateWithCheck
                    rw [queuedCommand_omit_proved _ _ _ _ _ _ _ wf groups]
                  have take : Queue.takeCommandDone proved data key = Queue.takeCommandDone checked data key := rfl
                  rw [take, same]
                  cases Queue.delegated checked q.state (Queue.takeCommandDone checked data key).1 prep inv <;> rfl
    simp only [Queue.advance, fire, proved, checked]

private theorem keyStoreAfter_omit_proved (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action)
    (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    keyStoreAfter params inputs (liveQueueParams params inputs p q true true) q action true true =
      keyStoreAfter params inputs (liveQueueParams params inputs p q) q action := by
  cases action with
  | stop | rescan | outside _ | complete _ => rfl
  | fire key item rest =>
    let proved := liveQueueParams params inputs p q true true
    let checked := liveQueueParams params inputs p q
    have guard (data : Queue.QueueData) (client : Option Nat) (name : String) (control : Bool) :
        Queue.guard proved q.state data client name control =
          Queue.guard checked q.state data client name control := rfl
    have metadata (name : Bytes) : proved.metadata name = checked.metadata name := rfl
    have prepare (data : Queue.QueueData) (cmd : Queue.Command) (md : Queue.Metadata) :
        Queue.prepare proved q.state data item cmd md = Queue.prepare checked q.state data item cmd md := rfl
    have plan (data : Queue.QueueData) (prep : Queue.Prepared) :
        Queue.plan proved q.state data prep = Queue.plan checked q.state data prep := rfl
    have take (data : Queue.QueueData) :
        Queue.takeCommandDone proved data key = Queue.takeCommandDone checked data key := rfl
    have command (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation) :
        queuedCommandWith id params q.state data prep inv inputs q.keys true true =
          queuedCommandWith id params q.state data prep inv inputs q.keys :=
      queuedCommand_omit_proved _ _ _ _ _ _ _ wf groups
    change keyStoreAfter params inputs proved q (.fire key item rest) true true =
      keyStoreAfter params inputs checked q (.fire key item rest)
    simp only [keyStoreAfter, guard, metadata, prepare, plan, take, command]

private theorem advanceQueueCore_omit_proved (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    advanceQueueCore params inputs p q action scan true true = advanceQueueCore params inputs p q action scan := by
  have rejection :
      firingRejection params inputs (liveQueueParams params inputs p q true true) q true true action =
        firingRejection params inputs (liveQueueParams params inputs p q) q true false action := by
    have invocation : firingInvocation (liveQueueParams params inputs p q true true) q action =
        firingInvocation (liveQueueParams params inputs p q) q action := by
      cases action <;> rfl
    have command (data : Queue.QueueData) (prep : Queue.Prepared) (inv : Invocation) :
        queuedCommandWith id params q.state data prep inv inputs q.keys true true =
          queuedCommandWith id params q.state data prep inv inputs q.keys :=
      queuedCommand_omit_proved _ _ _ _ _ _ _ wf groups
    simp only [firingRejection, invocation, command]
  have failure (result : Queue.Result) :
      advancingFailure params inputs (liveQueueParams params inputs p q true true) q action true true result =
        advancingFailure params inputs (liveQueueParams params inputs p q) q action true false result := by
    cases result <;> simp only [advancingFailure, rejection]
  simp only [advanceQueueCore, queueAdvance_omit_proved _ _ _ _ _ _ wf groups,
    keyStoreAfter_omit_proved _ _ _ _ _ wf groups, failure]

private theorem advanceQueue_omit_proved (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    advanceQueue params inputs p q action scan true true = advanceQueue params inputs p q action scan := by
  let config := clientKeyParams params q action
  let live := liveQueueParams config inputs p q
  unfold advanceQueue
  cases ran : stageClientKeys config inputs live q action with
  | error _ => simp [config, live, ran, Except.mapError, Except.bind, Bind.bind]
  | ok staged =>
    have kept := stageClientKeys_preserves
      (P := fun st => Server.WellFormed st ∧ Groups.GroupsOK st) (fun g i plan =>
      let change := applyClientKey g q.state i plan
      ⟨change.wellFormed wf, groupsOK_of_groupsPreserved change.groupsPreserved groups⟩) ⟨wf, groups⟩ ran
    simpa only [config, live, ran, Except.mapError, Except.bind, Bind.bind] using
      advanceQueueCore_omit_proved config inputs p staged action scan kept.1 kept.2

private theorem advanceQueue_keeps (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q next : QueueState) (action : Queue.Action) (scan nextScan : Queue.Scan)
    (before : Server.WellFormed q.state ∧ Groups.GroupsOK q.state)
    (ran : advanceQueue params inputs p q action scan = .ok (next, nextScan)) :
    Server.WellFormed next.state ∧ Groups.GroupsOK next.state := by
  have kept := advanceQueue_wf_groupsOK params inputs p q action scan before
  rw [ran] at kept
  exact kept

theorem drainCommands_omit_proved (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan)
    (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    drainCommands params inputs p fuel q scan true true = drainCommands params inputs p fuel q scan := by
  induction fuel generalizing q scan with
  | zero => rfl
  | succ fuel ih =>
    simp only [drainCommands, advanceQueue_omit_proved _ _ _ _ _ _ wf groups]
    cases h : advanceQueue params inputs p q (Queue.action p q.queue scan) scan with
    | error _ => rfl
    | ok pair =>
      have kept := advanceQueue_keeps _ _ _ _ _ _ _ _ ⟨wf, groups⟩ h
      exact ih pair.1 pair.2 kept.1 kept.2

private theorem runSubmitted_omit_proved (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (submitted : Queue.QState) (keys : Keys.Store) (first : Nat)
    {clientKeys : ClientKeyQueue}
    (before : Server.WellFormed submitted.state ∧ Groups.GroupsOK submitted.state) :
    runSubmitted params inputs p submitted keys first true clientKeys =
      runSubmitted params inputs p submitted keys first false clientKeys := by
  apply drainCommands_omit_proved
  · simpa only [authorizeSubmission_state] using before.1
  · simpa only [authorizeSubmission_state] using before.2

private theorem settlePost_omit_proved (params : Params) (inputs : QueueInputs)
    (before : Option State) (fuel : Nat) (settled : QueueState) (blocked : Bool)
    (p : Queue.Params) (resizePayloads : List Hooks.Payload) (alertEffect : Alerts.Effect)
    (moreResize needsPost : Bool)
    (hWf : Server.WellFormed settled.state) (hGrp : Groups.GroupsOK settled.state)
    (hShape : Alerts.shape alertEffect.state = Alerts.shape settled.state)
    (ih : ∀ q' b', Server.WellFormed q'.state → Groups.GroupsOK q'.state →
      settleAndDrain params inputs before fuel q' b' true = settleAndDrain params inputs before fuel q' b') :
    (let post := fun skip =>
      if !needsPost then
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
              match drainCommands params inputs p p.fuel next (Queue.startScan next.state) true skip with
              | .done drained =>
                let rekeyed := rekeyAfter before settled drained
                withNotices rekeyed.queue.notices
                  (settleAndDrain params inputs before fuel (quietNotices rekeyed) false skip)
              | .blocked drained =>
                let rekeyed := rekeyAfter before settled drained
                withNotices rekeyed.queue.notices
                  (settleAndDrain params inputs before fuel (quietNotices rekeyed) true skip)
              | .outside reason => .outside reason
              | .rejected check => .rejected check
              | .exhausted => .exhausted
    post true = post false) := by
  dsimp only
  cases needsPost
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    cases hPA : Queue.postAlerts p settled.toQState alertEffect with
    | error reason => rfl
    | ok afterAlerts =>
      dsimp only
      have hEqA := postAlerts_state hPA
      have hWfA : Server.WellFormed afterAlerts.state := by
        rw [hEqA, ← Alerts.shape_wellFormed, hShape, Alerts.shape_wellFormed]
        exact hWf
      have hGrpA : Groups.GroupsOK afterAlerts.state :=
        groupsOK_of_groupsPreserved (alertsShape_groupsPreserved (hEqA.symm ▸ hShape)) hGrp
      cases hSE : Queue.submitEvents p afterAlerts resizePayloads with
      | error reason => simp [hSE]
      | ok afterEvents =>
        simp only [hSE]
        have state := submitEvents_state hSE
        have startWf : Server.WellFormed afterEvents.state := state ▸ hWfA
        have startGroup : Groups.GroupsOK afterEvents.state := state ▸ hGrpA
        rw [drainCommands_omit_proved params inputs p p.fuel ⟨afterEvents, settled.keys, settled.clientKeys⟩
          (Queue.startScan afterEvents.state) startWf startGroup]
        split
        · rfl
        · have kept := drainCommands_wf_groupsOK params inputs p p.fuel ⟨afterEvents, settled.keys, settled.clientKeys⟩
              (Queue.startScan afterEvents.state) ⟨startWf, startGroup⟩
          cases hDrain : drainCommands params inputs p p.fuel ⟨afterEvents, settled.keys, settled.clientKeys⟩
              (Queue.startScan afterEvents.state) with
          | done q => rw [hDrain] at kept; exact congrArg (withNotices _) (ih _ false kept.1 kept.2)
          | blocked q => rw [hDrain] at kept; exact congrArg (withNotices _) (ih _ true kept.1 kept.2)
          | outside _ | rejected _ | exhausted => rfl

private theorem settleAndDrain_omit_proved (params : Params) (inputs : QueueInputs) (before : Option State)
    (fuel : Nat) (q : QueueState) (blocked : Bool)
    (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    settleAndDrain params inputs before fuel q blocked true = settleAndDrain params inputs before fuel q blocked := by
  induction fuel generalizing q blocked with
  | zero => rfl
  | succ fuel ih =>
    unfold settleAndDrain
    dsimp only
    by_cases order : (clientRetirementOrder q || exitHeld params q) = true
    · simp only [order, ↓reduceIte] <;> trivial
    simp only [order, Bool.false_eq_true, ↓reduceIte]
    split
    · rfl
    let sized := settleQueue params inputs q before
    cases result : OptionEffects.finishRenames (formatContext params (noteState sized).environment) sized.state with
    | error _ => simp only [result]
    | ok renames =>
      simp only [result]
      exact settlePost_omit_proved params inputs before fuel
        (rekeyAfter before sized { sized with state := renames.state, queue := renames.recordNotices inputs.notes sized.queue }) blocked _ _ _ _ _
        (renames.wellFormed (settleQueue_preserves params inputs q wf before))
        (Groups.groupsOK_of_sessions renames.sessions
          (groupsOK_of_groupsPreserved (settleQueue_groupsPreserved params inputs q before) groups))
        (Alerts.settleSelections_shape _ _)
        ih

private theorem settleResult_omit_proved (params : Params) (inputs : QueueInputs) (before : Option State)
    (out : QueueResult) (valid : out.Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s)) :
    settleResult params inputs before out true = settleResult params inputs before out := by
  cases out with
  | done q => exact settleAndDrain_omit_proved _ _ _ _ _ _ valid.1 valid.2
  | blocked q => exact settleAndDrain_omit_proved _ _ _ _ _ _ valid.1 valid.2
  | outside _ | rejected _ | exhausted => rfl

private theorem drainDeadClient_omit_proved (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (dead fuel : Nat) (q : QueueState) (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) :
    drainDeadClient params inputs p dead fuel q true = drainDeadClient params inputs p dead fuel q := by
  induction fuel generalizing q with
  | zero => rfl
  | succ fuel ih =>
    unfold drainDeadClient
    cases head : (Queue.items q.queue (some dead)).head? with
    | none => rfl
    | some item =>
      by_cases waiting : (item.phase == .waiting) = true
      · simp only [waiting, ite_true]
      · simp only [waiting, ite_false, advanceQueueCore_omit_proved _ _ _ _ _ _ wf groups]
        cases ran : advanceQueueCore params inputs p q (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ with
        | error _ => rfl
        | ok pair =>
          have kept := advanceQueueCore_wf_groupsOK params inputs p q (.fire (some dead) item [some dead])
            ⟨[some dead], false⟩ ⟨wf, groups⟩
          rw [ran] at kept
          exact ih (silenced q pair.1) kept.1 kept.2

private theorem finishRun_without_buffer_check (params : Params) (inputs : QueueInputs) (before : State)
    {out : QueueResult} (valid : out.Holds (fun s => Server.WellFormed s ∧ Groups.GroupsOK s))
    (buf : out.HoldsQueue Queue.BufferOK) :
    settleResult params inputs (some before) out true =
      checkQueueStores (settleResult params inputs (some before) out) := by
  rw [settleResult_omit_proved _ _ _ _ valid]
  have wf : out.Holds Server.WellFormed := by
    cases out <;> first | trivial | exact valid.1
  exact (checkQueueStores_eq_self (settleResult_bufferOK params inputs (some before) wf buf)).symm

private theorem submitted_without_buffer_check (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (submitted : Queue.QState) (keys : Keys.Store) (first : Nat) (before : State)
    {clientKeys : ClientKeyQueue}
    (wf : Server.WellFormed submitted.state) (groups : Groups.GroupsOK submitted.state)
    (buf : Queue.BufferOK submitted.queue) :
    settleResult params inputs (some before) (runSubmitted params inputs p submitted keys first true clientKeys) true =
      checkQueueStores (settleResult params inputs (some before)
        (runSubmitted params inputs p submitted keys first false clientKeys)) := by
  rw [runSubmitted_omit_proved _ _ _ _ _ _ ⟨wf, groups⟩]
  apply finishRun_without_buffer_check
  · exact runSubmitted_wf_groupsOK _ _ _ _ _ _ ⟨wf, groups⟩
  · exact runSubmitted_bufferOK _ _ _ _ _ _ wf buf

private theorem externalEvents_without_buffer_check (params : Params) (inputs : QueueInputs) (q : QueueState)
    (p : Queue.Params) (before : State) (events : List Hooks.Payload)
    (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) (buf : Queue.BufferOK q.queue) :
    (match Queue.submitEvents p q.toQState events with
      | .error reason => QueueResult.outside reason
      | .ok submitted =>
        settleResult params inputs (some before) (runSubmitted params inputs p submitted q.keys q.queue.nextId true q.clientKeys) true) =
    (match Queue.submitEvents p q.toQState events with
      | .error reason => QueueResult.outside reason
      | .ok submitted =>
        checkQueueStores (settleResult params inputs (some before)
          (runSubmitted params inputs p submitted q.keys q.queue.nextId false q.clientKeys))) := by
  cases ran : Queue.submitEvents p q.toQState events with
  | error _ => rfl
  | ok submitted =>
    apply submitted_without_buffer_check
    · rw [submitEvents_state ran]
      exact wf
    · rw [submitEvents_state ran]
      exact groups
    · simpa only [Queue.BufferOK, Queue.submitEvents_buffers p q.toQState events submitted ran] using buf

private theorem externalEventsRekeyed_without_buffer_check (params : Params) (inputs : QueueInputs) (q : QueueState)
    (p : Queue.Params) (before : State) (events : List Hooks.Payload)
    (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state) (buf : Queue.BufferOK q.queue) :
    (match Queue.submitEvents p q.toQState events with
      | .error reason => QueueResult.outside reason
      | .ok submitted =>
        settleResult params inputs (some before)
          (rekeyResult (some before) q
            (runSubmitted params inputs p submitted q.keys q.queue.nextId true q.clientKeys)) true) =
    (match Queue.submitEvents p q.toQState events with
      | .error reason => QueueResult.outside reason
      | .ok submitted =>
        checkQueueStores (settleResult params inputs (some before)
          (rekeyResult (some before) q
            (runSubmitted params inputs p submitted q.keys q.queue.nextId false q.clientKeys)))) := by
  cases ran : Queue.submitEvents p q.toQState events with
  | error _ => rfl
  | ok submitted =>
    dsimp only
    have hWf : Server.WellFormed submitted.state := (submitEvents_state ran) ▸ wf
    have hGrp : Groups.GroupsOK submitted.state := (submitEvents_state ran) ▸ groups
    have hBuf : Queue.BufferOK submitted.queue := by
      simpa only [Queue.BufferOK, Queue.submitEvents_buffers p q.toQState events submitted ran] using buf
    rw [runSubmitted_omit_proved _ _ _ _ _ _ ⟨hWf, hGrp⟩]
    apply finishRun_without_buffer_check
    · exact (rekeyResult_holds (some before) q).mpr (runSubmitted_wf_groupsOK _ _ _ _ _ _ ⟨hWf, hGrp⟩)
    · exact rekeyResult_bufferOK _ _ (runSubmitted_bufferOK _ _ _ _ _ _ hWf hBuf)

private theorem disconnect_without_buffer_check (params : Params) (inputs : QueueInputs) (q : QueueState)
    (client : Nat) (wf : Server.WellFormed q.state) (groups : Groups.GroupsOK q.state)
    (buf : Queue.BufferOK q.queue) :
    disconnectClient params inputs q client id true = disconnectClient params inputs q client := by
  unfold disconnectClient
  cases found : q.state.clients[client]? with
  | none => rfl
  | some old =>
    dsimp only
    let lost := Queue.clientLost (clearOutput q none).queue client
    let after := (dropClientAt q.state client).state
    generalize (if inputs.notes && old.session.isSome then
        (renderAdditional q.state (dropClientAt q.state client).state
          (q.state.clients.zipIdx.filterMap fun (c, i) =>
            if params.newLayouts c || Clients.clientHas c "new-layouts" then some i else none)
          [(q.state, .clientDetached old.name)]).flatMap
          fun (i, lines) => lines.map (i, ·)
      else []) = detachNotices
    let reindexed := { reindexQueue client q.state.clients.length lost with
      latestWindowClients := latestAfterRemoval after lost.latestWindowClients
      notices := lost.notices ++ detachNotices }
    let detached : QueueState := ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩
    let p := liveQueueParams params inputs (queueParams params inputs (noteState detached)) detached
    have wfDrop := (dropClientAt q.state client).wellFormed wf
    have bufDrop : Queue.BufferOK detached.queue := by
      simpa only [Queue.BufferOK, detached, reindexed, reindexQueue, lost, Queue.clientLost_buffers, clearOutput] using buf
    have kept := drainDeadClient_bufferOK params inputs p (q.state.clients.length - 1) p.fuel detached wfDrop bufDrop
    have groupsDrop := groupsOK_of_groupsPreserved (dropClientAt q.state client).groupsPreserved groups
    have sound := drainDeadClient_wf_groupsOK params inputs p (q.state.clients.length - 1) p.fuel detached
      ⟨wfDrop, groupsDrop⟩
    change (match drainDeadClient params inputs p (q.state.clients.length - 1) p.fuel detached true with
      | _ => _) = _
    rw [drainDeadClient_omit_proved params inputs p _ _ detached wfDrop groupsDrop]
    change (match drainDeadClient params inputs p (q.state.clients.length - 1) p.fuel detached with
      | _ => _) = (match drainDeadClient params inputs p (q.state.clients.length - 1) p.fuel detached with | _ => _)
    cases ran : drainDeadClient params inputs p (q.state.clients.length - 1) p.fuel detached with
    | outside _ | rejected _ | exhausted =>
      simp only [← show p = liveQueueParams params inputs (queueParams params inputs (noteState detached)) detached from rfl,
        ← show detached = ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩ from rfl, ran]
    | done mid | blocked mid =>
      rw [ran] at kept sound
      simp only [← show p = liveQueueParams params inputs (queueParams params inputs (noteState detached)) detached from rfl,
        ← show detached = ⟨⟨after, reindexed⟩, q.keys, q.clientKeys⟩ from rfl, ran, id_eq]
      split
      · rfl
      · exact congrArg (withNotices _) (externalEventsRekeyed_without_buffer_check _ _ (quietNotices
          (lossSweep params inputs q.state { mid with
            queue := purgeDeadClient (q.state.clients.length - 1) mid.queue }).1) _ _ _
          (lossSweep_wellFormed params inputs q.state
            { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue } sound.1)
          (groupsOK_of_groupsPreserved (lossSweep_groupsPreserved params inputs q.state
            { mid with queue := purgeDeadClient (q.state.clients.length - 1) mid.queue }) sound.2) kept)

theorem step_without_proved_checks {exe : Exe} (reached : exe.Reachable) (request : Request) :
    executableStep exe request = step exe request := by
  unfold executableStep
  have valid := reached.wellFormed
  have wf : Server.WellFormed exe.queue.state := valid.server
  have buf : Queue.BufferOK exe.queue.queue := valid.buffers
  have groups : Groups.GroupsOK exe.queue.state := reached.groupsOK
  cases request with
  | run client argv =>
    simp only [step]
    split
    · apply congrArg (commandReply exe client)
      unfold runArgv
      apply submitted_without_buffer_check
      · exact wf
      · exact groups
      · simpa only [Queue.BufferOK, Queue.submitArgv_buffers, clearOutput] using buf
    · rfl
  | text client text =>
    simp only [step]
    split
    · apply congrArg (commandReply exe client)
      unfold runText
      apply submitted_without_buffer_check
      · exact wf
      · exact groups
      · simpa only [Queue.BufferOK, Queue.submit_buffers, clearOutput] using buf
    · rfl
  | lockEvent event =>
    simp only [step]
    apply congrArg (commandReply exe none)
    unfold runLockEvent
    dsimp only
    cases ran : (lockEventResult (queueSizing exe.params exe.queue) exe.queue.state event).reply.status with
    | outside _ => rfl
    | ok | error =>
      simp only [ran, id_eq]
      apply finishRun_without_buffer_check
      · exact ⟨(lockEventResult _ _ _).reply.change.wellFormed wf,
          groupsOK_of_groupsPreserved (lockEventResult _ _ _).reply.change.groupsPreserved groups⟩
      · exact buf
  | alert input =>
    simp only [step]
    apply congrArg (commandReply exe none)
    unfold runAlertInput
    dsimp only
    split
    · rfl
    · next submitted ran =>
      apply submitted_without_buffer_check
      · have shape := Queue.submitInput_shape _ (clearOutput exe.queue none).toQState input submitted ran
        exact (Alerts.shape_wellFormed _).mp (shape.symm ▸ (Alerts.shape_wellFormed exe.queue.state).mpr wf)
      · exact groupsOK_of_groupsPreserved (alertsShape_groupsPreserved
          (Queue.submitInput_shape _ (clearOutput exe.queue none).toQState input submitted ran)) groups
      · simpa only [Queue.BufferOK, Queue.submitInput_buffers _ _ _ _ ran, clearOutput] using buf
  | submitEvents events =>
    simp only [step]
    apply congrArg (commandReply exe none)
    exact externalEvents_without_buffer_check _ _ (clearOutput exe.queue none) _ _ events wf groups buf
  | disconnect client =>
    simp only [step]
    split
    · exact congrArg (commandReply exe none) (disconnect_without_buffer_check _ _ _ client wf groups buf)
    · rfl
  | client name session utf8 peer =>
    simp only [step]
    cases added : addClient exe.full name session utf8 peer with
    | none => simp only [added]
    | some pair =>
      obtain ⟨full, index⟩ := pair
      simp only [added]
      let latest := (full.state.clients[index]?).elim exe.queue.queue.latestWindowClients
        (markLatest full.state exe.queue.queue.latestWindowClients)
      let nextQ : QueueState := { exe.queue with
        state := full.state, keys := full.keys
        queue := { exe.queue.queue with latestWindowClients := latest } }
      let event := Hooks.forClient (given exe.params full) full.state (bytes "client-created") index
      have mid : Server.WellFormed nextQ.state := (addClient_wellFormed valid added).server
      have nextGroups := groupsOK_of_groupsPreserved (addClient_groupsPreserved added) groups
      have same : runExternalEvents exe.params exe.inputs nextQ [event] id true =
          runExternalEvents exe.params exe.inputs nextQ [event] :=
        externalEvents_without_buffer_check _ _ (clearOutput nextQ none) _ _ [event] mid nextGroups buf
      rw [show runExternalEvents exe.params exe.inputs nextQ [event] id true = _ from same]
  | reset _ _ _ _ | account _ _ _ | caller _ _ _ | callerEnv _ _ | file _ _ | shell _ _ _ | notes _ |
    state | coverage | bad => rfl

theorem exe_fold_without_proved_checks {exe : Exe} (reached : exe.Reachable) (requests : List Request) :
    requests.foldl (fun exe req => (executableStep exe req).1) exe =
      requests.foldl (fun exe req => (step exe req).1) exe := by
  induction requests generalizing exe with
  | nil => rfl
  | cons req rest ih =>
    simp only [List.foldl_cons, step_without_proved_checks reached req]
    exact ih (exe_step_reachable reached req)

theorem exe_reachable_without_proved_checks (params : Params) (requests : List Request) :
    (requests.foldl (fun exe req => (executableStep exe req).1) (boot params)).Reachable := by
  have before : (boot params).Reachable := exe_reachable params []
  rw [exe_fold_without_proved_checks before]
  exact exe_reachable params requests

private def bufferReadRequest : Request :=
  .run none (["list-buffers", "-F", "#{buffer_name}"].map bytes)

theorem case_drainCommands_omit_proved :
    let exe := syncFixtureBoot
    let p := queueParams exe.params exe.inputs exe.full
    let submitted := Queue.submitArgv p (clearOutput exe.queue none).toQState none
      (["list-sessions", "-F", "#{session_name}"].map bytes)
    let q : QueueState := ⟨authorizeSubmission submitted exe.queue.queue.nextId, exe.queue.keys, exe.queue.clientKeys⟩
    drainCommands exe.params exe.inputs p p.fuel q (Queue.startScan q.state) true true =
      drainCommands exe.params exe.inputs p p.fuel q (Queue.startScan q.state) := by
  dsimp only
  apply drainCommands_omit_proved
  · rw [authorizeSubmission_state]
    exact syncFixtureBoot_reachable.wellFormed.server
  · rw [authorizeSubmission_state]
    exact syncFixtureBoot_reachable.groupsOK

private def collisionPrefix : Exe :=
  (groupCollisionTrace.take 4).foldl (fun exe req => (step exe req).1) syncFixtureBoot

private def collisionCommand : Request := groupCollisionTrace.getLastD .bad

private theorem collisionPrefix_rows :
    collisionPrefix = (groupCollisionTrace.take 4).foldl (fun exe req => (step exe req).1) syncFixtureRowsBoot := by
  unfold collisionPrefix
  rw [syncFixtureBoot_eq]

theorem case_executable_accepted_group_collision :
    let next := executableStep collisionPrefix collisionCommand
    (match next.2 with | .command result _ => result.status == .ok | _ => false) = true ∧
      Server.WellFormed next.1.full.state ∧ Groups.GroupsOK next.1.full.state ∧
      ¬ Groups.Synchronized next.1.full.state := by
  have before : collisionPrefix.Reachable :=
    exe_fold_reachable syncFixtureBoot_reachable (groupCollisionTrace.take 4)
  dsimp only
  rw [step_without_proved_checks before]
  have after := exe_step_reachable before collisionCommand
  refine ⟨?_, after.wellFormed.server, after.groupsOK, Groups.isSynchronized_false_not_synchronized ?_⟩ <;>
  · rw [collisionPrefix_rows]
    decide +kernel

theorem case_newGroupedSession_wf_groupsOK :
    let exe := collisionPrefix
    let argv := ["new-session", "-d", "-t", "g", "-s", "s3"].map bytes
    let parsed := prepare exe.full argv
    let cmd := parsed.toOption.getD default
    let inv : Invocation := { callerDirectory := some (bytes "/tmp"), callerHome := some (bytes "/tmp") }
    let g := givenForCommand exe.params exe.full inv cmd
    let raw := Sessions.newGroupedSession g exe.full.state inv cmd (bytes "g")
    parsed.isOk = true ∧ Server.WellFormed raw.state ∧ Groups.GroupsOK raw.state := by
  have before : collisionPrefix.Reachable :=
    exe_fold_reachable syncFixtureBoot_reachable (groupCollisionTrace.take 4)
  refine ⟨?_, newGroupedSession_wf_groupsOK _ _ _ _ before.wellFormed.server before.groupsOK⟩
  rw [collisionPrefix_rows]
  decide +kernel

private def dispositionAfterCollision : Exe :=
  (groupCollisionTrace ++ [
    Request.run none (["new-session", "-d", "-s", "victim"].map bytes),
    Request.client (bytes "/dev/pts/9") (some 3)]).foldl (fun exe req => (step exe req).1) syncFixtureBoot

private theorem dispositionAfterCollision_rows : dispositionAfterCollision = DesyncCase.exe := by
  have trace : groupCollisionTrace ++ [
      Request.run none (["new-session", "-d", "-s", "victim"].map bytes),
      Request.client (bytes "/dev/pts/9") (some 3)] = DesyncCase.trace := rfl
  unfold dispositionAfterCollision DesyncCase.exe
  rw [syncFixtureBoot_eq, trace]

theorem case_step_without_proved_checks :
    let request := Request.run none (["kill-window", "-t", "victim:0"].map bytes)
    executableStep dispositionAfterCollision request = step dispositionAfterCollision request := by
  have before : dispositionAfterCollision.Reachable := exe_fold_reachable syncFixtureBoot_reachable _
  exact step_without_proved_checks before _

theorem case_exe_fold_without_proved_checks :
    let requests := [Request.run none (["kill-window", "-t", "victim:0"].map bytes), bufferReadRequest]
    requests.foldl (fun exe req => (executableStep exe req).1) dispositionAfterCollision =
      requests.foldl (fun exe req => (step exe req).1) dispositionAfterCollision := by
  have before : dispositionAfterCollision.Reachable := exe_fold_reachable syncFixtureBoot_reachable _
  exact exe_fold_without_proved_checks before _

theorem case_disposition_check_after_desync :
    let exe := dispositionAfterCollision
    let argv := ["kill-window", "-t", "victim:0"].map bytes
    (match dispatchCandidate exe.params exe.full {} argv with
      | .step result => result.status == .ok &&
          (sessionById result.full.state 3).isNone &&
          !Groups.isSynchronized result.full.state
      | _ => false) = true ∧
    (let (next, reply) := executableStep exe (.run none argv)
      match reply with
      | .command result _ => result.status == .ok &&
          (sessionById next.full.state 3).isNone && !Groups.isSynchronized next.full.state
      | _ => false) = true := by
  rw [dispositionAfterCollision_rows]
  have key : ∀ (candidate : Outcome) (stepped : Exe × Reply), DesyncCase.ok candidate stepped →
      (match candidate with
        | .step result => result.status == .ok &&
            (sessionById result.full.state 3).isNone &&
            !Groups.isSynchronized result.full.state
        | _ => false) = true ∧
      (let (next, reply) := stepped
        match reply with
        | .command result _ => result.status == .ok &&
            (sessionById next.full.state 3).isNone && !Groups.isSynchronized next.full.state
        | _ => false) = true := by
    intro candidate stepped h
    obtain ⟨next, reply⟩ := stepped
    obtain ⟨first, second⟩ := h
    exact ⟨by cases candidate <;> exact first, by cases reply <;> exact second⟩
  exact key (dispatchCandidate DesyncCase.exe.params DesyncCase.exe.full {}
      (List.map bytes ["kill-window", "-t", "victim:0"] : List Parse.Bytes))
    (executableStep DesyncCase.exe (.run none (List.map bytes ["kill-window", "-t", "victim:0"] : List Parse.Bytes)))
    DesyncCase.checks

theorem case_disposition_rejection_fixture_not_wellFormed :
    ¬ Server.WellFormed DispositionRejectionCase.fixture.full.state := by
  intro wf
  have live : DispositionRejectionCase.fixture.full.state.sessions.isEmpty = false := by
    rw [DispositionRejectionCase.fixture_rows]
    decide +kernel
  obtain ⟨session, _, sessions⟩ := List.exists_cons_of_ne_nil (List.isEmpty_eq_false_iff.mp live)
  have bound : session.id < 0 := wf.sessionBound session (by rw [sessions]; simp)
  exact Nat.not_lt_zero _ bound

theorem case_checked_rejected_disposition :
    DispositionRejectionCase.checkedReply = .rejected .disposition ∧
      (match DispositionRejectionCase.checkedReply with
      | .rejected check => "rejected " ++ rejectionTag check
      | _ => "") = "rejected disposition" ∧
      (let (next, reply) := executableStep DispositionRejectionCase.fixture DispositionRejectionCase.request
        match reply with
        | .command result _ => result.status == .ok &&
            (next.full.state.sessions.map Session.id == [0]) &&
            (next.full.state.clients.map (fun c => (c.name, c.session)) == [(bytes "/dev/pts/9", some 0)])
        | _ => false) = true := by
  refine ⟨DispositionRejectionCase.checked, ?_, ?_⟩
  · simp only [DispositionRejectionCase.checked, rejectionTag]
    decide +kernel
  · rw [DispositionRejectionCase.fixture_rows]
    decide +kernel

end Tmuxspec.Server.Exec
