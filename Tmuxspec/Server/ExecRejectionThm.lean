import Tmuxspec.Server.ExecNetThm

namespace Tmuxspec.Server.Exec

theorem session_check_rejected_iff (st : State) (cmd : Parse.Cmd) (raw : Step) :
    let step := Sessions.commandBoundary st cmd raw
    Sessions.checkStep st cmd raw = .error .session ↔
      Sessions.boundaryFault step = false ∧ ¬ Server.WellFormed step.state := by
  unfold Sessions.checkStep
  dsimp only
  split
  · rename_i accepted
    constructor
    · intro acceptedEq; cases acceptedEq
    · rintro ⟨fault, invalid⟩
      simp [fault, @decide_eq_false _ (Sessions.decideState _) invalid] at accepted
  · rename_i refused
    simp only [eq_self, true_iff]
    have no := Bool.eq_false_iff.mpr refused
    rw [Bool.or_eq_false_iff] at no
    exact ⟨no.1, @of_decide_eq_false _ (Sessions.decideState _) no.2⟩

theorem grouped_session_check_rejected_iff (st : State) (raw : Step) :
    Sessions.checkGroupedStep st raw = .error .groupedSession ↔ Sessions.boundaryFault raw = true := by
  unfold Sessions.checkGroupedStep
  split <;> simp_all

theorem family_check_rejected_iff (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (step : Step) : checkFamily params full inv cmd step = .rejected .family ↔
    (step.status = .ok ∨ step.status = .error) ∧ ¬ Server.WellFormed step.state := by
  cases status : step.status <;> by_cases good : Server.WellFormed step.state <;>
    simp [checkFamily, status, familyOutside, good,
      @decide_eq_true_iff _ (Sessions.decideState step.state)]

theorem json_check_rejected_iff (full : Full) (step : Step) :
    runJson full step = .rejected .json ↔
      (step.status = .ok ∨ step.status = .error) ∧ ¬ Server.WellFormed step.state := by
  cases status : step.status <;> by_cases good : Server.WellFormed step.state <;>
    simp [runJson, status, familyOutside, good,
      @decide_eq_true_iff _ (Sessions.decideState step.state)]

theorem disposition_check_rejected_iff (full : Full) (step : Step) (check : Bool) :
    publishDisposition full step check = .rejected .disposition ↔ check = true ∧
      (step.status = .ok ∨ step.status = .error) ∧
        ¬ (Server.WellFormed step.state ∧ DispositionGroups full.state step.state) := by
  cases status : step.status <;> cases check <;>
    by_cases good : Server.WellFormed step.state ∧ DispositionGroups full.state step.state <;>
    simp [publishDisposition, status, familyOutside, good,
      @decide_eq_true_iff _ (decideDispositionPublication full.state step.state)]

theorem publication_check_rejected_iff (result : Result) :
    validate (.step result) = .rejected .publication ↔ ¬ Server.WellFormed result.full.state := by
  by_cases good : Server.WellFormed result.full.state <;>
    simp [validate, good, @decide_eq_true_iff _ (Sessions.decideState result.full.state)]

theorem buffer_store_check_rejected_iff (q : QueueState) (blocked : Bool) :
    checkQueueStores (if blocked then .blocked q else .done q) = .rejected .bufferStore ↔
      ¬ (q.queue.buffers.namesDistinct ∧ q.queue.buffers.liveOrdersDistinct) := by
  cases blocked <;> simp [checkQueueStores, ite_eq_right_iff]

def FamilyPublicationFault (cmd : Parse.Cmd) (tag : InvariantCheck) (step : Step) : Prop :=
  isFamilyReadOnly cmd = false ∧ tag = .family ∧
    (step.status = .ok ∨ step.status = .error) ∧ ¬ Server.WellFormed step.state

def FamilyInputFault (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (tag : InvariantCheck) : Prop :=
  let st := full.state
  let name := Sessions.entryName cmd
  let g := givenForCommand params full inv cmd
  familyRestriction inv cmd = none ∧
    match Sessions.groupCommand name g st inv cmd with
    | some raw =>
      if Sessions.boundaryFault raw then tag = .groupedSession
      else FamilyPublicationFault cmd tag (Sessions.atomicOutside st raw)
    | none =>
      match Sessions.command name with
      | some run =>
        let step := Sessions.commandBoundary st cmd (run g st inv cmd)
        if Sessions.boundaryFault step then FamilyPublicationFault cmd tag step
        else if @decide _ (Sessions.decideState step.state) then False else tag = .session
      | none =>
        match Panes.runWithGroups g st inv cmd with
        | some step => FamilyPublicationFault cmd tag step
        | none => False

private theorem checkedFamilyPublication_iff (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (tag : InvariantCheck) (step : Step) :
    (if isFamilyReadOnly cmd then
      match step.status with
      | .outside reason => familyOutside reason
      | .ok | .error => .step (familyResult full step)
    else checkFamily params full inv cmd step) = .rejected tag ↔
      FamilyPublicationFault cmd tag step := by
  cases readOnly : isFamilyReadOnly cmd <;> cases status : step.status <;>
    by_cases wf : Server.WellFormed step.state <;>
    simp [FamilyPublicationFault, readOnly, status, checkFamily, familyOutside, wf, eq_comm]

theorem runFamily_rejected_iff_input_fault (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (tag : InvariantCheck) :
    runFamily params full inv cmd = .rejected tag ↔ FamilyInputFault params full inv cmd tag := by
  let g := givenForCommand params full inv cmd
  let st := full.state
  let name := Sessions.entryName cmd
  cases restriction : familyRestriction inv cmd with
  | some reason =>
    simp [runFamily, FamilyInputFault, restriction, beyond, familyOutside]
  | none =>
    simp only [runFamily, FamilyInputFault, restriction, eq_self, ite_true, true_and,
      familyStepChecked, Sessions.runWithGroupsChecked]
    cases grouped : Sessions.groupCommand name g st inv cmd with
    | some raw =>
      simp only [Sessions.checkGroupedStep, Option.orElse_some]
      cases fault : Sessions.boundaryFault raw
      · simp only [Bool.false_eq_true, ite_false]
        exact checkedFamilyPublication_iff _ _ _ _ _ _
      · simp [eq_comm]
    | none =>
      cases session : Sessions.command name with
      | none =>
        cases pane : Panes.runWithGroups g st inv cmd with
        | none => simp [beyond, familyOutside]
        | some step =>
          simp only [Option.map_none, Option.orElse_none, Option.map_some]
          exact checkedFamilyPublication_iff _ _ _ _ _ _
      | some run =>
        simp only [Option.map_some, Option.orElse_some, Sessions.checkStep]
        let raw := Sessions.commandBoundary full.state cmd (run (givenForCommand params full inv cmd) full.state inv cmd)
        cases fault : Sessions.boundaryFault raw
        · cases valid : @decide _ (Sessions.decideState raw.state)
          · simp [eq_comm]
          · have wf := @of_decide_eq_true _ (Sessions.decideState raw.state) valid
            simp only [Bool.false_or, ite_true, Bool.false_eq_true,
              ite_false, iff_false]
            intro rejected
            exact (checkedFamilyPublication_iff _ _ _ _ _ _).mp rejected |>.2.2.2 wf
        · simp only [Bool.true_or, ite_true]
          exact checkedFamilyPublication_iff _ _ _ _ _ _

def ExecutableInputFault (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (tag : InvariantCheck) : Prop :=
  let name := Sessions.entryName cmd
  match coverageFor name with
  | none | some (.outside _) => False
  | some .modelled | some (.partly _) =>
    if Maintenance.handled name then False
    else if name == Parse.bytes "display-message" then False
    else if isOptions name then False
    else if isEnvironment name then False
    else if isBuffer name then False
    else if routesToClients params full inv cmd then False
    else if isKeys name then False
    else match windowDispositionStep params full inv cmd with
      | some _ => False
      | none => match checkedPaneStep params full inv cmd with
        | some _ => False
        | none => familyChecksProved cmd = false ∧ FamilyInputFault params full inv cmd tag

private theorem runFamily_unchecked_ne_rejected (params : Params) (full : Full) (inv : Invocation)
    (cmd : Parse.Cmd) (tag : InvariantCheck) :
    runFamily params full inv cmd false ≠ .rejected tag := by
  unfold runFamily
  split
  · exact beyond_ne_invariant _
  · simp only [Bool.false_eq_true, ite_false]
    cases ran : familyStep params full inv cmd false with
    | none => simp [ran, beyond, familyOutside]
    | some step =>
      simp only [ran, Option.map_some]
      cases readOnly : isFamilyReadOnly cmd <;> cases status : step.status <;>
        simp [publishFamily, familyOutside, readOnly, status]

theorem execute_executable_rejected_iff_input_fault (params : Params) (full : Full)
    (inv : Invocation) (cmd : Parse.Cmd) (tag : InvariantCheck) :
    execute params full inv cmd true true = .rejected tag ↔
      ExecutableInputFault params full inv cmd tag := by
  rw [execute_rejected_iff]
  cases row : coverageFor (Sessions.entryName cmd) with
  | none => simpa only [executeCommand, ExecutableInputFault, row] using
      (iff_false_intro (beyond_ne_invariant "missing coverage row" (rejection := tag)))
  | some cover =>
    cases cover with
    | outside reason => simpa only [executeCommand, ExecutableInputFault, row] using
        (iff_false_intro (beyond_ne_invariant reason.text (rejection := tag)))
    | modelled | partly _ =>
      simp only [executeCommand, ExecutableInputFault, row]
      split
      · exact iff_false_intro (runMaintenance_ne_invariant _ _ _ _)
      split
      · exact iff_false_intro (runDisplayMessage_ne_invariant _ _ _ _)
      split
      · exact iff_false_intro (runOptions_ne_invariant _ _ _ _)
      · split
        · exact iff_false_intro (runEnvironment_ne_invariant _ _ _ _)
        · split
          · exact iff_false_intro (runBuffer_ne_invariant _ _ _ _)
          · split
            · exact iff_false_intro (runClients_ne_invariant _ _ _ _)
            · split
              · exact iff_false_intro (runKeys_ne_invariant _ _ _ _)
              · cases disposition : windowDispositionStep params full inv cmd with
                | some raw =>
                  exact iff_false_intro (publishDisposition_ne_invariant full raw false (by simp))
                | none =>
                  cases pane : checkedPaneStep params full inv cmd with
                  | some raw => exact iff_false_intro (publishJson_ne_invariant _ raw)
                  | none =>
                    cases checked : familyChecksProved cmd
                    · simpa [checked] using (runFamily_rejected_iff_input_fault params full inv cmd tag)
                    · simpa [checked] using
                        (iff_false_intro (runFamily_unchecked_ne_rejected params full inv cmd tag))

def QueuedExecutableInputFault (params : Params) (st : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (inv : Invocation) (inputs : QueueInputs) (keys : Keys.Store)
    (tag : InvariantCheck) : Prop :=
  let full := queueFull st data keys
  let inv := callerInvocation inputs st inv
  let params := queuedCommandParams params st data prep inputs
  match prep.command.parsed with
  | some cmd => ExecutableInputFault params full inv (queuedPaneCommand cmd) tag
  | none =>
    match prepare full prep.command.argv with
    | .ok cmd => ExecutableInputFault params full inv cmd tag
    | .error _ => False

theorem queued_executable_rejected_iff_input_fault (params : Params) (st : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (inv : Invocation) (inputs : QueueInputs) (keys : Keys.Store)
    (tag : InvariantCheck) :
    queuedCommandWith id params st data prep inv inputs keys true true = .rejected tag ↔
      QueuedExecutableInputFault params st data prep inv inputs keys tag := by
  unfold queuedCommandWith QueuedExecutableInputFault
  dsimp only
  cases parsed : prep.command.parsed with
  | some cmd => exact execute_executable_rejected_iff_input_fault _ _ _ _ _
  | none =>
    cases argv : prepare (queueFull st data keys) prep.command.argv with
    | ok cmd =>
      simpa only [dispatchCandidate, argv, id_eq] using
        (execute_executable_rejected_iff_input_fault
          (queuedCommandParams params st data prep inputs) (queueFull st data keys)
          (callerInvocation inputs st inv) cmd tag)
    | error problem => simpa only [dispatchCandidate, argv, id_eq, iff_false] using
        (diagnose_ne_invariant (queueFull st data keys) problem (rejection := tag))

private theorem firingRejection_advances_outside (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) (act : Queue.Action) (scan : Queue.Scan)
    (check skip : Bool) (tag : InvariantCheck)
    (rejected : firingRejection params inputs (liveQueueParams params inputs p q check skip)
      q check skip act = some tag) :
    Queue.advance (liveQueueParams params inputs p q check skip) q.toQState act scan =
      .error (.outside tag.message) := by
  let live := liveQueueParams params inputs p q check skip
  change firingRejection params inputs live q check skip act = some tag at rejected
  change Queue.advance live q.toQState act scan = _
  cases act with
  | stop | rescan | outside _ | complete _ => cases rejected
  | fire key item rest =>
    cases phase : item.phase with
    | waiting | continued => simp [firingRejection, firingInvocation, phase] at rejected
    | fresh =>
      cases lost : (item.client.isSome && (Queue.clientAt q.state item.client).isNone)
      · cases body : item.body with
        | callback _ => simp [firingRejection, firingInvocation, phase, lost, body] at rejected
        | command cmd =>
          simp only [firingRejection, firingInvocation, phase, lost, body] at rejected
          unfold Queue.advance Queue.fireItem
          simp only [phase, body, lost, Bool.false_eq_true, ite_false, Queue.fireCommand]
          let numbered := { q.queue with number := q.queue.number + 1 }
          let guarded := Queue.guard live q.state numbered item.client "begin"
            (Queue.contextAt numbered item.context).control
          let metadata := live.metadata cmd.name
          cases prepEq : Queue.prepare live q.state guarded item cmd metadata with
          | error _ => simp [numbered, guarded, metadata, prepEq] at rejected
          | ok prepared =>
            obtain ⟨data, prep, inv, failed⟩ := prepared
            cases failed
            · cases planEq : Queue.plan live q.state data prep with
              | error _ => simp [numbered, guarded, metadata, prepEq, planEq] at rejected
              | ok plan =>
                cases plan with
                | complete _ _ => simp [numbered, guarded, metadata, prepEq, planEq] at rejected
                | delegate =>
                  let delegated := (Queue.takeCommandDone live data key).1
                  simp only [numbered, guarded, metadata] at prepEq
                  simp only [prepEq, planEq] at rejected
                  simp only [Except.bind, Bool.false_eq_true, ite_false, planEq, Queue.enact,
                    Queue.runDelegated]
                  change (match queuedCommandWith id params q.state delegated prep inv inputs q.keys check skip with
                    | .rejected x => some x
                    | .step _ | .outside _ => none) = some tag at rejected
                  cases ran : queuedCommandWith id params q.state delegated prep inv inputs q.keys check skip with
                  | outside _ | step _ => simp [ran] at rejected
                  | rejected found =>
                    have same : found = tag := by simpa only [ran, Option.some.injEq] using rejected
                    subst found
                    have delegate : Queue.delegated live q.state delegated prep inv =
                        some ({ state := q.state, status := .outside tag.message }, delegated) := by
                      change queueDelegateWithCheck check params inputs q.keys q.state delegated prep inv skip = _
                      simp only [queueDelegateWithCheck, ran]
                    rw [delegate]
                    rfl
            · simp [numbered, guarded, metadata, prepEq] at rejected
      · simp [firingRejection, firingInvocation, phase, lost] at rejected

private theorem advanceQueueCore_rejected_iff_firingRejection (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) (act : Queue.Action) (scan : Queue.Scan)
    (check skip : Bool) (tag : InvariantCheck) :
    advanceQueueCore params inputs p q act scan check skip = .error (.rejected tag) ↔
      firingRejection params inputs (liveQueueParams params inputs p q check skip) q check skip act = some tag := by
  constructor
  · intro rejected
    unfold advanceQueueCore at rejected
    dsimp only at rejected
    split at rejected
    · cases rejected
    · rename_i result _
      cases result <;> try cases rejected
      simp only [advancingFailure, Except.error.injEq] at rejected
      split at rejected
      · rename_i found selected
        exact (QueueResult.rejected.inj rejected) ▸ selected
      · cases rejected
  · intro rejected
    unfold advanceQueueCore
    simp only [firingRejection_advances_outside _ _ _ _ _ _ _ _ _ rejected,
      advancingFailure, rejected]

theorem advanceQueue_rejected_iff_firingRejection (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) (act : Queue.Action) (scan : Queue.Scan)
    (check skip : Bool) (tag : InvariantCheck) :
    advanceQueue params inputs p q act scan check skip = .error (.rejected tag) ↔
      let config := clientKeyParams params q act
      ∃ staged, stageClientKeys config inputs (liveQueueParams config inputs p q) q act = .ok staged ∧
        firingRejection config inputs (liveQueueParams config inputs p staged check skip)
          staged check skip act = some tag := by
  let config := clientKeyParams params q act
  let live := liveQueueParams config inputs p q
  unfold advanceQueue
  cases ran : stageClientKeys config inputs live q act with
  | error _ => simp [config, live, ran, Except.mapError, Bind.bind, Except.bind]
  | ok staged =>
    simpa [config, live, ran, Except.mapError, Bind.bind, Except.bind] using
      advanceQueueCore_rejected_iff_firingRejection config inputs p staged act scan check skip tag

private theorem firingRejection_executable_iff_input_fault (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) (act : Queue.Action)
    (tag : InvariantCheck) :
    firingRejection params inputs (liveQueueParams params inputs p q true true) q true true act = some tag ↔
      ∃ data prep inv,
        firingInvocation (liveQueueParams params inputs p q true true) q act = some (data, prep, inv) ∧
        QueuedExecutableInputFault params q.state data prep inv inputs q.keys tag := by
  unfold firingRejection
  generalize picked : firingInvocation (liveQueueParams params inputs p q true true) q act = selected
  clear picked
  cases selected with
  | none => simp
  | some selected =>
    obtain ⟨data, prep, inv⟩ := selected
    simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq, and_assoc]
    have selectedFault :
        (∃ d p i, data = d ∧ prep = p ∧ inv = i ∧
          QueuedExecutableInputFault params q.state d p i inputs q.keys tag) ↔
          QueuedExecutableInputFault params q.state data prep inv inputs q.keys tag := by
      constructor
      · rintro ⟨_, _, _, rfl, rfl, rfl, fault⟩
        exact fault
      · intro fault
        exact ⟨_, _, _, rfl, rfl, rfl, fault⟩
    rw [selectedFault, ← queued_executable_rejected_iff_input_fault]
    cases ran : queuedCommandWith id params q.state data prep inv inputs q.keys true true <;> simp

theorem advanceQueue_executable_rejected_iff_input_fault (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) (act : Queue.Action) (scan : Queue.Scan)
    (tag : InvariantCheck) :
    advanceQueue params inputs p q act scan true true = .error (.rejected tag) ↔
      let config := clientKeyParams params q act
      ∃ staged, stageClientKeys config inputs (liveQueueParams config inputs p q) q act = .ok staged ∧
        ∃ data prep inv,
          firingInvocation (liveQueueParams config inputs p staged true true) staged act =
            some (data, prep, inv) ∧
          QueuedExecutableInputFault config staged.state data prep inv inputs staged.keys tag := by
  rw [advanceQueue_rejected_iff_firingRejection]
  simp only [firingRejection_executable_iff_input_fault]

private theorem sessionFamily_without_check {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {command : Sessions.Executor}
    (before : FullInvariant full) (chosen : Sessions.command (Sessions.entryName cmd) = some command)
    (safe : ¬ Groups.GroupedInputException (givenForCommand params full inv cmd) full.state inv cmd) :
    runFamily params full inv cmd = runFamily params full inv cmd false := by
  let g := givenForCommand params full inv cmd
  have sound := session_runWithGroups_sound (g := g) (inv := inv) (cmd := cmd)
    before.1.server before.2.1 before.2.2 safe
  obtain ⟨step, ran⟩ : ∃ step, runSessionUnchecked g full.state inv cmd = some step := by
    unfold runSessionUnchecked
    cases grouped : Sessions.groupCommand (Sessions.entryName cmd) g full.state inv cmd <;>
      simp [chosen]
  have raw : familyStep params full inv cmd false = some step := by
    simp [familyStep, g, ran]
  have checked : familyStepChecked params full inv cmd = some (.ok step) := by
    simp [familyStepChecked, g, sound.2.1, ran]
  exact (family_without_net before.1 (by simp [checked, raw]) fun result chosen =>
    (Option.some.inj (raw.symm.trans chosen)) ▸ (sound.2.2 step ran).1).1

theorem runFamily_swapWindow_without_check {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (before : FullInvariant full) (name : Sessions.entryName cmd = Parse.bytes "swap-window") :
    runFamily params full inv cmd = runFamily params full inv cmd false := by
  apply sessionFamily_without_check before (command := Sessions.swapWindow)
  · rw [name]
    simp [Sessions.command, bytes_beq]
  · simp [Groups.GroupedInputException, name, bytes_eq_iff]

theorem runFamily_linkWindow_without_check {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (before : FullInvariant full) (name : Sessions.entryName cmd = Parse.bytes "link-window")
    (safe : ¬ Groups.RelocationInputException (givenForCommand params full inv cmd) full.state inv cmd false) :
    runFamily params full inv cmd = runFamily params full inv cmd false := by
  apply sessionFamily_without_check before (command := Sessions.linkWindow)
  · rw [name]
    simp [Sessions.command, bytes_beq]
  · simp [Groups.GroupedInputException, name, bytes_eq_iff, safe]

theorem runFamily_swapWindow_ne_family {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (before : FullInvariant full) (name : Sessions.entryName cmd = Parse.bytes "swap-window") :
    runFamily params full inv cmd ≠ .rejected .family := by
  rw [runFamily_swapWindow_without_check before name]
  exact runFamily_unchecked_ne_rejected params full inv cmd .family

theorem runFamily_linkWindow_ne_family {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (before : FullInvariant full) (name : Sessions.entryName cmd = Parse.bytes "link-window")
    (safe : ¬ Groups.RelocationInputException (givenForCommand params full inv cmd) full.state inv cmd false) :
    runFamily params full inv cmd ≠ .rejected .family := by
  rw [runFamily_linkWindow_without_check before name safe]
  exact runFamily_unchecked_ne_rejected params full inv cmd .family

private theorem groupedLinkWindow_wellFormed_of_explicit_source (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) (wf : Server.WellFormed st) (groups : Groups.GroupsOK st)
    (explicit : Sessions.has cmd 's' = true) :
    Server.WellFormed (Sessions.relocateGroupedWindow g st inv cmd false).state := by
  have atomic {step : Step} (live : Server.WellFormed step.state) :
      Server.WellFormed (Sessions.atomicOutside st step).state := by
    unfold Sessions.atomicOutside
    split <;> first | exact live | exact wf
  have finishAtomic {path : Sessions.CommandM Step}
      (steps : Sessions.Outcomes path (fun step => Server.WellFormed (Sessions.atomicOutside st step).state)
        (fun step => Server.WellFormed (Sessions.atomicOutside st step).state)) :
      Server.WellFormed (Sessions.atomicOutside st (Sessions.finish path)).state := by
    cases path <;> exact steps
  unfold Sessions.relocateGroupedWindow
  refine (Sessions.recalculateSizes_effect g _ ?_).2
  apply finishAtomic
  refine ((Sessions.resolve_outcomes g st inv (Sessions.flag cmd 's') .window).mono
    (fun _ h => h) (fun _ h => atomic (Groups.ordinary_live (Groups.live_nil wf groups) h).1.close)).bind
    fun source _ => ?_
  simp only [Bool.false_and, Bool.false_eq_true, ite_false]
  refine ((Groups.groupRelocationPlan_live g st inv cmd source false (Groups.live_nil wf groups)).mono
    (fun _ h => h) (fun _ h => ?_)).bind fun (state, _, _) valid => ?_
  · rcases h with live | ⟨_, _, rfl⟩
    · exact atomic live.1.close
    · exact wf
  · simp only [explicit, ite_true]
    exact atomic valid.1.close

theorem runFamily_linkWindow_without_check_of_explicit_source {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (before : FullInvariant full) (name : Sessions.entryName cmd = Parse.bytes "link-window")
    (explicit : Sessions.has cmd 's' = true) :
    runFamily params full inv cmd = runFamily params full inv cmd false := by
  let st := full.state
  let g := givenForCommand params full inv cmd
  have command : Sessions.command (Sessions.entryName cmd) = some Sessions.linkWindow := by
    rw [name]
    simp [Sessions.command, bytes_beq]
  have finish {step : Step} (ran : familyStep params full inv cmd false = some step)
      (checked : familyStepChecked params full inv cmd = some (.ok step)) (sound : Server.WellFormed step.state) :
      runFamily params full inv cmd = runFamily params full inv cmd false :=
    (family_without_net before.1 (by simp [ran, checked]) fun _ picked =>
      Option.some.inj (ran.symm.trans picked) ▸ sound).1
  cases grouped : st.sessions.any (·.group.isSome) with
  | false =>
    have raw : Sessions.groupCommand (Sessions.entryName cmd) g st inv cmd = none := by
      simp [Sessions.groupCommand, name, grouped, bytes_beq]
    have noCollision : Sessions.implicitRelocationCollision g st inv cmd false = false := by
      simp [Sessions.implicitRelocationCollision, explicit, Pure.pure, Except.pure, Except.toOption]
    let step := Sessions.linkWindow g st inv cmd
    have valid : Sessions.Preserved st cmd step :=
      Sessions.relocation_implicit_preserved g st inv cmd false before.1.server rfl noCollision
    have accepts : Sessions.checkStep st cmd step = .ok step := by
      unfold Sessions.checkStep
      rw [valid.2]
      simp [valid.1]
    have selected : runSessionUnchecked g st inv cmd = some step := by
      simp only [runSessionUnchecked, raw, command, Option.map_some]
      exact congrArg some valid.2
    have selectedChecked : Sessions.runWithGroupsChecked g st inv cmd = some (.ok step) := by
      simp only [Sessions.runWithGroupsChecked, raw, command, Option.map_some]
      exact congrArg some accepts
    exact finish (by simp [familyStep, g, st, selected])
      (by simp [familyStepChecked, g, st, selectedChecked]) valid.1
  | true =>
    let raw := Sessions.relocateGroupedWindow g st inv cmd false
    have selected : Sessions.groupCommand (Sessions.entryName cmd) g st inv cmd = some raw := by
      simp [Sessions.groupCommand, name, grouped, raw, bytes_beq]
    have valid : Server.WellFormed raw.state :=
      groupedLinkWindow_wellFormed_of_explicit_source g st inv cmd before.1.server before.2.1 explicit
    have quiet := Groups.boundaryFault_of_wellFormed valid
    have result : Server.WellFormed (Sessions.atomicOutside st raw).state := by
      unfold Sessions.atomicOutside
      split <;> first | exact valid | exact before.1.server
    exact finish (by simp [familyStep, runSessionUnchecked, selected, g, st])
      (by simp [familyStepChecked, Sessions.runWithGroupsChecked, Sessions.checkGroupedStep,
        selected, quiet, g, st]) result

private theorem runFamily_ne_publication (params : Params) (full : Full) (inv : Invocation) (cmd : Parse.Cmd) :
    runFamily params full inv cmd ≠ .rejected .publication := by
  intro rejected
  have hit := (runFamily_rejected_iff_input_fault params full inv cmd .publication).mp rejected
  unfold FamilyInputFault at hit
  dsimp only at hit
  obtain ⟨_, fault⟩ := hit
  split at fault
  · split at fault <;> simp [FamilyPublicationFault] at fault
  · split at fault
    · split at fault
      · simp [FamilyPublicationFault] at fault
      · split at fault <;> simp at fault
    · split at fault <;> simp [FamilyPublicationFault] at fault

theorem dispatch_ne_rejected_publication {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    (before : FullInvariant full) : dispatch params full inv argv ≠ .rejected .publication := by
  rw [dispatch_eq_candidate before.1]
  unfold dispatchCandidate
  split
  · exact diagnose_ne_invariant _ _
  · rename_i cmd _
    exact execute_ne_invariant (fun _ ran _ =>
      windowDispositionStep_preserves ⟨before.1.server, before.2.1, before.2.2⟩ ran)
      (fun _ ran _ => (checkedPaneStep_wellFormed before.1.server before.2.1 ran).1)
      (runFamily_ne_publication params full inv cmd)

end Tmuxspec.Server.Exec
