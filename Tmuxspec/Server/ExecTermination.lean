import Tmuxspec.Server.ExecThm
import Tmuxspec.Server.HooksTermOutside

namespace Tmuxspec.Server.Exec

open Parse (bytes)

set_option maxHeartbeats 8000000

abbrev keyStoreAfterWithCheck (check : Bool) (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (q : QueueState) (action : Queue.Action) : Keys.Store :=
  keyStoreAfter params inputs p q action check

abbrev liveQueueParamsWithCheck (check : Bool) (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) : Queue.Params :=
  liveQueueParams params inputs p q check

abbrev advanceQueueWithCheck (check : Bool) (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (q : QueueState) (action : Queue.Action) (scan : Queue.Scan)
    (omitProved : Bool := false) :
    Except QueueResult (QueueState × Queue.Scan) :=
  advanceQueue params inputs p q action scan check omitProved

abbrev drainCommandsWithCheck (check : Bool) (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan) (omitProved : Bool := false) : QueueResult :=
  drainCommands params inputs p fuel q scan check omitProved

theorem drainCommandsWithCheck_true (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (fuel : Nat) (q : QueueState) (scan : Queue.Scan) (omitProved : Bool := false) :
    drainCommandsWithCheck true params inputs p fuel q scan omitProved =
      drainCommands params inputs p fuel q scan true omitProved :=
  rfl

def liveDrainRank (finished : Bool) (maxClients : Nat) (rank : Queue.Context → Nat) (q : QueueState)
    (scan : Queue.Scan) : Nat × Nat × (List Queue.ElemKey × Nat) :=
  if finished then
    (0, 0, Queue.queueElems (50 * (maxClients + 1)) rank q.queue, if scan.progressed then 1 else 0)
  else
    Queue.startupDrainRank maxClients rank q.toQState scan q.queue.sourceDepthSurplus

def LiveDrainLt := Queue.StartupBudgetLt Queue.DrainPairLt

def QueueResult.Terminal (valid : Queue.QState → Prop) : QueueResult → Prop
  | .done q => Queue.TerminalQueues valid (.done q.toQState)
  | .blocked q => Queue.TerminalQueues valid (.blocked q.toQState)
  | .outside _ => True
  | .rejected _ => True
  | .exhausted => False

theorem QueueResult.terminal_iff (valid : Queue.QState → Prop) (result : QueueResult) :
    result.Terminal valid ↔
      (∃ q, result = .done q ∧ Queue.TerminalQueues valid (.done q.toQState)) ∨
      (∃ q, result = .blocked q ∧ Queue.TerminalQueues valid (.blocked q.toQState)) ∨
      (∃ reason, result = .outside reason) ∨ (∃ tag, result = .rejected tag) := by
  cases result <;> simp [QueueResult.Terminal]

private theorem terminalWithKeys (valid : Queue.QState → Prop) (out : Queue.Result) (keys : Keys.Store)
    (clientKeys : ClientKeyQueue) (terminal : Queue.TerminalQueues valid out) :
    (queueResultWithKeys keys out clientKeys).Terminal valid := by
  cases out <;> exact terminal

structure LiveDrainDomain (check omitProved : Bool) (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (finished : Bool) (maxClients : Nat) (rank : Queue.Context → Nat)
    (admits : QueueState → Queue.Scan → Prop) : Prop where
  state : ∀ q scan, admits q scan → Server.WellFormed q.state
  queue : ∀ q scan, admits q scan → Queue.TermQueuePost finished q.toQState
  scan : ∀ q scan, admits q scan → Queue.ScanInv q.toQState scan
  continuing : ∀ q scan next scan', admits q scan →
    advanceQueueWithCheck check params inputs p q (Queue.action p q.queue scan) scan omitProved =
      .ok (next, scan') →
    admits next scan' ∧ LiveDrainLt (liveDrainRank finished maxClients rank next scan')
      (liveDrainRank finished maxClients rank q scan)

theorem drainCommandsWithCheck_terminates (check omitProved : Bool) (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (finished : Bool) (maxClients : Nat) (rank : Queue.Context → Nat)
    (admits : QueueState → Queue.Scan → Prop)
    (domain : LiveDrainDomain check omitProved params inputs p finished maxClients rank admits)
    (q : QueueState) (scan : Queue.Scan) (initial : admits q scan) :
    ∃ fuel, (drainCommandsWithCheck check params inputs p fuel q scan omitProved).Terminal
      (fun q => Server.WellFormed q.state ∧ Queue.TermQueuePost finished q) := by
  have wf : WellFounded LiveDrainLt := Queue.startupBudgetLt_wf Queue.drainPairLt_wf
  let advanceScan := fun (input : QueueState × Queue.Scan) =>
    advanceQueueWithCheck check params inputs p input.1 (Queue.action p input.1.queue input.2) input.2 omitProved
  apply Queue.ranked_drain_terminates wf (fun state : QueueState × Queue.Scan =>
      liveDrainRank finished maxClients rank state.1 state.2)
    (fun state => admits state.1 state.2) advanceScan
    (QueueResult.Terminal (fun q => Server.WellFormed q.state ∧ Queue.TermQueuePost finished q))
    (fun fuel state => drainCommandsWithCheck check params inputs p fuel state.1 state.2 omitProved)
    ?_ _ (q, scan) initial
  · intro fuel input
    simp only [drainCommandsWithCheck, drainCommands, advanceScan, advanceQueueWithCheck]
    cases advanceQueue params inputs p input.1 (Queue.action p input.1.queue input.2) input.2 check omitProved with
    | error _ => rfl
    | ok pair => cases pair; rfl
  refine ⟨?_, ?_⟩
  · intro current next admitted advanced
    exact domain.continuing current.1 current.2 next.1 next.2 admitted advanced
  · intro current result admitted step
    obtain ⟨s, sc⟩ := current
    change advanceQueueWithCheck check params inputs p s (Queue.action p s.queue sc) sc omitProved =
      .error result at step
    have stop : Queue.action p s.queue sc = .stop ∧
        result = queueResultWithKeys s.keys (Queue.stopped s.toQState) s.clientKeys ∨
        (∃ reason, result = .outside reason) ∨ ∃ tag, result = .rejected tag := by
      unfold advanceQueueWithCheck advanceQueue at step
      cases act : Queue.action p s.queue sc with
      | stop => exact Or.inl ⟨rfl, by
          simpa [act, stageClientKeys, clientKeyParams, advanceQueueCore, Queue.advance,
            Except.mapError, Bind.bind, Except.bind] using step.symm⟩
      | rescan => simp [act, stageClientKeys, clientKeyParams, advanceQueueCore, Queue.advance,
          Except.mapError, Bind.bind, Except.bind] at step
      | outside reason => exact Or.inr (Or.inl
          ⟨reason, by simpa [act, stageClientKeys, clientKeyParams, advanceQueueCore, Queue.advance,
            Except.mapError, Bind.bind, Except.bind, advancingFailure, firingRejection, firingInvocation]
            using step.symm⟩)
      | complete job =>
        have hc : clientKeyParams params s (.complete job) = params := by
          unfold clientKeyParams; split <;> rfl
        cases staged : stageClientKeys params inputs (liveQueueParams params inputs p s) s (.complete job) with
        | error reason =>
          exact Or.inr (Or.inl ⟨reason, by
            simpa only [act, hc, staged, Except.mapError, Bind.bind, Except.bind, Except.error.injEq]
              using step.symm⟩)
        | ok ready =>
          cases ran : Queue.completeJob (liveQueueParams params inputs p ready check omitProved)
              ready.state ready.queue job with
          | error reason => exact Or.inr (Or.inl ⟨reason, by
              simpa [act, hc, staged, advanceQueueCore, Queue.advance, ran,
                Except.mapError, Bind.bind, Except.bind, advancingFailure, firingRejection, firingInvocation]
                using step.symm⟩)
          | ok next => simp [act, hc, staged, advanceQueueCore, Queue.advance, ran,
              Except.mapError, Bind.bind, Except.bind] at step
      | fire key item rest =>
        let action := Queue.Action.fire key item rest
        let config := clientKeyParams params s action
        let live := liveQueueParams config inputs p s
        cases staged : stageClientKeys config inputs live s action with
        | error reason =>
          exact Or.inr (Or.inl ⟨reason, by
            simpa only [act, action, config, live, staged, Except.mapError, Bind.bind, Except.bind,
              Except.error.injEq] using step.symm⟩)
        | ok ready =>
          simp only [act, action, config, live, staged, Except.mapError, Bind.bind, Except.bind,
            advanceQueueCore, Queue.advance] at step
          cases ran : Queue.fireItem (liveQueueParams config inputs p ready check omitProved)
              ready.state ready.queue key item with
          | error reason =>
            simp only [config, action, ran, advancingFailure, Except.error.injEq] at step
            split at step
            · exact Or.inr (Or.inr ⟨_, step.symm⟩)
            · exact Or.inr (Or.inl ⟨reason, step.symm⟩)
          | ok next => simp [config, action, ran] at step
    rcases stop with ⟨stopped, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · obtain ⟨jobs, idle⟩ := Queue.action_stop_quiescent p s.toQState sc (domain.scan s sc admitted) stopped
      exact terminalWithKeys _ _ _ _ (Queue.stopped_terminal_queues s.toQState _
        ⟨domain.state s sc admitted, domain.queue s sc admitted⟩ jobs idle)
    · trivial
    · trivial

theorem drainCommands_terminates_with_outside (omitProved : Bool) (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (finished : Bool) (maxClients : Nat) (rank : Queue.Context → Nat)
    (admits : QueueState → Queue.Scan → Prop)
    (domain : LiveDrainDomain true omitProved params inputs p finished maxClients rank admits)
    (q : QueueState) (scan : Queue.Scan) (initial : admits q scan) :
    ∃ fuel, (drainCommands params inputs p fuel q scan true omitProved).Terminal
      (fun q => Server.WellFormed q.state ∧ Queue.TermQueuePost finished q) := by
  exact drainCommandsWithCheck_terminates true omitProved params inputs p finished maxClients rank
    admits domain q scan initial

inductive LiveSourceReach (check : Bool) (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (initial : QueueState) : QueueState → Queue.Scan → Prop
  | start : LiveSourceReach check params inputs p initial initial (Queue.startScan initial.state)
  | next {q scan next nextScan} :
      LiveSourceReach check params inputs p initial q scan →
      advanceQueueWithCheck check params inputs p q (Queue.action p q.queue scan) scan = .ok (next, nextScan) →
      LiveSourceReach check params inputs p initial next nextScan

def mixedPreparedPlan (p : Queue.Params) (st : State) (data : Queue.QueueData)
    (prep : Queue.Prepared) (failed : Bool) : Except Bytes Queue.Plan :=
  if failed then .ok (.complete data .error) else Queue.plan p st data prep

structure MixedCommandObservations (live reference : Queue.Params) (st : State)
    (key : Option Nat) (data : Queue.QueueData) (prep : Queue.Prepared)
    (inv : Invocation) (metadata : Queue.Metadata) (failed : Bool) : Prop where
  plan : mixedPreparedPlan live st data prep failed = mixedPreparedPlan reference st data prep failed
  hooks : ∀ out disposition, mixedPreparedPlan live st data prep failed = .ok (.complete out disposition) →
    Queue.applyHooks live st out prep metadata disposition =
      Queue.applyHooks reference st out prep metadata disposition
  delegate : mixedPreparedPlan live st data prep failed = .ok .delegate →
    let input := Queue.takeCommandDone live data key
    ∀ step updated, (step.status = .ok ∨ step.status = .error) →
      Queue.delegated live st input.1 prep inv = some (step, updated) →
      Queue.delegated reference st input.1 prep inv = some (step, updated) ∧
      let out := input.2.elim updated (fun item => Queue.setItems updated key (Queue.items updated key ++ [item]))
      Queue.finishDelegated live st out key prep metadata step =
        Queue.finishDelegated reference st out key prep metadata step

structure MixedStepObservations (live reference : Queue.Params) (q : Queue.QState)
    (scan : Queue.Scan) : Prop where
  clock : live.time = reference.time
  literal : live.literalCaller = reference.literalCaller
  queued : live.execQueued.isSome = reference.execQueued.isSome
  metadata : live.metadata = reference.metadata
  action : Queue.action live q.queue scan = Queue.action reference q.queue scan
  localReplies : ∀ item rest, Queue.action live q.queue scan = .fire none item rest →
    (Queue.contextAt q.queue item.context).globalHook = false
  prepare : ∀ item cmd metadata,
    Queue.prepare live q.state (Queue.begun live q item) item cmd metadata =
      Queue.prepare reference q.state (Queue.begun live q item) item cmd metadata
  command : ∀ key item rest cmd data prep inv failed,
    Queue.action live q.queue scan = .fire key item rest →
    item.body = .command cmd →
    Queue.prepare live q.state (Queue.begun live q item) item cmd (live.metadata cmd.name) =
      .ok (data, prep, inv, failed) →
    MixedCommandObservations live reference q.state key data prep inv (live.metadata cmd.name) failed
  source : ∀ job, Queue.action live q.queue scan = .complete job →
    ∃ batch, job.work = .source batch ∧
      match batch.files with
      | [] => True
      | path :: _ =>
        let picked := { q.queue with jobs := q.queue.jobs.filter (·.id != job.id) }
        ∀ out, Queue.completeSourceFile live q.state job.prepared picked batch path = .ok out →
          Queue.completeSourceFile reference q.state job.prepared picked batch path = .ok out

private theorem MixedStepObservations.fire_matches {live reference : Queue.Params} {q : Queue.QState}
    {scan : Queue.Scan} (obs : MixedStepObservations live reference q scan)
    (key : Option Nat) (item : Queue.Item) (rest : List (Option Nat)) (next : Queue.QState)
    (selected : Queue.action live q.queue scan = .fire key item rest)
    (ran : Queue.fireItem live q.state q.queue key item = .ok next) :
    Queue.fireItem reference q.state q.queue key item = .ok next := by
  have guard (st : State) (data : Queue.QueueData) (client : Option Nat) (kind : String)
      (control : Bool) : Queue.guard live st data client kind control =
        Queue.guard reference st data client kind control := by
    simp only [Queue.guard, obs.clock]
  have begins : Queue.begun live q item = Queue.begun reference q item := by
    simp only [Queue.begun, guard]
  cases phase : item.phase with
  | continued | waiting => simpa only [Queue.fireItem, phase] using ran
  | fresh =>
    cases body : item.body with
    | callback cb =>
      have same (data : Queue.QueueData) : Queue.runCallback live q.state data item cb =
          Queue.runCallback reference q.state data item cb := by
        cases cb <;> simp only [Queue.runCallback, guard]
      simpa only [Queue.fireItem, phase, body, same] using ran
    | command cmd =>
      simp only [Queue.fireItem, phase, body] at ran ⊢
      by_cases lost : (item.client.isSome && (Queue.clientAt q.state item.client).isNone) = true
      · simpa only [lost, ite_true] using ran
      simp only [lost, ite_false, Queue.fireCommand] at ran ⊢
      change (Queue.prepare live q.state (Queue.begun live q item) item cmd
        (live.metadata cmd.name)).bind _ = _ at ran
      change (Queue.prepare reference q.state (Queue.begun reference q item) item cmd
        (reference.metadata cmd.name)).bind _ = _
      rw [← begins, ← obs.metadata, ← obs.prepare]
      cases prepared : Queue.prepare live q.state (Queue.begun live q item) item cmd (live.metadata cmd.name) with
      | error _ => simp [prepared, Except.bind] at ran
      | ok frame =>
        obtain ⟨data, prep, inv, failed⟩ := frame
        have facts := obs.command key item rest cmd data prep inv failed selected body prepared
        simp only [prepared, Except.bind] at ran ⊢
        change (mixedPreparedPlan live q.state data prep failed).bind _ = _ at ran
        change (mixedPreparedPlan reference q.state data prep failed).bind _ = _
        rw [← facts.plan]
        cases chosen : mixedPreparedPlan live q.state data prep failed with
        | error _ => simp [chosen, Except.bind] at ran
        | ok plan =>
          cases plan with
          | complete out disposition =>
            simp only [chosen, Except.bind, Queue.enact, Queue.finish, facts.hooks out disposition chosen,
              guard] at ran ⊢
            exact ran
          | delegate =>
            have took : Queue.takeCommandDone live data key = Queue.takeCommandDone reference data key := by
              simp only [Queue.takeCommandDone, obs.literal, obs.queued]
            simp only [chosen, Except.bind, Queue.enact, Queue.runDelegated] at ran ⊢
            rw [← took]
            let input := Queue.takeCommandDone live data key
            cases exec : Queue.delegated live q.state input.1 prep inv with
            | none =>
              simp only [input] at exec
              simp [exec] at ran
            | some result =>
              obtain ⟨step, updated⟩ := result
              have executed : Queue.delegated live q.state (Queue.takeCommandDone live data key).1 prep inv =
                  some (step, updated) := exec
              simp only [executed] at ran
              have status : step.status = .ok ∨ step.status = .error := by
                cases checked : step.status with
                | ok | error => simp
                | outside reason =>
                  simp [Queue.finishDelegated, checked, Bind.bind, Except.bind] at ran
              obtain ⟨same, finish⟩ := facts.delegate chosen step updated status exec
              rw [show Queue.delegated reference q.state (Queue.takeCommandDone live data key).1 prep inv =
                some (step, updated) from same]
              dsimp only at finish ran ⊢
              rwa [finish] at ran

private theorem mixedAdvance_agrees (check : Bool) (params : Params) (inputs : QueueInputs)
    (p reference : Queue.Params) (q next : QueueState) (scan nextScan : Queue.Scan)
    (startup : q.queue.cfgFinished = false)
    (observed : MixedStepObservations (liveQueueParamsWithCheck check params inputs p q)
      reference q.toQState scan)
    (ran : advanceQueueWithCheck check params inputs p q (Queue.action p q.queue scan) scan =
      .ok (next, nextScan)) :
    Queue.advance reference q.toQState (Queue.action reference q.queue scan) scan =
      .ok (next.toQState, nextScan) := by
  let live := liveQueueParamsWithCheck check params inputs p q
  let act := Queue.action live q.queue scan
  have literal : live.literalCaller = reference.literalCaller := observed.literal
  have scheduled : Queue.action p q.queue scan = act := rfl
  have referenceAction : Queue.action reference q.queue scan = act := observed.action.symm
  have steps (result : Queue.QState × Queue.Scan)
      (stepped : Queue.advance live q.toQState act scan = .ok result) :
      Queue.advance reference q.toQState act scan = .ok result := by
    cases h : act with
    | stop | rescan | outside _ =>
      rw [h] at stepped
      exact stepped
    | fire key item rest =>
      rw [h] at stepped
      simp only [Queue.advance] at stepped ⊢
      cases fired : Queue.fireItem live q.state q.queue key item with
      | error _ => simp [fired] at stepped
      | ok after =>
        rw [observed.fire_matches key item rest after h fired]
        simpa only [fired] using stepped
    | complete job =>
      obtain ⟨batch, work, read⟩ := observed.source job h
      rw [h] at stepped
      simp only [Queue.advance] at stepped ⊢
      have completed (after : Queue.QueueData) (done : Queue.completeJob live q.state q.queue job = .ok after) :
          Queue.completeJob reference q.state q.queue job = .ok after := by
        cases files : batch.files with
        | nil => simpa [Queue.completeJob, work, files, Queue.sourceCompleted, literal] using done
        | cons path rest =>
          let picked := { q.queue with jobs := q.queue.jobs.filter (·.id != job.id) }
          unfold Queue.completeJob at done ⊢
          simp only [work, files] at done ⊢
          change (Queue.completeSourceFile live q.state job.prepared picked batch path).bind _ = _ at done
          change (Queue.completeSourceFile reference q.state job.prepared picked batch path).bind _ = _
          cases contents : Queue.completeSourceFile live q.state job.prepared picked batch path with
          | error reason => simp [contents, Except.bind] at done
          | ok loaded =>
            simp only [files] at read
            have same := read loaded contents
            rw [same]
            simpa only [contents, Except.bind, Queue.sourceCompleted, literal] using done
      cases done : Queue.completeJob live q.state q.queue job with
      | error _ => simp [done] at stepped
      | ok after =>
        rw [completed after done]
        simpa only [done] using stepped
  have routing (data : Queue.QueueData) : routeQueueReplies q.queue data act = data := by
    cases h : act with
    | fire key item rest =>
      cases key with
      | none => simp [routeQueueReplies, routesGlobalReply, startup]
      | some _ => rfl
    | complete _ => simp [routeQueueReplies, startup]
    | _ => rfl
  rw [referenceAction]
  rw [scheduled] at ran
  simp only [advanceQueueWithCheck, advanceQueue_startup _ _ _ _ _ _ _ _ startup, advanceQueueCore] at ran
  change (match Queue.advance live q.toQState act scan with
    | .ok (after, sc) => Except.ok (⟨{ after with queue := routeQueueReplies q.queue after.queue act },
        keyStoreAfterWithCheck check params inputs live q act, q.clientKeys⟩, sc)
    | .error result => Except.error (advancingFailure params inputs live q act check false result)) =
      Except.ok (next, nextScan) at ran
  cases core : Queue.advance live q.toQState act scan with
  | error _ => simp [core] at ran
  | ok pair =>
    obtain ⟨⟨st, data⟩, sc⟩ := pair
    simp only [core, routing, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    exact steps _ core

theorem drainCommands_mixed_startup_terminates (check : Bool) (params : Params)
    (inputs : QueueInputs) (p reference : Queue.Params) (q : QueueState)
    {tree : Queue.SourceTree} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (model : Queue.TermInputs Server.WellFormed reference tree hooks calls)
    (initial : Queue.TermQueueInput Server.WellFormed reference hooks calls q.toQState false)
    (observed : ∀ current scan, LiveSourceReach check params inputs p q current scan →
      MixedStepObservations (liveQueueParamsWithCheck check params inputs p current)
        reference current.toQState scan) :
    ∃ fuel,
      let result := drainCommandsWithCheck check params inputs p fuel q (Queue.startScan q.state)
      let post := fun s : Queue.QState => Server.WellFormed s.state ∧ Queue.TermQueuePost false s
      (∃ final, result = .done final ∧ Queue.TerminalQueues post (.done final.toQState)) ∨
      (∃ final, result = .blocked final ∧ Queue.TerminalQueues post (.blocked final.toQState)) ∨
      (∃ reason, result = .outside reason) ∨ (∃ tag, result = .rejected tag) := by
  obtain ⟨rank, bound, decreases⟩ := Queue.acyclic_rank hooks calls model.acyclic
  let clients := q.state.clients.length
  let admits := fun current scan => LiveSourceReach check params inputs p q current scan ∧
    Queue.TermInv Server.WellFormed reference hooks calls clients current.toQState scan
      current.queue.sourceDepthSurplus false
  have domain : LiveDrainDomain check false params inputs p false clients (Queue.ctxRankOf hooks rank) admits := by
    refine ⟨fun _ _ h => h.2.stateOk, fun _ _ h => ⟨h.2.cfg, h.2.wf⟩, fun _ _ h => h.2.scanInv, ?_⟩
    intro current scan next nextScan admitted ran
    have advanced := mixedAdvance_agrees check params inputs p reference current next scan nextScan
      admitted.2.cfg (observed current scan admitted.1) ran
    obtain ⟨surplus, nextInv, lower⟩ := Queue.advance_step_startup model bound decreases
      current.toQState scan next.toQState nextScan admitted.2 advanced
    have same := nextInv.wf.sourceDepthSurplus_eq
    exact ⟨⟨.next admitted.1 ran, by rw [same]; exact nextInv⟩, by
      simpa only [LiveDrainLt, liveDrainRank, Bool.false_eq_true, ite_false, same] using lower⟩
  have start : admits q (Queue.startScan q.state) :=
    ⟨.start, ⟨initial.wf, initial.cfg, initial.bound, initial.state, initial.pending, Nat.le_refl _,
      initial.openClients, initial.openBound, initial.parseErrors, initial.commands, initial.jobs,
      Queue.scanInv_startScan q.toQState⟩⟩
  obtain ⟨fuel, terminal⟩ := drainCommandsWithCheck_terminates check false params inputs p false clients
    (Queue.ctxRankOf hooks rank) admits domain q _ start
  exact ⟨fuel, (QueueResult.terminal_iff _ _).mp terminal⟩

def QueueResult.StartupSourceTerminal (st : State) : QueueResult → Prop
  | .done q => Queue.StartupSourceTerminal st (.done q.toQState)
  | .blocked q => Queue.StartupSourceTerminal st (.blocked q.toQState)
  | .outside _ => True
  | .rejected _ => True
  | .exhausted => False

private theorem startupSourceAdvance (check : Bool) (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (initial q after : QueueState) (scan nextScan : Queue.Scan)
    (metadata : p.metadata = queueMetadata)
    (same : q.state = initial.state) (valid : Queue.StartupSourceQueue q.queue)
    (noErrorHook : ∀ target, Queue.hookOption initial.state target (bytes "command-error") = none)
    (reads : Queue.SourceReadBodies (liveQueueParamsWithCheck check params inputs p q) q.state
      q.queue scan Queue.StartupSourceBody)
    (ran : advanceQueueWithCheck check params inputs p q (Queue.action p q.queue scan) scan =
      .ok (after, nextScan)) :
    after.state = initial.state ∧ Queue.StartupSourceQueue after.queue ∧
      Queue.SourceStartupLt
        (Queue.sourceStartupRank (Queue.startScan initial.state).keys after.toQState nextScan)
        (Queue.sourceStartupRank (Queue.startScan initial.state).keys q.toQState scan) := by
  let live := liveQueueParamsWithCheck check params inputs p q
  have quiet (cmd : Queue.Command) (name : Queue.cmdNameStr cmd = "source-file") :
      (live.metadata cmd.name).afterHook = false := by
    change (p.metadata cmd.name).afterHook = false
    rw [metadata]
    have named : String.fromUTF8! ⟨cmd.name.toArray⟩ = "source-file" := name
    unfold queueMetadata
    split <;> simp [Queue.pinnedMetadata, named]
  change advanceQueueWithCheck check params inputs p q (Queue.action p q.queue scan) scan = _ at ran
  simp only [advanceQueueWithCheck, advanceQueue_startup _ _ _ _ _ _ _ _ valid.cfg, advanceQueueCore] at ran
  cases raw : Queue.advance live q.toQState (Queue.action p q.queue scan) scan with
  | error result => simp [live, raw] at ran
  | ok pair =>
    obtain ⟨rawNext, rawScan⟩ := pair
    simp only [live, raw, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    have core : Queue.advance live q.toQState (Queue.action live q.queue scan) scan =
        .ok (rawNext, rawScan) := raw
    obtain ⟨stateKept, sourceKept, decreases⟩ :=
      Queue.startupSource_advance valid quiet (same.symm ▸ noErrorHook) reads core
    have routed := routeQueueReplies_structSame q.queue rawNext.queue (Queue.action p q.queue scan)
    refine ⟨stateKept.trans same,
      ⟨routed.cfgFinished.trans sourceKept.cfg, routed.eventWaiters.trans sourceKept.noWaiters, ?_, ?_⟩, ?_⟩
    · simpa only [Queue.QueueData.allItems, routed.queues] using sourceKept.bodies
    · simpa only [routed.jobs] using sourceKept.jobs
    · simpa only [Queue.sourceStartupRank, Queue.startupDepthBudget, Queue.startupSourceWork,
        Queue.QueueData.allItems, same, routed.depth, routed.jobs, routed.queues] using decreases

private theorem startupSourceAdvance_terminal (check : Bool) (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (initial q : QueueState) (scan : Queue.Scan) (out : QueueResult)
    (same : q.state = initial.state) (valid : Queue.StartupSourceQueue q.queue)
    (ran : advanceQueueWithCheck check params inputs p q (Queue.action p q.queue scan) scan = .error out) :
    out.StartupSourceTerminal initial.state := by
  simp only [advanceQueueWithCheck, advanceQueue_startup _ _ _ _ _ _ _ _ valid.cfg, advanceQueueCore] at ran
  cases act : Queue.action p q.queue scan with
  | stop =>
    simp only [act, Queue.advance, advancingFailure_stopped, Except.error.injEq] at ran
    rw [← ran, ← same]
    have stopped := Queue.startupSource_action_stop valid act (st := q.state)
    change Queue.StartupSourceTerminal q.state (Queue.stopped q.toQState) at stopped
    cases h : Queue.stopped q.toQState <;> simp only [h] at stopped <;> exact stopped
  | outside reason =>
    simp only [act, Queue.advance, advancingFailure, firingRejection, firingInvocation,
      Option.bind_none, Except.error.injEq] at ran
    rw [← ran]
    trivial
  | rescan => simp [act, Queue.advance] at ran
  | complete job =>
    cases h : Queue.completeJob (liveQueueParamsWithCheck check params inputs p q) q.state q.queue job <;>
      simp [act, Queue.advance, h, advancingFailure, firingRejection, firingInvocation] at ran
    rw [← ran]
    trivial
  | fire key item rest =>
    cases h : Queue.fireItem (liveQueueParamsWithCheck check params inputs p q) q.state q.queue key item <;>
      simp only [act, Queue.advance, h, advancingFailure, Except.error.injEq,
        reduceCtorEq] at ran
    rw [← ran]
    split <;> trivial

theorem drainCommands_startup_sources_terminate_with_outside (check : Bool) (params : Params)
    (inputs : QueueInputs) (initial : QueueState)
    (sourceOnly : Queue.StartupSourceQueue initial.queue)
    (noErrorHook : ∀ target, Queue.hookOption initial.state target (bytes "command-error") = none)
    (reads : let p := queueParams params inputs (noteState initial)
      ∀ q scan, LiveSourceReach check params inputs p initial q scan →
        Queue.SourceReadBodies (liveQueueParamsWithCheck check params inputs p q)
          q.state q.queue scan Queue.StartupSourceBody) :
    let p := queueParams params inputs (noteState initial)
    ∃ fuel, (drainCommandsWithCheck check params inputs p fuel initial
      (Queue.startScan initial.state)).StartupSourceTerminal initial.state := by
  let p := queueParams params inputs (noteState initial)
  let reachable := LiveSourceReach check params inputs p initial
  let next := fun x : QueueState × Queue.Scan =>
    advanceQueueWithCheck check params inputs p x.1 (Queue.action p x.1.queue x.2) x.2
  let measure := fun x : QueueState × Queue.Scan =>
    Queue.sourceStartupRank (Queue.startScan initial.state).keys x.1.toQState x.2
  have continuing (q : QueueState) (scan : Queue.Scan) (after : QueueState) (nextScan : Queue.Scan)
      (reach : reachable q scan) (same : q.state = initial.state)
      (valid : Queue.StartupSourceQueue q.queue)
      (ran : next (q, scan) = .ok (after, nextScan)) :
      after.state = initial.state ∧ Queue.StartupSourceQueue after.queue ∧
        Queue.SourceStartupLt (measure (after, nextScan)) (measure (q, scan)) := by
    exact startupSourceAdvance check params inputs p initial q after scan nextScan rfl same valid
      noErrorHook (reads q scan reach) ran
  have preserved (q : QueueState) (scan : Queue.Scan) (reach : reachable q scan) :
      q.state = initial.state ∧ Queue.StartupSourceQueue q.queue := by
    induction reach with
    | start => exact ⟨rfl, sourceOnly⟩
    | next reached stepped ih =>
      obtain ⟨same, valid, _⟩ := continuing _ _ _ _ reached ih.1 ih.2 stepped
      exact ⟨same, valid⟩
  change ∃ fuel, (drainCommandsWithCheck check params inputs p fuel initial _).StartupSourceTerminal initial.state
  apply Queue.ranked_drain_terminates Queue.sourceStartupLt_wf measure
    (fun x => reachable x.1 x.2) next (QueueResult.StartupSourceTerminal initial.state)
    (fun fuel x => drainCommandsWithCheck check params inputs p fuel x.1 x.2) ?_ _
    (initial, Queue.startScan initial.state) .start
  · intro fuel current
    simp only [drainCommandsWithCheck, drainCommands, next, advanceQueueWithCheck]
    cases advanceQueue params inputs p current.1 (Queue.action p current.1.queue current.2) current.2 check with
    | error _ => rfl
    | ok pair => cases pair; rfl
  refine ⟨?_, ?_⟩
  · intro current after reach ran
    have shape := preserved _ _ reach
    exact ⟨.next reach ran, (continuing _ _ _ _ reach shape.1 shape.2 ran).2.2⟩
  · intro current out reach ran
    obtain ⟨q, scan⟩ := current
    have shape := preserved q scan reach
    exact startupSourceAdvance_terminal check params inputs p initial q scan out shape.1 shape.2 ran

end Tmuxspec.Server.Exec
