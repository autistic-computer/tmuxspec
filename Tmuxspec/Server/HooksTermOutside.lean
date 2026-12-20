import Tmuxspec.Server.HooksThm
import Tmuxspec.Server.HooksTermStartup

namespace Tmuxspec.Server.Queue

open Parse (bytes)

set_option maxHeartbeats 8000000

private def continues (step : Step) : Bool :=
  match step.status with
  | .ok | .error => true
  | .outside _ => false

def terminalDelegateFallback (st : State) : Step := { state := st, status := .error }

private def fillerData (staged : Bool) (data : QueueData) : QueueData :=
  if staged then { data with pendingHooks := some [] } else data

private def completeDelegate (staged : Bool) (st : State) (data : QueueData)
    (result : Option (Step × QueueData)) : Step × QueueData :=
  match result with
  | some (step, next) => if continues step then (step, next) else (terminalDelegateFallback st, fillerData staged data)
  | none => (terminalDelegateFallback st, fillerData staged data)

def termCompletion (p : Params) : Params :=
  { p with
    exec := fun st inv argv => some ((p.exec st inv argv).filter continues |>.getD (terminalDelegateFallback st))
    execQueued := p.execQueued.map fun exec st q prep inv =>
      some (completeDelegate true st q (exec st q prep inv))
    chooseJob := fun ids => ((p.chooseJob ids).filter (ids.contains ·)).orElse (fun _ => ids.head?) }

structure TermInputsWithOutside (StateOk : State → Prop) (p : Params) (tree : SourceTree) (hooks : List Bytes)
    (calls : Bytes → Bytes → Prop) : Prop where
  acyclic : NoHookCycle hooks calls
  sourceTreeEq : p.sourceTree = some tree
  treeGlobTotal : tree.classify.isSome = true ∨
    (tree.directories.all (·.all (· < 128)) && tree.files.all (fun f => f.1.all (· < 128))) = true
  stdinAvailable : (get tree.files (bytes "-")).isSome = true ∨ (p.file (bytes "-")).isSome = true
  safe : QueueSafe p
  delegateContinues : ∀ st, StateOk st → ∀ q prep inv step data,
    PendingHooksOk StateOk q → delegated p st q prep inv = some (step, data) →
    (step.status = .ok ∨ step.status = .error) →
    step.state.clients.length ≤ st.clients.length ∧
    data.capture = q.capture ∧ StateOk step.state ∧ PendingHooksOk StateOk data ∧
    splitWaitPane st prep step = none
  lifecycleStateOk : p.literalCaller = true → ∀ st, StateOk st → ∀ q prep inv step data,
    PendingHooksOk StateOk q → delegated p st q prep inv = some (step, data) →
    (step.status = .ok ∨ step.status = .error) → data.pendingHooks = none →
    ∀ inv0, ∀ cmd ∈ prep.command.parsed.toList,
      ∀ occ ∈ (Events.lifecycleEvents p.given st inv0 cmd step).getD [], StateOk occ.1
  fallbackLifecycle : p.literalCaller = true → p.execQueued = none →
    ∀ st, StateOk st → ∀ q prep inv, PendingHooksOk StateOk q →
      (∀ step data, delegated p st q prep inv = some (step, data) →
        ¬ (step.status = .ok ∨ step.status = .error)) →
      ∀ inv0, ∀ cmd ∈ prep.command.parsed.toList,
        ∀ occ ∈ (Events.lifecycleEvents p.given st inv0 cmd (terminalDelegateFallback st)).getD [], StateOk occ.1
  resolveTotal : ∀ st, StateOk st → ∀ ctx text kind flags,
    Find.resolve p.given.find (toFind p.given st) ctx text kind flags ≠ .fatal
  expandTotal : ∀ st q inv target locals text,
    (p.expand p.given st q inv target locals text).isSome = true
  cwdTotal : ∀ st client, (p.cwd st client).isSome = true
  shellTotal : ∀ cmd, (p.shellSignal cmd).isSome ≠ (p.shell cmd).isSome
  eventFilterTotal : ∀ f, p.eventFilter = some f →
    ∀ st q c locals tmpl, (f st q c locals tmpl).isSome = true
  hooksWellTyped : HooksWellTyped StateOk p hooks
  hookBodies : HookBodiesOk StateOk p hooks calls
  sourceBodies : SourceBodiesOk StateOk p hooks calls tree
  waitNoAfterHook : ∀ name,
    String.fromUTF8! ⟨name.toArray⟩ ∈ ["if-shell", "run-shell", "source-file", "wait-for"] →
    (p.metadata name).afterHook = false

theorem TermInputs.withOutside {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls) : TermInputsWithOutside StateOk p tree hooks calls := by
  refine ⟨inp.acyclic, inp.sourceTreeEq, inp.treeGlobTotal, inp.stdinAvailable, inp.safe, ?_, ?_, ?_,
    inp.resolveTotal, inp.expandTotal, inp.cwdTotal, inp.shellTotal, inp.eventFilterTotal,
    inp.hooksWellTyped, inp.hookBodies, inp.sourceBodies, inp.waitNoAfterHook⟩
  · intro st good q prep inv step data pending ran _
    obtain ⟨step', data', found, _, fields⟩ := inp.delegateTotal st good q prep inv pending
    rw [ran] at found
    cases found
    exact fields
  · intro literal st good q prep inv step data pending ran _ empty
    exact inp.lifecycleStateOk literal st good q prep inv step data pending ran empty

  · intro _ _ st good q prep inv pending declined
    obtain ⟨step, data, ran, continued, _⟩ := inp.delegateTotal st good q prep inv pending
    exact (declined step data ran continued).elim

private theorem continues_iff (step : Step) :
    continues step = true ↔ step.status = .ok ∨ step.status = .error := by
  cases status : step.status <;> simp [continues, status]

private theorem termCompletion_delegated (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (inv : Invocation) :
    delegated (termCompletion p) st q prep inv = some (completeDelegate p.execQueued.isSome st q (delegated p st q prep inv)) := by
  unfold delegated termCompletion
  cases p.execQueued with
  | none =>
    dsimp only [Option.map]
    cases p.exec st inv prep.command.argv with
    | none => rfl
    | some step => cases h : continues step <;> simp [h, completeDelegate, Option.filter, fillerData]
  | some exec => rfl

private theorem completedInputs {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputsWithOutside StateOk p tree hooks calls) :
    TermInputs StateOk (termCompletion p) tree hooks calls where
  acyclic := inp.acyclic
  sourceTreeEq := inp.sourceTreeEq
  treeGlobTotal := inp.treeGlobTotal
  stdinAvailable := inp.stdinAvailable
  safe := by
    intro exec eq st q prep inv step data ran
    change p.execQueued.map _ = some exec at eq
    cases existsExec : p.execQueued with
    | none => simp [existsExec] at eq
    | some orig =>
      simp only [existsExec, Option.map_some, Option.some.injEq] at eq
      subst exec
      have same : StructSame q (fillerData true q) := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      unfold completeDelegate at ran
      cases observed : orig st q prep inv with
      | none =>
        simp only [observed, Option.some.injEq, Prod.mk.injEq] at ran
        obtain ⟨_, rfl⟩ := ran
        exact ⟨same.toWorkStill, same.contexts, same.nextId, same.cfgFinished⟩
      | some out =>
        obtain ⟨prior, before⟩ := out
        cases good : continues prior <;>
          simp only [observed, good, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at ran
        · obtain ⟨_, rfl⟩ := ran
          exact ⟨same.toWorkStill, same.contexts, same.nextId, same.cfgFinished⟩
        · obtain ⟨rfl, rfl⟩ := ran
          exact inp.safe orig existsExec st q prep inv prior before observed
  delegateTotal := by
    intro st good q prep inv pending
    rw [termCompletion_delegated]
    have filler : PendingHooksOk StateOk (fillerData p.execQueued.isSome q) := by
      cases p.execQueued.isSome <;> simp [fillerData, PendingHooksOk] at *
      exact pending
    have capture : (fillerData p.execQueued.isSome q).capture = q.capture := by
      cases p.execQueued.isSome <;> rfl
    cases actual : delegated p st q prep inv with
    | none => exact ⟨_, _, rfl, Or.inr rfl, Nat.le_refl _, capture, good, filler, by simp [terminalDelegateFallback, splitWaitPane]⟩
    | some out =>
      obtain ⟨step, data⟩ := out
      cases status : continues step with
      | false =>
        exact ⟨terminalDelegateFallback st, fillerData p.execQueued.isSome q, by simp [completeDelegate, status],
          Or.inr rfl, Nat.le_refl _, capture, good, filler, by simp [terminalDelegateFallback, splitWaitPane]⟩
      | true =>
        have answered := (continues_iff step).mp status
        obtain ⟨clients, capture, state, hooks, noSplitWait⟩ := inp.delegateContinues st good q prep inv step data pending actual answered
        exact ⟨step, data, by simp [completeDelegate, status], answered, clients, capture, state, hooks, noSplitWait⟩
  lifecycleStateOk := by
    intro literal st good q prep inv step data pending ran empty inv0 cmd inCmd occ inOcc
    rw [termCompletion_delegated] at ran
    have fallback (state : step = terminalDelegateFallback st)
        (next : data = fillerData p.execQueued.isSome q)
        (failure : ∀ s d, delegated p st q prep inv = some (s, d) → ¬ (s.status = .ok ∨ s.status = .error)) :
        StateOk occ.1 := by
      subst step data
      cases exec : p.execQueued with
      | none => exact inp.fallbackLifecycle literal exec st good q prep inv pending failure inv0 cmd inCmd occ inOcc
      | some orig => simp [exec, fillerData] at empty
    cases actual : delegated p st q prep inv with
    | none =>
      simp [actual, completeDelegate] at ran
      exact fallback ran.1.symm ran.2.symm (fun _ _ contrary => by rw [actual] at contrary; cases contrary)
    | some out =>
      obtain ⟨step', data'⟩ := out
      cases status : continues step' with
      | false =>
        simp [actual, completeDelegate, status] at ran
        apply fallback ran.1.symm ran.2.symm
        intro s d eq ok
        rw [actual] at eq
        cases eq
        rw [(continues_iff step').mpr ok] at status
        cases status
      | true =>
        simp [actual, completeDelegate, status] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact inp.lifecycleStateOk literal st good q prep inv step' data' pending actual
          ((continues_iff step').mp status) empty inv0 cmd inCmd occ inOcc
  chooseJobTotal := by
    intro ids ne
    change ∃ id ∈ ids, ((p.chooseJob ids).filter (ids.contains ·)).orElse (fun _ => ids.head?) = some id
    cases decision : (p.chooseJob ids).filter (ids.contains ·) with
    | none =>
      cases ids with
      | nil => exact (ne rfl).elim
      | cons id rest => exact ⟨id, List.mem_cons_self .., rfl⟩
    | some id =>
      obtain ⟨_, has⟩ := Option.filter_eq_some_iff.mp decision
      exact ⟨id, by simpa using has, rfl⟩
  resolveTotal := inp.resolveTotal
  expandTotal := inp.expandTotal
  cwdTotal := inp.cwdTotal
  shellTotal := inp.shellTotal
  eventFilterTotal := inp.eventFilterTotal
  hooksWellTyped := inp.hooksWellTyped
  hookBodies := inp.hookBodies
  sourceBodies := inp.sourceBodies
  waitNoAfterHook := inp.waitNoAfterHook

private theorem successful_delegation (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (inv : Invocation) (step : Step) (data : QueueData)
    (ran : delegated p st q prep inv = some (step, data))
    (status : step.status = .ok ∨ step.status = .error) :
    delegated (termCompletion p) st q prep inv = some (step, data) := by
  rw [termCompletion_delegated, ran]
  simp [completeDelegate, (continues_iff step).mpr status]

private theorem successful_runDelegated (p : Params) (st : State) (q : QueueData)
    (key : Option Nat) (prep : Prepared) (inv : Invocation) (md : Metadata) (next : QState)
    (ran : runDelegated p st q key prep inv md = .ok next) :
    runDelegated (termCompletion p) st q key prep inv md = .ok next := by
  have sameInput : takeCommandDone (termCompletion p) q key = takeCommandDone p q key := by
    unfold takeCommandDone termCompletion
    dsimp only
    rw [Option.isSome_map]
  unfold runDelegated at ran ⊢
  rw [sameInput]
  dsimp only at ran ⊢
  cases result : delegated p st (takeCommandDone p q key).1 prep inv with
  | none => simp [result] at ran
  | some out =>
    obtain ⟨step, data⟩ := out
    simp only [result] at ran
    have status : step.status = .ok ∨ step.status = .error := by
      cases stat : step.status with
      | outside reason => simp [finishDelegated, stat, Bind.bind, Except.bind] at ran
      | ok => exact Or.inl rfl
      | error => exact Or.inr rfl
    rw [successful_delegation p st _ prep inv step data result status]
    exact ran

private theorem successful_fire (p : Params) (st : State) (q : QueueData) (key : Option Nat)
    (item : Item) (next : QState) (ran : fireItem p st q key item = .ok next) :
    fireItem (termCompletion p) st q key item = .ok next := by
  unfold fireItem at ran ⊢
  cases phase : item.phase <;> simp only [phase] at ran ⊢
  case waiting => exact ran
  case continued => exact ran
  case fresh =>
    cases body : item.body <;> simp only [body] at ran ⊢
    case callback cb => exact ran
    case command cmd =>
      by_cases dead : (item.client.isSome && (clientAt st item.client).isNone) = true
      · simpa only [dead, ↓reduceIte] using ran
      · simp only [dead] at ran ⊢
        unfold fireCommand at ran ⊢
        let data := guard p st (numbered q) item.client "begin" (contextAt (numbered q) item.context).control
        let md := p.metadata cmd.name
        change (prepare p st data item cmd md).bind _ = _ at ran ⊢
        cases prepared : prepare p st data item cmd md with
        | error e => simp [prepared, Except.bind] at ran
        | ok args =>
          obtain ⟨d, prep, inv, failed⟩ := args
          simp only [prepared, Except.bind] at ran ⊢
          cases picked : (if failed then .ok (.complete d .error) else plan p st d prep) with
          | error e => simp [picked] at ran
          | ok choice =>
            have same : plan (termCompletion p) st d prep = plan p st d prep := by rfl
            rw [same, picked]
            rw [picked] at ran
            cases choice with
            | complete d disp => exact ran
            | delegate => exact successful_runDelegated p st d key prep inv md next ran

private theorem successful_action (p : Params) (q : QueueData) (scan : Scan) (act : Action)
    (running : ∀ reason, act ≠ .outside reason) (ran : action p q scan = act) :
    action (termCompletion p) q scan = act := by
  unfold action at ran ⊢
  dsimp only at ran ⊢
  cases ready : scan.keys.dropWhile (fun key => !((items q key).head?.any (·.phase != .waiting))) with
  | cons key rest => simpa only [ready] using ran
  | nil =>
    simp only [ready] at ran ⊢
    by_cases progress : scan.progressed = true
    · simp only [progress] at ran ⊢
      exact ran
    · simp only [progress, ↓reduceIte] at ran ⊢
      by_cases empty : q.jobs.isEmpty = true
      · simp only [empty] at ran ⊢
        exact ran
      · simp only [empty, ↓reduceIte] at ran ⊢
        simp only [Bool.false_eq_true, ↓reduceIte] at ran ⊢
        cases chosen : p.chooseJob (q.jobs.map (·.id)) with
        | none =>
          simp [chosen] at ran
          exact (running _ ran.symm).elim
        | some id =>
          cases found : q.jobs.find? (·.id == id) with
          | none =>
            simp [chosen, found] at ran
            exact (running _ ran.symm).elim
          | some job =>
            have mem : id ∈ q.jobs.map (·.id) := by
              have equal : job.id = id := by simpa using List.find?_some found
              exact List.mem_map.mpr ⟨job, List.mem_of_find?_eq_some found, equal⟩
            simp [chosen, found] at ran
            simpa [termCompletion, Option.filter, chosen, mem, found] using ran

private theorem successful_advance (p : Params) (q next : QState) (scan nextScan : Scan)
    (ran : advance p q (action p q.queue scan) scan = .ok (next, nextScan)) :
    advance (termCompletion p) q (action (termCompletion p) q.queue scan) scan = .ok (next, nextScan) := by
  have same := successful_action p q.queue scan (action p q.queue scan)
    (fun reason eq => by rw [eq] at ran; cases ran) rfl
  rw [same]
  cases act : action p q.queue scan with
  | stop | outside _ | rescan =>
    simp only [act, advance] at ran ⊢
    exact ran
  | complete job =>
    simp only [act, advance] at ran ⊢
    have sameJob : completeJob (termCompletion p) q.state q.queue job = completeJob p q.state q.queue job := by rfl
    rw [sameJob]
    exact ran
  | fire key item rest =>
    simp only [act, advance] at ran ⊢
    cases fired : fireItem p q.state q.queue key item with
    | error e => simp [fired] at ran
    | ok after =>
      rw [fired] at ran
      rw [successful_fire p q.state q.queue key item after fired]
      exact ran

def TerminalQueues (post : QState → Prop) (result : Result) : Prop :=
  match result with
  | .exhausted => False
  | .outside _ => True
  | .done q => post q ∧ q.queue.jobs = [] ∧
      (∀ k ∈ (startScan q.state).keys, (items q.queue k).head?.all (·.phase == .waiting) = true) ∧
      ∀ entry ∈ q.queue.queues, entry.2 = []
  | .blocked q => post q ∧ q.queue.jobs = [] ∧
      (∀ k ∈ (startScan q.state).keys, (items q.queue k).head?.all (·.phase == .waiting) = true) ∧
      ∃ entry ∈ q.queue.queues, entry.2 ≠ []

structure RankedDrainInputs {State Result Rank : Type} (lt : Rank → Rank → Prop)
    (measure : State → Rank) (admits : State → Prop)
    (step : State → Except Result State) (terminal : Result → Prop) : Prop where
  continues : ∀ current next, admits current → step current = .ok next →
    admits next ∧ lt (measure next) (measure current)
  stops : ∀ current result, admits current → step current = .error result → terminal result

theorem ranked_drain_terminates {State Result Rank : Type} {lt : Rank → Rank → Prop}
    (wf : WellFounded lt) (measure : State → Rank) (admits : State → Prop)
    (step : State → Except Result State) (terminal : Result → Prop) (run : Nat → State → Result)
    (unroll : ∀ fuel current, run (fuel + 1) current =
      match step current with
      | .ok next => run fuel next
      | .error result => result)
    (inputs : RankedDrainInputs lt measure admits step terminal) (start : State) (valid : admits start) :
    ∃ fuel, terminal (run fuel start) := by
  have terminates (r : Rank) : ∀ current, measure current = r → admits current →
      ∃ fuel, terminal (run fuel current) := by
    induction r using wf.induction with
    | h r ih =>
      intro current measured admitted
      cases advanced : step current with
      | error result =>
        exact ⟨1, by rw [unroll, advanced]; exact inputs.stops current result admitted advanced⟩
      | ok next =>
        have following := inputs.continues current next admitted advanced
        obtain ⟨fuel, ran⟩ := ih _ (measured ▸ following.2) next rfl following.1
        exact ⟨fuel + 1, by rw [unroll, advanced]; exact ran⟩
  exact terminates _ start rfl valid

theorem stopped_terminal_queues (s : QState) (post : QState → Prop)
    (valid : post s) (jobs : s.queue.jobs = [])
    (idle : ∀ k ∈ (startScan s.state).keys, (items s.queue k).head?.all (·.phase == .waiting) = true) :
    TerminalQueues post (stopped s) := by
  unfold stopped
  split
  · rename_i nonempty
    obtain ⟨entry, member, pending⟩ := List.any_eq_true.mp nonempty
    exact ⟨valid, jobs, idle, entry, member, by cases list : entry.2 <;> simp_all⟩
  · rename_i empty
    refine ⟨valid, jobs, idle, fun entry member => ?_⟩
    cases pending : entry.2 with
    | nil => rfl
    | cons item rest =>
      exact False.elim (empty (List.any_eq_true.mpr ⟨entry, member, by simp [pending]⟩))

theorem action_stop_quiescent (p : Params) (s : QState) (scan : Scan)
    (validScan : ScanInv s scan) (hAct : action p s.queue scan = .stop) :
    s.queue.jobs = [] ∧
    ∀ k ∈ (startScan s.state).keys, (items s.queue k).head?.all (·.phase == .waiting) = true := by
  unfold action at hAct
  dsimp only at hAct
  let pred : Option Nat → Bool := fun k => !((items s.queue k).head?.any (·.phase != .waiting))
  obtain ⟨hSplit, hTake, hDropFalse⟩ := dropWhile_split pred scan.keys
  cases hDrop : scan.keys.dropWhile pred with
  | cons k ks =>
    change (match scan.keys.dropWhile pred with | _ => _) = _ at hAct
    rw [hDrop] at hAct
    dsimp only at hAct
    have hSome := ready_head_some (hDropFalse k ks hDrop)
    cases hHd : (items s.queue k).head? with
    | none => simp [hHd] at hSome
    | some it => simp [hHd] at hAct
  | nil =>
    change (match scan.keys.dropWhile pred with | _ => _) = _ at hAct
    rw [hDrop] at hAct
    dsimp only at hAct
    cases hPr : scan.progressed with
    | true => simp [hPr] at hAct
    | false =>
      simp only [hPr, Bool.false_eq_true, ↓reduceIte] at hAct
      cases hEmp : s.queue.jobs.isEmpty with
      | false =>
        simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hAct
        cases hJ : (p.chooseJob (s.queue.jobs.map (·.id))).bind (fun id => s.queue.jobs.find? (·.id == id)) <;> simp [hJ] at hAct
      | true =>
        have hJobsNil : s.queue.jobs = [] := by
          cases hJ : s.queue.jobs with
          | nil => rfl
          | cons _ _ => simp [hJ] at hEmp
        obtain ⟨pre, hKeys, hPre⟩ := validScan hPr
        refine ⟨hJobsNil, fun k hk => ?_⟩
        rw [hKeys] at hk
        rcases List.mem_append.mp hk with hInPre | hInScan
        · exact hPre k hInPre
        · rw [hDrop, List.append_nil] at hSplit
          rw [hSplit] at hInScan
          exact not_ready_to_waiting (hTake k hInScan)

private theorem terminal_of_rank {Rank : Type} {lt : Rank → Rank → Prop} (wf : WellFounded lt)
    (p : Params) (measure : QState → Scan → Rank) (Inv : QState → Scan → Prop) (Post : QState → Prop)
    (stop : ∀ s sc, Inv s sc → action p s.queue sc = .stop → TerminalQueues Post (stopped s))
    (step : ∀ s sc next sc', Inv s sc → advance p s (action p s.queue sc) sc = .ok (next, sc') →
      Inv next sc' ∧ lt (measure next sc') (measure s sc))
    (q : QState) (sc : Scan) (valid : Inv q sc) :
    ∃ fuel, TerminalQueues Post (drain p fuel q sc) := by
  let advanceScan := fun (input : QState × Scan) =>
    advance p input.1 (action p input.1.queue input.2) input.2
  apply ranked_drain_terminates wf (fun input : QState × Scan => measure input.1 input.2)
    (fun input => Inv input.1 input.2) advanceScan (TerminalQueues Post)
    (fun fuel input => drain p fuel input.1 input.2) ?_ _ (q, sc) valid
  · intro fuel input
    simp only [drain, advanceScan]
    cases advance p input.1 (action p input.1.queue input.2) input.2 with
    | error _ => rfl
    | ok pair => cases pair; rfl
  refine ⟨?_, ?_⟩
  · intro current next admitted advanced
    exact step current.1 current.2 next.1 next.2 admitted advanced
  · intro current out admitted advanced
    obtain ⟨s, scan⟩ := current
    change advance p s (action p s.queue scan) scan = .error out at advanced
    have tail : action p s.queue scan = .stop ∧ out = stopped s ∨ ∃ reason, out = .outside reason := by
      cases act : action p s.queue scan with
      | stop => exact Or.inl ⟨rfl, by simpa [act, advance] using advanced.symm⟩
      | outside reason => exact Or.inr ⟨reason, by simpa [act, advance] using advanced.symm⟩
      | rescan => simp [act, advance] at advanced
      | complete job =>
        cases completed : completeJob p s.state s.queue job with
        | ok _ => simp [act, advance, completed] at advanced
        | error reason => exact Or.inr ⟨reason, by simpa [act, advance, completed] using advanced.symm⟩
      | fire key item remaining =>
        cases fired : fireItem p s.state s.queue key item with
        | ok _ => simp [act, advance, fired] at advanced
        | error reason => exact Or.inr ⟨reason, by simpa [act, advance, fired] using advanced.symm⟩
    rcases tail with ⟨act, rfl⟩ | ⟨_, rfl⟩
    · exact stop s scan admitted act
    · trivial

structure TermQueueInput (StateOk : State → Prop) (p : Params) (hooks : List Bytes)
    (calls : Bytes → Bytes → Prop) (q : QState) (finished : Bool) : Prop where
  wf : if finished then q.queue.WellFormed else q.queue.StartupWellFormed
  cfg : q.queue.cfgFinished = finished
  bound : CtxBound q.queue
  state : StateOk q.state
  pending : PendingHooksOk StateOk q.queue
  openClients : ∀ cid, q.queue.openSources (some cid) > 0 → cid < q.state.clients.length
  openBound : ∀ k, q.queue.openSources k ≤ 50
  parseErrors : NoClientlessParseError q.queue
  commands : ∀ it ∈ q.queue.allItems, ∀ cmd, it.body = .command cmd →
    CmdInGraph p hooks calls (contextAt q.queue it.context) cmd
  jobs : ∀ job ∈ q.queue.jobs, JobOk p hooks calls q.queue job

def TermQueuePost (finished : Bool) (q : QState) : Prop :=
  q.queue.cfgFinished = finished ∧
    if finished then q.queue.WellFormed else q.queue.StartupWellFormed

theorem drain_terminates_with_outside {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputsWithOutside StateOk p tree hooks calls) (q : QState)
    (initial : TermQueueInput StateOk p hooks calls q true) :
    ∃ fuel, TerminalQueues (TermQueuePost true) (drain p fuel q (startScan q.state)) := by
  let total := termCompletion p
  have inputs : TermInputs StateOk total tree hooks calls := completedInputs inp
  obtain ⟨rank, rankBound, rankDecreases⟩ := acyclic_rank hooks calls inp.acyclic
  let maxClients := q.state.clients.length
  let measure := fun (s : QState) (sc : Scan) =>
    (queueElems (50 * (maxClients + 1)) (ctxRankOf hooks rank) s.queue, if sc.progressed then 1 else 0)
  let invariant := TermInv StateOk total hooks calls maxClients
  refine terminal_of_rank drainPairLt_wf p measure invariant _ ?_ ?_ q (startScan q.state)
    ⟨initial.wf, initial.cfg, initial.bound, initial.state, initial.pending, Nat.le_refl _,
      initial.openClients, initial.openBound, initial.parseErrors, initial.commands, initial.jobs, scanInv_startScan q⟩
  · intro s scan val stopped
    obtain ⟨wf, phase, jobs, idle⟩ :=
      action_stop_spec s scan val (successful_action p s.queue scan .stop (by intro _ eq; cases eq) stopped)
    exact stopped_terminal_queues s _ ⟨phase, wf⟩ jobs idle
  · intro s scan next nextScan val ran
    exact advance_step inputs rankBound rankDecreases s scan next nextScan val (successful_advance p s next scan nextScan ran)

theorem drain_startup_terminates_with_outside {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputsWithOutside StateOk p tree hooks calls) (q : QState)
    (initial : TermQueueInput StateOk p hooks calls q false) :
    ∃ fuel, TerminalQueues (TermQueuePost false) (drain p fuel q (startScan q.state)) := by
  let total := termCompletion p
  have inputs : TermInputs StateOk total tree hooks calls := completedInputs inp
  obtain ⟨rank, rankBound, rankDecreases⟩ := acyclic_rank hooks calls inp.acyclic
  let maxClients := q.state.clients.length
  let measure := fun (s : QState) (sc : Scan) =>
    startupDrainRank maxClients (ctxRankOf hooks rank) s sc s.queue.sourceDepthSurplus
  let invariant := fun (s : QState) scan =>
    TermInv StateOk total hooks calls maxClients s scan (surplus := s.queue.sourceDepthSurplus) (finished := false)
  refine terminal_of_rank (startupBudgetLt_wf drainPairLt_wf) p measure invariant _ ?_ ?_ q (startScan q.state)
    ⟨initial.wf, initial.cfg, initial.bound, initial.state, initial.pending, Nat.le_refl _,
      initial.openClients, initial.openBound, initial.parseErrors, initial.commands, initial.jobs, scanInv_startScan q⟩
  · intro s scan val stopped
    obtain ⟨wf, phase, jobs, idle⟩ :=
      action_stop_spec_phase s scan val (successful_action p s.queue scan .stop (by intro _ eq; cases eq) stopped)
    exact stopped_terminal_queues s _ ⟨phase, wf⟩ jobs idle
  · intro s scan next nextScan val ran
    obtain ⟨surplus, preserved, decreases⟩ := advance_step_startup inputs rankBound rankDecreases
      s scan next nextScan val (successful_advance p s next scan nextScan ran)
    have same := preserved.wf.sourceDepthSurplus_eq
    exact ⟨by unfold invariant; rw [same]; exact preserved, by simpa only [measure, same] using decreases⟩

theorem hooks_terminate_with_outside {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputsWithOutside StateOk p tree hooks calls) (q : QState)
    (initial : TermQueueInput StateOk p hooks calls q true) :
    ∃ fuel, TerminalQueues (TermQueuePost true) (drain p fuel q (startScan q.state)) :=
  drain_terminates_with_outside inp q initial

theorem hooks_startup_terminate_with_outside {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputsWithOutside StateOk p tree hooks calls) (q : QState)
    (initial : TermQueueInput StateOk p hooks calls q false) :
    ∃ fuel, TerminalQueues (TermQueuePost false) (drain p fuel q (startScan q.state)) :=
  drain_startup_terminates_with_outside inp q initial

end Tmuxspec.Server.Queue
