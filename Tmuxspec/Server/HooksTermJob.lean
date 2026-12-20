import Tmuxspec.Server.HooksTermHooks2

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem scanInv_startScan (s : QState) : ScanInv s (startScan s.state) :=
  fun _ => ⟨[], rfl, fun _ h => by cases h⟩

theorem reply_pendingHooks (d : QueueData) (c : Option Nat) (r : Except (Option Bytes) Bytes) :
    (reply d c r).pendingHooks = d.pendingHooks := by
  unfold reply
  split
  · rfl
  · cases c with
    | none => rfl
    | some id => dsimp only; split <;> rfl

theorem controlLine_pendingHooks (d : QueueData) (c : Option Nat) (line : Bytes) :
    (controlLine d c line).pendingHooks = d.pendingHooks := by
  unfold controlLine emit
  cases c with
  | none => rfl
  | some id => dsimp only; split <;> rfl

theorem error_pendingHooks (st : State) (d : QueueData) (c : Option Nat) (cmd : Option Command) (msg : Bytes) :
    (error st d c cmd msg).pendingHooks = d.pendingHooks := by
  unfold error
  cases c with
  | none => dsimp only; split <;> exact reply_pendingHooks ..
  | some id =>
    cases clientAt st (some id) with
    | none => dsimp only; split <;> exact reply_pendingHooks ..
    | some cl => dsimp only; split <;> exact reply_pendingHooks ..

theorem prepare_pendingHooks {p : Params} {st : State} {q q1 : QueueData} {item : Item}
    {cmd : Command} {md : Metadata} {prep : Prepared} {inv : Invocation} {failed : Bool}
    (ran : prepare p st q item cmd md = .ok (q1, prep, inv, failed)) :
    q1.pendingHooks = q.pendingHooks := by
  unfold prepare at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    rw [← ran.1]; exact error_pendingHooks ..
  · cases hT1 : targetFor p (toFind p.given st) (invocationFor p st q item)
        (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client, (invocationFor p st q item).current⟩ (md.targetClient.bind cmd.flag))
        cmd md.source with
    | error _ => simp [hT1, Bind.bind, Except.bind] at ran
    | ok res1 =>
      obtain ⟨_, msg1, _⟩ := res1
      simp only [hT1, Bind.bind, Except.bind] at ran
      have hP1 : (msg1.elim q (error st q (invocationFor p st q item).client (some cmd))).pendingHooks = q.pendingHooks := by
        cases msg1 with
        | none => rfl
        | some m => exact error_pendingHooks ..
      split at ran
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        rw [← ran.1]; exact hP1
      · cases hT2 : targetFor p (toFind p.given st) (invocationFor p st q item)
            (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client, (invocationFor p st q item).current⟩ (md.targetClient.bind cmd.flag))
            cmd md.target with
        | error _ => simp [hT2] at ran
        | ok res2 =>
          obtain ⟨_, msg2, _⟩ := res2
          simp only [hT2, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
          rw [← ran.1]
          cases msg2 with
          | none => exact hP1
          | some m => exact (error_pendingHooks ..).trans hP1

theorem recordStep_pendingHooks (q : QueueData) (before : State) (prep : Prepared) (step : Step) :
    (recordStep q before prep step).pendingHooks = q.pendingHooks := by
  unfold recordStep
  dsimp only
  have hW : (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state))).pendingHooks = q.pendingHooks := by
    unfold writeCurrent; cases step.current <;> rfl
  have hF : ∀ (ls : List Bytes) (d : QueueData),
      (ls.foldl (fun q line => print before q prep.client line) d).pendingHooks = d.pendingHooks := by
    intro ls
    induction ls with
    | nil => intro d; rfl
    | cons _ tl ih => intro d; simp only [List.foldl_cons, ih, print_pendingHooks]
  have hErr : ∀ (d : QueueData),
      (if step.status == .error && step.error.isNone then reply d prep.client (.error none) else d).pendingHooks = d.pendingHooks := by
    intro d; split
    · exact reply_pendingHooks ..
    · rfl
  have hFin : ∀ (d : QueueData),
      (step.error.elim d (error before d prep.client (some prep.command))).pendingHooks = d.pendingHooks := by
    intro d; cases step.error with
    | none => rfl
    | some _ => exact error_pendingHooks ..
  exact (hFin _).trans ((hErr _).trans ((hF _ _).trans hW))

theorem shellOutput_pendingHooks (p : Params) (st : State) (q : QueueData) (job : Job)
    (command : Bytes) (result : JobResult) :
    (shellOutput p st q job command result).pendingHooks = q.pendingHooks := by
  unfold shellOutput
  dsimp only
  let resPair : Nat × List Bytes := match result with
    | .exited code lines => (code, if code == 0 then lines else lines ++ [bytes "'" ++ command ++ bytes s!"' returned {code}"])
    | .signaled signal lines => (128 + signal, lines ++ [bytes "'" ++ command ++ bytes s!"' terminated by signal {signal}"])
  let prep := job.prepared
  let client := prep.parent.client
  let srv := toFind p.given st
  let explicit := if prep.command.has 't' then prep.target.pane.filter (fun id => (paneById st id).isSome) else none
  let stepFn : QueueData → Bytes → QueueData := fun q line =>
    match explicit with
    | some pane => emit q none (.pane pane) line
    | none =>
      if job.background then
        let client := prep.targetClient.filter (fun id => (clientAt st (some id)).any (·.session.isSome))
        match (Find.fromClient srv client {}).bind (·.pane) with
        | none => q
        | some pane => emit q none (.pane pane) line
      else print st q client line
  have hStep : ∀ (d : QueueData) (line : Bytes), (stepFn d line).pendingHooks = d.pendingHooks := by
    intro d line
    dsimp only [stepFn]
    cases explicit with
    | some _ => rfl
    | none =>
      by_cases hBg : job.background = true
      · simp only [hBg, ↓reduceIte]
        cases (Find.fromClient srv _ {}).bind (·.pane) <;> rfl
      · simp only [hBg, Bool.false_eq_true, ↓reduceIte]
        exact print_pendingHooks ..
  have hFold : ∀ (ls : List Bytes) (d : QueueData), (ls.foldl stepFn d).pendingHooks = d.pendingHooks := by
    intro ls
    induction ls with
    | nil => intro d; rfl
    | cons l tl ih => intro d; simp only [List.foldl_cons, ih, hStep]
  have hEnd : ∀ (d : QueueData),
      (if !job.background && (clientAt st client).any (·.session.isNone) then client.elim d (fun id => setRetval d id resPair.1) else d).pendingHooks = d.pendingHooks := by
    intro d
    split
    · cases client <;> rfl
    · rfl
  exact (hEnd _).trans (hFold resPair.2 q)

theorem sourceCompleted_pendingHooks (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (tail : Nat) (failed : Bool) (client : Option Nat) (hCfg : q.cfgFinished = true) :
    (sourceCompleted p st q prep tail failed client).pendingHooks = q.pendingHooks := by
  unfold sourceCompleted
  have hNot : (!q.cfgFinished) = false := by rw [hCfg]; rfl
  rw [hNot]
  dsimp only
  have hQ0 : (if !failed then q else
      match prep.client with
      | some id => if (clientAt st prep.client).any (·.session.isNone) then setRetval q id 1 else q
      | none => if p.literalCaller then { q with cliSourceFailed := true } else q).pendingHooks = q.pendingHooks := by
    cases failed with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases prep.client with
      | none => dsimp only; split <;> rfl
      | some id => dsimp only; split <;> rfl
  exact (insertAfter_pendingHooks ..).trans hQ0

theorem shellOutput_structSame_cap (p : Params) (st : State) (q : QueueData) (job : Job)
    (command : Bytes) (result : JobResult) :
    StructSame q (shellOutput p st q job command result) ∧
    (shellOutput p st q job command result).capture = q.capture := by
  unfold shellOutput
  dsimp only
  let resPair : Nat × List Bytes := match result with
    | .exited code lines => (code, if code == 0 then lines else lines ++ [bytes "'" ++ command ++ bytes s!"' returned {code}"])
    | .signaled signal lines => (128 + signal, lines ++ [bytes "'" ++ command ++ bytes s!"' terminated by signal {signal}"])
  let prep := job.prepared
  let client := prep.parent.client
  let srv := toFind p.given st
  let explicit := if prep.command.has 't' then prep.target.pane.filter (fun id => (paneById st id).isSome) else none
  let stepFn : QueueData → Bytes → QueueData := fun q line =>
    match explicit with
    | some pane => emit q none (.pane pane) line
    | none =>
      if job.background then
        let client := prep.targetClient.filter (fun id => (clientAt st (some id)).any (·.session.isSome))
        match (Find.fromClient srv client {}).bind (·.pane) with
        | none => q
        | some pane => emit q none (.pane pane) line
      else print st q client line
  have hStep : ∀ (d : QueueData) (line : Bytes), StructSame d (stepFn d line) ∧ (stepFn d line).capture = d.capture := by
    intro d line
    dsimp only [stepFn]
    cases hEx : explicit with
    | some pane => exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
    | none =>
      by_cases hBg : job.background = true
      · simp only [hBg, ↓reduceIte]
        cases (Find.fromClient srv _ {}).bind (·.pane) with
        | none => exact ⟨StructSame.refl d, rfl⟩
        | some pane => exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
      · simp only [hBg, Bool.false_eq_true, ↓reduceIte]
        exact ⟨print_structSame st d client line, print_capture st d client line⟩
  have hFold : ∀ (ls : List Bytes) (d : QueueData), StructSame d (ls.foldl stepFn d) ∧ (ls.foldl stepFn d).capture = d.capture := by
    intro ls
    induction ls with
    | nil => intro d; exact ⟨StructSame.refl d, rfl⟩
    | cons l ls' ih =>
      intro d
      obtain ⟨h1, hC1⟩ := hStep d l
      obtain ⟨h2, hC2⟩ := ih (stepFn d l)
      exact ⟨h1.trans h2, hC2.trans hC1⟩
  obtain ⟨hF1, hFC1⟩ := hFold resPair.2 q
  have hEnd : ∀ (d : QueueData),
      StructSame d (if !job.background && (clientAt st client).any (·.session.isNone) then client.elim d (fun id => setRetval d id resPair.1) else d) ∧
      (if !job.background && (clientAt st client).any (·.session.isNone) then client.elim d (fun id => setRetval d id resPair.1) else d).capture = d.capture := by
    intro d
    by_cases hCond : (!job.background && (clientAt st client).any (·.session.isNone)) = true
    · simp only [hCond, ↓reduceIte]
      cases client with
      | none => exact ⟨StructSame.refl d, rfl⟩
      | some id => exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
    · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨StructSame.refl d, trivial⟩
  obtain ⟨hE1, hEC1⟩ := hEnd (resPair.2.foldl stepFn q)
  exact ⟨hF1.trans hE1, hEC1.trans hFC1⟩

theorem sourceCompleted_parts (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (tail : Nat) (failed : Bool) (client : Option Nat) (hCfg : q.cfgFinished = true) :
    let q0 := if !failed then q else
      match prep.client with
      | some id => if (clientAt st prep.client).any (·.session.isNone) then setRetval q id 1 else q
      | none => if p.literalCaller then { q with cliSourceFailed := true } else q
    sourceCompleted p st q prep tail failed client =
      (insertAfter q0 tail client 0 [.callback (.sourceComplete prep.client)]).1 ∧
    StructSame q q0 ∧ q0.capture = q.capture := by
  intro q0
  refine ⟨?_, ?_, ?_⟩
  · unfold sourceCompleted
    have hNot : (!q.cfgFinished) = false := by rw [hCfg]; rfl
    rw [hNot]; rfl
  · dsimp only [q0]
    cases failed with
    | false => exact StructSame.refl q
    | true =>
      cases hCl : prep.client with
      | none =>
        by_cases hLC : p.literalCaller = true <;> (simp only [hLC, ↓reduceIte, Bool.false_eq_true]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)
      | some id =>
        by_cases hSn : (clientAt st (some id)).any (·.session.isNone) = true <;>
          (simp only [hSn, ↓reduceIte, Bool.false_eq_true]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)
  · dsimp only [q0]
    cases failed with
    | false => rfl
    | true =>
      cases hCl : prep.client with
      | none => by_cases hLC : p.literalCaller = true <;> (simp only [hLC, ↓reduceIte, Bool.false_eq_true]; rfl)
      | some id => by_cases hSn : (clientAt st (some id)).any (·.session.isNone) = true <;> (simp only [hSn, ↓reduceIte, Bool.false_eq_true]; rfl)

theorem completeSourceFile_spec {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls)
    {st : State} (hSt : StateOk st) {q q1 : QueueData} {job : Job} {batch : SourceBatch}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (_hJ : job ∈ q.jobs) (hW : job.work = .source batch)
    (hQ1 : q1 = { q with jobs := q.jobs.filter (·.id != job.id) })
    {key : Option Nat} {list pre suf : List Item} {anc : Item}
    (hGet : get q.queues key = some list) (hSplit : list = pre ++ anc :: suf) (hAncId : anc.id = batch.tail)
    (hJobOk : JobOk p hooks calls q job)
    (path : Bytes) :
    ∃ q2 batch2 ins,
      completeSourceFile p st job.prepared q1 batch path = .ok (q2, batch2) ∧
      q2.queues = put q.queues key (pre ++ anc :: ins ++ suf) ∧
      q2.jobs = q.jobs.filter (·.id != job.id) ∧
      q2.cfgFinished = q.cfgFinished ∧
      q2.capture = q.capture ∧
      q2.pendingHooks = q.pendingHooks ∧
      CtxPres q q2 ∧
      CtxBound q2 ∧
      batch2.tail = (ins.getLast?.map Item.id).getD batch.tail ∧
      batch2.files = batch.files ∧
      batch2.parseOnly = batch.parseOnly ∧
      batch2.verbose = batch.verbose ∧
      (∀ x ∈ ins, isSourceCompleteCb x = false) ∧
      (ins.map Item.id).Nodup ∧
      (∀ x ∈ ins, ∀ it ∈ q.allItems, x.id ≠ it.id) ∧
      (∀ x ∈ ins, x.phase = .fresh ∧
        (contextAt q2 x.context).noHooks = (contextAt q job.prepared.parent.context).noHooks ∧
        (contextAt q2 x.context).globalHook = (contextAt q job.prepared.parent.context).globalHook ∧
        (∀ cmd, x.body = .command cmd → CmdInGraph p hooks calls (contextAt q2 x.context) cmd) ∧
        (∀ msg, x.body ≠ .callback (.parseError msg false))) := by
  have hQ1Q : q1.queues = q.queues := by rw [hQ1]
  have hQ1J : q1.jobs = q.jobs.filter (·.id != job.id) := by rw [hQ1]
  have hQ1Ctx : q1.contexts = q.contexts := by rw [hQ1]
  have hQ1Nid : q1.nextId = q.nextId := by rw [hQ1]
  have hQ1Cfg : q1.cfgFinished = q.cfgFinished := by rw [hQ1]
  have hQ1Cap : q1.capture = q.capture := by rw [hQ1]
  have hQ1Pend : q1.pendingHooks = q.pendingHooks := by rw [hQ1]
  have hCb1 : CtxBound q1 := ⟨by rw [hQ1Ctx, hQ1Nid]; exact cb.keys,
    fun it hit => by rw [QueueData.allItems, hQ1Q] at hit; rw [hQ1Nid]; exact cb.items it hit⟩
  have hCP1 : CtxPres q q1 := ⟨by rw [hQ1Nid]; exact Nat.le_refl _, fun _ _ => by simp [contextAt, hQ1Ctx]⟩
  have hKeyMem : (key, list) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hGet
  have hTriv : ∀ (d : QueueData) (b : SourceBatch),
      d.queues = q.queues → d.jobs = q1.jobs → d.cfgFinished = q.cfgFinished → d.capture = q.capture →
      d.pendingHooks = q.pendingHooks →
      CtxPres q d → CtxBound d → b.tail = batch.tail → b.files = batch.files →
      b.parseOnly = batch.parseOnly → b.verbose = batch.verbose →
      d.queues = put q.queues key (pre ++ anc :: [] ++ suf) ∧
        d.jobs = q.jobs.filter (·.id != job.id) ∧
        d.cfgFinished = q.cfgFinished ∧ d.capture = q.capture ∧ d.pendingHooks = q.pendingHooks ∧
        CtxPres q d ∧ CtxBound d ∧
        b.tail = (([] : List Item).getLast?.map Item.id).getD batch.tail ∧
        b.files = batch.files ∧ b.parseOnly = batch.parseOnly ∧ b.verbose = batch.verbose ∧
        (∀ x ∈ ([] : List Item), isSourceCompleteCb x = false) ∧ (([] : List Item).map Item.id).Nodup ∧
        (∀ x ∈ ([] : List Item), ∀ it ∈ q.allItems, x.id ≠ it.id) ∧
        (∀ x ∈ ([] : List Item), x.phase = .fresh ∧
          (contextAt d x.context).noHooks = (contextAt q job.prepared.parent.context).noHooks ∧
          (contextAt d x.context).globalHook = (contextAt q job.prepared.parent.context).globalHook ∧
          (∀ cmd, x.body = .command cmd → CmdInGraph p hooks calls (contextAt d x.context) cmd) ∧
          (∀ msg, x.body ≠ .callback (.parseError msg false))) := by
    intro d b hdQ hdJ hdCfg hdCap hdPend hdCP hdCb hbT hbF hbP hbV
    refine ⟨?_, hdJ.trans hQ1J, hdCfg, hdCap, hdPend, hdCP, hdCb, hbT, hbF, hbP, hbV,
      (fun _ h => by cases h), List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    rw [hdQ]
    have hEq : pre ++ anc :: [] ++ suf = list := by rw [hSplit]; simp [List.append_assoc]
    rw [hEq, put_get_same q.queues key list hGet]
  unfold completeSourceFile
  dsimp only
  split
  · have hErrSS := error_structSame st q1 job.prepared.parent.client (some job.prepared.command) (bytes "Bad file descriptor: -")
    have hErrCap := error_capture st q1 job.prepared.parent.client (some job.prepared.command) (bytes "Bad file descriptor: -")
    have hErrPend := error_pendingHooks st q1 job.prepared.parent.client (some job.prepared.command) (bytes "Bad file descriptor: -")
    exact ⟨_, batch, [], rfl, hTriv _ batch (hErrSS.queues.trans hQ1Q) hErrSS.jobs
      (hErrSS.cfgFinished.trans hQ1Cfg) (hErrCap.trans hQ1Cap) (hErrPend.trans hQ1Pend)
      (ctxPres_trans hCP1 (ctxPres_of_structSame hErrSS)) (hCb1.of_structSame hErrSS) rfl rfl rfl rfl⟩
  · obtain ⟨res, hRead, hSrcOk⟩ := readSource_ok_of_total inp.sourceTreeEq inp.stdinAvailable st job.prepared.client path
    rw [hRead]
    dsimp only
    cases res with
    | error cause =>
      have hErrSS := error_structSame st q1 job.prepared.parent.client (some job.prepared.command) (cause ++ bytes ": " ++ path)
      have hErrCap := error_capture st q1 job.prepared.parent.client (some job.prepared.command) (cause ++ bytes ": " ++ path)
      have hErrPend := error_pendingHooks st q1 job.prepared.parent.client (some job.prepared.command) (cause ++ bytes ": " ++ path)
      exact ⟨_, batch, [], rfl, hTriv _ batch (hErrSS.queues.trans hQ1Q) hErrSS.jobs
        (hErrSS.cfgFinished.trans hQ1Cfg) (hErrCap.trans hQ1Cap) (hErrPend.trans hQ1Pend)
        (ctxPres_trans hCP1 (ctxPres_of_structSame hErrSS)) (hCb1.of_structSame hErrSS) rfl rfl rfl rfl⟩
    | ok text =>
      dsimp only
      split
      · exact ⟨q1, batch, [], rfl, hTriv q1 batch hQ1Q rfl hQ1Cfg hQ1Cap hQ1Pend hCP1 hCb1 rfl rfl rfl rfl⟩
      · let parseCtx0 := p.parseContext st { client := job.prepared.client, current := job.prepared.target } job.prepared.target
        let anchor := (itemAt q1 batch.tail).getD job.prepared.parent
        let parseCtx1 := withParseFormat p st q1 parseCtx0 job.prepared.client {} (some anchor)
        let parseCtx := { parseCtx1 with
          file := some path
          firstLine := 1
          flags := { parseCtx1.flags with oneGroup := false, parseOnly := batch.parseOnly } }
        cases hP0 : parseInto p parseCtx q1 batch.verbose text with
        | mk pQ pRest =>
          cases pRest with
          | mk pResult pVerb =>
            have hPSS : StructSame q1 pQ := by
              have h0 := parseInto_structSame p parseCtx q1 batch.verbose text
              rw [hP0] at h0; exact h0
            have hPCap : pQ.capture = q1.capture := by
              have h0 : (parseInto p parseCtx q1 batch.verbose text).1.capture = q1.capture := rfl
              rw [hP0] at h0; exact h0
            have hPPend : pQ.pendingHooks = q1.pendingHooks := by
              have h0 : (parseInto p parseCtx q1 batch.verbose text).1.pendingHooks = q1.pendingHooks := rfl
              rw [hP0] at h0; exact h0
            have hFoldPrint : ∀ (ls : List Bytes) (d : QueueData),
                StructSame d (ls.foldl (fun q line => print st q job.prepared.parent.client line) d) ∧
                (ls.foldl (fun q line => print st q job.prepared.parent.client line) d).capture = d.capture ∧
                (ls.foldl (fun q line => print st q job.prepared.parent.client line) d).pendingHooks = d.pendingHooks := by
              intro ls
              induction ls with
              | nil => intro d; exact ⟨StructSame.refl d, rfl, rfl⟩
              | cons l ls' ih =>
                intro d
                obtain ⟨h1, hC1, hP1⟩ := ih (print st d job.prepared.parent.client l)
                exact ⟨(print_structSame st d job.prepared.parent.client l).trans h1,
                  hC1.trans (print_capture st d job.prepared.parent.client l),
                  hP1.trans (print_pendingHooks st d job.prepared.parent.client l)⟩
            obtain ⟨hPrSS, hPrCap, hPrPend⟩ := hFoldPrint pVerb pQ
            have hMidSS : StructSame q1 (pVerb.foldl (fun q line => print st q job.prepared.parent.client line) pQ) :=
              hPSS.trans hPrSS
            let qMid := pVerb.foldl (fun q line => print st q job.prepared.parent.client line) pQ
            have hMidCap : qMid.capture = q.capture := (hPrCap.trans hPCap).trans hQ1Cap
            have hMidPend : qMid.pendingHooks = q.pendingHooks := (hPrPend.trans hPPend).trans hQ1Pend
            cases pResult with
            | error message =>
              have hCauseSS : StructSame qMid { qMid with causes := qMid.causes ++ [message] } :=
                ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
              have hAllSS := hMidSS.trans hCauseSS
              exact ⟨_, { batch with failed := true }, [], rfl,
                hTriv _ { batch with failed := true }
                  (hAllSS.queues.trans hQ1Q) hAllSS.jobs (hAllSS.cfgFinished.trans hQ1Cfg) hMidCap hMidPend
                  (ctxPres_trans hCP1 (ctxPres_of_structSame hAllSS)) (hCb1.of_structSame hAllSS) rfl rfl rfl rfl⟩
            | ok cmds =>
              by_cases hPO : batch.parseOnly = true
              · exact ⟨qMid, batch, [], by simp only [hPO, ↓reduceIte]; rfl,
                  hTriv qMid batch
                    (hMidSS.queues.trans hQ1Q) hMidSS.jobs (hMidSS.cfgFinished.trans hQ1Cfg) hMidCap hMidPend
                    (ctxPres_trans hCP1 (ctxPres_of_structSame hMidSS)) (hCb1.of_structSame hMidSS) rfl rfl rfl rfl⟩
              · have hPOF : batch.parseOnly = false := by
                  cases h : batch.parseOnly with
                  | false => rfl
                  | true => exact (hPO h).elim
                let tailCtx := (itemAt qMid batch.tail).map (fun item => contextAt qMid item.context) |>.getD {}
                let current := validCurrent (toFind p.given st) job.prepared.target
                let newCtx : Context := { tailCtx with
                  current, savedTarget := saveContextTarget st current, formats := [(bytes "current_file", path)] }
                let qFC := (freshContext qMid newCtx).1
                let ctxId := (freshContext qMid newCtx).2
                let newItems := (mkItems qFC job.prepared.parent.client ctxId (commandBodies cmds)).2
                have hMidQ : qMid.queues = q.queues := hMidSS.queues.trans hQ1Q
                have hFCQ : qFC.queues = q.queues := hMidQ
                have hAncMem : anc ∈ q.allItems := List.mem_flatMap.mpr ⟨(key, list), hKeyMem, by rw [hSplit]; simp⟩
                have hAtAnc : itemAt qMid batch.tail = some anc := by
                  have hA := itemAt_eq_some_of_mem q wf.distinct hAncMem
                  rw [hAncId] at hA
                  unfold itemAt
                  rw [hMidQ]; exact hA
                have hTailCtxEq : tailCtx = contextAt q anc.context := by
                  dsimp only [tailCtx]
                  rw [hAtAnc, Option.map_some, Option.getD_some]
                  unfold contextAt
                  rw [hMidSS.contexts, hQ1Ctx]
                have hJobS := (hJobOk.2 batch hW).2 anc hAncMem hAncId
                have hNewCtxGT : globalTierOf newCtx = globalTierOf (contextAt q job.prepared.parent.context) := by
                  unfold globalTierOf
                  change (if tailCtx.noHooks && tailCtx.globalHook then 0 else 1) = _
                  rw [hTailCtxEq, hJobS.1, hJobS.2]
                have hFindMid : qFC.queues.find? (fun e => e.2.any (·.id == batch.tail)) = some (key, list) := by
                  rw [hFCQ]
                  cases hF : q.queues.find? (fun e => e.2.any (·.id == batch.tail)) with
                  | none =>
                    have hAny : (key, list).2.any (·.id == batch.tail) = true :=
                      List.any_eq_true.mpr ⟨anc, by rw [hSplit]; simp, by simp [hAncId]⟩
                    have hN := List.find?_eq_none.mp hF (key, list) hKeyMem
                    dsimp only at hN; rw [hAny] at hN; exact (hN rfl).elim
                  | some e2 =>
                    have hE2Mem := List.mem_of_find?_eq_some hF
                    have hE2Any := List.find?_some hF
                    obtain ⟨x, hx, hxId⟩ := List.any_eq_true.mp hE2Any
                    by_cases hEq : e2 = (key, list)
                    · rw [hEq]
                    · exfalso
                      exact flatMap_nodup_disjoint wf.queueKeys wf.distinct hE2Mem hKeyMem hEq hx
                        (by rw [hSplit]; simp) ((beq_iff_eq.mp hxId).trans hAncId.symm)
                have hSpan : list.span (·.id != batch.tail) = (pre, anc :: suf) := by
                  have hHas : list.any (·.id == batch.tail) = true :=
                    List.any_eq_true.mpr ⟨anc, by rw [hSplit]; simp, by simp [hAncId]⟩
                  obtain ⟨a0, s0, hAft, hA0Id, hSpEq⟩ := span_split_mem list batch.tail hHas
                  have hNdList : (list.map Item.id).Nodup := by
                    obtain ⟨restL, hPL, _⟩ := flatMap_put_perm q.queues (fun xs => xs) key list list hGet
                    have hNd := (hPL.map Item.id).nodup_iff.mp wf.distinct
                    rw [List.map_append, List.nodup_append] at hNd; exact hNd.1
                  have hPreEq : (list.span (·.id != batch.tail)).1 = pre ∧ a0 = anc ∧ s0 = suf := by
                    have hEqL : (list.span (·.id != batch.tail)).1 ++ a0 :: s0 = pre ++ anc :: suf :=
                      hSpEq.symm.trans hSplit
                    have hNoInL : ∀ x ∈ (list.span (·.id != batch.tail)).1, x.id ≠ batch.tail := by
                      intro x hx eq
                      rw [hSpEq, List.map_append, List.map_cons, List.nodup_append] at hNdList
                      exact hNdList.2.2 x.id (List.mem_map.mpr ⟨x, hx, rfl⟩) a0.id (List.mem_cons_self ..) (eq.trans hA0Id.symm)
                    have hNoInPre : ∀ x ∈ pre, x.id ≠ batch.tail := by
                      intro x hx eq
                      rw [hSplit, List.map_append, List.map_cons, List.nodup_append] at hNdList
                      exact hNdList.2.2 x.id (List.mem_map.mpr ⟨x, hx, rfl⟩) anc.id (List.mem_cons_self ..) (eq.trans hAncId.symm)
                    have hAuxSp : ∀ (l1 l2 : List Item) (x1 x2 : Item) (r1 r2 : List Item),
                        l1 ++ x1 :: r1 = l2 ++ x2 :: r2 →
                        x1.id = batch.tail → x2.id = batch.tail →
                        (∀ u ∈ l1, u.id ≠ batch.tail) → (∀ u ∈ l2, u.id ≠ batch.tail) →
                        l1 = l2 ∧ x1 = x2 ∧ r1 = r2 := by
                      intro l1
                      induction l1 with
                      | nil =>
                        intro l2 x1 x2 r1 r2 heq h1 h2 _ hn2
                        cases l2 with
                        | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.1, heq.2⟩
                        | cons b bs =>
                          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                          exact (hn2 b (List.mem_cons_self ..) (heq.1.symm ▸ h1)).elim
                      | cons a as ihl =>
                        intro l2 x1 x2 r1 r2 heq h1 h2 hn1 hn2
                        cases l2 with
                        | nil =>
                          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                          exact (hn1 a (List.mem_cons_self ..) (heq.1 ▸ h2)).elim
                        | cons b bs =>
                          simp only [List.cons_append, List.cons.injEq] at heq
                          obtain ⟨rfl, hRest⟩ := heq
                          obtain ⟨hl, hx, hr⟩ := ihl bs x1 x2 r1 r2 hRest h1 h2
                            (fun u hu => hn1 u (List.mem_cons_of_mem a hu))
                            (fun u hu => hn2 u (List.mem_cons_of_mem a hu))
                          exact ⟨congrArg (a :: ·) hl, hx, hr⟩
                    exact hAuxSp _ _ a0 anc s0 suf hEqL hA0Id hAncId hNoInL hNoInPre
                  exact Prod.ext hPreEq.1 (by rw [hAft, hPreEq.2.1, hPreEq.2.2])
                let resIns := insertAfter qFC batch.tail job.prepared.parent.client ctxId (commandBodies cmds)
                have hIns1Q : resIns.1.queues = put q.queues key (pre ++ anc :: newItems ++ suf) := by
                  dsimp only [resIns, insertAfter]
                  rw [hFindMid]
                  dsimp only
                  rw [hSpan]
                  change put qFC.queues key (pre ++ [anc] ++ newItems ++ suf) = _
                  rw [hFCQ]; simp [List.append_assoc]
                have hIns2 : resIns.2 = (newItems.getLast?.map Item.id).getD batch.tail := by
                  dsimp only [resIns, insertAfter]
                  rw [hFindMid]
                have hCbMid : CtxBound qMid := hCb1.of_structSame hMidSS
                have hCbFC : CtxBound qFC := freshContext_ctxBound qMid hCbMid newCtx
                have hCPFC : CtxPres q qFC :=
                  ctxPres_trans (ctxPres_trans hCP1 (ctxPres_of_structSame hMidSS)) (ctxPres_freshContext qMid hCbMid newCtx)
                have hCPIns : CtxPres q resIns.1 :=
                  ctxPres_trans hCPFC ⟨by dsimp only [resIns, insertAfter]; rw [hFindMid]; exact Nat.le_add_right _ _,
                    fun _ _ => by dsimp only [resIns, insertAfter]; rw [hFindMid]; exact ⟨rfl, rfl, rfl⟩⟩
                have hCbIns : CtxBound resIns.1 := by
                  refine ⟨fun e he => ?_, fun it hit => ?_⟩
                  · have hCtxEq : resIns.1.contexts = qFC.contexts := by dsimp only [resIns, insertAfter]; rw [hFindMid]; rfl
                    have hNidLe : qFC.nextId ≤ resIns.1.nextId := by dsimp only [resIns, insertAfter]; rw [hFindMid]; exact Nat.le_add_right _ _
                    exact Nat.lt_of_lt_of_le (hCbFC.keys e (hCtxEq ▸ he)) hNidLe
                  · have hNidLe : qFC.nextId ≤ resIns.1.nextId := by dsimp only [resIns, insertAfter]; rw [hFindMid]; exact Nat.le_add_right _ _
                    rw [QueueData.allItems, hIns1Q] at hit
                    obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
                    rcases put_mem_nodup q.queues wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
                    · rcases List.mem_append.mp hIt with h12 | h3
                      · rcases List.mem_append.mp h12 with h1 | h2
                        · exact Nat.lt_of_lt_of_le (hCbFC.items it (by rw [QueueData.allItems, hFCQ]; exact List.mem_flatMap.mpr ⟨(key, list), hKeyMem, by rw [hSplit]; exact List.mem_append_left _ h1⟩)) hNidLe
                        · rcases List.mem_cons.mp h2 with rfl | hNew
                          · exact Nat.lt_of_lt_of_le (hCbFC.items it (by rw [QueueData.allItems, hFCQ]; exact hAncMem)) hNidLe
                          · unfold newItems mkItems at hNew
                            obtain ⟨⟨b, id⟩, _, rfl⟩ := List.mem_map.mp hNew
                            exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hNidLe
                      · exact Nat.lt_of_lt_of_le (hCbFC.items it (by rw [QueueData.allItems, hFCQ]; exact List.mem_flatMap.mpr ⟨(key, list), hKeyMem, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc h3)⟩)) hNidLe
                    · exact Nat.lt_of_lt_of_le (hCbFC.items it (by rw [QueueData.allItems, hFCQ]; exact List.mem_flatMap.mpr ⟨e, hOld, hIt⟩)) hNidLe
                have hNewNd : (newItems.map Item.id).Nodup := by
                  unfold newItems mkItems
                  rw [List.map_map]
                  have hAuxZ : ∀ (bs : List Body) (n : Nat),
                      ((bs.zipIdx n).map (fun x => x.2)).Nodup := by
                    intro bs
                    induction bs with
                    | nil => intro _; exact List.nodup_nil
                    | cons b bs' ihb =>
                      intro n
                      simp only [List.zipIdx_cons, List.map_cons]
                      refine List.nodup_cons.mpr ⟨?_, ihb (n + 1)⟩
                      intro hMem
                      obtain ⟨⟨b', k'⟩, hIn, hEq⟩ := List.mem_map.mp hMem
                      have hGe : ∀ (ys : List Body) (m : Nat) (y : Body) (j : Nat), (y, j) ∈ ys.zipIdx m → m ≤ j := by
                        intro ys
                        induction ys with
                        | nil => intro _ _ _ h; simp [List.zipIdx] at h
                        | cons y0 ys0 ihy =>
                          intro m y j hm
                          simp only [List.zipIdx_cons, List.mem_cons] at hm
                          rcases hm with hE | hR
                          · cases hE; exact Nat.le_refl _
                          · exact Nat.le_trans (Nat.le_succ m) (ihy (m + 1) y j hR)
                      have := hGe bs' (n + 1) b' k' hIn
                      omega
                  exact hAuxZ (commandBodies cmds) qFC.nextId
                have hFreshIds : ∀ x ∈ newItems, ∀ it ∈ q.allItems, x.id ≠ it.id := by
                  intro x hx it hit eq
                  have hGe := mkItems_id_ge qFC job.prepared.parent.client ctxId (commandBodies cmds) x hx
                  have hLt := wf.idBound it hit
                  have hNid : qFC.nextId = q.nextId + 1 := by
                    change qMid.nextId + 1 = q.nextId + 1
                    rw [hMidSS.nextId, hQ1Nid]
                  omega
                have hCtxAtNew : contextAt resIns.1 ctxId = newCtx := by
                  have hCtxEq : resIns.1.contexts = qFC.contexts := by dsimp only [resIns, insertAfter]; rw [hFindMid]; rfl
                  unfold contextAt; rw [hCtxEq]; simp [qFC, ctxId, freshContext, get_put_same]
                have hNoHookFmt : get newCtx.formats (bytes "hook") = none := by
                  have hNe : (bytes "current_file" == bytes "hook") = false := by decide +kernel
                  simp [newCtx, get, hNe]
                refine ⟨resIns.1, { batch with tail := resIns.2 }, newItems, ?_, hIns1Q, ?_, ?_, ?_, ?_,
                  hCPIns, hCbIns, hIns2, rfl, rfl, rfl,
                  mkItems_no_sourceComplete qFC job.prepared.parent.client ctxId cmds, hNewNd, hFreshIds, ?_⟩
                · simp only [hPOF, Bool.false_eq_true, ↓reduceIte]; rfl
                · dsimp only [resIns, insertAfter]; rw [hFindMid]; exact hMidSS.jobs.trans hQ1J
                · dsimp only [resIns, insertAfter]; rw [hFindMid]; exact hMidSS.cfgFinished.trans hQ1Cfg
                · dsimp only [resIns, insertAfter]; rw [hFindMid]; exact hMidCap
                · exact (insertAfter_pendingHooks ..).trans hMidPend
                · intro x hx
                  unfold newItems mkItems at hx
                  obtain ⟨⟨b, id⟩, hb, rfl⟩ := List.mem_map.mp hx
                  have hbMem := mem_fst_of_mem_zipIdx hb
                  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
                  · change (contextAt resIns.1 ctxId).noHooks = _
                    rw [hCtxAtNew]; change tailCtx.noHooks = _; rw [hTailCtxEq, hJobS.1]
                  · change (contextAt resIns.1 ctxId).globalHook = _
                    rw [hCtxAtNew]; change tailCtx.globalHook = _; rw [hTailCtxEq, hJobS.2]
                  · intro cmd hB
                    cases cmds with
                    | nil => simp [commandBodies] at hbMem; subst hbMem; cases hB
                    | cons c0 cs0 =>
                      simp only [commandBodies, List.mem_map] at hbMem
                      obtain ⟨c1, hCIn, hCEq⟩ := hbMem
                      rw [← hCEq] at hB
                      cases hB
                      rw [hCtxAtNew]
                      have hAliases : ∃ inv target, parseCtx.aliases = (p.parseContext st inv target).aliases :=
                        ⟨{ client := job.prepared.client, current := job.prepared.target }, job.prepared.target,
                          by unfold parseCtx parseCtx1 withParseFormat; cases p.parseFormat <;> rfl⟩
                      exact inp.sourceBodies text (hSrcOk text rfl) st hSt parseCtx q1 pQ batch.verbose (c0 :: cs0) pVerb hAliases rfl hP0 newCtx cmd hNoHookFmt hCIn
                  · intro msg hB
                    cases cmds with
                    | nil => simp [commandBodies] at hbMem; subst hbMem; cases hB
                    | cons c0 cs0 =>
                      simp only [commandBodies, List.mem_map] at hbMem
                      obtain ⟨_, _, rfl⟩ := hbMem; cases hB

theorem completeJob_step_phase {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {rank : Bytes → Nat} {maxClients : Nat} {s : QState} {scan : Scan} {job : Job} {finished : Bool}
    (inp : TermInputs StateOk p tree hooks calls)
    (inv : TermInv (surplus := surplus) (finished := finished) StateOk p hooks calls maxClients s scan)
    (hMem : job ∈ s.queue.jobs) :
    let M := 50 * (maxClients + 1)
    ∃ out, completeJob p s.state s.queue job = .ok out ∧
      QueuePhaseLt finished maxClients (ctxRankOf hooks rank) out s.queue (completeJobSurplus s.queue job surplus) surplus ∧
      TermInv (surplus := completeJobSurplus s.queue job surplus) (finished := finished) StateOk p hooks calls maxClients ⟨s.state, out⟩ (startScan s.state) := by
  intro M
  let q := s.queue
  let st := s.state
  let q1 : QueueData := { q with jobs := q.jobs.filter (·.id != job.id) }
  have hQ1SubJ : ∀ j ∈ q1.jobs, j ∈ q.jobs := fun j hj => (List.mem_filter.mp hj).1
  have hCb1 : CtxBound q1 := ⟨inv.cb.keys, inv.cb.items⟩
  have hOpenNonSrc : (∀ batch, job.work ≠ .source batch) → ∀ k, q1.openSources k = q.openSources k := by
    intro hNS k
    unfold QueueData.openSources
    congr 1
    have hEq := countP_filter_remove Job.id inv.wf.jobIds hMem (sourceJobFor k)
    have hFalse : sourceJobFor k job = false := by
      unfold sourceJobFor
      cases hw : job.work with
      | shell _ _ => rfl
      | commands _ => rfl
      | source b => exact (hNS b hw).elim
    simp only [hFalse, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hEq
    exact hEq
  have hFilter : (∀ batch, job.work ≠ .source batch) → q1.jobs.filter isSourceJob = q.jobs.filter isSourceJob := by
    intro nonSource
    have sub : q1.jobs.Sublist q.jobs := List.filter_sublist
    apply (sub.filter isSourceJob).eq_of_length
    simp only [← List.countP_eq_length_filter]
    have count := countP_filter_remove Job.id inv.wf.jobIds hMem isSourceJob
    have non : isSourceJob job = false := by
      cases hw : job.work
      · simp [isSourceJob, hw]
      · simp [isSourceJob, hw]
      · exact (nonSource _ hw).elim
    simpa only [non, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using count
  have hResumeHelper : ∀ (d : QueueData) (bound : ElemKey),
      d.WellFormed surplus → d.cfgFinished = finished → d.capture = q.capture → d.pendingHooks = q.pendingHooks →
      CtxBound d → (∀ k, d.openSources k = q.openSources k) →
      NoClientlessParseError d →
      (∀ it ∈ d.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt d it.context) c) →
      (∀ j ∈ d.jobs, JobOk p hooks calls d j) →
      ElemLt .cont bound →
      (queueElems M (ctxRankOf hooks rank) q).Perm (bound :: queueElems M (ctxRankOf hooks rank) q1) →
      BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) d) (queueElems M (ctxRankOf hooks rank) q1) →
      (if job.background then d else changePhase d job.prepared.parent.id .continued).WellFormed surplus →
      (if job.background then d else changePhase d job.prepared.parent.id .continued).cfgFinished = finished →
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) (if job.background then d else changePhase d job.prepared.parent.id .continued))
        (queueElems M (ctxRankOf hooks rank) q) ∧
      TermInv (surplus := surplus) (finished := finished) StateOk p hooks calls maxClients ⟨st, if job.background then d else changePhase d job.prepared.parent.id .continued⟩ (startScan st) := by
    intro d bound hWfD hCfgD hCapD hPendD hCbD hOpenD hNoErrD hCmdsD hJobsD hContLt hPermQ hBelowD hWfR hCfgR
    have hPendOkD : PendingHooksOk StateOk d := by
      unfold PendingHooksOk; rw [hPendD]; exact inv.pendingHooksOk
    by_cases hBg : job.background = true
    · simp only [hBg, ↓reduceIte] at hWfR hCfgR ⊢
      exact ⟨msetLt_of_below_rest hPermQ hBelowD,
        ⟨hWfR, hCfgR, hCbD, inv.stateOk, hPendOkD, inv.clientsLe, fun cid hPos => inv.openClients cid (hOpenD _ ▸ hPos),
         fun k => hOpenD k ▸ inv.openLe k, hNoErrD, hCmdsD, hJobsD, scanInv_startScan ⟨st, d⟩⟩⟩
    · simp only [hBg, Bool.false_eq_true, ↓reduceIte] at hWfR hCfgR ⊢
      have hBelowR := belowMSet_trans (queueElems_changePhase_to_continued_any d job.prepared.parent.id hContLt) hBelowD
      have hOpenR : ∀ k, (changePhase d job.prepared.parent.id .continued).openSources k = q.openSources k := fun k => by
        rw [← hOpenD k]
        unfold QueueData.openSources QueueData.allItems
        congr 1
        have hAux : ∀ (qs : List (Option Nat × List Item)),
            ((qs.map fun (k0, xs) => (k0, xs.map fun it => if it.id == job.prepared.parent.id then { it with phase := .continued } else it)).flatMap Prod.snd).countP (sourceCallbackFor k) =
              (qs.flatMap Prod.snd).countP (sourceCallbackFor k) := by
          intro qs
          induction qs with
          | nil => rfl
          | cons r rs ih =>
            obtain ⟨k0, xs⟩ := r
            simp only [List.map_cons, List.flatMap_cons, List.countP_append, ih]
            congr 1
            induction xs with
            | nil => rfl
            | cons x xs' ihx =>
              simp only [List.map_cons, List.countP_cons, ihx]
              congr 1; split <;> rfl
        exact hAux d.queues
      refine ⟨msetLt_of_below_rest hPermQ hBelowR,
        ⟨hWfR, hCfgR, ctxBound_changePhase hCbD _ .continued, inv.stateOk, hPendOkD, inv.clientsLe,
         fun cid hPos => inv.openClients cid (hOpenR _ ▸ hPos),
         fun k => hOpenR k ▸ inv.openLe k, ?_, ?_, ?_, scanInv_startScan _⟩⟩
      · intro it hit msg hB
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hBE : o.body = it.body := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        have hClE : o.client = it.client := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        exact hClE ▸ hNoErrD o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) msg (hBE.trans hB)
      · intro it hit c hB
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hBE : o.body = it.body := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        have hCE : o.context = it.context := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        exact hCE ▸ hCmdsD o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) c (hBE.trans hB)
      · intro j hj
        obtain ⟨hJC, hJS⟩ := hJobsD j hj
        refine ⟨hJC, fun batch hb => ⟨(hJS batch hb).1, fun it hit hItId => ?_⟩⟩
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hIdE : o.id = it.id := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        have hCE : o.context = it.context := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        exact hCE ▸ (hJS batch hb).2 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) (hIdE.trans hItId)
  cases hWork : job.work with
  | shell command result =>
    have hRan : completeJob p st q job = .ok (if job.background then shellOutput p st q1 job command result
        else changePhase (shellOutput p st q1 job command result) job.prepared.parent.id .continued) := by
      unfold completeJob; rw [hWork]; rfl
    obtain ⟨hWfOut, hCfgOut⟩ := completeJob_wf_phase inv.wf p st job hMem _ hRan
    have hSurplus : completeJobSurplus q job surplus = surplus := by
      simp [completeJobSurplus, hWork]
    rw [hSurplus] at hWfOut
    have hNS : ∀ b, job.work ≠ .source b := fun b hw => by rw [hWork] at hw; cases hw
    have hPermQ := queueElems_drop_job_nonSource (M := M) (hooks := hooks) (rank := rank) inv.wf hMem hNS
    have hJEq : jobElem M (ctxRankOf hooks rank) q job = .shellJob := by unfold jobElem; rw [hWork]
    rw [hJEq] at hPermQ
    obtain ⟨hShSS, hShCap⟩ := shellOutput_structSame_cap p st q1 job command result
    have hWf1 : q1.WellFormed surplus := by
      have hW0 := inv.wf
      refine {
        distinct := hW0.distinct, contexts := hW0.contexts, waiters := hW0.waiters
        foreground := fun j hj hbg => hW0.foreground j (hQ1SubJ j hj) hbg
        sourceDepth := fun k => (hW0.sourceDepth k).trans (congrArg (· + surplus k) (hOpenNonSrc hNS k).symm)
        events := hW0.events, queueKeys := hW0.queueKeys, channelKeys := hW0.channelKeys
        idBound := hW0.idBound, jobIds := hW0.jobIds.sublist (List.filter_sublist.map Job.id)
        jobBound := fun j hj => hW0.jobBound j (hQ1SubJ j hj)
        jobContexts := fun j hj hbg => hW0.jobContexts j (hQ1SubJ j hj) hbg
        tailFresh := hW0.tailFresh, nonFreshCommand := hW0.nonFreshCommand
        uniqueWaits := hW0.uniqueWaits.sublist (by
          unfold QueueData.waitRefs
          exact ((List.Sublist.refl _).append (((List.filter_sublist (l := q.jobs)).filter (!·.background)).map _)).append (List.Sublist.refl _))
        sourceJobs := fun j hj b hw => hW0.sourceJobs j (hQ1SubJ j hj) b hw }
    have hSBSh := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
      (M := M) (rank := rank) (bound := .shellJob) ((wellFormedWith_none_iff q1).mpr hWf1) hCb1 hShSS hShCap
    obtain ⟨hNoErrSh, hCmdsSh, hJobsSh⟩ := stepBelow_preserves_itemJobInv ((wellFormedWith_none_iff q1).mpr hWf1)
      hCb1 hSBSh inv.noClientlessErr inv.cmdsOk (fun j hj => inv.jobsOk j (hQ1SubJ j hj))
    obtain ⟨hM, hInv⟩ := hResumeHelper (shellOutput p st q1 job command result) .shellJob
      ((wellFormedWith_none_iff _).mp hSBSh.wf) (hSBSh.cfg.trans inv.cfg) hSBSh.cap
      (shellOutput_pendingHooks p st q1 job command result) hSBSh.cb
      (fun k => (hSBSh.openEq k).trans (hOpenNonSrc hNS k)) hNoErrSh hCmdsSh hJobsSh
      elemLt_cont_shellJob hPermQ hSBSh.elems hWfOut (hCfgOut.trans inv.cfg)
    rw [hSurplus]
    refine ⟨_, hRan, QueuePhaseLt.ordinary surplus hM (fun _ => ?_), hInv⟩
    have same : (shellOutput p st q1 job command result).jobs = q1.jobs := hShSS.jobs
    change (if job.background then shellOutput p st q1 job command result else
      changePhase (shellOutput p st q1 job command result) job.prepared.parent.id .continued).jobs.filter isSourceJob = _
    split <;> exact (congrArg (fun jobs => jobs.filter isSourceJob) same).trans (hFilter hNS)
  | commands branchOpt =>
    have hRan : completeJob p st q job = .ok (if job.background then (insertBranch p st q1 job.prepared branchOpt (some job.background)).1
        else changePhase (insertBranch p st q1 job.prepared branchOpt (some job.background)).1 job.prepared.parent.id .continued) := by
      unfold completeJob; rw [hWork]; rfl
    obtain ⟨hWfOut, hCfgOut⟩ := completeJob_wf_phase inv.wf p st job hMem _ hRan
    have hSurplus : completeJobSurplus q job surplus = surplus := by
      simp [completeJobSurplus, hWork]
    rw [hSurplus] at hWfOut
    have hNS : ∀ b, job.work ≠ .source b := fun b hw => by rw [hWork] at hw; cases hw
    have hWf1 : q1.WellFormed surplus := by
      have hW0 := inv.wf
      refine {
        distinct := hW0.distinct, contexts := hW0.contexts, waiters := hW0.waiters
        foreground := fun j hj hbg => hW0.foreground j (hQ1SubJ j hj) hbg
        sourceDepth := fun k => (hW0.sourceDepth k).trans (congrArg (· + surplus k) (hOpenNonSrc hNS k).symm)
        events := hW0.events, queueKeys := hW0.queueKeys, channelKeys := hW0.channelKeys
        idBound := hW0.idBound, jobIds := hW0.jobIds.sublist (List.filter_sublist.map Job.id)
        jobBound := fun j hj => hW0.jobBound j (hQ1SubJ j hj)
        jobContexts := fun j hj hbg => hW0.jobContexts j (hQ1SubJ j hj) hbg
        tailFresh := hW0.tailFresh, nonFreshCommand := hW0.nonFreshCommand
        uniqueWaits := hW0.uniqueWaits.sublist (by
          unfold QueueData.waitRefs
          exact ((List.Sublist.refl _).append (((List.filter_sublist (l := q.jobs)).filter (!·.background)).map _)).append (List.Sublist.refl _))
        sourceJobs := fun j hj b hw => hW0.sourceJobs j (hQ1SubJ j hj) b hw }
    have hPermQ := queueElems_drop_job_nonSource (M := M) (hooks := hooks) (rank := rank) inv.wf hMem hNS
    cases branchOpt with
    | none =>
      have hJEq : jobElem M (ctxRankOf hooks rank) q job = .shellJob := by unfold jobElem; rw [hWork]
      rw [hJEq] at hPermQ
      have hInsEq : (insertBranch p st q1 job.prepared none (some job.background)).1 = q1 := rfl
      rw [hInsEq] at hRan hWfOut hCfgOut
      obtain ⟨hM, hInv⟩ := hResumeHelper q1 .shellJob hWf1 inv.cfg rfl rfl hCb1 (hOpenNonSrc hNS)
        inv.noClientlessErr inv.cmdsOk (fun j hj => inv.jobsOk j (hQ1SubJ j hj))
        elemLt_cont_shellJob hPermQ (belowMSet_refl _) hWfOut (hCfgOut.trans inv.cfg)
      rw [hSurplus]
      refine ⟨_, hRan, QueuePhaseLt.ordinary surplus hM (fun _ => ?_), hInv⟩
      have same : q1.jobs = q1.jobs := rfl
      change (if job.background then q1 else changePhase q1 job.prepared.parent.id .continued).jobs.filter isSourceJob = _
      split <;> exact (congrArg (fun jobs => jobs.filter isSourceJob) same).trans (hFilter hNS)
    | some v =>
      obtain ⟨hBgF, ⟨cmds, rfl⟩, hValOk⟩ := (inv.jobsOk job hMem).1 v hWork
      let bound := ElemKey.active (globalTierOf (contextAt q job.prepared.parent.context))
        (M - sourceCbsBehind (suffixAfterItem q.queues job.prepared.parent.id)) 1
        (ctxRankOf hooks rank (contextAt q job.prepared.parent.context)) (valBlockDepth (.block cmds)) 0
      have hJEq : jobElem M (ctxRankOf hooks rank) q job = bound := by
        unfold jobElem; rw [hWork, hBgF]; rfl
      rw [hJEq] at hPermQ
      have hInsEq : (insertBranch p st q1 job.prepared (some (.block cmds)) (some job.background)).1 =
          (insertAfter q1 job.prepared.parent.id job.prepared.parent.client job.prepared.parent.context
            (commandBodies (cmds.map (commandOf job.prepared.command.file false)))).1 := by
        unfold insertBranch parseBranch; rw [hBgF]; rfl
      have hCtxSome : (get q1.contexts job.prepared.parent.context).isSome = true :=
        inv.wf.jobContexts job hMem hBgF
      have hCtxLt : job.prepared.parent.context < q1.nextId := ctxBound_of_get_isSome hCb1 hCtxSome
      have hCmdsOk : ∀ c ∈ cmds.map (commandOf job.prepared.command.file false),
          CmdInGraph p hooks calls (contextAt q1 job.prepared.parent.context) c := by
        intro c hc
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        unfold ValCmdsOk at hValOk
        have hM := cmdListOk_mem hValOk hc0
        cases c0
        exact ⟨hM.1, hM.2⟩
      have hElemsLt : ElemLt .callback bound ∧
          ∀ c ∈ cmds.map (commandOf job.prepared.command.file false),
            ElemLt (.active (globalTierOf (contextAt q1 job.prepared.parent.context))
              (M - (sourceCbsBehind (suffixAfterItem q1.queues job.prepared.parent.id) +
                sourceJobsCovering q1.jobs ((suffixAfterItem q1.queues job.prepared.parent.id).map Item.id)))
              1 (ctxRankOf hooks rank (contextAt q1 job.prepared.parent.context)) (cmdBlockDepth c) 1) bound := by
        refine ⟨elemLt_callback_active .., fun c hc => ?_⟩
        obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
        exact elemLt_active_le_depth_lt_block (Nat.sub_le_sub_left (Nat.le_add_right _ _) M)
          (cmdBlockDepth_commandOf_lt job.prepared.command.file false hc0)
      have hSB := stepBelow_insertAfter_commandBodies (M := M) (hooks := hooks) (rank := rank)
        (bound := bound) ((wellFormedWith_none_iff q1).mpr hWf1) hCb1
        job.prepared.parent.id job.prepared.parent.client job.prepared.parent.context hCtxLt hCtxSome
        (cmds.map (commandOf job.prepared.command.file false)) hCmdsOk hElemsLt
      obtain ⟨hNoErrI, hCmdsI, hJobsI⟩ := stepBelow_preserves_itemJobInv ((wellFormedWith_none_iff q1).mpr hWf1)
        hCb1 hSB inv.noClientlessErr inv.cmdsOk (fun j hj => inv.jobsOk j (hQ1SubJ j hj))
      rw [hInsEq] at hRan hWfOut hCfgOut
      obtain ⟨hM, hInv⟩ := hResumeHelper _ bound ((wellFormedWith_none_iff _).mp hSB.wf)
        (hSB.cfg.trans inv.cfg) hSB.cap (insertAfter_pendingHooks ..) hSB.cb (fun k => (hSB.openEq k).trans (hOpenNonSrc hNS k))
        hNoErrI hCmdsI hJobsI (elemLt_cont_active ..) hPermQ hSB.elems hWfOut (hCfgOut.trans inv.cfg)
      rw [hSurplus]
      refine ⟨_, hRan, QueuePhaseLt.ordinary surplus hM (fun _ => ?_), hInv⟩
      have same : ((insertAfter q1 job.prepared.parent.id job.prepared.parent.client job.prepared.parent.context (commandBodies (cmds.map (commandOf job.prepared.command.file false)))).1).jobs = q1.jobs := hSB.jobs
      change (if job.background then (insertAfter q1 job.prepared.parent.id job.prepared.parent.client job.prepared.parent.context (commandBodies (cmds.map (commandOf job.prepared.command.file false)))).1 else changePhase (insertAfter q1 job.prepared.parent.id job.prepared.parent.client job.prepared.parent.context (commandBodies (cmds.map (commandOf job.prepared.command.file false)))).1 job.prepared.parent.id .continued).jobs.filter isSourceJob = _
      split <;> exact (congrArg (fun jobs => jobs.filter isSourceJob) same).trans (hFilter hNS)
  | source batch =>
    obtain ⟨hBgF, entry, hEntryMem, _, ⟨anc, hAncIn, hAncId⟩⟩ := inv.wf.sourceJobs job hMem batch hWork
    obtain ⟨key, list⟩ := entry
    dsimp only at hAncIn
    have hGet : get q.queues key = some list :=
      (get_eq_some_iff_mem q.queues inv.wf.queueKeys key list).mpr hEntryMem
    obtain ⟨pre, suf, hSplit⟩ := List.append_of_mem hAncIn
    have hDepthLt : sourceJobDepth q batch < M := sourceJobDepth_lt_M inv.openClients inv.openLe hMem hWork
    have hCountJ : ∀ k, q1.jobs.countP (sourceJobFor k) + (if sourceJobFor k job then 1 else 0) =
        q.jobs.countP (sourceJobFor k) :=
      fun k => countP_filter_remove Job.id inv.wf.jobIds hMem (sourceJobFor k)
    have hFinishSrc : ∀ (q2 : QueueData) (batch2 : SourceBatch) (ins : List Item),
        finished = true →
        q2.queues = put q.queues key (pre ++ anc :: ins ++ suf) →
        q2.jobs = q.jobs.filter (·.id != job.id) →
        q2.cfgFinished = true → q2.capture = q.capture → q2.pendingHooks = q.pendingHooks →
        CtxPres q q2 → CtxBound q2 →
        batch2.tail = (ins.getLast?.map Item.id).getD batch.tail →
        (∀ x ∈ ins, isSourceCompleteCb x = false) →
        (ins.map Item.id).Nodup →
        (∀ x ∈ ins, ∀ it ∈ q.allItems, x.id ≠ it.id) →
        (∀ x ∈ ins, x.phase = .fresh ∧
          (contextAt q2 x.context).noHooks = (contextAt q job.prepared.parent.context).noHooks ∧
          (contextAt q2 x.context).globalHook = (contextAt q job.prepared.parent.context).globalHook ∧
          (∀ cmd, x.body = .command cmd → CmdInGraph p hooks calls (contextAt q2 x.context) cmd) ∧
          (∀ msg, x.body ≠ .callback (.parseError msg false))) →
        let q3 := sourceCompleted p st q2 job.prepared batch2.tail batch2.failed job.prepared.parent.client
        let out := if job.background then q3 else changePhase q3 job.prepared.parent.id .continued
        out.WellFormed surplus → out.cfgFinished = true →
        MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
        TermInv (surplus := surplus) (finished := finished) StateOk p hooks calls maxClients ⟨st, out⟩ (startScan st) := by
      intro q2 batch2 ins hFinished hQ2Q hQ2J hQ2Cfg hQ2Cap hQ2Pend hCP2 hCb2 hB2Tail hInsNoCb hInsNd hInsFresh hInsOk q3 out hWfOut hCfgOut
      obtain ⟨hScEq, hScSS, hScCap⟩ := sourceCompleted_parts p st q2 job.prepared batch2.tail batch2.failed
        job.prepared.parent.client hQ2Cfg
      let q0 := if !batch2.failed then q2 else
        match job.prepared.client with
        | some id => if (clientAt st job.prepared.client).any (·.session.isNone) then setRetval q2 id 1 else q2
        | none => if p.literalCaller then { q2 with cliSourceFailed := true } else q2
      let cbItem : Item := ⟨q0.nextId, .callback (.sourceComplete job.prepared.client), 0, job.prepared.parent.client, .fresh⟩
      have hQ0Q : q0.queues = put q.queues key (pre ++ anc :: ins ++ suf) := hScSS.queues.trans hQ2Q
      have hQ0J : q0.jobs = q.jobs.filter (·.id != job.id) := hScSS.jobs.trans hQ2J
      have hSpanTail : ∃ preT ancT, pre ++ anc :: ins = preT ++ [ancT] ∧ ancT.id = batch2.tail := by
        cases hIns : ins with
        | nil =>
          have hT : batch2.tail = batch.tail := by simpa [hIns] using hB2Tail
          exact ⟨pre, anc, by simp, hAncId.trans hT.symm⟩
        | cons x xs =>
          have hNe : x :: xs ≠ [] := List.cons_ne_nil x xs
          cases hGL : (x :: xs).getLast? with
          | none => exact (hNe (List.getLast?_eq_none_iff.mp hGL)).elim
          | some last =>
            have hAux : ∀ (ls : List Item) (l : Item), ls.getLast? = some l → ls = ls.dropLast ++ [l] := by
              intro ls
              induction ls with
              | nil => intro l h; simp at h
              | cons a as ihl =>
                cases as with
                | nil => intro l h; simp at h; subst h; rfl
                | cons b bs =>
                  intro l h
                  have hSub := ihl l (by simpa [List.getLast?] using h)
                  simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.cons_append]
                  exact congrArg (a :: ·) hSub
            refine ⟨pre ++ anc :: (x :: xs).dropLast, last, ?_, ?_⟩
            · rw [hAux (x :: xs) last hGL]; simp [List.append_assoc]
            · rw [hB2Tail, hIns, hGL]; rfl
      obtain ⟨preT, ancT, hPreTSplit, hAncTId⟩ := hSpanTail
      have hFullNd : ((pre ++ anc :: ins ++ suf).map Item.id).Nodup := by
        have hNdList : (list.map Item.id).Nodup := by
          obtain ⟨restL, hPL, _⟩ := flatMap_put_perm q.queues (fun xs => xs) key list list hGet
          have hNd := (hPL.map Item.id).nodup_iff.mp inv.wf.distinct
          rw [List.map_append, List.nodup_append] at hNd; exact hNd.1
        have hPreSufNd : ((pre ++ anc :: suf).map Item.id).Nodup := hSplit ▸ hNdList
        have hP : (pre ++ anc :: ins ++ suf).Perm (ins ++ (pre ++ anc :: suf)) := by
          have h1 : (pre ++ anc :: ins ++ suf).Perm (pre ++ (anc :: ins ++ suf)) := by simp [List.append_assoc]
          have h2 : (anc :: ins ++ suf).Perm (ins ++ anc :: suf) := by
            have := List.perm_middle (a := anc) (l₁ := ins) (l₂ := suf)
            simpa only [List.cons_append] using this.symm
          have h3 : (pre ++ (ins ++ anc :: suf)).Perm (ins ++ (pre ++ anc :: suf)) := by
            have := List.perm_append_comm (l₁ := pre) (l₂ := ins)
            simpa only [List.append_assoc] using List.Perm.append_right (anc :: suf) this
          exact h1.trans ((List.Perm.append_left pre h2).trans h3)
        exact (hP.map Item.id).nodup_iff.mpr (by
          rw [List.map_append]
          exact List.nodup_append.mpr ⟨hInsNd, hPreSufNd, fun a ha b hb eq => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
            exact hInsFresh x hx y (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, hSplit ▸ hy⟩) eq⟩)
      have hQ3Q : q3.queues = put q.queues key (pre ++ anc :: ins ++ [cbItem] ++ suf) := by
        have hF0 : q0.queues.find? (fun e => e.2.any (·.id == batch2.tail)) = some (key, pre ++ anc :: ins ++ suf) := by
          rw [hQ0Q]
          have hMem0 : (key, pre ++ anc :: ins ++ suf) ∈ put q.queues key (pre ++ anc :: ins ++ suf) :=
            (get_eq_some_iff_mem _ (put_keys_nodup q.queues key _ inv.wf.queueKeys) key _).mp (get_put_same ..)
          have hInFull : ancT ∈ pre ++ anc :: ins ++ suf := by rw [hPreTSplit]; simp
          cases hF : (put q.queues key (pre ++ anc :: ins ++ suf)).find? (fun e => e.2.any (·.id == batch2.tail)) with
          | none =>
            have hAny : (key, pre ++ anc :: ins ++ suf).2.any (·.id == batch2.tail) = true :=
              List.any_eq_true.mpr ⟨ancT, hInFull, by simp [hAncTId]⟩
            have hN := List.find?_eq_none.mp hF _ hMem0; dsimp only at hN; rw [hAny] at hN; exact (hN rfl).elim
          | some e2 =>
            have hE2Mem := List.mem_of_find?_eq_some hF
            rcases put_mem_nodup q.queues inv.wf.queueKeys key _ e2 hE2Mem with rfl | ⟨hOld, hNeK⟩
            · rfl
            · exfalso
              have hE2Any := List.find?_some hF
              obtain ⟨x, hx, hxId⟩ := List.any_eq_true.mp hE2Any
              have hXId := beq_iff_eq.mp hxId
              cases hIns2 : ins with
              | nil =>
                have hT : batch2.tail = batch.tail := hB2Tail.trans (by simp [hIns2])
                exact flatMap_nodup_disjoint inv.wf.queueKeys inv.wf.distinct hOld hEntryMem
                  (fun eq => hNeK (congrArg Prod.fst eq)) hx hAncIn (hXId.trans (hT.trans hAncId.symm))
              | cons y ys =>
                have hAncTInIns : ancT ∈ ins := by
                  have h1 : (pre ++ anc :: ins).getLast? = some ancT := by rw [hPreTSplit, getLast?_append_ne_nil _ (List.cons_ne_nil _ _)]; rfl
                  have h2 : (pre ++ anc :: ins).getLast? = (y :: ys).getLast? := by
                    rw [hIns2, getLast?_append_ne_nil _ (List.cons_ne_nil _ _)]; simp [List.getLast?_cons_of_ne_nil (List.cons_ne_nil y ys)]
                  rw [h2] at h1; rw [hIns2]; exact List.mem_of_getLast? h1
                exact hInsFresh ancT hAncTInIns x (List.mem_flatMap.mpr ⟨e2, hOld, hx⟩) (hAncTId.trans hXId.symm)
        have hSpanF : (pre ++ anc :: ins ++ suf).span (·.id != batch2.tail) = (preT, ancT :: suf) := by
          have hEqSp : pre ++ anc :: ins ++ suf = preT ++ ancT :: suf := by rw [hPreTSplit]; simp [List.append_assoc]
          have hPreNe : ∀ x ∈ preT, x.id ≠ batch2.tail := by
            intro x hx eq
            rw [hEqSp, List.map_append, List.map_cons, List.nodup_append] at hFullNd
            exact hFullNd.2.2 x.id (List.mem_map.mpr ⟨x, hx, rfl⟩) ancT.id (List.mem_cons_self ..) (eq.trans hAncTId.symm)
          rw [hEqSp]
          have hHas : (preT ++ ancT :: suf).any (·.id == batch2.tail) = true :=
            List.any_eq_true.mpr ⟨ancT, by simp, by simp [hAncTId]⟩
          obtain ⟨a0, s0, hAft, hA0Id, hSpEq⟩ := span_split_mem (preT ++ ancT :: suf) batch2.tail hHas
          have hNd2 : ((preT ++ ancT :: suf).map Item.id).Nodup := hEqSp ▸ hFullNd
          have hNoL : ∀ x ∈ ((preT ++ ancT :: suf).span (·.id != batch2.tail)).1, x.id ≠ batch2.tail := by
            intro x hx eq
            rw [hSpEq, List.map_append, List.map_cons, List.nodup_append] at hNd2
            exact hNd2.2.2 x.id (List.mem_map.mpr ⟨x, hx, rfl⟩) a0.id (List.mem_cons_self ..) (eq.trans hA0Id.symm)
          have hAuxSp : ∀ (l1 l2 : List Item) (x1 x2 : Item) (r1 r2 : List Item),
              l1 ++ x1 :: r1 = l2 ++ x2 :: r2 → x1.id = batch2.tail → x2.id = batch2.tail →
              (∀ u ∈ l1, u.id ≠ batch2.tail) → (∀ u ∈ l2, u.id ≠ batch2.tail) → l1 = l2 ∧ x1 = x2 ∧ r1 = r2 := by
            intro l1
            induction l1 with
            | nil =>
              intro l2 x1 x2 r1 r2 heq h1 h2 _ hn2
              cases l2 with
              | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact ⟨rfl, heq.1, heq.2⟩
              | cons b bs =>
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                exact (hn2 b (List.mem_cons_self ..) (heq.1.symm ▸ h1)).elim
            | cons a as ihl =>
              intro l2 x1 x2 r1 r2 heq h1 h2 hn1 hn2
              cases l2 with
              | nil =>
                simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                exact (hn1 a (List.mem_cons_self ..) (heq.1 ▸ h2)).elim
              | cons b bs =>
                simp only [List.cons_append, List.cons.injEq] at heq
                obtain ⟨rfl, hRest⟩ := heq
                obtain ⟨hl, hx, hr⟩ := ihl bs x1 x2 r1 r2 hRest h1 h2
                  (fun u hu => hn1 u (List.mem_cons_of_mem a hu))
                  (fun u hu => hn2 u (List.mem_cons_of_mem a hu))
                exact ⟨congrArg (a :: ·) hl, hx, hr⟩
          obtain ⟨h1, h2, h3⟩ := hAuxSp _ _ a0 ancT s0 suf hSpEq.symm hA0Id hAncTId hNoL hPreNe
          exact Prod.ext h1 (by rw [hAft, h2, h3])
        dsimp only [q3]
        rw [hScEq]; unfold insertAfter; rw [hF0]; dsimp only; rw [hSpanF]
        change put q0.queues key (preT ++ [ancT] ++ [cbItem] ++ suf) = _
        rw [hQ0Q, put_put_same, ← hPreTSplit]
      have hQ3J : q3.jobs = q.jobs.filter (·.id != job.id) := by
        dsimp only [q3]; rw [hScEq]; unfold insertAfter; cases q0.queues.find? _ <;> exact hQ0J
      have hCP3 : CtxPres q q3 := by
        have hC0 : CtxPres q q0 := ctxPres_trans hCP2 (ctxPres_of_structSame hScSS)
        have hC1 : CtxPres q0 q3 := by
          dsimp only [q3]; rw [hScEq]; unfold insertAfter
          cases q0.queues.find? _ with
          | none => exact ctxPres_refl q0
          | some _ => exact ⟨Nat.le_add_right _ _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
        exact ctxPres_trans hC0 hC1
      have hCbItemFresh : ∀ it ∈ q.allItems, cbItem.id ≠ it.id := by
        intro it hit eq
        have hLt : it.id < q.nextId := inv.wf.idBound it hit
        have hGe : q.nextId ≤ q0.nextId := (ctxPres_trans hCP2 (ctxPres_of_structSame hScSS)).1
        have hEqId : q0.nextId = it.id := eq
        omega
      have hMSet : MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) := by
        have hOutEq : out = changePhase q3 job.prepared.parent.id .continued := by simp [out, hBgF]
        rw [hOutEq]
        refine queueElems_source_finish inv.wf inv.cb hMem hWork hGet hSplit hAncId hQ3Q hQ3J hCP3
          hInsNoCb ⟨rfl, rfl, .sourceComplete job.prepared.client, rfl⟩ ?_ ?_ hDepthLt
        · intro x hx it hit
          rcases List.mem_append.mp hx with hI | hCb
          · exact hInsFresh x hI it hit
          · simp only [List.mem_singleton] at hCb; subst hCb; exact hCbItemFresh it hit
        · intro x hx
          have hCtxEq : q3.contexts = q2.contexts := by
            have h1 : q3.contexts = q0.contexts := by dsimp only [q3]; rw [hScEq]; unfold insertAfter; cases q0.queues.find? _ <;> rfl
            exact h1.trans hScSS.contexts
          exact ⟨(hInsOk x hx).1, fun cmd _ => by
            have hC : contextAt q3 x.context = contextAt q2 x.context := by unfold contextAt; rw [hCtxEq]
            rw [hC]; exact globalTierOf_congr (hInsOk x hx).2.1 (hInsOk x hx).2.2.1⟩
      have hOpen3 : ∀ k, q3.openSources k = q.openSources k := fun k => by
        unfold QueueData.openSources QueueData.allItems
        rw [hQ3J, hQ3Q]
        obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm q.queues (fun xs => xs) key list (pre ++ anc :: ins ++ [cbItem] ++ suf) hGet
        change q1.jobs.countP (sourceJobFor k) +
            ((put q.queues key (pre ++ anc :: ins ++ [cbItem] ++ suf)).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
          q.jobs.countP (sourceJobFor k) + (q.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
        rw [hP2.countP_eq, hP1.countP_eq]
        have hInsC0 : ins.countP (sourceCallbackFor k) = 0 := List.countP_eq_zero.mpr (fun x hx => by
          have hNC := hInsNoCb x hx
          unfold isSourceCompleteCb at hNC
          unfold sourceCallbackFor
          cases hb : x.body with
          | command _ => simp
          | callback cb =>
            cases cb with
            | sourceComplete _ => simp [hb] at hNC
            | _ => simp)
        have hEqJ := hCountJ k
        have hCbMatch : sourceCallbackFor k cbItem = sourceJobFor k job := by
          unfold sourceCallbackFor sourceJobFor; rw [hWork]
        have hS1 : (pre ++ anc :: ins ++ [cbItem] ++ suf).countP (sourceCallbackFor k) =
            list.countP (sourceCallbackFor k) + (if sourceJobFor k job then 1 else 0) := by
          rw [hSplit]
          simp only [List.countP_append, List.countP_cons, hInsC0, hCbMatch, List.countP_nil]
          omega
        simp only [List.countP_append, hS1]; omega
      have hQ3Cap : q3.capture = q.capture := by
        have h1 : q3.capture = q0.capture := by dsimp only [q3]; rw [hScEq]; unfold insertAfter; cases q0.queues.find? _ <;> rfl
        exact h1.trans (hScCap.trans hQ2Cap)
      have hQ3CtxEq : q3.contexts = q2.contexts := by
        have h1 : q3.contexts = q0.contexts := by dsimp only [q3]; rw [hScEq]; unfold insertAfter; cases q0.queues.find? _ <;> rfl
        exact h1.trans hScSS.contexts
      have hQ3NidGe : q2.nextId ≤ q3.nextId := by
        have h1 : q0.nextId ≤ q3.nextId := by
          dsimp only [q3]; rw [hScEq]; unfold insertAfter
          cases q0.queues.find? _ with
          | none => exact Nat.le_refl _
          | some _ => exact Nat.le_add_right _ _
        exact hScSS.nextId ▸ h1
      have hQ3SubItems : ∀ it ∈ q3.allItems, it ∈ q.allItems ∨ it ∈ ins ∨ it = cbItem := by
        intro it hit
        rw [QueueData.allItems, hQ3Q] at hit
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        rcases put_mem_nodup q.queues inv.wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
        · rcases List.mem_append.mp hIt with h123 | h4
          · rcases List.mem_append.mp h123 with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact Or.inl (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, by rw [hSplit]; exact List.mem_append_left _ h1⟩)
              · rcases List.mem_cons.mp h2 with rfl | hI
                · exact Or.inl (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, hAncIn⟩)
                · exact Or.inr (Or.inl hI)
            · simp only [List.mem_singleton] at h3; exact Or.inr (Or.inr h3)
          · exact Or.inl (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc h4)⟩)
        · exact Or.inl (List.mem_flatMap.mpr ⟨e, hOld, hIt⟩)
      have hCb3 : CtxBound q3 := by
        refine ⟨fun e he => Nat.lt_of_lt_of_le (hCb2.keys e (hQ3CtxEq ▸ he)) hQ3NidGe, fun it hit => ?_⟩
        rcases hQ3SubItems it hit with hOld | hI | rfl
        · exact Nat.lt_of_lt_of_le (inv.cb.items it hOld) hCP3.1
        · have hIn2 : it ∈ q2.allItems := by
            rw [QueueData.allItems, hQ2Q]
            have hMem2 : (key, pre ++ anc :: ins ++ suf) ∈ put q.queues key (pre ++ anc :: ins ++ suf) :=
              (get_eq_some_iff_mem _ (put_keys_nodup q.queues key _ inv.wf.queueKeys) key _).mp (get_put_same ..)
            exact List.mem_flatMap.mpr ⟨_, hMem2, List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem anc hI))⟩
          exact Nat.lt_of_lt_of_le (hCb2.items it hIn2) hQ3NidGe
        · have hNid3 : q0.nextId + 1 ≤ q3.nextId := by
            dsimp only [q3]
            rw [hScEq]; unfold insertAfter
            cases hF : q0.queues.find? (fun e => e.2.any (·.id == batch2.tail)) with
            | none =>
              have hMem0 : (key, pre ++ anc :: ins ++ suf) ∈ q0.queues := by
                rw [hQ0Q]; exact (get_eq_some_iff_mem _ (put_keys_nodup q.queues key _ inv.wf.queueKeys) key _).mp (get_put_same ..)
              have hInFull : ancT ∈ pre ++ anc :: ins ++ suf := by rw [hPreTSplit]; simp
              have hAny : (key, pre ++ anc :: ins ++ suf).2.any (·.id == batch2.tail) = true :=
                List.any_eq_true.mpr ⟨ancT, hInFull, by simp [hAncTId]⟩
              have hN := List.find?_eq_none.mp hF _ hMem0; dsimp only at hN; rw [hAny] at hN; exact (hN rfl).elim
            | some _ => change q0.nextId + 1 ≤ q0.nextId + 1; exact Nat.le_refl _
          change 0 < q3.nextId; omega
      have hNoErr3 : NoClientlessParseError q3 := by
        intro it hit msg hB
        rcases hQ3SubItems it hit with hOld | hI | rfl
        · rw [hQ3Cap]; exact inv.noClientlessErr it hOld msg hB
        · exact ((hInsOk it hI).2.2.2.2 msg hB).elim
        · cases hB
      have hCmds3 : ∀ it ∈ q3.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q3 it.context) c := by
        intro it hit c hB
        rcases hQ3SubItems it hit with hOld | hI | rfl
        · obtain ⟨hNH, _, hFmt⟩ := hCP3.2 it.context (inv.cb.items it hOld)
          exact (cmdInGraph_congr hNH hFmt).mpr (inv.cmdsOk it hOld c hB)
        · have hC : contextAt q3 it.context = contextAt q2 it.context := by unfold contextAt; rw [hQ3CtxEq]
          rw [hC]; exact (hInsOk it hI).2.2.2.1 c hB
        · cases hB
      have hJobs3 : ∀ j ∈ q3.jobs, JobOk p hooks calls q3 j := by
        intro j hj
        have hj1 : j ∈ q.jobs.filter (·.id != job.id) := hQ3J ▸ hj
        have hjQ : j ∈ q.jobs := hQ1SubJ j hj1
        obtain ⟨hJC, hJS⟩ := inv.jobsOk j hjQ
        refine ⟨fun v hv => ?_, fun b hb => ?_⟩
        · obtain ⟨hBg, hBlk, hVal⟩ := hJC v hv
          obtain ⟨hNH, _, hFmt⟩ := hCP3.2 j.prepared.parent.context (ctxBound_of_get_isSome inv.cb (inv.wf.jobContexts j hjQ hBg))
          exact ⟨hBg, hBlk, (valCmdsOk_congr (fun c => cmdInGraphFlat_congr hNH hFmt) v).mpr hVal⟩
        · obtain ⟨hBg, hTail⟩ := hJS b hb
          refine ⟨hBg, fun it hit hItId => ?_⟩
          obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := inv.wf.sourceJobs j hjQ b hb
          have hTInQ : t ∈ q.allItems := List.mem_flatMap.mpr ⟨e, hE, hT⟩
          rcases hQ3SubItems it hit with hOld | hI | rfl
          · obtain ⟨hNH1, hGH1, _⟩ := hCP3.2 it.context (inv.cb.items it hOld)
            obtain ⟨hNH2, hGH2, _⟩ := hCP3.2 j.prepared.parent.context (ctxBound_of_get_isSome inv.cb (inv.wf.jobContexts j hjQ hBg))
            obtain ⟨hEq1, hEq2⟩ := hTail it hOld hItId
            exact ⟨by rw [hNH1, hNH2, hEq1], by rw [hGH1, hGH2, hEq2]⟩
          · exact (hInsFresh it hI t hTInQ (hItId.trans hTid.symm)).elim
          · exact (hCbItemFresh t hTInQ (hItId.trans hTid.symm)).elim
      have hOutEq : out = changePhase q3 job.prepared.parent.id .continued := by simp [out, hBgF]
      have hOpenOut : ∀ k, out.openSources k = q.openSources k := fun k => by
        rw [hOutEq, ← hOpen3 k]
        unfold QueueData.openSources QueueData.allItems
        congr 1
        have hAux : ∀ (qs : List (Option Nat × List Item)),
            ((qs.map fun (k0, xs) => (k0, xs.map fun it => if it.id == job.prepared.parent.id then { it with phase := .continued } else it)).flatMap Prod.snd).countP (sourceCallbackFor k) =
              (qs.flatMap Prod.snd).countP (sourceCallbackFor k) := by
          intro qs
          induction qs with
          | nil => rfl
          | cons r rs ih =>
            obtain ⟨k0, xs⟩ := r
            simp only [List.map_cons, List.flatMap_cons, List.countP_append, ih]
            congr 1
            induction xs with
            | nil => rfl
            | cons x xs' ihx =>
              simp only [List.map_cons, List.countP_cons, ihx]
              congr 1; split <;> rfl
        exact hAux q3.queues
      have hPendOut : PendingHooksOk StateOk out := by
        unfold PendingHooksOk
        have hP3 : q3.pendingHooks = q.pendingHooks :=
          (sourceCompleted_pendingHooks p st q2 job.prepared batch2.tail batch2.failed job.prepared.parent.client hQ2Cfg).trans hQ2Pend
        rw [hOutEq]; exact hP3 ▸ inv.pendingHooksOk
      refine ⟨hMSet, hWfOut, hCfgOut.trans hFinished.symm, hOutEq ▸ ctxBound_changePhase hCb3 _ .continued, inv.stateOk, hPendOut, inv.clientsLe,
        fun cid hPos => inv.openClients cid (hOpenOut _ ▸ hPos),
        fun k => hOpenOut k ▸ inv.openLe k, ?_, ?_, ?_, scanInv_startScan _⟩
      · rw [hOutEq]; intro it hit msg hB
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hBE : o.body = it.body := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        have hClE : o.client = it.client := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        exact hClE ▸ hNoErr3 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) msg (hBE.trans hB)
      · rw [hOutEq]; intro it hit c hB
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hBE : o.body = it.body := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        have hCE : o.context = it.context := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        exact hCE ▸ hCmds3 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) c (hBE.trans hB)
      · rw [hOutEq]; intro j hj
        obtain ⟨hJC, hJS⟩ := hJobs3 j hj
        refine ⟨hJC, fun b hb => ⟨(hJS b hb).1, fun it hit hItId => ?_⟩⟩
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hIdE : o.id = it.id := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        have hCE : o.context = it.context := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        exact hCE ▸ (hJS b hb).2 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) (hIdE.trans hItId)
    have hFinishStartup : ∀ (q2 : QueueData) (batch2 : SourceBatch) (ins : List Item),
        finished = false →
        q2.queues = put q.queues key (pre ++ anc :: ins ++ suf) →
        q2.jobs = q.jobs.filter (·.id != job.id) →
        q2.cfgFinished = finished → q2.capture = q.capture → q2.pendingHooks = q.pendingHooks →
        CtxPres q q2 → CtxBound q2 →
        (∀ x ∈ ins, isSourceCompleteCb x = false) →
        (∀ x ∈ ins, ∀ it ∈ q.allItems, x.id ≠ it.id) →
        (∀ x ∈ ins, x.phase = .fresh ∧
          (contextAt q2 x.context).noHooks = (contextAt q job.prepared.parent.context).noHooks ∧
          (contextAt q2 x.context).globalHook = (contextAt q job.prepared.parent.context).globalHook ∧
          (∀ cmd, x.body = .command cmd → CmdInGraph p hooks calls (contextAt q2 x.context) cmd) ∧
          (∀ msg, x.body ≠ .callback (.parseError msg false))) →
        let q3 := sourceCompleted p st q2 job.prepared batch2.tail batch2.failed job.prepared.parent.client
        let out := if job.background then q3 else changePhase q3 job.prepared.parent.id .continued
        out.WellFormed (addSourceSurplus surplus job.prepared.client) →
        out.cfgFinished = finished →
        QueuePhaseLt finished maxClients (ctxRankOf hooks rank) out q (addSourceSurplus surplus job.prepared.client) surplus ∧
        TermInv (surplus := addSourceSurplus surplus job.prepared.client) (finished := finished)
          StateOk p hooks calls maxClients ⟨st, out⟩ (startScan st) := by
      intro q2 batch2 ins hStartup hQ2Q hQ2J hQ2Cfg hQ2Cap hQ2Pend hCP2 hCb2 hInsNoCb hInsFresh hInsOk q3 out hWfOut hCfgOut
      have hQ3 : q3 = q2 := by simp [q3, sourceCompleted, hQ2Cfg, hStartup]
      have hOutEq : out = changePhase q2 job.prepared.parent.id .continued := by simp [out, hBgF, hQ3]
      have hRank : QueuePhaseLt finished maxClients (ctxRankOf hooks rank) out q (addSourceSurplus surplus job.prepared.client) surplus := by
        simp only [QueuePhaseLt, hStartup, Bool.false_eq_true, ↓reduceIte]
        refine Or.inr ⟨?_, Or.inl ?_⟩
        · apply startupReadBudget_eq
          intro k
          rw [hOutEq]
          change q2.jobs.countP (sourceJobFor k) + addSourceSurplus surplus job.prepared.client k = _
          rw [hQ2J]
          have hCount := hCountJ k
          change (q.jobs.filter (·.id != job.id)).countP (sourceJobFor k) + _ = _ at hCount
          have hFor : sourceJobFor k job = (job.prepared.client == k) := by unfold sourceJobFor; rw [hWork]
          rw [hFor] at hCount
          unfold addSourceSurplus
          omega
        · rw [hOutEq]
          unfold startupSourceWork
          change (q2.jobs.map sourceJobWork).sum < _
          rw [hQ2J]
          have remove := sourceWork_remove (jobs := q.jobs) hMem
          have positive : 0 < sourceJobWork job := by simp [sourceJobWork, hWork]
          omega
      have hSubItems : ∀ it ∈ q2.allItems, it ∈ q.allItems ∨ it ∈ ins := by
        intro it hit
        rw [QueueData.allItems, hQ2Q] at hit
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        rcases put_mem_nodup q.queues inv.wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
        · rcases List.mem_append.mp hIt with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact Or.inl (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, by rw [hSplit]; exact List.mem_append_left _ h1⟩)
            · rcases List.mem_cons.mp h2 with rfl | hI
              · exact Or.inl (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, hAncIn⟩)
              · exact Or.inr hI
          · exact Or.inl (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc h3)⟩)
        · exact Or.inl (List.mem_flatMap.mpr ⟨e, hOld, hIt⟩)
      have hOpen : ∀ k, out.openSources k ≤ q.openSources k := by
        intro k
        rw [hOutEq, openSources_changePhase]
        unfold QueueData.openSources QueueData.allItems
        rw [hQ2J, hQ2Q]
        obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm q.queues (fun xs => xs) key list (pre ++ anc :: ins ++ suf) hGet
        change q1.jobs.countP (sourceJobFor k) +
            ((put q.queues key (pre ++ anc :: ins ++ suf)).flatMap (fun e => e.2)).countP (sourceCallbackFor k) ≤
          q.jobs.countP (sourceJobFor k) + (q.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
        rw [hP2.countP_eq, hP1.countP_eq]
        have hNoCb : ins.countP (sourceCallbackFor k) = 0 := List.countP_eq_zero.mpr (fun x hx => by
          have nonSource := hInsNoCb x hx
          cases body : x.body with
          | command _ => simp [sourceCallbackFor, body]
          | callback cb =>
            cases cb with
            | sourceComplete _ => simp [isSourceCompleteCb, body] at nonSource
            | _ => simp [sourceCallbackFor, body])
        have hInsCount : (pre ++ anc :: ins ++ suf).countP (sourceCallbackFor k) = list.countP (sourceCallbackFor k) := by
          rw [hSplit]
          simp only [List.countP_append, List.countP_cons, hNoCb]; omega
        have hCount := hCountJ k
        simp only [List.countP_append, hInsCount]
        omega
      have hNoErr3 : NoClientlessParseError q2 := by
        intro it hit msg hB
        rcases hSubItems it hit with old | new
        · rw [hQ2Cap]; exact inv.noClientlessErr it old msg hB
        · exact ((hInsOk it new).2.2.2.2 msg hB).elim
      have hCmds3 : ∀ it ∈ q2.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q2 it.context) c := by
        intro it hit c hB
        rcases hSubItems it hit with old | new
        · obtain ⟨hNH, _, hFmt⟩ := hCP2.2 it.context (inv.cb.items it old)
          exact (cmdInGraph_congr hNH hFmt).mpr (inv.cmdsOk it old c hB)
        · exact (hInsOk it new).2.2.2.1 c hB
      have hJobs3 : ∀ j ∈ q2.jobs, JobOk p hooks calls q2 j := by
        intro j hj
        have hjQ : j ∈ q.jobs := hQ1SubJ j (show j ∈ q.jobs.filter (·.id != job.id) from hQ2J ▸ hj)
        obtain ⟨hJC, hJS⟩ := inv.jobsOk j hjQ
        refine ⟨fun v hv => ?_, fun b hb => ?_⟩
        · obtain ⟨hBg, hBlk, hVal⟩ := hJC v hv
          obtain ⟨hNH, _, hFmt⟩ := hCP2.2 j.prepared.parent.context (ctxBound_of_get_isSome inv.cb (inv.wf.jobContexts j hjQ hBg))
          exact ⟨hBg, hBlk, (valCmdsOk_congr (fun c => cmdInGraphFlat_congr hNH hFmt) v).mpr hVal⟩
        · obtain ⟨hBg, hTail⟩ := hJS b hb
          refine ⟨hBg, fun it hit hItId => ?_⟩
          obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := inv.wf.sourceJobs j hjQ b hb
          have hTInQ : t ∈ q.allItems := List.mem_flatMap.mpr ⟨e, hE, hT⟩
          rcases hSubItems it hit with old | new
          · obtain ⟨hNH1, hGH1, _⟩ := hCP2.2 it.context (inv.cb.items it old)
            obtain ⟨hNH2, hGH2, _⟩ := hCP2.2 j.prepared.parent.context (ctxBound_of_get_isSome inv.cb (inv.wf.jobContexts j hjQ hBg))
            obtain ⟨hEq1, hEq2⟩ := hTail it old hItId
            exact ⟨by rw [hNH1, hNH2, hEq1], by rw [hGH1, hGH2, hEq2]⟩
          · exact (hInsFresh it new t hTInQ (hItId.trans hTid.symm)).elim
      have hPendOut : PendingHooksOk StateOk out := by
        unfold PendingHooksOk
        rw [hOutEq]
        exact hQ2Pend ▸ inv.pendingHooksOk
      refine ⟨hRank, hWfOut, hCfgOut, hOutEq ▸ ctxBound_changePhase hCb2 _ .continued, inv.stateOk, hPendOut, inv.clientsLe,
        fun cid hPos => inv.openClients cid (Nat.lt_of_lt_of_le hPos (hOpen _)),
        fun k => Nat.le_trans (hOpen k) (inv.openLe k), ?_, ?_, ?_, scanInv_startScan _⟩
      · rw [hOutEq]; intro it hit msg hB
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hBE : o.body = it.body := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        have hClE : o.client = it.client := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        exact hClE ▸ hNoErr3 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) msg (hBE.trans hB)
      · rw [hOutEq]; intro it hit c hB
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hBE : o.body = it.body := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        have hCE : o.context = it.context := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        exact hCE ▸ hCmds3 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) c (hBE.trans hB)
      · rw [hOutEq]; intro j hj
        obtain ⟨hJC, hJS⟩ := hJobs3 j hj
        refine ⟨hJC, fun b hb => ⟨(hJS b hb).1, fun it hit hItId => ?_⟩⟩
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hIdE : o.id = it.id := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        have hCE : o.context = it.context := by by_cases hC : (o.id == job.prepared.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
        exact hCE ▸ (hJS b hb).2 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) (hIdE.trans hItId)
    cases hFiles : batch.files with
    | nil =>
      have hRan : completeJob p st q job = .ok (if job.background then sourceCompleted p st q1 job.prepared batch.tail batch.failed job.prepared.parent.client
          else changePhase (sourceCompleted p st q1 job.prepared batch.tail batch.failed job.prepared.parent.client) job.prepared.parent.id .continued) := by
        unfold completeJob; rw [hWork]; dsimp only; rw [hFiles]; rfl
      obtain ⟨hWfOut, hCfgOut⟩ := completeJob_wf_phase inv.wf p st job hMem _ hRan
      have hQ1Put : q1.queues = put q.queues key (pre ++ anc :: [] ++ suf) := by
        have hEq : pre ++ anc :: [] ++ suf = list := by rw [hSplit]; simp [List.append_assoc]
        rw [hEq, put_get_same q.queues key list hGet]
      cases phase : finished with
      | true =>
        have cfg : q.cfgFinished = true := inv.cfg.trans phase
        have same : completeJobSurplus q job surplus = surplus := by simp [completeJobSurplus, hWork, hFiles, cfg]
        rw [same] at hWfOut
        obtain ⟨hRank, hInv⟩ := hFinishSrc q1 batch [] phase hQ1Put rfl cfg rfl rfl (ctxPres_refl q) hCb1 rfl
          (fun _ h => by cases h) List.nodup_nil (fun _ h => by cases h) (fun _ h => by cases h) hWfOut (hCfgOut.trans cfg)
        rw [same]
        exact ⟨_, hRan, by simpa [QueuePhaseLt, phase] using hRank, phase ▸ hInv⟩
      | false =>
        have cfg : q.cfgFinished = false := inv.cfg.trans phase
        have same : completeJobSurplus q job surplus = addSourceSurplus surplus job.prepared.client := by
          simp [completeJobSurplus, hWork, hFiles, cfg]
        rw [same] at hWfOut
        rw [same]
        refine ⟨_, hRan, ?_⟩
        simpa only [phase] using hFinishStartup q1 batch [] phase hQ1Put rfl inv.cfg rfl rfl (ctxPres_refl q) hCb1
          (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) hWfOut (hCfgOut.trans inv.cfg)
    | cons path rest =>
      obtain ⟨q2, batch2, ins, hCSF, hQ2Q, hQ2J, hQ2Cfg, hQ2Cap, hQ2Pend, hCP2, hCb2, hB2Tail, hB2F, _, _,
        hInsNoCb, hInsNd, hInsFresh, hInsOk⟩ := completeSourceFile_spec inp inv.stateOk inv.wf inv.cb hMem hWork rfl
          hGet hSplit hAncId (inv.jobsOk job hMem) path
      cases hRest : rest with
      | nil =>
        have hRan : completeJob p st q job = .ok (if job.background then sourceCompleted p st q2 job.prepared batch2.tail batch2.failed job.prepared.parent.client
            else changePhase (sourceCompleted p st q2 job.prepared batch2.tail batch2.failed job.prepared.parent.client) job.prepared.parent.id .continued) := by
          unfold completeJob; rw [hWork]; dsimp only; rw [hFiles, hRest]
          change (completeSourceFile p st job.prepared q1 batch path).bind _ = _
          rw [hCSF]; rfl
        obtain ⟨hWfOut, hCfgOut⟩ := completeJob_wf_phase inv.wf p st job hMem _ hRan
        cases phase : finished with
        | true =>
          have cfg : q.cfgFinished = true := inv.cfg.trans phase
          have same : completeJobSurplus q job surplus = surplus := by simp [completeJobSurplus, hWork, hFiles, hRest, cfg]
          rw [same] at hWfOut
          obtain ⟨hRank, hInv⟩ := hFinishSrc q2 batch2 ins phase hQ2Q hQ2J (hQ2Cfg.trans cfg) hQ2Cap hQ2Pend hCP2 hCb2
            hB2Tail hInsNoCb hInsNd hInsFresh hInsOk hWfOut (hCfgOut.trans cfg)
          rw [same]
          exact ⟨_, hRan, by simpa [QueuePhaseLt, phase] using hRank, phase ▸ hInv⟩
        | false =>
          have cfg : q.cfgFinished = false := inv.cfg.trans phase
          have same : completeJobSurplus q job surplus = addSourceSurplus surplus job.prepared.client := by
            simp [completeJobSurplus, hWork, hFiles, hRest, cfg]
          rw [same] at hWfOut
          rw [same]
          refine ⟨_, hRan, ?_⟩
          simpa only [phase] using hFinishStartup q2 batch2 ins phase hQ2Q hQ2J (hQ2Cfg.trans inv.cfg) hQ2Cap hQ2Pend hCP2 hCb2
            hInsNoCb hInsFresh hInsOk hWfOut (hCfgOut.trans inv.cfg)
      | cons r0 rs0 =>
        let newJob : Job := { job with work := .source { batch2 with files := r0 :: rs0 } }
        let out : QueueData := { q2 with jobs := q2.jobs ++ [newJob] }
        have hRan : completeJob p st q job = .ok out := by
          unfold completeJob; rw [hWork]; dsimp only; rw [hFiles, hRest]
          change (completeSourceFile p st job.prepared q1 batch path).bind _ = _
          rw [hCSF]; rfl
        obtain ⟨hWfOut, hCfgOut⟩ := completeJob_wf_phase inv.wf p st job hMem out hRan
        have same : completeJobSurplus q job surplus = surplus := by simp [completeJobSurplus, hWork, hFiles, hRest]
        rw [same] at hWfOut
        let jobStd : Job := { job with work := .source { batch with files := r0 :: rs0, tail := (ins.getLast?.map Item.id).getD batch.tail } }
        let outStd : QueueData := { q2 with jobs := q2.jobs ++ [jobStd] }
        have hMSetStd : MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) outStd) (queueElems M (ctxRankOf hooks rank) q) :=
          queueElems_source_requeue inv.wf inv.cb hMem hWork hGet hSplit hAncId hQ2Q hQ2J hCP2
            hInsNoCb hInsNd hInsFresh (fun x hx => ⟨(hInsOk x hx).1, fun _ _ => globalTierOf_congr (hInsOk x hx).2.1 (hInsOk x hx).2.2.1⟩)
            (by rw [hFiles, hRest]; simp) hDepthLt
        have hOutEqStd : queueElems M (ctxRankOf hooks rank) out = queueElems M (ctxRankOf hooks rank) outStd := by
          unfold queueElems
          congr 1
          · apply flatMap_congr; intro e _
            apply queueListElems_congr
            · intro _ x suf _ _ _
              unfold itemDepth; congr 1
              change sourceJobsCovering (q2.jobs ++ [newJob]) _ = sourceJobsCovering (q2.jobs ++ [jobStd]) _
              rw [sourceJobsCovering_append, sourceJobsCovering_append]; congr 1
              simp [sourceJobsCovering, newJob, jobStd, hB2Tail]
            · intro _ _ _ _; exact ⟨rfl, rfl⟩
          · change (q2.jobs ++ [newJob]).map (jobElem M (ctxRankOf hooks rank) out) =
                (q2.jobs ++ [jobStd]).map (jobElem M (ctxRankOf hooks rank) outStd)
            rw [List.map_append, List.map_append]
            congr 1
            simp [jobElem, newJob, jobStd, sourceJobDepth, hB2Tail, out, outStd, contextAt]
        have hOpenOut : ∀ k, out.openSources k = q.openSources k := fun k => by
          unfold QueueData.openSources QueueData.allItems
          change (q2.jobs ++ [newJob]).countP (sourceJobFor k) + (q2.queues.flatMap Prod.snd).countP (sourceCallbackFor k) = _
          rw [List.countP_append, List.countP_singleton, hQ2J, hQ2Q]
          obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm q.queues (fun xs => xs) key list (pre ++ anc :: ins ++ suf) hGet
          change q1.jobs.countP (sourceJobFor k) + (if sourceJobFor k newJob then 1 else 0) +
              ((put q.queues key (pre ++ anc :: ins ++ suf)).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
            q.jobs.countP (sourceJobFor k) + (q.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
          rw [hP2.countP_eq, hP1.countP_eq]
          have hInsC0 : ins.countP (sourceCallbackFor k) = 0 := List.countP_eq_zero.mpr (fun x hx => by
            have hNC := hInsNoCb x hx
            unfold isSourceCompleteCb at hNC
            unfold sourceCallbackFor
            cases hb : x.body with
            | command _ => simp
            | callback cb =>
              cases cb with
              | sourceComplete _ => simp [hb] at hNC
              | _ => simp)
          have hS1 : (pre ++ anc :: ins ++ suf).countP (sourceCallbackFor k) = list.countP (sourceCallbackFor k) := by
            rw [hSplit]; simp only [List.countP_append, List.countP_cons, hInsC0]; omega
          have hMatchJ : sourceJobFor k newJob = sourceJobFor k job := by
            unfold sourceJobFor; rw [hWork]
          have hEqJ := hCountJ k
          simp only [List.countP_append, hS1, hMatchJ]; omega
        have hOutSubItems : ∀ it ∈ out.allItems, it ∈ q.allItems ∨ it ∈ ins := by
          intro it hit
          change it ∈ q2.allItems at hit
          rw [QueueData.allItems, hQ2Q] at hit
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          rcases put_mem_nodup q.queues inv.wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
          · rcases List.mem_append.mp hIt with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact Or.inl (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, by rw [hSplit]; exact List.mem_append_left _ h1⟩)
              · rcases List.mem_cons.mp h2 with rfl | hI
                · exact Or.inl (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, hAncIn⟩)
                · exact Or.inr hI
            · exact Or.inl (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc h3)⟩)
          · exact Or.inl (List.mem_flatMap.mpr ⟨e, hOld, hIt⟩)
        have hRank : QueuePhaseLt finished maxClients (ctxRankOf hooks rank) out q surplus surplus := by
          cases phase : finished with
          | true =>
            change MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧ _
            exact ⟨hOutEqStd ▸ hMSetStd, rfl⟩
          | false =>
            simp only [QueuePhaseLt, phase, Bool.false_eq_true, ↓reduceIte]
            refine Or.inr ⟨?_, Or.inl ?_⟩
            · apply startupReadBudget_eq
              intro k
              change (q2.jobs ++ [newJob]).countP (sourceJobFor k) + surplus k = _
              rw [hQ2J, List.countP_append, List.countP_singleton]
              have hFor : sourceJobFor k newJob = sourceJobFor k job := by unfold sourceJobFor; rw [hWork]
              rw [hFor]
              exact congrArg (· + surplus k) (hCountJ k)
            · unfold startupSourceWork
              change ((q2.jobs ++ [newJob]).map sourceJobWork).sum < _
              rw [hQ2J, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
              have remove := sourceWork_remove (jobs := q.jobs) hMem
              have smaller : sourceJobWork newJob < sourceJobWork job := by simp [sourceJobWork, newJob, hWork, hFiles, hRest]
              exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left smaller _) remove
        rw [same]
        refine ⟨out, hRan, hRank, hWfOut, hCfgOut.trans inv.cfg, ⟨hCb2.keys, hCb2.items⟩, inv.stateOk,
          (by unfold PendingHooksOk; change ∀ ev ∈ q2.pendingHooks.getD [], _; rw [hQ2Pend]; exact inv.pendingHooksOk), inv.clientsLe,
          fun cid hPos => inv.openClients cid (hOpenOut _ ▸ hPos),
          fun k => hOpenOut k ▸ inv.openLe k, ?_, ?_, ?_, scanInv_startScan _⟩
        · intro it hit msg hB
          rcases hOutSubItems it hit with hOld | hI
          · change q2.capture = true ∨ _; rw [hQ2Cap]; exact inv.noClientlessErr it hOld msg hB
          · exact ((hInsOk it hI).2.2.2.2 msg hB).elim
        · intro it hit c hB
          rcases hOutSubItems it hit with hOld | hI
          · obtain ⟨hNH, _, hFmt⟩ := hCP2.2 it.context (inv.cb.items it hOld)
            exact (cmdInGraph_congr hNH hFmt).mpr (inv.cmdsOk it hOld c hB)
          · exact (hInsOk it hI).2.2.2.1 c hB
        · intro j hj
          change j ∈ q2.jobs ++ [newJob] at hj
          rcases List.mem_append.mp hj with hOldJ | hNewJ
          · have hj1 : j ∈ q.jobs.filter (·.id != job.id) := hQ2J ▸ hOldJ
            have hjQ : j ∈ q.jobs := hQ1SubJ j hj1
            obtain ⟨hJC, hJS⟩ := inv.jobsOk j hjQ
            refine ⟨fun v hv => ?_, fun b hb => ?_⟩
            · obtain ⟨hBg, hBlk, hVal⟩ := hJC v hv
              obtain ⟨hNH, _, hFmt⟩ := hCP2.2 j.prepared.parent.context (ctxBound_of_get_isSome inv.cb (inv.wf.jobContexts j hjQ hBg))
              exact ⟨hBg, hBlk, (valCmdsOk_congr (fun c => cmdInGraphFlat_congr hNH hFmt) v).mpr hVal⟩
            · obtain ⟨hBg, hTail⟩ := hJS b hb
              refine ⟨hBg, fun it hit hItId => ?_⟩
              obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := inv.wf.sourceJobs j hjQ b hb
              have hTInQ : t ∈ q.allItems := List.mem_flatMap.mpr ⟨e, hE, hT⟩
              rcases hOutSubItems it hit with hOld | hI
              · obtain ⟨hNH1, hGH1, _⟩ := hCP2.2 it.context (inv.cb.items it hOld)
                obtain ⟨hNH2, hGH2, _⟩ := hCP2.2 j.prepared.parent.context (ctxBound_of_get_isSome inv.cb (inv.wf.jobContexts j hjQ hBg))
                obtain ⟨hEq1, hEq2⟩ := hTail it hOld hItId
                exact ⟨by change (contextAt q2 it.context).noHooks = (contextAt q2 j.prepared.parent.context).noHooks; rw [hNH1, hNH2, hEq1],
                  by change (contextAt q2 it.context).globalHook = (contextAt q2 j.prepared.parent.context).globalHook; rw [hGH1, hGH2, hEq2]⟩
              · exact (hInsFresh it hI t hTInQ (hItId.trans hTid.symm)).elim
          · simp only [List.mem_singleton] at hNewJ; subst hNewJ
            refine ⟨(fun _ h => by cases h), fun b hb => ?_⟩
            simp only [newJob, Work.source.injEq] at hb; subst hb
            refine ⟨hBgF, fun it hit hItId => ?_⟩
            obtain ⟨hNHP, hGHP, _⟩ := hCP2.2 job.prepared.parent.context (ctxBound_of_get_isSome inv.cb (inv.wf.jobContexts job hMem hBgF))
            rcases hOutSubItems it hit with hOld | hI
            · cases hIns2 : ins with
              | nil =>
                have hT : batch2.tail = batch.tail := hB2Tail.trans (by simp [hIns2])
                obtain ⟨hNH1, hGH1, _⟩ := hCP2.2 it.context (inv.cb.items it hOld)
                obtain ⟨hEq1, hEq2⟩ := (inv.jobsOk job hMem).2 batch hWork |>.2 it hOld (hItId.trans hT)
                exact ⟨by change (contextAt q2 it.context).noHooks = (contextAt q2 job.prepared.parent.context).noHooks; rw [hNH1, hNHP, hEq1],
                  by change (contextAt q2 it.context).globalHook = (contextAt q2 job.prepared.parent.context).globalHook; rw [hGH1, hGHP, hEq2]⟩
              | cons y ys =>
                cases hGL : (y :: ys).getLast? with
                | none => exact (List.cons_ne_nil y ys (List.getLast?_eq_none_iff.mp hGL)).elim
                | some last =>
                  have hLastIn : last ∈ ins := hIns2 ▸ List.mem_of_getLast? hGL
                  have hT : batch2.tail = last.id := by rw [hB2Tail, hIns2, hGL]; rfl
                  exact (hInsFresh last hLastIn it hOld (hT.symm.trans hItId.symm)).elim
            · exact ⟨by change (contextAt q2 it.context).noHooks = (contextAt q2 job.prepared.parent.context).noHooks; rw [hNHP]; exact (hInsOk it hI).2.1,
                by change (contextAt q2 it.context).globalHook = (contextAt q2 job.prepared.parent.context).globalHook; rw [hGHP]; exact (hInsOk it hI).2.2.1⟩

theorem completeJob_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {rank : Bytes → Nat} {maxClients : Nat} {s : QState} {scan : Scan} {job : Job}
    (inp : TermInputs StateOk p tree hooks calls)
    (inv : TermInv (surplus := surplus) StateOk p hooks calls maxClients s scan)
    (hMem : job ∈ s.queue.jobs) :
    let M := 50 * (maxClients + 1)
    ∃ out, completeJob p s.state s.queue job = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) s.queue) ∧
      TermInv (surplus := surplus) StateOk p hooks calls maxClients ⟨s.state, out⟩ (startScan s.state) := by
  obtain ⟨out, ran, rankLt, invOut⟩ := completeJob_step_phase inp inv hMem
  exact ⟨out, ran, rankLt.1, rankLt.2 ▸ invOut⟩

end Tmuxspec.Server.Queue
