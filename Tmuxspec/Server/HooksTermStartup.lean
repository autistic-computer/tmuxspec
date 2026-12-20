import Tmuxspec.Server.HooksTermStep
import Tmuxspec.Server.QueueSourceThm

namespace Tmuxspec.Server.Queue

private theorem startupDepthBudget_raise {q out : QueueData} {key : Option Nat}
    {owners : List (Option Nat)} (owner : key ∈ owners)
    (mono : ∀ k, (get q.sourceDepth k).getD 0 ≤ (get out.sourceDepth k).getD 0)
    (below : (get q.sourceDepth key).getD 0 < 50)
    (raised : out.sourceDepth = put q.sourceDepth key ((get q.sourceDepth key).getD 0 + 1)) :
    startupDepthBudget owners out < startupDepthBudget owners q := by
  apply sum_map_strict (fun k _ => Nat.sub_le_sub_left (mono k) 50) owner
  rw [raised, get_put_same]
  simp only [Option.getD_some]
  omega

theorem sourceFile_startup_budget {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {disp : Disposition} {owners : List (Option Nat)}
    (startup : q.cfgFinished = false) (owner : prep.client ∈ owners)
    (ran : sourceFile p st q prep = .ok (out, disp)) :
    (startupDepthBudget owners out = startupDepthBudget owners q ∧ out.jobs = q.jobs ∧ disp = .error) ∨
    startupDepthBudget owners out < startupDepthBudget owners q := by
  obtain ⟨_, _, _, _, mono, limit | raised⟩ := sourceFile_startup_spec startup ran
  · exact Or.inl ⟨by simp [startupDepthBudget, limit.2.1], limit.2.2⟩
  · exact Or.inr (startupDepthBudget_raise owner mono raised.1 raised.2.1)

private theorem items_setItems_allowed {q : QueueData} {key : Option Nat} {xs : List Item} {ok : Body → Prop}
    (before : ∀ item ∈ q.allItems, ok item.body) (added : ∀ item ∈ xs, ok item.body) :
    ∀ item ∈ (setItems q key xs).allItems, ok item.body := by
  intro item member
  obtain ⟨entry, he, hi⟩ := List.mem_flatMap.mp member
  rcases put_mem_or q.queues key xs entry he with rfl | old
  · exact added item hi
  · exact before item (List.mem_flatMap.mpr ⟨entry, old, hi⟩)

private theorem items_changePhase_allowed (q : QueueData) (id : Nat) (phase : Phase) (ok : Body → Prop)
    (before : ∀ item ∈ q.allItems, ok item.body) :
    ∀ item ∈ (changePhase q id phase).allItems, ok item.body := by
  intro item member
  obtain ⟨entry, he, hi⟩ := List.mem_flatMap.mp member
  obtain ⟨⟨key, xs⟩, old, rfl⟩ := List.mem_map.mp he
  obtain ⟨orig, origMem, rfl⟩ := List.mem_map.mp hi
  have body := before orig (List.mem_flatMap.mpr ⟨(key, xs), old, origMem⟩)
  split <;> exact body

private theorem insertAfter_allowed (q : QueueData) (anchor : Nat) (client : Option Nat)
    (ctx : Nat) (bodies : List Body) (ok : Body → Prop)
    (before : ∀ item ∈ q.allItems, ok item.body) (added : ∀ body ∈ bodies, ok body) :
    ∀ item ∈ (insertAfter q anchor client ctx bodies).1.allItems, ok item.body := by
  unfold insertAfter
  cases found : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none => exact before
  | some entry =>
    have entryMem := List.mem_of_find?_eq_some found
    have any : entry.2.any (·.id == anchor) = true :=
      @List.find?_some _ (fun pair : Option Nat × List Item => pair.2.any (·.id == anchor)) _ _ found
    obtain ⟨head, tail, suffix, _, shape⟩ := span_split_mem entry.2 anchor any
    obtain ⟨_, _, _, _, _, _, _, _, _, newSpec, _⟩ := mkItems_spec q client ctx bodies
    dsimp only
    rw [suffix]
    apply items_setItems_allowed
    · exact before
    · intro item member
      simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
        List.mem_append, List.mem_singleton] at member
      rcases member with ((earlier | rfl) | new) | after
      · exact before item (List.mem_flatMap.mpr ⟨entry, entryMem, by rw [shape]; exact List.mem_append_left _ earlier⟩)
      · exact before item (List.mem_flatMap.mpr ⟨entry, entryMem, by rw [shape]; simp⟩)
      · exact added item.body (newSpec item new).2.2.2.2
      · exact before item (List.mem_flatMap.mpr ⟨entry, entryMem, by rw [shape]; exact List.mem_append_right _ (List.mem_cons_of_mem _ after)⟩)

def sourceFileParseContext (p : Params) (st : State) (prep : Prepared)
    (q : QueueData) (batch : SourceBatch) (path : Bytes) : Parse.Ctx :=
  let ctx := p.parseContext st { client := prep.client, current := prep.target } prep.target
  let anchor := (itemAt q batch.tail).getD prep.parent
  let ctx := withParseFormat p st q ctx prep.client {} (some anchor)
  { ctx with
    file := some path
    firstLine := 1
    flags := { ctx.flags with oneGroup := false, parseOnly := batch.parseOnly } }

def SourceFileReadBodies (p : Params) (st : State) (prep : Prepared) (q : QueueData)
    (batch : SourceBatch) (path : Bytes) (ok : Body → Prop) : Prop :=
  ∀ text, (path == Parse.bytes "-" && !(clientAt st prep.client).any
      (fun c => !c.control && c.session.isNone)) ≠ true →
    readSource p st prep.client path = some (.ok text) →
    text.isEmpty ≠ true → batch.parseOnly ≠ true →
    ∀ out cmds lines,
      parseInto p (sourceFileParseContext p st prep q batch path) q batch.verbose text =
        (out, .ok cmds, lines) →
      ∀ cmd ∈ cmds, ok (.command cmd)

def SourceJobReadBodies (p : Params) (st : State) (q : QueueData) (job : Job)
    (ok : Body → Prop) : Prop :=
  ∀ batch path rest, job.work = .source batch → batch.files = path :: rest →
    SourceFileReadBodies p st job.prepared { q with jobs := q.jobs.filter (·.id != job.id) } batch path ok

def SourceReadBodies (p : Params) (st : State) (q : QueueData) (scan : Scan) (ok : Body → Prop) : Prop :=
  ∀ job, action p q scan = .complete job → SourceJobReadBodies p st q job ok

private structure SourceReadEffect (q out : QueueData) (ok : Body → Prop) : Prop where
  depth : out.sourceDepth = q.sourceDepth
  jobs : out.jobs = q.jobs
  cfg : out.cfgFinished = q.cfgFinished
  eventWaiters : out.eventWaiters = q.eventWaiters
  bodies : ∀ item ∈ out.allItems, ok item.body

private theorem completeSourceFile_read_effect {p : Params} {st : State} {prep : Prepared}
    {q : QueueData} {batch : SourceBatch} {path : Bytes} {out : QueueData × SourceBatch} {ok : Body → Prop}
    (inputs : SourceFileReadBodies p st prep q batch path ok) (noop : ok (.callback .noop))
    (before : ∀ item ∈ q.allItems, ok item.body)
    (ran : completeSourceFile p st prep q batch path = .ok out) :
    SourceReadEffect q out.1 ok := by
  have effect {data : QueueData} (same : StructSame q data) : SourceReadEffect q data ok :=
    ⟨same.depth, same.jobs, same.cfgFinished, same.eventWaiters,
      fun item member => before item (by simpa only [QueueData.allItems, same.queues] using member)⟩
  unfold completeSourceFile at ran
  dsimp only at ran
  split at ran
  · cases Except.ok.inj ran
    exact effect (error_structSame ..)
  · rename_i allowed
    cases read : readSource p st prep.client path with
    | none => simp [read, Bind.bind, Except.bind] at ran
    | some result =>
      cases result with
      | error why =>
        simp only [read, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran
        cases ran
        exact effect (error_structSame ..)
      | ok text =>
        simp only [read, Bind.bind, Except.bind] at ran
        split at ran
        · cases Except.ok.inj ran
          exact effect (StructSame.refl _)
        · rename_i nonempty
          generalize parsedEq : parseInto p _ q batch.verbose text = parsed at ran
          have parsedSame : StructSame q parsed.1 := by
            rw [← parsedEq]
            apply parseInto_structSame
          obtain ⟨data, result, lines⟩ := parsed
          dsimp only at parsedSame
          let printed := lines.foldl (fun d line => print st d prep.parent.client line) data
          have printSame : StructSame q printed :=
            parsedSame.trans (foldl_structSame lines _ data (fun d line => print_structSame st d _ line))
          cases result with
          | error why =>
            simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
            cases ran
            have eff := effect printSame
            exact ⟨eff.depth, eff.jobs, eff.cfg, eff.eventWaiters, eff.bodies⟩
          | ok cmds =>
            simp only at ran
            split at ran
            · cases Except.ok.inj ran
              exact effect printSame
            · rename_i toExecute
              simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
              cases ran
              have comes (cmd : Command) (mem : cmd ∈ cmds) : ok (.command cmd) :=
                inputs text allowed read nonempty toExecute _ _ _ parsedEq cmd mem
              constructor
              all_goals first
                | exact printSame.depth
                | exact printSame.jobs
                | exact printSame.cfgFinished
                | exact printSame.eventWaiters
                | unfold insertAfter; split <;>
                    first | exact printSame.depth | exact printSame.jobs |
                      exact printSame.cfgFinished | exact printSame.eventWaiters
                | apply insertAfter_allowed
                  · exact (effect printSame).bodies
                  · intro b hb
                    cases cmds with
                    | nil =>
                      simp [commandBodies] at hb
                      exact hb.symm ▸ noop
                    | cons c cs =>
                      obtain ⟨cmd, hc, rfl⟩ := List.mem_map.mp hb
                      exact comes cmd hc

private theorem completeSourceJob_startup_spec {p : Params} {st : State} {q out : QueueData} {job : Job}
    {batch : SourceBatch} {ok : Body → Prop}
    (startup : q.cfgFinished = false) (member : job ∈ q.jobs) (work : job.work = .source batch)
    (inputs : SourceJobReadBodies p st q job ok) (noop : ok (.callback .noop))
    (before : ∀ item ∈ q.allItems, ok item.body)
    (ran : completeJob p st q job = .ok out) :
    SourceReadEffect { q with jobs := out.jobs } out ok ∧
      (∀ j ∈ out.jobs, (∃ b, j.work = .source b) ∨ j ∈ q.jobs) ∧
      startupSourceWork out < startupSourceWork q := by
  let picked := { q with jobs := q.jobs.filter (·.id != job.id) }
  let resume := fun d => if job.background then d else changePhase d job.prepared.parent.id .continued
  have removed := sourceWork_remove member
  have selected : sourceJobWork job = batch.files.length + 1 := by simp [sourceJobWork, work]
  unfold completeJob at ran
  simp only [work] at ran
  have resumed {d : QueueData} (eff : SourceReadEffect picked d ok) :
      SourceReadEffect { q with jobs := (resume d).jobs } (resume d) ok ∧ (resume d).jobs = picked.jobs := by
    cases hBg : job.background with
    | true =>
      simp only [resume, hBg, ↓reduceIte]
      exact ⟨⟨eff.depth, rfl, eff.cfg, eff.eventWaiters, eff.bodies⟩, eff.jobs⟩
    | false =>
      simp only [resume, hBg, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨eff.depth, rfl, eff.cfg, eff.eventWaiters,
        items_changePhase_allowed _ _ _ ok eff.bodies⟩, eff.jobs⟩
  cases files : batch.files with
  | nil =>
    have eff : SourceReadEffect picked picked ok := ⟨rfl, rfl, rfl, rfl, before⟩
    simp only [files, Pure.pure, Except.pure] at ran
    change Except.ok (resume (sourceCompleted p st picked job.prepared batch.tail batch.failed _)) = .ok out at ran
    have eq : resume picked = out := by
      simpa only [sourceCompleted, show picked.cfgFinished = false from startup, Bool.not_false, ↓reduceIte] using
        Except.ok.inj ran
    subst out
    obtain ⟨eff, jobs⟩ := resumed eff
    refine ⟨eff, fun j hj => Or.inr (List.mem_filter.mp (jobs ▸ hj)).1, ?_⟩
    simp only [startupSourceWork, jobs, picked]
    rw [selected, files] at removed
    simp only [List.length_nil] at removed
    omega
  | cons path rest =>
    simp only [files] at ran
    change (completeSourceFile p st job.prepared picked batch path).bind _ = _ at ran
    cases read : completeSourceFile p st job.prepared picked batch path with
    | error why => simp [read, Except.bind] at ran
    | ok readOut =>
      obtain ⟨data, batch'⟩ := readOut
      have eff := completeSourceFile_read_effect (inputs batch path rest work files) noop (q := picked) before read
      have config : data.cfgFinished = false := eff.cfg.trans startup
      simp only [read, Except.bind, Pure.pure, Except.pure] at ran
      cases tailFiles : rest with
      | nil =>
        simp only [tailFiles, List.isEmpty_nil, ↓reduceIte, sourceCompleted, config, Bool.not_false] at ran
        have eq : resume data = out := Except.ok.inj ran
        subst out
        obtain ⟨eff, jobs⟩ := resumed eff
        refine ⟨eff, fun j hj => Or.inr (List.mem_filter.mp (jobs ▸ hj)).1, ?_⟩
        simp only [startupSourceWork, jobs, picked]
        rw [selected, files, tailFiles] at removed
        simp only [List.length_cons, List.length_nil] at removed
        omega
      | cons next more =>
        simp only [tailFiles, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ran
        subst out
        refine ⟨⟨eff.depth, rfl, eff.cfg, eff.eventWaiters, eff.bodies⟩, ?_, ?_⟩
        · intro j hj
          rcases List.mem_append.mp hj with old | new
          · exact Or.inr (List.mem_filter.mp (eff.jobs ▸ old)).1
          · obtain rfl := List.mem_singleton.mp new
            exact Or.inl ⟨_, rfl⟩
        · simp only [startupSourceWork, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton]
          change (data.jobs.map sourceJobWork).sum + (next :: more).length + 1 < (q.jobs.map sourceJobWork).sum
          rw [eff.jobs]
          rw [selected, files, tailFiles] at removed
          simp only [picked, List.length_cons] at removed ⊢
          omega

theorem completeSourceJob_startup_budget {p : Params} {st : State} {q out : QueueData} {job : Job}
    {batch : SourceBatch}
    (startup : q.cfgFinished = false) (member : job ∈ q.jobs) (work : job.work = .source batch)
    (ran : completeJob p st q job = .ok out) :
    out.sourceDepth = q.sourceDepth ∧ startupSourceWork out < startupSourceWork q := by
  obtain ⟨eff, _, decreases⟩ :=
    completeSourceJob_startup_spec (ok := fun _ => True) startup member work
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) trivial (fun _ _ => trivial) ran
  exact ⟨eff.depth, decreases⟩

def StartupSourceBody : Body → Prop
  | .command cmd => cmdNameStr cmd = "source-file"
  | .callback .noop | .callback .commandDone => True
  | .callback _ => False

structure StartupSourceQueue (q : QueueData) : Prop where
  cfg : q.cfgFinished = false
  noWaiters : q.eventWaiters = []
  bodies : ∀ item ∈ q.allItems, StartupSourceBody item.body
  jobs : ∀ j ∈ q.jobs, ∃ b, j.work = .source b

private theorem sourceFile_ok {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls) (st : State) (q : QueueData) (prep : Prepared) :
    ∃ res, sourceFile p st q prep = .ok res := by
  unfold sourceFile
  dsimp only
  split
  · exact ⟨_, rfl⟩
  · let raised : QueueData :=
      { q with sourceDepth := put q.sourceDepth prep.client ((get q.sourceDepth prep.client).getD 0 + 1) }
    obtain ⟨paths, ran⟩ := mapM_ok_of_total (fun arg => sourcePath p st raised prep (valueText arg))
      prep.command.args (fun arg _ => sourcePath_ok_of_total inp st raised prep (valueText arg))
    change ∃ res, Except.bind (prep.command.args.mapM fun arg => sourcePath p st raised prep (valueText arg)) _ = .ok res
    rw [ran, Except.bind]
    split <;> exact ⟨_, rfl⟩

private theorem completeSourceJob_ok {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls) (st : State) (q : QueueData) (job : Job)
    (batch : SourceBatch) (work : job.work = .source batch) :
    ∃ out, completeJob p st q job = .ok out := by
  unfold completeJob
  simp only [work]
  cases files : batch.files with
  | nil => exact ⟨_, rfl⟩
  | cons path rest =>
    let picked := { q with jobs := q.jobs.filter (·.id != job.id) }
    have checked : ∃ out, completeSourceFile p st job.prepared picked batch path = .ok out := by
      unfold completeSourceFile
      dsimp only
      split
      · exact ⟨_, rfl⟩
      · obtain ⟨read, ran, _⟩ :=
          readSource_ok_of_total inp.sourceTreeEq inp.stdinAvailable st job.prepared.client path
        rw [ran]
        cases read with
        | error _ => exact ⟨_, rfl⟩
        | ok text =>
          dsimp only
          split
          · exact ⟨_, rfl⟩
          · generalize parseInto p _ picked batch.verbose text = parsed
            obtain ⟨data, parsed, lines⟩ := parsed
            cases parsed with
            | error _ => exact ⟨_, rfl⟩
            | ok _ =>
              cases parseOnly : batch.parseOnly <;>
                simp only [parseOnly, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨_, rfl⟩
    obtain ⟨out, ran⟩ := checked
    simp only [files]
    change ∃ d, (completeSourceFile p st job.prepared picked batch path).bind _ = .ok d
    rw [ran, Except.bind]
    split <;> exact ⟨_, rfl⟩

private theorem queue_head_mem {q : QueueData} {key : Option Nat} {head : Item} {tail : List Item}
    (shape : items q key = head :: tail) :
    get q.queues key = some (head :: tail) ∧ ∀ item ∈ head :: tail, item ∈ q.allItems := by
  have looked : get q.queues key = some (head :: tail) := by
    unfold items at shape
    cases h : get q.queues key <;> simp_all
  obtain ⟨entry, found, value⟩ := Option.map_eq_some_iff.mp looked
  exact ⟨looked, fun item member =>
    List.mem_flatMap.mpr ⟨entry, List.mem_of_find?_eq_some found, value.symm ▸ member⟩⟩

private theorem startup_drop_head {q : QueueData} {key : Option Nat} {head : Item} {tail after : List Item}
    (inv : StartupSourceQueue q) (shape : items q key = head :: tail) (sub : after.Sublist tail) :
    StartupSourceQueue (setItems q key after) ∧
      (setItems q key after).allItems.length < q.allItems.length := by
  obtain ⟨looked, old⟩ := queue_head_mem shape
  refine ⟨⟨inv.cfg, inv.noWaiters, items_setItems_allowed inv.bodies
    (fun it mem => inv.bodies it (old it (List.mem_cons_of_mem _ (sub.subset mem)))), inv.jobs⟩, ?_⟩
  obtain ⟨rest, beforePerm, afterPerm⟩ := flatMap_put_perm q.queues id key (head :: tail) after looked
  have beforeLen := beforePerm.length_eq
  have afterLen := afterPerm.length_eq
  have le := sub.length_le
  change ((put q.queues key after).flatMap (fun entry => entry.2)).length <
    (q.queues.flatMap (fun entry => entry.2)).length
  simp only [id_eq, List.length_append, List.length_cons] at beforeLen afterLen
  omega

private theorem StartupSourceQueue.of_same {q out : QueueData} (inv : StartupSourceQueue q)
    (same : StructSame q out) : StartupSourceQueue out :=
  ⟨same.cfgFinished.trans inv.cfg, same.eventWaiters.trans inv.noWaiters,
    fun it mem => inv.bodies it (by simpa only [QueueData.allItems, same.queues] using mem),
    fun j mem => inv.jobs j (same.jobs ▸ mem)⟩

private theorem source_queue_after {p : Params} {st : State} {q : QueueData} {key : Option Nat}
    {head : Item} {tail : List Item} {prep : Prepared} {disp : Disposition}
    (inv : StartupSourceQueue q) (shape : items q key = head :: tail) :
    StartupSourceQueue (queueAfter p st q key prep disp) ∧
      (queueAfter p st q key prep disp).sourceDepth = q.sourceDepth ∧
      (queueAfter p st q key prep disp).jobs = q.jobs ∧
      (disp ≠ .wait → (queueAfter p st q key prep disp).allItems.length < q.allItems.length) := by
  let guarded := guard p st q prep.parent.client (if disp == .error then "error" else "end")
    (contextAt q prep.parent.context).control
  have same : StructSame q guarded := guard_structSame ..
  have shape' : items guarded key = head :: tail := by simpa only [items, same.queues] using shape
  unfold queueAfter
  cases disp with
  | wait =>
    exact ⟨⟨same.cfgFinished.trans inv.cfg, same.eventWaiters.trans inv.noWaiters,
      items_changePhase_allowed _ _ _ _ (inv.of_same same).bodies, (inv.of_same same).jobs⟩,
      same.depth, same.jobs, fun h => (h rfl).elim⟩
  | normal =>
    obtain ⟨next, lt⟩ := startup_drop_head (inv.of_same same) shape' (List.Sublist.refl tail)
    simpa only [← show guarded = guard p st q prep.parent.client _ _ from rfl, shape',
      List.drop_succ_cons, List.drop_zero] using
      (show StartupSourceQueue (setItems guarded key tail) ∧
        (setItems guarded key tail).sourceDepth = q.sourceDepth ∧
        (setItems guarded key tail).jobs = q.jobs ∧
        (Disposition.normal ≠ .wait → (setItems guarded key tail).allItems.length < q.allItems.length)
        from ⟨next, same.depth, same.jobs, fun _ => by simpa only [QueueData.allItems, same.queues] using lt⟩)
  | error =>
    obtain ⟨next, lt⟩ := startup_drop_head (inv.of_same same) shape' (prune_sublist prep.command.group tail)
    simpa only [← show guarded = guard p st q prep.parent.client _ _ from rfl, shape',
      List.drop_succ_cons, List.drop_zero] using
      (show StartupSourceQueue (setItems guarded key (prune prep.command.group tail)) ∧
        (setItems guarded key (prune prep.command.group tail)).sourceDepth = q.sourceDepth ∧
        (setItems guarded key (prune prep.command.group tail)).jobs = q.jobs ∧
        (Disposition.error ≠ .wait →
          (setItems guarded key (prune prep.command.group tail)).allItems.length < q.allItems.length)
        from ⟨next, same.depth, same.jobs, fun _ => by simpa only [QueueData.allItems, same.queues] using lt⟩)

def sourceStartupRank (owners : List (Option Nat)) (s : QState) (scan : Scan) :
    Nat × Nat × Nat × Nat :=
  (startupDepthBudget owners s.queue, startupSourceWork s.queue, s.queue.allItems.length,
    if scan.progressed then 1 else 0)

abbrev SourceStartupLt : (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat) → Prop :=
  StartupBudgetLt (Prod.Lex (· < ·) (· < ·))

theorem sourceStartupLt_wf : WellFounded SourceStartupLt :=
  startupBudgetLt_wf (inferInstance : WellFoundedRelation (Nat × Nat)).wf

private theorem fireStartupSourceCommand {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls) {st : State} (stateOk : StateOk st)
    (noErrorHook : ∀ target, hookOption st target (Parse.bytes "command-error") = none)
    {q : QueueData} {key : Option Nat} {item : Item} {tail : List Item} {cmd : Command}
    (inv : StartupSourceQueue q) (shape : items q key = item :: tail)
    (source : cmdNameStr cmd = "source-file")
    (live : ∀ cid, item.client = some cid → (clientAt st (some cid)).isSome = true) :
    ∃ out, fireCommand p st q key item cmd = .ok ⟨st, out⟩ ∧ StartupSourceQueue out ∧
      (startupDepthBudget (startScan st).keys out < startupDepthBudget (startScan st).keys q ∨
      (out.sourceDepth = q.sourceDepth ∧ out.jobs = q.jobs ∧ out.allItems.length < q.allItems.length)) := by
  let metadata := p.metadata cmd.name
  have after : metadata.afterHook = false := inp.waitNoAfterHook _ (by change cmdNameStr cmd ∈ _; simp [source])
  let guarded := guard p st q item.client "begin" (contextAt q item.context).control
  obtain ⟨⟨ready, prep, invocation, failed⟩, prepared⟩ :=
    prepare_ok_of_total (inp.resolveTotal st stateOk) guarded item cmd metadata
  obtain ⟨preparedSame, parent, command⟩ := prepare_structSame p st guarded item cmd metadata _ prepared
  have same : StructSame q ready := (guard_structSame ..).trans preparedSame
  have readyInv := inv.of_same same
  have readyItems : items ready key = item :: tail := by simpa only [items, same.queues] using shape
  have finishSource {data : QueueData} (disp : Disposition) (dw : StartupSourceQueue data)
      (di : items data key = item :: tail) :
      finish p st data key prep metadata disp = .ok (queueAfter p st data key prep disp) ∧
      StartupSourceQueue (queueAfter p st data key prep disp) ∧
      (queueAfter p st data key prep disp).sourceDepth = data.sourceDepth ∧
      (queueAfter p st data key prep disp).jobs = data.jobs ∧
      (disp ≠ .wait → (queueAfter p st data key prep disp).allItems.length < data.allItems.length) := by
    refine ⟨?_, source_queue_after dw di⟩
    have applied : applyHooks p st data prep metadata disp = .ok data := by
      cases disp <;> simp [applyHooks, after, fireCommandHook_absent, noErrorHook, dw.noWaiters]
    unfold finish queueAfter
    rw [applied]
    rfl
  have finishTo {data : QueueData} {disp : Disposition}
      (choice : (if failed then .ok (.complete ready .error) else plan p st ready prep) =
        .ok (.complete data disp))
      (dw : StartupSourceQueue data) (di : items data key = item :: tail) :
      let out := queueAfter p st data key prep disp
      fireCommand p st q key item cmd = .ok ⟨st, out⟩ ∧ StartupSourceQueue out ∧
        out.sourceDepth = data.sourceDepth ∧ out.jobs = data.jobs ∧
        (disp ≠ .wait → out.allItems.length < data.allItems.length) := by
    obtain ⟨finishRan, rest⟩ := finishSource disp dw di
    refine ⟨?_, rest⟩
    unfold fireCommand
    change (prepare p st guarded item cmd metadata).bind _ = _
    rw [prepared]
    simp only [Except.bind, choice, enact]
    change (finish p st data key prep metadata disp).map _ = _
    rw [finishRan]
    rfl
  cases failed with
  | true =>
    obtain ⟨ran, next, depth, jobs, shorter⟩ := finishTo rfl readyInv readyItems
    exact ⟨_, ran, next, Or.inr ⟨depth.trans same.depth, jobs.trans same.jobs,
      by simpa only [QueueData.allItems, same.queues] using shorter (by decide)⟩⟩
  | false =>
    obtain ⟨⟨data, disp⟩, planned⟩ := sourceFile_ok inp st ready prep
    obtain ⟨cfg, _, queues, noWaiters, mono, effect⟩ := sourceFile_startup_spec readyInv.cfg planned
    have dataInv : StartupSourceQueue data := by
      refine ⟨cfg, noWaiters.trans readyInv.noWaiters, ?_, ?_⟩
      · intro i hi
        exact readyInv.bodies i (by simpa only [QueueData.allItems, queues] using hi)
      · intro j hj
        rcases effect with limit | raised
        · exact readyInv.jobs j (limit.2.2.1 ▸ hj)
        · rcases raised.2.2 with noneAdded | ⟨added, batch, appended, w⟩
          · exact readyInv.jobs j (noneAdded ▸ hj)
          · rw [appended] at hj
            rcases List.mem_append.mp hj with old | new
            · exact readyInv.jobs j old
            · obtain rfl := List.mem_singleton.mp new
              exact ⟨batch, w⟩
    have choice : plan p st ready prep = .ok (.complete data disp) := by
      have name : cmdNameStr prep.command = "source-file" := command.symm ▸ source
      unfold plan
      dsimp only
      unfold cmdNameStr at name
      rw [name]
      simp [planned, Except.map]
    have owner : prep.client ∈ (startScan st).keys := by
      rw [startScan_keys_eq_range]
      cases cl : prep.client with
      | none => simp
      | some cid =>
        have lt := prepare_client_lt live (Nat.le_refl st.clients.length) prepared cid cl
        simp [List.mem_range, lt]
    obtain ⟨ran, next, depth, jobs, shorter⟩ :=
      finishTo (data := data) (disp := disp) choice dataInv (by simpa only [items, queues] using readyItems)
    refine ⟨_, ran, next, ?_⟩
    rcases effect with limit | raised
    · exact Or.inr ⟨depth.trans (limit.2.1.trans same.depth), jobs.trans (limit.2.2.1.trans same.jobs),
        by simpa only [QueueData.allItems, queues, same.queues] using shorter (by rw [limit.2.2.2]; decide)⟩
    · have decreased := startupDepthBudget_raise owner mono raised.1 raised.2.1
      exact Or.inl (by simpa only [startupDepthBudget, depth, same.depth] using decreased)

private theorem startupCallback_same (p : Params) (st : State) (q : QueueData) (item : Item)
    (cb : Callback) (allowed : StartupSourceBody (.callback cb)) :
    ∃ data, runCallback p st q item cb = .ok data ∧ StructSame q data := by
  cases cb <;> simp only [StartupSourceBody] at allowed
  case noop => exact ⟨q, rfl, StructSame.refl q⟩
  case commandDone =>
    unfold runCallback
    dsimp only
    split
    · exact ⟨_, rfl, (reply_structSame q none (.error (some []))).trans (by exact
        ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)⟩
    · exact ⟨_, rfl, ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩⟩
  all_goals contradiction

private theorem fireStartupSourceItem {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls) {st : State} (stateOk : StateOk st)
    (noErrorHook : ∀ target, hookOption st target (Parse.bytes "command-error") = none)
    {q : QueueData} {key : Option Nat} {item : Item}
    (inv : StartupSourceQueue q) (head : (items q key).head? = some item)
    (ready : item.phase ≠ .waiting) :
    ∃ out, fireItem p st q key item = .ok ⟨st, out⟩ ∧ StartupSourceQueue out ∧
      (startupDepthBudget (startScan st).keys out < startupDepthBudget (startScan st).keys q ∨
        (out.sourceDepth = q.sourceDepth ∧ out.jobs = q.jobs ∧ out.allItems.length < q.allItems.length)) := by
  obtain ⟨tail, shape⟩ := List.head?_eq_some_iff.mp head
  have allowed := inv.bodies item ((queue_head_mem shape).2 item (List.mem_cons_self ..))
  cases phase : item.phase with
  | waiting => exact (ready phase).elim
  | continued =>
    obtain ⟨next, shorter⟩ := startup_drop_head inv shape (List.Sublist.refl tail)
    exact ⟨setItems q key tail, by simp [fireItem, phase, shape], next, Or.inr ⟨rfl, rfl, shorter⟩⟩
  | fresh =>
    have numberedInv : StartupSourceQueue (numbered q) := inv.of_same (numbered_structSame q)
    have numberedItems : items (numbered q) key = item :: tail := shape
    cases body : item.body with
    | callback cb =>
      have ok : StartupSourceBody (.callback cb) := body ▸ allowed
      obtain ⟨data, ran, same⟩ := startupCallback_same p st (numbered q) item cb ok
      have dataItems : items data key = item :: tail := by simpa only [items, same.queues] using numberedItems
      obtain ⟨next, shorter⟩ := startup_drop_head (numberedInv.of_same same) dataItems (List.Sublist.refl tail)
      refine ⟨setItems data key tail, ?_, next, Or.inr ⟨same.depth, same.jobs, ?_⟩⟩
      · unfold fireItem
        rw [phase, body]
        change (runCallback p st (numbered q) item cb).map _ = _
        simp [ran, Except.map, dataItems]
      · simpa only [QueueData.allItems, same.queues, (numbered_structSame q).queues] using shorter
    | command cmd =>
      by_cases dead : (item.client.isSome && (clientAt st item.client).isNone) = true
      · obtain ⟨next, shorter⟩ := startup_drop_head numberedInv numberedItems (prune_sublist item.group tail)
        refine ⟨setItems (numbered q) key (prune item.group tail), ?_, next, Or.inr ⟨rfl, rfl, shorter⟩⟩
        unfold fireItem
        rw [phase, body]
        change (if (item.client.isSome && (clientAt st item.client).isNone) = true then _ else _) = _
        rw [ite_eq_left dead]
        change Except.ok (⟨st, setItems (numbered q) key (prune item.group ((items (numbered q) key).drop 1))⟩ : QState) = _
        simp [numberedItems]
      · have live (cid : Nat) (cl : item.client = some cid) : (clientAt st (some cid)).isSome = true := by
          rw [cl] at dead
          cases h : clientAt st (some cid) <;> simp_all
        have source : cmdNameStr cmd = "source-file" := by simpa only [body, StartupSourceBody] using allowed
        obtain ⟨out, ran, next, decreases⟩ :=
          fireStartupSourceCommand inp stateOk noErrorHook numberedInv numberedItems source live
        refine ⟨out, ?_, next, decreases⟩
        unfold fireItem
        rw [phase, body]
        change (if (item.client.isSome && (clientAt st item.client).isNone) = true then _ else _) = _
        rw [ite_eq_right dead]
        exact ran

private theorem action_stop_jobs {p : Params} {q : QueueData} {scan : Scan}
    (stop : action p q scan = .stop) : q.jobs = [] := by
  unfold action at stop
  dsimp only at stop
  obtain ⟨_, _, tail⟩ := dropWhile_split
    (fun key => !((items q key).head?.any (·.phase != .waiting))) scan.keys
  cases hRest : scan.keys.dropWhile (fun key => !((items q key).head?.any (·.phase != .waiting))) with
  | cons key rest =>
    simp only [hRest] at stop
    have someHead := ready_head_some (tail key rest hRest)
    cases hHead : (items q key).head? with
    | none => simp [hHead] at someHead
    | some item => simp [hHead] at stop
  | nil =>
    simp only [hRest] at stop
    cases progressed : scan.progressed with
    | true => simp [progressed] at stop
    | false =>
      simp only [progressed, Bool.false_eq_true, ↓reduceIte] at stop
      cases jobs : q.jobs.isEmpty with
      | true => exact List.isEmpty_iff.mp jobs
      | false =>
        simp only [jobs, Bool.false_eq_true, ↓reduceIte] at stop
        split at stop <;> contradiction

private theorem startupSource_next {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls) {st : State} (stateOk : StateOk st)
    (noErrorHook : ∀ target, hookOption st target (Parse.bytes "command-error") = none)
    (q : QueueData) (scan : Scan) (reads : SourceReadBodies p st q scan StartupSourceBody)
    (inv : StartupSourceQueue q) :
    action p q scan = .stop ∨
      ∃ out nextScan,
        advance p ⟨st, q⟩ (action p q scan) scan = .ok (⟨st, out⟩, nextScan) ∧
        StartupSourceQueue out ∧
        SourceStartupLt (sourceStartupRank (startScan st).keys ⟨st, out⟩ nextScan)
          (sourceStartupRank (startScan st).keys ⟨st, q⟩ scan) := by
  cases act : action p q scan with
  | stop => exact Or.inl rfl
  | outside reason => exact (action_no_outside inp q scan reason act).elim
  | rescan =>
    have progressed := action_rescan_progressed p q scan act
    refine Or.inr ⟨q, startScan st, rfl, inv, ?_⟩
    unfold sourceStartupRank SourceStartupLt
    exact .right _ (.right _ (.right _ (by simp [startScan, progressed])))
  | complete job =>
    have member := action_complete_mem p q scan job act
    obtain ⟨batch, work⟩ := inv.jobs job member
    obtain ⟨out, ran⟩ := completeSourceJob_ok inp st q job batch work
    obtain ⟨eff, jobs, decreases⟩ :=
      completeSourceJob_startup_spec inv.cfg member work (reads job act) trivial inv.bodies ran
    refine Or.inr ⟨out, startScan st, by simp [advance, ran],
      ⟨eff.cfg.trans inv.cfg, eff.eventWaiters.trans inv.noWaiters, eff.bodies, ?_⟩, ?_⟩
    · intro j hj
      exact (jobs j hj).elim id (inv.jobs j)
    · unfold SourceStartupLt sourceStartupRank startupDepthBudget
      rw [eff.depth]
      exact .right _ (.left _ _ decreases)
  | fire key item rest =>
    obtain ⟨head, ready⟩ := action_fire_spec p q scan key item rest act
    obtain ⟨out, ran, inv', decreased | ⟨depth, jobs, length⟩⟩ :=
      fireStartupSourceItem inp stateOk noErrorHook inv head ready
    all_goals
      let nextScan : Scan := ⟨rest, scan.progressed ||
        (item.phase == .fresh && !((itemAt out item.id).any (·.phase == .waiting)))⟩
      refine Or.inr ⟨out, nextScan, by simp [advance, ran, nextScan], inv', ?_⟩
      unfold SourceStartupLt sourceStartupRank
    · exact .left _ _ decreased
    · simp only [startupDepthBudget, startupSourceWork, depth, jobs]
      exact .right _ (.right _ (.left _ _ length))

theorem drain_startup_sources_terminate {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls) (q : QState)
    (stateOk : StateOk q.state) (inv : StartupSourceQueue q.queue)
    (noErrorHook : ∀ target, hookOption q.state target (Parse.bytes "command-error") = none)
    (reads : ∀ data scan, SourceReadBodies p q.state data scan StartupSourceBody) :
    ∃ fuel final, (drain p fuel q (startScan q.state) = .done final ∨
      drain p fuel q (startScan q.state) = .blocked final) ∧
      final.state = q.state ∧ StartupSourceQueue final.queue ∧ final.queue.jobs = [] ∧
      final.queue.SourceDepthCovers := by
  let st := q.state
  have terminates : ∀ rank data scan, sourceStartupRank (startScan st).keys ⟨st, data⟩ scan = rank →
      StartupSourceQueue data →
      ∃ fuel out, (drain p fuel ⟨st, data⟩ scan = .done ⟨st, out⟩ ∨
        drain p fuel ⟨st, data⟩ scan = .blocked ⟨st, out⟩) ∧
        StartupSourceQueue out ∧ out.jobs = [] := by
    intro rank
    induction rank using sourceStartupLt_wf.induction with
    | h rank ih =>
      intro data scan equal valid
      rcases startupSource_next inp stateOk noErrorHook data scan (reads data scan) valid with
        stop | ⟨next, nextScan, stepped, nextValid, decreases⟩
      · refine ⟨0, data, ?_, valid, action_stop_jobs stop⟩
        simp only [drain, stop, stopped]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rw [equal] at decreases
        obtain ⟨fuel, out, run, outValid, jobs⟩ := ih _ decreases next nextScan rfl nextValid
        refine ⟨fuel + 1, out, ?_, outValid, jobs⟩
        simp only [drain]
        rw [stepped]
        exact run
  obtain ⟨fuel, out, run, outValid, jobs⟩ := terminates _ q.queue (startScan q.state) rfl inv
  cases q
  refine ⟨fuel, ⟨_, out⟩, run, rfl, outValid, jobs, ?_⟩
  intro key
  have noCallbacks : out.allItems.countP (sourceCallbackFor key) = 0 := by
    apply List.countP_eq_zero.mpr
    intro item mem
    have allowed := outValid.bodies item mem
    cases body : item.body with
    | command cmd => simp [sourceCallbackFor, body]
    | callback cb =>
      cases cb <;> simp [StartupSourceBody, sourceCallbackFor, body] at allowed ⊢
  simp [QueueData.openSources, jobs, noCallbacks]

private theorem fireStartupSourceCommand_partial {p : Params} {st : State}
    (quiet : ∀ cmd, cmdNameStr cmd = "source-file" → (p.metadata cmd.name).afterHook = false)
    (noErrorHook : ∀ target, hookOption st target (Parse.bytes "command-error") = none)
    {q : QueueData} {key : Option Nat} {item : Item} {tail : List Item} {cmd : Command}
    (inv : StartupSourceQueue q) (shape : items q key = item :: tail)
    (source : cmdNameStr cmd = "source-file")
    (live : ∀ cid, item.client = some cid → (clientAt st (some cid)).isSome = true) :
    (∃ reason, fireCommand p st q key item cmd = .error reason) ∨
    ∃ out, fireCommand p st q key item cmd = .ok ⟨st, out⟩ ∧ StartupSourceQueue out ∧
      (startupDepthBudget (startScan st).keys out < startupDepthBudget (startScan st).keys q ∨
      (out.sourceDepth = q.sourceDepth ∧ out.jobs = q.jobs ∧ out.allItems.length < q.allItems.length)) := by
  let metadata := p.metadata cmd.name
  have after : metadata.afterHook = false := quiet cmd source
  let guarded := guard p st q item.client "begin" (contextAt q item.context).control
  cases prepared : prepare p st guarded item cmd metadata with
  | error reason =>
    refine Or.inl ⟨reason, ?_⟩
    unfold fireCommand
    change (prepare p st guarded item cmd metadata).bind _ = _
    rw [prepared]
    rfl
  | ok args =>
    obtain ⟨ready, prep, invocation, failed⟩ := args
    obtain ⟨preparedSame, parent, command⟩ := prepare_structSame p st guarded item cmd metadata _ prepared
    have same : StructSame q ready := (guard_structSame ..).trans preparedSame
    have readyInv := inv.of_same same
    have readyItems : items ready key = item :: tail := by simpa only [items, same.queues] using shape
    have finishSource {data : QueueData} (disp : Disposition) (dw : StartupSourceQueue data)
        (di : items data key = item :: tail) :
        finish p st data key prep metadata disp = .ok (queueAfter p st data key prep disp) ∧
        StartupSourceQueue (queueAfter p st data key prep disp) ∧
        (queueAfter p st data key prep disp).sourceDepth = data.sourceDepth ∧
        (queueAfter p st data key prep disp).jobs = data.jobs ∧
        (disp ≠ .wait → (queueAfter p st data key prep disp).allItems.length < data.allItems.length) := by
      refine ⟨?_, source_queue_after dw di⟩
      have applied : applyHooks p st data prep metadata disp = .ok data := by
        cases disp <;> simp [applyHooks, after, fireCommandHook_absent, noErrorHook, dw.noWaiters]
      unfold finish queueAfter
      rw [applied]
      rfl
    have finishTo {data : QueueData} {disp : Disposition}
        (choice : (if failed then .ok (.complete ready .error) else plan p st ready prep) =
          .ok (.complete data disp))
        (dw : StartupSourceQueue data) (di : items data key = item :: tail) :
        let out := queueAfter p st data key prep disp
        fireCommand p st q key item cmd = .ok ⟨st, out⟩ ∧ StartupSourceQueue out ∧
          out.sourceDepth = data.sourceDepth ∧ out.jobs = data.jobs ∧
          (disp ≠ .wait → out.allItems.length < data.allItems.length) := by
      obtain ⟨finishRan, rest⟩ := finishSource disp dw di
      refine ⟨?_, rest⟩
      unfold fireCommand
      change (prepare p st guarded item cmd metadata).bind _ = _
      rw [prepared]
      simp only [Except.bind, choice, enact]
      change (finish p st data key prep metadata disp).map _ = _
      rw [finishRan]
      rfl
    cases failed with
    | true =>
      obtain ⟨ran, next, depth, jobs, shorter⟩ := finishTo rfl readyInv readyItems
      exact Or.inr ⟨_, ran, next, Or.inr ⟨depth.trans same.depth, jobs.trans same.jobs,
        by simpa only [QueueData.allItems, same.queues] using shorter (by decide)⟩⟩
    | false =>
      have name : cmdNameStr prep.command = "source-file" := command.symm ▸ source
      cases planned : sourceFile p st ready prep with
      | error reason =>
        have choice : plan p st ready prep = .error reason := by
          unfold plan
          dsimp only
          unfold cmdNameStr at name
          rw [name]
          simp [planned, Except.map]
        refine Or.inl ⟨reason, ?_⟩
        unfold fireCommand
        change (prepare p st guarded item cmd metadata).bind _ = _
        rw [prepared, Except.bind]
        change (plan p st ready prep).bind _ = _
        rw [choice]
        rfl
      | ok result =>
        obtain ⟨data, disp⟩ := result
        obtain ⟨cfg, _, queues, noWaiters, mono, effect⟩ := sourceFile_startup_spec readyInv.cfg planned
        have dataInv : StartupSourceQueue data := by
          refine ⟨cfg, noWaiters.trans readyInv.noWaiters, ?_, ?_⟩
          · intro i hi
            exact readyInv.bodies i (by simpa only [QueueData.allItems, queues] using hi)
          · intro j hj
            rcases effect with limit | raised
            · exact readyInv.jobs j (limit.2.2.1 ▸ hj)
            · rcases raised.2.2 with noneAdded | ⟨added, batch, appended, w⟩
              · exact readyInv.jobs j (noneAdded ▸ hj)
              · rw [appended] at hj
                rcases List.mem_append.mp hj with old | new
                · exact readyInv.jobs j old
                · obtain rfl := List.mem_singleton.mp new
                  exact ⟨batch, w⟩
        have choice : plan p st ready prep = .ok (.complete data disp) := by
          unfold plan
          dsimp only
          unfold cmdNameStr at name
          rw [name]
          simp [planned, Except.map]
        have owner : prep.client ∈ (startScan st).keys := by
          rw [startScan_keys_eq_range]
          cases cl : prep.client with
          | none => simp
          | some cid =>
            have lt := prepare_client_lt live (Nat.le_refl st.clients.length) prepared cid cl
            simp [List.mem_range, lt]
        obtain ⟨ran, next, depth, jobs, shorter⟩ :=
          finishTo (data := data) (disp := disp) choice dataInv (by simpa only [items, queues] using readyItems)
        refine Or.inr ⟨_, ran, next, ?_⟩
        rcases effect with limit | raised
        · exact Or.inr ⟨depth.trans (limit.2.1.trans same.depth), jobs.trans (limit.2.2.1.trans same.jobs),
            by simpa only [QueueData.allItems, queues, same.queues] using shorter (by rw [limit.2.2.2]; decide)⟩
        · have decreased := startupDepthBudget_raise owner mono raised.1 raised.2.1
          exact Or.inl (by simpa only [startupDepthBudget, depth, same.depth] using decreased)

private theorem fireStartupSourceItem_partial {p : Params} {st : State}
    (quiet : ∀ cmd, cmdNameStr cmd = "source-file" → (p.metadata cmd.name).afterHook = false)
    (noErrorHook : ∀ target, hookOption st target (Parse.bytes "command-error") = none)
    {q : QueueData} {key : Option Nat} {item : Item}
    (inv : StartupSourceQueue q) (head : (items q key).head? = some item)
    (ready : item.phase ≠ .waiting) :
    (∃ reason, fireItem p st q key item = .error reason) ∨
    ∃ out, fireItem p st q key item = .ok ⟨st, out⟩ ∧ StartupSourceQueue out ∧
      (startupDepthBudget (startScan st).keys out < startupDepthBudget (startScan st).keys q ∨
        (out.sourceDepth = q.sourceDepth ∧ out.jobs = q.jobs ∧ out.allItems.length < q.allItems.length)) := by
  obtain ⟨tail, shape⟩ := List.head?_eq_some_iff.mp head
  have allowed := inv.bodies item ((queue_head_mem shape).2 item (List.mem_cons_self ..))
  cases phase : item.phase with
  | waiting => exact (ready phase).elim
  | continued =>
    obtain ⟨next, shorter⟩ := startup_drop_head inv shape (List.Sublist.refl tail)
    exact Or.inr ⟨setItems q key tail, by simp [fireItem, phase, shape], next, Or.inr ⟨rfl, rfl, shorter⟩⟩
  | fresh =>
    have numberedInv : StartupSourceQueue (numbered q) := inv.of_same (numbered_structSame q)
    have numberedItems : items (numbered q) key = item :: tail := shape
    cases body : item.body with
    | callback cb =>
      have ok : StartupSourceBody (.callback cb) := body ▸ allowed
      obtain ⟨data, ran, same⟩ := startupCallback_same p st (numbered q) item cb ok
      have dataItems : items data key = item :: tail := by simpa only [items, same.queues] using numberedItems
      obtain ⟨next, shorter⟩ := startup_drop_head (numberedInv.of_same same) dataItems (List.Sublist.refl tail)
      refine Or.inr ⟨setItems data key tail, ?_, next, Or.inr ⟨same.depth, same.jobs, ?_⟩⟩
      · unfold fireItem
        rw [phase, body]
        change (runCallback p st (numbered q) item cb).map _ = _
        simp [ran, Except.map, dataItems]
      · simpa only [QueueData.allItems, same.queues, (numbered_structSame q).queues] using shorter
    | command cmd =>
      by_cases dead : (item.client.isSome && (clientAt st item.client).isNone) = true
      · obtain ⟨next, shorter⟩ := startup_drop_head numberedInv numberedItems (prune_sublist item.group tail)
        refine Or.inr ⟨setItems (numbered q) key (prune item.group tail), ?_, next, Or.inr ⟨rfl, rfl, shorter⟩⟩
        unfold fireItem
        rw [phase, body]
        change (if (item.client.isSome && (clientAt st item.client).isNone) = true then _ else _) = _
        rw [ite_eq_left dead]
        change Except.ok (⟨st, setItems (numbered q) key (prune item.group ((items (numbered q) key).drop 1))⟩ : QState) = _
        simp [numberedItems]
      · have live (cid : Nat) (cl : item.client = some cid) : (clientAt st (some cid)).isSome = true := by
          rw [cl] at dead
          cases h : clientAt st (some cid) <;> simp_all
        have source : cmdNameStr cmd = "source-file" := by simpa only [body, StartupSourceBody] using allowed
        have fired : fireItem p st q key item = fireCommand p st (numbered q) key item cmd := by
          unfold fireItem
          rw [phase, body]
          change (if (item.client.isSome && (clientAt st item.client).isNone) = true then _ else _) = _
          rw [ite_eq_right dead]
          rfl
        rcases fireStartupSourceCommand_partial quiet noErrorHook numberedInv numberedItems source live with
          ⟨reason, ran⟩ | ⟨out, ran, next, decreases⟩
        · exact Or.inl ⟨reason, fired.trans ran⟩
        · exact Or.inr ⟨out, fired.trans ran, next, decreases⟩

def StartupSourceTerminal (st : State) (res : Result) : Prop :=
  match res with
  | .done final | .blocked final =>
    final.state = st ∧ StartupSourceQueue final.queue ∧ final.queue.jobs = [] ∧ final.queue.SourceDepthCovers
  | .outside _ => True
  | .exhausted => False

theorem startupSource_stopped {st : State} {data : QueueData}
    (valid : StartupSourceQueue data) (jobs : data.jobs = []) :
    StartupSourceTerminal st (stopped ⟨st, data⟩) := by
  have covers : data.SourceDepthCovers := by
    intro key
    have noCallbacks : data.allItems.countP (sourceCallbackFor key) = 0 := by
      apply List.countP_eq_zero.mpr
      intro item member
      have allowed := valid.bodies item member
      cases body : item.body with
      | command cmd => simp [sourceCallbackFor, body]
      | callback cb =>
        cases cb <;> simp [StartupSourceBody, sourceCallbackFor, body] at allowed ⊢
    simp [QueueData.openSources, jobs, noCallbacks]
  unfold stopped
  split <;> exact ⟨rfl, valid, jobs, covers⟩

theorem startupSource_action_stop {p : Params} {st : State} {data : QueueData} {scan : Scan}
    (valid : StartupSourceQueue data) (stop : action p data scan = .stop) :
    StartupSourceTerminal st (stopped ⟨st, data⟩) :=
  startupSource_stopped valid (action_stop_jobs stop)

theorem startupSource_advance {p : Params} {st : State} {data : QueueData} {scan : Scan}
    {next : QState} {nextScan : Scan}
    (valid : StartupSourceQueue data)
    (quiet : ∀ cmd, cmdNameStr cmd = "source-file" → (p.metadata cmd.name).afterHook = false)
    (noErrorHook : ∀ target, hookOption st target (Parse.bytes "command-error") = none)
    (reads : SourceReadBodies p st data scan StartupSourceBody)
    (ran : advance p ⟨st, data⟩ (action p data scan) scan = .ok (next, nextScan)) :
    next.state = st ∧ StartupSourceQueue next.queue ∧
      SourceStartupLt (sourceStartupRank (startScan st).keys next nextScan)
        (sourceStartupRank (startScan st).keys ⟨st, data⟩ scan) := by
  cases act : action p data scan with
  | stop | outside _ => simp [act, advance] at ran
  | rescan =>
    have progress := action_rescan_progressed p data scan act
    simp only [act, advance, Except.ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl⟩ := ran
    refine ⟨rfl, valid, ?_⟩
    unfold SourceStartupLt sourceStartupRank
    exact .right _ (.right _ (.right _ (by simp [startScan, progress])))
  | complete job =>
    have member := action_complete_mem p data scan job act
    obtain ⟨batch, work⟩ := valid.jobs job member
    cases done : completeJob p st data job with
    | error reason => simp [act, advance, done] at ran
    | ok out =>
      simp only [act, advance, done, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      obtain ⟨eff, jobs, decreases⟩ :=
        completeSourceJob_startup_spec valid.cfg member work (reads job act) trivial valid.bodies done
      refine ⟨rfl, ⟨eff.cfg.trans valid.cfg, eff.eventWaiters.trans valid.noWaiters, eff.bodies,
        fun j hj => (jobs j hj).elim id (valid.jobs j)⟩, ?_⟩
      unfold SourceStartupLt sourceStartupRank startupDepthBudget
      dsimp only
      rw [eff.depth]
      exact .right _ (.left _ _ decreases)
  | fire key item rest =>
    obtain ⟨head, ready⟩ := action_fire_spec p data scan key item rest act
    rcases fireStartupSourceItem_partial quiet noErrorHook valid head ready with
      ⟨reason, fired⟩ | ⟨out, fired, kept, decreased | ⟨depth, jobs, length⟩⟩
    · change fireItem p st data key item = .error reason at fired
      simp [act, advance, fired] at ran
    all_goals
      change fireItem p st data key item = .ok ⟨st, out⟩ at fired
      simp only [act, advance, fired, Except.ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      refine ⟨rfl, kept, ?_⟩
      unfold SourceStartupLt sourceStartupRank
    · exact .left _ _ decreased
    · simp only [startupDepthBudget, startupSourceWork, depth, jobs]
      exact .right _ (.right _ (.left _ _ length))

theorem drain_startup_sources_terminate_with_outside {p : Params} (q : QState)
    (inv : StartupSourceQueue q.queue)
    (quiet : ∀ cmd, cmdNameStr cmd = "source-file" → (p.metadata cmd.name).afterHook = false)
    (noErrorHook : ∀ target, hookOption q.state target (Parse.bytes "command-error") = none)
    (reads : ∀ data scan, SourceReadBodies p q.state data scan StartupSourceBody) :
    ∃ fuel, StartupSourceTerminal q.state (drain p fuel q (startScan q.state)) := by
  let st := q.state
  have terminates (rank : Nat × Nat × (Nat × Nat)) :
      ∀ data scan, sourceStartupRank (startScan st).keys ⟨st, data⟩ scan = rank →
        StartupSourceQueue data → ∃ fuel, StartupSourceTerminal st (drain p fuel ⟨st, data⟩ scan) := by
    induction rank using sourceStartupLt_wf.induction with
    | h rank ih =>
      intro data scan equal valid
      cases step : advance p ⟨st, data⟩ (action p data scan) scan with
      | ok pair =>
        obtain ⟨⟨state, out⟩, next⟩ := pair
        obtain ⟨same, kept, less⟩ := startupSource_advance valid quiet noErrorHook (reads data scan) step
        change state = st at same
        subst state
        obtain ⟨fuel, result⟩ := ih _ (equal ▸ less) out next rfl kept
        exact ⟨fuel + 1, by simpa only [drain, step] using result⟩
      | error result =>
        refine ⟨1, ?_⟩
        simp only [drain, step]
        cases act : action p data scan with
        | stop =>
          simp only [act, advance, Except.error.injEq] at step
          rw [← step]
          exact startupSource_action_stop valid act
        | outside reason =>
          simp only [act, advance, Except.error.injEq] at step
          rw [← step]
          trivial
        | rescan => simp [act, advance] at step
        | complete job =>
          cases fired : completeJob p st data job <;> simp [act, advance, fired] at step
          rw [← step]
          trivial
        | fire key item rest =>
          cases fired : fireItem p st data key item <;> simp [act, advance, fired] at step
          rw [← step]
          trivial
  exact terminates _ q.queue (startScan q.state) rfl inv

end Tmuxspec.Server.Queue
