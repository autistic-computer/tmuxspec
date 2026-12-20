import Tmuxspec.Server.HooksTermBase

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

structure TermInv (StateOk : State → Prop) (p : Params) (hooks : List Bytes) (calls : Bytes → Bytes → Prop)
    (maxClients : Nat) (s : QState) (scan : Scan) (surplus : Option Nat → Nat := fun _ => 0)
    (finished : Bool := true) : Prop where
  wf : s.queue.WellFormed surplus
  cfg : s.queue.cfgFinished = finished
  cb : CtxBound s.queue
  stateOk : StateOk s.state
  pendingHooksOk : PendingHooksOk StateOk s.queue
  clientsLe : s.state.clients.length ≤ maxClients
  openClients : ∀ cid, s.queue.openSources (some cid) > 0 → cid < maxClients
  openLe : ∀ k, s.queue.openSources k ≤ 50
  noClientlessErr : NoClientlessParseError s.queue
  cmdsOk : ∀ it ∈ s.queue.allItems, ∀ cmd, it.body = .command cmd →
    CmdInGraph p hooks calls (contextAt s.queue it.context) cmd
  jobsOk : ∀ j ∈ s.queue.jobs, JobOk p hooks calls s.queue j
  scanInv : ScanInv s scan

def startupDepthBudget (owners : List (Option Nat)) (q : QueueData) : Nat :=
  (owners.map fun owner => 50 - (get q.sourceDepth owner).getD 0).sum

def sourceJobWork (job : Job) : Nat :=
  match job.work with
  | .source batch => batch.files.length + 1
  | _ => 0

def startupSourceWork (q : QueueData) : Nat :=
  (q.jobs.map sourceJobWork).sum

theorem sum_map_mono {xs : List α} {f g : α → Nat} (le : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    exact Nat.add_le_add (le a (List.mem_cons_self ..)) (ih fun x hx => le x (List.mem_cons_of_mem a hx))

theorem sum_map_strict {xs : List α} {f g : α → Nat} (le : ∀ x ∈ xs, f x ≤ g x)
    {key : α} (member : key ∈ xs) (lt : f key < g key) : (xs.map f).sum < (xs.map g).sum := by
  induction xs with
  | nil => cases member
  | cons a xs ih =>
    have tailLe (x : α) (hx : x ∈ xs) := le x (List.mem_cons_of_mem a hx)
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.add_lt_add_of_lt_of_le lt (sum_map_mono tailLe)
    · exact Nat.add_lt_add_of_le_of_lt (le a (List.mem_cons_self ..)) (ih tailLe tail)

private theorem sum_filter_le (f : α → Nat) (p : α → Bool) (xs : List α) :
    ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases h : p x = true
    · simpa [h] using Nat.add_le_add_left ih (f x)
    · simp [h]
      omega

theorem sourceWork_remove {jobs : List Job} {job : Job} (member : job ∈ jobs) :
    (((jobs.filter (·.id != job.id)).map sourceJobWork).sum + sourceJobWork job) ≤
      (jobs.map sourceJobWork).sum := by
  induction jobs with
  | nil => cases member
  | cons j jobs ih =>
    rcases List.mem_cons.mp member with rfl | member
    · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      have := sum_filter_le sourceJobWork (·.id != job.id) jobs
      omega
    · have h := ih member
      by_cases sameId : j.id = job.id <;> simp [sameId] <;> omega

def sourceOwners (maxClients : Nat) : List (Option Nat) :=
  none :: (List.range maxClients).map some

def startupReadBudget (maxClients : Nat) (q : QueueData) (surplus : Option Nat → Nat) : Nat :=
  ((sourceOwners maxClients).map fun k => 50 - (q.jobs.countP (sourceJobFor k) + surplus k)).sum

def QueuePhaseLt (finished : Bool) (maxClients : Nat) (ctxRank : Context → Nat)
    (after before : QueueData) (afterSurplus beforeSurplus : Option Nat → Nat) : Prop :=
  let old := MSetLt ElemLt (queueElems (50 * (maxClients + 1)) ctxRank after)
    (queueElems (50 * (maxClients + 1)) ctxRank before)
  if finished then old ∧ afterSurplus = beforeSurplus else
    startupReadBudget maxClients after afterSurplus < startupReadBudget maxClients before beforeSurplus ∨
    startupReadBudget maxClients after afterSurplus = startupReadBudget maxClients before beforeSurplus ∧
    (startupSourceWork after < startupSourceWork before ∨
      startupSourceWork after = startupSourceWork before ∧ old)

theorem sourceJob_count_filter (jobs : List Job) (key : Option Nat) :
    (jobs.filter isSourceJob).countP (sourceJobFor key) = jobs.countP (sourceJobFor key) := by
  induction jobs with
  | nil => rfl
  | cons job jobs ih =>
    cases work : job.work <;> simp [List.filter_cons, List.countP_cons, isSourceJob, sourceJobFor, work, ih]

theorem sourceJob_work_filter (jobs : List Job) :
    ((jobs.filter isSourceJob).map sourceJobWork).sum = (jobs.map sourceJobWork).sum := by
  induction jobs with
  | nil => rfl
  | cons job jobs ih =>
    cases work : job.work <;> simp [List.filter_cons, isSourceJob, sourceJobWork, work, ih]

theorem QueuePhaseLt.ordinary {finished : Bool} {maxClients : Nat} {ctxRank : Context → Nat}
    {after before : QueueData} (surplus : Option Nat → Nat)
    (rank : MSetLt ElemLt (queueElems (50 * (maxClients + 1)) ctxRank after)
      (queueElems (50 * (maxClients + 1)) ctxRank before))
    (jobs : finished = false → after.jobs.filter isSourceJob = before.jobs.filter isSourceJob) :
    QueuePhaseLt finished maxClients ctxRank after before surplus surplus := by
  cases finished with
  | true => exact ⟨rank, rfl⟩
  | false =>
    have same := jobs rfl
    have counts (key : Option Nat) : after.jobs.countP (sourceJobFor key) = before.jobs.countP (sourceJobFor key) := by
      rw [← sourceJob_count_filter, ← sourceJob_count_filter before.jobs, same]
    have work : startupSourceWork after = startupSourceWork before := by
      unfold startupSourceWork
      rw [← sourceJob_work_filter, ← sourceJob_work_filter before.jobs, same]
    exact Or.inr ⟨by simp [startupReadBudget, counts], Or.inr ⟨work, rank⟩⟩

theorem QueuePhaseLt.changeBefore {finished : Bool} {maxClients : Nat} {ctxRank : Context → Nat}
    {after before earlier : QueueData} {afterSurplus beforeSurplus : Option Nat → Nat}
    (step : QueuePhaseLt finished maxClients ctxRank after before afterSurplus beforeSurplus)
    (jobs : before.jobs = earlier.jobs)
    (elems : queueElems (50 * (maxClients + 1)) ctxRank before =
      queueElems (50 * (maxClients + 1)) ctxRank earlier) :
    QueuePhaseLt finished maxClients ctxRank after earlier afterSurplus beforeSurplus := by
  simpa only [QueuePhaseLt, startupReadBudget, startupSourceWork, jobs, elems] using step

theorem startupReadBudget_increase {maxClients : Nat} {before after : QueueData}
    {oldSurplus newSurplus : Option Nat → Nat} {owner : Option Nat}
    (ownerBound : ∀ cid, owner = some cid → cid < maxClients)
    (below : before.jobs.countP (sourceJobFor owner) + oldSurplus owner < 50)
    (increase : ∀ k, after.jobs.countP (sourceJobFor k) + newSurplus k =
      before.jobs.countP (sourceJobFor k) + oldSurplus k + (if owner == k then 1 else 0)) :
    startupReadBudget maxClients after newSurplus < startupReadBudget maxClients before oldSurplus := by
  refine sum_map_strict (key := owner) (fun k _ => ?_) ?_ ?_
  · rw [increase]
    omega
  · cases h : owner with
    | none => simp [sourceOwners]
    | some cid => simp [sourceOwners, ownerBound cid h]
  · rw [increase]
    simp only [beq_self_eq_true, ↓reduceIte]
    omega

theorem startupReadBudget_eq {maxClients : Nat} {before after : QueueData}
    {oldSurplus newSurplus : Option Nat → Nat}
    (same : ∀ k, after.jobs.countP (sourceJobFor k) + newSurplus k =
      before.jobs.countP (sourceJobFor k) + oldSurplus k) :
    startupReadBudget maxClients after newSurplus = startupReadBudget maxClients before oldSurplus := by
  simp [startupReadBudget, same]

theorem QueueData.WellFormed.startupReadBudget_below {q : QueueData} (wf : q.WellFormed surplus)
    {owner : Option Nat} (below : (get q.sourceDepth owner).getD 0 < 50) :
    q.jobs.countP (sourceJobFor owner) + surplus owner < 50 := by
  rw [wf.sourceDepth, QueueData.openSources] at below
  omega

theorem flatMap_congr {α β : Type} {xs : List α} {f g : α → List β}
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.flatMap_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem list_map_id_of_mem {α : Type} {xs : List α} {f : α → α}
    (h : ∀ x ∈ xs, f x = x) : xs.map f = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem mem_fst_of_mem_zipIdx {α : Type} {xs : List α} {n : Nat} {a : α} {i : Nat}
    (h : (a, i) ∈ xs.zipIdx n) : a ∈ xs := by
  induction xs generalizing n with
  | nil => simp [List.zipIdx] at h
  | cons x rest ih =>
    simp only [List.zipIdx_cons, List.mem_cons] at h
    rcases h with hEq | hR
    · cases hEq; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem x (ih hR)

def CtxPres (a b : QueueData) : Prop :=
  a.nextId ≤ b.nextId ∧
  ∀ id, id < a.nextId →
    (contextAt b id).noHooks = (contextAt a id).noHooks ∧
    (contextAt b id).globalHook = (contextAt a id).globalHook ∧
    (contextAt b id).formats = (contextAt a id).formats

theorem ctxPres_refl (q : QueueData) : CtxPres q q :=
  ⟨Nat.le_refl _, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

theorem ctxPres_trans {a b c : QueueData} (ab : CtxPres a b) (bc : CtxPres b c) : CtxPres a c := by
  refine ⟨Nat.le_trans ab.1 bc.1, fun id hid => ?_⟩
  have h1 := ab.2 id hid
  have h2 := bc.2 id (Nat.lt_of_lt_of_le hid ab.1)
  exact ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem ctxPres_of_structSame {a b : QueueData} (s : StructSame a b) : CtxPres a b :=
  ⟨by rw [s.nextId]; exact Nat.le_refl _, fun id _ => by simp [contextAt, s.contexts]⟩

theorem ctxPres_freshContext (q : QueueData) (cb : CtxBound q) (ctx : Context) :
    CtxPres q (freshContext q ctx).1 := by
  refine ⟨Nat.le_succ _, fun id hid => ?_⟩
  rw [contextAt_freshContext_lt q cb ctx id hid]
  exact ⟨rfl, rfl, rfl⟩

theorem ctxPres_writeCurrent (q : QueueData) (id : Nat) (cur : Option Find.FindState)
    (saved : Option Sessions.SavedTarget := none) :
    CtxPres q (writeCurrent q id cur saved) := by
  cases cur with
  | none => exact ctxPres_refl q
  | some c =>
    refine ⟨Nat.le_refl _, fun cid _ => ?_⟩
    unfold writeCurrent contextAt
    dsimp only
    by_cases hEq : cid = id
    · subst hEq
      rw [get_put_same]
      simp [contextAt]
    · rw [get_put_ne q.contexts id cid _ (Ne.symm hEq)]
      exact ⟨rfl, rfl, rfl⟩

theorem ctxBound_of_get_isSome {q : QueueData} (cb : CtxBound q) {c : Nat}
    (h : (get q.contexts c).isSome = true) : c < q.nextId := by
  cases hg : get q.contexts c with
  | none => simp [hg] at h
  | some v =>
    unfold get at hg
    obtain ⟨e, hf, _⟩ := Option.map_eq_some_iff.mp hg
    have hMem := List.mem_of_find?_eq_some hf
    have hPred := List.find?_some hf
    have hEq : e.1 = c := beq_iff_eq.mp hPred
    exact hEq ▸ cb.keys e hMem

theorem ctxBound_of_same_ctx_items {a b : QueueData} (cb : CtxBound a)
    (hCtx : b.contexts = a.contexts) (hNext : a.nextId ≤ b.nextId)
    (hItems : ∀ it ∈ b.allItems, it.context < b.nextId) : CtxBound b :=
  ⟨fun e he => Nat.lt_of_lt_of_le (cb.keys e (hCtx ▸ he)) hNext, hItems⟩

theorem ctxBound_changePhase {q : QueueData} (cb : CtxBound q) (id : Nat) (ph : Phase) :
    CtxBound (changePhase q id ph) := by
  refine ctxBound_of_same_ctx_items cb rfl (Nat.le_refl _) (fun it hit => ?_)
  unfold QueueData.allItems changePhase at hit
  dsimp only at hit
  obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
  obtain ⟨e0, hE0, rfl⟩ := List.mem_map.mp hE
  obtain ⟨it0, hIt0, rfl⟩ := List.mem_map.mp hIt
  have hOrig : it0 ∈ q.allItems := List.mem_flatMap.mpr ⟨e0, hE0, hIt0⟩
  split <;> exact cb.items it0 hOrig

theorem ctxBound_continueItems {q : QueueData} (cb : CtxBound q) (ids : List Nat) :
    CtxBound (continueItems q ids) := by
  have hFold : ∀ (xs : List Nat) (d : QueueData), CtxBound d →
      CtxBound (xs.foldl (fun acc id => changePhase acc id .continued) d) := by
    intro xs
    induction xs with
    | nil => intro d h; exact h
    | cons x rest ih => intro d h; exact ih _ (ctxBound_changePhase h x .continued)
  have hRes := hFold ids q cb
  exact ⟨hRes.keys, hRes.items⟩

theorem ctxBound_setItems_sub {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (key : Option Nat) (xs : List Item) (hXs : ∀ it ∈ xs, it.context < q.nextId) :
    CtxBound (setItems q key xs) := by
  refine ctxBound_of_same_ctx_items cb rfl (Nat.le_refl _) (fun it hit => ?_)
  obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
  rcases put_mem_nodup q.queues wf.queueKeys key xs e hE with rfl | ⟨hOld, _⟩
  · exact hXs it hIt
  · exact cb.items it (List.mem_flatMap.mpr ⟨e, hOld, hIt⟩)

theorem ctxBound_append {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (key : Option Nat) (ctx : Nat) (hCtx : ctx < q.nextId) (bodies : List Body) :
    CtxBound (append q key ctx bodies) := by
  unfold append mkItems
  dsimp only
  refine ctxBound_of_same_ctx_items cb rfl (Nat.le_add_right _ _) (fun it hit => ?_)
  obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
  rcases put_mem_nodup q.queues wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
  · rcases List.mem_append.mp hIt with hOldIt | hNewIt
    · have hMemOld : it ∈ q.allItems := by
        unfold items at hOldIt
        cases hg : get q.queues key with
        | none => simp [hg] at hOldIt
        | some list =>
          simp only [hg, Option.getD_some] at hOldIt
          exact List.mem_flatMap.mpr ⟨(key, list), (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hg, hOldIt⟩
      exact Nat.lt_of_lt_of_le (cb.items it hMemOld) (Nat.le_add_right _ _)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hNewIt
      exact Nat.lt_of_lt_of_le hCtx (Nat.le_add_right _ _)
  · exact Nat.lt_of_lt_of_le (cb.items it (List.mem_flatMap.mpr ⟨e, hOld, hIt⟩)) (Nat.le_add_right _ _)

theorem ctxBound_insertAfter {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (anchor : Nat) (client : Option Nat) (ctx : Nat) (hCtx : ctx < q.nextId) (bodies : List Body) :
    CtxBound (insertAfter q anchor client ctx bodies).1 := by
  unfold insertAfter
  cases hf : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none => exact cb
  | some entry =>
    obtain ⟨key, list⟩ := entry
    have hEntryMem : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hf
    have hHas := List.find?_some hf
    dsimp only at hHas
    obtain ⟨a, rest, hAft, _, hSplit⟩ := span_split_mem list anchor hHas
    dsimp only [mkItems]
    refine ctxBound_of_same_ctx_items cb rfl (Nat.le_add_right _ _) (fun it hit => ?_)
    obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
    rcases put_mem_nodup q.queues wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
    · rw [hAft] at hIt
      rcases List.mem_append.mp hIt with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · have hInList : it ∈ list := by rw [hSplit]; exact List.mem_append_left _ h1
            exact Nat.lt_of_lt_of_le (cb.items it (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, hInList⟩)) (Nat.le_add_right _ _)
          · have hInList : it ∈ list := by
              simp only [List.take_succ_cons, List.take_zero, List.mem_singleton] at h2
              rw [hSplit, h2]; exact List.mem_append_right _ (List.mem_cons_self ..)
            exact Nat.lt_of_lt_of_le (cb.items it (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, hInList⟩)) (Nat.le_add_right _ _)
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3
          exact Nat.lt_of_lt_of_le hCtx (Nat.le_add_right _ _)
      · have hInList : it ∈ list := by
          simp only [List.drop_succ_cons, List.drop_zero] at h4
          rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem a h4)
        exact Nat.lt_of_lt_of_le (cb.items it (List.mem_flatMap.mpr ⟨(key, list), hEntryMem, hInList⟩)) (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (cb.items it (List.mem_flatMap.mpr ⟨e, hOld, hIt⟩)) (Nat.le_add_right _ _)

theorem sourceCbsBehind_append (xs ys : List Item) :
    sourceCbsBehind (xs ++ ys) = sourceCbsBehind xs + sourceCbsBehind ys :=
  List.countP_append

theorem sourceCbsBehind_eq_zero {xs : List Item} (h : ∀ x ∈ xs, isSourceCompleteCb x = false) :
    sourceCbsBehind xs = 0 :=
  List.countP_eq_zero.mpr (fun x hx => by simp [h x hx])

theorem sourceCbsBehind_prune (g : Nat) (xs : List Item) :
    sourceCbsBehind (prune g xs) = sourceCbsBehind xs := by
  unfold prune sourceCbsBehind
  split
  · rfl
  · rename_i hNe
    induction xs with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, List.countP_cons]
      cases hCb : isSourceCompleteCb a with
      | true =>
        have hGrp : a.group = 0 := by
          unfold isSourceCompleteCb at hCb
          unfold Item.group
          cases hB : a.body with
          | command _ => simp [hB] at hCb
          | callback _ => rfl
        have hKeep : (a.group != g) = true := by
          rw [hGrp]
          cases hG : (g == 0) with
          | true => simp [hG] at hNe
          | false =>
            have hg0 : g ≠ 0 := fun eq => by subst eq; simp at hG
            simp [hg0.symm]
        simp [hKeep, hCb, ih]
      | false =>
        split <;> simp [hCb, ih]

theorem sourceJobsCovering_congr {jobs : List Job} {ids1 ids2 : List Nat}
    (h : ∀ j ∈ jobs, ∀ batch, j.work = .source batch → ids1.contains batch.tail = ids2.contains batch.tail) :
    sourceJobsCovering jobs ids1 = sourceJobsCovering jobs ids2 := by
  unfold sourceJobsCovering
  apply List.countP_congr
  intro j hj
  cases hw : j.work with
  | shell _ _ => rfl
  | commands _ => rfl
  | source batch => simp only [h j hj batch hw]

theorem sourceJobsCovering_eq_zero {jobs : List Job} {ids : List Nat}
    (h : ∀ j ∈ jobs, ∀ batch, j.work = .source batch → batch.tail ∉ ids) :
    sourceJobsCovering jobs ids = 0 := by
  unfold sourceJobsCovering
  apply List.countP_eq_zero.mpr
  intro j hj
  cases hw : j.work with
  | shell _ _ => simp
  | commands _ => simp
  | source batch =>
    intro hC
    exact h j hj batch hw (List.contains_iff_mem.mp hC)

theorem sourceJobsCovering_append (j1 j2 : List Job) (ids : List Nat) :
    sourceJobsCovering (j1 ++ j2) ids = sourceJobsCovering j1 ids + sourceJobsCovering j2 ids :=
  List.countP_append

theorem sourceJobsCovering_filter_drop_other {jobs : List Job} {j : Job} {ids : List Nat}
    (hNot : ∀ batch, j.work = .source batch → batch.tail ∉ ids)
    (hNd : (jobs.map Job.id).Nodup) (hMem : j ∈ jobs) :
    sourceJobsCovering (jobs.filter (·.id != j.id)) ids = sourceJobsCovering jobs ids := by
  induction jobs with
  | nil => cases hMem
  | cons a as ih =>
    obtain ⟨hFresh, hRest⟩ := List.nodup_cons.mp hNd
    rcases List.mem_cons.mp hMem with rfl | hIn
    · have hNoDup : as.filter (·.id != j.id) = as :=
        List.filter_eq_self.mpr (fun x hx => by
          simp only [bne_iff_ne]
          intro eq
          exact hFresh (List.mem_map.mpr ⟨x, hx, eq⟩))
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hNoDup]
      unfold sourceJobsCovering
      rw [List.countP_cons]
      cases hw : j.work with
      | shell _ _ => simp
      | commands _ => simp
      | source batch =>
        have hN := hNot batch hw
        have hC : ids.contains batch.tail = false := by
          cases h : ids.contains batch.tail with
          | false => rfl
          | true => exact (hN (List.contains_iff_mem.mp h)).elim
        dsimp only
        simp [hC]
        exact hN
    · have hNe : a.id ≠ j.id := fun eq => hFresh (List.mem_map.mpr ⟨j, hIn, eq.symm⟩)
      have hB : (a.id != j.id) = true := by simp [hNe]
      simp only [List.filter_cons, hB, ↓reduceIte]
      unfold sourceJobsCovering at *
      rw [List.countP_cons, List.countP_cons, ih hRest hIn]

theorem sourceJobsCovering_filter_drop_hit {jobs : List Job} {j : Job} {batch : SourceBatch} {ids : List Nat}
    (hW : j.work = .source batch) (hHit : batch.tail ∈ ids)
    (hNd : (jobs.map Job.id).Nodup) (hMem : j ∈ jobs) :
    sourceJobsCovering (jobs.filter (·.id != j.id)) ids + 1 = sourceJobsCovering jobs ids := by
  induction jobs with
  | nil => cases hMem
  | cons a as ih =>
    obtain ⟨hFresh, hRest⟩ := List.nodup_cons.mp hNd
    rcases List.mem_cons.mp hMem with rfl | hIn
    · have hNoDup : as.filter (·.id != j.id) = as :=
        List.filter_eq_self.mpr (fun x hx => by
          simp only [bne_iff_ne]
          intro eq
          exact hFresh (List.mem_map.mpr ⟨x, hx, eq⟩))
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hNoDup]
      unfold sourceJobsCovering
      rw [List.countP_cons]
      simp [hW, List.contains_iff_mem.mpr hHit]
      exact hHit
    · have hNe : a.id ≠ j.id := fun eq => hFresh (List.mem_map.mpr ⟨j, hIn, eq.symm⟩)
      have hB : (a.id != j.id) = true := by simp [hNe]
      simp only [List.filter_cons, hB, ↓reduceIte]
      unfold sourceJobsCovering at *
      rw [List.countP_cons, List.countP_cons]
      have hRec := ih hRest hIn
      omega

theorem queueListElems_congr {M : Nat} {ctxRank : Context → Nat} {q1 q2 : QueueData}
    {xs : List Item}
    (hDepth : ∀ pre x suf, xs = pre ++ x :: suf → x.phase = .fresh →
      (∃ cmd, x.body = .command cmd) → itemDepth q2.jobs x suf = itemDepth q1.jobs x suf)
    (hCtx : ∀ x ∈ xs, x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      globalTierOf (contextAt q2 x.context) = globalTierOf (contextAt q1 x.context) ∧
      ctxRank (contextAt q2 x.context) = ctxRank (contextAt q1 x.context)) :
    queueListElems M ctxRank q2 xs = queueListElems M ctxRank q1 xs := by
  induction xs with
  | nil => rfl
  | cons x suf ih =>
    have hTail := ih
      (fun pre y s heq => hDepth (x :: pre) y s (by rw [heq]; rfl))
      (fun y hy => hCtx y (List.mem_cons_of_mem x hy))
    unfold queueListElems
    rw [hTail]
    cases hPh : x.phase with
    | waiting => rfl
    | continued => rfl
    | fresh =>
      cases hB : x.body with
      | callback _ => rfl
      | command cmd =>
        have hD := hDepth [] x suf rfl hPh ⟨cmd, hB⟩
        obtain ⟨hG, hR⟩ := hCtx x (List.mem_cons_self ..) hPh ⟨cmd, hB⟩
        simp only [hD, hG, hR]

theorem queueListElems_append_noSrc {M : Nat} {ctxRank : Context → Nat} {q : QueueData}
    (xs ys : List Item)
    (hNoCb : ∀ y ∈ ys, isSourceCompleteCb y = false)
    (hNoJob : ∀ j ∈ q.jobs, ∀ b, j.work = .source b → b.tail ∉ ys.map Item.id) :
    queueListElems M ctxRank q (xs ++ ys) =
      queueListElems M ctxRank q xs ++ queueListElems M ctxRank q ys := by
  induction xs with
  | nil => simp [queueListElems]
  | cons x suf ih =>
    simp only [List.cons_append, queueListElems, ih]
    cases x.phase with
    | waiting => rfl
    | continued => rfl
    | fresh =>
      cases x.body with
      | callback _ => rfl
      | command cmd =>
        have hD : itemDepth q.jobs x (suf ++ ys) = itemDepth q.jobs x suf := by
          unfold itemDepth
          rw [sourceCbsBehind_append, sourceCbsBehind_eq_zero hNoCb, Nat.add_zero]
          congr 1
          apply sourceJobsCovering_congr
          intro j hj b hw
          have hNot := hNoJob j hj b hw
          simp only [List.map_cons, List.map_append]
          by_cases hIn : b.tail ∈ (x.id :: suf.map Item.id)
          · have h1 : (x.id :: (suf.map Item.id ++ ys.map Item.id)).contains b.tail = true :=
              List.contains_iff_mem.mpr (by
                rcases List.mem_cons.mp hIn with hEq | hS
                · rw [hEq]; exact List.mem_cons_self ..
                · exact List.mem_cons_of_mem _ (List.mem_append_left _ hS))
            have h2 : (x.id :: suf.map Item.id).contains b.tail = true := List.contains_iff_mem.mpr hIn
            rw [h1, h2]
          · have hNot1 : b.tail ∉ x.id :: (suf.map Item.id ++ ys.map Item.id) := by
              intro hm
              rcases List.mem_cons.mp hm with hEq | hApp
              · exact hIn (by rw [hEq]; exact List.mem_cons_self ..)
              · rcases List.mem_append.mp hApp with hS | hY
                · exact hIn (List.mem_cons_of_mem _ hS)
                · exact hNot hY
            have h1 : (x.id :: (suf.map Item.id ++ ys.map Item.id)).contains b.tail = false := by
              cases h : (x.id :: (suf.map Item.id ++ ys.map Item.id)).contains b.tail with
              | false => rfl
              | true => exact (hNot1 (List.contains_iff_mem.mp h)).elim
            have h2 : (x.id :: suf.map Item.id).contains b.tail = false := by
              cases h : (x.id :: suf.map Item.id).contains b.tail with
              | false => rfl
              | true => exact (hIn (List.contains_iff_mem.mp h)).elim
            rw [h1, h2]
        simp only [hD, List.cons_append]

theorem queueListElems_split_head {M : Nat} {ctxRank : Context → Nat} {q : QueueData}
    (pre suf : List Item) :
    ∃ preElems, queueListElems M ctxRank q (pre ++ suf) =
      preElems ++ queueListElems M ctxRank q suf := by
  induction pre with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨pe, hPe⟩ := ih
    simp only [List.cons_append, queueListElems, hPe]
    cases x.phase with
    | waiting => exact ⟨pe, rfl⟩
    | continued => exact ⟨.cont :: pe, rfl⟩
    | fresh =>
      cases x.body with
      | callback _ => exact ⟨.callback :: pe, rfl⟩
      | command _ => exact ⟨_ :: pe, rfl⟩

theorem queueListElems_splice_perm {M : Nat} {ctxRank : Context → Nat} {q1 q2 : QueueData}
    (pre ins suf : List Item)
    (hPreDepth : ∀ p1 x p2, pre = p1 ++ x :: p2 → x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      itemDepth q2.jobs x (p2 ++ ins ++ suf) = itemDepth q1.jobs x (p2 ++ suf))
    (hSufDepth : ∀ s1 x s2, suf = s1 ++ x :: s2 → x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      itemDepth q2.jobs x s2 = itemDepth q1.jobs x s2)
    (hCtx : ∀ x ∈ pre ++ suf, x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      globalTierOf (contextAt q2 x.context) = globalTierOf (contextAt q1 x.context) ∧
      ctxRank (contextAt q2 x.context) = ctxRank (contextAt q1 x.context)) :
    ∃ insElems,
      queueListElems M ctxRank q2 (ins ++ suf) = insElems ++ queueListElems M ctxRank q2 suf ∧
      (queueListElems M ctxRank q2 (pre ++ ins ++ suf)).Perm
        (insElems ++ queueListElems M ctxRank q1 (pre ++ suf)) := by
  obtain ⟨insElems, hIns⟩ := queueListElems_split_head (M := M) (ctxRank := ctxRank) (q := q2) ins suf
  refine ⟨insElems, hIns, ?_⟩
  have hSufEq : queueListElems M ctxRank q2 suf = queueListElems M ctxRank q1 suf :=
    queueListElems_congr hSufDepth (fun x hx => hCtx x (List.mem_append_right pre hx))
  induction pre with
  | nil =>
    simp only [List.nil_append]
    rw [hIns, hSufEq]
  | cons x xs ih =>
    have hRec := ih
      (fun p1 y p2 heq => hPreDepth (x :: p1) y p2 (by rw [heq]; rfl))
      (fun y hy => hCtx y (by
        rcases List.mem_append.mp hy with h1 | h2
        · exact List.mem_append_left suf (List.mem_cons_of_mem x h1)
        · exact List.mem_append_right (x :: xs) h2))
    simp only [List.cons_append, queueListElems]
    cases hPh : x.phase with
    | waiting => exact hRec
    | continued =>
      exact (List.Perm.cons .cont hRec).trans (List.perm_middle (l₁ := insElems) (l₂ := _) (a := .cont)).symm
    | fresh =>
      cases hB : x.body with
      | callback _ =>
        exact (List.Perm.cons .callback hRec).trans (List.perm_middle (l₁ := insElems) (l₂ := _) (a := .callback)).symm
      | command cmd =>
        have hD := hPreDepth [] x xs rfl hPh ⟨cmd, hB⟩
        obtain ⟨hG, hR⟩ := hCtx x (List.mem_append_left suf (List.mem_cons_self ..)) hPh ⟨cmd, hB⟩
        have hD' : itemDepth q2.jobs x ((xs ++ ins) ++ suf) = itemDepth q1.jobs x (xs ++ suf) := hD
        rw [hD', hG, hR]
        exact (List.Perm.cons _ hRec).trans (List.perm_middle (l₁ := insElems) (l₂ := _) (a := _)).symm

theorem queueListElems_prune_sublist {M : Nat} {ctxRank : Context → Nat} {q : QueueData}
    (g : Nat) (xs : List Item)
    (hNoSrc : ∀ j ∈ q.jobs, ∀ b, j.work = .source b → ∀ it ∈ xs, it.id ≠ b.tail) :
    (queueListElems M ctxRank q (prune g xs)).Sublist (queueListElems M ctxRank q xs) := by
  unfold prune
  split
  · exact List.Sublist.refl _
  · rename_i hNe
    induction xs with
    | nil => exact List.Sublist.slnil
    | cons x suf ih =>
      have hTailNoSrc : ∀ j ∈ q.jobs, ∀ b, j.work = .source b → ∀ it ∈ suf, it.id ≠ b.tail :=
        fun j hj b hw it hit => hNoSrc j hj b hw it (List.mem_cons_of_mem x hit)
      have hRec := ih hTailNoSrc
      simp only [List.filter_cons]
      split
      · simp only [queueListElems]
        cases hPh : x.phase with
        | waiting => exact hRec
        | continued => exact List.Sublist.cons_cons _ hRec
        | fresh =>
          cases hB : x.body with
          | callback _ => exact List.Sublist.cons_cons _ hRec
          | command cmd =>
            have hD : itemDepth q.jobs x (suf.filter (·.group != g)) = itemDepth q.jobs x suf := by
              unfold itemDepth
              have hPrEq : suf.filter (·.group != g) = prune g suf := by simp [prune, hNe]
              rw [hPrEq, sourceCbsBehind_prune]
              have hZ1 : sourceJobsCovering q.jobs ((x :: prune g suf).map Item.id) = 0 := by
                apply sourceJobsCovering_eq_zero
                intro j hj b hw hm
                obtain ⟨it, hit, hid⟩ := List.mem_map.mp hm
                rcases List.mem_cons.mp hit with hEq | hInP
                · rw [hEq] at hid
                  exact hNoSrc j hj b hw x (List.mem_cons_self ..) hid
                · rw [← hPrEq] at hInP
                  exact hTailNoSrc j hj b hw it (List.mem_filter.mp hInP).1 hid
              have hZ2 : sourceJobsCovering q.jobs ((x :: suf).map Item.id) = 0 := by
                apply sourceJobsCovering_eq_zero
                intro j hj b hw hm
                obtain ⟨it, hit, hid⟩ := List.mem_map.mp hm
                exact hNoSrc j hj b hw it hit hid
              rw [hZ1, hZ2]
            rw [hD]
            exact List.Sublist.cons_cons _ hRec
      · simp only [queueListElems]
        cases x.phase with
        | waiting => exact hRec
        | continued => exact List.Sublist.cons _ hRec
        | fresh =>
          cases x.body with
          | callback _ => exact List.Sublist.cons _ hRec
          | command _ => exact List.Sublist.cons _ hRec

theorem flatMap_put_perm {α β : Type} [BEq α] [LawfulBEq α]
    (qs : List (α × List Item)) (f : List Item → List β)
    (k : α) (old new : List Item) (hGet : get qs k = some old) :
    ∃ rest, (qs.flatMap (fun e => f e.2)).Perm (f old ++ rest) ∧
      ((put qs k new).flatMap (fun e => f e.2)).Perm (f new ++ rest) := by
  induction qs with
  | nil => simp [get] at hGet
  | cons hd tl ih =>
    obtain ⟨k0, v0⟩ := hd
    by_cases hEq : k0 = k
    · subst hEq
      have hV : v0 = old := by simpa [get] using hGet
      subst hV
      exact ⟨tl.flatMap (fun e => f e.2), List.Perm.refl _, by simp [put]⟩
    · have hB : (k0 == k) = false := beq_false_of_ne hEq
      have hGetTl : get tl k = some old := by simpa [get, hB] using hGet
      obtain ⟨rest, h1, h2⟩ := ih hGetTl
      refine ⟨f v0 ++ rest, ?_, ?_⟩
      · simp only [List.flatMap_cons]
        exact (List.Perm.append_left (f v0) h1).trans (by
          have hSw := List.Perm.append_right rest (List.perm_append_comm (l₁ := f v0) (l₂ := f old))
          simpa only [List.append_assoc] using hSw)
      · simp only [put, hB, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
        exact (List.Perm.append_left (f v0) h2).trans (by
          have hSw := List.Perm.append_right rest (List.perm_append_comm (l₁ := f v0) (l₂ := f new))
          simpa only [List.append_assoc] using hSw)

theorem flatMap_put_none_perm {α β : Type} [BEq α] [LawfulBEq α]
    (qs : List (α × List Item)) (f : List Item → List β)
    (k : α) (new : List Item) (hGet : get qs k = none) :
    ((put qs k new).flatMap (fun e => f e.2)).Perm (f new ++ qs.flatMap (fun e => f e.2)) := by
  induction qs with
  | nil => simp [put]
  | cons hd tl ih =>
    obtain ⟨k0, v0⟩ := hd
    have hNe : k0 ≠ k := fun eq => by subst eq; simp [get] at hGet
    have hB : (k0 == k) = false := beq_false_of_ne hNe
    have hGetTl : get tl k = none := by simpa [get, hB] using hGet
    simp only [put, hB, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
    exact (List.Perm.append_left (f v0) (ih hGetTl)).trans (by
      have hSw := List.Perm.append_right (tl.flatMap (fun e => f e.2))
        (List.perm_append_comm (l₁ := f v0) (l₂ := f new))
      simpa only [List.append_assoc] using hSw)

theorem dropWhile_append_hit {xs ys : List Item} {t : Item} {tid : Nat}
    (hTid : t.id = tid) (hNo : ∀ u ∈ xs, u.id ≠ tid) :
    (xs ++ t :: ys).dropWhile (·.id != tid) = t :: ys := by
  induction xs with
  | nil => simp [hTid]
  | cons a as ih =>
    have hB : (a.id != tid) = true := by simp [hNo a (List.mem_cons_self ..)]
    simp only [List.cons_append, List.dropWhile_cons, hB, ↓reduceIte]
    exact ih (fun u hu => hNo u (List.mem_cons_of_mem a hu))

theorem suffixAfterItem_of_mem {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    {k : Option Nat} {list : List Item} (hE : (k, list) ∈ q.queues)
    {pre suf : List Item} {t : Item} (hSplit : list = pre ++ t :: suf) :
    suffixAfterItem q.queues t.id = suf := by
  have hNoInPre : ∀ x ∈ pre, x.id ≠ t.id := by
    intro x hx heq
    have hSub : (pre ++ t :: suf).Sublist q.allItems := by
      rw [← hSplit]
      exact sublist_flatMap_of_mem Prod.snd hE
    have hNd : ((pre ++ t :: suf).map Item.id).Nodup :=
      wf.distinct.sublist (hSub.map Item.id)
    rw [List.map_append, List.map_cons, List.nodup_append] at hNd
    exact hNd.2.2 x.id (List.mem_map.mpr ⟨x, hx, rfl⟩) t.id (List.mem_cons_self ..) heq
  have hFind : q.queues.find? (fun e => e.2.any (·.id == t.id)) = some (k, list) := by
    have hAny : list.any (·.id == t.id) = true :=
      List.any_eq_true.mpr ⟨t, by rw [hSplit]; simp, beq_self_eq_true _⟩
    cases hf : q.queues.find? (fun e => e.2.any (·.id == t.id)) with
    | none => exact (List.find?_eq_none.mp hf (k, list) hE hAny).elim
    | some e =>
      have hMemE := List.mem_of_find?_eq_some hf
      have hAnyE := List.find?_some hf
      obtain ⟨it, hit, hid⟩ := List.any_eq_true.mp hAnyE
      have hidEq : it.id = t.id := beq_iff_eq.mp hid
      by_cases hEqE : e = (k, list)
      · exact congrArg some hEqE
      · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hMemE hE hEqE hit
          (by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_self ..)) hidEq).elim
  unfold suffixAfterItem
  rw [hFind, hSplit]
  dsimp only
  rw [dropWhile_append_hit rfl hNoInPre]
  rfl

theorem suffixAfterItem_changePhase_cbs (q : QueueData) (id : Nat) (ph : Phase) (tid : Nat) :
    sourceCbsBehind (suffixAfterItem (changePhase q id ph).queues tid) =
    sourceCbsBehind (suffixAfterItem q.queues tid) := by
  unfold suffixAfterItem changePhase
  dsimp only
  have hFindMap : (q.queues.map fun e => (e.1, e.2.map fun it => if it.id == id then { it with phase := ph } else it)).find?
      (fun e => e.2.any (·.id == tid)) =
      (q.queues.find? (fun e => e.2.any (·.id == tid))).map
        (fun e => (e.1, e.2.map fun it => if it.id == id then { it with phase := ph } else it)) := by
    rw [List.find?_map]
    congr 1
    congr 1
    funext e
    simp only [Function.comp_apply, List.any_map]
    congr 1
    funext it
    simp only [Function.comp_apply]
    split <;> rfl
  rw [hFindMap]
  cases q.queues.find? (fun e => e.2.any (·.id == tid)) with
  | none => rfl
  | some e =>
    dsimp only
    have hDW : ∀ xs : List Item,
        ((xs.map fun it => if it.id == id then { it with phase := ph } else it).dropWhile (·.id != tid)) =
        (xs.dropWhile (·.id != tid)).map fun it => if it.id == id then { it with phase := ph } else it := by
      intro xs
      induction xs with
      | nil => rfl
      | cons a as iha =>
        have hIdA : (if a.id == id then { a with phase := ph } else a).id = a.id := by split <;> rfl
        simp only [List.map_cons, List.dropWhile_cons, hIdA]
        split
        · exact iha
        · rfl
    change sourceCbsBehind (List.drop 1 ((e.2.map fun it => if it.id == id then { it with phase := ph } else it).dropWhile (·.id != tid))) = _
    rw [hDW, ← List.map_drop]
    unfold sourceCbsBehind
    rw [List.countP_map]
    apply List.countP_congr
    intro it _
    simp only [Function.comp_apply]
    split <;> simp [isSourceCompleteCb]

theorem suffixAfterItem_put_sub_other {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    {key : Option Nat} {old xs : List Item} (hGet : get q.queues key = some old)
    (hSub : xs.Sublist old)
    {e : Option Nat × List Item} (hE : e ∈ q.queues) (hNeK : e.1 ≠ key)
    {it : Item} (hItE : it ∈ e.2) {tid : Nat} (hTid : it.id = tid) :
    suffixAfterItem (put q.queues key xs) tid = suffixAfterItem q.queues tid := by
  have hKeyMem : (key, old) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key old).mp hGet
  have hPutNd : ((put q.queues key xs).map Prod.fst).Nodup := put_keys_nodup q.queues key xs wf.queueKeys
  obtain ⟨a, b, hESplit⟩ := List.append_of_mem hItE
  have hOldSuf : suffixAfterItem q.queues tid = b := by
    rw [← hTid]; exact suffixAfterItem_of_mem wf hE hESplit
  have hGetE : get (put q.queues key xs) e.1 = some e.2 := by
    rw [get_put_ne q.queues key e.1 _ (Ne.symm hNeK)]
    exact (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
  have hInPut : (e.1, e.2) ∈ put q.queues key xs := (get_eq_some_iff_mem _ hPutNd e.1 e.2).mp hGetE
  have hFind : (put q.queues key xs).find? (fun p => p.2.any (·.id == tid)) = some (e.1, e.2) := by
    have hAny : e.2.any (·.id == tid) = true := List.any_eq_true.mpr ⟨it, hItE, beq_iff_eq.mpr hTid⟩
    cases hf : (put q.queues key xs).find? (fun p => p.2.any (·.id == tid)) with
    | none => exact (List.find?_eq_none.mp hf (e.1, e.2) hInPut hAny).elim
    | some e' =>
      have hMemE' := List.mem_of_find?_eq_some hf
      have hAnyE' := List.find?_some hf
      obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp hAnyE'
      have hytEq : y.id = tid := beq_iff_eq.mp hyt
      rcases put_mem_nodup q.queues wf.queueKeys key xs e' hMemE' with rfl | ⟨hOld, _⟩
      · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hKeyMem hE
          (fun eq => hNeK (congrArg Prod.fst eq).symm) (hSub.subset hy) hItE (hytEq.trans hTid.symm)).elim
      · by_cases hEqE : e' = e
        · subst hEqE; rfl
        · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hOld hE hEqE hy hItE (hytEq.trans hTid.symm)).elim
  have hNdE : (e.2.map Item.id).Nodup :=
    wf.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hE).map Item.id)
  have hNoA : ∀ u ∈ a, u.id ≠ tid := by
    intro u hu hueq
    rw [hESplit, List.map_append, List.map_cons, List.nodup_append] at hNdE
    exact hNdE.2.2 u.id (List.mem_map.mpr ⟨u, hu, rfl⟩) it.id (List.mem_cons_self ..) (hueq.trans hTid.symm)
  unfold suffixAfterItem
  rw [hFind, hESplit]
  dsimp only
  rw [dropWhile_append_hit hTid hNoA]
  simp only [List.drop_succ_cons, List.drop_zero]
  exact hOldSuf.symm

theorem jobElem_congr {M : Nat} {ctxRank : Context → Nat} {q1 q2 : QueueData} {j : Job}
    (hCtx : globalTierOf (contextAt q2 j.prepared.parent.context) = globalTierOf (contextAt q1 j.prepared.parent.context) ∧
      ctxRank (contextAt q2 j.prepared.parent.context) = ctxRank (contextAt q1 j.prepared.parent.context))
    (hCmdSuf : ∀ v, j.work = .commands (some v) → j.background = false →
      sourceCbsBehind (suffixAfterItem q2.queues j.prepared.parent.id) =
      sourceCbsBehind (suffixAfterItem q1.queues j.prepared.parent.id))
    (hSrcSuf : ∀ b, j.work = .source b →
      sourceJobDepth q2 b = sourceJobDepth q1 b) :
    jobElem M ctxRank q2 j = jobElem M ctxRank q1 j := by
  unfold jobElem
  cases hw : j.work with
  | shell _ _ => rfl
  | commands opt =>
    cases opt with
    | none => rfl
    | some v =>
      cases hBg : j.background with
      | true => rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hCtx.1, hCtx.2, hCmdSuf v hw hBg]
  | source b =>
    dsimp only
    rw [hCtx.1, hSrcSuf b hw]

theorem queueElems_of_ctx_same {pending : Option Nat} {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q1 q2 : QueueData} (wf : q1.WellFormedWith pending surplus) (cb : CtxBound q1)
    (hQ : q2.queues = q1.queues) (hJ : q2.jobs = q1.jobs) (hCP : CtxPres q1 q2) :
    queueElems M (ctxRankOf hooks rank) q2 = queueElems M (ctxRankOf hooks rank) q1 := by
  unfold queueElems
  rw [hQ, hJ]
  congr 1
  · apply flatMap_congr
    intro e he
    apply queueListElems_congr
    · intro _ _ _ _ _ _; rw [hJ]
    · intro x hx _ _
      have hLt := cb.items x (List.mem_flatMap.mpr ⟨e, he, hx⟩)
      obtain ⟨hNH, hGH, hFmt⟩ := hCP.2 x.context hLt
      exact ⟨globalTierOf_congr hNH hGH, ctxRankOf_congr hNH hFmt⟩
  · apply List.map_congr_left
    intro j hj
    cases hw : j.work with
    | shell _ _ => simp [jobElem, hw]
    | commands opt =>
      cases opt with
      | none => simp [jobElem, hw]
      | some v =>
        cases hBg : j.background with
        | true => simp [jobElem, hw, hBg]
        | false =>
          have hLt := ctxBound_of_get_isSome cb (wf.jobContexts j hj hBg)
          obtain ⟨hNH, hGH, hFmt⟩ := hCP.2 j.prepared.parent.context hLt
          simp only [jobElem, hw, hBg, Bool.false_eq_true, ↓reduceIte, hQ]
          rw [globalTierOf_congr hNH hGH, ctxRankOf_congr hNH hFmt]
    | source b =>
      have hBg := (wf.sourceJobs j hj b hw).1
      have hLt := ctxBound_of_get_isSome cb (wf.jobContexts j hj hBg)
      obtain ⟨hNH, hGH, _⟩ := hCP.2 j.prepared.parent.context hLt
      simp only [jobElem, hw, sourceJobDepth, hQ]
      rw [globalTierOf_congr hNH hGH]

theorem queueElems_of_structSame {pending : Option Nat} {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q1 q2 : QueueData} (wf : q1.WellFormedWith pending surplus) (cb : CtxBound q1) (s : StructSame q1 q2) :
    queueElems M (ctxRankOf hooks rank) q2 = queueElems M (ctxRankOf hooks rank) q1 :=
  queueElems_of_ctx_same wf cb s.queues s.jobs (ctxPres_of_structSame s)

theorem queueElems_changePhase_to_continued {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (id : Nat)
    (hNotFresh : ∀ it ∈ q.allItems, it.id = id → it.phase ≠ .fresh) :
    ∃ rep, (∀ e ∈ rep, e = .cont) ∧
      (queueElems M (ctxRankOf hooks rank) (changePhase q id .continued)).Perm
        (rep ++ queueElems M (ctxRankOf hooks rank) q) := by
  have hList : ∀ (xs : List Item), (∀ it ∈ xs, it.id = id → it.phase ≠ .fresh) →
      ∃ rep, (∀ e ∈ rep, e = .cont) ∧
        (queueListElems M (ctxRankOf hooks rank) (changePhase q id .continued)
          (xs.map fun it => if it.id == id then { it with phase := .continued } else it)).Perm
          (rep ++ queueListElems M (ctxRankOf hooks rank) q xs) := by
    intro xs
    induction xs with
    | nil => intro _; exact ⟨[], by simp, List.Perm.refl _⟩
    | cons x suf ih =>
      intro hNF
      obtain ⟨rep, hRep, hPerm⟩ := ih (fun it hit => hNF it (List.mem_cons_of_mem x hit))
      have hMapCbs : sourceCbsBehind (suf.map fun it => if it.id == id then { it with phase := .continued } else it) =
          sourceCbsBehind suf := by
        unfold sourceCbsBehind
        rw [List.countP_map]
        apply List.countP_congr
        intro it _
        simp only [Function.comp_apply]
        split <;> simp [isSourceCompleteCb]
      have hMapIds : ((suf.map fun it => if it.id == id then { it with phase := .continued } else it).map Item.id) =
          suf.map Item.id := by
        rw [List.map_map]
        apply List.map_congr_left
        intro it _
        simp only [Function.comp_apply]
        split <;> rfl
      simp only [List.map_cons, queueListElems]
      by_cases hEq : x.id = id
      · have hB : (x.id == id) = true := beq_iff_eq.mpr hEq
        simp only [hB, ↓reduceIte]
        have hNotF := hNF x (List.mem_cons_self ..) hEq
        cases hPh : x.phase with
        | fresh => exact (hNotF hPh).elim
        | waiting =>
          refine ⟨.cont :: rep, fun e he => by rcases List.mem_cons.mp he with rfl | hR; exact rfl; exact hRep e hR, ?_⟩
          exact List.Perm.cons .cont hPerm
        | continued =>
          refine ⟨rep, hRep, ?_⟩
          exact (List.Perm.cons .cont hPerm).trans (List.perm_middle (l₁ := rep) (l₂ := _) (a := .cont)).symm
      · have hB : (x.id == id) = false := beq_false_of_ne hEq
        simp only [hB, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rep, hRep, ?_⟩
        cases x.phase with
        | waiting => exact hPerm
        | continued =>
          exact (List.Perm.cons .cont hPerm).trans (List.perm_middle (l₁ := rep) (l₂ := _) (a := .cont)).symm
        | fresh =>
          cases x.body with
          | callback _ =>
            exact (List.Perm.cons .callback hPerm).trans (List.perm_middle (l₁ := rep) (l₂ := _) (a := .callback)).symm
          | command cmd =>
            have hD : itemDepth (changePhase q id .continued).jobs x
                (suf.map fun it => if it.id == id then { it with phase := .continued } else it) =
                itemDepth q.jobs x suf := by
              unfold itemDepth
              rw [hMapCbs]
              simp only [changePhase, List.map_cons, hMapIds]
            have hCtx : contextAt (changePhase q id .continued) x.context = contextAt q x.context := rfl
            rw [hD, hCtx]
            exact (List.Perm.cons _ hPerm).trans (List.perm_middle (l₁ := rep) (l₂ := _) (a := _)).symm
  have hJobEq : ∀ j ∈ q.jobs,
      jobElem M (ctxRankOf hooks rank) (changePhase q id .continued) j =
      jobElem M (ctxRankOf hooks rank) q j := by
    intro j _
    refine jobElem_congr ⟨rfl, rfl⟩ ?_ ?_
    · intro _ _ _; exact suffixAfterItem_changePhase_cbs q id .continued _
    · intro _ _; exact suffixAfterItem_changePhase_cbs q id .continued _
  have hQPerm : ∀ (qs : List (Option Nat × List Item)),
      (∀ e ∈ qs, ∀ it ∈ e.2, it.id = id → it.phase ≠ .fresh) →
      ∃ rep, (∀ e ∈ rep, e = .cont) ∧
        ((qs.map fun e => (e.1, e.2.map fun it => if it.id == id then { it with phase := .continued } else it)).flatMap
          (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q id .continued) e.2)).Perm
          (rep ++ qs.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
    intro qs
    induction qs with
    | nil => intro _; exact ⟨[], by simp, List.Perm.refl _⟩
    | cons hd tl ih =>
      intro hAll
      obtain ⟨r1, hR1, hP1⟩ := hList hd.2 (hAll hd (List.mem_cons_self ..))
      obtain ⟨r2, hR2, hP2⟩ := ih (fun e he => hAll e (List.mem_cons_of_mem hd he))
      refine ⟨r1 ++ r2, fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hR1 e h1
        · exact hR2 e h2, ?_⟩
      simp only [List.map_cons, List.flatMap_cons]
      have hApp := List.Perm.append hP1 hP2
      have hReord : ((r1 ++ queueListElems M (ctxRankOf hooks rank) q hd.2) ++
          (r2 ++ tl.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2))).Perm
          ((r1 ++ r2) ++ (queueListElems M (ctxRankOf hooks rank) q hd.2 ++
            tl.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2))) := by
        simp only [List.append_assoc]
        apply List.Perm.append_left r1
        have hMid := List.Perm.append_right (tl.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2))
          (List.perm_append_comm (l₁ := queueListElems M (ctxRankOf hooks rank) q hd.2) (l₂ := r2))
        simpa only [List.append_assoc] using hMid
      exact hApp.trans hReord
  obtain ⟨rep, hRep, hP⟩ := hQPerm q.queues (fun e he it hit => hNotFresh it (List.mem_flatMap.mpr ⟨e, he, hit⟩))
  refine ⟨rep, hRep, ?_⟩
  unfold queueElems
  have hJM : (changePhase q id .continued).jobs.map (jobElem M (ctxRankOf hooks rank) (changePhase q id .continued)) =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := List.map_congr_left hJobEq
  rw [hJM]
  have hP' : ((changePhase q id .continued).queues.flatMap
      (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q id .continued) e.2)).Perm
      (rep ++ q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := hP
  simpa only [List.append_assoc] using List.Perm.append_right (q.jobs.map (jobElem M (ctxRankOf hooks rank) q)) hP'

theorem queueElems_continueItems {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (ids : List Nat)
    (hNotFresh : ∀ id ∈ ids, ∀ it ∈ q.allItems, it.id = id → it.phase ≠ .fresh) :
    ∃ rep, (∀ e ∈ rep, e = .cont) ∧
      (queueElems M (ctxRankOf hooks rank) (continueItems q ids)).Perm
        (rep ++ queueElems M (ctxRankOf hooks rank) q) := by
  have hFold : ∀ (xs : List Nat) (d : QueueData),
      (∀ id ∈ xs, ∀ it ∈ d.allItems, it.id = id → it.phase ≠ .fresh) →
      ∃ rep, (∀ e ∈ rep, e = .cont) ∧
        (queueElems M (ctxRankOf hooks rank) (xs.foldl (fun acc id => changePhase acc id .continued) d)).Perm
          (rep ++ queueElems M (ctxRankOf hooks rank) d) := by
    intro xs
    induction xs with
    | nil => intro d _; exact ⟨[], by simp, List.Perm.refl _⟩
    | cons x rest ih =>
      intro d hNF
      obtain ⟨r1, hR1, hP1⟩ := queueElems_changePhase_to_continued (M := M) (hooks := hooks) (rank := rank)
        x (hNF x (List.mem_cons_self ..))
      have hNF' : ∀ id ∈ rest, ∀ it ∈ (changePhase d x .continued).allItems, it.id = id → it.phase ≠ .fresh := by
        intro id hid it hit heq
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨e0, hE0, rfl⟩ := List.mem_map.mp hE
        obtain ⟨it0, hIt0, rfl⟩ := List.mem_map.mp hIt
        have hOrig := List.mem_flatMap.mpr ⟨e0, hE0, hIt0⟩
        by_cases hx : it0.id = x
        · simp [hx]
        · have hB : (it0.id == x) = false := beq_false_of_ne hx
          simp only [hB, Bool.false_eq_true, ↓reduceIte] at heq ⊢
          exact hNF id (List.mem_cons_of_mem x hid) it0 hOrig heq
      obtain ⟨r2, hR2, hP2⟩ := ih (changePhase d x .continued) hNF'
      refine ⟨r2 ++ r1, fun e he => ?_, ?_⟩
      · rcases List.mem_append.mp he with h2 | h1
        · exact hR2 e h2
        · exact hR1 e h1
      · exact hP2.trans (by simpa only [List.append_assoc] using List.Perm.append_left r2 hP1)
  obtain ⟨rep, hRep, hP⟩ := hFold ids q hNotFresh
  refine ⟨rep, hRep, ?_⟩
  have hEq : queueElems M (ctxRankOf hooks rank) (continueItems q ids) =
      queueElems M (ctxRankOf hooks rank) (ids.foldl (fun acc id => changePhase acc id .continued) q) := by
    unfold queueElems continueItems
    congr 1
    exact flatMap_congr (fun e _ => queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩))
  rw [hEq]
  exact hP

theorem mkItems_no_sourceComplete (q : QueueData) (client : Option Nat) (ctx : Nat) (cmds : List Command) :
    ∀ it ∈ (mkItems q client ctx (commandBodies cmds)).2, isSourceCompleteCb it = false := by
  intro it hit
  unfold mkItems at hit
  obtain ⟨⟨b, id⟩, hb, rfl⟩ := List.mem_map.mp hit
  have hbMem : b ∈ commandBodies cmds := mem_fst_of_mem_zipIdx hb
  cases cmds with
  | nil =>
    simp only [commandBodies, List.mem_singleton] at hbMem
    subst hbMem; rfl
  | cons c cs =>
    simp only [commandBodies] at hbMem
    obtain ⟨cmd, _, rfl⟩ := List.mem_map.mp hbMem
    rfl

theorem mkItems_id_ge (q : QueueData) (client : Option Nat) (ctx : Nat) (bodies : List Body) :
    ∀ it ∈ (mkItems q client ctx bodies).2, q.nextId ≤ it.id := by
  intro it hit
  unfold mkItems at hit
  obtain ⟨⟨b, id⟩, hb, rfl⟩ := List.mem_map.mp hit
  exact (List.mem_zipIdx hb).1

theorem mkItems_elems_shape {M : Nat} {ctxRank : Context → Nat} {q q' : QueueData}
    {client : Option Nat} {ctx : Nat} {cmds : List Command} {suf : List Item}
    (hCtx : contextAt q' ctx = contextAt q ctx)
    (hNoSrcNew : ∀ j ∈ q'.jobs, ∀ b, j.work = .source b → b.tail ∉ (mkItems q client ctx (commandBodies cmds)).2.map Item.id) :
    ∀ e ∈ (queueListElems M ctxRank q' ((mkItems q client ctx (commandBodies cmds)).2 ++ suf)).take
      ((queueListElems M ctxRank q' ((mkItems q client ctx (commandBodies cmds)).2 ++ suf)).length -
       (queueListElems M ctxRank q' suf).length),
      e = .callback ∨
      ∃ cmd ∈ cmds, e = .active (globalTierOf (contextAt q ctx))
        (M - (sourceCbsBehind suf + sourceJobsCovering q'.jobs (suf.map Item.id)))
        1 (ctxRank (contextAt q ctx)) (cmdBlockDepth cmd) 1 := by
  have hAux : ∀ (newItems : List Item),
      (∀ it ∈ newItems, it.phase = .fresh ∧ it.context = ctx ∧
        (it.body = .callback .noop ∨ ∃ cmd ∈ cmds, it.body = .command cmd)) →
      (∀ it ∈ newItems, isSourceCompleteCb it = false) →
      (∀ j ∈ q'.jobs, ∀ b, j.work = .source b → b.tail ∉ newItems.map Item.id) →
      ∃ preElems, queueListElems M ctxRank q' (newItems ++ suf) = preElems ++ queueListElems M ctxRank q' suf ∧
        ∀ e ∈ preElems, e = .callback ∨
          ∃ cmd ∈ cmds, e = .active (globalTierOf (contextAt q ctx))
            (M - (sourceCbsBehind suf + sourceJobsCovering q'.jobs (suf.map Item.id)))
            1 (ctxRank (contextAt q ctx)) (cmdBlockDepth cmd) 1 := by
    intro newItems
    induction newItems with
    | nil => intro _ _ _; exact ⟨[], rfl, by simp⟩
    | cons x xs ih =>
      intro hAll hNoCb hNoJob
      obtain ⟨hPh, hC, hBody⟩ := hAll x (List.mem_cons_self ..)
      obtain ⟨pe, hPe, hPeOk⟩ := ih
        (fun it hit => hAll it (List.mem_cons_of_mem x hit))
        (fun it hit => hNoCb it (List.mem_cons_of_mem x hit))
        (fun j hj b hw hm => hNoJob j hj b hw (List.mem_cons_of_mem x.id hm))
      simp only [List.cons_append, queueListElems, hPh, hPe]
      rcases hBody with hNoop | ⟨cmd, hCmdIn, hCmdB⟩
      · rw [hNoop]
        refine ⟨.callback :: pe, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hIn
        · exact Or.inl rfl
        · exact hPeOk e hIn
      · rw [hCmdB, hC, hCtx]
        have hD : itemDepth q'.jobs x (xs ++ suf) =
            sourceCbsBehind suf + sourceJobsCovering q'.jobs (suf.map Item.id) := by
          unfold itemDepth
          rw [sourceCbsBehind_append, sourceCbsBehind_eq_zero (fun y hy => hNoCb y (List.mem_cons_of_mem x hy)), Nat.zero_add]
          congr 1
          apply sourceJobsCovering_congr
          intro j hj b hw
          have hNot := hNoJob j hj b hw
          simp only [List.map_cons, List.map_append] at hNot ⊢
          by_cases hIn : b.tail ∈ suf.map Item.id
          · rw [List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hIn)),
              List.contains_iff_mem.mpr hIn]
          · have hNot1 : b.tail ∉ x.id :: (xs.map Item.id ++ suf.map Item.id) := by
              intro hm
              rcases List.mem_cons.mp hm with hEq | hApp
              · exact hNot (by rw [hEq]; exact List.mem_cons_self ..)
              · rcases List.mem_append.mp hApp with hX | hS
                · exact hNot (List.mem_cons_of_mem _ hX)
                · exact hIn hS
            have h1 : (x.id :: (xs.map Item.id ++ suf.map Item.id)).contains b.tail = false := by
              cases h : (x.id :: (xs.map Item.id ++ suf.map Item.id)).contains b.tail with
              | false => rfl
              | true => exact (hNot1 (List.contains_iff_mem.mp h)).elim
            have h2 : (suf.map Item.id).contains b.tail = false := by
              cases h : (suf.map Item.id).contains b.tail with
              | false => rfl
              | true => exact (hIn (List.contains_iff_mem.mp h)).elim
            rw [h1, h2]
        rw [hD]
        refine ⟨_ :: pe, rfl, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | hIn
        · exact Or.inr ⟨cmd, hCmdIn, rfl⟩
        · exact hPeOk e hIn
  have hNewAll : ∀ it ∈ (mkItems q client ctx (commandBodies cmds)).2,
      it.phase = .fresh ∧ it.context = ctx ∧
      (it.body = .callback .noop ∨ ∃ cmd ∈ cmds, it.body = .command cmd) := by
    intro it hit
    unfold mkItems at hit
    obtain ⟨⟨b, id⟩, hb, rfl⟩ := List.mem_map.mp hit
    refine ⟨rfl, rfl, ?_⟩
    have hbMem : b ∈ commandBodies cmds := mem_fst_of_mem_zipIdx hb
    cases cmds with
    | nil =>
      simp only [commandBodies, List.mem_singleton] at hbMem
      exact Or.inl hbMem
    | cons c cs =>
      simp only [commandBodies] at hbMem
      obtain ⟨cmd, hIn, rfl⟩ := List.mem_map.mp hbMem
      exact Or.inr ⟨cmd, hIn, rfl⟩
  obtain ⟨pe, hPe, hPeOk⟩ := hAux _ hNewAll (mkItems_no_sourceComplete q client ctx cmds) hNoSrcNew
  rw [hPe]
  have hTake : (pe ++ queueListElems M ctxRank q' suf).take
      ((pe ++ queueListElems M ctxRank q' suf).length - (queueListElems M ctxRank q' suf).length) = pe := by
    rw [List.length_append, Nat.add_sub_cancel, List.take_left]
  rw [hTake]
  exact hPeOk

theorem suffixAfterItem_splice_noCb {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    {k : Option Nat} {list pre ins suf : List Item}
    (hGet : get q.queues k = some list) (hSplit : list = pre ++ suf)
    (hNoCb : ∀ x ∈ ins, isSourceCompleteCb x = false)
    (hFreshIds : ∀ x ∈ ins, ∀ it ∈ q.allItems, x.id ≠ it.id) :
    ∀ tid, (∃ it ∈ q.allItems, it.id = tid) →
      sourceCbsBehind (suffixAfterItem (put q.queues k (pre ++ ins ++ suf)) tid) =
      sourceCbsBehind (suffixAfterItem q.queues tid) := by
  intro tid ⟨it, hIt, hTid⟩
  obtain ⟨e, hE, hItE⟩ := List.mem_flatMap.mp hIt
  have hKeyMem : (k, list) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys k list).mp hGet
  have hPutNd : ((put q.queues k (pre ++ ins ++ suf)).map Prod.fst).Nodup :=
    put_keys_nodup q.queues k _ wf.queueKeys
  have hFindNew : ∀ {k0 : Option Nat} {xs : List Item},
      (k0, xs) ∈ put q.queues k (pre ++ ins ++ suf) →
      (∃ x ∈ xs, x.id = tid) →
      (put q.queues k (pre ++ ins ++ suf)).find? (fun p => p.2.any (·.id == tid)) = some (k0, xs) := by
    intro k0 xs hMemK0 ⟨x, hx, hxt⟩
    have hAny : xs.any (·.id == tid) = true := List.any_eq_true.mpr ⟨x, hx, beq_iff_eq.mpr hxt⟩
    cases hf : (put q.queues k (pre ++ ins ++ suf)).find? (fun p => p.2.any (·.id == tid)) with
    | none => exact (List.find?_eq_none.mp hf (k0, xs) hMemK0 hAny).elim
    | some e' =>
      have hMemE' := List.mem_of_find?_eq_some hf
      have hAnyE' := List.find?_some hf
      obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp hAnyE'
      have hytEq : y.id = tid := beq_iff_eq.mp hyt
      by_cases hEqK : e'.1 = k0
      · have hSame : e' = (k0, xs) := by
          have hg1 := (get_eq_some_iff_mem _ hPutNd e'.1 e'.2).mpr hMemE'
          have hg2 := (get_eq_some_iff_mem _ hPutNd k0 xs).mpr hMemK0
          rw [hEqK] at hg1
          rw [hg1, Option.some.injEq] at hg2
          exact Prod.ext hEqK hg2
        exact congrArg some hSame
      · exfalso
        have hMemToOrig : ∀ {a : Option Nat × List Item} {z : Item},
            a ∈ put q.queues k (pre ++ ins ++ suf) → z ∈ a.2 → z.id = tid →
            ∃ orig ∈ q.queues, orig.1 = a.1 ∧ z ∈ orig.2 := by
          intro a z ha hz hzt
          rcases put_mem_nodup q.queues wf.queueKeys k (pre ++ ins ++ suf) a ha with rfl | ⟨hOld, _⟩
          · refine ⟨(k, list), hKeyMem, rfl, ?_⟩
            rw [hSplit]
            rcases List.mem_append.mp hz with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact List.mem_append_left suf h1
              · exact (hFreshIds z h2 it hIt (hzt.trans hTid.symm)).elim
            · exact List.mem_append_right pre h3
          · exact ⟨a, hOld, rfl, hz⟩
        obtain ⟨o1, ho1, hk1, hz1⟩ := hMemToOrig hMemE' hy hytEq
        obtain ⟨o2, ho2, hk2, hz2⟩ := hMemToOrig hMemK0 hx hxt
        have hNeO : o1 ≠ o2 := fun eq => hEqK (hk1.symm.trans ((congrArg Prod.fst eq).trans hk2))
        exact flatMap_nodup_disjoint wf.queueKeys wf.distinct ho1 ho2 hNeO hz1 hz2 (hytEq.trans hxt.symm)
  by_cases hSameK : e.1 = k
  · have hEqE : e = (k, list) := by
      have hg1 := (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
      rw [hSameK, hGet, Option.some.injEq] at hg1
      exact Prod.ext hSameK hg1.symm
    subst hEqE
    have hInPut : (k, pre ++ ins ++ suf) ∈ put q.queues k (pre ++ ins ++ suf) :=
      (get_eq_some_iff_mem _ hPutNd k _).mp (get_put_same ..)
    have hNdList : (list.map Item.id).Nodup :=
      wf.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hKeyMem).map Item.id)
    rw [hSplit] at hItE
    rcases List.mem_append.mp hItE with hInPre | hInSuf
    · obtain ⟨a, b, hPreEq⟩ := List.append_of_mem hInPre
      have hListEq : list = a ++ it :: (b ++ suf) := by
        rw [hSplit, hPreEq]; simp [List.append_assoc]
      have hOldSuf : suffixAfterItem q.queues tid = b ++ suf := by
        rw [← hTid]; exact suffixAfterItem_of_mem wf hKeyMem hListEq
      have hNewEq : pre ++ ins ++ suf = a ++ it :: (b ++ ins ++ suf) := by
        rw [hPreEq]; simp [List.append_assoc]
      have hInNew : it ∈ pre ++ ins ++ suf := by rw [hNewEq]; simp
      have hNoA : ∀ u ∈ a, u.id ≠ tid := by
        intro u hu hueq
        rw [hListEq, List.map_append, List.map_cons, List.nodup_append] at hNdList
        exact hNdList.2.2 u.id (List.mem_map.mpr ⟨u, hu, rfl⟩) it.id (List.mem_cons_self ..) (hueq.trans hTid.symm)
      rw [hOldSuf]
      unfold suffixAfterItem
      rw [hFindNew hInPut ⟨it, hInNew, hTid⟩, hNewEq]
      dsimp only
      rw [dropWhile_append_hit hTid hNoA]
      simp only [List.drop_succ_cons, List.drop_zero]
      simp only [sourceCbsBehind_append, sourceCbsBehind_eq_zero hNoCb, Nat.add_zero]
    · obtain ⟨a, b, hSufEq⟩ := List.append_of_mem hInSuf
      have hListEq : list = (pre ++ a) ++ it :: b := by
        rw [hSplit, hSufEq]; simp [List.append_assoc]
      have hOldSuf : suffixAfterItem q.queues tid = b := by
        rw [← hTid]; exact suffixAfterItem_of_mem wf hKeyMem hListEq
      have hNewEq : pre ++ ins ++ suf = (pre ++ ins ++ a) ++ it :: b := by
        rw [hSufEq]; simp [List.append_assoc]
      have hInNew : it ∈ pre ++ ins ++ suf := by rw [hNewEq]; simp
      have hNoPref : ∀ u ∈ pre ++ ins ++ a, u.id ≠ tid := by
        intro u hu hueq
        rw [hListEq, List.map_append, List.map_cons, List.nodup_append] at hNdList
        rcases List.mem_append.mp hu with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hNdList.2.2 u.id (List.mem_map.mpr ⟨u, List.mem_append_left a h1, rfl⟩)
              it.id (List.mem_cons_self ..) (hueq.trans hTid.symm)
          · exact hFreshIds u h2 it hIt (hueq.trans hTid.symm)
        · exact hNdList.2.2 u.id (List.mem_map.mpr ⟨u, List.mem_append_right pre h3, rfl⟩)
            it.id (List.mem_cons_self ..) (hueq.trans hTid.symm)
      rw [hOldSuf]
      unfold suffixAfterItem
      rw [hFindNew hInPut ⟨it, hInNew, hTid⟩, hNewEq]
      dsimp only
      rw [dropWhile_append_hit hTid hNoPref]
      simp only [List.drop_succ_cons, List.drop_zero]
  · obtain ⟨a, b, hESplit⟩ := List.append_of_mem hItE
    have hOldSuf : suffixAfterItem q.queues tid = b := by
      rw [← hTid]; exact suffixAfterItem_of_mem wf hE hESplit
    have hGetE : get (put q.queues k (pre ++ ins ++ suf)) e.1 = some e.2 := by
      rw [get_put_ne q.queues k e.1 _ (Ne.symm hSameK)]
      exact (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
    have hInPut : (e.1, e.2) ∈ put q.queues k (pre ++ ins ++ suf) :=
      (get_eq_some_iff_mem _ hPutNd e.1 e.2).mp hGetE
    have hNdE : (e.2.map Item.id).Nodup :=
      wf.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hE).map Item.id)
    have hNoA : ∀ u ∈ a, u.id ≠ tid := by
      intro u hu hueq
      rw [hESplit, List.map_append, List.map_cons, List.nodup_append] at hNdE
      exact hNdE.2.2 u.id (List.mem_map.mpr ⟨u, hu, rfl⟩) it.id (List.mem_cons_self ..) (hueq.trans hTid.symm)
    rw [hOldSuf]
    unfold suffixAfterItem
    rw [hFindNew hInPut ⟨it, hItE, hTid⟩, hESplit]
    dsimp only
    rw [dropWhile_append_hit hTid hNoA]
    simp only [List.drop_succ_cons, List.drop_zero]

theorem suffixAfterItem_put_none {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    {k : Option Nat} {ins : List Item} (hNone : get q.queues k = none)
    (hFreshIds : ∀ x ∈ ins, ∀ it ∈ q.allItems, x.id ≠ it.id) :
    ∀ tid, (∃ it ∈ q.allItems, it.id = tid) →
      suffixAfterItem (put q.queues k ins) tid = suffixAfterItem q.queues tid := by
  intro tid ⟨it, hIt, hTid⟩
  obtain ⟨e, hE, hItE⟩ := List.mem_flatMap.mp hIt
  have hNeK : e.1 ≠ k := fun eq => by
    have hg := (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
    rw [eq, hNone] at hg; cases hg
  have hPutNd : ((put q.queues k ins).map Prod.fst).Nodup := put_keys_nodup q.queues k _ wf.queueKeys
  have hGetE : get (put q.queues k ins) e.1 = some e.2 := by
    rw [get_put_ne q.queues k e.1 _ (Ne.symm hNeK)]
    exact (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
  have hInPut : (e.1, e.2) ∈ put q.queues k ins := (get_eq_some_iff_mem _ hPutNd e.1 e.2).mp hGetE
  have hFind : (put q.queues k ins).find? (fun p => p.2.any (·.id == tid)) = some (e.1, e.2) := by
    have hAny : e.2.any (·.id == tid) = true := List.any_eq_true.mpr ⟨it, hItE, beq_iff_eq.mpr hTid⟩
    cases hf : (put q.queues k ins).find? (fun p => p.2.any (·.id == tid)) with
    | none => exact (List.find?_eq_none.mp hf (e.1, e.2) hInPut hAny).elim
    | some e' =>
      have hMemE' := List.mem_of_find?_eq_some hf
      have hAnyE' := List.find?_some hf
      obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp hAnyE'
      have hytEq : y.id = tid := beq_iff_eq.mp hyt
      rcases put_mem_nodup q.queues wf.queueKeys k ins e' hMemE' with rfl | ⟨hOld, _⟩
      · exact (hFreshIds y hy it hIt (hytEq.trans hTid.symm)).elim
      · by_cases hEqE : e' = e
        · subst hEqE; rfl
        · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hOld hE hEqE hy hItE (hytEq.trans hTid.symm)).elim
  obtain ⟨a, b, hESplit⟩ := List.append_of_mem hItE
  have hOldSuf : suffixAfterItem q.queues tid = b := by
    rw [← hTid]; exact suffixAfterItem_of_mem wf hE hESplit
  have hNdE : (e.2.map Item.id).Nodup :=
    wf.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hE).map Item.id)
  have hNoA : ∀ u ∈ a, u.id ≠ tid := by
    intro u hu hueq
    rw [hESplit, List.map_append, List.map_cons, List.nodup_append] at hNdE
    exact hNdE.2.2 u.id (List.mem_map.mpr ⟨u, hu, rfl⟩) it.id (List.mem_cons_self ..) (hueq.trans hTid.symm)
  unfold suffixAfterItem
  rw [hFind, hESplit]
  dsimp only
  rw [dropWhile_append_hit hTid hNoA]
  simp only [List.drop_succ_cons, List.drop_zero]
  exact hOldSuf.symm

theorem queueElems_append_commandBodies {pending : Option Nat} {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormedWith pending surplus) (key : Option Nat) (ctx : Nat) (cmds : List Command) :
    ∃ rep,
      (∀ e ∈ rep, e = .callback ∨
        ∃ cmd ∈ cmds, e = .active (globalTierOf (contextAt q ctx)) M 1
          (ctxRankOf hooks rank (contextAt q ctx)) (cmdBlockDepth cmd) 1) ∧
      (queueElems M (ctxRankOf hooks rank) (append q key ctx (commandBodies cmds))).Perm
        (rep ++ queueElems M (ctxRankOf hooks rank) q) := by
  let newItems := (mkItems q key ctx (commandBodies cmds)).2
  let q' := append q key ctx (commandBodies cmds)
  have hNoCb : ∀ x ∈ newItems, isSourceCompleteCb x = false :=
    mkItems_no_sourceComplete q key ctx cmds
  have hFreshIds : ∀ x ∈ newItems, ∀ it ∈ q.allItems, x.id ≠ it.id := by
    intro x hx it hit heq
    have hGe := mkItems_id_ge q key ctx (commandBodies cmds) x hx
    have hLt := wf.idBound it hit
    omega
  have hNoSrcNew : ∀ j ∈ q'.jobs, ∀ b, j.work = .source b → b.tail ∉ newItems.map Item.id := by
    intro j hj b hw hm
    obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
    obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hj b hw
    exact hFreshIds x hx t (List.mem_flatMap.mpr ⟨e, hE, hT⟩) (hxt.trans hTid.symm)
  have hNewShape : ∀ e ∈ queueListElems M (ctxRankOf hooks rank) q' newItems,
      e = .callback ∨
        ∃ cmd ∈ cmds, e = .active (globalTierOf (contextAt q ctx)) M 1
          (ctxRankOf hooks rank (contextAt q ctx)) (cmdBlockDepth cmd) 1 := by
    have hSh := mkItems_elems_shape (M := M) (ctxRank := ctxRankOf hooks rank)
      (q := q) (q' := q') (client := key) (ctx := ctx) (cmds := cmds) (suf := []) rfl hNoSrcNew
    have hNilZ : sourceJobsCovering q'.jobs [] = 0 := sourceJobsCovering_eq_zero (fun _ _ _ _ h => by cases h)
    intro e he
    have hIn : e ∈ (queueListElems M (ctxRankOf hooks rank) q' (newItems ++ [])).take
        ((queueListElems M (ctxRankOf hooks rank) q' (newItems ++ [])).length -
         (queueListElems M (ctxRankOf hooks rank) q' []).length) := by
      simpa [queueListElems] using he
    simpa [sourceCbsBehind, hNilZ] using hSh e hIn
  have hJobsEq : q'.jobs.map (jobElem M (ctxRankOf hooks rank) q') =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
    apply List.map_congr_left
    intro j hj
    refine jobElem_congr ⟨rfl, rfl⟩ ?_ ?_
    · intro v _ hBg
      obtain ⟨it, hAt, _⟩ := wf.foreground j hj hBg
      rw [itemAt_allItems] at hAt
      have hPred := List.find?_some hAt
      have hMem : it ∈ q.allItems ∧ it.id = j.prepared.parent.id :=
        ⟨List.mem_of_find?_eq_some hAt, beq_iff_eq.mp hPred⟩
      cases hGet : get q.queues key with
      | none =>
        have hEq := suffixAfterItem_put_none wf hGet hFreshIds j.prepared.parent.id ⟨it, hMem⟩
        have hQ' : q'.queues = put q.queues key newItems := by simp [q', append, setItems, mkItems, items, hGet, newItems]
        rw [hQ', hEq]
      | some old =>
        have hEq := suffixAfterItem_splice_noCb wf hGet (List.append_nil old).symm hNoCb hFreshIds
          j.prepared.parent.id ⟨it, hMem⟩
        have hQ' : q'.queues = put q.queues key (old ++ newItems ++ []) := by simp [q', append, setItems, mkItems, items, hGet, newItems]
        rw [hQ', hEq]
    · intro b hw
      obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hj b hw
      have hMem : t ∈ q.allItems ∧ t.id = b.tail := ⟨List.mem_flatMap.mpr ⟨e, hE, hT⟩, hTid⟩
      unfold sourceJobDepth
      cases hGet : get q.queues key with
      | none =>
        have hEq := suffixAfterItem_put_none wf hGet hFreshIds b.tail ⟨t, hMem⟩
        have hQ' : q'.queues = put q.queues key newItems := by simp [q', append, setItems, mkItems, items, hGet, newItems]
        rw [hQ', hEq]
      | some old =>
        have hEq := suffixAfterItem_splice_noCb wf hGet (List.append_nil old).symm hNoCb hFreshIds
          b.tail ⟨t, hMem⟩
        have hQ' : q'.queues = put q.queues key (old ++ newItems ++ []) := by simp [q', append, setItems, mkItems, items, hGet, newItems]
        rw [hQ', hEq]
  have hElemEq : ∀ xs, queueListElems M (ctxRankOf hooks rank) q' xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  refine ⟨queueListElems M (ctxRankOf hooks rank) q' newItems, hNewShape, ?_⟩
  unfold queueElems
  rw [hJobsEq]
  suffices hQ : (q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2)).Perm
      (queueListElems M (ctxRankOf hooks rank) q' newItems ++
        q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) by
    simpa only [List.append_assoc] using List.Perm.append_right _ hQ
  have hMapCongr : q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2) =
      q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
    flatMap_congr (fun e _ => hElemEq e.2)
  cases hGet : get q.queues key with
  | none =>
    have hQ' : q'.queues = put q.queues key newItems := by simp [q', append, setItems, mkItems, items, hGet, newItems]
    rw [hMapCongr, hQ', hElemEq newItems]
    exact flatMap_put_none_perm q.queues (queueListElems M (ctxRankOf hooks rank) q) key newItems hGet
  | some old =>
    have hQ' : q'.queues = put q.queues key (old ++ newItems) := by simp [q', append, setItems, mkItems, items, hGet, newItems]
    obtain ⟨rest, hP1, hP2⟩ := flatMap_put_perm q.queues (queueListElems M (ctxRankOf hooks rank) q) key old (old ++ newItems) hGet
    rw [hMapCongr, hQ']
    have hAppSplit : queueListElems M (ctxRankOf hooks rank) q (old ++ newItems) =
        queueListElems M (ctxRankOf hooks rank) q old ++ queueListElems M (ctxRankOf hooks rank) q newItems :=
      queueListElems_append_noSrc old newItems hNoCb (fun j hj b hw => hNoSrcNew j hj b hw)
    rw [hAppSplit] at hP2
    rw [hElemEq newItems]
    have hComm : ((queueListElems M (ctxRankOf hooks rank) q old ++
        queueListElems M (ctxRankOf hooks rank) q newItems) ++ rest).Perm
        (queueListElems M (ctxRankOf hooks rank) q newItems ++
          (queueListElems M (ctxRankOf hooks rank) q old ++ rest)) := by
      have hSw := List.Perm.append_right rest (List.perm_append_comm
        (l₁ := queueListElems M (ctxRankOf hooks rank) q old)
        (l₂ := queueListElems M (ctxRankOf hooks rank) q newItems))
      simpa only [List.append_assoc] using hSw
    exact (hP2.trans hComm).trans (List.Perm.append_left _ hP1.symm)

theorem queueElems_insertAfter_commandBodies {pending : Option Nat} {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormedWith pending surplus) (anchor : Nat) (client : Option Nat) (ctx : Nat) (cmds : List Command) :
    ∃ rep,
      (∀ e ∈ rep, e = .callback ∨
        ∃ cmd ∈ cmds, e = .active (globalTierOf (contextAt q ctx))
          (M - (sourceCbsBehind (suffixAfterItem q.queues anchor) +
            sourceJobsCovering q.jobs ((suffixAfterItem q.queues anchor).map Item.id)))
          1 (ctxRankOf hooks rank (contextAt q ctx)) (cmdBlockDepth cmd) 1) ∧
      (queueElems M (ctxRankOf hooks rank) (insertAfter q anchor client ctx (commandBodies cmds)).1).Perm
        (rep ++ queueElems M (ctxRankOf hooks rank) q) := by
  unfold insertAfter
  cases hf : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none => exact ⟨[], by simp, List.Perm.refl _⟩
  | some entry =>
    obtain ⟨key, list⟩ := entry
    dsimp only
    have hEntryMem : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hf
    have hGet : get q.queues key = some list :=
      (get_eq_some_iff_mem q.queues wf.queueKeys key list).mpr hEntryMem
    have hHas := List.find?_some hf
    dsimp only at hHas
    obtain ⟨anc, suf, hAft, hAncId, hListEq⟩ := span_split_mem list anchor hHas
    let newItems := (mkItems q client ctx (commandBodies cmds)).2
    let before := (list.span (·.id != anchor)).1
    let pre := before ++ [anc]
    let q' := setItems (mkItems q client ctx (commandBodies cmds)).1 key (pre ++ newItems ++ suf)
    have hSufEq : suf = suffixAfterItem q.queues anchor := by
      have hEqS := suffixAfterItem_of_mem wf hEntryMem hListEq
      rw [hAncId] at hEqS
      exact hEqS.symm
    have hListSplit : list = pre ++ suf := by
      rw [hListEq]; simp [pre, before, List.append_assoc]
    have hPutForm : before ++ (list.span (·.id != anchor)).2.take 1 ++ newItems ++ (list.span (·.id != anchor)).2.drop 1 =
        pre ++ newItems ++ suf := by
      rw [hAft]; rfl
    have hNoCb : ∀ x ∈ newItems, isSourceCompleteCb x = false :=
      mkItems_no_sourceComplete q client ctx cmds
    have hFreshIds : ∀ x ∈ newItems, ∀ it ∈ q.allItems, x.id ≠ it.id := by
      intro x hx it hit heq
      have hGe := mkItems_id_ge q client ctx (commandBodies cmds) x hx
      have hLt := wf.idBound it hit
      omega
    have hNoSrcNew : ∀ j ∈ q'.jobs, ∀ b, j.work = .source b → b.tail ∉ newItems.map Item.id := by
      intro j hj b hw hm
      obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
      obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hj b hw
      exact hFreshIds x hx t (List.mem_flatMap.mpr ⟨e, hE, hT⟩) (hxt.trans hTid.symm)
    have hElemEq : ∀ xs, queueListElems M (ctxRankOf hooks rank) q' xs =
        queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
      queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
    obtain ⟨insElems, hInsEq, hSplicePerm⟩ := queueListElems_splice_perm (M := M) (ctxRank := ctxRankOf hooks rank)
      (q1 := q) (q2 := q') pre newItems suf
      (fun p1 x p2 _ _ _ => by
        unfold itemDepth
        rw [sourceCbsBehind_append, sourceCbsBehind_append, sourceCbsBehind_append,
          sourceCbsBehind_eq_zero hNoCb, Nat.add_zero]
        congr 1
        apply sourceJobsCovering_congr
        intro j hj b hw
        have hNot := hNoSrcNew j hj b hw
        simp only [List.map_cons, List.map_append]
        by_cases hIn : b.tail ∈ x.id :: (p2.map Item.id ++ suf.map Item.id)
        · have h1 : (x.id :: ((p2.map Item.id ++ newItems.map Item.id) ++ suf.map Item.id)).contains b.tail = true :=
            List.contains_iff_mem.mpr (by
              rcases List.mem_cons.mp hIn with hEq | hPS
              · rw [hEq]; exact List.mem_cons_self ..
              · rcases List.mem_append.mp hPS with hP | hS
                · exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hP))
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ hS))
          rw [h1, List.contains_iff_mem.mpr hIn]
        · have hNot1 : b.tail ∉ x.id :: ((p2.map Item.id ++ newItems.map Item.id) ++ suf.map Item.id) := by
            intro hm
            rcases List.mem_cons.mp hm with hEq | hApp
            · exact hIn (by rw [hEq]; exact List.mem_cons_self ..)
            · rcases List.mem_append.mp hApp with hPN | hS
              · rcases List.mem_append.mp hPN with hP | hN
                · exact hIn (List.mem_cons_of_mem _ (List.mem_append_left _ hP))
                · exact hNot hN
              · exact hIn (List.mem_cons_of_mem _ (List.mem_append_right _ hS))
          have h1 : (x.id :: ((p2.map Item.id ++ newItems.map Item.id) ++ suf.map Item.id)).contains b.tail = false := by
            cases h : (x.id :: ((p2.map Item.id ++ newItems.map Item.id) ++ suf.map Item.id)).contains b.tail with
            | false => rfl
            | true => exact (hNot1 (List.contains_iff_mem.mp h)).elim
          have h2 : (x.id :: (p2.map Item.id ++ suf.map Item.id)).contains b.tail = false := by
            cases h : (x.id :: (p2.map Item.id ++ suf.map Item.id)).contains b.tail with
            | false => rfl
            | true => exact (hIn (List.contains_iff_mem.mp h)).elim
          rw [h1, h2])
      (fun _ _ _ _ _ _ => rfl)
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
    have hInsShape : ∀ e ∈ insElems, e = .callback ∨
        ∃ cmd ∈ cmds, e = .active (globalTierOf (contextAt q ctx))
          (M - (sourceCbsBehind (suffixAfterItem q.queues anchor) +
            sourceJobsCovering q.jobs ((suffixAfterItem q.queues anchor).map Item.id)))
          1 (ctxRankOf hooks rank (contextAt q ctx)) (cmdBlockDepth cmd) 1 := by
      have hSh := mkItems_elems_shape (M := M) (ctxRank := ctxRankOf hooks rank)
        (q := q) (q' := q') (client := client) (ctx := ctx) (cmds := cmds) (suf := suf) rfl hNoSrcNew
      have hTake : (queueListElems M (ctxRankOf hooks rank) q' (newItems ++ suf)).take
          ((queueListElems M (ctxRankOf hooks rank) q' (newItems ++ suf)).length -
            (queueListElems M (ctxRankOf hooks rank) q' suf).length) = insElems := by
        rw [hInsEq, List.length_append, Nat.add_sub_cancel, List.take_left]
      rw [hTake, hSufEq] at hSh
      exact hSh
    have hJobsEq : q'.jobs.map (jobElem M (ctxRankOf hooks rank) q') =
        q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
      apply List.map_congr_left
      intro j hj
      refine jobElem_congr ⟨rfl, rfl⟩ ?_ ?_
      · intro v _ hBg
        obtain ⟨it, hAt, _⟩ := wf.foreground j hj hBg
        rw [itemAt_allItems] at hAt
        have hPred := List.find?_some hAt
        exact suffixAfterItem_splice_noCb wf hGet hListSplit hNoCb hFreshIds j.prepared.parent.id
          ⟨it, List.mem_of_find?_eq_some hAt, beq_iff_eq.mp hPred⟩
      · intro b hw
        obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hj b hw
        exact suffixAfterItem_splice_noCb wf hGet hListSplit hNoCb hFreshIds b.tail
          ⟨t, List.mem_flatMap.mpr ⟨e, hE, hT⟩, hTid⟩
    refine ⟨insElems, hInsShape, ?_⟩
    rw [show setItems (mkItems q client ctx (commandBodies cmds)).1 key
        (before ++ (list.span (·.id != anchor)).2.take 1 ++ newItems ++ (list.span (·.id != anchor)).2.drop 1) = q'
      by rw [hPutForm]]
    unfold queueElems
    rw [hJobsEq]
    suffices hQ : (q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2)).Perm
        (insElems ++ q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) by
      simpa only [List.append_assoc] using List.Perm.append_right _ hQ
    obtain ⟨rest, hP1, hP2⟩ := flatMap_put_perm q.queues (queueListElems M (ctxRankOf hooks rank) q) key list (pre ++ newItems ++ suf) hGet
    have hMapCongr : q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2) =
        (put q.queues key (pre ++ newItems ++ suf)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
      flatMap_congr (fun e _ => hElemEq e.2)
    rw [hMapCongr]
    rw [hElemEq] at hSplicePerm
    rw [← hListSplit] at hSplicePerm
    exact (hP2.trans (List.Perm.append_right rest hSplicePerm)).trans
      (by simpa only [List.append_assoc] using List.Perm.append_left insElems hP1.symm)

theorem no_fgJob_in_ready_queue {q : QueueData} (wf : q.WellFormed surplus)
    {key : Option Nat} {item : Item} (hHead : (items q key).head? = some item)
    (hReady : item.phase ≠ .waiting) :
    ∀ j ∈ q.jobs, j.background = false → ∀ it ∈ items q key, it.id ≠ j.prepared.parent.id := by
  intro j hj hBg it hit hEq
  obtain ⟨w, hAt, hPh⟩ := wf.foreground j hj hBg
  have hKeyMem : (key, items q key) ∈ q.queues := by
    unfold items at hHead ⊢
    cases hG : get q.queues key with
    | none => simp [hG] at hHead
    | some xs =>
      simp only [hG, Option.getD_some]
      exact (get_eq_some_iff_mem q.queues wf.queueKeys key xs).mp hG
  have hAtIt : itemAt q j.prepared.parent.id = some it :=
    hEq ▸ itemAt_eq_some_of_mem q wf.distinct (List.mem_flatMap.mpr ⟨(key, items q key), hKeyMem, hit⟩)
  rw [hAtIt, Option.some.injEq] at hAt
  subst hAt
  cases hXs : items q key with
  | nil => simp [hXs] at hHead
  | cons hd tl =>
    rw [hXs] at hHead hit
    simp only [List.head?_cons, Option.some.injEq] at hHead
    subst hHead
    rcases List.mem_cons.mp hit with rfl | hInTl
    · exact hReady hPh
    · have hFr := wf.tailFresh (key, hd :: tl) (hXs ▸ hKeyMem) it hInTl
      rw [hPh] at hFr; cases hFr

def readyHeadElem (M : Nat) (ctxRank : Context → Nat) (q : QueueData) (head : Item) (tail : List Item) : ElemKey :=
  match head.phase with
  | .continued => .cont
  | .waiting => .cont
  | .fresh =>
    match head.body with
    | .callback _ => .callback
    | .command cmd =>
      let ctx := contextAt q head.context
      .active (globalTierOf ctx) (M - sourceCbsBehind tail) 1 (ctxRank ctx) (cmdBlockDepth cmd) 1

theorem jobs_map_eq_of_ready_sub {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {head : Item} {tail xs : List Item}
    (hItems : items q key = head :: tail) (hReady : head.phase ≠ .waiting) (hSub : xs.Sublist (head :: tail)) :
    (setItems q key xs).jobs.map (jobElem M (ctxRankOf hooks rank) (setItems q key xs)) =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
  have hGet : get q.queues key = some (head :: tail) := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some l => simp only [hG, Option.getD_some] at hItems; rw [hItems]
  have hHead : (items q key).head? = some head := by rw [hItems]; rfl
  have hNoSrc := no_sourceJob_in_ready_queue wf hHead hReady
  have hNoFg := no_fgJob_in_ready_queue wf hHead hReady
  apply List.map_congr_left
  intro j hj
  refine jobElem_congr ⟨rfl, rfl⟩ ?_ ?_
  · intro v _ hBg
    obtain ⟨it, hAt, _⟩ := wf.foreground j hj hBg
    rw [itemAt_allItems] at hAt
    have hPred := List.find?_some hAt
    have hTid : it.id = j.prepared.parent.id := beq_iff_eq.mp hPred
    obtain ⟨e, hE, hItE⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hAt)
    have hNeK : e.1 ≠ key := fun eq => by
      have hEqE : e = (key, head :: tail) := by
        have hg := (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
        rw [eq, hGet, Option.some.injEq] at hg
        exact Prod.ext eq hg.symm
      subst hEqE
      exact hNoFg j hj hBg it (by rw [hItems]; exact hItE) hTid
    change sourceCbsBehind (suffixAfterItem (put q.queues key xs) j.prepared.parent.id) = _
    rw [suffixAfterItem_put_sub_other ((wellFormedWith_none_iff q).mpr wf) hGet hSub hE hNeK hItE hTid]
  · intro b hw
    obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hj b hw
    have hNeK : e.1 ≠ key := fun eq => by
      have hEqE : e = (key, head :: tail) := by
        have hg := (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
        rw [eq, hGet, Option.some.injEq] at hg
        exact Prod.ext eq hg.symm
      subst hEqE
      exact hNoSrc j hj b hw t (by rw [hItems]; exact hT) hTid
    unfold sourceJobDepth
    change sourceCbsBehind (suffixAfterItem (put q.queues key xs) b.tail) = _
    rw [suffixAfterItem_put_sub_other ((wellFormedWith_none_iff q).mpr wf) hGet hSub hE hNeK hT hTid]

theorem queueElems_head_drop {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {head : Item} {tail : List Item}
    (hItems : items q key = head :: tail) (hReady : head.phase ≠ .waiting) :
    (queueElems M (ctxRankOf hooks rank) q).Perm
      (readyHeadElem M (ctxRankOf hooks rank) q head tail ::
        queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
  have hGet : get q.queues key = some (head :: tail) := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
  have hHead : (items q key).head? = some head := by rw [hItems]; rfl
  have hNoSrc := no_sourceJob_in_ready_queue wf hHead hReady
  have hElemEq : ∀ xs, queueListElems M (ctxRankOf hooks rank) (setItems q key tail) xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hJobsEq := jobs_map_eq_of_ready_sub (M := M) (hooks := hooks) (rank := rank)
    wf hItems hReady (List.Sublist.cons head (List.Sublist.refl tail))
  have hHeadSplit : queueListElems M (ctxRankOf hooks rank) q (head :: tail) =
      readyHeadElem M (ctxRankOf hooks rank) q head tail :: queueListElems M (ctxRankOf hooks rank) q tail := by
    cases hPh : head.phase with
    | waiting => exact (hReady hPh).elim
    | continued => simp [queueListElems, readyHeadElem, hPh]
    | fresh =>
      cases hB : head.body with
      | callback _ => simp [queueListElems, readyHeadElem, hPh, hB]
      | command cmd =>
        have hZero : sourceJobsCovering q.jobs ((head :: tail).map Item.id) = 0 := by
          apply sourceJobsCovering_eq_zero
          intro j hj b hw hm
          obtain ⟨it, hit, hid⟩ := List.mem_map.mp hm
          exact hNoSrc j hj b hw it (by rw [hItems]; exact hit) hid
        simp only [queueListElems, readyHeadElem, hPh, hB, itemDepth, hZero, Nat.add_zero]
  obtain ⟨rest, hP1, hP2⟩ := flatMap_put_perm q.queues (queueListElems M (ctxRankOf hooks rank) q) key (head :: tail) tail hGet
  have hMapCongr : (setItems q key tail).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (setItems q key tail) e.2) =
      (put q.queues key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
    flatMap_congr (fun e _ => hElemEq e.2)
  unfold queueElems
  rw [hJobsEq, hMapCongr, hHeadSplit] at *
  exact (List.Perm.append_right _ hP1).trans
    (by simpa only [List.cons_append] using List.Perm.cons _ (List.Perm.append_right _ hP2.symm))

theorem queueElems_head_prune_sublist {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {head : Item} {tail : List Item}
    (hItems : items q key = head :: tail) (hReady : head.phase ≠ .waiting) (g : Nat) :
    ∃ sub, (queueElems M (ctxRankOf hooks rank) (setItems q key (prune g tail))).Perm sub ∧
      sub.Sublist (queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
  have hHead : (items q key).head? = some head := by rw [hItems]; rfl
  have hNoSrc := no_sourceJob_in_ready_queue wf hHead hReady
  have hSubPrune : (prune g tail).Sublist tail := by
    unfold prune; split
    · exact List.Sublist.refl _
    · exact List.filter_sublist
  have hJobsEq : (setItems q key (prune g tail)).jobs.map (jobElem M (ctxRankOf hooks rank) (setItems q key (prune g tail))) =
      (setItems q key tail).jobs.map (jobElem M (ctxRankOf hooks rank) (setItems q key tail)) := by
    rw [jobs_map_eq_of_ready_sub wf hItems hReady (hSubPrune.trans (List.Sublist.cons head (List.Sublist.refl tail))),
      jobs_map_eq_of_ready_sub wf hItems hReady (List.Sublist.cons head (List.Sublist.refl tail))]
  have hElemEq1 : ∀ xs, queueListElems M (ctxRankOf hooks rank) (setItems q key (prune g tail)) xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hElemEq2 : ∀ xs, queueListElems M (ctxRankOf hooks rank) (setItems q key tail) xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hFlatSub : ((put q.queues key (prune g tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)).Sublist
      ((put q.queues key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
    have hPrSub : (queueListElems M (ctxRankOf hooks rank) q (prune g tail)).Sublist
        (queueListElems M (ctxRankOf hooks rank) q tail) :=
      queueListElems_prune_sublist g tail (fun j hj b hw it hit => hNoSrc j hj b hw it (by rw [hItems]; exact List.mem_cons_of_mem head hit))
    have hPutSub : ∀ (qs : List (Option Nat × List Item)),
        ((put qs key (prune g tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)).Sublist
        ((put qs key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
      intro qs
      induction qs with
      | nil => simpa [put] using hPrSub
      | cons row rest ih =>
        obtain ⟨k0, v0⟩ := row
        by_cases hEq : k0 = key
        · subst hEq
          simp only [put, beq_self_eq_true, ↓reduceIte, List.flatMap_cons]
          exact hPrSub.append (List.Sublist.refl _)
        · have hB : (k0 == key) = false := beq_false_of_ne hEq
          simp only [put, hB, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
          exact (List.Sublist.refl _).append ih
    exact hPutSub q.queues
  refine ⟨queueElems M (ctxRankOf hooks rank) (setItems q key (prune g tail)), List.Perm.refl _, ?_⟩
  unfold queueElems
  rw [hJobsEq]
  have hM1 : (setItems q key (prune g tail)).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (setItems q key (prune g tail)) e.2) =
      (put q.queues key (prune g tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
    flatMap_congr (fun e _ => hElemEq1 e.2)
  have hM2 : (setItems q key tail).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (setItems q key tail) e.2) =
      (put q.queues key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
    flatMap_congr (fun e _ => hElemEq2 e.2)
  rw [hM1, hM2]
  exact hFlatSub.append (List.Sublist.refl _)

theorem queueElems_head_to_waiting {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {head : Item} {tail : List Item}
    (hItems : items q key = head :: tail) (hReady : head.phase ≠ .waiting) :
    (queueElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting)).Perm
      (queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
  have hGet : get q.queues key = some (head :: tail) := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
  have hKeyMem : (key, head :: tail) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
  have hChgQueues : (changePhase q head.id .waiting).queues = put q.queues key ({ head with phase := .waiting } :: tail) := by
    have hAux : ∀ (qs : List (Option Nat × List Item)),
        (qs.map Prod.fst).Nodup →
        ((qs.flatMap Prod.snd).map Item.id).Nodup →
        (key, head :: tail) ∈ qs →
        (qs.map fun (k, xs) => (k, xs.map fun it => if it.id == head.id then { it with phase := .waiting } else it)) =
          put qs key ({ head with phase := .waiting } :: tail) := by
      intro qs
      induction qs with
      | nil => intro _ _ hm; cases hm
      | cons row rest ih =>
        obtain ⟨k0, v0⟩ := row
        intro hKNd hINd hm
        obtain ⟨hKFresh, hKRest⟩ := List.nodup_cons.mp hKNd
        rw [List.flatMap_cons, List.map_append, List.nodup_append] at hINd
        rcases List.mem_cons.mp hm with hEq | hInRest
        · cases hEq
          simp only [List.map_cons, put, beq_self_eq_true, ↓reduceIte]
          congr 1
          · congr 1
            have hTailNoHead : tail.map (fun it => if it.id == head.id then { it with phase := .waiting } else it) = tail := by
              apply list_map_id_of_mem
              intro it hit
              have hNe : it.id ≠ head.id := by
                have hNdH := hINd.1
                rw [List.map_cons, List.nodup_cons] at hNdH
                intro eq
                exact hNdH.1 (List.mem_map.mpr ⟨it, hit, eq⟩)
              simp [beq_false_of_ne hNe]
            simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, hTailNoHead]
          · apply list_map_id_of_mem
            intro e he
            have hNoHead : ∀ it ∈ e.2, it.id ≠ head.id := by
              intro it hit eq
              have hInR : it.id ∈ (rest.flatMap Prod.snd).map Item.id :=
                List.mem_map.mpr ⟨it, List.mem_flatMap.mpr ⟨e, he, hit⟩, rfl⟩
              exact hINd.2.2 head.id (List.mem_cons_self ..) it.id hInR eq.symm
            have hMapId : e.2.map (fun it => if it.id == head.id then { it with phase := .waiting } else it) = e.2 := by
              apply list_map_id_of_mem
              intro it hit
              simp [beq_false_of_ne (hNoHead it hit)]
            exact Prod.ext rfl hMapId
        · have hNeK : k0 ≠ key := fun eq => hKFresh (eq ▸ List.mem_map.mpr ⟨(key, head :: tail), hInRest, rfl⟩)
          have hB : (k0 == key) = false := beq_false_of_ne hNeK
          simp only [List.map_cons, put, hB, Bool.false_eq_true, ↓reduceIte]
          congr 1
          · have hNoHead : ∀ it ∈ v0, it.id ≠ head.id := by
              intro it hit eq
              have hInR : head.id ∈ (rest.flatMap Prod.snd).map Item.id :=
                List.mem_map.mpr ⟨head, List.mem_flatMap.mpr ⟨(key, head :: tail), hInRest, List.mem_cons_self ..⟩, rfl⟩
              exact hINd.2.2 it.id (List.mem_map.mpr ⟨it, hit, rfl⟩) head.id hInR eq
            have hMapId : v0.map (fun it => if it.id == head.id then { it with phase := .waiting } else it) = v0 := by
              apply list_map_id_of_mem
              intro it hit
              simp [beq_false_of_ne (hNoHead it hit)]
            exact Prod.ext rfl hMapId
          · exact ih hKRest hINd.2.1 hInRest
    exact hAux q.queues wf.queueKeys wf.distinct hKeyMem
  have hElemEq1 : ∀ xs, queueListElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting) xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hElemEq2 : ∀ xs, queueListElems M (ctxRankOf hooks rank) (setItems q key tail) xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hFlatEq : ((put q.queues key ({ head with phase := .waiting } :: tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) =
      ((put q.queues key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
    have hAux : ∀ (qs : List (Option Nat × List Item)),
        ((put qs key ({ head with phase := .waiting } :: tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) =
        ((put qs key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
      intro qs
      induction qs with
      | nil => simp [put, queueListElems]
      | cons row rest ih =>
        obtain ⟨k0, v0⟩ := row
        by_cases hEq : k0 = key
        · subst hEq; simp [put, queueListElems]
        · have hB : (k0 == key) = false := beq_false_of_ne hEq
          simp only [put, hB, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, ih]
    exact hAux q.queues
  have hJobsEq : (changePhase q head.id .waiting).jobs.map (jobElem M (ctxRankOf hooks rank) (changePhase q head.id .waiting)) =
      (setItems q key tail).jobs.map (jobElem M (ctxRankOf hooks rank) (setItems q key tail)) := by
    rw [jobs_map_eq_of_ready_sub wf hItems hReady (List.Sublist.cons head (List.Sublist.refl tail))]
    apply List.map_congr_left
    intro j _
    refine jobElem_congr ⟨rfl, rfl⟩ ?_ ?_
    · intro _ _ _; exact suffixAfterItem_changePhase_cbs q head.id .waiting _
    · intro _ _; exact suffixAfterItem_changePhase_cbs q head.id .waiting _
  unfold queueElems
  rw [hJobsEq]
  have hM1 : (changePhase q head.id .waiting).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting) e.2) =
      (put q.queues key ({ head with phase := .waiting } :: tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) := by
    rw [flatMap_congr (fun e _ => hElemEq1 e.2), hChgQueues]
  have hM2 : (setItems q key tail).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (setItems q key tail) e.2) =
      (put q.queues key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
    flatMap_congr (fun e _ => hElemEq2 e.2)
  rw [hM1, hM2, hFlatEq]

theorem msetLt_of_drop_and_sublist {α : Type} {r : α → α → Prop}
    {xs mid ys rep rest : List α} {a : α}
    (hXs : xs.Perm (a :: rest))
    (hMid : mid.Perm (rep ++ rest))
    (hRep : ∀ b ∈ rep, r b a)
    (hSub : ∃ sub, ys.Perm sub ∧ sub.Sublist mid) :
    MSetLt r ys xs := by
  have h1 : MSetLt r mid xs := MSetLt.single ⟨a, rep, rest, hXs, hMid, hRep⟩
  obtain ⟨sub, hYs, hSubM⟩ := hSub
  rcases msetLt_sublist_or_eq r hSubM with rfl | hDrop
  · exact msetLt_perm_left hYs h1
  · exact msetLt_perm_left hYs (msetLt_trans hDrop h1)

theorem queueElems_head_fresh_to_waiting {pending : Option Nat} {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormedWith pending surplus) {key : Option Nat} {head : Item} {tail : List Item}
    {cmd : Command} (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh)
    (hBody : head.body = .command cmd) :
    (queueElems M (ctxRankOf hooks rank) q).Perm
      (.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
          (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
        queueElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting)) := by
  have hGet : get q.queues key = some (head :: tail) := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
  have hKeyMem : (key, head :: tail) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
  have hChgQueues : (changePhase q head.id .waiting).queues = put q.queues key ({ head with phase := .waiting } :: tail) := by
    have hAux : ∀ (qs : List (Option Nat × List Item)),
        (qs.map Prod.fst).Nodup → ((qs.flatMap Prod.snd).map Item.id).Nodup → (key, head :: tail) ∈ qs →
        (qs.map fun (k, xs) => (k, xs.map fun it => if it.id == head.id then { it with phase := .waiting } else it)) =
          put qs key ({ head with phase := .waiting } :: tail) := by
      intro qs
      induction qs with
      | nil => intro _ _ hm; cases hm
      | cons row rest ih =>
        obtain ⟨k0, v0⟩ := row
        intro hKNd hINd hm
        obtain ⟨hKFresh, hKRest⟩ := List.nodup_cons.mp hKNd
        rw [List.flatMap_cons, List.map_append, List.nodup_append] at hINd
        rcases List.mem_cons.mp hm with hEq | hInRest
        · cases hEq
          simp only [List.map_cons, put, beq_self_eq_true, ↓reduceIte]
          congr 1
          · congr 1
            have hTailNoHead : tail.map (fun it => if it.id == head.id then { it with phase := .waiting } else it) = tail := by
              apply list_map_id_of_mem
              intro it hit
              have hNe : it.id ≠ head.id := by
                have hNdH := hINd.1
                rw [List.map_cons, List.nodup_cons] at hNdH
                intro eq
                exact hNdH.1 (List.mem_map.mpr ⟨it, hit, eq⟩)
              simp [beq_false_of_ne hNe]
            simp only [List.map_cons, beq_self_eq_true, ↓reduceIte, hTailNoHead]
          · apply list_map_id_of_mem
            intro e he
            have hNoHead : ∀ it ∈ e.2, it.id ≠ head.id := by
              intro it hit eq
              have hInR : it.id ∈ (rest.flatMap Prod.snd).map Item.id :=
                List.mem_map.mpr ⟨it, List.mem_flatMap.mpr ⟨e, he, hit⟩, rfl⟩
              exact hINd.2.2 head.id (List.mem_cons_self ..) it.id hInR eq.symm
            exact Prod.ext rfl (list_map_id_of_mem (fun it hit => by simp [beq_false_of_ne (hNoHead it hit)]))
        · have hNeK : k0 ≠ key := fun eq => hKFresh (eq ▸ List.mem_map.mpr ⟨(key, head :: tail), hInRest, rfl⟩)
          have hB : (k0 == key) = false := beq_false_of_ne hNeK
          simp only [List.map_cons, put, hB, Bool.false_eq_true, ↓reduceIte]
          congr 1
          · have hNoHead : ∀ it ∈ v0, it.id ≠ head.id := by
              intro it hit eq
              have hInR : head.id ∈ (rest.flatMap Prod.snd).map Item.id :=
                List.mem_map.mpr ⟨head, List.mem_flatMap.mpr ⟨(key, head :: tail), hInRest, List.mem_cons_self ..⟩, rfl⟩
              exact hINd.2.2 it.id (List.mem_map.mpr ⟨it, hit, rfl⟩) head.id hInR eq
            exact Prod.ext rfl (list_map_id_of_mem (fun it hit => by simp [beq_false_of_ne (hNoHead it hit)]))
          · exact ih hKRest hINd.2.1 hInRest
    exact hAux q.queues wf.queueKeys wf.distinct hKeyMem
  have hElemEq : ∀ xs, queueListElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting) xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hJobsEq : (changePhase q head.id .waiting).jobs.map (jobElem M (ctxRankOf hooks rank) (changePhase q head.id .waiting)) =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
    apply List.map_congr_left
    intro j _
    refine jobElem_congr ⟨rfl, rfl⟩ ?_ ?_
    · intro _ _ _; exact suffixAfterItem_changePhase_cbs q head.id .waiting _
    · intro _ _; exact suffixAfterItem_changePhase_cbs q head.id .waiting _
  obtain ⟨rest, hP1, hP2⟩ := flatMap_put_perm q.queues (queueListElems M (ctxRankOf hooks rank) q)
    key (head :: tail) ({ head with phase := .waiting } :: tail) hGet
  have hM1 : (changePhase q head.id .waiting).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting) e.2) =
      (put q.queues key ({ head with phase := .waiting } :: tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) := by
    rw [flatMap_congr (fun e _ => hElemEq e.2), hChgQueues]
  have hHeadStep : queueListElems M (ctxRankOf hooks rank) q (head :: tail) =
      .active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
        (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
        queueListElems M (ctxRankOf hooks rank) q ({ head with phase := .waiting } :: tail) := by
    simp only [queueListElems, hFresh, hBody]
  unfold queueElems
  rw [hJobsEq, hM1]
  rw [hHeadStep] at hP1
  exact (List.Perm.append_right _ hP1).trans
    (by simpa only [List.cons_append] using List.Perm.cons _ (List.Perm.append_right _ hP2.symm))

theorem queueElems_enqueueJob_nonSource {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    (q : QueueData) (prep : Prepared) (bg : Bool) (work : Work)
    (hNonSrc : ∀ batch, work ≠ .source batch) :
    (queueElems M (ctxRankOf hooks rank) (enqueueJob q prep bg work).1).Perm
      (jobElem M (ctxRankOf hooks rank) q ⟨q.nextId, prep, bg, work⟩ ::
        queueElems M (ctxRankOf hooks rank) q) := by
  let q' := (enqueueJob q prep bg work).1
  let jNew : Job := ⟨q.nextId, prep, bg, work⟩
  have hDepthEq : ∀ x suf, itemDepth q'.jobs x suf = itemDepth q.jobs x suf := by
    intro x suf
    unfold itemDepth
    congr 1
    change sourceJobsCovering (q.jobs ++ [jNew]) _ = sourceJobsCovering q.jobs _
    rw [sourceJobsCovering_append]
    have hZ : sourceJobsCovering [jNew] ((x :: suf).map Item.id) = 0 := by
      apply sourceJobsCovering_eq_zero
      intro j hj b hw
      simp only [List.mem_singleton] at hj
      subst hj
      exact (hNonSrc b hw).elim
    omega
  have hQEq : q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2) =
      q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
    flatMap_congr (fun e _ => queueListElems_congr (fun _ x suf _ _ _ => hDepthEq x suf) (fun _ _ _ _ => ⟨rfl, rfl⟩))
  have hJMap : q'.jobs.map (jobElem M (ctxRankOf hooks rank) q') =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) ++ [jobElem M (ctxRankOf hooks rank) q jNew] := by
    change (q.jobs ++ [jNew]).map (jobElem M (ctxRankOf hooks rank) q') = _
    rw [List.map_append, List.map_singleton]
    rfl
  unfold queueElems
  change (q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2) ++
    q'.jobs.map (jobElem M (ctxRankOf hooks rank) q')).Perm _
  rw [hQEq, hJMap, ← List.append_assoc]
  exact (List.perm_append_comm (l₁ := _) (l₂ := [jobElem M (ctxRankOf hooks rank) q jNew]))

theorem queueElems_drop_job_nonSource {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormed surplus) {j : Job} (hJ : j ∈ q.jobs)
    (hNonSrc : ∀ batch, j.work ≠ .source batch) :
    (queueElems M (ctxRankOf hooks rank) q).Perm
      (jobElem M (ctxRankOf hooks rank) q j ::
        queueElems M (ctxRankOf hooks rank) { q with jobs := q.jobs.filter (·.id != j.id) }) := by
  let q' : QueueData := { q with jobs := q.jobs.filter (·.id != j.id) }
  have hQEq : q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2) =
      q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
    flatMap_congr (fun e _ => queueListElems_congr
      (fun _ x suf _ _ _ => by
        unfold itemDepth
        congr 1
        exact sourceJobsCovering_filter_drop_other (fun b hw => (hNonSrc b hw).elim) wf.jobIds hJ)
      (fun _ _ _ _ => ⟨rfl, rfl⟩))
  have hJobsPerm : q.jobs.Perm (j :: q'.jobs) := by
    have hAux : ∀ (js : List Job), (js.map Job.id).Nodup → j ∈ js →
        js.Perm (j :: js.filter (·.id != j.id)) := by
      intro js
      induction js with
      | nil => intro _ hm; cases hm
      | cons a as ih =>
        intro hNd hm
        obtain ⟨hFresh, hRest⟩ := List.nodup_cons.mp hNd
        rcases List.mem_cons.mp hm with rfl | hIn
        · have hEq : as.filter (·.id != j.id) = as := List.filter_eq_self.mpr (fun x hx => by
            simp only [bne_iff_ne]; intro eq; exact hFresh (List.mem_map.mpr ⟨x, hx, eq⟩))
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hEq]
          exact List.Perm.refl _
        · have hNe : a.id ≠ j.id := fun eq => hFresh (List.mem_map.mpr ⟨j, hIn, eq.symm⟩)
          have hB : (a.id != j.id) = true := by simp [hNe]
          simp only [List.filter_cons, hB, ↓reduceIte]
          exact (List.Perm.cons a (ih hRest hIn)).trans (List.Perm.swap j a _)
    exact hAux q.jobs wf.jobIds hJ
  have hJMapEq : q'.jobs.map (jobElem M (ctxRankOf hooks rank) q') =
      q'.jobs.map (jobElem M (ctxRankOf hooks rank) q) :=
    List.map_congr_left (fun _ _ => jobElem_congr ⟨rfl, rfl⟩ (fun _ _ _ => rfl) (fun _ _ => rfl))
  unfold queueElems
  change (q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) ++
    q.jobs.map (jobElem M (ctxRankOf hooks rank) q)).Perm
    (jobElem M (ctxRankOf hooks rank) q j ::
      (q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2) ++
        q'.jobs.map (jobElem M (ctxRankOf hooks rank) q')))
  rw [hQEq, hJMapEq]
  have hMP := hJobsPerm.map (jobElem M (ctxRankOf hooks rank) q)
  simp only [List.map_cons] at hMP
  exact (List.Perm.append_left _ hMP).trans (List.perm_middle (l₁ := _) (l₂ := _) (a := _))

theorem queueElems_enqueueJob_source {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {head : Item} {tail : List Item}
    {cmd : Command} (prep : Prepared) (batch : SourceBatch)
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh)
    (hBody : head.body = .command cmd) (hTail : batch.tail = head.id) :
    let q' := (enqueueJob q prep false (.source batch)).1
    let jNew : Job := ⟨q.nextId, prep, false, .source batch⟩
    (queueElems M (ctxRankOf hooks rank) q').Perm
      (.active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
          (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
        jobElem M (ctxRankOf hooks rank) q' jNew ::
        queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
  intro q' jNew
  have hGet : get q.queues key = some (head :: tail) := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
  have hKeyMem : (key, head :: tail) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
  have hReady : head.phase ≠ .waiting := by rw [hFresh]; decide
  have hHead : (items q key).head? = some head := by rw [hItems]; rfl
  have hNoSrc := no_sourceJob_in_ready_queue wf hHead hReady
  have hHeadNotInTail : head.id ∉ tail.map Item.id := by
    have hNd : ((head :: tail).map Item.id).Nodup :=
      wf.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hKeyMem).map Item.id)
    exact (List.nodup_cons.mp hNd).1
  have hHeadNotInOther : ∀ e ∈ q.queues, e.1 ≠ key → head.id ∉ e.2.map Item.id := by
    intro e hE hNe hm
    obtain ⟨it, hit, hid⟩ := List.mem_map.mp hm
    exact flatMap_nodup_disjoint wf.queueKeys wf.distinct hE hKeyMem
      (fun eq => hNe (congrArg Prod.fst eq)) hit (List.mem_cons_self ..) hid
  have hDepthTail : ∀ x suf, (∀ u ∈ x :: suf, u.id ≠ head.id) → itemDepth q'.jobs x suf = itemDepth q.jobs x suf := by
    intro x suf hNo
    unfold itemDepth
    congr 1
    change sourceJobsCovering (q.jobs ++ [jNew]) _ = sourceJobsCovering q.jobs _
    rw [sourceJobsCovering_append]
    have hZ : sourceJobsCovering [jNew] ((x :: suf).map Item.id) = 0 := by
      apply sourceJobsCovering_eq_zero
      intro j hj b hw hm
      simp only [List.mem_singleton] at hj; subst hj
      cases hw
      obtain ⟨u, hu, huid⟩ := List.mem_map.mp hm
      exact hNo u hu (huid.trans hTail)
    omega
  have hListTail : queueListElems M (ctxRankOf hooks rank) q' tail =
      queueListElems M (ctxRankOf hooks rank) q tail :=
    queueListElems_congr
      (fun p1 x p2 hEq _ _ => hDepthTail x p2 (fun u hu => by
        intro eq
        exact hHeadNotInTail (List.mem_map.mpr ⟨u, by rw [hEq]; exact List.mem_append_right _ hu, eq⟩)))
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hListHead : queueListElems M (ctxRankOf hooks rank) q' (head :: tail) =
      .active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
        (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
        queueListElems M (ctxRankOf hooks rank) q tail := by
    simp only [queueListElems, hFresh, hBody, hListTail]
    congr 1
    have hD : itemDepth q'.jobs head tail = sourceCbsBehind tail + 1 := by
      unfold itemDepth
      change sourceCbsBehind tail + sourceJobsCovering (q.jobs ++ [jNew]) ((head :: tail).map Item.id) = _
      rw [sourceJobsCovering_append]
      have hZ : sourceJobsCovering q.jobs ((head :: tail).map Item.id) = 0 := by
        apply sourceJobsCovering_eq_zero
        intro j hj b hw hm
        obtain ⟨it, hit, hid⟩ := List.mem_map.mp hm
        exact hNoSrc j hj b hw it (by rw [hItems]; exact hit) hid
      have hOne : sourceJobsCovering [jNew] ((head :: tail).map Item.id) = 1 := by
        unfold sourceJobsCovering
        simp [jNew, hTail, List.contains_iff_mem]
      omega
    rw [hD]; rfl
  have hQOther : ∀ e ∈ q.queues, e.1 ≠ key →
      queueListElems M (ctxRankOf hooks rank) q' e.2 = queueListElems M (ctxRankOf hooks rank) q e.2 := by
    intro e hE hNe
    exact queueListElems_congr
      (fun p1 x p2 hEq _ _ => hDepthTail x p2 (fun u hu eq =>
        hHeadNotInOther e hE hNe (List.mem_map.mpr ⟨u, by rw [hEq]; exact List.mem_append_right _ hu, eq⟩)))
      (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hFlatPerm : (q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2)).Perm
      (.active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
          (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
        (setItems q key tail).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (setItems q key tail) e.2)) := by
    have hDropPerm := queueElems_head_drop (M := M) (hooks := hooks) (rank := rank) wf hItems hReady
    clear hDropPerm
    have hAux : ∀ (qs : List (Option Nat × List Item)),
        (∀ e ∈ qs, e ∈ q.queues) → (qs.map Prod.fst).Nodup → (key, head :: tail) ∈ qs →
        (qs.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2)).Perm
          (.active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
            (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
            (put qs key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
      intro qs
      induction qs with
      | nil => intro _ _ hm; cases hm
      | cons row rest ih =>
        obtain ⟨k0, v0⟩ := row
        intro hSub hNd hm
        obtain ⟨hKFresh, hKRest⟩ := List.nodup_cons.mp hNd
        rcases List.mem_cons.mp hm with hEq | hInRest
        · cases hEq
          simp only [List.flatMap_cons, put, beq_self_eq_true, ↓reduceIte, hListHead]
          have hRestEq : rest.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2) =
              rest.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
            flatMap_congr (fun e he => hQOther e (hSub e (List.mem_cons_of_mem _ he)) (fun eq =>
              hKFresh (eq ▸ List.mem_map.mpr ⟨e, he, rfl⟩)))
          rw [hRestEq]
          exact List.Perm.refl _
        · have hNe : k0 ≠ key := fun eq => hKFresh (eq ▸ List.mem_map.mpr ⟨(key, head :: tail), hInRest, rfl⟩)
          have hB : (k0 == key) = false := beq_false_of_ne hNe
          simp only [List.flatMap_cons, put, hB, Bool.false_eq_true, ↓reduceIte]
          rw [hQOther (k0, v0) (hSub _ (List.mem_cons_self ..)) hNe]
          exact (List.Perm.append_left _ (ih (fun e he => hSub e (List.mem_cons_of_mem _ he)) hKRest hInRest)).trans
            (List.perm_middle (l₁ := _) (l₂ := _) (a := _))
    have hM2 : (setItems q key tail).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (setItems q key tail) e.2) =
        (put q.queues key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
      flatMap_congr (fun e _ => queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩))
    rw [hM2]
    exact hAux q.queues (fun _ h => h) wf.queueKeys hKeyMem
  have hJobsEq := jobs_map_eq_of_ready_sub (M := M) (hooks := hooks) (rank := rank)
    wf hItems hReady (List.Sublist.cons head (List.Sublist.refl tail))
  have hJMap : q'.jobs.map (jobElem M (ctxRankOf hooks rank) q') =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) ++ [jobElem M (ctxRankOf hooks rank) q' jNew] := by
    change (q.jobs ++ [jNew]).map (jobElem M (ctxRankOf hooks rank) q') = _
    rw [List.map_append, List.map_singleton]
    rfl
  unfold queueElems
  rw [hJMap, hJobsEq]
  have h1 := List.Perm.append_right (q.jobs.map (jobElem M (ctxRankOf hooks rank) q)) hFlatPerm
  have h2 : ((q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2)) ++
      (q.jobs.map (jobElem M (ctxRankOf hooks rank) q) ++ [jobElem M (ctxRankOf hooks rank) q' jNew])).Perm
      (jobElem M (ctxRankOf hooks rank) q' jNew ::
        ((q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2)) ++
          q.jobs.map (jobElem M (ctxRankOf hooks rank) q))) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm (l₁ := _) (l₂ := [jobElem M (ctxRankOf hooks rank) q' jNew])
  exact h2.trans ((List.Perm.cons _ h1).trans (List.Perm.swap _ _ _))

end Tmuxspec.Server.Queue
