import Tmuxspec.Server.HooksTermElems

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem getLast?_append_ne_nil {α : Type} (xs : List α) {ys : List α} (h : ys ≠ []) :
    (xs ++ ys).getLast? = ys.getLast? := by
  rw [List.getLast?_append]
  cases hY : ys.getLast? with
  | none => exact (h (List.getLast?_eq_none_iff.mp hY)).elim
  | some y => rfl

theorem dropLast_append_getLast {α : Type} :
    ∀ (xs : List α) (h : xs ≠ []), xs.dropLast ++ [xs.getLast h] = xs
  | [], h => (h rfl).elim
  | [_], _ => rfl
  | a :: b :: rest, _ => by
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rest),
      List.getLast_cons (List.cons_ne_nil b rest), List.cons_append]
    exact congrArg (a :: ·) (dropLast_append_getLast (b :: rest) (List.cons_ne_nil b rest))

theorem jobs_perm_remove {jobs : List Job} {j : Job} (hNd : (jobs.map Job.id).Nodup) (hMem : j ∈ jobs) :
    jobs.Perm (j :: jobs.filter (·.id != j.id)) := by
  induction jobs with
  | nil => cases hMem
  | cons a as ih =>
    obtain ⟨hFresh, hRest⟩ := List.nodup_cons.mp hNd
    rcases List.mem_cons.mp hMem with rfl | hIn
    · have hEq : as.filter (·.id != j.id) = as := List.filter_eq_self.mpr (fun x hx => by
        simp only [bne_iff_ne]; intro eq; exact hFresh (List.mem_map.mpr ⟨x, hx, eq⟩))
      simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hEq]
      exact List.Perm.refl _
    · have hNe : a.id ≠ j.id := fun eq => hFresh (List.mem_map.mpr ⟨j, hIn, eq.symm⟩)
      have hB : (a.id != j.id) = true := by simp [hNe]
      simp only [List.filter_cons, hB, ↓reduceIte]
      exact (List.Perm.cons a (ih hRest hIn)).trans (List.Perm.swap j a _)

theorem suffixAfterItem_put_other_queue {q : QueueData} (wf : q.WellFormed surplus)
    {key : Option Nat} {old newList : List Item} (hGet : get q.queues key = some old)
    (hFresh : ∀ x ∈ newList, (∃ it ∈ old, it.id = x.id) ∨ ∀ it ∈ q.allItems, x.id ≠ it.id)
    {e : Option Nat × List Item} (hE : e ∈ q.queues) (hNeK : e.1 ≠ key)
    {it : Item} (hItE : it ∈ e.2) {tid : Nat} (hTid : it.id = tid) :
    suffixAfterItem (put q.queues key newList) tid = suffixAfterItem q.queues tid := by
  have hKeyMem : (key, old) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key old).mp hGet
  have hPutNd : ((put q.queues key newList).map Prod.fst).Nodup := put_keys_nodup q.queues key newList wf.queueKeys
  obtain ⟨a, b, hESplit⟩ := List.append_of_mem hItE
  have hOldSuf : suffixAfterItem q.queues tid = b := by
    rw [← hTid]; exact suffixAfterItem_of_mem ((wellFormedWith_none_iff q).mpr wf) hE hESplit
  have hGetE : get (put q.queues key newList) e.1 = some e.2 := by
    rw [get_put_ne q.queues key e.1 _ (Ne.symm hNeK)]
    exact (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
  have hInPut : (e.1, e.2) ∈ put q.queues key newList := (get_eq_some_iff_mem _ hPutNd e.1 e.2).mp hGetE
  have hFind : (put q.queues key newList).find? (fun p => p.2.any (·.id == tid)) = some (e.1, e.2) := by
    have hAny : e.2.any (·.id == tid) = true := List.any_eq_true.mpr ⟨it, hItE, beq_iff_eq.mpr hTid⟩
    cases hf : (put q.queues key newList).find? (fun p => p.2.any (·.id == tid)) with
    | none => exact (List.find?_eq_none.mp hf (e.1, e.2) hInPut hAny).elim
    | some e' =>
      have hMemE' := List.mem_of_find?_eq_some hf
      have hAnyE' := List.find?_some hf
      obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp hAnyE'
      have hytEq : y.id = tid := beq_iff_eq.mp hyt
      rcases put_mem_nodup q.queues wf.queueKeys key newList e' hMemE' with rfl | ⟨hOld, _⟩
      · rcases hFresh y hy with ⟨z, hz, hzid⟩ | hFr
        · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hKeyMem hE
            (fun eq => hNeK (congrArg Prod.fst eq).symm) hz hItE (hzid.trans (hytEq.trans hTid.symm))).elim
        · exact (hFr it (List.mem_flatMap.mpr ⟨e, hE, hItE⟩) (hytEq.trans hTid.symm)).elim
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

theorem other_job_in_other_queue {q : QueueData} (wf : q.WellFormed surplus)
    {job : Job} {batch : SourceBatch} (hJ : job ∈ q.jobs) (hW : job.work = .source batch)
    {key : Option Nat} {list : List Item} (hGet : get q.queues key = some list)
    (hTailIn : ∃ t ∈ list, t.id = batch.tail) :
    ∀ j2 ∈ q.jobs, j2.id ≠ job.id →
      (j2.background = false → ∃ e ∈ q.queues, e.1 ≠ key ∧ ∃ it ∈ e.2, it.id = j2.prepared.parent.id) ∧
      (∀ b2, j2.work = .source b2 → ∃ e ∈ q.queues, e.1 ≠ key ∧ ∃ it ∈ e.2, it.id = b2.tail) := by
  have hKeyMem : (key, list) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hGet
  obtain ⟨hBg, e0, hE0, ⟨p0, hP0, hPid0⟩, ⟨t0, hT0, hTid0⟩⟩ := wf.sourceJobs job hJ batch hW
  obtain ⟨t1, hT1, hTid1⟩ := hTailIn
  have hEqE0 : e0 = (key, list) := by
    by_cases h : e0 = (key, list)
    · exact h
    · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hE0 hKeyMem h hT0 hT1 (hTid0.trans hTid1.symm)).elim
  subst hEqE0
  intro j2 hJ2 hNe
  constructor
  · intro hBg2
    obtain ⟨it2, hAt2, _⟩ := wf.foreground j2 hJ2 hBg2
    rw [itemAt_allItems] at hAt2
    have hPred := List.find?_some hAt2
    have hTid2 : it2.id = j2.prepared.parent.id := beq_iff_eq.mp hPred
    obtain ⟨e2, hE2, hIt2⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hAt2)
    have hNeK : e2.1 ≠ key := fun eq => by
      have hEqE2 : e2 = (key, list) := by
        have hg := (get_eq_some_iff_mem q.queues wf.queueKeys e2.1 e2.2).mpr hE2
        rw [eq, hGet, Option.some.injEq] at hg
        exact Prod.ext eq hg.symm
      subst hEqE2
      have hSame := unique_fg_job_in_queue wf hJ hJ2 hBg hBg2 hKeyMem hP0 hIt2 hPid0 hTid2
      exact hNe (congrArg Job.id hSame.symm)
    exact ⟨e2, hE2, hNeK, it2, hIt2, hTid2⟩
  · intro b2 hW2
    obtain ⟨_, e2, hE2, _, ⟨t2, hT2, hTid2⟩⟩ := wf.sourceJobs j2 hJ2 b2 hW2
    have hNeK : e2.1 ≠ key := fun eq => by
      have hEqE2 : e2 = (key, list) := by
        have hg := (get_eq_some_iff_mem q.queues wf.queueKeys e2.1 e2.2).mpr hE2
        rw [eq, hGet, Option.some.injEq] at hg
        exact Prod.ext eq hg.symm
      subst hEqE2
      exact other_sourceJob_not_in_fg_queue wf hJ hBg hKeyMem hP0 hPid0 j2 hJ2 hNe b2 hW2 t2 hT2 hTid2
    exact ⟨e2, hE2, hNeK, t2, hT2, hTid2⟩

theorem queueElems_insertAfter_sourceComplete_head {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {head : Item} {tail : List Item}
    {cmd : Command} (client owner : Option Nat)
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh)
    (hBody : head.body = .command cmd) :
    let q' := (insertAfter q head.id client 0 [.callback (.sourceComplete owner)]).1
    (queueElems M (ctxRankOf hooks rank) q').Perm
      (.active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
          (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
        .callback ::
        queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
  intro q'
  have hGet : get q.queues key = some (head :: tail) := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
  have hKeyMem : (key, head :: tail) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
  have hReady : head.phase ≠ .waiting := by rw [hFresh]; decide
  have hHead : (items q key).head? = some head := by rw [hItems]; rfl
  have hNoSrc := no_sourceJob_in_ready_queue wf hHead hReady
  have hNoFg := no_fgJob_in_ready_queue wf hHead hReady
  have hFind : q.queues.find? (fun entry => entry.2.any (·.id == head.id)) = some (key, head :: tail) := by
    have hAny : (head :: tail).any (·.id == head.id) = true :=
      List.any_eq_true.mpr ⟨head, List.mem_cons_self .., beq_self_eq_true _⟩
    cases hf : q.queues.find? (fun entry => entry.2.any (·.id == head.id)) with
    | none => exact (List.find?_eq_none.mp hf (key, head :: tail) hKeyMem hAny).elim
    | some e =>
      have hMemE := List.mem_of_find?_eq_some hf
      have hAnyE := List.find?_some hf
      obtain ⟨it, hit, hid⟩ := List.any_eq_true.mp hAnyE
      have hidEq : it.id = head.id := beq_iff_eq.mp hid
      by_cases hEqE : e = (key, head :: tail)
      · exact congrArg some hEqE
      · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hMemE hKeyMem hEqE hit (List.mem_cons_self ..) hidEq).elim
  let cb : Item := ⟨q.nextId, .callback (.sourceComplete owner), 0, client, .fresh⟩
  have hQ'Queues : q'.queues = put q.queues key (head :: cb :: tail) := by
    dsimp only [q', insertAfter]
    rw [hFind]
    have hSpan : (head :: tail).span (·.id != head.id) = ([], head :: tail) := by
      change List.span.loop (·.id != head.id) (head :: tail) [] = _
      simp [List.span.loop]
    simp [mkItems, setItems, hSpan, cb]
  have hFreshList : ∀ x ∈ head :: cb :: tail, (∃ it ∈ head :: tail, it.id = x.id) ∨ ∀ it ∈ q.allItems, x.id ≠ it.id := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h1
    · exact Or.inl ⟨x, List.mem_cons_self .., rfl⟩
    · rcases List.mem_cons.mp h1 with rfl | h2
      · right; intro it hit heq; have := wf.idBound it hit; dsimp only [cb] at heq; omega
      · exact Or.inl ⟨x, List.mem_cons_of_mem head h2, rfl⟩
  have hJobsEq1 : q'.jobs.map (jobElem M (ctxRankOf hooks rank) q') =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
    have hJ : q'.jobs = q.jobs := by dsimp only [q', insertAfter]; rw [hFind]; rfl
    rw [hJ]
    apply List.map_congr_left
    intro j hj
    refine jobElem_congr ⟨by dsimp only [q', insertAfter]; rw [hFind]; rfl,
      by dsimp only [q', insertAfter]; rw [hFind]; rfl⟩ ?_ ?_
    · intro v _ hBg
      obtain ⟨it, hAt, _⟩ := wf.foreground j hj hBg
      rw [itemAt_allItems] at hAt
      have hPred := List.find?_some hAt
      have hTid : it.id = j.prepared.parent.id := beq_iff_eq.mp hPred
      obtain ⟨e, hE, hItE⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hAt)
      have hNeK : e.1 ≠ key := fun eq => by
        have hEqE : e = (key, head :: tail) := by
          have hg := (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
          rw [eq, hGet, Option.some.injEq] at hg; exact Prod.ext eq hg.symm
        subst hEqE; exact hNoFg j hj hBg it (by rw [hItems]; exact hItE) hTid
      rw [hQ'Queues, suffixAfterItem_put_other_queue wf hGet hFreshList hE hNeK hItE hTid]
    · intro b hw
      obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hj b hw
      have hNeK : e.1 ≠ key := fun eq => by
        have hEqE : e = (key, head :: tail) := by
          have hg := (get_eq_some_iff_mem q.queues wf.queueKeys e.1 e.2).mpr hE
          rw [eq, hGet, Option.some.injEq] at hg; exact Prod.ext eq hg.symm
        subst hEqE; exact hNoSrc j hj b hw t (by rw [hItems]; exact hT) hTid
      unfold sourceJobDepth
      rw [hQ'Queues, suffixAfterItem_put_other_queue wf hGet hFreshList hE hNeK hT hTid]
  have hJobsEq2 := jobs_map_eq_of_ready_sub (M := M) (hooks := hooks) (rank := rank)
    wf hItems hReady (List.Sublist.cons head (List.Sublist.refl tail))
  have hQ'J : q'.jobs = q.jobs := by dsimp only [q', insertAfter]; rw [hFind]; rfl
  have hQ'C : q'.contexts = q.contexts := by dsimp only [q', insertAfter]; rw [hFind]; rfl
  have hElemEq : ∀ xs, queueListElems M (ctxRankOf hooks rank) q' xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => by simp [itemDepth, hQ'J]) (fun _ _ _ _ => by simp [contextAt, hQ'C])
  have hElemEqT : ∀ xs, queueListElems M (ctxRankOf hooks rank) (setItems q key tail) xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hListNew : queueListElems M (ctxRankOf hooks rank) q (head :: cb :: tail) =
      .active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
        (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
        .callback :: queueListElems M (ctxRankOf hooks rank) q tail := by
    have hD : itemDepth q.jobs head (cb :: tail) = sourceCbsBehind tail + 1 := by
      unfold itemDepth
      have hCb : sourceCbsBehind (cb :: tail) = sourceCbsBehind tail + 1 := by
        unfold sourceCbsBehind; rw [List.countP_cons]; simp [cb, isSourceCompleteCb]
      have hZero : sourceJobsCovering q.jobs ((head :: cb :: tail).map Item.id) = 0 := by
        apply sourceJobsCovering_eq_zero
        intro j hj b hw hm
        obtain ⟨it, hit, hid⟩ := List.mem_map.mp hm
        rcases List.mem_cons.mp hit with rfl | h1
        · exact hNoSrc j hj b hw it (by rw [hItems]; exact List.mem_cons_self ..) hid
        · rcases List.mem_cons.mp h1 with rfl | h2
          · obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hj b hw
            have hLt := wf.idBound t (List.mem_flatMap.mpr ⟨e, hE, hT⟩)
            dsimp only [cb] at hid; omega
          · exact hNoSrc j hj b hw it (by rw [hItems]; exact List.mem_cons_of_mem head h2) hid
      omega
    simp only [queueListElems, hFresh, hBody, hD]
    rfl
  obtain ⟨rest, hP1, hP2⟩ := flatMap_put_perm q.queues (queueListElems M (ctxRankOf hooks rank) q)
    key (head :: tail) (head :: cb :: tail) hGet
  obtain ⟨rest2, hP3, hP4⟩ := flatMap_put_perm q.queues (queueListElems M (ctxRankOf hooks rank) q)
    key (head :: tail) tail hGet
  have hRestPerm : rest.Perm rest2 := (List.perm_append_left_iff _).mp (hP1.symm.trans hP3)
  unfold queueElems
  rw [hJobsEq1, hJobsEq2]
  have hM1 : q'.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q' e.2) =
      (put q.queues key (head :: cb :: tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) := by
    rw [flatMap_congr (fun e _ => hElemEq e.2), hQ'Queues]
  have hM2 : (setItems q key tail).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (setItems q key tail) e.2) =
      (put q.queues key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
    flatMap_congr (fun e _ => hElemEqT e.2)
  rw [hM1, hM2]
  rw [hListNew] at hP2
  simp only [List.cons_append] at hP2
  have hQPerm : ((put q.queues key (head :: cb :: tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)).Perm
      (.active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
          (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
        .callback :: (put q.queues key tail).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) :=
    (hP2.trans (List.Perm.cons _ (List.Perm.cons .callback (List.Perm.append_left _ hRestPerm)))).trans
      (List.Perm.cons _ (List.Perm.cons .callback hP4.symm))
  simpa only [List.cons_append] using List.Perm.append_right _ hQPerm

theorem queueElems_source_requeue {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q q2 : QueueData} (wf : q.WellFormed surplus) (cb : CtxBound q)
    {job : Job} {batch : SourceBatch} (hJ : job ∈ q.jobs) (hW : job.work = .source batch)
    {key : Option Nat} {list pre suf ins : List Item} {anc : Item}
    (hGet : get q.queues key = some list) (hSplit : list = pre ++ anc :: suf) (hAncId : anc.id = batch.tail)
    (hQ2Q : q2.queues = put q.queues key (pre ++ anc :: ins ++ suf))
    (hQ2J : q2.jobs = q.jobs.filter (·.id != job.id))
    (hCP : CtxPres q q2)
    (hNoCb : ∀ x ∈ ins, isSourceCompleteCb x = false)
    (hInsNd : (ins.map Item.id).Nodup)
    (hFreshIds : ∀ x ∈ ins, ∀ it ∈ q.allItems, x.id ≠ it.id)
    (hInsCtx : ∀ x ∈ ins, x.phase = .fresh ∧
      (∀ cmd, x.body = .command cmd →
        globalTierOf (contextAt q2 x.context) = globalTierOf (contextAt q job.prepared.parent.context)))
    {restFiles : List Bytes} (hLenLt : restFiles.length < batch.files.length)
    (hDepthLt : sourceJobDepth q batch < M) :
    let newTail := (ins.getLast?.map Item.id).getD batch.tail
    let job' : Job := { job with work := .source { batch with files := restFiles, tail := newTail } }
    let q3 : QueueData := { q2 with jobs := q2.jobs ++ [job'] }
    MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) q3) (queueElems M (ctxRankOf hooks rank) q) := by
  intro newTail job' q3
  have hKeyMem : (key, list) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hGet
  have hNdList : (list.map Item.id).Nodup :=
    wf.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hKeyMem).map Item.id)
  have hAncNotInSuf : batch.tail ∉ suf.map Item.id := by
    rw [hSplit, List.map_append, List.map_cons, List.nodup_append] at hNdList
    rw [← hAncId]
    exact (List.nodup_cons.mp hNdList.2.1).1
  have hOtherJobs := other_job_in_other_queue wf hJ hW hGet ⟨anc, by rw [hSplit]; simp, hAncId⟩
  have hNewTailIn : ∀ (p2 : List Item), newTail ∈ (p2 ++ [anc] ++ ins ++ suf).map Item.id := by
    intro p2
    cases hIns : ins with
    | nil =>
      have hNT : newTail = batch.tail := by simp [newTail, hIns]
      rw [hNT, ← hAncId]
      exact List.mem_map.mpr ⟨anc, by simp, rfl⟩
    | cons a as =>
      have hLast : (a :: as).getLast? = some ((a :: as).getLast (List.cons_ne_nil a as)) :=
        List.getLast?_eq_some_getLast (List.cons_ne_nil a as)
      have hNT : newTail = ((a :: as).getLast (List.cons_ne_nil a as)).id := by
        simp [newTail, hIns, hLast]
      rw [hNT]
      exact List.mem_map.mpr ⟨_, List.mem_append_left suf (List.mem_append_right _ (List.getLast_mem _)), rfl⟩
  have hNewTailNotInSuf : newTail ∉ suf.map Item.id := by
    cases hIns : ins with
    | nil =>
      have hNT : newTail = batch.tail := by simp [newTail, hIns]
      rw [hNT]; exact hAncNotInSuf
    | cons a as =>
      have hLast : (a :: as).getLast? = some ((a :: as).getLast (List.cons_ne_nil a as)) :=
        List.getLast?_eq_some_getLast (List.cons_ne_nil a as)
      have hNT : newTail = ((a :: as).getLast (List.cons_ne_nil a as)).id := by
        simp [newTail, hIns, hLast]
      rw [hNT]
      intro hm
      obtain ⟨y, hy, hyid⟩ := List.mem_map.mp hm
      exact hFreshIds _ (by rw [hIns]; exact List.getLast_mem _) y
        (List.mem_flatMap.mpr ⟨(key, list), hKeyMem, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc hy)⟩)
        hyid.symm
  have hNewTailNotInOther : ∀ e ∈ q.queues, e.1 ≠ key → newTail ∉ e.2.map Item.id := by
    intro e hE hNe hm
    obtain ⟨y, hy, hyid⟩ := List.mem_map.mp hm
    cases hIns : ins with
    | nil =>
      have hNT : newTail = batch.tail := by simp [newTail, hIns]
      rw [hNT, ← hAncId] at hyid
      exact flatMap_nodup_disjoint wf.queueKeys wf.distinct hE hKeyMem
        (fun eq => hNe (congrArg Prod.fst eq)) hy (by rw [hSplit]; simp) hyid
    | cons a as =>
      have hLast : (a :: as).getLast? = some ((a :: as).getLast (List.cons_ne_nil a as)) :=
        List.getLast?_eq_some_getLast (List.cons_ne_nil a as)
      have hNT : newTail = ((a :: as).getLast (List.cons_ne_nil a as)).id := by
        simp [newTail, hIns, hLast]
      rw [hNT] at hyid
      exact hFreshIds _ (by rw [hIns]; exact List.getLast_mem _) y
        (List.mem_flatMap.mpr ⟨e, hE, hy⟩) hyid.symm
  have hDepthPre : ∀ p1 x p2, (pre ++ [anc]) = p1 ++ x :: p2 → x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      itemDepth q3.jobs x (p2 ++ ins ++ suf) = itemDepth q.jobs x (p2 ++ suf) := by
    intro p1 x p2 hEq _ _
    unfold itemDepth
    rw [sourceCbsBehind_append, sourceCbsBehind_append, sourceCbsBehind_append,
      sourceCbsBehind_eq_zero hNoCb, Nat.add_zero]
    congr 1
    have hHitOld : batch.tail ∈ (x :: (p2 ++ suf)).map Item.id := by
      have hAncMem : anc ∈ x :: p2 := by
        have hIn : anc ∈ p1 ++ x :: p2 := by rw [← hEq]; simp
        rcases List.mem_append.mp hIn with hInP1 | hInR
        · exfalso
          have hSub : (p1 ++ x :: p2) ++ suf = list := by
            rw [← hEq, hSplit]; simp [List.append_assoc]
          have hP1NoAnc : ∀ u ∈ p1, u.id ≠ anc.id := by
            intro u hu eq
            have hIn1 : anc ∈ x :: p2 := by
              have hLast1 : (pre ++ [anc]).getLast? = some anc := by simp
              have hLast2 : (p1 ++ x :: p2).getLast? = some anc := hEq ▸ hLast1
              rw [getLast?_append_ne_nil p1 (List.cons_ne_nil x p2)] at hLast2
              exact List.mem_of_getLast? hLast2
            rw [← hSub, List.map_append, List.map_append, List.nodup_append] at hNdList
            have hN1 := List.nodup_append.mp hNdList.1
            exact hN1.2.2 u.id (List.mem_map.mpr ⟨u, hu, rfl⟩) anc.id (List.mem_map.mpr ⟨anc, hIn1, rfl⟩) eq
          exact hP1NoAnc anc hInP1 rfl
        · exact hInR
      rw [← hAncId]
      rcases List.mem_cons.mp hAncMem with rfl | hInP2
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨anc, List.mem_append_left suf hInP2, rfl⟩)
    have hHitNew : newTail ∈ (x :: (p2 ++ ins ++ suf)).map Item.id := by
      have hAncMem : anc ∈ x :: p2 := by
        have hLast1 : (pre ++ [anc]).getLast? = some anc := by simp
        have hLast2 : (p1 ++ x :: p2).getLast? = some anc := hEq ▸ hLast1
        rw [getLast?_append_ne_nil p1 (List.cons_ne_nil x p2)] at hLast2
        exact List.mem_of_getLast? hLast2
      cases hIns : ins with
      | nil =>
        have hNT : newTail = batch.tail := by simp [newTail, hIns]
        rw [hNT, ← hAncId]
        rcases List.mem_cons.mp hAncMem with rfl | hInP2
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨anc, by simp [hInP2], rfl⟩)
      | cons a as =>
        have hLast : (a :: as).getLast? = some ((a :: as).getLast (List.cons_ne_nil a as)) :=
          List.getLast?_eq_some_getLast (List.cons_ne_nil a as)
        have hNT : newTail = ((a :: as).getLast (List.cons_ne_nil a as)).id := by
          simp [newTail, hIns, hLast]
        rw [hNT]
        exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_append_left suf (List.mem_append_right p2 (List.getLast_mem _)), rfl⟩)
    have hDropOld := sourceJobsCovering_filter_drop_hit hW hHitOld wf.jobIds hJ
    have hFiltZero : ∀ ids : List Nat, (∀ u ∈ ids, (∃ it ∈ list, it.id = u) ∨ (∃ it ∈ ins, it.id = u)) →
        sourceJobsCovering (q.jobs.filter (·.id != job.id)) ids = 0 := by
      intro ids hIds
      apply sourceJobsCovering_eq_zero
      intro j2 hj2 b2 hw2 hm
      obtain ⟨hj2In, hNeB⟩ := List.mem_filter.mp hj2
      have hNe : j2.id ≠ job.id := bne_iff_ne.mp hNeB
      obtain ⟨e2, hE2, hNeK, t2, hT2, hTid2⟩ := (hOtherJobs j2 hj2In hNe).2 b2 hw2
      rcases hIds b2.tail hm with ⟨it, hit, hid⟩ | ⟨it, hit, hid⟩
      · exact flatMap_nodup_disjoint wf.queueKeys wf.distinct hKeyMem hE2
          (fun eq => hNeK (congrArg Prod.fst eq).symm) hit hT2 (hid.trans hTid2.symm)
      · exact hFreshIds it hit t2 (List.mem_flatMap.mpr ⟨e2, hE2, hT2⟩) (hid.trans hTid2.symm)
    have hInPreList : ∀ it, it ∈ x :: p2 → it ∈ list := by
      intro it hit
      have hM : it ∈ pre ++ [anc] := by rw [hEq]; exact List.mem_append_right p1 hit
      rw [hSplit]
      rcases List.mem_append.mp hM with h1 | h2
      · exact List.mem_append_left _ h1
      · simp only [List.mem_singleton] at h2; subst h2; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hZ1 : sourceJobsCovering q2.jobs ((x :: (p2 ++ ins ++ suf)).map Item.id) = 0 := by
      rw [hQ2J]
      apply hFiltZero
      intro u hu
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hu
      rcases List.mem_cons.mp hit with rfl | hRest
      · exact Or.inl ⟨it, hInPreList it (List.mem_cons_self ..), rfl⟩
      · rcases List.mem_append.mp hRest with h12 | hS
        · rcases List.mem_append.mp h12 with hP2 | hInsM
          · exact Or.inl ⟨it, hInPreList it (List.mem_cons_of_mem x hP2), rfl⟩
          · exact Or.inr ⟨it, hInsM, rfl⟩
        · exact Or.inl ⟨it, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc hS), rfl⟩
    have hZ2 : sourceJobsCovering (q.jobs.filter (·.id != job.id)) ((x :: (p2 ++ suf)).map Item.id) = 0 := by
      apply hFiltZero
      intro u hu
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hu
      left
      rcases List.mem_cons.mp hit with rfl | hRest
      · exact ⟨it, hInPreList it (List.mem_cons_self ..), rfl⟩
      · rcases List.mem_append.mp hRest with hP2 | hS
        · exact ⟨it, hInPreList it (List.mem_cons_of_mem x hP2), rfl⟩
        · exact ⟨it, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc hS), rfl⟩
    change sourceJobsCovering (q2.jobs ++ [job']) ((x :: (p2 ++ ins ++ suf)).map Item.id) = _
    rw [sourceJobsCovering_append, hZ1]
    have hOne : sourceJobsCovering [job'] ((x :: (p2 ++ ins ++ suf)).map Item.id) = 1 := by
      unfold sourceJobsCovering
      rw [List.countP_singleton]
      simp only [job', List.contains_iff_mem.mpr hHitNew, ↓reduceIte]
    omega
  have hDepthSuf : ∀ s1 x s2, suf = s1 ++ x :: s2 → x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      itemDepth q3.jobs x s2 = itemDepth q.jobs x s2 := by
    intro s1 x s2 hEq _ _
    unfold itemDepth
    congr 1
    have hSubSuf : ∀ u ∈ (x :: s2).map Item.id, u ∈ suf.map Item.id := by
      intro u hu
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hu
      exact List.mem_map.mpr ⟨it, by rw [hEq]; exact List.mem_append_right s1 hit, rfl⟩
    have hDropOld := sourceJobsCovering_filter_drop_other (j := job)
      (fun b hw hm => by rw [hW] at hw; cases hw; exact hAncNotInSuf (hSubSuf _ hm)) wf.jobIds hJ
    change sourceJobsCovering (q2.jobs ++ [job']) ((x :: s2).map Item.id) = _
    rw [sourceJobsCovering_append, hQ2J, hDropOld]
    have hZ : sourceJobsCovering [job'] ((x :: s2).map Item.id) = 0 := by
      apply sourceJobsCovering_eq_zero
      intro j hj b hw hm
      simp only [List.mem_singleton] at hj; subst hj
      cases hw
      exact hNewTailNotInSuf (hSubSuf _ hm)
    omega
  have hCtxPreSuf : ∀ x ∈ (pre ++ [anc]) ++ suf, x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      globalTierOf (contextAt q3 x.context) = globalTierOf (contextAt q x.context) ∧
      ctxRankOf hooks rank (contextAt q3 x.context) = ctxRankOf hooks rank (contextAt q x.context) := by
    intro x hx _ _
    have hInList : x ∈ list := by
      rw [hSplit]
      rcases List.mem_append.mp hx with h1 | h2
      · rcases List.mem_append.mp h1 with hP | hA
        · exact List.mem_append_left _ hP
        · simp at hA; subst hA; simp
      · exact List.mem_append_right _ (List.mem_cons_of_mem anc h2)
    have hLt := cb.items x (List.mem_flatMap.mpr ⟨(key, list), hKeyMem, hInList⟩)
    obtain ⟨hNH, hGH, hFmt⟩ := hCP.2 x.context hLt
    exact ⟨globalTierOf_congr hNH hGH, ctxRankOf_congr hNH hFmt⟩
  obtain ⟨insElems, hInsEq, hSplicePerm⟩ := queueListElems_splice_perm (M := M) (ctxRank := ctxRankOf hooks rank)
    (q1 := q) (q2 := q3) (pre ++ [anc]) ins suf hDepthPre hDepthSuf hCtxPreSuf
  have hSufDepth : sourceJobDepth q batch = sourceCbsBehind suf := by
    unfold sourceJobDepth
    rw [← hAncId, suffixAfterItem_of_mem ((wellFormedWith_none_iff q).mpr wf) hKeyMem hSplit]
  have hInsLt : ∀ e ∈ insElems, ElemLt e (jobElem M (ctxRankOf hooks rank) q job) := by
    have hAux : ∀ (xs : List Item), (∃ p, ins = p ++ xs) →
        ∀ pe, queueListElems M (ctxRankOf hooks rank) q3 (xs ++ suf) = pe ++ queueListElems M (ctxRankOf hooks rank) q3 suf →
        ∀ e ∈ pe, ElemLt e (jobElem M (ctxRankOf hooks rank) q job) := by
      intro xs
      induction xs with
      | nil =>
        intro _ pe hPe e he
        have hNil : pe = [] := by
          have := congrArg List.length hPe
          simp only [List.nil_append, List.length_append] at this
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hNil; cases he
      | cons x rest ih =>
        intro ⟨p, hInsEq⟩ pe hPe e he
        have hxIn : x ∈ ins := by rw [hInsEq]; simp
        obtain ⟨hPh, hGT⟩ := hInsCtx x hxIn
        have hNT : newTail ∈ (x :: rest).map Item.id := by
          have hNeIns : ins ≠ [] := by rw [hInsEq]; simp
          have hLast : ins.getLast? = some (ins.getLast hNeIns) := List.getLast?_eq_some_getLast hNeIns
          have hNTEq : newTail = (ins.getLast hNeIns).id := by simp [newTail, hLast]
          have hLastEq : ins.getLast hNeIns = (x :: rest).getLast (List.cons_ne_nil x rest) := by
            have h1 := getLast?_append_ne_nil p (List.cons_ne_nil x rest)
            rw [← hInsEq, hLast, List.getLast?_eq_some_getLast (List.cons_ne_nil x rest), Option.some.injEq] at h1
            exact h1
          rw [hNTEq, hLastEq]
          exact List.mem_map.mpr ⟨_, List.getLast_mem _, rfl⟩
        obtain ⟨pe', hPe'⟩ := queueListElems_split_head (M := M) (ctxRank := ctxRankOf hooks rank) (q := q3) rest suf
        have hIH := ih ⟨p ++ [x], by rw [hInsEq]; simp⟩ pe' hPe'
        simp only [List.cons_append, queueListElems, hPh, hPe'] at hPe
        cases hB : x.body with
        | callback _ =>
          simp only [hB, ← List.cons_append] at hPe
          have hPeEq : pe = .callback :: pe' := List.append_inj_left' hPe.symm rfl
          rw [hPeEq] at he
          rcases List.mem_cons.mp he with rfl | hInR
          · unfold jobElem; rw [hW]; exact elemLt_callback_active ..
          · exact hIH e hInR
        | command cmd =>
          simp only [hB, ← List.cons_append] at hPe
          have hPeEq : pe = _ :: pe' := List.append_inj_left' hPe.symm rfl
          rw [hPeEq] at he
          rcases List.mem_cons.mp he with rfl | hInR
          · unfold jobElem; rw [hW]
            have hDGe : sourceJobDepth q batch + 1 ≤ itemDepth q3.jobs x (rest ++ suf) := by
              unfold itemDepth
              rw [hSufDepth, sourceCbsBehind_append]
              have hCovGe : 1 ≤ sourceJobsCovering q3.jobs ((x :: (rest ++ suf)).map Item.id) := by
                change 1 ≤ sourceJobsCovering (q2.jobs ++ [job']) ((x :: (rest ++ suf)).map Item.id)
                rw [sourceJobsCovering_append]
                have hHitC : newTail ∈ (x :: (rest ++ suf)).map Item.id := by
                  obtain ⟨u, hu, hUid⟩ := List.mem_map.mp hNT
                  rcases List.mem_cons.mp hu with hEq | hR
                  · rw [← hUid, hEq]; exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u, List.mem_append_left suf hR, hUid⟩)
                have hOne : sourceJobsCovering [job'] ((x :: (rest ++ suf)).map Item.id) = 1 := by
                  unfold sourceJobsCovering
                  rw [List.countP_singleton]
                  simp only [job', List.contains_iff_mem.mpr hHitC, ↓reduceIte]
                omega
              omega
            have hDLt : M - itemDepth q3.jobs x (rest ++ suf) < M - sourceJobDepth q batch := by omega
            have hGTEq : globalTierOf (contextAt q3 x.context) = globalTierOf (contextAt q job.prepared.parent.context) :=
              hGT cmd hB
            rw [hGTEq]
            exact elemLt_active_depth hDLt ..
          · exact hIH e hInR
    exact hAux ins ⟨[], rfl⟩ insElems hInsEq
  have hJobLt : ElemLt (jobElem M (ctxRankOf hooks rank) q3 job') (jobElem M (ctxRankOf hooks rank) q job) := by
    have hBg := (wf.sourceJobs job hJ batch hW).1
    have hCtxLt := ctxBound_of_get_isSome cb (wf.jobContexts job hJ hBg)
    obtain ⟨hNH, hGH, _⟩ := hCP.2 job.prepared.parent.context hCtxLt
    have hGT : globalTierOf (contextAt q3 job.prepared.parent.context) =
        globalTierOf (contextAt q job.prepared.parent.context) := globalTierOf_congr hNH hGH
    have hPutNd : ((put q.queues key (pre ++ anc :: ins ++ suf)).map Prod.fst).Nodup :=
      put_keys_nodup q.queues key _ wf.queueKeys
    have hInPut : (key, pre ++ anc :: ins ++ suf) ∈ q3.queues := by
      change (key, pre ++ anc :: ins ++ suf) ∈ q2.queues
      rw [hQ2Q]
      exact (get_eq_some_iff_mem _ hPutNd key _).mp (get_put_same ..)
    have hSufNew : sourceJobDepth q3 { batch with files := restFiles, tail := newTail } = sourceJobDepth q batch := by
      rw [hSufDepth]
      unfold sourceJobDepth
      have hFindNew : q3.queues.find? (fun e => e.2.any (·.id == newTail)) = some (key, pre ++ anc :: ins ++ suf) := by
        have hNTInNew : newTail ∈ (pre ++ anc :: ins ++ suf).map Item.id := by
          have := hNewTailIn pre
          simpa [List.append_assoc] using this
        obtain ⟨nt, hNtMem, hNtId⟩ := List.mem_map.mp hNTInNew
        have hAny : (pre ++ anc :: ins ++ suf).any (·.id == newTail) = true :=
          List.any_eq_true.mpr ⟨nt, hNtMem, beq_iff_eq.mpr hNtId⟩
        cases hf : q3.queues.find? (fun e => e.2.any (·.id == newTail)) with
        | none => exact (List.find?_eq_none.mp hf (key, pre ++ anc :: ins ++ suf) hInPut hAny).elim
        | some e' =>
          have hMemE' := List.mem_of_find?_eq_some hf
          have hAnyE' := List.find?_some hf
          obtain ⟨y, hy, hyt⟩ := List.any_eq_true.mp hAnyE'
          have hytEq : y.id = newTail := beq_iff_eq.mp hyt
          change e' ∈ q2.queues at hMemE'
          rw [hQ2Q] at hMemE'
          rcases put_mem_nodup q.queues wf.queueKeys key _ e' hMemE' with rfl | ⟨hOld, hNeK⟩
          · rfl
          · exact (hNewTailNotInOther e' hOld hNeK (List.mem_map.mpr ⟨y, hy, hytEq⟩)).elim
      unfold suffixAfterItem
      rw [hFindNew]
      dsimp only
      cases hIns : ins with
      | nil =>
        have hNT : newTail = batch.tail := by simp [newTail, hIns]
        have hNoPre : ∀ u ∈ pre, u.id ≠ newTail := by
          intro u hu eq
          rw [hSplit, List.map_append, List.map_cons, List.nodup_append] at hNdList
          exact hNdList.2.2 u.id (List.mem_map.mpr ⟨u, hu, rfl⟩) anc.id (List.mem_cons_self ..) (eq.trans (hNT.trans hAncId.symm))
        have hEqL : pre ++ anc :: [] ++ suf = pre ++ anc :: suf := by simp
        rw [hEqL, dropWhile_append_hit (hAncId.trans hNT.symm) hNoPre]
        rfl
      | cons a as =>
        have hNeIns : a :: as ≠ [] := List.cons_ne_nil a as
        have hLast : (a :: as).getLast? = some ((a :: as).getLast hNeIns) := List.getLast?_eq_some_getLast hNeIns
        have hNT : newTail = ((a :: as).getLast hNeIns).id := by simp [newTail, hIns, hLast]
        let lastIt := (a :: as).getLast hNeIns
        have hDropLast : (a :: as) = (a :: as).dropLast ++ [lastIt] := (dropLast_append_getLast (a :: as) hNeIns).symm
        have hEqL : pre ++ anc :: (a :: as) ++ suf = (pre ++ [anc] ++ (a :: as).dropLast) ++ lastIt :: suf := by
          have h1 : pre ++ anc :: (a :: as) ++ suf = pre ++ anc :: ((a :: as).dropLast ++ [lastIt]) ++ suf :=
            congrArg (fun l => pre ++ anc :: l ++ suf) hDropLast
          rw [h1]; simp [List.append_assoc]
        have hInsNd' : ((a :: as).map Item.id).Nodup := hIns ▸ hInsNd
        have hNoPref : ∀ u ∈ pre ++ [anc] ++ (a :: as).dropLast, u.id ≠ newTail := by
          intro u hu eq
          rw [hNT] at eq
          rcases List.mem_append.mp hu with h12 | h3
          · have hInList : u ∈ list := by
              rw [hSplit]
              rcases List.mem_append.mp h12 with h1 | h2
              · exact List.mem_append_left _ h1
              · simp at h2; subst h2; simp
            exact hFreshIds lastIt (by rw [hIns]; exact List.getLast_mem hNeIns) u
              (List.mem_flatMap.mpr ⟨(key, list), hKeyMem, hInList⟩) eq.symm
          · rw [hDropLast, List.map_append, List.map_singleton, List.nodup_append] at hInsNd'
            exact hInsNd'.2.2 u.id (List.mem_map.mpr ⟨u, h3, rfl⟩) lastIt.id (List.mem_singleton.mpr rfl) eq
        rw [hEqL, dropWhile_append_hit hNT.symm hNoPref]
        rfl
    unfold jobElem
    rw [hW]
    dsimp only [job']
    rw [hGT, hSufNew]
    exact elemLt_active_rank hLenLt ..
  have hOtherQEq : ∀ e ∈ q.queues, e.1 ≠ key →
      queueListElems M (ctxRankOf hooks rank) q3 e.2 = queueListElems M (ctxRankOf hooks rank) q e.2 := by
    intro e hE hNe
    refine queueListElems_congr (fun p1 x p2 hEq _ _ => ?_) (fun x hx _ _ => ?_)
    · unfold itemDepth
      congr 1
      have hSubE : ∀ u ∈ (x :: p2).map Item.id, u ∈ e.2.map Item.id := by
        intro u hu
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hu
        exact List.mem_map.mpr ⟨it, by rw [hEq]; exact List.mem_append_right p1 hit, rfl⟩
      have hNotOld : ∀ b, job.work = .source b → b.tail ∉ (x :: p2).map Item.id := by
        intro b hw hm
        rw [hW] at hw; cases hw
        obtain ⟨it, hit, hid⟩ := List.mem_map.mp (hSubE _ hm)
        exact flatMap_nodup_disjoint wf.queueKeys wf.distinct hE hKeyMem
          (fun eq => hNe (congrArg Prod.fst eq)) hit (by rw [hSplit]; simp) (hid.trans hAncId.symm)
      have hDropOld := sourceJobsCovering_filter_drop_other hNotOld wf.jobIds hJ
      change sourceJobsCovering (q2.jobs ++ [job']) ((x :: p2).map Item.id) = _
      rw [sourceJobsCovering_append, hQ2J, hDropOld]
      have hZ : sourceJobsCovering [job'] ((x :: p2).map Item.id) = 0 := by
        apply sourceJobsCovering_eq_zero
        intro j hj b hw hm
        simp only [List.mem_singleton] at hj; subst hj
        cases hw
        exact hNewTailNotInOther e hE hNe (hSubE _ hm)
      omega
    · have hLt := cb.items x (List.mem_flatMap.mpr ⟨e, hE, hx⟩)
      obtain ⟨hNH, hGH, hFmt⟩ := hCP.2 x.context hLt
      exact ⟨globalTierOf_congr hNH hGH, ctxRankOf_congr hNH hFmt⟩
  have hQ3Flat : (q3.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2)).Perm
      (insElems ++ q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
    have hFreshNew : ∀ x ∈ pre ++ anc :: ins ++ suf,
        (∃ it ∈ list, it.id = x.id) ∨ ∀ it ∈ q.allItems, x.id ≠ it.id := by
      intro x hx
      rw [hSplit]
      rcases List.mem_append.mp hx with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact Or.inl ⟨x, List.mem_append_left _ h1, rfl⟩
        · rcases List.mem_cons.mp h2 with rfl | hInsM
          · exact Or.inl ⟨x, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
          · exact Or.inr (hFreshIds x hInsM)
      · exact Or.inl ⟨x, List.mem_append_right _ (List.mem_cons_of_mem anc h3), rfl⟩
    clear hFreshNew
    have hAux : ∀ (qs : List (Option Nat × List Item)),
        (∀ e ∈ qs, e ∈ q.queues) → (qs.map Prod.fst).Nodup → (key, list) ∈ qs →
        ((put qs key (pre ++ anc :: ins ++ suf)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2)).Perm
          (insElems ++ qs.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
      intro qs
      induction qs with
      | nil => intro _ _ hm; cases hm
      | cons row rest ih =>
        obtain ⟨k0, v0⟩ := row
        intro hSub hNd hm
        obtain ⟨hKFresh, hKRest⟩ := List.nodup_cons.mp hNd
        rcases List.mem_cons.mp hm with hEq | hInRest
        · cases hEq
          simp only [put, beq_self_eq_true, ↓reduceIte, List.flatMap_cons]
          have hRestEq : rest.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2) =
              rest.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
            flatMap_congr (fun e he => hOtherQEq e (hSub e (List.mem_cons_of_mem _ he)) (fun eq =>
              hKFresh (eq ▸ List.mem_map.mpr ⟨e, he, rfl⟩)))
          rw [hRestEq]
          have hL1 : pre ++ anc :: ins ++ suf = (pre ++ [anc]) ++ ins ++ suf := by simp [List.append_assoc]
          have hL2 : list = (pre ++ [anc]) ++ suf := by rw [hSplit]; simp [List.append_assoc]
          rw [hL1, hL2]
          exact (List.Perm.append_right _ hSplicePerm).trans (by simp [List.append_assoc])
        · have hNe : k0 ≠ key := fun eq => hKFresh (eq ▸ List.mem_map.mpr ⟨(key, list), hInRest, rfl⟩)
          have hB : (k0 == key) = false := beq_false_of_ne hNe
          simp only [put, hB, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
          rw [hOtherQEq (k0, v0) (hSub _ (List.mem_cons_self ..)) hNe]
          exact (List.Perm.append_left _ (ih (fun e he => hSub e (List.mem_cons_of_mem _ he)) hKRest hInRest)).trans (by
            have hSw := List.Perm.append_right (rest.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2))
              (List.perm_append_comm (l₁ := queueListElems M (ctxRankOf hooks rank) q v0) (l₂ := insElems))
            simpa only [List.append_assoc] using hSw)
    change (q2.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2)).Perm _
    rw [hQ2Q]
    exact hAux q.queues (fun _ h => h) wf.queueKeys hKeyMem
  have hOtherJobsEq : q2.jobs.map (jobElem M (ctxRankOf hooks rank) q3) =
      q2.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
    apply List.map_congr_left
    intro j2 hj2
    rw [hQ2J] at hj2
    obtain ⟨hj2In, hNeB⟩ := List.mem_filter.mp hj2
    have hNe : j2.id ≠ job.id := bne_iff_ne.mp hNeB
    have hFreshNew : ∀ x ∈ pre ++ anc :: ins ++ suf,
        (∃ it ∈ list, it.id = x.id) ∨ ∀ it ∈ q.allItems, x.id ≠ it.id := by
      intro x hx
      rw [hSplit]
      rcases List.mem_append.mp hx with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact Or.inl ⟨x, List.mem_append_left _ h1, rfl⟩
        · rcases List.mem_cons.mp h2 with rfl | hInsM
          · exact Or.inl ⟨x, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
          · exact Or.inr (hFreshIds x hInsM)
      · exact Or.inl ⟨x, List.mem_append_right _ (List.mem_cons_of_mem anc h3), rfl⟩
    cases hw2 : j2.work with
    | shell _ _ => simp [jobElem, hw2]
    | commands opt =>
      cases opt with
      | none => simp [jobElem, hw2]
      | some v =>
        cases hBg2 : j2.background with
        | true => simp [jobElem, hw2, hBg2]
        | false =>
          have hLt := ctxBound_of_get_isSome cb (wf.jobContexts j2 hj2In hBg2)
          obtain ⟨hNH, hGH, hFmt⟩ := hCP.2 j2.prepared.parent.context hLt
          obtain ⟨e2, hE2, hNeK, it2, hIt2, hTid2⟩ := (hOtherJobs j2 hj2In hNe).1 hBg2
          simp only [jobElem, hw2, hBg2, Bool.false_eq_true, ↓reduceIte]
          change ElemKey.active (globalTierOf (contextAt q2 j2.prepared.parent.context))
              (M - sourceCbsBehind (suffixAfterItem q2.queues j2.prepared.parent.id)) 1
              (ctxRankOf hooks rank (contextAt q2 j2.prepared.parent.context)) (valBlockDepth v) 0 = _
          rw [hQ2Q, suffixAfterItem_put_other_queue wf hGet hFreshNew hE2 hNeK hIt2 hTid2,
            globalTierOf_congr hNH hGH, ctxRankOf_congr hNH hFmt]
    | source b2 =>
      have hBg2 := (wf.sourceJobs j2 hj2In b2 hw2).1
      have hLt := ctxBound_of_get_isSome cb (wf.jobContexts j2 hj2In hBg2)
      obtain ⟨hNH, hGH, _⟩ := hCP.2 j2.prepared.parent.context hLt
      obtain ⟨e2, hE2, hNeK, t2, hT2, hTid2⟩ := (hOtherJobs j2 hj2In hNe).2 b2 hw2
      simp only [jobElem, hw2, sourceJobDepth]
      change ElemKey.active (globalTierOf (contextAt q2 j2.prepared.parent.context))
          (M - sourceCbsBehind (suffixAfterItem q2.queues b2.tail)) 0 b2.files.length 0 0 = _
      rw [hQ2Q, suffixAfterItem_put_other_queue wf hGet hFreshNew hE2 hNeK hT2 hTid2,
        globalTierOf_congr hNH hGH]
  have hJobsPerm := jobs_perm_remove wf.jobIds hJ
  have hXsPerm : (queueElems M (ctxRankOf hooks rank) q).Perm
      (jobElem M (ctxRankOf hooks rank) q job ::
        (q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) ++
          q2.jobs.map (jobElem M (ctxRankOf hooks rank) q))) := by
    unfold queueElems
    rw [hQ2J]
    have hMP := hJobsPerm.map (jobElem M (ctxRankOf hooks rank) q)
    simp only [List.map_cons] at hMP
    exact (List.Perm.append_left _ hMP).trans (List.perm_middle (l₁ := _) (l₂ := _) (a := _))
  have hYsPerm : (queueElems M (ctxRankOf hooks rank) q3).Perm
      ((jobElem M (ctxRankOf hooks rank) q3 job' :: insElems) ++
        (q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) ++
          q2.jobs.map (jobElem M (ctxRankOf hooks rank) q))) := by
    unfold queueElems
    change (q3.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2) ++
      (q2.jobs ++ [job']).map (jobElem M (ctxRankOf hooks rank) q3)).Perm _
    rw [List.map_append, List.map_singleton, hOtherJobsEq]
    have h1 : (q3.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2) ++
        (q2.jobs.map (jobElem M (ctxRankOf hooks rank) q) ++ [jobElem M (ctxRankOf hooks rank) q3 job'])).Perm
        (jobElem M (ctxRankOf hooks rank) q3 job' ::
          (q3.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2) ++
            q2.jobs.map (jobElem M (ctxRankOf hooks rank) q))) := by
      rw [← List.append_assoc]
      exact List.perm_append_comm (l₁ := _) (l₂ := [jobElem M (ctxRankOf hooks rank) q3 job'])
    have h2 := List.Perm.append_right (q2.jobs.map (jobElem M (ctxRankOf hooks rank) q)) hQ3Flat
    exact h1.trans (by simpa only [List.cons_append, List.append_assoc] using List.Perm.cons (jobElem M (ctxRankOf hooks rank) q3 job') h2)
  refine MSetLt.single ⟨jobElem M (ctxRankOf hooks rank) q job, jobElem M (ctxRankOf hooks rank) q3 job' :: insElems,
    _, hXsPerm, hYsPerm, fun e he => ?_⟩
  rcases List.mem_cons.mp he with rfl | hIn
  · exact hJobLt
  · exact hInsLt e hIn

theorem queueElems_source_finish {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {q q3 : QueueData} (wf : q.WellFormed surplus) (cb : CtxBound q)
    {job : Job} {batch : SourceBatch} (hJ : job ∈ q.jobs) (hW : job.work = .source batch)
    {key : Option Nat} {list pre suf ins : List Item} {anc cbItem : Item}
    (hGet : get q.queues key = some list) (hSplit : list = pre ++ anc :: suf) (hAncId : anc.id = batch.tail)
    (hQ3Q : q3.queues = put q.queues key (pre ++ anc :: ins ++ [cbItem] ++ suf))
    (hQ3J : q3.jobs = q.jobs.filter (·.id != job.id))
    (hCP : CtxPres q q3)
    (hNoCb : ∀ x ∈ ins, isSourceCompleteCb x = false)
    (hCbItem : isSourceCompleteCb cbItem = true ∧ cbItem.phase = .fresh ∧ ∃ cbBody, cbItem.body = .callback cbBody)
    (hFreshIds : ∀ x ∈ ins ++ [cbItem], ∀ it ∈ q.allItems, x.id ≠ it.id)
    (hInsCtx : ∀ x ∈ ins, x.phase = .fresh ∧
      (∀ cmd, x.body = .command cmd →
        globalTierOf (contextAt q3 x.context) = globalTierOf (contextAt q job.prepared.parent.context)))
    (hDepthLt : sourceJobDepth q batch < M) :
    MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) (changePhase q3 job.prepared.parent.id .continued))
      (queueElems M (ctxRankOf hooks rank) q) := by
  have hKeyMem : (key, list) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hGet
  have hNdList : (list.map Item.id).Nodup :=
    wf.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hKeyMem).map Item.id)
  have hAncNotInSuf : batch.tail ∉ suf.map Item.id := by
    rw [hSplit, List.map_append, List.map_cons, List.nodup_append] at hNdList
    rw [← hAncId]
    exact (List.nodup_cons.mp hNdList.2.1).1
  have hOtherJobs := other_job_in_other_queue wf hJ hW hGet ⟨anc, by rw [hSplit]; simp, hAncId⟩
  have hFiltZero : ∀ ids : List Nat, (∀ u ∈ ids, (∃ it ∈ list, it.id = u) ∨ (∃ it ∈ ins ++ [cbItem], it.id = u)) →
      sourceJobsCovering (q.jobs.filter (·.id != job.id)) ids = 0 := by
    intro ids hIds
    apply sourceJobsCovering_eq_zero
    intro j2 hj2 b2 hw2 hm
    obtain ⟨hj2In, hNeB⟩ := List.mem_filter.mp hj2
    have hNe : j2.id ≠ job.id := bne_iff_ne.mp hNeB
    obtain ⟨e2, hE2, hNeK, t2, hT2, hTid2⟩ := (hOtherJobs j2 hj2In hNe).2 b2 hw2
    rcases hIds b2.tail hm with ⟨it, hit, hid⟩ | ⟨it, hit, hid⟩
    · exact flatMap_nodup_disjoint wf.queueKeys wf.distinct hKeyMem hE2
        (fun eq => hNeK (congrArg Prod.fst eq).symm) hit hT2 (hid.trans hTid2.symm)
    · exact hFreshIds it hit t2 (List.mem_flatMap.mpr ⟨e2, hE2, hT2⟩) (hid.trans hTid2.symm)
  have hDepthPre : ∀ p1 x p2, (pre ++ [anc]) = p1 ++ x :: p2 → x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      itemDepth q3.jobs x (p2 ++ (ins ++ [cbItem]) ++ suf) = itemDepth q.jobs x (p2 ++ suf) := by
    intro p1 x p2 hEq _ _
    unfold itemDepth
    have hCbCount : sourceCbsBehind (ins ++ [cbItem]) = 1 := by
      rw [sourceCbsBehind_append, sourceCbsBehind_eq_zero hNoCb, Nat.zero_add]
      unfold sourceCbsBehind; simp [hCbItem.1]
    rw [sourceCbsBehind_append, sourceCbsBehind_append, hCbCount, sourceCbsBehind_append]
    have hAncMem : anc ∈ x :: p2 := by
      have hLast1 : (pre ++ [anc]).getLast? = some anc := by simp
      have hLast2 : (p1 ++ x :: p2).getLast? = some anc := hEq ▸ hLast1
      rw [getLast?_append_ne_nil p1 (List.cons_ne_nil x p2)] at hLast2
      exact List.mem_of_getLast? hLast2
    have hHitOld : batch.tail ∈ (x :: (p2 ++ suf)).map Item.id := by
      rw [← hAncId]
      rcases List.mem_cons.mp hAncMem with rfl | hInP2
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨anc, List.mem_append_left suf hInP2, rfl⟩)
    have hDropOld := sourceJobsCovering_filter_drop_hit hW hHitOld wf.jobIds hJ
    have hInPreList : ∀ it, it ∈ x :: p2 → it ∈ list := by
      intro it hit
      have hM : it ∈ pre ++ [anc] := by rw [hEq]; exact List.mem_append_right p1 hit
      rw [hSplit]
      rcases List.mem_append.mp hM with h1 | h2
      · exact List.mem_append_left _ h1
      · simp only [List.mem_singleton] at h2; subst h2; exact List.mem_append_right _ (List.mem_cons_self ..)
    have hZ1 : sourceJobsCovering q3.jobs ((x :: (p2 ++ (ins ++ [cbItem]) ++ suf)).map Item.id) = 0 := by
      rw [hQ3J]; apply hFiltZero
      intro u hu
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hu
      rcases List.mem_cons.mp hit with rfl | hRest
      · exact Or.inl ⟨it, hInPreList it (List.mem_cons_self ..), rfl⟩
      · rcases List.mem_append.mp hRest with h12 | hS
        · rcases List.mem_append.mp h12 with hP2 | hInsM
          · exact Or.inl ⟨it, hInPreList it (List.mem_cons_of_mem x hP2), rfl⟩
          · exact Or.inr ⟨it, hInsM, rfl⟩
        · exact Or.inl ⟨it, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc hS), rfl⟩
    have hZ2 : sourceJobsCovering (q.jobs.filter (·.id != job.id)) ((x :: (p2 ++ suf)).map Item.id) = 0 := by
      apply hFiltZero
      intro u hu
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hu
      left
      rcases List.mem_cons.mp hit with rfl | hRest
      · exact ⟨it, hInPreList it (List.mem_cons_self ..), rfl⟩
      · rcases List.mem_append.mp hRest with hP2 | hS
        · exact ⟨it, hInPreList it (List.mem_cons_of_mem x hP2), rfl⟩
        · exact ⟨it, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc hS), rfl⟩
    omega
  have hDepthSuf : ∀ s1 x s2, suf = s1 ++ x :: s2 → x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      itemDepth q3.jobs x s2 = itemDepth q.jobs x s2 := by
    intro s1 x s2 hEq _ _
    unfold itemDepth
    congr 1
    have hSubSuf : ∀ u ∈ (x :: s2).map Item.id, u ∈ suf.map Item.id := by
      intro u hu
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hu
      exact List.mem_map.mpr ⟨it, by rw [hEq]; exact List.mem_append_right s1 hit, rfl⟩
    rw [hQ3J]
    exact sourceJobsCovering_filter_drop_other (j := job)
      (fun b hw hm => by rw [hW] at hw; cases hw; exact hAncNotInSuf (hSubSuf _ hm)) wf.jobIds hJ
  have hCtxPreSuf : ∀ x ∈ (pre ++ [anc]) ++ suf, x.phase = .fresh → (∃ cmd, x.body = .command cmd) →
      globalTierOf (contextAt q3 x.context) = globalTierOf (contextAt q x.context) ∧
      ctxRankOf hooks rank (contextAt q3 x.context) = ctxRankOf hooks rank (contextAt q x.context) := by
    intro x hx _ _
    have hInList : x ∈ list := by
      rw [hSplit]
      rcases List.mem_append.mp hx with h1 | h2
      · rcases List.mem_append.mp h1 with hP | hA
        · exact List.mem_append_left _ hP
        · simp at hA; subst hA; simp
      · exact List.mem_append_right _ (List.mem_cons_of_mem anc h2)
    have hLt := cb.items x (List.mem_flatMap.mpr ⟨(key, list), hKeyMem, hInList⟩)
    obtain ⟨hNH, hGH, hFmt⟩ := hCP.2 x.context hLt
    exact ⟨globalTierOf_congr hNH hGH, ctxRankOf_congr hNH hFmt⟩
  obtain ⟨insElems, hInsEq, hSplicePerm⟩ := queueListElems_splice_perm (M := M) (ctxRank := ctxRankOf hooks rank)
    (q1 := q) (q2 := q3) (pre ++ [anc]) (ins ++ [cbItem]) suf hDepthPre hDepthSuf hCtxPreSuf
  have hSufDepth : sourceJobDepth q batch = sourceCbsBehind suf := by
    unfold sourceJobDepth
    rw [← hAncId, suffixAfterItem_of_mem ((wellFormedWith_none_iff q).mpr wf) hKeyMem hSplit]
  have hInsLt : ∀ e ∈ insElems, ElemLt e (jobElem M (ctxRankOf hooks rank) q job) := by
    have hAux : ∀ (xs : List Item), (∀ u ∈ xs, u ∈ ins) →
        ∀ pe, queueListElems M (ctxRankOf hooks rank) q3 ((xs ++ [cbItem]) ++ suf) =
          pe ++ queueListElems M (ctxRankOf hooks rank) q3 suf →
        ∀ e ∈ pe, ElemLt e (jobElem M (ctxRankOf hooks rank) q job) := by
      intro xs
      induction xs with
      | nil =>
        intro _ pe hPe e he
        obtain ⟨cbB, hCbB⟩ := hCbItem.2.2
        simp only [List.nil_append, List.singleton_append, queueListElems, hCbItem.2.1, hCbB] at hPe
        have hPeEq : pe = [.callback] := List.append_inj_left' hPe.symm rfl
        rw [hPeEq, List.mem_singleton] at he; subst he
        unfold jobElem; rw [hW]; exact elemLt_callback_active ..
      | cons x rest ih =>
        intro hSub pe hPe e he
        obtain ⟨hPh, hGT⟩ := hInsCtx x (hSub x (List.mem_cons_self ..))
        obtain ⟨pe', hPe'⟩ := queueListElems_split_head (M := M) (ctxRank := ctxRankOf hooks rank) (q := q3) (rest ++ [cbItem]) suf
        have hIH := ih (fun u hu => hSub u (List.mem_cons_of_mem x hu)) pe' hPe'
        simp only [List.cons_append, queueListElems, hPh] at hPe
        rw [hPe'] at hPe
        cases hB : x.body with
        | callback _ =>
          simp only [hB, ← List.cons_append] at hPe
          have hPeEq : pe = .callback :: pe' := List.append_inj_left' hPe.symm rfl
          rw [hPeEq] at he
          rcases List.mem_cons.mp he with rfl | hInR
          · unfold jobElem; rw [hW]; exact elemLt_callback_active ..
          · exact hIH e hInR
        | command cmd =>
          simp only [hB, ← List.cons_append] at hPe
          have hPeEq : pe = _ :: pe' := List.append_inj_left' hPe.symm rfl
          rw [hPeEq] at he
          rcases List.mem_cons.mp he with rfl | hInR
          · unfold jobElem; rw [hW]
            have hDGe : sourceJobDepth q batch + 1 ≤ itemDepth q3.jobs x ((rest ++ [cbItem]) ++ suf) := by
              unfold itemDepth
              rw [hSufDepth, sourceCbsBehind_append, sourceCbsBehind_append]
              have hCb1 : sourceCbsBehind [cbItem] = 1 := by
                unfold sourceCbsBehind; simp [hCbItem.1]
              omega
            have hDLt : M - itemDepth q3.jobs x ((rest ++ [cbItem]) ++ suf) < M - sourceJobDepth q batch := by omega
            have hGTEq := hGT cmd hB
            rw [hGTEq]
            exact elemLt_active_depth hDLt ..
          · exact hIH e hInR
    exact hAux ins (fun _ h => h) insElems hInsEq
  have hOtherQEq : ∀ e ∈ q.queues, e.1 ≠ key →
      queueListElems M (ctxRankOf hooks rank) q3 e.2 = queueListElems M (ctxRankOf hooks rank) q e.2 := by
    intro e hE hNe
    refine queueListElems_congr (fun p1 x p2 hEq _ _ => ?_) (fun x hx _ _ => ?_)
    · unfold itemDepth
      congr 1
      have hSubE : ∀ u ∈ (x :: p2).map Item.id, u ∈ e.2.map Item.id := by
        intro u hu
        obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hu
        exact List.mem_map.mpr ⟨it, by rw [hEq]; exact List.mem_append_right p1 hit, rfl⟩
      rw [hQ3J]
      exact sourceJobsCovering_filter_drop_other (j := job) (fun b hw hm => by
        rw [hW] at hw; cases hw
        obtain ⟨it, hit, hid⟩ := List.mem_map.mp (hSubE _ hm)
        exact flatMap_nodup_disjoint wf.queueKeys wf.distinct hE hKeyMem
          (fun eq => hNe (congrArg Prod.fst eq)) hit (by rw [hSplit]; simp) (hid.trans hAncId.symm)) wf.jobIds hJ
    · have hLt := cb.items x (List.mem_flatMap.mpr ⟨e, hE, hx⟩)
      obtain ⟨hNH, hGH, hFmt⟩ := hCP.2 x.context hLt
      exact ⟨globalTierOf_congr hNH hGH, ctxRankOf_congr hNH hFmt⟩
  have hQ3Flat : (q3.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2)).Perm
      (insElems ++ q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
    have hAux : ∀ (qs : List (Option Nat × List Item)),
        (∀ e ∈ qs, e ∈ q.queues) → (qs.map Prod.fst).Nodup → (key, list) ∈ qs →
        ((put qs key (pre ++ anc :: ins ++ [cbItem] ++ suf)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2)).Perm
          (insElems ++ qs.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)) := by
      intro qs
      induction qs with
      | nil => intro _ _ hm; cases hm
      | cons row rest ih =>
        obtain ⟨k0, v0⟩ := row
        intro hSub hNd hm
        obtain ⟨hKFresh, hKRest⟩ := List.nodup_cons.mp hNd
        rcases List.mem_cons.mp hm with hEq | hInRest
        · cases hEq
          simp only [put, beq_self_eq_true, ↓reduceIte, List.flatMap_cons]
          have hRestEq : rest.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q3 e.2) =
              rest.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) :=
            flatMap_congr (fun e he => hOtherQEq e (hSub e (List.mem_cons_of_mem _ he)) (fun eq =>
              hKFresh (eq ▸ List.mem_map.mpr ⟨e, he, rfl⟩)))
          rw [hRestEq]
          have hL1 : pre ++ anc :: ins ++ [cbItem] ++ suf = (pre ++ [anc]) ++ (ins ++ [cbItem]) ++ suf := by simp [List.append_assoc]
          have hL2 : list = (pre ++ [anc]) ++ suf := by rw [hSplit]; simp [List.append_assoc]
          rw [hL1, hL2]
          exact (List.Perm.append_right _ hSplicePerm).trans (by simp [List.append_assoc])
        · have hNe : k0 ≠ key := fun eq => hKFresh (eq ▸ List.mem_map.mpr ⟨(key, list), hInRest, rfl⟩)
          have hB : (k0 == key) = false := beq_false_of_ne hNe
          simp only [put, hB, Bool.false_eq_true, ↓reduceIte, List.flatMap_cons]
          rw [hOtherQEq (k0, v0) (hSub _ (List.mem_cons_self ..)) hNe]
          exact (List.Perm.append_left _ (ih (fun e he => hSub e (List.mem_cons_of_mem _ he)) hKRest hInRest)).trans (by
            have hSw := List.Perm.append_right (rest.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2))
              (List.perm_append_comm (l₁ := queueListElems M (ctxRankOf hooks rank) q v0) (l₂ := insElems))
            simpa only [List.append_assoc] using hSw)
    rw [hQ3Q]
    exact hAux q.queues (fun _ h => h) wf.queueKeys hKeyMem
  have hOtherJobsEq : q3.jobs.map (jobElem M (ctxRankOf hooks rank) q3) =
      q3.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
    apply List.map_congr_left
    intro j2 hj2
    rw [hQ3J] at hj2
    obtain ⟨hj2In, hNeB⟩ := List.mem_filter.mp hj2
    have hNe : j2.id ≠ job.id := bne_iff_ne.mp hNeB
    have hFreshNew : ∀ x ∈ pre ++ anc :: ins ++ [cbItem] ++ suf,
        (∃ it ∈ list, it.id = x.id) ∨ ∀ it ∈ q.allItems, x.id ≠ it.id := by
      intro x hx
      rw [hSplit]
      rcases List.mem_append.mp hx with h123 | h4
      · rcases List.mem_append.mp h123 with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact Or.inl ⟨x, List.mem_append_left _ h1, rfl⟩
          · rcases List.mem_cons.mp h2 with rfl | hInsM
            · exact Or.inl ⟨x, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
            · exact Or.inr (hFreshIds x (List.mem_append_left [cbItem] hInsM))
        · exact Or.inr (hFreshIds x (List.mem_append_right ins h3))
      · exact Or.inl ⟨x, List.mem_append_right _ (List.mem_cons_of_mem anc h4), rfl⟩
    cases hw2 : j2.work with
    | shell _ _ => simp [jobElem, hw2]
    | commands opt =>
      cases opt with
      | none => simp [jobElem, hw2]
      | some v =>
        cases hBg2 : j2.background with
        | true => simp [jobElem, hw2, hBg2]
        | false =>
          have hLt := ctxBound_of_get_isSome cb (wf.jobContexts j2 hj2In hBg2)
          obtain ⟨hNH, hGH, hFmt⟩ := hCP.2 j2.prepared.parent.context hLt
          obtain ⟨e2, hE2, hNeK, it2, hIt2, hTid2⟩ := (hOtherJobs j2 hj2In hNe).1 hBg2
          simp only [jobElem, hw2, hBg2, Bool.false_eq_true, ↓reduceIte]
          rw [hQ3Q, suffixAfterItem_put_other_queue wf hGet hFreshNew hE2 hNeK hIt2 hTid2,
            globalTierOf_congr hNH hGH, ctxRankOf_congr hNH hFmt]
    | source b2 =>
      have hBg2 := (wf.sourceJobs j2 hj2In b2 hw2).1
      have hLt := ctxBound_of_get_isSome cb (wf.jobContexts j2 hj2In hBg2)
      obtain ⟨hNH, hGH, _⟩ := hCP.2 j2.prepared.parent.context hLt
      obtain ⟨e2, hE2, hNeK, t2, hT2, hTid2⟩ := (hOtherJobs j2 hj2In hNe).2 b2 hw2
      simp only [jobElem, hw2, sourceJobDepth]
      rw [hQ3Q, suffixAfterItem_put_other_queue wf hGet hFreshNew hE2 hNeK hT2 hTid2,
        globalTierOf_congr hNH hGH]
  have hParNotFresh : ∀ it ∈ q3.allItems, it.id = job.prepared.parent.id → it.phase ≠ .fresh := by
    intro it hit hid
    have hBg := (wf.sourceJobs job hJ batch hW).1
    obtain ⟨w, hAtW, hPhW⟩ := wf.foreground job hJ hBg
    rw [itemAt_allItems] at hAtW
    have hWMem := List.mem_of_find?_eq_some hAtW
    have hWPred := List.find?_some hAtW
    have hWId : w.id = job.prepared.parent.id := beq_iff_eq.mp hWPred
    unfold QueueData.allItems at hit
    rw [hQ3Q] at hit
    obtain ⟨e, hE, hItE⟩ := List.mem_flatMap.mp hit
    rcases put_mem_nodup q.queues wf.queueKeys key _ e hE with rfl | ⟨hOld, _⟩
    · have hInOld : it ∈ q.allItems := by
        rcases List.mem_append.mp hItE with h123 | h4
        · rcases List.mem_append.mp h123 with h12 | h3
          · rcases List.mem_append.mp h12 with h1 | h2
            · exact List.mem_flatMap.mpr ⟨(key, list), hKeyMem, by rw [hSplit]; exact List.mem_append_left _ h1⟩
            · rcases List.mem_cons.mp h2 with rfl | hInsM
              · exact List.mem_flatMap.mpr ⟨(key, list), hKeyMem, by rw [hSplit]; simp⟩
              · exact (hFreshIds it (List.mem_append_left [cbItem] hInsM) w hWMem (hid.trans hWId.symm)).elim
          · exact (hFreshIds it (List.mem_append_right ins h3) w hWMem (hid.trans hWId.symm)).elim
        · exact List.mem_flatMap.mpr ⟨(key, list), hKeyMem, by rw [hSplit]; exact List.mem_append_right _ (List.mem_cons_of_mem anc h4)⟩
      have hSame : it = w := by
        have h1 := hid ▸ itemAt_eq_some_of_mem q wf.distinct hInOld
        have h2 := hWId ▸ itemAt_eq_some_of_mem q wf.distinct hWMem
        rw [h1, Option.some.injEq] at h2; exact h2
      rw [hSame, hPhW]; decide
    · have hInOld : it ∈ q.allItems := List.mem_flatMap.mpr ⟨e, hOld, hItE⟩
      have hSame : it = w := by
        have h1 := hid ▸ itemAt_eq_some_of_mem q wf.distinct hInOld
        have h2 := hWId ▸ itemAt_eq_some_of_mem q wf.distinct hWMem
        rw [h1, Option.some.injEq] at h2; exact h2
      rw [hSame, hPhW]; decide
  obtain ⟨cRep, hCRep, hCPerm⟩ := queueElems_changePhase_to_continued (M := M) (hooks := hooks) (rank := rank)
    job.prepared.parent.id hParNotFresh
  have hJobsPerm := jobs_perm_remove wf.jobIds hJ
  have hXsPerm : (queueElems M (ctxRankOf hooks rank) q).Perm
      (jobElem M (ctxRankOf hooks rank) q job ::
        (q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) ++
          q3.jobs.map (jobElem M (ctxRankOf hooks rank) q))) := by
    unfold queueElems
    rw [hQ3J]
    have hMP := hJobsPerm.map (jobElem M (ctxRankOf hooks rank) q)
    simp only [List.map_cons] at hMP
    exact (List.Perm.append_left _ hMP).trans (List.perm_middle (l₁ := _) (l₂ := _) (a := _))
  have hQ3Perm : (queueElems M (ctxRankOf hooks rank) q3).Perm
      (insElems ++ (q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) ++
        q3.jobs.map (jobElem M (ctxRankOf hooks rank) q))) := by
    unfold queueElems
    rw [hOtherJobsEq]
    simpa only [List.append_assoc] using List.Perm.append_right _ hQ3Flat
  have hYsPerm : (queueElems M (ctxRankOf hooks rank) (changePhase q3 job.prepared.parent.id .continued)).Perm
      ((cRep ++ insElems) ++ (q.queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) ++
        q3.jobs.map (jobElem M (ctxRankOf hooks rank) q))) :=
    hCPerm.trans (by simpa only [List.append_assoc] using List.Perm.append_left cRep hQ3Perm)
  refine MSetLt.single ⟨jobElem M (ctxRankOf hooks rank) q job, cRep ++ insElems, _, hXsPerm, hYsPerm, fun e he => ?_⟩
  rcases List.mem_append.mp he with hC | hI
  · rw [hCRep e hC]; unfold jobElem; rw [hW]; exact elemLt_cont_active ..
  · exact hInsLt e hI

end Tmuxspec.Server.Queue
