import Tmuxspec.Server.HooksTermJob

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem sourceMatches_ok_of_total {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} (inp : TermInputs StateOk p tree hooks calls)
    (st : State) (client : Option Nat) (path : Bytes) :
    ∃ files, sourceMatches p st client path = .ok files := by
  unfold sourceMatches
  dsimp only
  split
  · exact ⟨[path], rfl⟩
  · split
    · simp only [Bind.bind, Except.bind, inp.sourceTreeEq]
      exact sourceTree_glob_ok_of_total inp.treeGlobTotal [47] path
    · cases hCwd : p.cwd st client with
      | none =>
        have hS := inp.cwdTotal st client
        rw [hCwd] at hS
        cases hS
      | some cwd =>
        simp only [Bind.bind, Except.bind, inp.sourceTreeEq]
        exact sourceTree_glob_ok_of_total inp.treeGlobTotal cwd path

theorem sourcePath_ok_of_total {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} (inp : TermInputs StateOk p tree hooks calls)
    (st : State) (q : QueueData) (prep : Prepared) (raw : Bytes) :
    ∃ res, sourcePath p st q prep raw = .ok res := by
  unfold sourcePath
  split
  · obtain ⟨path, hExp⟩ := expand_ok_of_total inp.expandTotal st q prep raw []
    simp only [Bind.bind, Except.bind, hExp]
    obtain ⟨files, hM⟩ := sourceMatches_ok_of_total inp st prep.client path
    simp only [hM, Pure.pure, Except.pure]
    exact ⟨_, rfl⟩
  · simp only [Bind.bind, Except.bind]
    obtain ⟨files, hM⟩ := sourceMatches_ok_of_total inp st prep.client raw
    simp only [hM, Pure.pure, Except.pure]
    exact ⟨_, rfl⟩

theorem mapM_ok_of_total {α β ε : Type} (f : α → Except ε β) :
    ∀ (xs : List α), (∀ x ∈ xs, ∃ y, f x = .ok y) → ∃ ys, xs.mapM f = .ok ys := by
  intro xs
  induction xs with
  | nil => intro _; exact ⟨[], rfl⟩
  | cons x rest ih =>
    intro hAll
    obtain ⟨y, hy⟩ := hAll x (List.mem_cons_self ..)
    obtain ⟨ys, hys⟩ := ih (fun a ha => hAll a (List.mem_cons_of_mem x ha))
    rw [List.mapM_cons]
    simp only [Bind.bind, Except.bind, hy, hys, Pure.pure, Except.pure]
    exact ⟨y :: ys, rfl⟩

theorem prepare_capture (p : Params) (st : State) (q : QueueData) (item : Item) (cmd : Command)
    (md : Metadata) (q1 : QueueData) (prep : Prepared) (inv : Invocation) (failed : Bool)
    (ran : prepare p st q item cmd md = .ok (q1, prep, inv, failed)) :
    q1.capture = q.capture := by
  unfold prepare at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    rw [← ran.1]
    exact error_capture st q _ _ _
  · cases hT1 : targetFor p (toFind p.given st) (invocationFor p st q item)
        (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client, (invocationFor p st q item).current⟩ (md.targetClient.bind cmd.flag))
        cmd md.source with
    | error _ => simp [hT1, Bind.bind, Except.bind] at ran
    | ok res1 =>
      obtain ⟨_, msg1, fail1⟩ := res1
      simp only [hT1, Bind.bind, Except.bind] at ran
      have hCap1 : (msg1.elim q (error st q (invocationFor p st q item).client (some cmd))).capture = q.capture := by
        cases msg1 with
        | none => rfl
        | some m => exact error_capture st q _ _ m
      split at ran
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
        rw [← ran.1]; exact hCap1
      · cases hT2 : targetFor p (toFind p.given st) (invocationFor p st q item)
            (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client, (invocationFor p st q item).current⟩ (md.targetClient.bind cmd.flag))
            cmd md.target with
        | error _ => simp [hT2] at ran
        | ok res2 =>
          obtain ⟨_, msg2, fail2⟩ := res2
          simp only [hT2, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
          rw [← ran.1]
          cases msg2 with
          | none => exact hCap1
          | some m => exact (error_capture st _ _ _ m).trans hCap1

theorem prepare_client_lt {p : Params} {st : State} {q q1 : QueueData} {item : Item} {cmd : Command}
    {md : Metadata} {prep : Prepared} {inv : Invocation} {failed : Bool} {maxClients : Nat}
    (hLive : ∀ cid, item.client = some cid → (clientAt st (some cid)).isSome = true)
    (hLe : st.clients.length ≤ maxClients)
    (ran : prepare p st q item cmd md = .ok (q1, prep, inv, failed)) :
    ∀ cid, prep.client = some cid → cid < maxClients := by
  have hClientEq : prep.client = (invocationFor p st q item).client := by
    unfold prepare at ran
    dsimp only at ran
    split at ran
    · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      rw [← ran.2.1]
    · cases hT1 : targetFor p (toFind p.given st) (invocationFor p st q item)
          (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client, (invocationFor p st q item).current⟩ (md.targetClient.bind cmd.flag))
          cmd md.source with
      | error _ => simp [hT1, Bind.bind, Except.bind] at ran
      | ok res1 =>
        obtain ⟨_, msg1, fail1⟩ := res1
        simp only [hT1, Bind.bind, Except.bind] at ran
        split at ran
        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
          rw [← ran.2.1]
        · cases hT2 : targetFor p (toFind p.given st) (invocationFor p st q item)
              (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client, (invocationFor p st q item).current⟩ (md.targetClient.bind cmd.flag))
              cmd md.target with
          | error _ => simp [hT2] at ran
          | ok res2 =>
            obtain ⟨_, msg2, fail2⟩ := res2
            simp only [hT2, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
            rw [← ran.2.1]
  intro cid hCid
  rw [hClientEq] at hCid
  unfold invocationFor at hCid
  dsimp only at hCid
  have hItemLt : ∀ c, item.client = some c → c < maxClients := by
    intro c hc
    have hS := hLive c hc
    unfold clientAt at hS
    cases hGet : st.clients[c]? with
    | none => simp [hGet] at hS
    | some _ => exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hGet).1 hLe
  split at hCid
  · exact hItemLt cid hCid
  · cases hIC : item.client with
    | some c =>
      simp only [hIC, Option.orElse_some, Option.some.injEq] at hCid
      subst hCid
      exact hItemLt c hIC
    | none =>
      simp only [hIC, Option.orElse_none] at hCid
      have hLt := term_currentClient_lt (toFind p.given st) _ cid hCid
      simp only [toFind, List.length_map] at hLt
      exact Nat.lt_of_lt_of_le hLt hLe

theorem wellFormed_to_pending {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat}
    {head : Item} {tail : List Item} {cmd : Command}
    (hItems : items q key = head :: tail) (hBody : head.body = .command cmd) :
    q.WellFormedWith (some head.id) surplus := by
  have hGet : get q.queues key = some (head :: tail) := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
  have hMem : (key, head :: tail) ∈ q.queues :=
    (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
  refine ⟨wf.distinct, wf.contexts,
    fun name ch hg id hid => let ⟨x, hx, hW⟩ := wf.waiters name ch hg id hid; ⟨x, hx, Or.inl hW⟩,
    fun j hj hbg => let ⟨x, hx, hW⟩ := wf.foreground j hj hbg; ⟨x, hx, Or.inl hW⟩,
    wf.sourceDepth,
    fun w hw => let ⟨x, hx, hW⟩ := wf.events w hw; ⟨x, hx, Or.inl hW⟩,
    wf.queueKeys, wf.channelKeys, wf.idBound, wf.jobIds, wf.jobBound, wf.jobContexts,
    wf.tailFresh, wf.nonFreshCommand, wf.uniqueWaits, wf.sourceJobs, ?_⟩
  intro pid hp
  cases hp
  exact ⟨(key, head :: tail), hMem, head, rfl, rfl, cmd, hBody⟩

theorem changePhase_items_other {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    {key k : Option Nat} {head : Item} {tail : List Item} (ph : Phase)
    (hItems : items q key = head :: tail) (hNe : k ≠ key) :
    items (changePhase q head.id ph) k = items q k := by
  have hGet : get q.queues key = some (head :: tail) := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
  have hKeyMem : (key, head :: tail) ∈ q.queues :=
    (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
  unfold items changePhase
  have hGetMap : ∀ (qs : List (Option Nat × List Item)),
      get (qs.map fun (k0, xs) => (k0, xs.map fun it => if it.id == head.id then { it with phase := ph } else it)) k =
      (get qs k).map (List.map fun it => if it.id == head.id then { it with phase := ph } else it) := by
    intro qs
    induction qs with
    | nil => rfl
    | cons r rs ih =>
      obtain ⟨k0, xs⟩ := r
      simp only [List.map_cons, get]
      by_cases hEq : (k0 == k) = true
      · simp [hEq]
      · have hF : (k0 == k) = false := by cases h : (k0 == k) <;> simp_all
        simp only [List.find?_cons, hF]
        exact ih
  rw [hGetMap]
  cases hGk : get q.queues k with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, Option.getD_some]
    have hKMem : (k, xs) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys k xs).mp hGk
    apply list_map_id_of_mem
    intro it hit
    have hNeId : it.id ≠ head.id :=
      flatMap_nodup_disjoint wf.queueKeys wf.distinct hKMem hKeyMem
        (fun eq => hNe (congrArg Prod.fst eq)) hit (List.mem_cons_self ..)
    simp [beq_false_of_ne hNeId]

theorem finish_wait_other_queues {p : Params} {st : State} {q out : QueueData}
    {key : Option Nat} {prep : Prepared} {md : Metadata} {head : Item} {tail : List Item}
    (wf : q.WellFormedWith (some prep.parent.id) surplus)
    (hParent : prep.parent = head) (hItems : items q key = head :: tail)
    (hNoAfter : md.afterHook = false)
    (ran : finish p st q key prep md .wait = .ok out) :
    ∀ k, k ≠ key → items out k = items q k := by
  unfold finish at ran
  subst hParent
  have hApp : applyHooks p st q prep md .wait = .ok q := by
    unfold applyHooks
    simp [hNoAfter]
  simp only [hApp, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran
  subst ran
  intro k hNe
  let guarded := guard p st q prep.parent.client (if Disposition.wait == .error then "error" else "end")
    (contextAt q prep.parent.context).control
  have hG : StructSame q guarded := guard_structSame p st q _ _ _
  have hWfG : guarded.WellFormedWith (some prep.parent.id) surplus := wf.of_structSame hG
  have hItemsG : items guarded key = prep.parent :: tail := by rw [items, hG.queues]; exact hItems
  have hEq := changePhase_items_other hWfG .waiting hItemsG hNe
  exact hEq.trans (by unfold items; rw [hG.queues])

theorem finish_nonWait_no_item {p : Params} {st : State} {q out : QueueData}
    {key : Option Nat} {prep : Prepared} {md : Metadata} {result : Disposition}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (_hParent : prep.parent = head) (hItems : items q key = head :: tail)
    (hFresh : head.phase = .fresh) (_hBody : head.body = .command cmd)
    (hNotW : result ≠ .wait)
    (ran : finish p st q key prep md result = .ok out) :
    (itemAt out head.id).any (·.phase == .waiting) = false := by
  have hNotWB : (result == .wait) = false := by cases result <;> simp_all
  have hWf0 : q.WellFormedWith (if result == .wait then some prep.parent.id else none) surplus := by
    simpa [hNotWB] using (wellFormedWith_none_iff q).mpr wf
  unfold finish at ran
  cases hApp : applyHooks p st q prep md result with
  | error _ => simp [hApp, Bind.bind, Except.bind] at ran
  | ok data =>
    simp only [hApp, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran
    obtain ⟨hWfA, _, hEntA⟩ := applyHooks_wf hWf0 p st prep md result data hApp
    let guarded := guard p st data prep.parent.client (if result == .error then "error" else "end")
      (contextAt q prep.parent.context).control
    have hGS : StructSame data guarded := guard_structSame p st data _ _ _
    have hWfG : guarded.WellFormed surplus := (wellFormedWith_none_iff guarded).mp (by simpa [hNotWB] using hWfA.of_structSame hGS)
    have hHdG : (items guarded key).head? = some head := by
      cases hGq : get q.queues key with
      | none => simp [items, hGq] at hItems
      | some xs =>
        have hMemQ := (get_eq_some_iff_mem q.queues wf.queueKeys key xs).mp hGq
        obtain ⟨e', he', hk', hFr⟩ := hEntA (key, xs) hMemQ
        have hGe' := get_of_mem_fst hWfA.queueKeys he' hk'
        have hXs : xs = head :: tail := by simp [items, hGq] at hItems; exact hItems
        rw [items, hGS.queues, hGe', Option.getD_some]
        exact hFr head (by rw [hXs]; rfl) hFresh (by simp [hNotWB])
    cases hItemsG : items guarded key with
    | nil => simp [hItemsG] at hHdG
    | cons h1 tl1 =>
      rw [hItemsG, List.head?_cons, Option.some.injEq] at hHdG
      subst h1
      have hGetG : get guarded.queues key = some (head :: tl1) := by
        unfold items at hItemsG
        cases hG : get guarded.queues key with
        | none => simp [hG] at hItemsG
        | some xs => simp only [hG, Option.getD_some] at hItemsG; rw [hItemsG]
      have hMemG : (key, head :: tl1) ∈ guarded.queues :=
        (get_eq_some_iff_mem guarded.queues hWfG.queueKeys key _).mp hGetG
      have hNoInRest : ∀ sub : List Item, sub.Sublist tl1 → itemAt (setItems guarded key sub) head.id = none := by
        intro sub hSub
        unfold itemAt
        cases hF : (setItems guarded key sub).queues.findSome? (fun entry => entry.2.find? (·.id == head.id)) with
        | none => rfl
        | some x =>
          exfalso
          obtain ⟨e, hE, hFx⟩ := List.exists_of_findSome?_eq_some hF
          have hXMem := List.mem_of_find?_eq_some hFx
          have hXId : x.id = head.id := by simpa using List.find?_some hFx
          rcases put_mem_nodup guarded.queues hWfG.queueKeys key sub e hE with rfl | ⟨hOld, hNeK⟩
          · have hInTl : x ∈ tl1 := hSub.subset hXMem
            have hNd : ((head :: tl1).map Item.id).Nodup :=
              hWfG.distinct.sublist ((sublist_flatMap_of_mem Prod.snd hMemG).map Item.id)
            exact (List.nodup_cons.mp hNd).1 (List.mem_map.mpr ⟨x, hInTl, hXId⟩)
          · exact flatMap_nodup_disjoint hWfG.queueKeys hWfG.distinct hOld hMemG
              (fun eq => hNeK (congrArg Prod.fst eq)) hXMem (List.mem_cons_self ..) hXId
      subst ran
      cases result with
      | wait => exact (hNotW rfl).elim
      | normal =>
        have hDrop : (items guarded key).drop 1 = tl1 := by rw [hItemsG]; rfl
        change (itemAt (setItems guarded key ((items guarded key).drop 1)) head.id).any (·.phase == .waiting) = false
        rw [hDrop, hNoInRest tl1 (List.Sublist.refl _)]; rfl
      | error =>
        have hDrop : (items guarded key).drop 1 = tl1 := by rw [hItemsG]; rfl
        have hSubP : (prune prep.command.group tl1).Sublist tl1 := by
          unfold prune; split
          · exact List.Sublist.refl _
          · exact List.filter_sublist
        change (itemAt (setItems guarded key (prune prep.command.group ((items guarded key).drop 1))) head.id).any (·.phase == .waiting) = false
        rw [hDrop, hNoInRest _ hSubP]; rfl

theorem finish_of_below_head {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {st : State} {q0 q1 out : QueueData}
    {key : Option Nat} {prep : Prepared} {md : Metadata} {result : Disposition}
    {head : Item} {tail0 tail1 : List Item} {cmd : Command}
    (wf0 : q0.WellFormed surplus)
    (hItems0 : items q0 key = head :: tail0) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (wf1 : q1.WellFormedWith (if result == .wait then some prep.parent.id else none) surplus)
    (cb1 : CtxBound q1)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hSt : StateOk st)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd)
    (hItems1 : items q1 key = head :: tail1)
    (hDepth1 : itemDepth q1.jobs head tail1 = itemDepth q0.jobs head tail0)
    (hNH1 : (contextAt q1 head.context).noHooks = (contextAt q0 head.context).noHooks)
    (hGH1 : (contextAt q1 head.context).globalHook = (contextAt q0 head.context).globalHook)
    (hFmt1 : (contextAt q1 head.context).formats = (contextAt q0 head.context).formats)
    (hBelow1 : BelowMSet ElemLt
      (.active (globalTierOf (contextAt q0 head.context)) (M - itemDepth q0.jobs head tail0) 1
        (ctxRankOf hooks rank (contextAt q0 head.context)) (cmdBlockDepth cmd) 1)
      (queueElems M (ctxRankOf hooks rank) q1) (queueElems M (ctxRankOf hooks rank) q0))
    (hNoErr1 : NoClientlessParseError q1)
    (hCmds1 : ∀ it ∈ q1.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q1 it.context) c)
    (hJobs1 : ∀ j ∈ q1.jobs, JobOk p hooks calls q1 j)
    (hNoSrcCover1 : ∀ j ∈ q1.jobs, ∀ b, j.work = .source b → b.tail ≠ head.id)
    (ran : finish p st q1 key prep md result = .ok out) :
    MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q0) ∧
    out.WellFormed surplus ∧ out.cfgFinished = q1.cfgFinished ∧ out.capture = q1.capture ∧
    CtxBound out ∧ (∀ k, out.openSources k = q1.openSources k) ∧
    NoClientlessParseError out ∧
    (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
    (∀ j ∈ out.jobs, JobOk p hooks calls out j) := by
  let bound0 := ElemKey.active (globalTierOf (contextAt q0 head.context)) (M - itemDepth q0.jobs head tail0) 1
    (ctxRankOf hooks rank (contextAt q0 head.context)) (cmdBlockDepth cmd) 1
  have hBoundEq : ElemKey.active (globalTierOf (contextAt q1 head.context)) (M - itemDepth q1.jobs head tail1) 1
      (ctxRankOf hooks rank (contextAt q1 head.context)) (cmdBlockDepth cmd) 1 = bound0 := by
    dsimp only [bound0]
    rw [hDepth1, globalTierOf_congr hNH1 hGH1, ctxRankOf_congr hNH1 hFmt1]
  have hPerm0 := queueElems_head_fresh_to_waiting (M := M) (hooks := hooks) (rank := rank)
    ((wellFormedWith_none_iff q0).mpr wf0) hItems0 hFresh hBody
  have hPerm1 := queueElems_head_fresh_to_waiting (M := M) (hooks := hooks) (rank := rank)
    wf1 hItems1 hFresh hBody
  rw [hBoundEq] at hPerm1
  have hBelowRest := belowMSet_cancel_head hPerm0 hPerm1 hBelow1
  obtain ⟨_, hBelowOut, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
    finish_mset_and_inv (M := M) (rank := rank) wf1 cb1 hRankLt hSt hHookBodies hParent hCmd hItems1 hFresh hBody
      hNoErr1 hCmds1 hJobs1 hNoSrcCover1 ran
  rw [hBoundEq] at hBelowOut
  exact ⟨msetLt_of_below_rest hPerm0 (belowMSet_trans hBelowOut hBelowRest),
    hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩

theorem finish_of_stepBelow {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {st : State} {q0 q1 out : QueueData}
    {key : Option Nat} {prep : Prepared} {md : Metadata} {result : Disposition}
    {head : Item} {tail0 : List Item} {cmd : Command}
    (wf0 : q0.WellFormed surplus) (cb0 : CtxBound q0)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hSt : StateOk st)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd)
    (hItems0 : items q0 key = head :: tail0) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr0 : NoClientlessParseError q0)
    (hCmds0 : ∀ it ∈ q0.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q0 it.context) c)
    (hJobs0 : ∀ j ∈ q0.jobs, JobOk p hooks calls q0 j)
    (sb : StepBelow (surplus := surplus) p hooks calls M rank (if result == .wait then some prep.parent.id else none)
      (.active (globalTierOf (contextAt q0 head.context)) (M - itemDepth q0.jobs head tail0) 1
        (ctxRankOf hooks rank (contextAt q0 head.context)) (cmdBlockDepth cmd) 1) q0 q1)
    (hHd1 : (items q1 key).head? = some head)
    (ran : finish p st q1 key prep md result = .ok out) :
    MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q0) ∧
    out.WellFormed surplus ∧ out.cfgFinished = q0.cfgFinished ∧ out.capture = q0.capture ∧
    CtxBound out ∧ (∀ k, out.openSources k = q0.openSources k) ∧
    NoClientlessParseError out ∧
    (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
    (∀ j ∈ out.jobs, JobOk p hooks calls out j) := by
  have hWf0P : q0.WellFormedWith (if result == .wait then some prep.parent.id else none) surplus := by
    cases result with
    | wait =>
      simp only [beq_self_eq_true, ↓reduceIte, hParent]
      exact wellFormed_to_pending wf0 hItems0 hBody
    | normal => exact (wellFormedWith_none_iff q0).mpr wf0
    | error => exact (wellFormedWith_none_iff q0).mpr wf0
  obtain ⟨hNoErr1, hCmds1, hJobs1⟩ := stepBelow_preserves_itemJobInv hWf0P cb0 sb hNoErr0 hCmds0 hJobs0
  cases hItems1 : items q1 key with
  | nil => simp [hItems1] at hHd1
  | cons h1 tl1 =>
    rw [hItems1, List.head?_cons, Option.some.injEq] at hHd1
    subst h1
    obtain ⟨hd', hHd', _, _, _, _, _, _, _, hDepth'⟩ := sb.headIdPres key head (by rw [hItems0]; rfl)
    rw [hItems1, List.head?_cons, Option.some.injEq] at hHd'
    subst hd'
    have hDepth1 : itemDepth q1.jobs head tl1 = itemDepth q0.jobs head tail0 := by
      simpa [hItems1, hItems0] using hDepth'
    have hHdIn0 : head ∈ q0.allItems := by
      unfold items at hItems0
      cases hG : get q0.queues key with
      | none => simp [hG] at hItems0
      | some xs =>
        simp only [hG, Option.getD_some] at hItems0
        exact List.mem_flatMap.mpr ⟨(key, xs), (get_eq_some_iff_mem q0.queues wf0.queueKeys key xs).mp hG, by rw [hItems0]; simp⟩
    obtain ⟨hNH1, hGH1, hFmt1⟩ := sb.cp.2 head.context (cb0.items head hHdIn0)
    have hNoSrc1 : ∀ j ∈ q1.jobs, ∀ b, j.work = .source b → b.tail ≠ head.id := by
      intro j hj b hw
      have hNo := no_sourceJob_in_ready_queue wf0 (by rw [hItems0]; rfl) (by rw [hFresh]; decide)
      exact (hNo j (sb.jobs ▸ hj) b hw head (by rw [hItems0]; simp)).symm
    obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
      finish_of_below_head wf0 hItems0 hFresh hBody sb.wf sb.cb hRankLt hSt hHookBodies hParent hCmd
        hItems1 hDepth1 hNH1 hGH1 hFmt1 sb.elems hNoErr1 hCmds1 hJobs1 hNoSrc1 ran
    exact ⟨hM, hWfO, hCfgO.trans sb.cfg, hCapO.trans sb.cap, hCbO,
      fun k => (hOpenO k).trans (sb.openEq k), hNoErrO, hCmdsO, hJobsO⟩

theorem finish_below_and_inv {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {st : State} {q0 q1 out : QueueData}
    {key : Option Nat} {prep : Prepared} {md : Metadata} {result : Disposition}
    {head : Item} {tail1 : List Item} {cmd : Command} {bound : ElemKey} {rest0 : List ElemKey}
    (hPerm0 : (queueElems M (ctxRankOf hooks rank) q0).Perm (bound :: rest0))
    (wf1 : q1.WellFormedWith (if result == .wait then some prep.parent.id else none) surplus)
    (cb1 : CtxBound q1)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hSt : StateOk st)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hParent : prep.parent = head)
    (hItems1 : items q1 key = head :: tail1) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hContLt : ElemLt .cont bound) (hCbLt : ElemLt .callback bound)
    (hNoHookBound : (contextAt q1 prep.parent.context).noHooks = false →
      ∀ c, ElemLt (.active 1
        (M - (sourceCbsBehind (suffixAfterItem q1.queues prep.parent.id) +
          sourceJobsCovering q1.jobs ((suffixAfterItem q1.queues prep.parent.id).map Item.id)))
        1 hooks.length (cmdBlockDepth c) 1) bound ∧
        ∀ r < hooks.length, ElemLt (.active 1
          (M - (sourceCbsBehind (suffixAfterItem q1.queues prep.parent.id) +
            sourceJobsCovering q1.jobs ((suffixAfterItem q1.queues prep.parent.id).map Item.id)))
          1 r (cmdBlockDepth c) 1) bound)
    (hBelow1 : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) q1) rest0)
    (hNoErr1 : NoClientlessParseError q1)
    (hCmds1 : ∀ it ∈ q1.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q1 it.context) c)
    (hJobs1 : ∀ j ∈ q1.jobs, JobOk p hooks calls q1 j)
    (ran : finish p st q1 key prep md result = .ok out) :
    MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q0) ∧
    out.WellFormed surplus ∧ out.cfgFinished = q1.cfgFinished ∧ out.capture = q1.capture ∧
    CtxBound out ∧ (∀ k, out.openSources k = q1.openSources k) ∧
    NoClientlessParseError out ∧
    (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
    (∀ j ∈ out.jobs, JobOk p hooks calls out j) := by
  have hWfFin := finish_wf p st key prep md result head cmd wf1 hParent hBody
    (by rw [hItems1]; rfl) (fun _ => hFresh) out ran
  unfold finish at ran
  cases hApp : applyHooks p st q1 prep md result with
  | error _ => simp [hApp, Bind.bind, Except.bind] at ran
  | ok data =>
    simp only [hApp, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran
    have hSBApp := stepBelow_applyHooks (M := M) (hooks := hooks) (rank := rank) (bound := bound)
      wf1 cb1 hRankLt hSt hHookBodies hContLt hCbLt hNoHookBound hApp
    let guarded := guard p st data prep.parent.client (if result == .error then "error" else "end")
      (contextAt q1 prep.parent.context).control
    have hSBG := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
      (M := M) (rank := rank) (bound := bound) (b := guarded) hSBApp.wf hSBApp.cb
      (guard_structSame p st data _ _ _) (guard_capture p st data _ _ _)
    have hSB := stepBelow_trans wf1 cb1 hSBApp hSBG
    obtain ⟨hNoErrG, hCmdsG, hJobsG⟩ := stepBelow_preserves_itemJobInv wf1 cb1 hSB hNoErr1 hCmds1 hJobs1
    have hBelowG : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) guarded) rest0 :=
      belowMSet_trans hSB.elems hBelow1
    obtain ⟨hdG, hHdG, _, hBodyG, _, _, hPhG, _, _, _⟩ := hSB.headIdPres key head (by rw [hItems1]; rfl)
    cases hItemsG : items guarded key with
    | nil => simp [hItemsG] at hHdG
    | cons hG tlG =>
      rw [hItemsG, List.head?_cons, Option.some.injEq] at hHdG
      subst hHdG
      subst ran
      cases result with
      | wait =>
        have hSub := queueElems_changePhase_to_waiting_sublist (M := M) (hooks := hooks) (rank := rank) guarded prep.parent.id
        have hMSet : MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) (changePhase guarded prep.parent.id .waiting))
            (queueElems M (ctxRankOf hooks rank) q0) :=
          msetLt_of_below_rest hPerm0 (belowMSet_trans (belowMSet_of_sublist hSub) hBelowG)
        have hOpenW : ∀ k, (changePhase guarded prep.parent.id .waiting).openSources k = q1.openSources k := fun k => by
          rw [← hSB.openEq k]
          unfold QueueData.openSources QueueData.allItems
          congr 1
          have hCP : ∀ (qs : List (Option Nat × List Item)),
              ((qs.map fun (k0, xs) => (k0, xs.map fun it => if it.id == prep.parent.id then { it with phase := .waiting } else it)).flatMap Prod.snd).countP (sourceCallbackFor k) =
                (qs.flatMap Prod.snd).countP (sourceCallbackFor k) := by
            intro qs
            induction qs with
            | nil => rfl
            | cons r rs ihr =>
              obtain ⟨k0, xs⟩ := r
              simp only [List.map_cons, List.flatMap_cons, List.countP_append, ihr]
              congr 1
              induction xs with
              | nil => rfl
              | cons x xs' ihx =>
                simp only [List.map_cons, List.countP_cons, ihx]
                congr 1; split <;> rfl
          exact hCP guarded.queues
        refine ⟨hMSet, hWfFin.1, hWfFin.2, hSB.cap, ctxBound_changePhase hSB.cb prep.parent.id .waiting, hOpenW, ?_, ?_, ?_⟩
        · intro it hit msg hB
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
          obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
          have hBE : o.body = it.body := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          have hClE : o.client = it.client := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          exact hClE ▸ hNoErrG o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) msg (hBE.trans hB)
        · intro it hit c hB
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
          obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
          have hBE : o.body = it.body := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          have hCE : o.context = it.context := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          exact hCE ▸ hCmdsG o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) c (hBE.trans hB)
        · intro j hj
          obtain ⟨hJC, hJS⟩ := hJobsG j hj
          refine ⟨hJC, fun batch hb => ⟨(hJS batch hb).1, fun it hit hItId => ?_⟩⟩
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
          obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
          have hIdE : o.id = it.id := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          have hCE : o.context = it.context := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          exact hCE ▸ (hJS batch hb).2 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) (hIdE.trans hItId)
      | normal =>
        have hFG : hG.phase = .fresh := by
          rcases hPhG hFresh with hF | ⟨hP, _⟩
          · exact hF
          · simp at hP
        have hDropEq : (items guarded key).drop 1 = tlG := by rw [hItemsG]; rfl
        have hWfGN : guarded.WellFormed surplus := (wellFormedWith_none_iff guarded).mp (by simpa using hSB.wf)
        have hReadyG : hG.phase ≠ .waiting := by rw [hFG]; decide
        have hPermG := queueElems_head_drop (M := M) (hooks := hooks) (rank := rank) hWfGN hItemsG hReadyG
        have hBelowOut : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) (setItems guarded key ((items guarded key).drop 1))) rest0 := by
          rw [hDropEq]
          exact belowMSet_trans
            (belowMSet_trans (belowMSet_of_sublist (List.Sublist.cons _ (List.Sublist.refl _))) (belowMSet_of_perm hPermG.symm))
            hBelowG
        have hGetG : get guarded.queues key = some (hG :: tlG) := by
          unfold items at hItemsG
          cases hQ : get guarded.queues key with
          | none => simp [hQ] at hItemsG
          | some xs => simp only [hQ, Option.getD_some] at hItemsG; rw [hItemsG]
        have hOpenN : ∀ k, (setItems guarded key ((items guarded key).drop 1)).openSources k = q1.openSources k := fun k => by
          rw [← hSB.openEq k, hDropEq]
          have hNotCb : sourceCallbackFor k hG = false := by unfold sourceCallbackFor; rw [hBodyG, hBody]
          unfold QueueData.openSources QueueData.allItems
          dsimp only [setItems]
          congr 1
          obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm guarded.queues (fun xs => xs) key (hG :: tlG) tlG hGetG
          change ((put guarded.queues key tlG).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
            (guarded.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
          rw [hP2.countP_eq, hP1.countP_eq, List.cons_append, List.countP_cons, hNotCb]; rfl
        have hSubItems : ∀ it ∈ (setItems guarded key ((items guarded key).drop 1)).allItems, it ∈ guarded.allItems := by
          intro it hit
          rw [hDropEq] at hit
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          rcases put_mem_nodup guarded.queues hSB.wf.queueKeys key tlG e hE with rfl | ⟨hOld, _⟩
          · exact List.mem_flatMap.mpr ⟨(key, hG :: tlG), (get_eq_some_iff_mem _ hSB.wf.queueKeys key _).mp hGetG, List.mem_cons_of_mem hG hIt⟩
          · exact List.mem_flatMap.mpr ⟨e, hOld, hIt⟩
        refine ⟨msetLt_of_below_rest hPerm0 hBelowOut, hWfFin.1, hWfFin.2, hSB.cap,
          ⟨hSB.cb.keys, fun it hit => hSB.cb.items it (hSubItems it hit)⟩, hOpenN,
          fun it hit msg hB => hNoErrG it (hSubItems it hit) msg hB,
          fun it hit c hB => hCmdsG it (hSubItems it hit) c hB,
          fun j hj => ⟨(hJobsG j hj).1, fun batch hb => ⟨((hJobsG j hj).2 batch hb).1,
            fun it hit hId => ((hJobsG j hj).2 batch hb).2 it (hSubItems it hit) hId⟩⟩⟩
      | error =>
        have hFG : hG.phase = .fresh := by
          rcases hPhG hFresh with hF | ⟨hP, _⟩
          · exact hF
          · simp at hP
        have hDropEq : (items guarded key).drop 1 = tlG := by rw [hItemsG]; rfl
        have hWfGN : guarded.WellFormed surplus := (wellFormedWith_none_iff guarded).mp (by simpa using hSB.wf)
        have hReadyG : hG.phase ≠ .waiting := by rw [hFG]; decide
        have hPermG := queueElems_head_drop (M := M) (hooks := hooks) (rank := rank) hWfGN hItemsG hReadyG
        obtain ⟨subP, hSubPerm, hSubPrune⟩ :=
          queueElems_head_prune_sublist (M := M) (hooks := hooks) (rank := rank) hWfGN hItemsG hReadyG prep.command.group
        have hBelowOut : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank)
            (setItems guarded key (prune prep.command.group ((items guarded key).drop 1)))) rest0 := by
          rw [hDropEq]
          exact belowMSet_trans
            (belowMSet_trans (belowMSet_trans (belowMSet_of_perm hSubPerm) (belowMSet_of_sublist hSubPrune))
              (belowMSet_trans (belowMSet_of_sublist (List.Sublist.cons _ (List.Sublist.refl _))) (belowMSet_of_perm hPermG.symm)))
            hBelowG
        have hGetG : get guarded.queues key = some (hG :: tlG) := by
          unfold items at hItemsG
          cases hQ : get guarded.queues key with
          | none => simp [hQ] at hItemsG
          | some xs => simp only [hQ, Option.getD_some] at hItemsG; rw [hItemsG]
        have hOpenE : ∀ k, (setItems guarded key (prune prep.command.group ((items guarded key).drop 1))).openSources k = q1.openSources k := fun k => by
          rw [← hSB.openEq k, hDropEq]
          have hNotCb : sourceCallbackFor k hG = false := by unfold sourceCallbackFor; rw [hBodyG, hBody]
          have hPruneCount : (prune prep.command.group tlG).countP (sourceCallbackFor k) = tlG.countP (sourceCallbackFor k) := by
            unfold prune; split
            · rfl
            · rename_i hNe
              have hAuxP : ∀ (xs : List Item), (xs.filter (·.group != prep.command.group)).countP (sourceCallbackFor k) =
                  xs.countP (sourceCallbackFor k) := by
                intro xs
                induction xs with
                | nil => rfl
                | cons x xs' ih =>
                  simp only [List.filter_cons]
                  by_cases hGr : (x.group != prep.command.group) = true
                  · simp only [hGr, ↓reduceIte, List.countP_cons, ih]
                  · have hNotSrc : sourceCallbackFor k x = false := by
                      unfold sourceCallbackFor
                      cases hBx : x.body with
                      | command _ => rfl
                      | callback cb =>
                        cases cb with
                        | sourceComplete _ =>
                          have hGrp0 : x.group = 0 := by simp [Item.group, hBx]
                          have hNe0 : prep.command.group ≠ 0 := fun h0 => hNe (by simp [h0])
                          have hT : (x.group != prep.command.group) = true := by simp [hGrp0, Ne.symm hNe0]
                          exact (hGr hT).elim
                        | _ => rfl
                    simp only [hGr, Bool.false_eq_true, ↓reduceIte, List.countP_cons, hNotSrc, ih]; omega
              exact hAuxP tlG
          unfold QueueData.openSources QueueData.allItems
          dsimp only [setItems]
          congr 1
          obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm guarded.queues (fun xs => xs) key (hG :: tlG) (prune prep.command.group tlG) hGetG
          change ((put guarded.queues key (prune prep.command.group tlG)).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
            (guarded.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
          rw [hP2.countP_eq, hP1.countP_eq, List.cons_append, List.countP_cons, hNotCb]
          simp only [List.countP_append, hPruneCount, Bool.false_eq_true, ↓reduceIte]; omega
        have hSubItems : ∀ it ∈ (setItems guarded key (prune prep.command.group ((items guarded key).drop 1))).allItems, it ∈ guarded.allItems := by
          intro it hit
          rw [hDropEq] at hit
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          rcases put_mem_nodup guarded.queues hSB.wf.queueKeys key (prune prep.command.group tlG) e hE with rfl | ⟨hOld, _⟩
          · have hInTl : it ∈ tlG := by
              unfold prune at hIt; split at hIt
              · exact hIt
              · exact (List.mem_filter.mp hIt).1
            exact List.mem_flatMap.mpr ⟨(key, hG :: tlG), (get_eq_some_iff_mem _ hSB.wf.queueKeys key _).mp hGetG, List.mem_cons_of_mem hG hInTl⟩
          · exact List.mem_flatMap.mpr ⟨e, hOld, hIt⟩
        refine ⟨msetLt_of_below_rest hPerm0 hBelowOut, hWfFin.1, hWfFin.2, hSB.cap,
          ⟨hSB.cb.keys, fun it hit => hSB.cb.items it (hSubItems it hit)⟩, hOpenE,
          fun it hit msg hB => hNoErrG it (hSubItems it hit) msg hB,
          fun it hit c hB => hCmdsG it (hSubItems it hit) c hB,
          fun j hj => ⟨(hJobsG j hj).1, fun batch hb => ⟨((hJobsG j hj).2 batch hb).1,
            fun it hit hId => ((hJobsG j hj).2 batch hb).2 it (hSubItems it hit) hId⟩⟩⟩

theorem enqueueJob_nonSource_finish {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {M : Nat} {rank : Bytes → Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    {st : State} (hSt : StateOk st) {q : QueueData} {key : Option Nat} {prep : Prepared}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd)
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j)
    (bg : Bool) (work : Work) (hNonSrc : ∀ b, work ≠ .source b)
    (hNewJobOk : JobOk p hooks calls q ⟨q.nextId, prep, bg, work⟩)
    (hNewJobLt : ElemLt (jobElem M (ctxRankOf hooks rank) q ⟨q.nextId, prep, bg, work⟩)
      (.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
        (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1))
    (hNoAfter : bg = false → (p.metadata cmd.name).afterHook = false) :
    let (data, disp) := enqueueJob q prep bg work
    ∃ out, finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
      out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
  dsimp only
  let data := (enqueueJob q prep bg work).1
  let disp := (enqueueJob q prep bg work).2
  let jNew : Job := ⟨q.nextId, prep, bg, work⟩
  obtain ⟨hWf1, hCfg1, _, _⟩ := enqueueJob_wf wf prep bg work hParent hBody (by rw [hItems]; rfl) hFresh hNonSrc
  obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) disp
  have hCb1 : CtxBound data := ⟨fun e he => Nat.lt_succ_of_lt (cb.keys e he), fun it hit => Nat.lt_succ_of_lt (cb.items it hit)⟩
  have hDepth1 : itemDepth data.jobs head tail = itemDepth q.jobs head tail := by
    unfold itemDepth
    congr 1
    change sourceJobsCovering (q.jobs ++ [jNew]) _ = sourceJobsCovering q.jobs _
    rw [sourceJobsCovering_append]
    have hZ : sourceJobsCovering [jNew] ((head :: tail).map Item.id) = 0 :=
      sourceJobsCovering_eq_zero (fun j hj b hw _ => by
        simp only [List.mem_singleton] at hj; subst hj; exact (hNonSrc b hw).elim)
    omega
  have hPerm1 := queueElems_enqueueJob_nonSource (M := M) (hooks := hooks) (rank := rank) q prep bg work hNonSrc
  have hBelow1 : BelowMSet ElemLt
      (.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
        (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1)
      (queueElems M (ctxRankOf hooks rank) data) (queueElems M (ctxRankOf hooks rank) q) :=
    ⟨[jobElem M (ctxRankOf hooks rank) q jNew], queueElems M (ctxRankOf hooks rank) q,
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hNewJobLt,
      List.Sublist.refl _, hPerm1⟩
  have hJobs1 : ∀ j ∈ data.jobs, JobOk p hooks calls data j := by
    intro j hj
    rcases List.mem_append.mp hj with hOld | hNew
    · exact hJobs j hOld
    · simp only [List.mem_singleton] at hNew; subst hNew; exact hNewJobOk
  have hNoSrc1 : ∀ j ∈ data.jobs, ∀ b, j.work = .source b → b.tail ≠ head.id := by
    intro j hj b hw
    rcases List.mem_append.mp hj with hOld | hNew
    · exact (no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j hOld b hw head (by rw [hItems]; simp)).symm
    · simp only [List.mem_singleton] at hNew; subst hNew; exact (hNonSrc b hw).elim
  have hOpen1 : ∀ k, data.openSources k = q.openSources k := fun k => by
    unfold QueueData.openSources
    have hJF : sourceJobFor k jNew = false := by
      unfold sourceJobFor
      cases hw : work with
      | source b => exact (hNonSrc b hw).elim
      | shell _ _ => simp [jNew, hw]
      | commands _ => simp [jNew, hw]
    change (q.jobs ++ [jNew]).countP (sourceJobFor k) + q.allItems.countP (sourceCallbackFor k) = _
    rw [List.countP_append, List.countP_singleton, hJF]; simp
  obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
    finish_of_below_head wf hItems hFresh hBody hWf1 hCb1 hRankLt hSt inp.hookBodies hParent hCmd
      hItems hDepth1 rfl rfl rfl hBelow1 hNoErr hCmds hJobs1 hNoSrc1 hFin
  refine ⟨out, hFin, hM, hWfO, hCfgO.trans hCfg1, hCapO, hCbO, fun k => (hOpenO k).trans (hOpen1 k),
    hNoErrO, hCmdsO, hJobsO, fun hWait k hNe => ?_⟩
  cases bg with
  | true =>
    have hWfD : data.WellFormed surplus := (wellFormedWith_none_iff data).mp (by simpa [data, disp, enqueueJob] using hWf1)
    have hF := finish_nonWait_no_item hWfD hParent hItems hFresh hBody (by simp [disp, enqueueJob]) hFin
    rw [hF] at hWait; cases hWait
  | false =>
    have hWfD : data.WellFormedWith (some prep.parent.id) surplus := by simpa [data, disp, enqueueJob] using hWf1
    exact finish_wait_other_queues hWfD hParent hItems (hNoAfter rfl) hFin k hNe

theorem ifShell_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {M : Nat} {rank : Bytes → Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    {st : State} (hSt : StateOk st) {q : QueueData} {key : Option Nat} {prep : Prepared}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd) (hName : cmdNameStr cmd = "if-shell")
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    ∃ data disp out, ifShell p st q prep = .ok (data, disp) ∧
      finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
      out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
  have hHdIn : head ∈ q.allItems := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs =>
      simp only [hG, Option.getD_some] at hItems
      exact List.mem_flatMap.mpr ⟨(key, xs), (get_eq_some_iff_mem q.queues wf.queueKeys key xs).mp hG, by rw [hItems]; simp⟩
  obtain ⟨hFlat, hVals⟩ := hCmds head hHdIn cmd hBody
  obtain ⟨hNoBg, cond, yes, rest, hArgs, ⟨yesCmds, hYes⟩, hNo⟩ := hFlat.1.1 hName
  obtain ⟨expanded, hExp⟩ := expand_ok_of_total inp.expandTotal st q prep (valueText cond) []
  have hBranchOk : ∀ v, (v = yes ∨ rest.head? = some v) →
      (∃ cmds, v = .block cmds) ∧
      ValCmdsOk (CmdInGraphFlat p hooks calls (contextAt q head.context)) cmd.file false v ∧
      valBlockDepth v ≤ cmdBlockDepth cmd := by
    intro v hv
    have hVIn : v ∈ cmd.args := by
      rw [hArgs]
      rcases hv with rfl | hR
      · exact List.mem_cons_of_mem cond (List.mem_cons_self ..)
      · exact List.mem_cons_of_mem cond (List.mem_cons_of_mem yes (List.mem_of_head? hR))
    have hBlk : ∃ cmds, v = .block cmds := by
      rcases hv with rfl | hR
      · exact ⟨yesCmds, hYes⟩
      · exact hNo v hR
    exact ⟨hBlk, valListOk_mem hVals hVIn, valBlockDepth_le_valList hVIn⟩
  by_cases hF : cmd.has 'F' = true
  · let br := formatBranch expanded yes rest.head?
    have hIfEq : ifShell p st q prep = .ok (insertBranch p st q prep br none) := by
      unfold ifShell
      dsimp only
      rw [hCmd, hArgs]
      simp only [Bind.bind, Except.bind, hExp, hF, ↓reduceIte, Pure.pure, Except.pure, br]
    cases hBr : br with
    | none =>
      have hIns : insertBranch p st q prep none none = (q, .normal) := rfl
      rw [hBr, hIns] at hIfEq
      obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt q key prep (p.metadata cmd.name) .normal
      obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
        finish_of_stepBelow (result := .normal) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
          (stepBelow_refl (p := p) (hooks := hooks) (calls := calls) (M := M) (rank := rank) (bound := _) ((wellFormedWith_none_iff q).mpr wf) cb)
          (by rw [hItems]; rfl) hFin
      refine ⟨q, .normal, out, hIfEq, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
      intro hW; have hF0 := finish_nonWait_no_item wf hParent hItems hFresh hBody (by decide) hFin; rw [hF0] at hW; cases hW
    | some v =>
      have hVOr : v = yes ∨ rest.head? = some v := by
        unfold br formatBranch at hBr
        split at hBr
        · exact Or.inl (Option.some.inj hBr).symm
        · exact Or.inr hBr
      obtain ⟨⟨cmds, rfl⟩, hVOk, hVDepth⟩ := hBranchOk v hVOr
      have hIns : insertBranch p st q prep (some (.block cmds)) none =
          ((insertAfter q head.id prep.client head.context (commandBodies (cmds.map (commandOf cmd.file false)))).1, .normal) := by
        simp [insertBranch, parseBranch, hParent, hCmd]
      rw [hBr, hIns] at hIfEq
      let data := (insertAfter q head.id prep.client head.context (commandBodies (cmds.map (commandOf cmd.file false)))).1
      have hGet : get q.queues key = some (head :: tail) := by
        unfold items at hItems
        cases hG : get q.queues key with
        | none => simp [hG] at hItems
        | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
      have hSuf : suffixAfterItem q.queues head.id = tail :=
        suffixAfterItem_of_mem ((wellFormedWith_none_iff q).mpr wf)
          ((get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet) (pre := []) rfl
      have hNoSrc : sourceJobsCovering q.jobs (tail.map Item.id) = 0 := by
        apply sourceJobsCovering_eq_zero
        intro j hj b hw hm
        obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
        exact no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j hj b hw x (by rw [hItems]; exact List.mem_cons_of_mem head hx) hxt
      have hNoSrcAll : sourceJobsCovering q.jobs ((head :: tail).map Item.id) = 0 := by
        apply sourceJobsCovering_eq_zero
        intro j hj b hw hm
        obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
        exact no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j hj b hw x (by rw [hItems]; exact hx) hxt
      have hDepthEq : sourceCbsBehind (suffixAfterItem q.queues head.id) +
          sourceJobsCovering q.jobs ((suffixAfterItem q.queues head.id).map Item.id) = itemDepth q.jobs head tail := by
        rw [hSuf, hNoSrc]; unfold itemDepth; rw [hNoSrcAll]
      have hSB : StepBelow (surplus := surplus) p hooks calls M rank none
          (.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
            (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1) q data :=
        stepBelow_insertAfter_commandBodies ((wellFormedWith_none_iff q).mpr wf) cb
          head.id prep.client head.context (cb.items head hHdIn) (wf.contexts head hHdIn cmd hBody)
          (cmds.map (commandOf cmd.file false))
          (fun c hc => by
            obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hc
            have hFile : (commandOf cmd.file false pc).file = cmd.file := by cases pc; rfl
            obtain ⟨h1, h2⟩ := cmdListOk_mem hVOk hpc
            exact ⟨h1, hFile.symm ▸ h2⟩)
          ⟨elemLt_callback_active .., fun c hc => by
            obtain ⟨pc, hpc, rfl⟩ := List.mem_map.mp hc
            rw [hDepthEq]
            have hLt : cmdBlockDepth (commandOf cmd.file false pc) < cmdBlockDepth cmd :=
              Nat.lt_of_lt_of_le (cmdBlockDepth_commandOf_lt cmd.file false hpc) hVDepth
            exact elemLt_active_block hLt _ _ 1 _ 1 1⟩
      have hHdData : (items data key).head? = some head := by
        obtain ⟨hd', hHd', hId', hB', hC', hCl', hPh', _, _, _⟩ := hSB.headIdPres key head (by rw [hItems]; rfl)
        have hF' : hd'.phase = .fresh := by rcases hPh' hFresh with h | ⟨hP, _⟩; exact h; cases hP
        have hEq : hd' = head := by
          cases hd'; cases head; simp_all
        rw [← hEq]; exact hHd'
      obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .normal
      obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
        finish_of_stepBelow wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
          hSB hHdData hFin
      refine ⟨data, .normal, out, hIfEq, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
      intro hW
      have hWfD : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB.wf
      cases hID : items data key with
      | nil => simp [hID] at hHdData
      | cons h1 tl1 =>
        rw [hID, List.head?_cons, Option.some.injEq] at hHdData; subst h1
        have hF0 := finish_nonWait_no_item hWfD hParent hID hFresh hBody (by decide) hFin
        rw [hF0] at hW; cases hW
  · have hFF : cmd.has 'F' = false := by cases h : cmd.has 'F' <;> simp_all
    obtain ⟨outcome, hShell⟩ := shellResult_ok_of_total inp.shellTotal expanded
    let branch := match outcome with | .exited 0 _ => some yes | _ => rest.head?
    have hIfEq : ifShell p st q prep = .ok (enqueueJob q prep false (.commands branch)) := by
      unfold ifShell
      dsimp only
      rw [hCmd, hArgs]
      simp only [Bind.bind, Except.bind, hExp, hFF, Bool.false_eq_true, ↓reduceIte, hShell, hNoBg, Pure.pure, Except.pure, branch]
      rfl
    have hNewOk : JobOk p hooks calls q ⟨q.nextId, prep, false, .commands branch⟩ := by
      refine ⟨fun v hv => ?_, fun b hb => by cases hb⟩
      have hEq : branch = some v := Work.commands.inj hv
      have hVOr : v = yes ∨ rest.head? = some v := by
        dsimp only [branch] at hEq
        cases outcome with
        | exited code _ =>
          cases code with
          | zero => exact Or.inl (Option.some.inj hEq).symm
          | succ _ => exact Or.inr hEq
        | signaled _ _ => exact Or.inr hEq
      obtain ⟨hBlk, hVOk, _⟩ := hBranchOk v hVOr
      exact ⟨rfl, hBlk, by rw [hParent, hCmd]; exact hVOk⟩
    have hNewLt : ElemLt (jobElem M (ctxRankOf hooks rank) q ⟨q.nextId, prep, false, .commands branch⟩)
        (.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
          (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1) := by
      cases hBr : branch with
      | none => exact elemLt_shellJob_active ..
      | some v =>
        have hVOr : v = yes ∨ rest.head? = some v := by
          dsimp only [branch] at hBr
          cases outcome with
          | exited code _ =>
            cases code with
            | zero => exact Or.inl (Option.some.inj hBr).symm
            | succ _ => exact Or.inr hBr
          | signaled _ _ => exact Or.inr hBr
        obtain ⟨_, _, hVDepth⟩ := hBranchOk v hVOr
        have hGet : get q.queues key = some (head :: tail) := by
          unfold items at hItems
          cases hG : get q.queues key with
          | none => simp [hG] at hItems
          | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
        have hSuf : suffixAfterItem q.queues head.id = tail :=
          suffixAfterItem_of_mem ((wellFormedWith_none_iff q).mpr wf)
            ((get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet) (pre := []) rfl
        have hNoSrcAll : sourceJobsCovering q.jobs ((head :: tail).map Item.id) = 0 := by
          apply sourceJobsCovering_eq_zero
          intro j hj b hw hm
          obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
          exact no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j hj b hw x (by rw [hItems]; exact hx) hxt
        have hD : sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) = itemDepth q.jobs head tail := by
          rw [hParent, hSuf]; unfold itemDepth; rw [hNoSrcAll, Nat.add_zero]
        unfold jobElem
        dsimp only
        rw [hD, hParent]
        rcases Nat.lt_or_eq_of_le hVDepth with hLt | hEqD
        · exact elemLt_active_block hLt _ _ 1 _ 0 1
        · rw [hEqD]; exact elemLt_active_kind (by omega) _ _ 1 _ _
    have hNoAfter : false = false → (p.metadata cmd.name).afterHook = false := fun _ =>
      inp.waitNoAfterHook cmd.name (by change cmdNameStr cmd ∈ _; rw [hName]; simp)
    obtain ⟨out, hFin, restRes⟩ := enqueueJob_nonSource_finish (M := M) (rank := rank) inp hRankLt hSt wf cb
      hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs false (.commands branch) (fun _ h => by cases h) hNewOk hNewLt hNoAfter
    exact ⟨_, _, out, hIfEq, hFin, restRes⟩

theorem runShell_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {M : Nat} {rank : Bytes → Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    {st : State} (hSt : StateOk st) {q : QueueData} {key : Option Nat} {prep : Prepared}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (cb : CtxBound q)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd) (hName : cmdNameStr cmd = "run-shell")
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    ∃ data disp out, runShell p st q prep = .ok (data, disp) ∧
      finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
      out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
  have hHdIn : head ∈ q.allItems := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs =>
      simp only [hG, Option.getD_some] at hItems
      exact List.mem_flatMap.mpr ⟨(key, xs), (get_eq_some_iff_mem q.queues wf.queueKeys key xs).mp hG, by rw [hItems]; simp⟩
  obtain ⟨hFlat, hVals⟩ := hCmds head hHdIn cmd hBody
  obtain ⟨hDelaySafe, hCSafe⟩ := hFlat.1.2.1 hName
  have hNoAfter : ∀ _ : cmd.has 'b' = false, (p.metadata cmd.name).afterHook = false := fun _ =>
    inp.waitNoAfterHook cmd.name (by change cmdNameStr cmd ∈ _; rw [hName]; simp)
  have hAfterDelay : ∃ data disp out,
      (do
        if let some cwd := cmd.flag 'c' then
          let _ ← expand p st q prep cwd
        let background := cmd.has 'b'
        if cmd.has 'C' then
          let some arg := cmd.args.head? | return ← Except.error (bytes "run-shell -C without command")
          let value ← match arg with
            | .text text => (expand p st q prep text).map Parse.Value.text
            | .block _ => Except.ok arg
          return enqueueJob q prep background (.commands (some value))
        match cmd.args with
        | [] => return enqueueJob q prep background (.commands none)
        | template :: args =>
          let formats := (args.zipIdx 1).map fun (pair : Parse.Value × Nat) => (bytes (toString pair.2), valueText pair.1)
          let shellCmd ← expand p st q prep (valueText template) formats
          let result ← shellResult p shellCmd
          return enqueueJob q prep background (.shell shellCmd result)) = .ok (data, disp) ∧
      finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
      out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
    have hCwdOk : ∀ (cont : Except Bytes (QueueData × Disposition)),
        (do if let some cwd := cmd.flag 'c' then let _ ← expand p st q prep cwd
            cont) = cont := by
      intro cont
      cases hCwd : cmd.flag 'c' with
      | none => simp
      | some cwd =>
        obtain ⟨_, hE⟩ := expand_ok_of_total inp.expandTotal st q prep cwd []
        simp [Bind.bind, Except.bind, hE]
    rw [hCwdOk]
    by_cases hC : cmd.has 'C' = true
    · obtain ⟨hNoBg, cmds, hHeadArg⟩ := hCSafe hC
      have hVIn : Parse.Value.block cmds ∈ cmd.args := List.mem_of_head? hHeadArg
      have hVOk := valListOk_mem hVals hVIn
      have hVDepth := valBlockDepth_le_valList hVIn
      have hNewOk : JobOk p hooks calls q ⟨q.nextId, prep, false, .commands (some (.block cmds))⟩ :=
        ⟨fun v hv => by
          have hEq : v = .block cmds := Option.some.inj (Work.commands.inj hv).symm
          subst hEq
          exact ⟨rfl, ⟨cmds, rfl⟩, by rw [hParent, hCmd]; exact hVOk⟩,
         fun _ hb => by cases hb⟩
      have hNewLt : ElemLt (jobElem M (ctxRankOf hooks rank) q ⟨q.nextId, prep, false, .commands (some (.block cmds))⟩)
          (.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
            (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1) := by
        have hGet : get q.queues key = some (head :: tail) := by
          unfold items at hItems
          cases hG : get q.queues key with
          | none => simp [hG] at hItems
          | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
        have hSuf : suffixAfterItem q.queues head.id = tail :=
          suffixAfterItem_of_mem ((wellFormedWith_none_iff q).mpr wf)
            ((get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet) (pre := []) rfl
        have hNoSrcAll : sourceJobsCovering q.jobs ((head :: tail).map Item.id) = 0 := by
          apply sourceJobsCovering_eq_zero
          intro j hj b hw hm
          obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
          exact no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j hj b hw x (by rw [hItems]; exact hx) hxt
        have hD : sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) = itemDepth q.jobs head tail := by
          rw [hParent, hSuf]; unfold itemDepth; rw [hNoSrcAll, Nat.add_zero]
        unfold jobElem
        dsimp only
        rw [hD, hParent]
        rcases Nat.lt_or_eq_of_le hVDepth with hLt | hEqD
        · exact elemLt_active_block hLt _ _ 1 _ 0 1
        · rw [hEqD]; exact elemLt_active_kind (by omega) _ _ 1 _ _
      obtain ⟨out, hFin, restRes⟩ := enqueueJob_nonSource_finish (M := M) (rank := rank) inp hRankLt hSt wf cb
        hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs false (.commands (some (.block cmds)))
        (fun _ h => by cases h) hNewOk hNewLt (fun _ => hNoAfter hNoBg)
      refine ⟨_, _, out, ?_, hFin, restRes⟩
      simp only [hC, ↓reduceIte, hNoBg, hHeadArg, Bind.bind, Except.bind, Pure.pure, Except.pure]
      rfl
    · have hCF : cmd.has 'C' = false := by cases h : cmd.has 'C' <;> simp_all
      cases hArgs : cmd.args with
      | nil =>
        have hNewOk : JobOk p hooks calls q ⟨q.nextId, prep, cmd.has 'b', .commands none⟩ :=
          ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
        obtain ⟨out, hFin, restRes⟩ := enqueueJob_nonSource_finish (M := M) (rank := rank) inp hRankLt hSt wf cb
          hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs (cmd.has 'b') (.commands none)
          (fun _ h => by cases h) hNewOk (elemLt_shellJob_active ..) hNoAfter
        refine ⟨_, _, out, ?_, hFin, restRes⟩
        simp only [hCF, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
        rfl
      | cons template args =>
        let formats := (args.zipIdx 1).map fun (pair : Parse.Value × Nat) => (bytes (toString pair.2), valueText pair.1)
        obtain ⟨shellCmd, hExp⟩ := expand_ok_of_total inp.expandTotal st q prep (valueText template) formats
        obtain ⟨res, hSh⟩ := shellResult_ok_of_total inp.shellTotal shellCmd
        have hNewOk : JobOk p hooks calls q ⟨q.nextId, prep, cmd.has 'b', .shell shellCmd res⟩ :=
          ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
        obtain ⟨out, hFin, restRes⟩ := enqueueJob_nonSource_finish (M := M) (rank := rank) inp hRankLt hSt wf cb
          hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs (cmd.has 'b') (.shell shellCmd res)
          (fun _ h => by cases h) hNewOk (elemLt_shellJob_active ..) hNoAfter
        refine ⟨_, _, out, ?_, hFin, restRes⟩
        simp only [hCF, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure]
        change (expand p st q prep (valueText template) formats).bind (fun s => (shellResult p s).bind (fun r => .ok (enqueueJob q prep (cmd.has 'b') (.shell s r)))) = _
        rw [hExp, Except.bind, hSh]; rfl
  unfold runShell
  rw [hCmd]
  cases hDel : cmd.flag 'd' with
  | some delay =>
    simp only [hDel]
    cases hDC : delayCheck delay with
    | none => exact (hDelaySafe delay hDel hDC).elim
    | some ok =>
      cases ok with
      | false =>
        let data := error st q prep.client (some cmd) (bytes "invalid delay time: " ++ delay)
        have hS := error_structSame st q prep.client (some cmd) (bytes "invalid delay time: " ++ delay)
        let boundD := ElemKey.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
          (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
        have hSB := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
          (M := M) (rank := rank) (bound := boundD) ((wellFormedWith_none_iff q).mpr wf) cb hS (error_capture st q _ _ _)
        obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .error
        obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
          finish_of_stepBelow (result := .error) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
            hSB (by rw [items, hS.queues]; unfold items at hItems; rw [hItems]; rfl) hFin
        refine ⟨data, .error, out, rfl, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
        intro hW
        have hWfD : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB.wf
        have hItemsD : items data key = head :: tail := by rw [items, hS.queues]; exact hItems
        have hF0 := finish_nonWait_no_item hWfD hParent hItemsD hFresh hBody (by decide) hFin
        rw [hF0] at hW; cases hW
      | true =>
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
        exact hAfterDelay
  | none =>
    simp only [hDel]
    by_cases hEmpty : cmd.args.isEmpty = true
    · simp only [hEmpty, ↓reduceIte, Pure.pure, Except.pure]
      obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt q key prep (p.metadata cmd.name) .normal
      obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
        finish_of_stepBelow (result := .normal) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
          (stepBelow_refl (p := p) (hooks := hooks) (calls := calls) (M := M) (rank := rank) (bound := _) ((wellFormedWith_none_iff q).mpr wf) cb)
          (by rw [hItems]; rfl) hFin
      refine ⟨q, .normal, out, rfl, hFin, hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO, ?_⟩
      intro hW
      have hF0 := finish_nonWait_no_item wf hParent hItems hFresh hBody (by decide) hFin
      rw [hF0] at hW; cases hW
    · simp only [hEmpty, Bool.false_eq_true, ↓reduceIte]
      exact hAfterDelay

theorem sourceFile_step_phase {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    {st : State} (hSt : StateOk st) {q : QueueData} {key : Option Nat} {prep : Prepared}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus)
    (cb : CtxBound q)
    (hOpenClients : ∀ cid, q.openSources (some cid) > 0 → cid < maxClients)
    (hOpenLe : ∀ k, q.openSources k ≤ 50)
    (hPrepClientLt : ∀ cid, prep.client = some cid → cid < maxClients)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd) (hName : cmdNameStr cmd = "source-file")
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    ∃ data disp out, sourceFile p st q prep = .ok (data, disp) ∧
      finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      QueuePhaseLt q.cfgFinished maxClients (ctxRankOf hooks rank) out q (sourceFileSurplus q prep disp surplus) surplus ∧
      out.WellFormed (sourceFileSurplus q prep disp surplus) ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧
      (∀ cid, out.openSources (some cid) > 0 → cid < maxClients) ∧
      (∀ k, out.openSources k ≤ 50) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
  let M := 50 * (maxClients + 1)
  by_cases hDepth : (get q.sourceDepth prep.client).getD 0 ≥ 50
  · let data := error st q prep.client (some cmd) (bytes "too many nested files")
    have hSrcEq : sourceFile p st q prep = .ok (data, .error) := by
      unfold sourceFile; rw [hCmd]; simp only [hDepth, ↓reduceIte, Pure.pure, Except.pure, data]
    have hS := error_structSame st q prep.client (some cmd) (bytes "too many nested files")
    let boundD := ElemKey.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
      (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
    have hSB := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
      (M := M) (rank := rank) (bound := boundD) ((wellFormedWith_none_iff q).mpr wf) cb hS (error_capture st q _ _ _)
    obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .error
    obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
      finish_of_stepBelow (result := .error) wf cb hRankLt hSt inp.hookBodies hParent hCmd hItems hFresh hBody hNoErr hCmds hJobs
        hSB (by rw [items, hS.queues]; unfold items at hItems; rw [hItems]; rfl) hFin
    have hSurplus : sourceFileSurplus q prep .error surplus = surplus := by simp [sourceFileSurplus, Nat.not_lt_of_ge hDepth]
    have hRank := QueuePhaseLt.ordinary (finished := q.cfgFinished) (maxClients := maxClients) surplus hM
      (fun _ => congrArg (fun jobs => jobs.filter isSourceJob) ((finish_jobs hFin).trans hS.jobs))
    refine ⟨data, .error, out, hSrcEq, hFin, hSurplus.symm ▸ hRank, hSurplus.symm ▸ hWfO, hCfgO, hCapO, hCbO,
      fun cid hP => hOpenClients cid (hOpenO _ ▸ hP), fun k => hOpenO k ▸ hOpenLe k, hNoErrO, hCmdsO, hJobsO, ?_⟩
    intro hW
    have hWfD : data.WellFormed surplus := (wellFormedWith_none_iff data).mp hSB.wf
    have hItemsD : items data key = head :: tail := by rw [items, hS.queues]; exact hItems
    have hF0 := finish_nonWait_no_item hWfD hParent hItemsD hFresh hBody (by decide) hFin
    rw [hF0] at hW; cases hW
  · have hDepthLt50 : q.openSources prep.client < 50 := by
      have hEq := wf.sourceDepth prep.client
      omega
    let qInc : QueueData := { q with sourceDepth := put q.sourceDepth prep.client ((get q.sourceDepth prep.client).getD 0 + 1) }
    obtain ⟨paths, hPaths⟩ := mapM_ok_of_total (fun arg => sourcePath p st qInc prep (valueText arg)) cmd.args
      (fun arg _ => sourcePath_ok_of_total inp st qInc prep (valueText arg))
    let files := paths.flatMap Prod.fst
    let errors := paths.filterMap Prod.snd
    let qErr := errors.foldl (fun d msg => error st d prep.client (some cmd) msg) qInc
    have hErrS : StructSame qInc qErr :=
      foldl_structSame errors (fun d msg => error st d prep.client (some cmd) msg) qInc
        (fun d msg => error_structSame st d prep.client (some cmd) msg)
    have hErrCap : qErr.capture = q.capture := by
      have hAux : ∀ (es : List Bytes) (d : QueueData),
          (es.foldl (fun d msg => error st d prep.client (some cmd) msg) d).capture = d.capture := by
        intro es
        induction es with
        | nil => intro d; rfl
        | cons m ms ih => intro d; simp only [List.foldl_cons, ih, error_capture]
      exact hAux errors qInc
    have hQErrQ : qErr.queues = q.queues := hErrS.queues
    have hQErrJ : qErr.jobs = q.jobs := hErrS.jobs
    have hQErrCtx : qErr.contexts = q.contexts := hErrS.contexts
    have hQErrNid : qErr.nextId = q.nextId := hErrS.nextId
    have hQErrCfg : qErr.cfgFinished = q.cfgFinished := hErrS.cfgFinished
    have hGet : get q.queues key = some (head :: tail) := by
      unfold items at hItems
      cases hG : get q.queues key with
      | none => simp [hG] at hItems
      | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
    have hKeyMem : (key, head :: tail) ∈ q.queues :=
      (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
    have hNoSrcAll : sourceJobsCovering q.jobs ((head :: tail).map Item.id) = 0 := by
      apply sourceJobsCovering_eq_zero
      intro j hj b hw hm
      obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
      exact no_sourceJob_in_ready_queue wf (by rw [hItems]; rfl) (by rw [hFresh]; decide) j hj b hw x (by rw [hItems]; exact hx) hxt
    have hDepthTailEq : itemDepth q.jobs head tail = sourceCbsBehind tail := by
      unfold itemDepth; rw [hNoSrcAll, Nat.add_zero]
    have hTotalLt : q.jobs.countP isSourceJob + q.allItems.countP isSourceCompleteCb < M :=
      totalOpenSources_lt hOpenClients hOpenLe hDepthLt50 hPrepClientLt
    have hTailSub : tail.Sublist q.allItems :=
      (List.Sublist.cons head (List.Sublist.refl tail)).trans (sublist_flatMap_of_mem Prod.snd hKeyMem)
    have hCbsLtM : sourceCbsBehind tail < M := by
      have hSubLe : ∀ {xs ys : List Item}, xs.Sublist ys → xs.countP isSourceCompleteCb ≤ ys.countP isSourceCompleteCb := by
        intro xs ys hS
        induction hS with
        | slnil => exact Nat.le_refl _
        | cons _ _ ih => simp only [List.countP_cons]; omega
        | cons_cons _ _ ih => simp only [List.countP_cons]; omega
      have hLe1 : sourceCbsBehind tail ≤ q.allItems.countP isSourceCompleteCb := hSubLe hTailSub
      omega
    have hDepthDec : M - (sourceCbsBehind tail + 1) < M - sourceCbsBehind tail := by omega
    let bound := ElemKey.active (globalTierOf (contextAt q head.context)) (M - sourceCbsBehind tail) 1
      (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
    have hPerm0 : (queueElems M (ctxRankOf hooks rank) q).Perm
        (bound :: queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
      have hP := queueElems_head_drop (M := M) (hooks := hooks) (rank := rank) wf hItems (by rw [hFresh]; decide)
      simpa only [readyHeadElem, hFresh, hBody, hDepthTailEq, bound] using hP
    let failed := !errors.isEmpty
    let verbose := !(clientAt st prep.client).any (·.control) && (cmd.has 'v' || cmd.verbose)
    by_cases hEmpty : files.isEmpty = true
    · let data := sourceCompleted p st qErr prep prep.parent.id failed prep.client
      let disp := if failed then Disposition.error else Disposition.normal
      have hSrcEq : sourceFile p st q prep = .ok (data, disp) := by
        unfold sourceFile
        rw [hCmd]
        simp only [hDepth, ↓reduceIte, Bind.bind, Except.bind, hPaths, hEmpty, Pure.pure, Except.pure,
          data, disp, qErr, qInc, files, errors, failed]
      by_cases hCfg : q.cfgFinished = true
      · obtain ⟨hWfD, hCfgD, hHdD, _⟩ := sourceFile_wf wf hCfg p st prep hParent hBody (by rw [hItems]; rfl) hFresh (data, disp) hSrcEq
        have hNotW : (disp == .wait) = false := by dsimp only [disp]; split <;> rfl
        have hWfDN : data.WellFormed surplus := (wellFormedWith_none_iff data).mp (by simpa [hNotW] using hWfD)
        have hBaseParts : ∃ qBase : QueueData,
            qBase.queues = q.queues ∧ qBase.jobs = q.jobs ∧ qBase.contexts = q.contexts ∧
            qBase.nextId = q.nextId ∧ qBase.cfgFinished = q.cfgFinished ∧ qBase.capture = q.capture ∧
            data = (insertAfter qBase head.id prep.client 0 [.callback (.sourceComplete prep.client)]).1 := by
          let qBase := if !failed then qErr else
            match prep.client with
            | some id => if (clientAt st prep.client).any (·.session.isNone) then setRetval qErr id 1 else qErr
            | none => if p.literalCaller then { qErr with cliSourceFailed := true } else qErr
          have hBaseS : StructSame qErr qBase ∧ qBase.capture = qErr.capture := by
            dsimp only [qBase]
            split
            · exact ⟨StructSame.refl qErr, rfl⟩
            · cases hPC : prep.client with
              | some id =>
                dsimp only
                split
                · unfold setRetval; exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
                · exact ⟨StructSame.refl qErr, rfl⟩
              | none =>
                dsimp only
                split
                · exact ⟨⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, rfl⟩
                · exact ⟨StructSame.refl qErr, rfl⟩
          refine ⟨qBase, hBaseS.1.queues.trans hQErrQ, hBaseS.1.jobs.trans hQErrJ,
            hBaseS.1.contexts.trans hQErrCtx, hBaseS.1.nextId.trans hQErrNid,
            hBaseS.1.cfgFinished.trans hQErrCfg, hBaseS.2.trans hErrCap, ?_⟩
          unfold data sourceCompleted
          have hNotCfg : (!qErr.cfgFinished) = false := by rw [hQErrCfg, hCfg]; rfl
          simp only [hNotCfg, Bool.false_eq_true, ↓reduceIte, hParent, qBase]
          rfl
        obtain ⟨qBase, hBQ, hBJ, hBC, hBN, hBF, hBCap, hDataEq⟩ := hBaseParts
        let cbItem : Item := ⟨q.nextId, .callback (.sourceComplete prep.client), 0, prep.client, .fresh⟩
        have hFindBase : qBase.queues.find? (fun e => e.2.any (·.id == head.id)) = some (key, head :: tail) := by
          rw [hBQ]
          cases hf : q.queues.find? (fun e => e.2.any (·.id == head.id)) with
          | none =>
            have hAny : (head :: tail).any (·.id == head.id) = true := by simp
            have hN := List.find?_eq_none.mp hf (key, head :: tail) hKeyMem
            dsimp only at hN; rw [hAny] at hN; exact (hN rfl).elim
          | some e =>
            have hEMem := List.mem_of_find?_eq_some hf
            have hEAny : e.2.any (·.id == head.id) = true := by simpa using List.find?_some hf
            obtain ⟨x, hx, hXId⟩ := List.any_eq_true.mp hEAny
            by_cases hEq : e = (key, head :: tail)
            · rw [hEq]
            · exact (flatMap_nodup_disjoint wf.queueKeys wf.distinct hEMem hKeyMem hEq hx (List.mem_cons_self ..) (beq_iff_eq.mp hXId)).elim
        have hSpanHead : (head :: tail).span (·.id != head.id) = ([], head :: tail) := by
          simp [List.span, List.span.loop]
        have hDataQueues : data.queues = put q.queues key (head :: cbItem :: tail) := by
          rw [hDataEq]; unfold insertAfter
          rw [hFindBase]
          simp [setItems, mkItems, hBQ, hBN, hSpanHead, cbItem]
        have hDataItems : items data key = head :: cbItem :: tail := by
          rw [items, hDataQueues, get_put_same]; rfl
        have hDataCtx : data.contexts = q.contexts := by rw [hDataEq]; unfold insertAfter; split <;> simp [setItems, mkItems, hBC]
        have hDataJobs : data.jobs = q.jobs := by rw [hDataEq]; unfold insertAfter; split <;> simp [setItems, mkItems, hBJ]
        have hDataCap : data.capture = q.capture := by rw [hDataEq]; unfold insertAfter; split <;> simp [setItems, mkItems, hBCap]
        have hDataNid : data.nextId = q.nextId + 1 := by
          rw [hDataEq]; unfold insertAfter; rw [hFindBase]; simp [setItems, mkItems, hBN]
        have hDataSubItems : ∀ it ∈ data.allItems, it ∈ q.allItems ∨ it = cbItem := by
          intro it hit
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          rw [hDataQueues] at hE
          rcases put_mem_nodup q.queues wf.queueKeys key (head :: cbItem :: tail) e hE with rfl | ⟨hOld, _⟩
          · rcases List.mem_cons.mp hIt with hEq1 | h1
            · rw [hEq1]
              exact Or.inl (List.mem_flatMap.mpr ⟨(key, head :: tail), hKeyMem, List.mem_cons_self ..⟩)
            · rcases List.mem_cons.mp h1 with hEq2 | h2
              · exact Or.inr hEq2
              · exact Or.inl (List.mem_flatMap.mpr ⟨(key, head :: tail), hKeyMem, List.mem_cons_of_mem head h2⟩)
          · exact Or.inl (List.mem_flatMap.mpr ⟨e, hOld, hIt⟩)
        have hDataPerm : (queueElems M (ctxRankOf hooks rank) data).Perm
            (.active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
                (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
              .callback :: queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
          have hP := queueElems_insertAfter_sourceComplete_head (M := M) (hooks := hooks) (rank := rank)
            wf prep.client prep.client hItems hFresh hBody
          have hEqElems : queueElems M (ctxRankOf hooks rank) data =
              queueElems M (ctxRankOf hooks rank) (insertAfter q head.id prep.client 0 [.callback (.sourceComplete prep.client)]).1 := by
            have hFindQ : q.queues.find? (fun e => e.2.any (·.id == head.id)) = some (key, head :: tail) := by
              rw [← hBQ]; exact hFindBase
            have hQ2 : (insertAfter q head.id prep.client 0 [.callback (.sourceComplete prep.client)]).1.queues =
                put q.queues key (head :: cbItem :: tail) := by
              unfold insertAfter; rw [hFindQ]; simp [setItems, mkItems, hSpanHead, cbItem]
            have hC2 : (insertAfter q head.id prep.client 0 [.callback (.sourceComplete prep.client)]).1.contexts = q.contexts := by
              unfold insertAfter; rw [hFindQ]; rfl
            have hJ2 : (insertAfter q head.id prep.client 0 [.callback (.sourceComplete prep.client)]).1.jobs = q.jobs := by
              unfold insertAfter; rw [hFindQ]; rfl
            unfold queueElems
            rw [hDataQueues, hQ2, hDataJobs, hJ2]
            congr 1
            · apply flatMap_congr; intro e _
              exact queueListElems_congr
                (fun _ _ _ _ _ _ => by unfold itemDepth; rw [hDataJobs, hJ2])
                (fun _ _ _ _ => ⟨by unfold contextAt; rw [hDataCtx, hC2], by unfold contextAt; rw [hDataCtx, hC2]⟩)
            · apply List.map_congr_left; intro j _
              exact jobElem_congr ⟨by unfold contextAt; rw [hDataCtx, hC2], by unfold contextAt; rw [hDataCtx, hC2]⟩
                (fun _ _ _ => by unfold suffixAfterItem; rw [hDataQueues, hQ2])
                (fun _ _ => by unfold sourceJobDepth suffixAfterItem; rw [hDataQueues, hQ2])
          rw [hEqElems]; exact hP
        have hBelowData : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) data)
            (queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
          refine ⟨[.active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
              (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1, .callback],
            queueElems M (ctxRankOf hooks rank) (setItems q key tail), ?_, List.Sublist.refl _, hDataPerm⟩
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact elemLt_active_depth hDepthDec _ 1 1 _ _ _ _ 1 1
          · exact elemLt_callback_active ..
        have hCbData : CtxBound data := by
          refine ⟨fun e he => by rw [hDataCtx] at he; rw [hDataNid]; exact Nat.lt_succ_of_lt (cb.keys e he),
            fun it hit => ?_⟩
          rw [hDataNid]
          rcases hDataSubItems it hit with hOld | rfl
          · exact Nat.lt_succ_of_lt (cb.items it hOld)
          · exact Nat.zero_lt_succ _
        have hOpenData : ∀ k, data.openSources k = q.openSources k + (if prep.client == k then 1 else 0) := fun k => by
          unfold QueueData.openSources QueueData.allItems
          rw [hDataJobs, hDataQueues]
          obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm q.queues (fun xs => xs) key (head :: tail) (head :: cbItem :: tail) hGet
          change q.jobs.countP (sourceJobFor k) + ((put q.queues key (head :: cbItem :: tail)).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
            q.jobs.countP (sourceJobFor k) + (q.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k) + (if prep.client == k then 1 else 0)
          have hCount : ((put q.queues key (head :: cbItem :: tail)).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
              (q.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k) + (if prep.client == k then 1 else 0) := by
            rw [hP2.countP_eq, hP1.countP_eq]
            simp only [List.cons_append, List.countP_cons, sourceCallbackFor, cbItem]
            by_cases hEq : (prep.client == k) = true <;> simp [hEq] <;> omega
          rw [hCount]; omega
        have hSufData : suffixAfterItem data.queues prep.parent.id = cbItem :: tail := by
          rw [hParent]
          have hMemD : (key, head :: cbItem :: tail) ∈ data.queues :=
            (get_eq_some_iff_mem data.queues hWfDN.queueKeys key _).mp (by rw [hDataQueues, get_put_same])
          exact suffixAfterItem_of_mem ((wellFormedWith_none_iff data).mpr hWfDN) hMemD (pre := []) rfl
        have hNoHookBound : (contextAt data prep.parent.context).noHooks = false →
            ∀ c, ElemLt (.active 1
              (M - (sourceCbsBehind (suffixAfterItem data.queues prep.parent.id) +
                sourceJobsCovering data.jobs ((suffixAfterItem data.queues prep.parent.id).map Item.id)))
              1 hooks.length (cmdBlockDepth c) 1) bound ∧
              ∀ r < hooks.length, ElemLt (.active 1
                (M - (sourceCbsBehind (suffixAfterItem data.queues prep.parent.id) +
                  sourceJobsCovering data.jobs ((suffixAfterItem data.queues prep.parent.id).map Item.id)))
                1 r (cmdBlockDepth c) 1) bound := by
          intro hNH c
          have hNH0 : (contextAt q head.context).noHooks = false := by
            simpa [contextAt, hDataCtx, hParent] using hNH
          have hGT : globalTierOf (contextAt q head.context) = 1 := by unfold globalTierOf; rw [hNH0]; rfl
          have hSufCbs : sourceCbsBehind (suffixAfterItem data.queues prep.parent.id) = sourceCbsBehind tail + 1 := by
            rw [hSufData]; unfold sourceCbsBehind; simp only [List.countP_cons, isSourceCompleteCb, cbItem, ↓reduceIte]
          have hDepthLt : M - (sourceCbsBehind (suffixAfterItem data.queues prep.parent.id) +
              sourceJobsCovering data.jobs ((suffixAfterItem data.queues prep.parent.id).map Item.id)) <
              M - sourceCbsBehind tail := by rw [hSufCbs]; omega
          refine ⟨?_, fun r _ => ?_⟩
          · dsimp only [bound]; rw [hGT]; exact elemLt_active_depth hDepthLt 1 1 1 _ _ _ _ 1 1
          · dsimp only [bound]; rw [hGT]; exact elemLt_active_depth hDepthLt 1 1 1 _ _ _ _ 1 1
        have hNoErrData : NoClientlessParseError data := fun it hit msg hB => by
          rw [hDataCap]
          rcases hDataSubItems it hit with hOld | rfl
          · exact hNoErr it hOld msg hB
          · cases hB
        have hCmdsData : ∀ it ∈ data.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt data it.context) c := by
          intro it hit c hB
          rcases hDataSubItems it hit with hOld | rfl
          · have hC : contextAt data it.context = contextAt q it.context := by unfold contextAt; rw [hDataCtx]
            rw [hC]; exact hCmds it hOld c hB
          · cases hB
        have hJobsData : ∀ j ∈ data.jobs, JobOk p hooks calls data j := by
          intro j hj
          have hjQ : j ∈ q.jobs := hDataJobs ▸ hj
          obtain ⟨hJC, hJS⟩ := hJobs j hjQ
          have hCtxEq : ∀ id, contextAt data id = contextAt q id := fun id => by unfold contextAt; rw [hDataCtx]
          refine ⟨fun v hv => by rw [hCtxEq]; exact hJC v hv,
            fun b hb => ⟨(hJS b hb).1, fun it hit hItId => ?_⟩⟩
          rcases hDataSubItems it hit with hOld | rfl
          · rw [hCtxEq, hCtxEq]; exact (hJS b hb).2 it hOld hItId
          · exfalso
            obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wf.sourceJobs j hjQ b hb
            have hTLt := wf.idBound t (List.mem_flatMap.mpr ⟨e, hE, hT⟩)
            have hCbId : cbItem.id = q.nextId := rfl
            omega
        obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) disp
        obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
          finish_below_and_inv hPerm0 hWfD hCbData hRankLt hSt inp.hookBodies hParent hDataItems hFresh hBody
            (elemLt_cont_active ..) (elemLt_callback_active ..) hNoHookBound hBelowData hNoErrData hCmdsData hJobsData hFin
        have hSurplus : sourceFileSurplus q prep disp surplus = surplus := by simp [sourceFileSurplus, hCfg]
        refine ⟨data, disp, out, hSrcEq, hFin, ?_, hSurplus.symm ▸ hWfO, hCfgO.trans hCfgD, hCapO.trans hDataCap, hCbO,
          fun cid hP => ?_, fun k => ?_, hNoErrO, hCmdsO, hJobsO, ?_⟩
        · simpa only [QueuePhaseLt, hCfg, ↓reduceIte, hSurplus, and_true] using hM
        · rw [hOpenO, hOpenData] at hP
          by_cases hEq : (prep.client == some cid) = true
          · exact hPrepClientLt cid (beq_iff_eq.mp hEq)
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hP
            exact hOpenClients cid hP
        · rw [hOpenO, hOpenData]
          by_cases hEq : (prep.client == k) = true
          · have hk := beq_iff_eq.mp hEq; subst hk; simp only [hEq, ↓reduceIte]; omega
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hOpenLe k
        · intro hW
          have hF0 := finish_nonWait_no_item hWfDN hParent hDataItems hFresh hBody (by dsimp only [disp]; split <;> decide) hFin
          rw [hF0] at hW; cases hW
      · have startup : q.cfgFinished = false := by cases phase : q.cfgFinished <;> simp_all
        have hDataS : StructSame qInc data := by
          dsimp only [data]
          have phase : qErr.cfgFinished = false := hQErrCfg.trans startup
          simpa only [sourceCompleted, phase, Bool.not_false, ↓reduceIte] using hErrS
        have hDataCap : data.capture = q.capture := by
          have phase : qErr.cfgFinished = false := hQErrCfg.trans startup
          simpa only [data, sourceCompleted, phase, Bool.not_false, ↓reduceIte] using hErrCap
        have hSurplus : sourceFileSurplus q prep disp surplus = addSourceSurplus surplus prep.client := by
          simp only [sourceFileSurplus, startup, true_and, Nat.lt_of_not_ge hDepth, disp]
          split <;> rfl
        obtain ⟨hWfD, hCfgD, _, _⟩ := sourceFile_wf_phase wf p st prep hParent hBody (by rw [hItems]; rfl) hFresh (data, disp) hSrcEq
        have hNotW : (disp == .wait) = false := by dsimp only [disp]; split <;> rfl
        have hWfDN : data.WellFormed (sourceFileSurplus q prep disp surplus) :=
          (wellFormedWith_none_iff data).mp (by simpa only [hNotW, Bool.false_eq_true, ↓reduceIte] using hWfD)
        have hItemsD : items data key = head :: tail := by unfold items; rw [hDataS.queues]; exact hItems
        have hCbD : CtxBound data := (show CtxBound qInc from ⟨cb.keys, cb.items⟩).of_structSame hDataS
        have hAllD : data.allItems = q.allItems := by unfold QueueData.allItems; rw [hDataS.queues]
        have hJobsD : ∀ j ∈ data.jobs, JobOk p hooks calls data j := by
          intro j hj
          have same (id : Nat) : contextAt data id = contextAt q id := by unfold contextAt; rw [hDataS.contexts]
          obtain ⟨jc, js⟩ := hJobs j (hDataS.jobs ▸ hj)
          exact ⟨fun v hv => by rw [same]; exact jc v hv, fun b hb =>
            ⟨(js b hb).1, fun it hit hid => by rw [same, same]; exact (js b hb).2 it (hAllD ▸ hit) hid⟩⟩
        have hCmdsD : ∀ it ∈ data.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt data it.context) c := by
          intro it hit c body
          have same : contextAt data it.context = contextAt q it.context := by unfold contextAt; rw [hDataS.contexts]
          rw [same]; exact hCmds it (hAllD ▸ hit) c body
        have hNoErrD : NoClientlessParseError data := fun it hit msg body => by
          rw [hDataCap]; exact hNoErr it (hAllD ▸ hit) msg body
        have hOpenD k : data.openSources k = q.openSources k := by
          unfold QueueData.openSources; rw [hDataS.jobs, hAllD]
        obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) disp
        have reflBelow : StepBelow (surplus := sourceFileSurplus q prep disp surplus) p hooks calls M rank
            (if disp == .wait then some prep.parent.id else none)
            (.active (globalTierOf (contextAt data head.context)) (M - itemDepth data.jobs head tail) 1
              (ctxRankOf hooks rank (contextAt data head.context)) (cmdBlockDepth cmd) 1) data data := by
          simp only [hNotW, Bool.false_eq_true, ↓reduceIte]
          exact stepBelow_refl ((wellFormedWith_none_iff data).mpr hWfDN) hCbD
        obtain ⟨_, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
          finish_of_stepBelow hWfDN hCbD hRankLt hSt inp.hookBodies hParent hCmd hItemsD hFresh hBody
            hNoErrD hCmdsD hJobsD reflBelow (by rw [hItemsD]; rfl) hFin
        refine ⟨data, disp, out, hSrcEq, hFin, ?_, hWfO, hCfgO.trans hCfgD, hCapO.trans hDataCap, hCbO,
          fun cid hPos => hOpenClients cid ((hOpenO _).trans (hOpenD _) ▸ hPos),
          fun k => (hOpenO k).trans (hOpenD k) ▸ hOpenLe k, hNoErrO, hCmdsO, hJobsO, ?_⟩
        · simp only [QueuePhaseLt, startup, Bool.false_eq_true, ↓reduceIte]
          apply Or.inl
          exact startupReadBudget_increase hPrepClientLt (wf.startupReadBudget_below (Nat.lt_of_not_ge hDepth))
            (fun k => by simp [finish_jobs hFin, hDataS.jobs, hSurplus, qInc, addSourceSurplus, Nat.add_assoc])
        · intro hW
          have nonWait : disp ≠ .wait := by dsimp only [disp]; split <;> decide
          rw [finish_nonWait_no_item hWfDN hParent hItemsD hFresh hBody nonWait hFin] at hW
          cases hW
    · let batch : SourceBatch := ⟨files, prep.parent.id, cmd.has 'n', verbose, failed⟩
      let data := (enqueueJob qErr prep false (.source batch)).1
      let jNew : Job := ⟨qErr.nextId, prep, false, .source batch⟩
      have hSrcEq : sourceFile p st q prep = .ok (data, .wait) := by
        unfold sourceFile
        rw [hCmd]
        simp only [hDepth, ↓reduceIte, Bind.bind, Except.bind, hPaths, hEmpty, Bool.false_eq_true, Pure.pure, Except.pure,
          data, batch, qErr, qInc, files, errors, failed, verbose, enqueueJob]
      obtain ⟨hWfD, hCfgD, _, _⟩ := sourceFile_wf_phase wf p st prep hParent hBody (by rw [hItems]; rfl) hFresh (data, .wait) hSrcEq
      have hSurplus : sourceFileSurplus q prep .wait surplus = surplus := by simp [sourceFileSurplus]
      change data.WellFormedWith _ (sourceFileSurplus q prep .wait surplus) at hWfD
      rw [hSurplus] at hWfD
      have hWfD' : data.WellFormedWith (some prep.parent.id) surplus := by simpa using hWfD
      have hDataQ : data.queues = q.queues := hQErrQ
      have hDataCtx : data.contexts = q.contexts := hQErrCtx
      have hDataCap : data.capture = q.capture := hErrCap
      have hDataNid : data.nextId = q.nextId + 1 := by simp [data, enqueueJob, hQErrNid]
      have hDataJobs : data.jobs = q.jobs ++ [jNew] := by simp [data, enqueueJob, hQErrJ, jNew]
      have hDataItems : items data key = head :: tail := by rw [items, hDataQ]; exact hItems
      have hDataPerm : (queueElems M (ctxRankOf hooks rank) data).Perm
          (.active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
              (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1 ::
            jobElem M (ctxRankOf hooks rank) data jNew ::
            queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
        let dataStd := (enqueueJob q prep false (.source batch)).1
        let jStd : Job := ⟨q.nextId, prep, false, .source batch⟩
        have hP := queueElems_enqueueJob_source (M := M) (hooks := hooks) (rank := rank) wf prep batch hItems hFresh hBody (by simp [batch, hParent])
        have hJStd : jNew = jStd := by simp [jNew, jStd, hQErrNid]
        have hStdQ : dataStd.queues = q.queues := rfl
        have hStdCtx : dataStd.contexts = q.contexts := rfl
        have hStdJobs : dataStd.jobs = q.jobs ++ [jStd] := rfl
        have hEqElems : queueElems M (ctxRankOf hooks rank) data = queueElems M (ctxRankOf hooks rank) dataStd := by
          unfold queueElems
          rw [hDataQ, hStdQ, hDataJobs, hStdJobs, hJStd]
          congr 1
          · apply flatMap_congr; intro e _
            exact queueListElems_congr
              (fun _ _ _ _ _ _ => by unfold itemDepth; rw [hDataJobs, hStdJobs, hJStd])
              (fun _ _ _ _ => ⟨by unfold contextAt; rw [hDataCtx, hStdCtx], by unfold contextAt; rw [hDataCtx, hStdCtx]⟩)
          · apply List.map_congr_left; intro j _
            exact jobElem_congr ⟨by unfold contextAt; rw [hDataCtx, hStdCtx], by unfold contextAt; rw [hDataCtx, hStdCtx]⟩
              (fun _ _ _ => by unfold suffixAfterItem; rw [hDataQ, hStdQ])
              (fun _ _ => by unfold sourceJobDepth suffixAfterItem; rw [hDataQ, hStdQ])
        have hJEq : jobElem M (ctxRankOf hooks rank) data jNew = jobElem M (ctxRankOf hooks rank) dataStd jStd := by
          rw [hJStd]
          exact jobElem_congr ⟨by unfold contextAt; rw [hDataCtx, hStdCtx], by unfold contextAt; rw [hDataCtx, hStdCtx]⟩
            (fun _ _ _ => by unfold suffixAfterItem; rw [hDataQ, hStdQ])
            (fun _ _ => by unfold sourceJobDepth suffixAfterItem; rw [hDataQ, hStdQ])
        rw [hEqElems, hJEq]; exact hP
      have hJobLt : ElemLt (jobElem M (ctxRankOf hooks rank) data jNew) bound := by
        have hSuf : suffixAfterItem data.queues head.id = tail := by
          unfold suffixAfterItem; rw [hDataQ]
          exact suffixAfterItem_of_mem ((wellFormedWith_none_iff q).mpr wf) hKeyMem (pre := []) rfl
        have hJobD : sourceJobDepth data batch = sourceCbsBehind tail := by
          unfold sourceJobDepth; simp only [batch, hParent, hSuf]
        have hCtxEq : contextAt data prep.parent.context = contextAt q head.context := by
          unfold contextAt; rw [hDataCtx, hParent]
        unfold jobElem
        dsimp only [jNew]
        rw [hJobD, hCtxEq]
        exact elemLt_active_subtier (by omega : 0 < 1) _ _ _ _ _ _ 0 1
      have hBelowData : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) data)
          (queueElems M (ctxRankOf hooks rank) (setItems q key tail)) := by
        refine ⟨[.active (globalTierOf (contextAt q head.context)) (M - (sourceCbsBehind tail + 1)) 1
            (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1,
            jobElem M (ctxRankOf hooks rank) data jNew],
          queueElems M (ctxRankOf hooks rank) (setItems q key tail), ?_, List.Sublist.refl _, hDataPerm⟩
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact elemLt_active_depth hDepthDec _ 1 1 _ _ _ _ 1 1
        · exact hJobLt
      have hCbData : CtxBound data :=
        ⟨fun e he => by rw [hDataCtx] at he; rw [hDataNid]; exact Nat.lt_succ_of_lt (cb.keys e he),
         fun it hit => by rw [hDataNid]; exact Nat.lt_succ_of_lt (cb.items it (by unfold QueueData.allItems at hit ⊢; rw [hDataQ] at hit; exact hit))⟩
      have hOpenData : ∀ k, data.openSources k = q.openSources k + (if prep.client == k then 1 else 0) := fun k => by
        unfold QueueData.openSources QueueData.allItems
        rw [hDataJobs, hDataQ, List.countP_append, List.countP_singleton]
        have hJF : sourceJobFor k jNew = (prep.client == k) := rfl
        rw [hJF]; omega
      have hNoHookBound : (contextAt data prep.parent.context).noHooks = false →
          ∀ c, ElemLt (.active 1
            (M - (sourceCbsBehind (suffixAfterItem data.queues prep.parent.id) +
              sourceJobsCovering data.jobs ((suffixAfterItem data.queues prep.parent.id).map Item.id)))
            1 hooks.length (cmdBlockDepth c) 1) bound ∧
            ∀ r < hooks.length, ElemLt (.active 1
              (M - (sourceCbsBehind (suffixAfterItem data.queues prep.parent.id) +
                sourceJobsCovering data.jobs ((suffixAfterItem data.queues prep.parent.id).map Item.id)))
              1 r (cmdBlockDepth c) 1) bound := by
        intro hNH c
        have hNH0 : (contextAt q head.context).noHooks = false := by
          simpa [contextAt, hDataCtx, hParent] using hNH
        have hGT : globalTierOf (contextAt q head.context) = 1 := by unfold globalTierOf; rw [hNH0]; rfl
        have hRank : ctxRankOf hooks rank (contextAt q head.context) = hooks.length + 1 := by
          unfold ctxRankOf; rw [hNH0]; rfl
        have hSuf : suffixAfterItem data.queues prep.parent.id = tail := by
          unfold suffixAfterItem; rw [hDataQ, hParent]
          exact suffixAfterItem_of_mem ((wellFormedWith_none_iff q).mpr wf) hKeyMem (pre := []) rfl
        have hLe : M - (sourceCbsBehind (suffixAfterItem data.queues prep.parent.id) +
            sourceJobsCovering data.jobs ((suffixAfterItem data.queues prep.parent.id).map Item.id)) ≤
            M - sourceCbsBehind tail := by rw [hSuf]; omega
        refine ⟨?_, fun r hr => ?_⟩
        · dsimp only [bound]; rw [hGT, hRank]
          exact elemLt_active_le_depth_lt_rank hLe (Nat.lt_succ_self _)
        · dsimp only [bound]; rw [hGT, hRank]
          exact elemLt_active_le_depth_lt_rank hLe (Nat.lt_succ_of_lt hr)
      have hAllEq : data.allItems = q.allItems := by unfold QueueData.allItems; rw [hDataQ]
      have hNoErrData : NoClientlessParseError data := fun it hit msg hB => by
        rw [hDataCap]; exact hNoErr it (hAllEq ▸ hit) msg hB
      have hCmdsData : ∀ it ∈ data.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt data it.context) c := by
        intro it hit c hB
        have hC : contextAt data it.context = contextAt q it.context := by unfold contextAt; rw [hDataCtx]
        rw [hC]; exact hCmds it (hAllEq ▸ hit) c hB
      have hJobsData : ∀ j ∈ data.jobs, JobOk p hooks calls data j := by
        intro j hj
        rw [hDataJobs] at hj
        have hCtxEq : ∀ id, contextAt data id = contextAt q id := fun id => by unfold contextAt; rw [hDataCtx]
        rcases List.mem_append.mp hj with hOld | hNew
        · obtain ⟨hJC, hJS⟩ := hJobs j hOld
          exact ⟨fun v hv => by rw [hCtxEq]; exact hJC v hv,
            fun b hb => ⟨(hJS b hb).1, fun it hit hId => by rw [hCtxEq, hCtxEq]; exact (hJS b hb).2 it (hAllEq ▸ hit) hId⟩⟩
        · simp only [List.mem_singleton] at hNew; subst hNew
          refine ⟨(fun _ h => by cases h), fun b hb => ⟨rfl, fun it hit hItId => ?_⟩⟩
          have hB : b = batch := Work.source.inj hb |>.symm
          have hItEqHead : it = head := by
            have hInQ := hAllEq ▸ hit
            have hHdInQ : head ∈ q.allItems := List.mem_flatMap.mpr ⟨(key, head :: tail), hKeyMem, List.mem_cons_self ..⟩
            have hIdEq : it.id = head.id := hItId.trans (by rw [hB]; simp [batch, hParent])
            have h1 := itemAt_eq_some_of_mem q wf.distinct hInQ
            have h2 := itemAt_eq_some_of_mem q wf.distinct hHdInQ
            rw [hIdEq] at h1
            exact Option.some.inj (h1.symm.trans h2)
          rw [hItEqHead, hParent]; exact ⟨rfl, rfl⟩
      obtain ⟨out, hFin⟩ := finish_ok_of_total inp.hooksWellTyped inp.expandTotal inp.eventFilterTotal hSt data key prep (p.metadata cmd.name) .wait
      obtain ⟨hM, hWfO, hCfgO, hCapO, hCbO, hOpenO, hNoErrO, hCmdsO, hJobsO⟩ :=
        finish_below_and_inv hPerm0 hWfD hCbData hRankLt hSt inp.hookBodies hParent hDataItems hFresh hBody
          (elemLt_cont_active ..) (elemLt_callback_active ..) hNoHookBound hBelowData hNoErrData hCmdsData hJobsData hFin
      refine ⟨data, .wait, out, hSrcEq, hFin, ?_, hSurplus.symm ▸ hWfO, hCfgO.trans hCfgD, hCapO.trans hDataCap, hCbO,
        fun cid hP => ?_, fun k => ?_, hNoErrO, hCmdsO, hJobsO, ?_⟩
      · cases hCfg : q.cfgFinished with
        | true => simpa only [QueuePhaseLt, hCfg, ↓reduceIte, hSurplus, and_true] using hM
        | false =>
          simp only [QueuePhaseLt, Bool.false_eq_true, ↓reduceIte]
          apply Or.inl
          exact startupReadBudget_increase hPrepClientLt (wf.startupReadBudget_below (Nat.lt_of_not_ge hDepth))
            (fun k => by
              rw [finish_jobs hFin, hDataJobs, hSurplus, List.countP_append, List.countP_singleton]
              change _ + _ = _ + _ + _
              have hJF : sourceJobFor k jNew = (prep.client == k) := rfl
              rw [hJF]
              omega)
      · rw [hOpenO, hOpenData] at hP
        by_cases hEq : (prep.client == some cid) = true
        · exact hPrepClientLt cid (beq_iff_eq.mp hEq)
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hP
          exact hOpenClients cid hP
      · rw [hOpenO, hOpenData]
        by_cases hEq : (prep.client == k) = true
        · have hk := beq_iff_eq.mp hEq; subst hk; simp only [hEq, ↓reduceIte]; omega
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hOpenLe k
      · intro _ k hNe
        have hNoAfter : (p.metadata cmd.name).afterHook = false :=
          inp.waitNoAfterHook cmd.name (by change cmdNameStr cmd ∈ _; rw [hName]; simp)
        exact (finish_wait_other_queues hWfD' hParent hDataItems hNoAfter hFin k hNe).trans (by unfold items; rw [hDataQ])

theorem sourceFile_step {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop} {rank : Bytes → Nat} {maxClients : Nat}
    (inp : TermInputs StateOk p tree hooks calls)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    {st : State} (hSt : StateOk st) {q : QueueData} {key : Option Nat} {prep : Prepared}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormed surplus) (hCfg : q.cfgFinished = true) (cb : CtxBound q)
    (hOpenClients : ∀ cid, q.openSources (some cid) > 0 → cid < maxClients)
    (hOpenLe : ∀ k, q.openSources k ≤ 50)
    (hPrepClientLt : ∀ cid, prep.client = some cid → cid < maxClients)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd) (hName : cmdNameStr cmd = "source-file")
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j) :
    let M := 50 * (maxClients + 1)
    ∃ data disp out, sourceFile p st q prep = .ok (data, disp) ∧
      finish p st data key prep (p.metadata cmd.name) disp = .ok out ∧
      MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
      out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
      CtxBound out ∧
      (∀ cid, out.openSources (some cid) > 0 → cid < maxClients) ∧
      (∀ k, out.openSources k ≤ 50) ∧
      NoClientlessParseError out ∧
      (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
      (∀ j ∈ out.jobs, JobOk p hooks calls out j) ∧
      ((itemAt out head.id).any (·.phase == .waiting) = true → ∀ k, k ≠ key → items out k = items q k) := by
  have step := sourceFile_step_phase inp hRankLt hSt wf cb hOpenClients hOpenLe hPrepClientLt
    hParent hCmd hName hItems hFresh hBody hNoErr hCmds hJobs
  simpa [sourceFileSurplus, QueuePhaseLt, hCfg] using step

end Tmuxspec.Server.Queue
