import Tmuxspec.Server.QueueWfHooks

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem enqueueJob_wf {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {item : Item}
    {cmd : Command} (prep : Prepared) (background : Bool) (work : Work)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (notSource : ∀ b, work ≠ .source b) :
    let (next, disp) := enqueueJob q prep background work
    next.WellFormedWith (if disp == .wait then some prep.parent.id else none) surplus ∧
    next.cfgFinished = q.cfgFinished ∧ (items next key).head? = some item ∧
    (disp ≠ .wait → item.phase = .fresh) := by
  obtain ⟨entry, he, _, hEHead, _, hMem⟩ := head_pending_mem wf hHead
  have hNotRef := fresh_not_waitRef wf hMem hFresh
  have hHasCtx : (get q.contexts prep.parent.context).isSome = true := by
    rw [hParent]
    exact wf.contexts item hMem cmd hBody
  cases background with
  | true =>
    have hWf : ({ q with nextId := q.nextId + 1, jobs := q.jobs ++ [⟨q.nextId, prep, true, work⟩] } : QueueData).WellFormed surplus := by
      refine ⟨wf.distinct, wf.contexts, wf.waiters, ?_, ?_, wf.events, wf.queueKeys, wf.channelKeys,
        fun x hx => Nat.lt_succ_of_lt (wf.idBound x hx), ?_, ?_, ?_, wf.tailFresh, wf.nonFreshCommand,
        ?_, ?_⟩
      · intro j hj hbg
        rcases List.mem_append.mp hj with hOld | hNew
        · exact wf.foreground j hOld hbg
        · simp only [List.mem_singleton] at hNew; subst hNew; simp at hbg
      · intro owner
        rw [wf.sourceDepth]
        unfold QueueData.openSources
        have hFalse : sourceJobFor owner ⟨q.nextId, prep, true, work⟩ = false := by
          cases hw : work with
          | source b => exact (notSource b hw).elim
          | _ => rfl
        simp [QueueData.allItems, List.countP_append, hFalse]
      · rw [List.map_append, List.map_singleton]
        refine List.nodup_append.mpr ⟨wf.jobIds, by simp, ?_⟩
        intro a ha b hb eq
        subst eq
        simp only [List.mem_singleton] at hb
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        have := wf.jobBound j hj
        omega
      · intro j hj
        rcases List.mem_append.mp hj with hOld | hNew
        · exact Nat.lt_succ_of_lt (wf.jobBound j hOld)
        · simp only [List.mem_singleton] at hNew; subst hNew; exact Nat.lt_succ_self _
      · intro j hj hbg
        rcases List.mem_append.mp hj with hOld | hNew
        · exact wf.jobContexts j hOld hbg
        · simp only [List.mem_singleton] at hNew; subst hNew; simp at hbg
      · have : ({ q with nextId := q.nextId + 1, jobs := q.jobs ++ [⟨q.nextId, prep, true, work⟩] } : QueueData).waitRefs = q.waitRefs := by
          simp [QueueData.waitRefs, List.filter_append]
        rw [this]
        exact wf.uniqueWaits
      · intro j hj b hw
        rcases List.mem_append.mp hj with hOld | hNew
        · exact wf.sourceJobs j hOld b hw
        · simp only [List.mem_singleton] at hNew; subst hNew; exact (notSource b hw).elim
    exact ⟨(wellFormedWith_none_iff _).mpr hWf, rfl, hHead, fun _ => hFresh⟩
  | false =>
    let next : QueueData := { q with nextId := q.nextId + 1, jobs := q.jobs ++ [⟨q.nextId, prep, false, work⟩] }
    have hWf : next.WellFormedWith (some prep.parent.id) surplus := by
      refine ⟨wf.distinct, wf.contexts, ?_, ?_, ?_, ?_, wf.queueKeys, wf.channelKeys,
        fun x hx => Nat.lt_succ_of_lt (wf.idBound x hx), ?_, ?_, ?_, wf.tailFresh, wf.nonFreshCommand,
        ?_, ?_, ?_⟩
      · intro name ch hg id hid
        obtain ⟨x, hat, hW⟩ := wf.waiters name ch hg id hid
        exact ⟨x, hat, Or.inl hW⟩
      · intro j hj hbg
        rcases List.mem_append.mp hj with hOld | hNew
        · obtain ⟨x, hat, hW⟩ := wf.foreground j hOld hbg
          exact ⟨x, hat, Or.inl hW⟩
        · simp only [List.mem_singleton] at hNew; subst hNew
          exact ⟨item, by rw [hParent]; exact itemAt_eq_some_of_mem q wf.distinct hMem, Or.inr (by rw [hParent])⟩
      · intro owner
        rw [wf.sourceDepth]
        unfold QueueData.openSources
        have hFalse : sourceJobFor owner ⟨q.nextId, prep, false, work⟩ = false := by
          cases hw : work with
          | source b => exact (notSource b hw).elim
          | _ => rfl
        simp [next, QueueData.allItems, List.countP_append, hFalse]
      · intro w hw
        obtain ⟨x, hat, hW⟩ := wf.events w hw
        exact ⟨x, hat, Or.inl hW⟩
      · rw [List.map_append, List.map_singleton]
        refine List.nodup_append.mpr ⟨wf.jobIds, by simp, ?_⟩
        intro a ha b hb eq
        subst eq
        simp only [List.mem_singleton] at hb
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
        have := wf.jobBound j hj
        omega
      · intro j hj
        rcases List.mem_append.mp hj with hOld | hNew
        · exact Nat.lt_succ_of_lt (wf.jobBound j hOld)
        · simp only [List.mem_singleton] at hNew; subst hNew; exact Nat.lt_succ_self _
      · intro j hj hbg
        rcases List.mem_append.mp hj with hOld | hNew
        · exact wf.jobContexts j hOld hbg
        · simp only [List.mem_singleton] at hNew; subst hNew; exact hHasCtx
      · have hPermW : next.waitRefs.Perm (q.waitRefs ++ [prep.parent.id]) := by
          unfold QueueData.waitRefs
          simp only [next, List.filter_append, List.filter_cons, Bool.not_false, ↓reduceIte,
            List.filter_nil, List.map_append, List.map_cons, List.map_nil]
          have p1 : (q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ++
              ((q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++ [prep.parent.id]) ++
              q.eventWaiters.map EventWaiter.item).Perm
              ((q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ++
                (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id)) ++
                (q.eventWaiters.map EventWaiter.item ++ [prep.parent.id])) := by
            simpa [List.append_assoc] using
              List.Perm.append_left (q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ++
                (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id))
                (List.perm_append_comm (l₁ := [prep.parent.id]) (l₂ := q.eventWaiters.map EventWaiter.item))
          simpa [List.append_assoc] using p1
        apply hPermW.symm.nodup
        refine List.nodup_append.mpr ⟨wf.uniqueWaits, by simp, ?_⟩
        intro a ha b hb eq
        subst eq
        simp only [List.mem_singleton] at hb
        rw [hb, hParent] at ha
        exact hNotRef ha
      · intro j hj b hw
        rcases List.mem_append.mp hj with hOld | hNew
        · exact wf.sourceJobs j hOld b hw
        · simp only [List.mem_singleton] at hNew; subst hNew; exact (notSource b hw).elim
      · intro pid hp
        have hEq : pid = item.id := (Option.some.inj hp).symm.trans (by rw [hParent])
        exact ⟨entry, he, item, hEHead, hEq.symm, cmd, hBody⟩
    exact ⟨hWf, rfl, hHead, fun h => (h rfl).elim⟩

theorem waitForEvent_wf {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {item : Item}
    {cmd : Command} (st : State) (prep : Prepared)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (out : QueueData × Disposition) (ran : waitForEvent st q prep = .ok out) :
    out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) surplus ∧
    out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
    (out.2 ≠ .wait → item.phase = .fresh) := by
  obtain ⟨entry, he, hk, hEHead, _, hMem⟩ := head_pending_mem wf hHead
  have hNotRef := fresh_not_waitRef wf hMem hFresh
  have errGoal : ∀ (msg : Bytes),
      (error st q prep.client (some prep.command) msg).WellFormedWith none surplus ∧
      (error st q prep.client (some prep.command) msg).cfgFinished = q.cfgFinished ∧
      (items (error st q prep.client (some prep.command) msg) key).head? = some item ∧
      (Disposition.error ≠ .wait → item.phase = .fresh) := by
    intro msg
    have s := error_structSame st q prep.client (some prep.command) msg
    exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
      by simpa [items, s.queues] using hHead, fun _ => hFresh⟩
  unfold waitForEvent at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact errGoal _
  · split at ran
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      have s := foldl_structSame
        (q.eventWaiters.filter (·.name == (prep.command.args.head?.map valueText |>.getD [])))
        (fun (q : QueueData) (w : EventWaiter) => print st q prep.client (waiterName st q w.item)) q
        (fun d w => print_structSame st d prep.client (waiterName st d w.item))
      exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
        by simpa [items, s.queues] using hHead, fun _ => hFresh⟩
    · cases hFlag : prep.command.flag 'w' with
      | some client =>
        simp only [hFlag] at ran
        cases hFind : (q.eventWaiters.filter (·.name == (prep.command.args.head?.map valueText |>.getD []))).find?
            (fun w => waiterMatches st q w.item client) with
        | none =>
          simp only [hFind, Pure.pure, Except.pure, Except.ok.injEq] at ran
          subst ran
          exact errGoal _
        | some waiter =>
          simp only [hFind, Pure.pure, Except.pure, Except.ok.injEq] at ran
          subst ran
          have hWMem : waiter ∈ q.eventWaiters := (List.mem_filter.mp (List.mem_of_find?_eq_some hFind)).1
          let qMid : QueueData := { q with eventWaiters := q.eventWaiters.filter (·.item != waiter.item) }
          have hSubEv : qMid.eventWaiters.Sublist q.eventWaiters := List.filter_sublist
          have hSubWR : qMid.waitRefs.Sublist q.waitRefs :=
            (List.Sublist.refl _).append (hSubEv.map EventWaiter.item)
          have hWfMid : qMid.WellFormedWith none surplus :=
            { (wellFormedWith_none_iff q).mpr wf with
              events := fun w hw => ((wellFormedWith_none_iff q).mpr wf).events w (hSubEv.subset hw)
              uniqueWaits := hSubWR.nodup wf.uniqueWaits }
          have hWNotRef : waiter.item ∉ qMid.waitRefs := by
            intro hIn
            unfold QueueData.waitRefs at hIn
            rcases List.mem_append.mp hIn with hCJ | hEv
            · have hDisj := (List.nodup_append.mp wf.uniqueWaits).2.2
              exact hDisj waiter.item hCJ waiter.item (List.mem_map_of_mem hWMem) rfl
            · obtain ⟨w', hw', hEq⟩ := List.mem_map.mp hEv
              have hNe := (List.mem_filter.mp hw').2
              simp [hEq] at hNe
          have hWInOld : waiter.item ∈ q.waitRefs :=
            List.mem_append_right _ (List.mem_map_of_mem hWMem)
          have hWHead : ∀ id ∈ [waiter.item], ∀ x, itemAt qMid id = some x →
              ∃ e ∈ qMid.queues, e.2.head? = some x ∧ (∃ c, x.body = .command c) := by
            intro id hid x hat
            simp only [List.mem_singleton] at hid
            subst hid
            obtain ⟨e, hE, y, hH, hyid, hC⟩ := ((wellFormedWith_none_iff q).mpr wf).waitRef_head hWInOld
            have hyMem : y ∈ q.allItems := by
              cases hL : e.2 with
              | nil => simp [hL] at hH
              | cons hd tl =>
                simp only [hL, List.head?_cons, Option.some.injEq] at hH
                exact (mem_allItems_iff q y).mpr ⟨e, hE, by simp [hL, hH]⟩
            have hAtY : itemAt q waiter.item = some y := (itemAt_eq_some_iff q wf.distinct waiter.item y).mpr ⟨hyMem, hyid⟩
            have hEqY : x = y := Option.some.inj (hat.symm.trans hAtY)
            subst hEqY
            exact ⟨e, hE, hH, hC⟩
          obtain ⟨hWfC, hCfgC⟩ := continueItems_wf hWfMid [waiter.item]
            (fun id hid => by simp only [List.mem_singleton] at hid; subst hid; exact hWNotRef) hWHead
          have hNeItem : item.id ≠ waiter.item := fun eq => hNotRef (eq ▸ hWInOld)
          obtain ⟨e', he', hk', hHd'⟩ := continueItems_head_preserved qMid [waiter.item] entry he item hEHead
            (by simp [hNeItem])
          have hGe' := get_of_mem_fst hWfC.queueKeys he' (hk'.trans hk)
          exact ⟨hWfC, hCfgC, by change ((get (continueItems qMid [waiter.item]).queues key).getD []).head? = some item; simp [hGe', hHd'], fun _ => hFresh⟩
      | none =>
        simp only [hFlag] at ran
        split at ran
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
          subst ran
          exact errGoal _
        · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
          subst ran
          let wNew : EventWaiter := ⟨prep.parent.id, prep.command.args.head?.map valueText |>.getD [],
            prep.command.flag 'F', prep.command.has 'v', none⟩
          let next : QueueData := { q with eventWaiters := q.eventWaiters ++ [wNew] }
          have hWf : next.WellFormedWith (some prep.parent.id) surplus := by
            refine ⟨wf.distinct, wf.contexts,
              fun n c hg id hid => let ⟨x, ha, hw⟩ := wf.waiters n c hg id hid; ⟨x, ha, Or.inl hw⟩,
              fun j hj hb => let ⟨x, ha, hw⟩ := wf.foreground j hj hb; ⟨x, ha, Or.inl hw⟩,
              wf.sourceDepth, ?_, wf.queueKeys, wf.channelKeys, wf.idBound, wf.jobIds, wf.jobBound,
              wf.jobContexts, wf.tailFresh, wf.nonFreshCommand, ?_, wf.sourceJobs, ?_⟩
            · intro w hw
              rcases List.mem_append.mp hw with hOld | hNew
              · obtain ⟨x, hat, hW⟩ := wf.events w hOld
                exact ⟨x, hat, Or.inl hW⟩
              · simp only [List.mem_singleton] at hNew; subst hNew
                exact ⟨item, by
                  change itemAt q prep.parent.id = some item
                  rw [hParent]
                  exact itemAt_eq_some_of_mem q wf.distinct hMem,
                  Or.inr (by rw [hParent])⟩
            · have : next.waitRefs = q.waitRefs ++ [prep.parent.id] := by
                simp [next, QueueData.waitRefs, wNew, List.append_assoc]
              rw [this]
              refine List.nodup_append.mpr ⟨wf.uniqueWaits, by simp, ?_⟩
              intro a ha b hb eq
              subst eq
              simp only [List.mem_singleton] at hb
              rw [hb, hParent] at ha
              exact hNotRef ha
            · intro pid hp
              have hEq : pid = item.id := (Option.some.inj hp).symm.trans (by rw [hParent])
              exact ⟨entry, he, item, hEHead, hEq.symm, cmd, hBody⟩
          exact ⟨hWf, rfl, hHead, fun h => (h rfl).elim⟩

theorem setChannel_shrink_continue_wf {q : QueueData} (wf : q.WellFormed surplus) (name : Bytes)
    (ch : Option Channel) (resumed : List Nat)
    (hSub : ∀ c, ch = some c →
      ∀ old, get q.channels name = some old →
      (c.waiters ++ c.lockers).Sublist (old.waiters ++ old.lockers) ∧
      ∀ id ∈ resumed, id ∉ c.waiters ++ c.lockers)
    (hFromOld : ∀ id ∈ resumed, ∃ old, get q.channels name = some old ∧ id ∈ old.waiters ++ old.lockers)
    (hNoNew : get q.channels name = none → ∀ c, ch = some c → c.waiters ++ c.lockers = []) :
    (continueItems (setChannel q name ch) resumed).WellFormed surplus ∧
    (continueItems (setChannel q name ch) resumed).cfgFinished = q.cfgFinished ∧
    (∀ key item, (items q key).head? = some item → item.phase = .fresh →
      (items (continueItems (setChannel q name ch) resumed) key).head? = some item) := by
  let qMid := setChannel q name ch
  obtain ⟨before, after, hOldFlat, hNewFlat⟩ := setChannel_waitRefs_segment q name ch wf.channelKeys
  have hSubFlat : (qMid.channels.flatMap fun (_, c) => c.waiters ++ c.lockers).Sublist
      (q.channels.flatMap fun (_, c) => c.waiters ++ c.lockers) := by
    rw [hNewFlat, hOldFlat]
    refine (List.Sublist.append_left ?_ before).append_right after
    cases hG : get q.channels name with
    | none =>
      cases hCh : ch with
      | none => exact List.Sublist.refl _
      | some c =>
        have hEmp := hNoNew hG c hCh
        simp [hEmp]
    | some old =>
      cases hCh : ch with
      | none => exact List.nil_sublist _
      | some c => exact (hSub c hCh old hG).1
  have hSubWR : qMid.waitRefs.Sublist q.waitRefs := by
    unfold QueueData.waitRefs
    exact (hSubFlat.append_right _).append_right _
  have hChKeys := setChannel_keys_nodup q name ch wf.channelKeys
  have hWfMid : qMid.WellFormedWith none surplus := by
    refine ⟨wf.distinct, wf.contexts, ?_,
      fun j hj hb => let ⟨x, ha, hw⟩ := wf.foreground j hj hb; ⟨x, ha, Or.inl hw⟩,
      wf.sourceDepth,
      fun w hw => let ⟨x, ha, hw⟩ := wf.events w hw; ⟨x, ha, Or.inl hw⟩,
      wf.queueKeys, hChKeys, wf.idBound, wf.jobIds, wf.jobBound, wf.jobContexts,
      wf.tailFresh, wf.nonFreshCommand, hSubWR.nodup wf.uniqueWaits, wf.sourceJobs,
      fun _ h => by simp at h⟩
    intro n c hg id hid
    by_cases hEq : n = name
    · subst n
      cases hCh : ch with
      | none =>
        have hMem := (get_eq_some_iff_mem qMid.channels hChKeys name c).mp hg
        simp only [qMid, setChannel, hCh] at hMem
        have hNe := (List.mem_filter.mp hMem).2
        simp at hNe
      | some c0 =>
        have hCeq : c = c0 := by
          have : get qMid.channels name = some c0 := by simp [qMid, setChannel, hCh, get_put_same]
          exact Option.some.inj (hg.symm.trans this)
        subst hCeq
        cases hG : get q.channels name with
        | none =>
          have hEmp := hNoNew hG c hCh
          rw [hEmp] at hid
          simp at hid
        | some old =>
          obtain ⟨x, hat, hW⟩ := wf.waiters name old hG id ((hSub c hCh old hG).1.subset hid)
          exact ⟨x, hat, Or.inl hW⟩
    · have hOldG : get q.channels n = some c := by
        cases hCh : ch with
        | none =>
          have hMem := (get_eq_some_iff_mem qMid.channels hChKeys n c).mp hg
          simp only [qMid, setChannel, hCh] at hMem
          exact (get_eq_some_iff_mem q.channels wf.channelKeys n c).mpr (List.mem_filter.mp hMem).1
        | some c0 =>
          have : get qMid.channels n = get q.channels n := by
            simp [qMid, setChannel, hCh, get_put_ne _ name n c0 (Ne.symm hEq)]
          exact this.symm.trans hg
      obtain ⟨x, hat, hW⟩ := wf.waiters n c hOldG id hid
      exact ⟨x, hat, Or.inl hW⟩
  have hResNotRef : ∀ id ∈ resumed, id ∉ qMid.waitRefs := by
    intro id hid hIn
    obtain ⟨old, hOldG, hInOld⟩ := hFromOld id hid
    have hNdOld : (before ++ (old.waiters ++ old.lockers) ++ after ++
        (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
        q.eventWaiters.map EventWaiter.item).Nodup := by
      have : q.waitRefs = before ++ (old.waiters ++ old.lockers) ++ after ++
          (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
          q.eventWaiters.map EventWaiter.item := by
        unfold QueueData.waitRefs
        rw [hOldFlat, hOldG]
        rfl
      rw [← this]
      exact wf.uniqueWaits
    have hInNew : id ∈ before ++ (ch.elim [] (fun c => c.waiters ++ c.lockers)) ++ after ++
        (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
        q.eventWaiters.map EventWaiter.item := by
      unfold QueueData.waitRefs at hIn
      rw [hNewFlat] at hIn
      exact hIn
    have hNotCh : id ∉ ch.elim [] (fun c => c.waiters ++ c.lockers) := by
      cases hCh : ch with
      | none => simp
      | some c => exact (hSub c hCh old hOldG).2 id hid
    have hNotRest : id ∉ before ++ after ++
        (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
        q.eventWaiters.map EventWaiter.item := by
      have hPerm : (before ++ (old.waiters ++ old.lockers) ++ after ++
          (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
          q.eventWaiters.map EventWaiter.item).Perm
          ((old.waiters ++ old.lockers) ++ (before ++ after ++
            (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
            q.eventWaiters.map EventWaiter.item)) := by
        have p1 : (before ++ (old.waiters ++ old.lockers)).Perm ((old.waiters ++ old.lockers) ++ before) :=
          List.perm_append_comm
        simpa [List.append_assoc] using ((p1.append_right after).append_right _).append_right _
      have hNd2 := hPerm.nodup_iff.mp hNdOld
      exact fun hMem => (List.nodup_append.mp hNd2).2.2 id hInOld id hMem rfl
    rcases List.mem_append.mp hInNew with h1 | hEv
    · rcases List.mem_append.mp h1 with h2 | hJob
      · rcases List.mem_append.mp h2 with h3 | hAft
        · rcases List.mem_append.mp h3 with hBef | hC
          · exact hNotRest (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hBef)))
          · exact hNotCh hC
        · exact hNotRest (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hAft)))
      · exact hNotRest (List.mem_append_left _ (List.mem_append_right _ hJob))
    · exact hNotRest (List.mem_append_right _ hEv)
  have hResHeads : ∀ id ∈ resumed, ∀ x, itemAt qMid id = some x →
      ∃ entry ∈ qMid.queues, entry.2.head? = some x ∧ (∃ cmd, x.body = .command cmd) := by
    intro id hid x hat
    obtain ⟨old, hOldG, hInOld⟩ := hFromOld id hid
    have hInWR : id ∈ q.waitRefs := by
      unfold QueueData.waitRefs
      have hMemC := (get_eq_some_iff_mem q.channels wf.channelKeys name old).mp hOldG
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(name, old), hMemC, hInOld⟩))
    obtain ⟨entry, he, y, hH, hyid, hC⟩ := ((wellFormedWith_none_iff q).mpr wf).waitRef_head hInWR
    have hyMem : y ∈ q.allItems := by
      cases hL : entry.2 with
      | nil => simp [hL] at hH
      | cons hd tl =>
        simp only [hL, List.head?_cons, Option.some.injEq] at hH
        exact (mem_allItems_iff q y).mpr ⟨entry, he, by simp [hL, hH]⟩
    have hAtY : itemAt q id = some y := (itemAt_eq_some_iff q wf.distinct id y).mpr ⟨hyMem, hyid⟩
    have hEqY : x = y := Option.some.inj (hat.symm.trans hAtY)
    subst hEqY
    exact ⟨entry, he, hH, hC⟩
  obtain ⟨hWfC, hCfgC⟩ := continueItems_wf hWfMid resumed hResNotRef hResHeads
  refine ⟨(wellFormedWith_none_iff _).mp hWfC, hCfgC, ?_⟩
  intro key item hHd hFresh
  obtain ⟨entry, he, hk, hEHead, _, hMem⟩ := head_pending_mem wf hHd
  have hNotIn : item.id ∉ resumed := by
    intro hIn
    obtain ⟨old, hOldG, hInOld⟩ := hFromOld item.id hIn
    have hMemC := (get_eq_some_iff_mem q.channels wf.channelKeys name old).mp hOldG
    have hInWR : item.id ∈ q.waitRefs :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(name, old), hMemC, hInOld⟩))
    exact fresh_not_waitRef wf hMem hFresh hInWR
  obtain ⟨e', he', hk', hHd'⟩ := continueItems_head_preserved qMid resumed entry he item hEHead hNotIn
  have hGe' := get_of_mem_fst hWfC.queueKeys he' (hk'.trans hk)
  change ((get (continueItems qMid resumed).queues key).getD []).head? = some item
  simp [hGe', hHd']

theorem setChannel_add_waiter_wf {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat}
    {item : Item} {cmd : Command} (name : Bytes) (ch : Channel)
    (hBody : item.body = .command cmd) (hHead : (items q key).head? = some item)
    (hFresh : item.phase = .fresh)
    (hPermAdd : (ch.waiters ++ ch.lockers).Perm
      ((get q.channels name).elim [] (fun c => c.waiters ++ c.lockers) ++ [item.id])) :
    (setChannel q name (some ch)).WellFormedWith (some item.id) surplus ∧
    (setChannel q name (some ch)).cfgFinished = q.cfgFinished ∧
    (items (setChannel q name (some ch)) key).head? = some item := by
  obtain ⟨entry, he, _, hEHead, _, hMem⟩ := head_pending_mem wf hHead
  have hNotRef := fresh_not_waitRef wf hMem hFresh
  let next := setChannel q name (some ch)
  obtain ⟨before, after, hOldFlat, hNewFlat⟩ := setChannel_waitRefs_segment q name (some ch) wf.channelKeys
  have hChKeys := setChannel_keys_nodup q name (some ch) wf.channelKeys
  have hPermWR : next.waitRefs.Perm (q.waitRefs ++ [item.id]) := by
    unfold QueueData.waitRefs
    change (next.channels.flatMap (fun (_, c) => c.waiters ++ c.lockers) ++ _ ++ _).Perm _
    rw [hNewFlat, hOldFlat]
    dsimp only [Option.elim]
    have p1 : (before ++ (ch.waiters ++ ch.lockers) ++ after).Perm
        ((before ++ (get q.channels name).elim [] (fun c => c.waiters ++ c.lockers) ++ after) ++ [item.id]) := by
      have pa := (hPermAdd.append_left before).append_right after
      have pb : (before ++ ((get q.channels name).elim [] (fun c => c.waiters ++ c.lockers) ++ [item.id]) ++ after).Perm
          ((before ++ (get q.channels name).elim [] (fun c => c.waiters ++ c.lockers) ++ after) ++ [item.id]) := by
        simpa [List.append_assoc] using
          List.Perm.append_left (before ++ (get q.channels name).elim [] (fun c => c.waiters ++ c.lockers))
            (List.perm_append_comm (l₁ := [item.id]) (l₂ := after))
      exact pa.trans pb
    have p2 := (p1.append_right ((q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id))).append_right
      (q.eventWaiters.map EventWaiter.item)
    have p3 : (((before ++ (get q.channels name).elim [] (fun c => c.waiters ++ c.lockers) ++ after) ++ [item.id]) ++
        (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
        q.eventWaiters.map EventWaiter.item).Perm
        (((before ++ (get q.channels name).elim [] (fun c => c.waiters ++ c.lockers) ++ after) ++
          (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
          q.eventWaiters.map EventWaiter.item) ++ [item.id]) := by
      simpa [List.append_assoc] using
        List.Perm.append_left (before ++ (get q.channels name).elim [] (fun c => c.waiters ++ c.lockers) ++ after)
          (List.perm_append_comm (l₁ := [item.id])
            (l₂ := (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
              q.eventWaiters.map EventWaiter.item))
    exact p2.trans p3
  refine ⟨?_, rfl, hHead⟩
  refine ⟨wf.distinct, wf.contexts, ?_,
    fun j hj hb => let ⟨x, ha, hw⟩ := wf.foreground j hj hb; ⟨x, ha, Or.inl hw⟩,
    wf.sourceDepth,
    fun w hw => let ⟨x, ha, hw⟩ := wf.events w hw; ⟨x, ha, Or.inl hw⟩,
    wf.queueKeys, hChKeys, wf.idBound, wf.jobIds, wf.jobBound, wf.jobContexts,
    wf.tailFresh, wf.nonFreshCommand, ?_, wf.sourceJobs, ?_⟩
  · intro n c hg id hid
    by_cases hEq : n = name
    · subst n
      have hCeq : c = ch := Option.some.inj (hg.symm.trans (by simp [setChannel, get_put_same]))
      subst hCeq
      rcases List.mem_append.mp (hPermAdd.mem_iff.mp hid) with hOld | hNew
      · cases hG : get q.channels name with
        | none => simp [hG] at hOld
        | some old =>
          simp only [hG, Option.elim] at hOld
          obtain ⟨x, hat, hW⟩ := wf.waiters name old hG id hOld
          exact ⟨x, hat, Or.inl hW⟩
      · simp only [List.mem_singleton] at hNew
        subst hNew
        exact ⟨item, itemAt_eq_some_of_mem q wf.distinct hMem, Or.inr rfl⟩
    · have hOldG : get q.channels n = some c :=
        (get_put_ne q.channels name n ch (Ne.symm hEq)).symm.trans hg
      obtain ⟨x, hat, hW⟩ := wf.waiters n c hOldG id hid
      exact ⟨x, hat, Or.inl hW⟩
  · apply hPermWR.symm.nodup
    refine List.nodup_append.mpr ⟨wf.uniqueWaits, by simp, ?_⟩
    intro a ha b hb eq
    subst eq
    simp only [List.mem_singleton] at hb
    subst hb
    exact hNotRef ha
  · intro pid hp
    have hEq : pid = item.id := (Option.some.inj hp).symm
    exact ⟨entry, he, item, hEHead, hEq.symm, cmd, hBody⟩

theorem continueItems_nil_structSame (q : QueueData) : StructSame q (continueItems q []) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem waitFor_wf {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {item : Item}
    {cmd : Command} {commandLine : Bool} (st : State) (prep : Prepared)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (out : QueueData × Disposition) (ran : waitFor st q prep commandLine = .ok out) :
    out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) surplus ∧
    out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
    (out.2 ≠ .wait → item.phase = .fresh) := by
  have channelNodup : ∀ (name : Bytes) (ch : Channel), get q.channels name = some ch →
      (ch.waiters ++ ch.lockers).Nodup := by
    intro name ch hG
    obtain ⟨bef, aft, hFlat, _⟩ := setChannel_waitRefs_segment q name none wf.channelKeys
    have hWR : q.waitRefs = bef ++ (ch.waiters ++ ch.lockers) ++ aft ++
        (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id) ++
        q.eventWaiters.map EventWaiter.item := by
      unfold QueueData.waitRefs; rw [hFlat, hG]; rfl
    have hNd := wf.uniqueWaits
    rw [hWR] at hNd
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hNd).1).1).1).2.1
  have setChannelSame : ∀ (name : Bytes), setChannel q name (get q.channels name) = q := by
    intro name
    unfold setChannel
    cases hG : get q.channels name with
    | none =>
      have hKeep : q.channels.filter (·.1 != name) = q.channels := by
        apply List.filter_eq_self.mpr
        intro r hr
        simp only [bne_iff_ne, ne_eq]
        intro eq
        have := (get_eq_some_iff_mem q.channels wf.channelKeys r.1 r.2).mpr hr
        rw [eq, hG] at this; cases this
      simp [hKeep]
    | some ch => simp [put_get_same q.channels name ch hG]
  unfold waitFor at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    let name := prep.command.args.head?.map valueText |>.getD []
    let ch := (get q.channels name).getD {}
    have s := foldl_structSame (ch.waiters ++ ch.lockers)
      (fun (q : QueueData) (id : Nat) => print st q prep.client (waiterName st q id)) q
      (fun d id => print_structSame st d prep.client (waiterName st d id))
    exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
      by change (items _ key).head? = some item; unfold items; rw [s.queues]; exact hHead, fun _ => hFresh⟩
  · cases hW : prep.command.flag 'w' with
    | some client =>
      simp only [hW, Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      let name := prep.command.args.head?.map valueText |>.getD []
      unfold wakeNamed
      cases hG : get q.channels name with
      | none => exact ⟨(wellFormedWith_none_iff q).mpr wf, rfl, hHead, fun _ => hFresh⟩
      | some ch =>
        dsimp only
        cases hFW : ch.waiters.find? (fun id => waiterMatches st q id client) with
        | some id =>
          simp only
          have hIdMem : id ∈ ch.waiters := List.mem_of_find?_eq_some hFW
          have hStep := setChannel_shrink_continue_wf wf name
            (if emptyChannel { ch with waiters := ch.waiters.filter (· != id) } then none
             else some { ch with waiters := ch.waiters.filter (· != id) }) [id]
            (fun c hc old hOld => by
              have hEqO : old = ch := Option.some.inj (hOld.symm.trans hG)
              subst hEqO
              split at hc
              · cases hc
              · cases hc
                refine ⟨List.filter_sublist.append (List.Sublist.refl _), fun r hr hIn => ?_⟩
                simp only [List.mem_singleton] at hr; subst hr
                rcases List.mem_append.mp hIn with hWL | hLL
                · have := (List.mem_filter.mp hWL).2; simp at this
                · exact (List.nodup_append.mp (channelNodup name old hOld)).2.2 r hIdMem r hLL rfl)
            (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨ch, hG, List.mem_append_left _ hIdMem⟩)
            (fun hNone => by simp [hG] at hNone)
          exact ⟨(wellFormedWith_none_iff _).mpr hStep.1, hStep.2.1, hStep.2.2 key item hHead hFresh, fun _ => hFresh⟩
        | none =>
          cases hFL : ch.lockers.find? (fun id => waiterMatches st q id client) with
          | none => exact ⟨(wellFormedWith_none_iff q).mpr wf, rfl, hHead, fun _ => hFresh⟩
          | some id =>
            simp only [Option.map_some]
            have hIdMem : id ∈ ch.lockers := List.mem_of_find?_eq_some hFL
            have hStep := setChannel_shrink_continue_wf wf name
              (if emptyChannel { ch with lockers := ch.lockers.filter (· != id) } then none
               else some { ch with lockers := ch.lockers.filter (· != id) }) [id]
              (fun c hc old hOld => by
                have hEqO : old = ch := Option.some.inj (hOld.symm.trans hG)
                subst hEqO
                split at hc
                · cases hc
                · cases hc
                  refine ⟨(List.Sublist.refl _).append List.filter_sublist, fun r hr hIn => ?_⟩
                  simp only [List.mem_singleton] at hr; subst hr
                  rcases List.mem_append.mp hIn with hWL | hLL
                  · exact (List.nodup_append.mp (channelNodup name old hOld)).2.2 r hWL r hIdMem rfl
                  · have := (List.mem_filter.mp hLL).2; simp at this)
              (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; exact ⟨ch, hG, List.mem_append_right _ hIdMem⟩)
              (fun hNone => by simp [hG] at hNone)
            exact ⟨(wellFormedWith_none_iff _).mpr hStep.1, hStep.2.1, hStep.2.2 key item hHead hFresh, fun _ => hFresh⟩
    | none =>
      simp only [hW, Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      let name := prep.command.args.head?.map valueText |>.getD []
      let op := if prep.command.has 'S' then WaitOp.signal else if prep.command.has 'L' then .lock
        else if prep.command.has 'U' then .unlock else .wait
      have hBase : ∀ (res : ChannelResult), res = channelStep op name (get q.channels name) prep.parent.id (commandLine || prep.client.isSome) →
          let d1 := continueItems (setChannel q name res.channel) res.resumed
          d1.WellFormedWith (if res.disposition == .wait then some prep.parent.id else none) surplus ∧
          d1.cfgFinished = q.cfgFinished ∧ (items d1 key).head? = some item ∧
          (res.disposition ≠ .wait → item.phase = .fresh) := by
        intro res hRes
        subst hRes
        cases op with
        | wait =>
          unfold channelStep
          dsimp only
          split
          · rw [setChannelSame name]
            have s := continueItems_nil_structSame q
            exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
              by simpa [items, s.queues] using hHead, fun _ => hFresh⟩
          · split
            · have hStep := setChannel_shrink_continue_wf wf name (removeWoken ((get q.channels name).getD {})) []
                (fun c hc old hOld => by
                  unfold removeWoken at hc
                  split at hc
                  · cases hc
                  · simp only [hOld, Option.getD_some, Option.some.injEq] at hc
                    subst hc
                    exact ⟨List.Sublist.refl _, fun _ h => by simp at h⟩)
                (fun _ h => by simp at h)
                (fun hNone c hc => by
                  unfold removeWoken at hc
                  split at hc
                  · cases hc
                  · simp only [hNone, Option.getD_none, Option.some.injEq] at hc
                    subst hc; rfl)
              exact ⟨(wellFormedWith_none_iff _).mpr hStep.1, hStep.2.1, hStep.2.2 key item hHead hFresh, fun _ => hFresh⟩
            · let chNew : Channel := { (get q.channels name).getD {} with
                waiters := ((get q.channels name).getD {}).waiters ++ [prep.parent.id] }
              have hPermAdd : (chNew.waiters ++ chNew.lockers).Perm
                  ((get q.channels name).elim [] (fun c => c.waiters ++ c.lockers) ++ [item.id]) := by
                cases hG : get q.channels name with
                | none => simp [chNew, hG, hParent]
                | some old =>
                  simp only [chNew, hG, Option.getD_some, Option.elim, hParent]
                  simpa [List.append_assoc] using
                    List.Perm.append_left old.waiters (List.perm_append_comm (l₁ := [item.id]) (l₂ := old.lockers))
              obtain ⟨hWfA, hCfgA, hHdA⟩ := setChannel_add_waiter_wf wf name chNew hBody hHead hFresh hPermAdd
              have s := continueItems_nil_structSame (setChannel q name (some chNew))
              refine ⟨?_, s.cfgFinished.trans hCfgA, ?_, fun h => (h rfl).elim⟩
              · change (continueItems (setChannel q name (some chNew)) []).WellFormedWith (some prep.parent.id) surplus
                rw [hParent]
                exact hWfA.of_structSame s
              · change (items (continueItems (setChannel q name (some chNew)) []) key).head? = some item
                simpa [items, s.queues] using hHdA
        | signal =>
          unfold channelStep
          dsimp only
          split
          · have hStep := setChannel_shrink_continue_wf wf name (some { (get q.channels name).getD {} with woken := true }) []
              (fun c hc old hOld => by
                simp only [hOld, Option.getD_some, Option.some.injEq] at hc; subst hc
                exact ⟨List.Sublist.refl _, fun _ h => by simp at h⟩)
              (fun _ h => by simp at h)
              (fun hNone c hc => by simp only [hNone, Option.getD_none, Option.some.injEq] at hc; subst hc; rfl)
            exact ⟨(wellFormedWith_none_iff _).mpr hStep.1, hStep.2.1, hStep.2.2 key item hHead hFresh, fun _ => hFresh⟩
          · have hStep := setChannel_shrink_continue_wf wf name
              (removeWoken { (get q.channels name).getD {} with waiters := [] })
              ((get q.channels name).getD {}).waiters
              (fun c hc old hOld => by
                unfold removeWoken at hc
                split at hc
                · cases hc
                · simp only [hOld, Option.getD_some, Option.some.injEq] at hc; subst hc
                  refine ⟨List.sublist_append_right _ _, fun r hr hIn => ?_⟩
                  simp only [List.nil_append] at hIn
                  simp only [hOld, Option.getD_some] at hr
                  exact (List.nodup_append.mp (channelNodup name old hOld)).2.2 r hr r hIn rfl)
              (fun r hr => by
                cases hG : get q.channels name with
                | none => simp [hG] at hr
                | some old =>
                  have hr' : r ∈ old.waiters := by simpa [hG] using hr
                  exact ⟨old, rfl, List.mem_append_left _ hr'⟩)
              (fun hNone c hc => by
                unfold removeWoken at hc
                split at hc
                · cases hc
                · simp only [hNone, Option.getD_none, Option.some.injEq] at hc; subst hc; rfl)
            exact ⟨(wellFormedWith_none_iff _).mpr hStep.1, hStep.2.1, hStep.2.2 key item hHead hFresh, fun _ => hFresh⟩
        | lock =>
          unfold channelStep
          dsimp only
          split
          · rw [setChannelSame name]
            have s := continueItems_nil_structSame q
            exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
              by simpa [items, s.queues] using hHead, fun _ => hFresh⟩
          · split
            · let chNew : Channel := { (get q.channels name).getD {} with
                lockers := ((get q.channels name).getD {}).lockers ++ [prep.parent.id] }
              have hPermAdd : (chNew.waiters ++ chNew.lockers).Perm
                  ((get q.channels name).elim [] (fun c => c.waiters ++ c.lockers) ++ [item.id]) := by
                cases hG : get q.channels name with
                | none => simp [chNew, hG, hParent]
                | some old => simp [chNew, hG, hParent, List.append_assoc]
              obtain ⟨hWfA, hCfgA, hHdA⟩ := setChannel_add_waiter_wf wf name chNew hBody hHead hFresh hPermAdd
              have s := continueItems_nil_structSame (setChannel q name (some chNew))
              refine ⟨?_, s.cfgFinished.trans hCfgA, ?_, fun h => (h rfl).elim⟩
              · change (continueItems (setChannel q name (some chNew)) []).WellFormedWith (some prep.parent.id) surplus
                rw [hParent]
                exact hWfA.of_structSame s
              · change (items (continueItems (setChannel q name (some chNew)) []) key).head? = some item
                simpa [items, s.queues] using hHdA
            · have hStep := setChannel_shrink_continue_wf wf name (some { (get q.channels name).getD {} with locked := true }) []
                (fun c hc old hOld => by
                  simp only [hOld, Option.getD_some, Option.some.injEq] at hc; subst hc
                  exact ⟨List.Sublist.refl _, fun _ h => by simp at h⟩)
                (fun _ h => by simp at h)
                (fun hNone c hc => by simp only [hNone, Option.getD_none, Option.some.injEq] at hc; subst hc; rfl)
              exact ⟨(wellFormedWith_none_iff _).mpr hStep.1, hStep.2.1, hStep.2.2 key item hHead hFresh, fun _ => hFresh⟩
        | unlock =>
          unfold channelStep
          dsimp only
          split
          · rw [setChannelSame name]
            have s := continueItems_nil_structSame q
            exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
              by simpa [items, s.queues] using hHead, fun _ => hFresh⟩
          · cases hLockers : ((get q.channels name).getD {}).lockers with
            | nil =>
              have hStep := setChannel_shrink_continue_wf wf name
                (removeWoken { (get q.channels name).getD {} with locked := false, lockers := [] }) []
                (fun c hc old hOld => by
                  unfold removeWoken at hc
                  split at hc
                  · cases hc
                  · simp only [hOld, Option.getD_some, Option.some.injEq] at hc; subst hc
                    have hL0 : old.lockers = [] := by simpa [hOld] using hLockers
                    exact ⟨by rw [hL0]; exact List.Sublist.refl _, fun _ h => by simp at h⟩)
                (fun _ h => by simp at h)
                (fun hNone c hc => by
                  unfold removeWoken at hc
                  split at hc
                  · cases hc
                  · simp only [hNone, Option.getD_none, Option.some.injEq] at hc; subst hc; rfl)
              exact ⟨(wellFormedWith_none_iff _).mpr hStep.1, hStep.2.1, hStep.2.2 key item hHead hFresh, fun _ => hFresh⟩
            | cons first rest =>
              have hStep := setChannel_shrink_continue_wf wf name
                (some { (get q.channels name).getD {} with lockers := rest }) [first]
                (fun c hc old hOld => by
                  simp only [hOld, Option.getD_some, Option.some.injEq] at hc; subst hc
                  simp only [hOld, Option.getD_some] at hLockers
                  refine ⟨(List.Sublist.refl _).append (by rw [hLockers]; exact List.sublist_cons_self first rest),
                    fun r hr hIn => ?_⟩
                  simp only [List.mem_singleton] at hr; subst hr
                  have hNdCh := channelNodup name old hOld
                  rw [hLockers] at hNdCh
                  rcases List.mem_append.mp hIn with hW | hR
                  · exact (List.nodup_append.mp hNdCh).2.2 r hW r (List.mem_cons_self ..) rfl
                  · exact (List.nodup_cons.mp (List.nodup_append.mp hNdCh).2.1).1 hR)
                (fun r hr => by
                  simp only [List.mem_singleton] at hr; subst hr
                  cases hG : get q.channels name with
                  | none => simp [hG] at hLockers
                  | some old =>
                    have hL' : old.lockers = r :: rest := by simpa [hG] using hLockers
                    exact ⟨old, rfl, List.mem_append_right _ (by rw [hL']; exact List.mem_cons_self ..)⟩)
                (fun hNone _ _ => by simp [hNone] at hLockers)
              exact ⟨(wellFormedWith_none_iff _).mpr hStep.1, hStep.2.1, hStep.2.2 key item hHead hFresh, fun _ => hFresh⟩
      obtain ⟨hWf1, hCfg1, hHd1, hFr1⟩ := hBase _ rfl
      let d1 := continueItems (setChannel q name (channelStep op name (get q.channels name) prep.parent.id (commandLine || prep.client.isSome)).channel)
        (channelStep op name (get q.channels name) prep.parent.id (commandLine || prep.client.isSome)).resumed
      have hMsgSame : StructSame d1
          ((channelStep op name (get q.channels name) prep.parent.id (commandLine || prep.client.isSome)).message.elim d1
            (error st d1 prep.client (some prep.command))) := by
        cases (channelStep op name (get q.channels name) prep.parent.id (commandLine || prep.client.isSome)).message with
        | none => exact StructSame.refl d1
        | some m => exact error_structSame st d1 prep.client (some prep.command) m
      refine ⟨hWf1.of_structSame hMsgSame, hMsgSame.cfgFinished.trans hCfg1, ?_, hFr1⟩
      change (items ((channelStep op name (get q.channels name) prep.parent.id (commandLine || prep.client.isSome)).message.elim d1
        (error st d1 prep.client (some prep.command))) key).head? = some item
      simpa [items, hMsgSame.queues] using hHd1

def addSourceSurplus (surplus : Option Nat → Nat) (owner : Option Nat) : Option Nat → Nat :=
  fun key => surplus key + (if owner == key then 1 else 0)

def sourceFileSurplus (q : QueueData) (prep : Prepared) (result : Disposition)
    (surplus : Option Nat → Nat) : Option Nat → Nat :=
  if q.cfgFinished = false ∧ (get q.sourceDepth prep.client).getD 0 < 50 ∧ result ≠ .wait then
    addSourceSurplus surplus prep.client
  else surplus

theorem sourceFile_wf_phase {q : QueueData} (wf : q.WellFormed surplus)
    {key : Option Nat} {item : Item} {cmd : Command} (p : Params) (st : State) (prep : Prepared)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (out : QueueData × Disposition) (ran : sourceFile p st q prep = .ok out) :
    out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) (sourceFileSurplus q prep out.2 surplus) ∧
    out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
    (out.2 ≠ .wait → item.phase = .fresh) := by
  obtain ⟨entry, he, _, hEHead, hInE, hMem⟩ := head_pending_mem wf hHead
  have hNotRef := fresh_not_waitRef wf hMem hFresh
  have hHasCtx : (get q.contexts prep.parent.context).isSome = true := by
    rw [hParent]; exact wf.contexts item hMem cmd hBody
  unfold sourceFile at ran
  dsimp only at ran
  split at ran
  · rename_i hLimit
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    simp only [sourceFileSurplus, Nat.not_lt_of_ge hLimit, and_false, false_and, ite_false]
    have s := error_structSame st q prep.client (some prep.command) (bytes "too many nested files")
    exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
      by simpa [items, s.queues] using hHead, fun _ => hFresh⟩
  · rename_i hLimit
    have hBelow := Nat.lt_of_not_ge hLimit
    let qInc : QueueData := { q with sourceDepth := put q.sourceDepth prep.client ((get q.sourceDepth prep.client).getD 0 + 1) }
    cases hPaths : prep.command.args.mapM (fun arg => sourcePath p st qInc prep (valueText arg)) with
    | error e => simp [qInc, hPaths, Bind.bind, Except.bind] at ran
    | ok paths =>
      simp only [qInc, hPaths, Bind.bind, Except.bind] at ran
      let qErr := (paths.filterMap Prod.snd).foldl (fun q msg => error st q prep.client (some prep.command) msg) qInc
      have hErrSame : StructSame qInc qErr :=
        foldl_structSame _ (fun d msg => error st d prep.client (some prep.command) msg) qInc
          (fun d msg => error_structSame st d prep.client (some prep.command) msg)
      have hDepthInc : ∀ k, (get qErr.sourceDepth k).getD 0 =
          q.openSources k + surplus k + (if prep.client == k then 1 else 0) := by
        intro k
        rw [hErrSame.depth]
        by_cases hEq : prep.client = k
        · subst hEq
          simp [qInc, get_put_same, wf.sourceDepth]
        · simp [qInc, get_put_ne _ prep.client k _ hEq, hEq, wf.sourceDepth]
      split at ran
      · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        have hDisp : ((if !(paths.filterMap Prod.snd).isEmpty then Disposition.error else Disposition.normal) == .wait) = false := by
          split <;> rfl
        have noWait : (if !(paths.filterMap Prod.snd).isEmpty then Disposition.error else Disposition.normal) ≠ .wait := by
          split <;> decide
        let result := if !(paths.filterMap Prod.snd).isEmpty then Disposition.error else Disposition.normal
        let done := sourceCompleted p st qErr prep prep.parent.id (!(paths.filterMap Prod.snd).isEmpty) prep.client
        change done.WellFormedWith (if result == .wait then some prep.parent.id else none)
            (sourceFileSurplus q prep result surplus) ∧
          done.cfgFinished = q.cfgFinished ∧ (items done key).head? = some item ∧
          (result ≠ .wait → item.phase = .fresh)
        have pending : (result == .wait) = false := hDisp
        simp only [pending, Bool.false_eq_true, ↓reduceIte]
        by_cases hCfg : q.cfgFinished = false
        · have config : qErr.cfgFinished = false := hErrSame.cfgFinished.trans hCfg
          have same : StructSame q { qErr with sourceDepth := q.sourceDepth } :=
            ⟨⟨hErrSame.queues, hErrSame.jobs, hErrSame.channels, rfl, hErrSame.eventWaiters⟩,
              hErrSame.contexts, hErrSame.nextId, hErrSame.cfgFinished⟩
          have wfBase := ((wellFormedWith_none_iff q).mpr wf).of_structSame same
          have next : qErr.WellFormedWith none (addSourceSurplus surplus prep.client) := by
            refine { wfBase with sourceDepth := ?_ }
            intro k
            rw [hDepthInc]
            have liveEq : qErr.openSources k = q.openSources k := by
              simp [QueueData.openSources, QueueData.allItems, hErrSame.jobs, hErrSame.queues, qInc]
            rw [liveEq, addSourceSurplus, Nat.add_assoc]
          have head : (items qErr key).head? = some item := by
            simpa [items, hErrSame.queues, qInc] using hHead
          have doneEq : done = qErr := by simp only [done, sourceCompleted, config, Bool.not_false, ↓reduceIte]
          have surplusEq : sourceFileSurplus q prep result surplus = addSourceSurplus surplus prep.client := by
            have noWaitResult : result ≠ .wait := noWait
            simp [sourceFileSurplus, hCfg, hBelow, noWaitResult]
          rw [doneEq, surplusEq]
          exact ⟨next, hErrSame.cfgFinished, head, fun _ => hFresh⟩
        · have hCfgTrue : q.cfgFinished = true := by cases h : q.cfgFinished <;> simp_all
          have surplusEq : sourceFileSurplus q prep result surplus = surplus := by simp [sourceFileSurplus, hCfg]
          rw [surplusEq]
          have hCfgErr : qErr.cfgFinished = true := hErrSame.cfgFinished.trans hCfgTrue
          let qRet := if !(!(paths.filterMap Prod.snd).isEmpty) then qErr else
            match prep.client with
            | some id => if (clientAt st prep.client).any (·.session.isNone) then setRetval qErr id 1 else qErr
            | none => if p.literalCaller then { qErr with cliSourceFailed := true } else qErr
          have hSc : sourceCompleted p st qErr prep prep.parent.id (!(paths.filterMap Prod.snd).isEmpty) prep.client =
              (insertAfter qRet prep.parent.id prep.client 0 [.callback (.sourceComplete prep.client)]).1 := by
            unfold sourceCompleted
            simp only [hCfgErr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, qRet]
            rfl
          have hRetSame : StructSame qInc qRet := by
            refine hErrSame.trans ?_
            dsimp only [qRet]
            split
            · exact StructSame.refl qErr
            · cases hCl : prep.client with
              | some id =>
                dsimp only
                split
                · exact setRetval_structSame qErr id 1
                · exact StructSame.refl qErr
              | none =>
                dsimp only
                split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          have hQRetBase : StructSame q { qRet with sourceDepth := q.sourceDepth } :=
            ⟨⟨hRetSame.queues, hRetSame.jobs, hRetSame.channels, rfl, hRetSame.eventWaiters⟩,
              hRetSame.contexts, hRetSame.nextId, hRetSame.cfgFinished⟩
          have hWfBase : ({ qRet with sourceDepth := q.sourceDepth } : QueueData).WellFormedWith none surplus :=
            ((wellFormedWith_none_iff q).mpr wf).of_structSame hQRetBase
          have hHasA : ∃ e ∈ ({ qRet with sourceDepth := q.sourceDepth } : QueueData).queues,
              ∃ x ∈ e.2, x.id = prep.parent.id :=
            ⟨entry, hRetSame.queues.symm ▸ he, item, hInE, hParent ▸ rfl⟩
          have hIns := insertAfter_sourceComplete_wf hWfBase prep.parent.id prep.client prep.client hHasA
          obtain ⟨hNd, hCtx, hWait, hFg, hCnt, hEv, hQk, hCk, hIdB, hJid, hJb, hJc, hTf, hNf, hUw, hSj, _, hJobs, _, hCfgI, hEnt⟩ := hIns
          let final := (insertAfter qRet prep.parent.id prep.client 0 [.callback (.sourceComplete prep.client)]).1
          have hFinEq : final = { (insertAfter { qRet with sourceDepth := q.sourceDepth } prep.parent.id prep.client 0 [.callback (.sourceComplete prep.client)]).1 with
              sourceDepth := qRet.sourceDepth } := by
            dsimp only [final]
            unfold insertAfter
            cases qRet.queues.find? (fun entry => entry.2.any (·.id == prep.parent.id)) <;> rfl
          have hWfFin : final.WellFormed surplus := by
            rw [hFinEq]
            refine ⟨hNd, hCtx,
              fun n c hg id hid => let ⟨x, ha, hw⟩ := hWait n c hg id hid; ⟨x, ha, hw.resolve_right (by simp)⟩,
              fun j hj hb => let ⟨x, ha, hw⟩ := hFg j hj hb; ⟨x, ha, hw.resolve_right (by simp)⟩,
              ?_,
              fun w hw => let ⟨x, ha, hw⟩ := hEv w hw; ⟨x, ha, hw.resolve_right (by simp)⟩,
              hQk, hCk, hIdB, hJid, hJb, hJc, hTf, hNf, hUw, hSj⟩
            intro k
            have hSD : (get qRet.sourceDepth k).getD 0 = q.openSources k + surplus k + (if prep.client == k then 1 else 0) := by
              rw [hRetSame.depth]; exact (hErrSame.depth ▸ hDepthInc k)
            have hAllSame : ({ qRet with sourceDepth := q.sourceDepth } : QueueData).allItems = q.allItems := by
              simp [QueueData.allItems, qInc, hRetSame.queues]
            have hJobsSame : ({ qRet with sourceDepth := q.sourceDepth } : QueueData).jobs = q.jobs := hRetSame.jobs
            change (get qRet.sourceDepth k).getD 0 =
              (insertAfter { qRet with sourceDepth := q.sourceDepth } prep.parent.id prep.client 0
                [.callback (.sourceComplete prep.client)]).1.jobs.countP (sourceJobFor k) +
              (insertAfter { qRet with sourceDepth := q.sourceDepth } prep.parent.id prep.client 0
                [.callback (.sourceComplete prep.client)]).1.allItems.countP (sourceCallbackFor k) + surplus k
            rw [hSD]
            have hCntK := hCnt k
            rw [hJobs, hCntK, hAllSame, hJobsSame]
            unfold QueueData.openSources
            omega
          have hHeadFin : (items final key).head? = some item := by
            rw [hFinEq]
            exact head_preserved_of_entries (by simpa [items, hRetSame.queues] using hHead)
              hWfBase.queueKeys hQk hEnt
          have hCfgFin : final.cfgFinished = q.cfgFinished := by
            rw [hFinEq]
            exact hCfgI.trans hRetSame.cfgFinished
          change done = final at hSc
          rw [hSc]
          exact ⟨(wellFormedWith_none_iff final).mpr hWfFin, hCfgFin, hHeadFin, fun _ => hFresh⟩
      · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        let batch : SourceBatch := ⟨paths.flatMap Prod.fst, prep.parent.id, prep.command.has 'n',
          !(clientAt st prep.client).any (·.control) && (prep.command.has 'v' || prep.command.verbose),
          !(paths.filterMap Prod.snd).isEmpty⟩
        let newJob : Job := ⟨qErr.nextId, prep, false, .source batch⟩
        let next : QueueData := { qErr with nextId := qErr.nextId + 1, jobs := qErr.jobs ++ [newJob] }
        have hBase : StructSame q { qErr with sourceDepth := q.sourceDepth } :=
          ⟨⟨hErrSame.queues, hErrSame.jobs, hErrSame.channels, rfl, hErrSame.eventWaiters⟩,
            hErrSame.contexts, hErrSame.nextId, hErrSame.cfgFinished⟩
        have hWfB := ((wellFormedWith_none_iff q).mpr wf).of_structSame hBase
        have hWfN : next.WellFormedWith (some prep.parent.id) surplus := by
          refine ⟨hWfB.distinct, hWfB.contexts,
            fun n c hg id hid => let ⟨x, ha, hw⟩ := hWfB.waiters n c hg id hid; ⟨x, ha, hw.imp (fun h => h) (fun h => by simp at h)⟩,
            ?_, ?_,
            fun w hw => let ⟨x, ha, hw⟩ := hWfB.events w hw; ⟨x, ha, hw.imp (fun h => h) (fun h => by simp at h)⟩,
            hWfB.queueKeys, hWfB.channelKeys,
            fun x hx => Nat.lt_succ_of_lt (hWfB.idBound x hx), ?_, ?_, ?_, hWfB.tailFresh,
            hWfB.nonFreshCommand, ?_, ?_, ?_⟩
          · intro j hj hbg
            rcases List.mem_append.mp hj with hOld | hNew
            · obtain ⟨x, ha, hw⟩ := hWfB.foreground j hOld hbg
              exact ⟨x, ha, hw.imp (fun h => h) (fun h => by simp at h)⟩
            · simp only [List.mem_singleton] at hNew; subst hNew
              exact ⟨item, by
                have hIt : itemAt next item.id = itemAt q item.id := by simp [itemAt, next, qInc, hErrSame.queues]
                rw [hParent, hIt]
                exact itemAt_eq_some_of_mem q wf.distinct hMem,
                Or.inr (by rw [hParent])⟩
          · intro k
            change (get qErr.sourceDepth k).getD 0 = next.openSources k + surplus k
            rw [hDepthInc k]
            unfold QueueData.openSources
            have hAllS : next.allItems = q.allItems := by simp [QueueData.allItems, next, qInc, hErrSame.queues]
            rw [hAllS]
            change q.jobs.countP (sourceJobFor k) + q.allItems.countP (sourceCallbackFor k) + surplus k +
              (if prep.client == k then 1 else 0) =
              (qErr.jobs ++ [newJob]).countP (sourceJobFor k) + q.allItems.countP (sourceCallbackFor k) + surplus k
            rw [hErrSame.jobs, List.countP_append]
            simp [qInc, newJob, sourceJobFor]
            omega
          · change ((qErr.jobs ++ [newJob]).map Job.id).Nodup
            rw [List.map_append, List.map_singleton]
            refine List.nodup_append.mpr ⟨hWfB.jobIds, by simp, ?_⟩
            intro a ha b hb eq
            subst eq
            simp only [List.mem_singleton] at hb
            obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
            have hJb : j.id < qErr.nextId := hWfB.jobBound j hj
            simp only [newJob] at hb
            omega
          · intro j hj
            rcases List.mem_append.mp hj with hOld | hNew
            · exact Nat.lt_succ_of_lt (hWfB.jobBound j hOld)
            · simp only [List.mem_singleton] at hNew; subst hNew; exact Nat.lt_succ_self _
          · intro j hj hbg
            rcases List.mem_append.mp hj with hOld | hNew
            · exact hWfB.jobContexts j hOld hbg
            · simp only [List.mem_singleton] at hNew; subst hNew
              rw [hErrSame.contexts]; exact hHasCtx
          · have hPermW : next.waitRefs.Perm (q.waitRefs ++ [prep.parent.id]) := by
              unfold QueueData.waitRefs
              simp only [next, newJob, hErrSame.channels, hErrSame.jobs, hErrSame.eventWaiters,
                List.filter_append, List.filter_cons, Bool.not_false, ↓reduceIte,
                List.filter_nil, List.map_append, List.map_cons, List.map_nil]
              simpa [List.append_assoc] using
                List.Perm.append_left (q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ++
                  (q.jobs.filter (!·.background)).map (fun j => j.prepared.parent.id))
                  (List.perm_append_comm (l₁ := [prep.parent.id]) (l₂ := q.eventWaiters.map EventWaiter.item))
            apply hPermW.symm.nodup
            refine List.nodup_append.mpr ⟨wf.uniqueWaits, by simp, ?_⟩
            intro a ha b hb eq
            subst eq
            simp only [List.mem_singleton] at hb
            rw [hb, hParent] at ha
            exact hNotRef ha
          · intro j hj b hw
            rcases List.mem_append.mp hj with hOld | hNew
            · exact hWfB.sourceJobs j hOld b hw
            · simp only [List.mem_singleton] at hNew; subst hNew
              simp only [newJob, Work.source.injEq] at hw
              subst hw
              exact ⟨rfl, entry, hErrSame.queues.symm ▸ he, ⟨item, hInE, hParent ▸ rfl⟩,
                ⟨item, hInE, hParent ▸ rfl⟩⟩
          · intro pid hp
            have hEq : pid = item.id := (Option.some.inj hp).symm.trans (by rw [hParent])
            exact ⟨entry, hErrSame.queues.symm ▸ he, item, hEHead, hEq.symm, cmd, hBody⟩
        change next.WellFormedWith (some prep.parent.id) (sourceFileSurplus q prep .wait surplus) ∧ _
        rw [show sourceFileSurplus q prep .wait surplus = surplus by simp [sourceFileSurplus]]
        refine ⟨hWfN, hErrSame.cfgFinished, ?_, fun h => (h rfl).elim⟩
        change (items next key).head? = some item
        simpa [items, next, hErrSame.queues] using hHead

theorem sourceFile_wf {q : QueueData} (wf : q.WellFormed surplus) (hCfg : q.cfgFinished = true)
    {key : Option Nat} {item : Item} {cmd : Command} (p : Params) (st : State) (prep : Prepared)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (out : QueueData × Disposition) (ran : sourceFile p st q prep = .ok out) :
    out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) surplus ∧
    out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
    (out.2 ≠ .wait → item.phase = .fresh) := by
  simpa [sourceFileSurplus, hCfg] using sourceFile_wf_phase wf p st prep hParent hBody hHead hFresh out ran

theorem explicitHook_wf {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {item : Item}
    (p : Params) (st : State) (prep : Prepared)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (out : QueueData × Disposition) (ran : explicitHook p st q prep = .ok out) :
    out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) surplus ∧
    out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
    (out.2 ≠ .wait → item.phase = .fresh) := by
  have errGoal : ∀ (msg : Bytes),
      (hookFailure st q prep msg).1.WellFormedWith none surplus ∧
      (hookFailure st q prep msg).1.cfgFinished = q.cfgFinished ∧
      (items (hookFailure st q prep msg).1 key).head? = some item ∧
      ((hookFailure st q prep msg).2 ≠ .wait → item.phase = .fresh) := by
    intro msg
    have s := error_structSame st q prep.client (some prep.command) msg
    exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
      by simpa [hookFailure, items, s.queues] using hHead, fun _ => hFresh⟩
  unfold explicitHook at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran; exact errGoal _
  · split at ran
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran; exact errGoal _
    · simp only [Bind.bind, Except.bind] at ran
      cases hExp : expand p st q prep (valueText (prep.command.args.headD (.text []))) with
      | error _ =>
        rw [hExp] at ran
        simp at ran
      | ok evName =>
        rw [hExp] at ran
        dsimp only at ran
        split at ran
        · split at ran
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
            subst ran; exact errGoal _
          · cases hEnq : enqueueEvent p st q
                ⟨evName, prep.target, Hooks.clientFields st prep.client ++ Hooks.targetFields st prep.target, some st⟩
                (!eventHooksSuppressed p q prep.parent) with
            | error _ => simp [hEnq] at ran
            | ok dOut =>
              simp only [hEnq, Pure.pure, Except.pure, Except.ok.injEq] at ran
              subst ran
              obtain ⟨hWfE, hCfgE, hEntE⟩ := enqueueEvent_wf ((wellFormedWith_none_iff q).mpr wf) p st _ _ dOut hEnq
              have hHdE : (items dOut key).head? = some item := by
                cases hGq : get q.queues key with
                | none => simp [items, hGq] at hHead
                | some list =>
                  have hMemQ := (get_eq_some_iff_mem q.queues wf.queueKeys key list).mp hGq
                  obtain ⟨e', he', hk', hFr⟩ := hEntE (key, list) hMemQ
                  have hGe' := get_of_mem_fst hWfE.queueKeys he' hk'
                  simp only [items, hGq, Option.getD_some] at hHead
                  simp only [items, hGe', Option.getD_some]
                  exact hFr item hHead hFresh (by simp)
              exact ⟨hWfE, hCfgE, hHdE, fun _ => hFresh⟩
        · cases hEnq : enqueueHook p st q evName prep.target (Hooks.field "hook" evName)
              (some { prep.parent with client := prep.client }) with
          | error _ => simp [hEnq] at ran
          | ok dOut =>
            simp only [hEnq, Pure.pure, Except.pure, Except.ok.injEq] at ran
            subst ran
            obtain ⟨hWfE, hCfgE, hEntE⟩ := enqueueHook_wf ((wellFormedWith_none_iff q).mpr wf) p st evName
              prep.target (Hooks.field "hook" evName) (some { prep.parent with client := prep.client }) none false dOut hEnq
            exact ⟨hWfE, hCfgE, head_preserved_of_entries hHead wf.queueKeys hWfE.queueKeys hEntE, fun _ => hFresh⟩

theorem showMonitors_wf {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {item : Item}
    (p : Params) (st : State) (prep : Prepared)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (out : QueueData × Disposition) (ran : showMonitors p st q prep = .ok out) :
    out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) surplus ∧
    out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
    (out.2 ≠ .wait → item.phase = .fresh) := by
  have errGoal : ∀ (msg : Bytes),
      (hookFailure st q prep msg).1.WellFormedWith none surplus ∧
      (hookFailure st q prep msg).1.cfgFinished = q.cfgFinished ∧
      (items (hookFailure st q prep msg).1 key).head? = some item ∧
      ((hookFailure st q prep msg).2 ≠ .wait → item.phase = .fresh) := by
    intro msg
    have s := error_structSame st q prep.client (some prep.command) msg
    exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
      by simpa [hookFailure, items, s.queues] using hHead, fun _ => hFresh⟩
  unfold showMonitors at ran
  cases hNam : prep.command.args.head?.mapM (expand p st q prep ∘ valueText) with
  | error _ => simp [hNam, Bind.bind, Except.bind] at ran
  | ok named =>
    simp only [hNam, Bind.bind, Except.bind] at ran
    split at ran
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran; exact errGoal _
    · rename_i owner name _
      split at ran
      · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
        subst ran; exact errGoal _
      · split at ran
        · simp at ran
        · rename_i lines _
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
          subst ran
          have s := foldl_structSame lines (fun q line => print st q prep.client line) q
            (fun d line => print_structSame st d prep.client line)
          exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
            by simpa [items, s.queues] using hHead, fun _ => hFresh⟩

theorem runShell_wf {q : QueueData} (wf : q.WellFormed surplus) {key : Option Nat} {item : Item}
    {cmd : Command} (p : Params) (st : State) (prep : Prepared)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (out : QueueData × Disposition) (ran : runShell p st q prep = .ok out) :
    out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) surplus ∧
    out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
    (out.2 ≠ .wait → item.phase = .fresh) := by
  have jobOk : ∀ (w : Work), (∀ b, w ≠ .source b) →
      enqueueJob q prep (prep.command.has 'b') w = out →
      out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) surplus ∧
      out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
      (out.2 ≠ .wait → item.phase = .fresh) := by
    intro w nw hEq
    subst hEq
    exact enqueueJob_wf wf prep (prep.command.has 'b') w hParent hBody hHead hFresh nw
  have restOk :
      (do
        if prep.command.has 'C' then
          let some arg := prep.command.args.head? | return ← Except.error (bytes "run-shell -C without command")
          let value ← match arg with
            | .text text => (expand p st q prep text).map Parse.Value.text
            | .block _ => Except.ok arg
          return enqueueJob q prep (prep.command.has 'b') (.commands (some value))
        match prep.command.args with
        | [] => return enqueueJob q prep (prep.command.has 'b') (.commands none)
        | template :: args =>
          let formats := args.zipIdx 1 |>.map fun (pair : Parse.Value × Nat) => (bytes (toString pair.2), valueText pair.1)
          let shellCmd ← expand p st q prep (valueText template) formats
          let result ← shellResult p shellCmd
          return enqueueJob q prep (prep.command.has 'b') (.shell shellCmd result)) = .ok out →
      out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) surplus ∧
      out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
      (out.2 ≠ .wait → item.phase = .fresh) := by
    intro hOk
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
    split at hOk
    · cases hA : prep.command.args.head? with
      | none => simp [hA] at hOk
      | some arg =>
        simp only [hA] at hOk
        cases arg with
        | block cmds =>
          simp only [Except.ok.injEq] at hOk
          exact jobOk (.commands (some (.block cmds))) (fun _ h => by cases h) hOk
        | text text =>
          cases hEx : expand p st q prep text with
          | error _ => simp [hEx, Except.map] at hOk
          | ok v =>
            simp only [hEx, Except.map, Except.ok.injEq] at hOk
            exact jobOk (.commands (some (.text v))) (fun _ h => by cases h) hOk
    · cases hArgs : prep.command.args with
      | nil =>
        simp only [hArgs, Except.ok.injEq] at hOk
        exact jobOk (.commands none) (fun _ h => by cases h) hOk
      | cons template args =>
        simp only [hArgs] at hOk
        cases hEx : expand p st q prep (valueText template) (args.zipIdx 1 |>.map fun (pair : Parse.Value × Nat) => (bytes (toString pair.2), valueText pair.1)) with
        | error _ =>
          rw [hEx] at hOk
          simp at hOk
        | ok sc =>
          rw [hEx] at hOk
          dsimp only at hOk
          cases hSh : shellResult p sc with
          | error _ => simp [hSh] at hOk
          | ok res =>
            simp only [hSh, Except.ok.injEq] at hOk
            exact jobOk (.shell sc res) (fun _ h => by cases h) hOk
  have cwdOk :
      (do
        if let some cwd := prep.command.flag 'c' then
          let _ ← expand p st q prep cwd
        if prep.command.has 'C' then
          let some arg := prep.command.args.head? | return ← Except.error (bytes "run-shell -C without command")
          let value ← match arg with
            | .text text => (expand p st q prep text).map Parse.Value.text
            | .block _ => Except.ok arg
          return enqueueJob q prep (prep.command.has 'b') (.commands (some value))
        match prep.command.args with
        | [] => return enqueueJob q prep (prep.command.has 'b') (.commands none)
        | template :: args =>
          let formats := args.zipIdx 1 |>.map fun (pair : Parse.Value × Nat) => (bytes (toString pair.2), valueText pair.1)
          let shellCmd ← expand p st q prep (valueText template) formats
          let result ← shellResult p shellCmd
          return enqueueJob q prep (prep.command.has 'b') (.shell shellCmd result)) = .ok out →
      out.1.WellFormedWith (if out.2 == .wait then some prep.parent.id else none) surplus ∧
      out.1.cfgFinished = q.cfgFinished ∧ (items out.1 key).head? = some item ∧
      (out.2 ≠ .wait → item.phase = .fresh) := by
    intro hOk
    cases hCwd : prep.command.flag 'c' with
    | none =>
      simp only [hCwd, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
      exact restOk hOk
    | some cwd =>
      simp only [hCwd, Bind.bind, Except.bind, Pure.pure, Except.pure] at hOk
      cases hEx : expand p st q prep cwd with
      | error _ => simp [hEx] at hOk
      | ok _ =>
        simp only [hEx] at hOk
        exact restOk hOk
  unfold runShell at ran
  dsimp only at ran
  cases hD : prep.command.flag 'd' with
  | some delay =>
    simp only [hD] at ran
    cases hChk : delayCheck delay with
    | none => simp [hChk] at ran
    | some okD =>
      cases okD with
      | false =>
        simp only [hChk, Pure.pure, Except.pure, Except.ok.injEq] at ran
        subst ran
        have s := error_structSame st q prep.client (some prep.command) (bytes "invalid delay time: " ++ delay)
        exact ⟨((wellFormedWith_none_iff q).mpr wf).of_structSame s, s.cfgFinished,
          by simpa [items, s.queues] using hHead, fun _ => hFresh⟩
      | true =>
        simp only [hChk, Pure.pure, Except.pure] at ran
        exact cwdOk ran
  | none =>
    simp only [hD] at ran
    split at ran
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact ⟨(wellFormedWith_none_iff q).mpr wf, rfl, hHead, fun _ => hFresh⟩
    · exact cwdOk ran

theorem plan_wf {q : QueueData} (wf : q.WellFormed surplus) (hCfg : q.cfgFinished = true)
    {key : Option Nat} {item : Item} {cmd : Command} (p : Params) (st : State) (prep : Prepared)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (data : QueueData) (disp : Disposition)
    (ran : plan p st q prep = .ok (.complete data disp)) :
    data.WellFormedWith (if disp == .wait then some prep.parent.id else none) surplus ∧
    data.cfgFinished = q.cfgFinished ∧ (items data key).head? = some item ∧
    (disp ≠ .wait → item.phase = .fresh) := by
  obtain ⟨_, _, _, _, _, hMem⟩ := head_pending_mem wf hHead
  have hHasCtx : (get q.contexts prep.parent.context).isSome = true := by
    rw [hParent]; exact wf.contexts item hMem cmd hBody
  unfold plan at ran
  dsimp only at ran
  split at ran
  · cases hIf : ifShell p st q prep with
    | error e => simp [hIf, Except.map] at ran
    | ok res =>
      simp only [hIf, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      unfold ifShell at hIf
      cases hArgs : prep.command.args with
      | nil => simp [hArgs] at hIf
      | cons cond rest1 =>
        cases rest1 with
        | nil => simp [hArgs] at hIf
        | cons yes rest2 =>
          simp only [hArgs] at hIf
          cases hExp : expand p st q prep (valueText cond) with
          | error e => simp [hExp, Bind.bind, Except.bind] at hIf
          | ok expanded =>
            simp only [hExp, Bind.bind, Except.bind] at hIf
            split at hIf
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hIf
              subst hIf
              obtain ⟨hWfB, hCfgB, hEntB⟩ := insertBranch_wf ((wellFormedWith_none_iff q).mpr wf) p st prep
                (formatBranch expanded yes rest2.head?) none (fun _ => hHasCtx)
              have hDispB : ((insertBranch p st q prep (formatBranch expanded yes rest2.head?) none).2 == .wait) = false := by
                unfold insertBranch
                cases formatBranch expanded yes rest2.head? with
                | none => rfl
                | some v =>
                  dsimp only
                  cases (parseBranch p st q prep v (if (none == some false) = true then some prep.parent else none)).2 with
                  | error _ => rfl
                  | ok _ => rfl
              simp only [hDispB, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hWfB, hCfgB, head_preserved_of_entries hHead wf.queueKeys hWfB.queueKeys hEntB, fun _ => hFresh⟩
            · cases hSh : shellResult p expanded with
              | error e => simp [hSh] at hIf
              | ok outcome =>
                simp only [hSh, Pure.pure, Except.pure, Except.ok.injEq] at hIf
                subst hIf
                exact enqueueJob_wf wf prep (prep.command.has 'b') _ hParent hBody hHead hFresh (fun _ h => by cases h)
  · cases hRun : runShell p st q prep with
    | error e => simp [hRun, Except.map] at ran
    | ok res =>
      simp only [hRun, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact runShell_wf wf p st prep hParent hBody hHead hFresh res hRun
  · cases hSf : sourceFile p st q prep with
    | error e => simp [hSf, Except.map] at ran
    | ok res =>
      simp only [hSf, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact sourceFile_wf wf hCfg p st prep hParent hBody hHead hFresh res hSf
  · split at ran
    · cases hWe : waitForEvent st q prep with
      | error e => simp [hWe, Except.map] at ran
      | ok res =>
        simp only [hWe, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact waitForEvent_wf wf st prep hParent hBody hHead hFresh res hWe
    · cases hWf : waitFor st q prep (contextAt q prep.parent.context).commandLine with
      | error e => simp [hWf, Except.map] at ran
      | ok res =>
        simp only [hWf, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact waitFor_wf wf st prep hParent hBody hHead hFresh res hWf
  · split at ran
    · cases hEx : explicitHook p st q prep with
      | error e => simp [hEx, Except.map] at ran
      | ok res =>
        simp only [hEx, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact explicitHook_wf wf p st prep hHead hFresh res hEx
    · simp at ran
  · split at ran
    · cases hSm : showMonitors p st q prep with
      | error e => simp [hSm, Except.map] at ran
      | ok res =>
        simp only [hSm, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact showMonitors_wf wf p st prep hHead hFresh res hSm
    · simp at ran
  · split at ran <;> simp at ran
  · split at ran <;> simp at ran
  · simp at ran

end Tmuxspec.Server.Queue
