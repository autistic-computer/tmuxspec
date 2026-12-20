import Tmuxspec.Server.HooksTermHooks

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem suffixAfterItem_insertAfter_tail {pending : Option Nat} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) (anchor : Nat) (client : Option Nat) (ctx : Nat)
    (hCtxSome : (get q.contexts ctx).isSome = true) (cmds : List Command) :
    suffixAfterItem (insertAfter q anchor client ctx (commandBodies cmds)).1.queues
      (insertAfter q anchor client ctx (commandBodies cmds)).2 =
      suffixAfterItem q.queues anchor := by
  have hBodiesNe : commandBodies cmds ≠ [] := by
    cases cmds <;> simp [commandBodies]
  cases hf : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none =>
    simp [insertAfter, hf]
  | some entry =>
    obtain ⟨key, list⟩ := entry
    have hEntryMem : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hf
    have hGet : get q.queues key = some list :=
      (get_eq_some_iff_mem q.queues wf.queueKeys key list).mpr hEntryMem
    have hHas := List.find?_some hf
    obtain ⟨anc, suf, hAft, hAncId, hListEq⟩ := span_split_mem list anchor hHas
    let before := (list.span (·.id != anchor)).1
    let newItems := (mkItems q client ctx (commandBodies cmds)).2
    have hNewNe : newItems ≠ [] := by
      unfold newItems mkItems
      intro hNil
      have hLen : ((commandBodies cmds).zipIdx q.nextId).length = 0 := by
        have := congrArg List.length hNil
        simpa using this
      simp only [List.length_zipIdx] at hLen
      exact hBodiesNe (List.eq_nil_of_length_eq_zero hLen)
    cases hLast : newItems.getLast? with
    | none =>
      exact (hNewNe (List.getLast?_eq_none_iff.mp hLast)).elim
    | some last =>
      have hNewSplit : newItems = newItems.dropLast ++ [last] := by
        have hAux : ∀ (xs : List Item) (l : Item), xs.getLast? = some l → xs = xs.dropLast ++ [l] := by
          intro xs
          induction xs with
          | nil => intro l h; simp at h
          | cons a as ih =>
            cases as with
            | nil => intro l h; simp at h; subst h; rfl
            | cons b bs =>
              intro l h
              have hTail : (b :: bs).getLast? = some l := by simpa [List.getLast?] using h
              have hSub := ih l hTail
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.cons_append]
              exact congrArg (a :: ·) hSub
        exact hAux newItems last hLast
      have hRes1 : (insertAfter q anchor client ctx (commandBodies cmds)).1 =
          setItems (mkItems q client ctx (commandBodies cmds)).1 key (before ++ [anc] ++ newItems ++ suf) := by
        unfold insertAfter; rw [hf]; dsimp only [before, newItems]; rw [hAft]; rfl
      have hRes2 : (insertAfter q anchor client ctx (commandBodies cmds)).2 = last.id := by
        unfold insertAfter; rw [hf]; dsimp only [newItems]; rw [hLast]; rfl
      have hWf' : (insertAfter q anchor client ctx (commandBodies cmds)).1.WellFormedWith pending surplus :=
        (insertAfter_wf wf anchor client ctx (commandBodies cmds) (fun _ _ _ _ => hCtxSome) (fun b hb owner hB => by
          cases cmds with
          | nil => simp [commandBodies] at hb; subst hb; cases hB
          | cons c cs =>
            simp only [commandBodies, List.mem_map] at hb
            obtain ⟨_, _, rfl⟩ := hb
            cases hB)).1
      let full := before ++ [anc] ++ newItems ++ suf
      have hFullSplit : full = (before ++ [anc] ++ newItems.dropLast) ++ last :: suf := by
        dsimp only [full]; rw [hNewSplit]; simp [List.append_assoc]
      have hLastInFull : last ∈ full := by
        rw [hFullSplit]; exact List.mem_append_right _ (List.mem_cons_self ..)
      have hQ'Queues : (insertAfter q anchor client ctx (commandBodies cmds)).1.queues = put q.queues key full := by
        rw [hRes1]; rfl
      have hFullMem : (key, full) ∈ (insertAfter q anchor client ctx (commandBodies cmds)).1.queues := by
        rw [hQ'Queues]
        exact (get_eq_some_iff_mem _ (put_keys_nodup q.queues key full wf.queueKeys) key full).mp
          (get_put_same q.queues key full)
      have hFind' : (insertAfter q anchor client ctx (commandBodies cmds)).1.queues.find?
          (fun e => e.2.any (·.id == last.id)) = some (key, full) := by
        cases hF2 : (insertAfter q anchor client ctx (commandBodies cmds)).1.queues.find?
            (fun e => e.2.any (·.id == last.id)) with
        | none =>
          have hAny : (key, full).2.any (·.id == last.id) = true :=
            List.any_eq_true.mpr ⟨last, hLastInFull, beq_self_eq_true _⟩
          have := List.find?_eq_none.mp hF2 (key, full) hFullMem
          simp [hAny] at this
        | some e2 =>
          have hE2Mem := List.mem_of_find?_eq_some hF2
          have hE2Any := List.find?_some hF2
          obtain ⟨x, hx, hxId⟩ := List.any_eq_true.mp hE2Any
          by_cases hEq : e2 = (key, full)
          · rw [hEq]
          · exfalso
            exact flatMap_nodup_disjoint hWf'.queueKeys hWf'.distinct hE2Mem hFullMem hEq hx hLastInFull (beq_iff_eq.mp hxId)
      have hFullNd : (full.map Item.id).Nodup := by
        have hSub : ∀ a, a ∈ full.map Item.id → a ∈ ((insertAfter q anchor client ctx (commandBodies cmds)).1.queues.flatMap Prod.snd).map Item.id := by
          intro a ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          exact List.mem_map.mpr ⟨x, List.mem_flatMap.mpr ⟨(key, full), hFullMem, hx⟩, rfl⟩
        have hNd := hWf'.distinct
        obtain ⟨restF, hPF, _⟩ := flatMap_put_perm (insertAfter q anchor client ctx (commandBodies cmds)).1.queues
          (fun xs => xs) key full full ((get_eq_some_iff_mem _ hWf'.queueKeys key full).mpr hFullMem)
        have hNd2 : ((full ++ restF).map Item.id).Nodup := (hPF.map Item.id).nodup_iff.mp hNd
        rw [List.map_append, List.nodup_append] at hNd2
        exact hNd2.1
      have hDropFull : (full.dropWhile (·.id != last.id)).drop 1 = suf := by
        rw [hFullSplit]
        have hPreNe : ∀ x ∈ before ++ [anc] ++ newItems.dropLast, (x.id != last.id) = true := by
          intro x hx
          rw [hFullSplit, List.map_append, List.map_cons, List.nodup_append] at hFullNd
          have hNe : x.id ≠ last.id := fun eq =>
            hFullNd.2.2 x.id (List.mem_map.mpr ⟨x, hx, rfl⟩) last.id (List.mem_cons_self ..) eq
          simp [hNe]
        have hDW : ∀ (pre : List Item), (∀ x ∈ pre, (x.id != last.id) = true) →
            (pre ++ last :: suf).dropWhile (·.id != last.id) = last :: suf := by
          intro pre
          induction pre with
          | nil => intro _; simp [List.dropWhile]
          | cons a as ih =>
            intro hAll
            simp only [List.cons_append, List.dropWhile, hAll a (List.mem_cons_self ..)]
            exact ih (fun x hx => hAll x (List.mem_cons_of_mem a hx))
        rw [hDW _ hPreNe]; rfl
      have hDropOrig : (list.dropWhile (·.id != anchor)).drop 1 = suf := by
        have hListNd : (list.map Item.id).Nodup := by
          obtain ⟨restL, hPL, _⟩ := flatMap_put_perm q.queues (fun xs => xs) key list list hGet
          have hNd2 : ((list ++ restL).map Item.id).Nodup := (hPL.map Item.id).nodup_iff.mp wf.distinct
          rw [List.map_append, List.nodup_append] at hNd2
          exact hNd2.1
        rw [hListEq]
        have hPreNe : ∀ x ∈ before, (x.id != anchor) = true := by
          intro x hx
          rw [hListEq, List.map_append, List.map_cons, List.nodup_append] at hListNd
          have hNe : x.id ≠ anchor := fun eq =>
            hListNd.2.2 x.id (List.mem_map.mpr ⟨x, hx, rfl⟩) anc.id (List.mem_cons_self ..) (eq.trans hAncId.symm)
          simp [hNe]
        have hDW : ∀ (pre : List Item), (∀ x ∈ pre, (x.id != anchor) = true) →
            (pre ++ anc :: suf).dropWhile (·.id != anchor) = anc :: suf := by
          intro pre
          induction pre with
          | nil => intro _; simp [List.dropWhile, hAncId]
          | cons a as ih =>
            intro hAll
            simp only [List.cons_append, List.dropWhile, hAll a (List.mem_cons_self ..)]
            exact ih (fun x hx => hAll x (List.mem_cons_of_mem a hx))
        rw [hDW _ hPreNe]; rfl
      rw [hRes2]
      unfold suffixAfterItem
      rw [hFind', hf]
      exact hDropFull.trans hDropOrig.symm

theorem stepBelow_freshContext {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q) (ctx : Context) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q (freshContext q ctx).1 :=
  stepBelow_of_ctx_same wf (freshContext_wf wf ctx).1 cb (freshContext_ctxBound q cb ctx)
    rfl rfl rfl rfl (ctxPres_freshContext q cb ctx)

theorem changePhase_fold_queues_map (ids : List Nat) (q : QueueData) :
    (ids.foldl (fun d id => changePhase d id .continued) q).queues =
      q.queues.map fun (k, xs) =>
        (k, xs.map fun it => if ids.contains it.id then { it with phase := .continued } else it) := by
  induction ids generalizing q with
  | nil =>
    simp only [List.foldl_nil, List.contains_nil, Bool.false_eq_true, ↓reduceIte]
    symm
    exact list_map_id_of_mem (fun e _ => Prod.ext rfl (list_map_id_of_mem (fun _ _ => rfl)))
  | cons a rest ih =>
    simp only [List.foldl_cons]
    rw [ih (changePhase q a .continued)]
    change (q.queues.map fun (k, xs) => (k, xs.map fun (it : Item) => if it.id == a then { it with phase := .continued } else it)).map
      (fun (k, xs) => (k, xs.map fun (it : Item) => if rest.contains it.id then { it with phase := .continued } else it)) = _
    rw [List.map_map]
    apply List.map_congr_left
    intro ⟨k, xs⟩ _
    simp only [Function.comp_apply, List.map_map]
    congr 1
    apply List.map_congr_left
    intro it _
    simp only [Function.comp_apply, List.contains_cons, Bool.or_eq_true]
    by_cases hA : (it.id == a) = true
    · have hEq : it.id = a := beq_iff_eq.mp hA
      have hA' : (a == it.id) = true := beq_iff_eq.mpr hEq.symm
      simp only [hA, hA', ↓reduceIte, true_or]
      by_cases hR : rest.contains it.id = true <;> simp [hR]
    · have hNe : it.id ≠ a := fun eq => hA (beq_iff_eq.mpr eq)
      have hA' : (a == it.id) = false := beq_false_of_ne (Ne.symm hNe)
      simp only [hA, hA', Bool.false_eq_true, ↓reduceIte, false_or]

theorem changePhase_fold_absorb_head (ids : List Nat) (q : QueueData) {wid : Nat} (hIn : wid ∈ ids) :
    (ids.foldl (fun d id => changePhase d id .continued) (changePhase q wid .continued)).queues =
      (ids.foldl (fun d id => changePhase d id .continued) q).queues := by
  rw [changePhase_fold_queues_map, changePhase_fold_queues_map]
  change (q.queues.map fun (k, xs) => (k, xs.map fun (it : Item) => if it.id == wid then { it with phase := .continued } else it)).map _ = _
  rw [List.map_map]
  apply List.map_congr_left
  intro ⟨k, xs⟩ _
  simp only [Function.comp_apply, List.map_map]
  congr 1
  apply List.map_congr_left
  intro it _
  simp only [Function.comp_apply]
  by_cases hEq : (it.id == wid) = true
  · have hId : it.id = wid := beq_iff_eq.mp hEq
    have hMem : it.id ∈ ids := hId ▸ hIn
    simp [hEq, hMem]
  · simp [hEq]

theorem queueElems_changePhase_fold_below {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {bound : ElemKey} (ids : List Nat) (q : QueueData) (hContLt : ElemLt .cont bound) :
    BelowMSet ElemLt bound
      (queueElems M (ctxRankOf hooks rank) (ids.foldl (fun d id => changePhase d id .continued) q))
      (queueElems M (ctxRankOf hooks rank) q) := by
  induction ids generalizing q with
  | nil => exact belowMSet_refl _
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact belowMSet_trans (ih (changePhase q a .continued))
      (queueElems_changePhase_to_continued_any q a hContLt)

theorem changePhase_head_fresh_to_continued {M : Nat} {hooks : List Bytes} {rank : Bytes → Nat}
    {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    {key : Option Nat} {head : Item} {tail : List Item}
    (hItems : items q key = head :: tail) :
    (queueElems M (ctxRankOf hooks rank) (changePhase q head.id .continued)).Perm
      (.cont :: queueElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting)) := by
  have hGet : get q.queues key = some (head :: tail) := by
    unfold items at hItems
    cases hG : get q.queues key with
    | none => simp [hG] at hItems
    | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
  have hKeyMem : (key, head :: tail) ∈ q.queues := (get_eq_some_iff_mem q.queues wf.queueKeys key _).mp hGet
  have hChgQueues : ∀ ph, (changePhase q head.id ph).queues = put q.queues key ({ head with phase := ph } :: tail) := by
    intro ph
    have hAux : ∀ (qs : List (Option Nat × List Item)),
        (qs.map Prod.fst).Nodup → ((qs.flatMap Prod.snd).map Item.id).Nodup → (key, head :: tail) ∈ qs →
        (qs.map fun (k, xs) => (k, xs.map fun it => if it.id == head.id then { it with phase := ph } else it)) =
          put qs key ({ head with phase := ph } :: tail) := by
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
            have hTailNoHead : tail.map (fun it => if it.id == head.id then { it with phase := ph } else it) = tail := by
              apply list_map_id_of_mem
              intro it hit
              have hNe : it.id ≠ head.id := by
                have hNdH := hINd.1
                rw [List.map_cons, List.nodup_cons] at hNdH
                intro eq
                exact hNdH.1 (List.mem_map.mpr ⟨it, hit, eq⟩)
              simp [beq_false_of_ne hNe]
            exact congrArg ({ head with phase := ph } :: ·) hTailNoHead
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
  have hElemEq : ∀ ph xs, queueListElems M (ctxRankOf hooks rank) (changePhase q head.id ph) xs =
      queueListElems M (ctxRankOf hooks rank) q xs := fun ph xs =>
    queueListElems_congr (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ => ⟨rfl, rfl⟩)
  have hJobsEq : ∀ ph, (changePhase q head.id ph).jobs.map (jobElem M (ctxRankOf hooks rank) (changePhase q head.id ph)) =
      q.jobs.map (jobElem M (ctxRankOf hooks rank) q) := by
    intro ph
    apply List.map_congr_left; intro j _
    refine jobElem_congr ⟨rfl, rfl⟩ (fun _ _ _ => suffixAfterItem_changePhase_cbs q head.id ph _)
      (fun _ _ => suffixAfterItem_changePhase_cbs q head.id ph _)
  obtain ⟨rest, hP1, hP2⟩ := flatMap_put_perm q.queues (queueListElems M (ctxRankOf hooks rank) q)
    key (head :: tail) ({ head with phase := .continued } :: tail) hGet
  obtain ⟨restW, hP1W, hP2W⟩ := flatMap_put_perm q.queues (queueListElems M (ctxRankOf hooks rank) q)
    key (head :: tail) ({ head with phase := .waiting } :: tail) hGet
  have hRestPerm : rest.Perm restW :=
    (List.perm_append_left_iff (queueListElems M (ctxRankOf hooks rank) q (head :: tail))).mp (hP1.symm.trans hP1W)
  have hMC : (changePhase q head.id .continued).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q head.id .continued) e.2) =
      (put q.queues key ({ head with phase := .continued } :: tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) := by
    rw [flatMap_congr (fun e _ => hElemEq .continued e.2), hChgQueues .continued]
  have hMW : (changePhase q head.id .waiting).queues.flatMap (fun e => queueListElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting) e.2) =
      (put q.queues key ({ head with phase := .waiting } :: tail)).flatMap (fun e => queueListElems M (ctxRankOf hooks rank) q e.2) := by
    rw [flatMap_congr (fun e _ => hElemEq .waiting e.2), hChgQueues .waiting]
  unfold queueElems
  rw [hJobsEq .continued, hJobsEq .waiting, hMC, hMW]
  have hContEq : queueListElems M (ctxRankOf hooks rank) q ({ head with phase := .continued } :: tail) =
      .cont :: queueListElems M (ctxRankOf hooks rank) q ({ head with phase := .waiting } :: tail) := rfl
  have h1 : ((put q.queues key ({ head with phase := .continued } :: tail)).flatMap
      (fun e => queueListElems M (ctxRankOf hooks rank) q e.2)).Perm
      (.cont :: ((put q.queues key ({ head with phase := .waiting } :: tail)).flatMap
        (fun e => queueListElems M (ctxRankOf hooks rank) q e.2))) := by
    rw [hContEq] at hP2
    have hP3 := List.Perm.cons ElemKey.cont ((List.Perm.append_left (queueListElems M (ctxRankOf hooks rank) q ({ head with phase := .waiting } :: tail)) hRestPerm).trans hP2W.symm)
    exact hP2.trans (by simpa only [List.cons_append] using hP3)
  exact (List.Perm.append_right _ h1).trans (by simp [List.cons_append])

theorem stepBelow_of_continueItems {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {q out : QueueData}
    (wfQ : q.WellFormedWith pending surplus) (wfOut : out.WellFormedWith pending surplus) (cbQ : CtxBound q)
    (ids : List Nat)
    (hQ : out.queues = (continueItems q ids).queues)
    (hCtx : out.contexts = q.contexts) (hJ : out.jobs = q.jobs)
    (hNid : out.nextId = q.nextId) (hCfg : out.cfgFinished = q.cfgFinished) (hCap : out.capture = q.capture)
    (hWait : ∀ wid ∈ ids, ∀ it, itemAt q wid = some it → PendingWait pending it)
    (hContLt : ElemLt .cont bound) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q out := by
  let foldQ := ids.foldl (fun d id => changePhase d id .continued) q
  have hFoldQ : out.queues = foldQ.queues := hQ
  have hMapQ : out.queues = q.queues.map (fun (k, xs) =>
      (k, xs.map fun it => if ids.contains it.id then { it with phase := .continued } else it)) :=
    hFoldQ.trans (changePhase_fold_queues_map ids q)
  have hItemsMap : ∀ key, items out key =
      (items q key).map (fun it => if ids.contains it.id then { it with phase := .continued } else it) := by
    intro key
    unfold items
    rw [hMapQ]
    have hGetMap : ∀ (qs : List (Option Nat × List Item)),
        get (qs.map fun (k, xs) => (k, xs.map fun it => if ids.contains it.id then { it with phase := .continued } else it)) key =
          (get qs key).map (List.map fun it => if ids.contains it.id then { it with phase := .continued } else it) := by
      intro qs
      induction qs with
      | nil => simp [get]
      | cons r rs ih =>
        obtain ⟨k0, v0⟩ := r
        by_cases hEq : k0 = key
        · subst hEq; simp [get]
        · have hF : (k0 == key) = false := beq_false_of_ne hEq
          simp only [List.map_cons, get, List.find?, hF]
          exact ih
    rw [hGetMap q.queues]
    cases get q.queues key <;> rfl
  have hCbOut : CtxBound out := by
    refine {
      keys := fun c hc => hNid.symm ▸ cbQ.keys c (hCtx ▸ hc)
      items := fun it hit => by
        rw [QueueData.allItems, hMapQ] at hit
        obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
        obtain ⟨⟨k, xs⟩, hInQ, rfl⟩ := List.mem_map.mp hE
        obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
        have hCtxEq : o.context = it.context := by
          by_cases hC : ids.contains o.id = true
          · simp only [hC, ↓reduceIte] at hEq; rw [← hEq]
          · simp only [hC, Bool.false_eq_true, ↓reduceIte] at hEq; rw [← hEq]
        exact hNid.symm ▸ hCtxEq ▸ cbQ.items o (List.mem_flatMap.mpr ⟨(k, xs), hInQ, hO⟩)
    }
  have hCP : CtxPres q out := ⟨by rw [hNid]; exact Nat.le_refl _, fun id _ => by simp [contextAt, hCtx]⟩
  have hFoldFields : foldQ.contexts = q.contexts ∧ foldQ.jobs = q.jobs := by
    have hAux : ∀ (ls : List Nat) (d : QueueData),
        (ls.foldl (fun d id => changePhase d id .continued) d).contexts = d.contexts ∧
        (ls.foldl (fun d id => changePhase d id .continued) d).jobs = d.jobs := by
      intro ls
      induction ls with
      | nil => intro d; exact ⟨rfl, rfl⟩
      | cons a as ih => intro d; exact ih (changePhase d a .continued)
    exact hAux ids q
  have hElemOutFold : queueElems M (ctxRankOf hooks rank) out = queueElems M (ctxRankOf hooks rank) foldQ := by
    have hCtxEq : ∀ cid, contextAt out cid = contextAt foldQ cid := fun cid => by
      unfold contextAt; rw [hCtx, hFoldFields.1]
    unfold queueElems
    congr 1
    · rw [hFoldQ]
      apply flatMap_congr; intro e _
      exact queueListElems_congr (fun _ _ _ _ _ _ => by rw [hJ, hFoldFields.2])
        (fun _ _ _ _ => ⟨by rw [hCtxEq], by rw [hCtxEq]⟩)
    · rw [hJ, hFoldFields.2]
      apply List.map_congr_left; intro j _
      refine jobElem_congr ⟨by rw [hCtxEq], by rw [hCtxEq]⟩
        (fun _ _ _ => by rw [hFoldQ]) (fun _ _ => by unfold sourceJobDepth; rw [hFoldQ])
  refine {
    wf := wfOut
    cb := hCbOut
    cp := hCP
    cfg := hCfg
    cap := hCap
    jobs := hJ
    openEq := fun k => by
      unfold QueueData.openSources QueueData.allItems
      rw [hJ, hMapQ]
      congr 1
      have hCount : ∀ (qs : List (Option Nat × List Item)),
          ((qs.map fun (k0, xs) => (k0, xs.map fun it => if ids.contains it.id then { it with phase := .continued } else it)).flatMap Prod.snd).countP (sourceCallbackFor k) =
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
            congr 1
            split <;> rfl
      exact hCount q.queues
    headIdPres := fun key head hA => by
      cases hL : items q key with
      | nil => simp [hL] at hA
      | cons hd tl =>
        rw [hL, List.head?_cons, Option.some.injEq] at hA; subst hA
        have hOutL : items out key = (if ids.contains hd.id then { hd with phase := .continued } else hd) ::
            tl.map (fun it => if ids.contains it.id then { it with phase := .continued } else it) := by
          rw [hItemsMap, hL]; rfl
        let hd' := if ids.contains hd.id then { hd with phase := .continued } else hd
        have hId' : hd'.id = hd.id := by dsimp only [hd']; split <;> rfl
        have hBody' : hd'.body = hd.body := by dsimp only [hd']; split <;> rfl
        have hCtx' : hd'.context = hd.context := by dsimp only [hd']; split <;> rfl
        have hCl' : hd'.client = hd.client := by dsimp only [hd']; split <;> rfl
        have hCbs : sourceCbsBehind ((items out key).drop 1) = sourceCbsBehind ((items q key).drop 1) := by
          rw [hOutL, hL]
          simp only [List.drop_succ_cons, List.drop_zero]
          unfold sourceCbsBehind
          have hAuxC : ∀ (xs : List Item),
              (xs.map fun it => if ids.contains it.id then { it with phase := .continued } else it).countP isSourceCompleteCb =
                xs.countP isSourceCompleteCb := by
            intro xs
            induction xs with
            | nil => rfl
            | cons x xs' ihx =>
              simp only [List.map_cons, List.countP_cons, ihx]
              congr 1
              by_cases hC : ids.contains x.id = true
              · simp only [hC, ↓reduceIte, isSourceCompleteCb] ; rfl
              · simp only [hC, Bool.false_eq_true, ↓reduceIte, isSourceCompleteCb] ; rfl
          exact hAuxC tl
        have hIdsMap : (tl.map fun it => if ids.contains it.id then { it with phase := .continued } else it).map Item.id = tl.map Item.id := by
          rw [List.map_map]
          apply List.map_congr_left; intro x _; simp only [Function.comp_apply]; split <;> rfl
        refine ⟨hd', by rw [hOutL]; rfl, hId', hBody', hCtx', hCl', ?_, ?_, hL ▸ hCbs, ?_⟩
        · intro hF
          cases hIn : ids.contains hd.id with
          | true =>
            right
            have hInM := List.contains_iff_mem.mp hIn
            have hHdMem : hd ∈ q.allItems := by
              unfold items at hL
              cases hG : get q.queues key with
              | none => simp [hG] at hL
              | some xs =>
                simp only [hG, Option.getD_some] at hL
                exact List.mem_flatMap.mpr ⟨(key, xs), (get_eq_some_iff_mem q.queues wfQ.queueKeys key xs).mp hG, by rw [hL]; simp⟩
            have hPW := hWait hd.id hInM hd (itemAt_eq_some_of_mem q wfQ.distinct hHdMem)
            rcases hPW with hW | hP
            · rw [hF] at hW; cases hW
            · exact ⟨hP, by dsimp only [hd']; rw [hIn]; rfl⟩
          | false => left; dsimp only [hd']; rw [hIn]; exact hF
        · intro hC
          cases hIn : ids.contains hd.id <;> (dsimp only [hd']; rw [hIn]; first | rfl | exact hC)
        · unfold itemDepth
          rw [hJ, hCbs, hOutL, hL]
          simp only [List.drop_succ_cons, List.drop_zero, List.map_cons, hId', hIdsMap]
    oldOfLt := fun it hit _ => by
      rw [QueueData.allItems, hMapQ] at hit
      obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
      obtain ⟨⟨k, xs⟩, hInQ, rfl⟩ := List.mem_map.mp hE
      obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
      cases hC : ids.contains o.id <;>
        (simp only [hC, ↓reduceIte, Bool.false_eq_true] at hEq; subst hEq;
          exact ⟨o, List.mem_flatMap.mpr ⟨(k, xs), hInQ, hO⟩, rfl, rfl, rfl, rfl⟩)
    allItemsOk := fun it hit => by
      rw [QueueData.allItems, hMapQ] at hit
      obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
      obtain ⟨⟨k, xs⟩, hInQ, rfl⟩ := List.mem_map.mp hE
      obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
      cases hC : ids.contains o.id <;>
        (simp only [hC, ↓reduceIte, Bool.false_eq_true] at hEq; subst hEq;
          exact Or.inl ⟨o, List.mem_flatMap.mpr ⟨(k, xs), hInQ, hO⟩, rfl, rfl, rfl, rfl⟩)
    elems := by
      rw [hElemOutFold]
      exact queueElems_changePhase_fold_below ids q hContLt
    droppedIfCont := fun key head tailA head' hLA hF hB hC hBoundHead restA hPermA => by
      have hOutL : items out key = (if ids.contains head.id then { head with phase := .continued } else head) ::
          tailA.map (fun it => if ids.contains it.id then { it with phase := .continued } else it) := by
        rw [hItemsMap, hLA]; rfl
      rw [hOutL, List.head?_cons, Option.some.injEq] at hB
      have hIn : head.id ∈ ids := by
        by_cases hMem : ids.contains head.id = true
        · exact List.contains_iff_mem.mp hMem
        · simp only [hMem, Bool.false_eq_true, ↓reduceIte] at hB
          subst hB; rw [hF] at hC; cases hC
      have hHdMem : head ∈ q.allItems := by
        unfold items at hLA
        cases hG : get q.queues key with
        | none => simp [hG] at hLA
        | some xs =>
          simp only [hG, Option.getD_some] at hLA
          exact List.mem_flatMap.mpr ⟨(key, xs), (get_eq_some_iff_mem q.queues wfQ.queueKeys key xs).mp hG, by rw [hLA]; simp⟩
      have hPend : pending = some head.id := by
        have hPW := hWait head.id hIn head (itemAt_eq_some_of_mem q wfQ.distinct hHdMem)
        rcases hPW with hW | hP
        · rw [hF] at hW; cases hW
        · exact hP
      obtain ⟨cmd, hCmd⟩ : ∃ cmd, head.body = .command cmd := by
        obtain ⟨e, hE, x, hX, hXid, hCmd⟩ := wfQ.pendingHead head.id hPend
        have hXIn : x ∈ q.allItems := List.mem_flatMap.mpr ⟨e, hE, List.mem_of_head? hX⟩
        have hAt1 := itemAt_eq_some_of_mem q wfQ.distinct hXIn
        have hAt2 := itemAt_eq_some_of_mem q wfQ.distinct hHdMem
        rw [hXid] at hAt1
        have hEqX : x = head := Option.some.inj (hAt1.symm.trans hAt2)
        subst hEqX; exact hCmd
      have hBoundEq := hBoundHead cmd hCmd
      have hPermQ := queueElems_head_fresh_to_waiting (M := M) (hooks := hooks) (rank := rank) wfQ hLA hF hCmd
      rw [← hBoundEq] at hPermQ
      have hRestPerm : (queueElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting)).Perm restA :=
        (hPermQ.symm.trans hPermA).cons_inv
      have hPermCont := changePhase_head_fresh_to_continued (M := M) (hooks := hooks) (rank := rank) wfQ hLA
      have hContBelow : BelowMSet ElemLt bound
          (queueElems M (ctxRankOf hooks rank) (changePhase q head.id .continued)) restA :=
        ⟨[.cont], restA, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hContLt,
          List.Sublist.refl _, by simpa only [List.singleton_append] using hPermCont.trans (List.Perm.cons .cont hRestPerm)⟩
      let q1 := changePhase q head.id .continued
      let foldQ1 := ids.foldl (fun d id => changePhase d id .continued) q1
      have hFoldQ1Q : foldQ1.queues = foldQ.queues := changePhase_fold_absorb_head ids q hIn
      have hFold1Fields : foldQ1.contexts = q.contexts ∧ foldQ1.jobs = q.jobs := by
        have hAux : ∀ (ls : List Nat) (d : QueueData),
            (ls.foldl (fun d id => changePhase d id .continued) d).contexts = d.contexts ∧
            (ls.foldl (fun d id => changePhase d id .continued) d).jobs = d.jobs := by
          intro ls
          induction ls with
          | nil => intro d; exact ⟨rfl, rfl⟩
          | cons a as ih => intro d; exact ih (changePhase d a .continued)
        exact hAux ids q1
      have hElemsEq1 : queueElems M (ctxRankOf hooks rank) foldQ = queueElems M (ctxRankOf hooks rank) foldQ1 := by
        have hCtxEq1 : ∀ cid, contextAt foldQ cid = contextAt foldQ1 cid := fun cid => by
          unfold contextAt; rw [hFoldFields.1, hFold1Fields.1]
        unfold queueElems
        congr 1
        · rw [hFoldQ1Q]
          apply flatMap_congr; intro e _
          exact queueListElems_congr (fun _ _ _ _ _ _ => by rw [hFoldFields.2, hFold1Fields.2])
            (fun _ _ _ _ => ⟨by rw [hCtxEq1], by rw [hCtxEq1]⟩)
        · rw [hFoldFields.2, hFold1Fields.2]
          apply List.map_congr_left; intro j _
          refine jobElem_congr ⟨by rw [hCtxEq1], by rw [hCtxEq1]⟩
            (fun _ _ _ => by rw [hFoldQ1Q]) (fun _ _ => by unfold sourceJobDepth; rw [hFoldQ1Q])
      rw [hElemOutFold, hElemsEq1]
      exact belowMSet_trans (queueElems_changePhase_fold_below ids q1 hContLt) hContBelow
  }

theorem print_capture (st : State) (q : QueueData) (c : Option Nat) (line : Bytes) :
    (print st q c line).capture = q.capture := by
  have hReplyCap : ∀ (acc : QueueData) c r, (reply acc c r).capture = acc.capture := by
    intro acc c r; unfold reply; split
    · rfl
    · cases c with
      | none => rfl
      | some id => dsimp only; split <;> rfl
  unfold print
  cases (clientAt st c).bind (printStream st) <;> exact hReplyCap _ _ _

theorem error_capture (st : State) (q : QueueData) (c : Option Nat) (cmd : Option Command) (msg : Bytes) :
    (error st q c cmd msg).capture = q.capture := by
  have hReplyCap : ∀ (acc : QueueData) c r, (reply acc c r).capture = acc.capture := by
    intro acc c r; unfold reply; split
    · rfl
    · cases c with
      | none => rfl
      | some id => dsimp only; split <;> rfl
  unfold error
  cases c with
  | none => dsimp only; split <;> exact hReplyCap _ _ _
  | some id =>
    cases clientAt st (some id) with
    | none => dsimp only; split <;> exact hReplyCap _ _ _
    | some cl => dsimp only; split <;> exact hReplyCap _ _ _

theorem stepBelow_notifyEventWaiters {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey}
    {st : State} {q out : QueueData} {payload : Hooks.Payload}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (hContLt : ElemLt .cont bound)
    (ran : notifyEventWaiters p st q payload = .ok out) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q out := by
  obtain ⟨hWfOut, hCfgOut, _⟩ := notifyEventWaiters_wf wf p st payload out ran
  let stepFn : QueueData × List EventWaiter → EventWaiter → Except Bytes (QueueData × List EventWaiter) :=
    fun (q, kept) w => do
      if ignoresWaitEvent st payload w then return (q, w :: kept)
      let item := itemAt q w.item
      let client := item.bind Item.client
      let q := if w.verbose then (eventPrintFields payload).foldl (fun (q : QueueData) (kv : Bytes × Bytes) =>
        print st q client (kv.1 ++ [61] ++ kv.2)) q else q
      let accepted ← match w.filter with
        | none => Except.ok true
        | some template =>
          let locals := Hooks.field "command" (bytes "wait-for") ++
            (item.map (fun (it : Item) => (contextAt q it.context).formats)).getD [] ++ eventFields payload
          let expanded := match p.eventFilter with
            | some expand => expand st q client locals template
            | none => p.expand p.given st q {} {} locals template
          match expanded with
          | none => Except.error (bytes "wait-for event filter expansion")
          | some value => Except.ok (!value.isEmpty && value != [48])
      if accepted then return (continueItems q [w.item], kept)
      return (q, w :: kept)
  have foldSpec : ∀ (ws : List EventWaiter) (d : QueueData) (kept : List EventWaiter)
      (res : QueueData × List EventWaiter),
      ws.foldlM stepFn (d, kept) = .ok res →
      ∃ (woken : List Nat),
        (∀ wid ∈ woken, wid ∈ ws.map EventWaiter.item) ∧
        res.1.queues = (continueItems d woken).queues ∧
        res.1.contexts = d.contexts ∧ res.1.jobs = d.jobs ∧
        res.1.nextId = d.nextId ∧ res.1.cfgFinished = d.cfgFinished ∧ res.1.capture = d.capture := by
    intro ws
    induction ws with
    | nil =>
      intro d kept res hFold
      simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hFold
      subst hFold
      exact ⟨[], (fun _ h => by cases h), rfl, rfl, rfl, rfl, rfl, rfl⟩
    | cons w rest ih =>
      intro d kept res hFold
      simp only [List.foldlM_cons, Bind.bind, Except.bind] at hFold
      cases hStep : stepFn (d, kept) w with
      | error e => simp [hStep] at hFold
      | ok mid =>
        simp only [hStep] at hFold
        obtain ⟨woken, hSub, hQ, hCtx, hJ, hNid, hCfg, hCap⟩ := ih mid.1 mid.2 res hFold
        have hPrintSame (client : Option Nat) : StructSame d (if w.verbose then
            (eventPrintFields payload).foldl (fun (q : QueueData) (kv : Bytes × Bytes) =>
              print st q client (kv.1 ++ [61] ++ kv.2)) d
            else d) ∧
            (if w.verbose then (eventPrintFields payload).foldl (fun (q : QueueData) (kv : Bytes × Bytes) =>
              print st q client (kv.1 ++ [61] ++ kv.2)) d else d).capture = d.capture := by
          split
          · refine ⟨foldl_structSame _ _ d (fun acc kv => print_structSame st acc client (kv.1 ++ [61] ++ kv.2)), ?_⟩
            have hFC : ∀ (fs : List (Bytes × Bytes)) (acc : QueueData),
                (fs.foldl (fun q kv => print st q client (kv.1 ++ [61] ++ kv.2)) acc).capture = acc.capture := by
              intro fs
              induction fs with
              | nil => intro acc; rfl
              | cons f fs' ihf => intro acc; exact (ihf _).trans (print_capture st acc client _)
            exact hFC _ d
          · exact ⟨StructSame.refl d, rfl⟩
        have hMidCases : (StructSame d mid.1 ∧ mid.1.capture = d.capture) ∨
            (mid.1.queues = (changePhase d w.item .continued).queues ∧
             mid.1.contexts = d.contexts ∧ mid.1.jobs = d.jobs ∧
             mid.1.nextId = d.nextId ∧ mid.1.cfgFinished = d.cfgFinished ∧ mid.1.capture = d.capture) := by
          dsimp only [stepFn] at hStep
          split at hStep
          · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hStep
            subst hStep
            exact Or.inl ⟨StructSame.refl d, rfl⟩
          · obtain ⟨hs1, hCap1⟩ := hPrintSame ((itemAt d w.item).bind Item.client)
            cases hFilt : w.filter with
            | none =>
              simp only [hFilt, Bind.bind, Except.bind, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
              rw [← hStep]
              exact Or.inr ⟨changePhase_queues_comm _ d w.item .continued hs1.queues,
                hs1.contexts, hs1.jobs, hs1.nextId, hs1.cfgFinished, hCap1⟩
            | some template =>
              rw [hFilt] at hStep
              dsimp only at hStep
              split at hStep
              · simp [Bind.bind, Except.bind] at hStep
              · rename_i value _
                simp only [Bind.bind, Except.bind] at hStep
                by_cases hVal : (!value.isEmpty && value != [48]) = true
                · simp only [hVal, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                  rw [← hStep]
                  exact Or.inr ⟨changePhase_queues_comm _ d w.item .continued hs1.queues,
                    hs1.contexts, hs1.jobs, hs1.nextId, hs1.cfgFinished, hCap1⟩
                · simp only [hVal, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                  rw [← hStep]
                  exact Or.inl ⟨hs1, hCap1⟩
        rcases hMidCases with ⟨hsMid, hMCap⟩ | ⟨hMQ, hMCtx, hMJ, hMNid, hMCfg, hMCap⟩
        · exact ⟨woken, fun wid hw => List.mem_cons_of_mem _ (hSub wid hw),
            hQ.trans (continueItems_queues_comm mid.1 d woken hsMid.queues),
            hCtx.trans hsMid.contexts, hJ.trans hsMid.jobs, hNid.trans hsMid.nextId,
            hCfg.trans hsMid.cfgFinished, hCap.trans hMCap⟩
        · exact ⟨w.item :: woken, fun wid hw => by
              rcases List.mem_cons.mp hw with rfl | hR
              · exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (hSub wid hR),
            hQ.trans ((continueItems_queues_comm mid.1 (changePhase d w.item .continued) woken hMQ).trans
              (continueItems_cons_queues d w.item woken)),
            hCtx.trans hMCtx, hJ.trans hMJ, hNid.trans hMNid, hCfg.trans hMCfg, hCap.trans hMCap⟩
  have ran' : (do
      let (q, kept) ← q.eventWaiters.foldlM stepFn (q, [])
      return { q with eventWaiters := kept.reverse }) = .ok out := ran
  cases hF : q.eventWaiters.foldlM stepFn (q, []) with
  | error e => rw [hF] at ran'; simp [Bind.bind, Except.bind] at ran'
  | ok res =>
    rw [hF] at ran'
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran'
    subst ran'
    obtain ⟨woken, hSub, hQ, hCtx, hJ, hNid, hCfg, hCap⟩ := foldSpec q.eventWaiters q [] res hF
    refine stepBelow_of_continueItems wf hWfOut cb woken hQ hCtx hJ hNid hCfg hCap ?_ hContLt
    intro wid hw it hat
    obtain ⟨w, hWIn, hWEq⟩ := List.mem_map.mp (hSub wid hw)
    obtain ⟨it', hat', hPW⟩ := wf.events w hWIn
    rw [hWEq] at hat'
    have hEqIt : it' = it := Option.some.inj (hat'.symm.trans hat)
    subst hEqIt; exact hPW

theorem stepBelow_insertHook {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey}
    {st : State} {q out : QueueData} {prep : Prepared} {name : Bytes}
    {target : Option Find.FindState} {client : Option Nat}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hSt : StateOk st)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hCbLt : ElemLt .callback bound)
    (hNoHookBound : (contextAt q prep.parent.context).noHooks = false →
      ∀ c, ElemLt (.active 1
        (M - (sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) +
          sourceJobsCovering q.jobs ((suffixAfterItem q.queues prep.parent.id).map Item.id)))
        1 hooks.length (cmdBlockDepth c) 1) bound ∧
        ∀ r < hooks.length, ElemLt (.active 1
          (M - (sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) +
            sourceJobsCovering q.jobs ((suffixAfterItem q.queues prep.parent.id).map Item.id)))
          1 r (cmdBlockDepth c) 1) bound)
    (ran : insertHook p st q prep name target client = .ok out) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q out := by
  unfold insertHook at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact stepBelow_refl wf cb
  · rename_i hNotNH
    have hNHFalse : (contextAt q prep.parent.context).noHooks = false := by
      cases h : (contextAt q prep.parent.context).noHooks with
      | false => rfl
      | true => exact (hNotNH h).elim
    cases hOpt : hookOption st ((target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {}) name with
    | none =>
      simp only [hOpt, Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran
      exact stepBelow_refl wf cb
    | some pair =>
      obtain ⟨owner, entry⟩ := pair
      simp only [hOpt] at ran
      let tracked := trackHook p q owner name
      have hTrackSS : StructSame q tracked := trackHook_structSame p q owner name
      have hTrackCap : tracked.capture = q.capture := by
        unfold tracked trackHook countHook; split <;> rfl
      have hSBTrack : StepBelow (surplus := surplus) p hooks calls M rank pending bound q tracked :=
        stepBelow_of_structSame wf cb hTrackSS hTrackCap
      let hookCur := validCurrent (toFind p.given st)
        ((target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {})
      let hookCtx : Context := {
        current := hookCur
        savedTarget := if p.literalCaller then saveContextTarget st hookCur else none
        noHooks := true
        formats := hookFormats name prep.command
        commandLine := (contextAt q prep.parent.context).commandLine }
      let q0 := (freshContext tracked hookCtx).1
      let ctx := (freshContext tracked hookCtx).2
      have hSB0 : StepBelow (surplus := surplus) p hooks calls M rank pending bound q q0 :=
        stepBelow_trans wf cb hSBTrack (stepBelow_freshContext hSBTrack.wf hSBTrack.cb hookCtx)
      have hCtxLt0 : ctx < q0.nextId := Nat.lt_succ_self _
      have hCtxGet0 : get q0.contexts ctx = some hookCtx := get_put_same tracked.contexts tracked.nextId hookCtx
      have hSuf0 : suffixAfterItem q0.queues prep.parent.id = suffixAfterItem q.queues prep.parent.id := by
        have hEq : q0.queues = q.queues := hTrackSS.queues
        rw [hEq]
      have hJobs0 : q0.jobs = q.jobs := hTrackSS.jobs
      let parseCtx := { p.parseContext st { client := client, current := (target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {} }
          ((target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {}) with
        flags := { oneGroup := true, noAlias := true, parseOnly := true } }
      let bodyFn : QueueData × Nat → Options.Key × Options.Scalar → Except Bytes (QueueData × Nat) :=
        fun (q, tail) pair => do
          let (.index index, .command text) := pair | return ← Except.error (bytes "invalid hook option value")
          if let some cmds := p.hookCommands st owner name index text then
            return insertAfter q tail client ctx (commandBodies cmds)
          let (q, result, _) := parseInto p parseCtx q false text
          match result with
          | .error _ => Except.error (bytes "stored hook command list unavailable")
          | .ok cmds => Except.ok (insertAfter q tail client ctx (commandBodies cmds))
      have hElemFor : ∀ (d : QueueData) (tail : Nat) (cmds : List Command),
          get d.contexts ctx = some hookCtx →
          suffixAfterItem d.queues tail = suffixAfterItem q.queues prep.parent.id →
          d.jobs = q.jobs →
          ∀ c ∈ cmds, ElemLt (.active (globalTierOf (contextAt d ctx))
            (M - (sourceCbsBehind (suffixAfterItem d.queues tail) +
              sourceJobsCovering d.jobs ((suffixAfterItem d.queues tail).map Item.id)))
            1 (ctxRankOf hooks rank (contextAt d ctx)) (cmdBlockDepth c) 1) bound := by
        intro d tail cmds hG hSuf hJ c _
        have hCtxEq : contextAt d ctx = hookCtx := by simp [contextAt, hG]
        rw [hCtxEq, hSuf, hJ]
        have hGT : globalTierOf hookCtx = 1 := rfl
        rw [hGT]
        have hRankLe := ctxRankOf_le_len hRankLt (c := hookCtx) rfl
        rcases Nat.lt_or_eq_of_le hRankLe with hLt | hEq
        · exact (hNoHookBound hNHFalse c).2 _ hLt
        · rw [hEq]; exact (hNoHookBound hNHFalse c).1
      have hFold : ∀ (vals : List (Options.Key × Options.Scalar)) (d : QueueData) (tail : Nat) (res : QueueData × Nat),
          (∀ x ∈ vals, x ∈ Options.options_array_items entry) →
          d.WellFormedWith pending surplus → CtxBound d →
          ctx < d.nextId → get d.contexts ctx = some hookCtx →
          suffixAfterItem d.queues tail = suffixAfterItem q.queues prep.parent.id →
          d.jobs = q.jobs →
          vals.foldlM bodyFn (d, tail) = .ok res →
          StepBelow (surplus := surplus) p hooks calls M rank pending bound d res.1 := by
        intro vals
        induction vals with
        | nil =>
          intro d tail res _ dwf dcb _ _ _ _ hF
          simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hF
          subst hF; exact stepBelow_refl dwf dcb
        | cons v vs ih =>
          intro d tail res hSub dwf dcb hCLt hCGet hSuf hJ hF
          have hVMem : v ∈ Options.options_array_items entry := hSub v (List.mem_cons_self ..)
          have hSubVs : ∀ x ∈ vs, x ∈ Options.options_array_items entry := fun x hx => hSub x (List.mem_cons_of_mem v hx)
          simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
          cases v with
          | mk k sc =>
            cases k with
            | text _ => simp [bodyFn] at hF
            | index index =>
              cases sc with
              | command text =>
                dsimp only [bodyFn] at hF
                cases hPre : p.hookCommands st owner name index text with
                | some cmds =>
                  simp only [hPre, Pure.pure, Except.pure] at hF
                  have hCmdsOk : ∀ c ∈ cmds, CmdInGraph p hooks calls (contextAt d ctx) c := by
                    intro c hc
                    have hCtxEq : contextAt d ctx = hookCtx := by simp [contextAt, hCGet]
                    rw [hCtxEq]
                    exact hHookBodies st hSt _ name owner entry hOpt index text (Or.inl hVMem) cmds (Or.inl hPre) hookCtx c
                      (get_hookFormats_hook_aux name prep.command) hc
                  have hCSome : (get d.contexts ctx).isSome = true := by simp [hCGet]
                  have hSB1 := stepBelow_insertAfter_commandBodies (M := M) (hooks := hooks) (rank := rank)
                    (bound := bound) dwf dcb tail client ctx hCLt hCSome cmds hCmdsOk
                    ⟨hCbLt, hElemFor d tail cmds hCGet hSuf hJ⟩
                  have hNextCtx : get (insertAfter d tail client ctx (commandBodies cmds)).1.contexts ctx = some hookCtx := by
                    unfold insertAfter; cases d.queues.find? _ <;> exact hCGet
                  have hNextSuf : suffixAfterItem (insertAfter d tail client ctx (commandBodies cmds)).1.queues
                      (insertAfter d tail client ctx (commandBodies cmds)).2 = suffixAfterItem q.queues prep.parent.id :=
                    (suffixAfterItem_insertAfter_tail dwf tail client ctx hCSome cmds).trans hSuf
                  have hSBR := ih _ _ res hSubVs hSB1.wf hSB1.cb (Nat.lt_of_lt_of_le hCLt hSB1.cp.1)
                    hNextCtx hNextSuf (hSB1.jobs.trans hJ) hF
                  exact stepBelow_trans dwf dcb hSB1 hSBR
                | none =>
                  simp only [hPre] at hF
                  have hPS := parseInto_structSame p parseCtx d false text
                  have hPCap : (parseInto p parseCtx d false text).1.capture = d.capture := rfl
                  have hSBP := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
                    (M := M) (rank := rank) (bound := bound) dwf dcb hPS hPCap
                  cases hPR : (parseInto p parseCtx d false text).2.1 with
                  | error _ => simp [hPR] at hF
                  | ok cmds =>
                    simp only [hPR] at hF
                    let d1 := (parseInto p parseCtx d false text).1
                    have hPEq : parseInto p parseCtx d false text = (d1, .ok cmds, (parseInto p parseCtx d false text).2.2) := by
                      cases hP0 : parseInto p parseCtx d false text with
                      | mk a bc =>
                        cases bc with
                        | mk b c =>
                          have hEqB : b = .ok cmds := by simpa [hP0] using hPR
                          subst hEqB; dsimp only [d1]; rw [hP0]
                    have hCGet1 : get d1.contexts ctx = some hookCtx := hPS.contexts.symm ▸ hCGet
                    have hCSome1 : (get d1.contexts ctx).isSome = true := by simp [hCGet1]
                    have hSuf1 : suffixAfterItem d1.queues tail = suffixAfterItem q.queues prep.parent.id := by
                      rw [hPS.queues]; exact hSuf
                    have hJ1 : d1.jobs = q.jobs := hPS.jobs.trans hJ
                    have hCmdsOk : ∀ c ∈ cmds, CmdInGraph p hooks calls (contextAt d1 ctx) c := by
                      intro c hc
                      have hCtxEq : contextAt d1 ctx = hookCtx := by simp [contextAt, hCGet1]
                      rw [hCtxEq]
                      exact hHookBodies st hSt _ name owner entry hOpt index text (Or.inl hVMem) cmds
                        (Or.inr ⟨_, _, _, d, d1, _, rfl, hPEq⟩)
                        hookCtx c (get_hookFormats_hook_aux name prep.command) hc
                    have hSB1 := stepBelow_insertAfter_commandBodies (M := M) (hooks := hooks) (rank := rank)
                      (bound := bound) hSBP.wf hSBP.cb tail client ctx (hPS.nextId ▸ hCLt) hCSome1 cmds hCmdsOk
                      ⟨hCbLt, hElemFor d1 tail cmds hCGet1 hSuf1 hJ1⟩
                    have hNextCtx : get (insertAfter d1 tail client ctx (commandBodies cmds)).1.contexts ctx = some hookCtx := by
                      unfold insertAfter; cases d1.queues.find? _ <;> exact hCGet1
                    have hNextSuf : suffixAfterItem (insertAfter d1 tail client ctx (commandBodies cmds)).1.queues
                        (insertAfter d1 tail client ctx (commandBodies cmds)).2 = suffixAfterItem q.queues prep.parent.id :=
                      (suffixAfterItem_insertAfter_tail hSBP.wf tail client ctx hCSome1 cmds).trans hSuf1
                    have hSBR := ih _ _ res hSubVs hSB1.wf hSB1.cb (Nat.lt_of_lt_of_le (hPS.nextId ▸ hCLt) hSB1.cp.1)
                      hNextCtx hNextSuf (hSB1.jobs.trans hJ1) hF
                    exact stepBelow_trans dwf dcb hSBP (stepBelow_trans hSBP.wf hSBP.cb hSB1 hSBR)
              | _ => simp [bodyFn] at hF
      let keyFn := fun (pair : Options.Key × Options.Scalar) => match pair.1 with | .index n => n | .text _ => 0
      let values := (Options.options_array_items entry).mergeSort (fun a b => keyFn a ≤ keyFn b)
      have ran' : (do let (q, _) ← values.foldlM bodyFn (q0, prep.parent.id); return q) = .ok out := ran
      cases hF : values.foldlM bodyFn (q0, prep.parent.id) with
      | error _ => rw [hF] at ran'; simp [Bind.bind, Except.bind] at ran'
      | ok res =>
        rw [hF] at ran'
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran'
        rw [← ran']
        exact stepBelow_trans wf cb hSB0 (hFold values q0 prep.parent.id res
          (fun x hx => (List.mergeSort_perm _ _).mem_iff.mp hx) hSB0.wf hSB0.cb hCtxLt0 hCtxGet0 hSuf0 hJobs0 hF)

theorem stepBelow_enqueueHook_global {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey}
    {st : State} {q out : QueueData} {name : Bytes} {target : Find.FindState} {formats : Hooks.Fields}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (hSt : StateOk st)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hFmtHook : get formats (bytes "hook") = some name)
    (hCbLt : ElemLt .callback bound)
    (hTier0Lt : ∀ r d, ElemLt (.active 0 M 1 r d 1) bound)
    (ran : enqueueHook p st q name target formats none none false = .ok out) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q out := by
  unfold enqueueHook at ran
  dsimp only at ran
  let current := validCurrent (toFind p.given st) (Hooks.recover p.given st target)
  split at ran
  · rename_i owner entry hOpt
    let counted := countHook p q owner name
    have hCountSS : StructSame q counted := countHook_structSame p q owner name
    have hSBCount : StepBelow (surplus := surplus) p hooks calls M rank pending bound q counted :=
      stepBelow_of_structSame wf cb hCountSS rfl
    let savedTarget := saveContextTarget st current
    let hookCtx : Context := { current, savedTarget, noHooks := true, formats, globalHook := true }
    let q0 := (freshContext counted hookCtx).1
    let ctx := (freshContext counted hookCtx).2
    have hSB0 : StepBelow (surplus := surplus) p hooks calls M rank pending bound q q0 :=
      stepBelow_trans wf cb hSBCount (stepBelow_freshContext hSBCount.wf hSBCount.cb hookCtx)
    have hCtxLt0 : ctx < q0.nextId := Nat.lt_succ_self _
    have hCtxGet0 : get q0.contexts ctx = some hookCtx := get_put_same counted.contexts counted.nextId hookCtx
    let inv : Invocation := { client := none, current }
    let parseCtx0 := p.parseContext st inv current
    let flags := if Options.isUser name then { parseCtx0.flags with oneGroup := true }
      else { oneGroup := true, noAlias := true, parseOnly := true }
    have hFlOne : flags.oneGroup = true := by dsimp only [flags]; split <;> rfl
    let parseCtx := { parseCtx0 with flags }
    let bodyFn : QueueData × Option Nat → Nat × Bytes → Except Bytes (QueueData × Option Nat) :=
      fun (q, tail) (index, text) => do
        let text ← Except.ok text
        let (q, result) : QueueData × Except Bytes (List Command) :=
          match p.hookCommands st owner name index text with
          | some cmds => (q, .ok cmds)
          | none =>
            let (q, result, _) := parseInto p parseCtx q false text
            (q, result)
        match result with
        | .error _ =>
          if Options.isUser name then return (q, tail)
          else throw (bytes "stored hook command list unavailable")
        | .ok cmds =>
          match tail with
          | none => return (append q none ctx (commandBodies cmds), none)
          | some id =>
            let (q, id) := insertAfter q id none ctx (commandBodies cmds)
            return (q, some id)
    have hFold : ∀ (vals : List (Nat × Bytes)) (d : QueueData) (res : QueueData × Option Nat),
        (∀ x ∈ vals, x ∈ hookEntryValues entry) →
        d.WellFormedWith pending surplus → CtxBound d →
        ctx < d.nextId → get d.contexts ctx = some hookCtx →
        vals.foldlM bodyFn (d, none) = .ok res →
        StepBelow (surplus := surplus) p hooks calls M rank pending bound d res.1 := by
      intro vals
      induction vals with
      | nil =>
        intro d res _ dwf dcb _ _ hF
        simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hF
        subst hF; exact stepBelow_refl dwf dcb
      | cons v vs ih =>
        obtain ⟨index, text⟩ := v
        intro d res hSub dwf dcb hCLt hCGet hF
        have hVMem : (index, text) ∈ hookEntryValues entry := hSub (index, text) (List.mem_cons_self ..)
        have hSubVs : ∀ x ∈ vs, x ∈ hookEntryValues entry := fun x hx => hSub x (List.mem_cons_of_mem _ hx)
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
        cases hStep : bodyFn (d, none) (index, text) with
        | error _ => rw [hStep] at hF; simp at hF
        | ok mid =>
          rw [hStep] at hF
          dsimp only [bodyFn, Bind.bind, Except.bind] at hStep
          cases hPre : p.hookCommands st owner name index text with
          | some cmds =>
            simp only [hPre, Pure.pure, Except.pure, Except.ok.injEq] at hStep
            subst hStep
            have hCSome : (get d.contexts ctx).isSome = true := by simp [hCGet]
            have hCtxEq : contextAt d ctx = hookCtx := by simp [contextAt, hCGet]
            have hCmdsOk : ∀ c ∈ cmds, CmdInGraph p hooks calls (contextAt d ctx) c := fun c hc => by
              rw [hCtxEq]; exact hHookBodies st hSt current name owner entry hOpt index text (Or.inr hVMem) cmds (Or.inl hPre) hookCtx c hFmtHook hc
            have hElemsLt : ElemLt .callback bound ∧ ∀ c ∈ cmds, ElemLt (.active (globalTierOf (contextAt d ctx)) M 1
                (ctxRankOf hooks rank (contextAt d ctx)) (cmdBlockDepth c) 1) bound :=
              ⟨hCbLt, fun c _ => by rw [hCtxEq]; exact hTier0Lt _ _⟩
            have hSB1 := stepBelow_append_commandBodies (M := M) (hooks := hooks) (rank := rank)
              (bound := bound) dwf dcb none ctx hCLt hCSome cmds hCmdsOk hElemsLt
            have hSBR := ih _ res hSubVs hSB1.wf hSB1.cb (Nat.lt_of_lt_of_le hCLt hSB1.cp.1) hCGet hF
            exact stepBelow_trans dwf dcb hSB1 hSBR
          | none =>
            simp only [hPre] at hStep
            have hPS := parseInto_structSame p parseCtx d false text
            have hSBP := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
              (M := M) (rank := rank) (bound := bound) dwf dcb hPS rfl
            let d1 := (parseInto p parseCtx d false text).1
            cases hPR : (parseInto p parseCtx d false text).2.1 with
            | error _ =>
              simp only [hPR] at hStep
              by_cases hU : Options.isUser name = true
              · simp only [hU, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                subst hStep
                have hSBR := ih d1 res hSubVs hSBP.wf hSBP.cb (hPS.nextId ▸ hCLt) (hPS.contexts.symm ▸ hCGet) hF
                exact stepBelow_trans dwf dcb hSBP hSBR
              · simp only [hU, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hStep
                simp at hStep
            | ok cmds =>
              simp only [hPR, Pure.pure, Except.pure, Except.ok.injEq] at hStep
              subst hStep
              have hPEq : parseInto p parseCtx d false text = (d1, .ok cmds, (parseInto p parseCtx d false text).2.2) := by
                cases hP0 : parseInto p parseCtx d false text with
                | mk a bc =>
                  cases bc with
                  | mk b c =>
                    have hEqB : b = .ok cmds := by simpa [hP0] using hPR
                    subst hEqB; dsimp only [d1]; rw [hP0]
              have hCGet1 : get d1.contexts ctx = some hookCtx := hPS.contexts.symm ▸ hCGet
              have hCSome1 : (get d1.contexts ctx).isSome = true := by simp [hCGet1]
              have hCtxEq1 : contextAt d1 ctx = hookCtx := by simp [contextAt, hCGet1]
              have hCmdsOk : ∀ c ∈ cmds, CmdInGraph p hooks calls (contextAt d1 ctx) c := fun c hc => by
                rw [hCtxEq1]; exact hHookBodies st hSt current name owner entry hOpt index text (Or.inr hVMem) cmds
                  (Or.inr ⟨inv, current, flags, d, d1, _, hFlOne, hPEq⟩)
                  hookCtx c hFmtHook hc
              have hElemsLt : ElemLt .callback bound ∧ ∀ c ∈ cmds, ElemLt (.active (globalTierOf (contextAt d1 ctx)) M 1
                  (ctxRankOf hooks rank (contextAt d1 ctx)) (cmdBlockDepth c) 1) bound :=
                ⟨hCbLt, fun c _ => by rw [hCtxEq1]; exact hTier0Lt _ _⟩
              have hSB1 := stepBelow_append_commandBodies (M := M) (hooks := hooks) (rank := rank)
                (bound := bound) hSBP.wf hSBP.cb none ctx (hPS.nextId ▸ hCLt) hCSome1 cmds hCmdsOk hElemsLt
              have hSBR := ih _ res hSubVs hSB1.wf hSB1.cb (Nat.lt_of_lt_of_le (hPS.nextId ▸ hCLt) hSB1.cp.1) hCGet1 hF
              exact stepBelow_trans dwf dcb hSBP (stepBelow_trans hSBP.wf hSBP.cb hSB1 hSBR)
    have ran' : (do let (q, _) ← (hookEntryValues entry).foldlM bodyFn (q0, none); return q) = .ok out := ran
    cases hF : (hookEntryValues entry).foldlM bodyFn (q0, none) with
    | error _ => rw [hF] at ran'; simp [Bind.bind, Except.bind] at ran'
    | ok res =>
      rw [hF] at ran'
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran'
      rw [← ran']
      exact stepBelow_trans wf cb hSB0 (hFold (hookEntryValues entry) q0 res (fun _ h => h) hSB0.wf hSB0.cb hCtxLt0 hCtxGet0 hF)
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact stepBelow_refl wf cb

theorem stepBelow_enqueueHook_explicitR {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey}
    {st : State} {q out : QueueData} {name : Bytes} {target : Find.FindState} {formats : Hooks.Fields}
    {anchor : Item}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hRankDec : ∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a)
    (hSt : StateOk st)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hFmtHook : get formats (bytes "hook") = some name)
    (hCbLt : ElemLt .callback bound)
    (hCall : (hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st target)) name).isSome = true →
      name ∈ hooks ∧ ∀ a, get (contextAt q anchor.context).formats (bytes "hook") = some a → a ∈ hooks → calls a name)
    (hBoundLt : ∀ child : Context, child.noHooks = true → child.globalHook = (contextAt q anchor.context).globalHook →
      ctxRankOf hooks rank child < ctxRankOf hooks rank (contextAt q anchor.context) →
      ∀ c, ElemLt (.active (globalTierOf child)
        (M - (sourceCbsBehind (suffixAfterItem q.queues anchor.id) +
          sourceJobsCovering q.jobs ((suffixAfterItem q.queues anchor.id).map Item.id)))
        1 (ctxRankOf hooks rank child) (cmdBlockDepth c) 1) bound)
    (ran : enqueueHook p st q name target formats (some anchor) none false = .ok out) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q out := by
  unfold enqueueHook at ran
  dsimp only at ran
  let current := validCurrent (toFind p.given st) (Hooks.recover p.given st target)
  split at ran
  · rename_i owner entry hOpt
    have hOptSome : (hookOption st current name).isSome = true := by simp [current, hOpt]
    obtain ⟨hNameIn, hCalls⟩ := hCall hOptSome
    let counted := countHook p q owner name
    have hCountSS : StructSame q counted := countHook_structSame p q owner name
    have hSBCount : StepBelow (surplus := surplus) p hooks calls M rank pending bound q counted :=
      stepBelow_of_structSame wf cb hCountSS rfl
    let globalHook := (contextAt counted anchor.context).globalHook
    have hGHEq : globalHook = (contextAt q anchor.context).globalHook := rfl
    let commandLine := (contextAt counted anchor.context).commandLine
    let savedTarget := saveContextTarget st current
    let hookCtx : Context := { current, savedTarget, noHooks := true, formats, globalHook, commandLine }
    have hRankChildLt : ctxRankOf hooks rank hookCtx < ctxRankOf hooks rank (contextAt q anchor.context) :=
      ctxRankOf_lt_of_call hRankLt hRankDec rfl hFmtHook hNameIn hCalls
    let q0 := (freshContext counted hookCtx).1
    let ctx := (freshContext counted hookCtx).2
    have hSB0 : StepBelow (surplus := surplus) p hooks calls M rank pending bound q q0 :=
      stepBelow_trans wf cb hSBCount (stepBelow_freshContext hSBCount.wf hSBCount.cb hookCtx)
    have hCtxLt0 : ctx < q0.nextId := Nat.lt_succ_self _
    have hCtxGet0 : get q0.contexts ctx = some hookCtx := get_put_same counted.contexts counted.nextId hookCtx
    have hSuf0 : suffixAfterItem q0.queues anchor.id = suffixAfterItem q.queues anchor.id := by
      have hEq : q0.queues = q.queues := hCountSS.queues
      rw [hEq]
    have hJobs0 : q0.jobs = q.jobs := hCountSS.jobs
    let client := anchor.client
    let inv : Invocation := { client, current }
    let parseCtx0 := p.parseContext st inv current
    let flags := if Options.isUser name then { parseCtx0.flags with oneGroup := true }
      else { oneGroup := true, noAlias := true, parseOnly := true }
    have hFlOne : flags.oneGroup = true := by dsimp only [flags]; split <;> rfl
    let parseCtx := { parseCtx0 with flags }
    let bodyFn : QueueData × Option Nat → Nat × Bytes → Except Bytes (QueueData × Option Nat) :=
      fun (q, tail) (index, text) => do
        let text ← Except.ok text
        let (q, result) : QueueData × Except Bytes (List Command) :=
          match p.hookCommands st owner name index text with
          | some cmds => (q, .ok cmds)
          | none =>
            let (q, result, _) := parseInto p parseCtx q false text
            (q, result)
        match result with
        | .error _ =>
          if Options.isUser name then return (q, tail)
          else throw (bytes "stored hook command list unavailable")
        | .ok cmds =>
          match tail with
          | none => return (append q none ctx (commandBodies cmds), none)
          | some id =>
            let (q, id) := insertAfter q id client ctx (commandBodies cmds)
            return (q, some id)
    have hElemFor : ∀ (d : QueueData) (tail : Nat) (cmds : List Command),
        get d.contexts ctx = some hookCtx →
        suffixAfterItem d.queues tail = suffixAfterItem q.queues anchor.id →
        d.jobs = q.jobs →
        ∀ c ∈ cmds, ElemLt (.active (globalTierOf (contextAt d ctx))
          (M - (sourceCbsBehind (suffixAfterItem d.queues tail) +
            sourceJobsCovering d.jobs ((suffixAfterItem d.queues tail).map Item.id)))
          1 (ctxRankOf hooks rank (contextAt d ctx)) (cmdBlockDepth c) 1) bound := by
      intro d tail cmds hG hSuf hJ c _
      have hCtxEq : contextAt d ctx = hookCtx := by simp [contextAt, hG]
      rw [hCtxEq, hSuf, hJ]
      exact hBoundLt hookCtx rfl hGHEq hRankChildLt c
    have hFold : ∀ (vals : List (Nat × Bytes)) (d : QueueData) (tail : Nat) (res : QueueData × Option Nat),
        (∀ x ∈ vals, x ∈ hookEntryValues entry) →
        d.WellFormedWith pending surplus → CtxBound d →
        ctx < d.nextId → get d.contexts ctx = some hookCtx →
        suffixAfterItem d.queues tail = suffixAfterItem q.queues anchor.id →
        d.jobs = q.jobs →
        vals.foldlM bodyFn (d, some tail) = .ok res →
        StepBelow (surplus := surplus) p hooks calls M rank pending bound d res.1 := by
      intro vals
      induction vals with
      | nil =>
        intro d tail res _ dwf dcb _ _ _ _ hF
        simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hF
        subst hF; exact stepBelow_refl dwf dcb
      | cons v vs ih =>
        obtain ⟨index, text⟩ := v
        intro d tail res hSub dwf dcb hCLt hCGet hSuf hJ hF
        have hVMem : (index, text) ∈ hookEntryValues entry := hSub (index, text) (List.mem_cons_self ..)
        have hSubVs : ∀ x ∈ vs, x ∈ hookEntryValues entry := fun x hx => hSub x (List.mem_cons_of_mem _ hx)
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
        cases hStep : bodyFn (d, some tail) (index, text) with
        | error _ => rw [hStep] at hF; simp at hF
        | ok mid =>
          rw [hStep] at hF
          dsimp only [bodyFn, Bind.bind, Except.bind] at hStep
          cases hPre : p.hookCommands st owner name index text with
          | some cmds =>
            simp only [hPre, Pure.pure, Except.pure, Except.ok.injEq] at hStep
            subst hStep
            have hCSome : (get d.contexts ctx).isSome = true := by simp [hCGet]
            have hCtxEq : contextAt d ctx = hookCtx := by simp [contextAt, hCGet]
            have hCmdsOk : ∀ c ∈ cmds, CmdInGraph p hooks calls (contextAt d ctx) c := fun c hc => by
              rw [hCtxEq]; exact hHookBodies st hSt current name owner entry hOpt index text (Or.inr hVMem) cmds (Or.inl hPre) hookCtx c hFmtHook hc
            have hSB1 := stepBelow_insertAfter_commandBodies (M := M) (hooks := hooks) (rank := rank)
              (bound := bound) dwf dcb tail client ctx hCLt hCSome cmds hCmdsOk
              ⟨hCbLt, hElemFor d tail cmds hCGet hSuf hJ⟩
            have hNextCtx : get (insertAfter d tail client ctx (commandBodies cmds)).1.contexts ctx = some hookCtx := by
              unfold insertAfter; cases d.queues.find? _ <;> exact hCGet
            have hNextSuf : suffixAfterItem (insertAfter d tail client ctx (commandBodies cmds)).1.queues
                (insertAfter d tail client ctx (commandBodies cmds)).2 = suffixAfterItem q.queues anchor.id :=
              (suffixAfterItem_insertAfter_tail dwf tail client ctx hCSome cmds).trans hSuf
            have hSBR := ih _ _ res hSubVs hSB1.wf hSB1.cb (Nat.lt_of_lt_of_le hCLt hSB1.cp.1)
              hNextCtx hNextSuf (hSB1.jobs.trans hJ) hF
            exact stepBelow_trans dwf dcb hSB1 hSBR
          | none =>
            simp only [hPre] at hStep
            have hPS := parseInto_structSame p parseCtx d false text
            have hSBP := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
              (M := M) (rank := rank) (bound := bound) dwf dcb hPS rfl
            let d1 := (parseInto p parseCtx d false text).1
            have hCGet1 : get d1.contexts ctx = some hookCtx := hPS.contexts.symm ▸ hCGet
            have hSuf1 : suffixAfterItem d1.queues tail = suffixAfterItem q.queues anchor.id := by
              rw [hPS.queues]; exact hSuf
            have hJ1 : d1.jobs = q.jobs := hPS.jobs.trans hJ
            cases hPR : (parseInto p parseCtx d false text).2.1 with
            | error _ =>
              simp only [hPR] at hStep
              by_cases hU : Options.isUser name = true
              · simp only [hU, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                subst hStep
                have hSBR := ih d1 tail res hSubVs hSBP.wf hSBP.cb (hPS.nextId ▸ hCLt) hCGet1 hSuf1 hJ1 hF
                exact stepBelow_trans dwf dcb hSBP hSBR
              · simp only [hU, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hStep
                simp at hStep
            | ok cmds =>
              simp only [hPR, Pure.pure, Except.pure, Except.ok.injEq] at hStep
              subst hStep
              have hPEq : parseInto p parseCtx d false text = (d1, .ok cmds, (parseInto p parseCtx d false text).2.2) := by
                cases hP0 : parseInto p parseCtx d false text with
                | mk a bc =>
                  cases bc with
                  | mk b c =>
                    have hEqB : b = .ok cmds := by simpa [hP0] using hPR
                    subst hEqB; dsimp only [d1]; rw [hP0]
              have hCSome1 : (get d1.contexts ctx).isSome = true := by simp [hCGet1]
              have hCtxEq1 : contextAt d1 ctx = hookCtx := by simp [contextAt, hCGet1]
              have hCmdsOk : ∀ c ∈ cmds, CmdInGraph p hooks calls (contextAt d1 ctx) c := fun c hc => by
                rw [hCtxEq1]; exact hHookBodies st hSt current name owner entry hOpt index text (Or.inr hVMem) cmds
                  (Or.inr ⟨inv, current, flags, d, d1, _, hFlOne, hPEq⟩)
                  hookCtx c hFmtHook hc
              have hSB1 := stepBelow_insertAfter_commandBodies (M := M) (hooks := hooks) (rank := rank)
                (bound := bound) hSBP.wf hSBP.cb tail client ctx (hPS.nextId ▸ hCLt) hCSome1 cmds hCmdsOk
                ⟨hCbLt, hElemFor d1 tail cmds hCGet1 hSuf1 hJ1⟩
              have hNextCtx : get (insertAfter d1 tail client ctx (commandBodies cmds)).1.contexts ctx = some hookCtx := by
                unfold insertAfter; cases d1.queues.find? _ <;> exact hCGet1
              have hNextSuf : suffixAfterItem (insertAfter d1 tail client ctx (commandBodies cmds)).1.queues
                  (insertAfter d1 tail client ctx (commandBodies cmds)).2 = suffixAfterItem q.queues anchor.id :=
                (suffixAfterItem_insertAfter_tail hSBP.wf tail client ctx hCSome1 cmds).trans hSuf1
              have hSBR := ih _ _ res hSubVs hSB1.wf hSB1.cb (Nat.lt_of_lt_of_le (hPS.nextId ▸ hCLt) hSB1.cp.1)
                hNextCtx hNextSuf (hSB1.jobs.trans hJ1) hF
              exact stepBelow_trans dwf dcb hSBP (stepBelow_trans hSBP.wf hSBP.cb hSB1 hSBR)
    have ran' : (do let (q, _) ← (hookEntryValues entry).foldlM bodyFn (q0, some anchor.id); return q) = .ok out := ran
    cases hF : (hookEntryValues entry).foldlM bodyFn (q0, some anchor.id) with
    | error _ => rw [hF] at ran'; simp [Bind.bind, Except.bind] at ran'
    | ok res =>
      rw [hF] at ran'
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran'
      rw [← ran']
      exact stepBelow_trans wf cb hSB0 (hFold (hookEntryValues entry) q0 anchor.id res (fun _ h => h) hSB0.wf hSB0.cb hCtxLt0 hCtxGet0 hSuf0 hJobs0 hF)
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact stepBelow_refl wf cb

theorem stepBelow_enqueueEvent {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey}
    {st : State} {q out : QueueData} {payload : Hooks.Payload} {doHooks : Bool}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (hSnap : StateOk (payload.snapshot.getD st))
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hContLt : ElemLt .cont bound) (hCbLt : ElemLt .callback bound)
    (hTier0Lt : doHooks = true → ∀ r d, ElemLt (.active 0 M 1 r d 1) bound)
    (ran : enqueueEvent p st q payload doHooks = .ok out) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q out := by
  unfold enqueueEvent at ran
  dsimp only at ran
  split at ran
  · rename_i hCond
    have hDo : doHooks = true := (Bool.and_eq_true _ _).mp hCond |>.1
    cases hEnq : enqueueHook p (payload.snapshot.getD st) q payload.name payload.target (Hooks.formats payload) with
    | error _ => simp [hEnq, Bind.bind, Except.bind] at ran
    | ok mid =>
      simp only [hEnq, Bind.bind, Except.bind] at ran
      have hSB1 := stepBelow_enqueueHook_global (M := M) (hooks := hooks) (rank := rank) (bound := bound)
        wf cb hSnap hHookBodies (get_hooks_formats_hook_aux payload) hCbLt (hTier0Lt hDo) hEnq
      have hSB2 := stepBelow_notifyEventWaiters (p := p) (hooks := hooks) (calls := calls)
        (M := M) (rank := rank) (bound := bound) hSB1.wf hSB1.cb hContLt ran
      exact stepBelow_trans wf cb hSB1 hSB2
  · simp only [Bind.bind, Except.bind] at ran
    exact stepBelow_notifyEventWaiters wf cb hContLt ran

theorem stepBelow_fireCommandHook {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey}
    {st : State} {q out : QueueData} {prep : Prepared} {name : Bytes}
    {target : Option Find.FindState} {client : Option Nat}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hSt : StateOk st)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hContLt : ElemLt .cont bound) (hCbLt : ElemLt .callback bound)
    (hNoHookBound : (contextAt q prep.parent.context).noHooks = false →
      ∀ c, ElemLt (.active 1
        (M - (sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) +
          sourceJobsCovering q.jobs ((suffixAfterItem q.queues prep.parent.id).map Item.id)))
        1 hooks.length (cmdBlockDepth c) 1) bound ∧
        ∀ r < hooks.length, ElemLt (.active 1
          (M - (sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) +
            sourceJobsCovering q.jobs ((suffixAfterItem q.queues prep.parent.id).map Item.id)))
          1 r (cmdBlockDepth c) 1) bound)
    (ran : fireCommandHook p st q prep name target client = .ok out) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q out := by
  unfold fireCommandHook at ran
  cases hIns : insertHook p st q prep name target client with
  | error _ => simp [hIns, Bind.bind, Except.bind] at ran
  | ok data =>
    simp only [hIns, Bind.bind, Except.bind] at ran
    have hSB1 := stepBelow_insertHook (M := M) (hooks := hooks) (rank := rank) (bound := bound)
      wf cb hRankLt hSt hHookBodies hCbLt hNoHookBound hIns
    split at ran
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
      subst ran; exact hSB1
    · have hSB2 := stepBelow_notifyEventWaiters (p := p) (hooks := hooks) (calls := calls)
        (M := M) (rank := rank) (bound := bound) hSB1.wf hSB1.cb hContLt ran
      exact stepBelow_trans wf cb hSB1 hSB2

theorem stepBelow_applyHooks {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey}
    {st : State} {q out : QueueData} {prep : Prepared} {md : Metadata} {result : Disposition}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hSt : StateOk st)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hContLt : ElemLt .cont bound) (hCbLt : ElemLt .callback bound)
    (hNoHookBound : (contextAt q prep.parent.context).noHooks = false →
      ∀ c, ElemLt (.active 1
        (M - (sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) +
          sourceJobsCovering q.jobs ((suffixAfterItem q.queues prep.parent.id).map Item.id)))
        1 hooks.length (cmdBlockDepth c) 1) bound ∧
        ∀ r < hooks.length, ElemLt (.active 1
          (M - (sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) +
            sourceJobsCovering q.jobs ((suffixAfterItem q.queues prep.parent.id).map Item.id)))
          1 r (cmdBlockDepth c) 1) bound)
    (ran : applyHooks p st q prep md result = .ok out) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q out := by
  unfold applyHooks at ran
  dsimp only at ran
  split at ran
  · exact stepBelow_fireCommandHook wf cb hRankLt hSt hHookBodies hContLt hCbLt hNoHookBound ran
  · split at ran
    · exact stepBelow_fireCommandHook wf cb hRankLt hSt hHookBodies hContLt hCbLt hNoHookBound ran
    · simp only [Except.ok.injEq] at ran; subst ran; exact stepBelow_refl wf cb

theorem stepBelow_delegatedEvents {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey}
    {st : State} {q out : QueueData} {prep : Prepared} {step : Step}
    (wf : q.WellFormedWith pending surplus) (cb : CtxBound q)
    (hSt : StateOk st) (hStepSt : StateOk step.state)
    (hPend : PendingHooksOk StateOk q)
    (hLife : p.literalCaller = true → q.pendingHooks = none → ∀ inv0, ∀ cmd ∈ prep.command.parsed.toList,
      ∀ occ ∈ (Events.lifecycleEvents p.given st inv0 cmd step).getD [], StateOk occ.1)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hContLt : ElemLt .cont bound) (hCbLt : ElemLt .callback bound)
    (hTier0Lt : !eventHooksSuppressed p q prep.parent = true → ∀ r d, ElemLt (.active 0 M 1 r d 1) bound)
    (ran : delegatedEvents p st q prep step = .ok out) :
    StepBelow (surplus := surplus) p hooks calls M rank pending bound q out := by
  unfold delegatedEvents at ran
  dsimp only at ran
  cases hLit : p.literalCaller with
  | false =>
    simp only [hLit, Bool.not_false, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran; exact stepBelow_refl wf cb
  | true =>
    simp only [hLit, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
    let q1 := { monitorFilter step.state q with pendingHooks := none }
    have hSS1 : StructSame q q1 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    have hSB1 : StepBelow (surplus := surplus) p hooks calls M rank pending bound q q1 :=
      stepBelow_of_structSame wf cb hSS1 rfl
    have hSupEq : eventHooksSuppressed p q1 prep.parent = eventHooksSuppressed p q prep.parent := rfl
    have hFold : ∀ (evs : List Hooks.Payload) (d res : QueueData),
        (∀ ev ∈ evs, BuiltinEventName ev.name ∧ StateOk (ev.snapshot.getD step.state)) →
        d.WellFormedWith pending surplus → CtxBound d →
        evs.foldlM (fun data event => enqueueEvent p step.state data event (!eventHooksSuppressed p q1 prep.parent)) d = .ok res →
        StepBelow (surplus := surplus) p hooks calls M rank pending bound d res := by
      intro evs
      induction evs with
      | nil =>
        intro d res _ dwf dcb hF
        simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at hF
        subst hF; exact stepBelow_refl dwf dcb
      | cons ev rest ih =>
        intro d res hAll dwf dcb hF
        simp only [List.foldlM_cons, Bind.bind, Except.bind] at hF
        cases hE : enqueueEvent p step.state d ev (!eventHooksSuppressed p q1 prep.parent) with
        | error _ => simp [hE] at hF
        | ok mid =>
          simp only [hE] at hF
          have hSBE := stepBelow_enqueueEvent (M := M) (hooks := hooks) (rank := rank) (bound := bound)
            dwf dcb (hAll ev (List.mem_cons_self ..)).2 hHookBodies hContLt hCbLt (fun h => hTier0Lt (hSupEq ▸ h)) hE
          have hSBR := ih mid res (fun x hx => hAll x (List.mem_cons_of_mem ev hx)) hSBE.wf hSBE.cb hF
          exact stepBelow_trans dwf dcb hSBE hSBR
    exact stepBelow_trans wf cb hSB1 (hFold _ q1 out (delegatedEvents_list_stateOk hSt hStepSt hPend (hLife hLit)) hSB1.wf hSB1.cb ran)

theorem stepBelow_preserves_itemJobInv {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {pending : Option Nat} {bound : ElemKey} {a b : QueueData}
    (wfA : a.WellFormedWith pending surplus) (cbA : CtxBound a)
    (sb : StepBelow (surplus := surplus) p hooks calls M rank pending bound a b)
    (hNoErr : NoClientlessParseError a)
    (hCmds : ∀ it ∈ a.allItems, ∀ cmd, it.body = .command cmd → CmdInGraph p hooks calls (contextAt a it.context) cmd)
    (hJobs : ∀ j ∈ a.jobs, JobOk p hooks calls a j) :
    NoClientlessParseError b ∧
    (∀ it ∈ b.allItems, ∀ cmd, it.body = .command cmd → CmdInGraph p hooks calls (contextAt b it.context) cmd) ∧
    (∀ j ∈ b.jobs, JobOk p hooks calls b j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro it hit msg hBody
    rcases sb.allItemsOk it hit with ⟨old, hOld, _, hB, _, hCl⟩ | ⟨_, hNe⟩
    · rw [sb.cap, ← hCl]; exact hNoErr old hOld msg (hB.trans hBody)
    · exact (hNe msg hBody).elim
  · intro it hit cmd hBody
    rcases sb.allItemsOk it hit with ⟨old, hOld, _, hB, hC, _⟩ | ⟨hOk, _⟩
    · obtain ⟨hNH, _, hFmt⟩ := sb.cp.2 old.context (cbA.items old hOld)
      rw [← hC]
      exact (cmdInGraph_congr hNH hFmt).mpr (hCmds old hOld cmd (hB.trans hBody))
    · exact hOk cmd hBody
  · intro j hj
    have hjA : j ∈ a.jobs := sb.jobs ▸ hj
    obtain ⟨hJC, hJS⟩ := hJobs j hjA
    refine ⟨fun v hv => ?_, fun batch hb => ?_⟩
    · obtain ⟨hBg, hBlk, hVal⟩ := hJC v hv
      obtain ⟨hNH, _, hFmt⟩ := sb.cp.2 j.prepared.parent.context
        (ctxBound_of_get_isSome cbA (wfA.jobContexts j hjA hBg))
      exact ⟨hBg, hBlk, (valCmdsOk_congr (fun cmd => cmdInGraphFlat_congr hNH hFmt) v).mpr hVal⟩
    · obtain ⟨hBg, hTail⟩ := hJS batch hb
      refine ⟨hBg, fun it hit hItId => ?_⟩
      obtain ⟨_, e, hE, _, ⟨t, hT, hTid⟩⟩ := wfA.sourceJobs j hjA batch hb
      have hLt : it.id < a.nextId := hItId ▸ hTid ▸ wfA.idBound t (List.mem_flatMap.mpr ⟨e, hE, hT⟩)
      obtain ⟨old, hOld, hOId, _, hOCtx, _⟩ := sb.oldOfLt it hit hLt
      obtain ⟨hNH1, hGH1, _⟩ := sb.cp.2 old.context (cbA.items old hOld)
      obtain ⟨hNH2, hGH2, _⟩ := sb.cp.2 j.prepared.parent.context
        (ctxBound_of_get_isSome cbA (wfA.jobContexts j hjA hBg))
      obtain ⟨hEqNH, hEqGH⟩ := hTail old hOld (hOId.trans hItId)
      exact ⟨by rw [← hOCtx, hNH1, hNH2, hEqNH], by rw [← hOCtx, hGH1, hGH2, hEqGH]⟩

theorem finish_mset_and_inv {StateOk : State → Prop} {p : Params} {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {M : Nat} {rank : Bytes → Nat} {st : State} {q out : QueueData}
    {key : Option Nat} {prep : Prepared} {md : Metadata} {result : Disposition}
    {head : Item} {tail : List Item} {cmd : Command}
    (wf : q.WellFormedWith (if result == .wait then some prep.parent.id else none) surplus)
    (cb : CtxBound q)
    (hRankLt : ∀ h ∈ hooks, rank h < hooks.length)
    (hSt : StateOk st)
    (hHookBodies : HookBodiesOk StateOk p hooks calls)
    (hParent : prep.parent = head) (hCmd : prep.command = cmd)
    (hItems : items q key = head :: tail) (hFresh : head.phase = .fresh) (hBody : head.body = .command cmd)
    (hNoErr : NoClientlessParseError q)
    (hCmds : ∀ it ∈ q.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt q it.context) c)
    (hJobs : ∀ j ∈ q.jobs, JobOk p hooks calls q j)
    (hNoSrcCover : ∀ j ∈ q.jobs, ∀ b, j.work = .source b → b.tail ≠ head.id)
    (ran : finish p st q key prep md result = .ok out) :
    let bound := ElemKey.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
      (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
    MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) out) (queueElems M (ctxRankOf hooks rank) q) ∧
    BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) out)
      (queueElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting)) ∧
    out.WellFormed surplus ∧ out.cfgFinished = q.cfgFinished ∧ out.capture = q.capture ∧
    CtxBound out ∧ (∀ k, out.openSources k = q.openSources k) ∧
    NoClientlessParseError out ∧
    (∀ it ∈ out.allItems, ∀ c, it.body = .command c → CmdInGraph p hooks calls (contextAt out it.context) c) ∧
    (∀ j ∈ out.jobs, JobOk p hooks calls out j) := by
  dsimp only
  let bound := ElemKey.active (globalTierOf (contextAt q head.context)) (M - itemDepth q.jobs head tail) 1
    (ctxRankOf hooks rank (contextAt q head.context)) (cmdBlockDepth cmd) 1
  have hContLt : ElemLt .cont bound := elemLt_cont_active ..
  have hCbLt : ElemLt .callback bound := elemLt_callback_active ..
  have hSufEq : suffixAfterItem q.queues head.id = tail := by
    have hGet : get q.queues key = some (head :: tail) := by
      unfold items at hItems
      cases hG : get q.queues key with
      | none => simp [hG] at hItems
      | some xs => simp only [hG, Option.getD_some] at hItems; rw [hItems]
    have hMem := (get_eq_some_iff_mem q.queues wf.queueKeys key (head :: tail)).mp hGet
    exact suffixAfterItem_of_mem wf hMem (pre := []) rfl
  have hDepthEq : sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) +
      sourceJobsCovering q.jobs ((suffixAfterItem q.queues prep.parent.id).map Item.id) =
      itemDepth q.jobs head tail := by
    rw [hParent, hSufEq]
    unfold itemDepth
    congr 1
    apply sourceJobsCovering_congr
    intro j hj b hw
    have hNe : (b.tail == head.id) = false := beq_false_of_ne (hNoSrcCover j hj b hw)
    simp only [List.map_cons, List.contains_cons, hNe, Bool.false_or]
  have hNoHookBound : (contextAt q prep.parent.context).noHooks = false →
      ∀ c, ElemLt (.active 1
        (M - (sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) +
          sourceJobsCovering q.jobs ((suffixAfterItem q.queues prep.parent.id).map Item.id)))
        1 hooks.length (cmdBlockDepth c) 1) bound ∧
        ∀ r < hooks.length, ElemLt (.active 1
          (M - (sourceCbsBehind (suffixAfterItem q.queues prep.parent.id) +
            sourceJobsCovering q.jobs ((suffixAfterItem q.queues prep.parent.id).map Item.id)))
          1 r (cmdBlockDepth c) 1) bound := by
    intro hNH c
    rw [hDepthEq]
    have hGT : globalTierOf (contextAt q head.context) = 1 := by
      unfold globalTierOf; rw [← hParent, hNH]; rfl
    have hRank : ctxRankOf hooks rank (contextAt q head.context) = hooks.length + 1 := by
      unfold ctxRankOf; rw [← hParent, hNH]; rfl
    refine ⟨?_, fun r hr => ?_⟩
    · dsimp only [bound]; rw [hGT, hRank]
      exact elemLt_active_rank (Nat.lt_succ_self _) 1 _ 1 _ _ 1 1
    · dsimp only [bound]; rw [hGT, hRank]
      exact elemLt_active_rank (Nat.lt_succ_of_lt hr) 1 _ 1 _ _ 1 1
  have hWfFin := finish_wf p st key prep md result head cmd wf hParent hBody
    (by rw [hItems]; rfl) (fun _ => hFresh) out ran
  unfold finish at ran
  cases hApp : applyHooks p st q prep md result with
  | error _ => simp [hApp, Bind.bind, Except.bind] at ran
  | ok data =>
    simp only [hApp, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at ran
    have hSBApp := stepBelow_applyHooks (M := M) (hooks := hooks) (rank := rank) (bound := bound)
      wf cb hRankLt hSt hHookBodies hContLt hCbLt hNoHookBound hApp
    let guarded := guard p st data prep.parent.client (if result == .error then "error" else "end")
      (contextAt q prep.parent.context).control
    have hSBG := stepBelow_of_structSame (p := p) (hooks := hooks) (calls := calls)
      (M := M) (rank := rank) (bound := bound) (b := guarded) hSBApp.wf hSBApp.cb
      (guard_structSame p st data _ _ _) (guard_capture p st data _ _ _)
    have hSB := stepBelow_trans wf cb hSBApp hSBG
    obtain ⟨hNoErr1, hCmds1, hJobs1⟩ := stepBelow_preserves_itemJobInv wf cb hSB hNoErr hCmds hJobs
    have hHdInQ : head ∈ q.allItems := by
      unfold items at hItems
      cases hG : get q.queues key with
      | none => simp [hG] at hItems
      | some xs =>
        simp only [hG, Option.getD_some] at hItems
        exact List.mem_flatMap.mpr ⟨(key, xs), (get_eq_some_iff_mem q.queues wf.queueKeys key xs).mp hG, by rw [hItems]; simp⟩
    obtain ⟨hd1, hHd1, hId1, hBody1, hCtx1, hCl1, hPh1, _, _, hD1⟩ :=
      hSB.headIdPres key head (by rw [hItems]; rfl)
    cases hItems1 : items guarded key with
    | nil => simp [hItems1] at hHd1
    | cons h1 tl1 =>
      rw [hItems1, List.head?_cons, Option.some.injEq] at hHd1; subst hHd1
      have hPermQ := queueElems_head_fresh_to_waiting (M := M) (hooks := hooks) (rank := rank) wf hItems hFresh hBody
      have hCtxPresHead := hSB.cp.2 head.context (cb.items head hHdInQ)
      have hDepthEq1 : itemDepth guarded.jobs h1 tl1 = itemDepth q.jobs head tail := by
        simpa [hItems1, hItems] using hD1
      have hBoundEq1 : ElemKey.active (globalTierOf (contextAt guarded h1.context)) (M - itemDepth guarded.jobs h1 tl1) 1
          (ctxRankOf hooks rank (contextAt guarded h1.context)) (cmdBlockDepth cmd) 1 = bound := by
        dsimp only [bound]
        rw [hCtx1, hDepthEq1, globalTierOf_congr hCtxPresHead.1 hCtxPresHead.2.1,
          ctxRankOf_congr hCtxPresHead.1 hCtxPresHead.2.2]
      subst ran
      cases result with
      | wait =>
        have hBelowOut : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) (changePhase guarded prep.parent.id .waiting))
            (queueElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting)) := by
          rw [hParent]
          rcases hPh1 hFresh with hF1 | ⟨_, hC1⟩
          · have hPerm1 := queueElems_head_fresh_to_waiting (M := M) (hooks := hooks) (rank := rank)
              hSB.wf hItems1 hF1 (hBody1.trans hBody)
            rw [hBoundEq1, hId1] at hPerm1
            exact belowMSet_cancel_head hPermQ hPerm1 hSB.elems
          · have hDrop := hSB.droppedIfCont key head tail h1 hItems hFresh (by rw [hItems1]; rfl) hC1
              (fun c hc => by rw [hBody] at hc; cases hc; rfl) _ hPermQ
            have hSub := queueElems_changePhase_to_waiting_sublist (M := M) (hooks := hooks) (rank := rank) guarded head.id
            exact belowMSet_trans (belowMSet_of_sublist hSub) hDrop
        have hMSet : MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) (changePhase guarded prep.parent.id .waiting))
            (queueElems M (ctxRankOf hooks rank) q) :=
          msetLt_of_below_rest hPermQ hBelowOut
        have hOpenW : ∀ k, (changePhase guarded prep.parent.id .waiting).openSources k = q.openSources k := fun k => by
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
        have hCbW : CtxBound (changePhase guarded prep.parent.id .waiting) :=
          ctxBound_changePhase hSB.cb prep.parent.id .waiting
        refine ⟨hMSet, hBelowOut, hWfFin.1, hWfFin.2, hSB.cap, hCbW, hOpenW, ?_, ?_, ?_⟩
        · intro it hit msg hB
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
          obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
          have hBE : o.body = it.body := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          have hClE : o.client = it.client := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          exact hClE ▸ hNoErr1 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) msg (hBE.trans hB)
        · intro it hit c hB
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
          obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
          have hBE : o.body = it.body := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          have hCE : o.context = it.context := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          exact hCE ▸ hCmds1 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) c (hBE.trans hB)
        · intro j hj
          obtain ⟨hJC, hJS⟩ := hJobs1 j hj
          refine ⟨hJC, fun batch hb => ⟨(hJS batch hb).1, fun it hit hItId => ?_⟩⟩
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          obtain ⟨⟨k0, xs⟩, hIn, rfl⟩ := List.mem_map.mp hE
          obtain ⟨o, hO, hEq⟩ := List.mem_map.mp hIt
          have hIdE : o.id = it.id := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          have hCE : o.context = it.context := by by_cases hC : (o.id == prep.parent.id) = true <;> (simp [hC] at hEq; rw [← hEq])
          exact hCE ▸ (hJS batch hb).2 o (List.mem_flatMap.mpr ⟨(k0, xs), hIn, hO⟩) (hIdE.trans hItId)
      | normal =>
        have hF1 : h1.phase = .fresh := by
          rcases hPh1 hFresh with hF1 | ⟨hP, _⟩
          · exact hF1
          · simp at hP
        have hDropEq : (items guarded key).drop 1 = tl1 := by rw [hItems1]; rfl
        have hWf1N : guarded.WellFormed surplus := (wellFormedWith_none_iff guarded).mp (by simpa using hSB.wf)
        have hReady1 : h1.phase ≠ .waiting := by rw [hF1]; intro h; cases h
        have hNoSrc1 : sourceJobsCovering guarded.jobs ((h1 :: tl1).map Item.id) = 0 := by
          have hNo := no_sourceJob_in_ready_queue hWf1N (by rw [hItems1]; rfl) hReady1
          apply sourceJobsCovering_eq_zero
          intro j hj b hw hm
          obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
          exact hNo j hj b hw x (by rw [hItems1]; exact hx) hxt
        have hCbsEqDepth1 : sourceCbsBehind tl1 = itemDepth guarded.jobs h1 tl1 := by
          unfold itemDepth; rw [hNoSrc1, Nat.add_zero]
        have hPerm1 := queueElems_head_drop (M := M) (hooks := hooks) (rank := rank) hWf1N hItems1 hReady1
        simp only [readyHeadElem, hF1, hBody1.trans hBody, hCbsEqDepth1, hBoundEq1] at hPerm1
        have hBelowOut : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) (setItems guarded key ((items guarded key).drop 1)))
            (queueElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting)) := by
          rw [hDropEq]
          exact belowMSet_cancel_head hPermQ hPerm1 hSB.elems
        have hMSet : MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) (setItems guarded key ((items guarded key).drop 1)))
            (queueElems M (ctxRankOf hooks rank) q) :=
          msetLt_of_below_rest hPermQ hBelowOut
        have hOpenN : ∀ k, (setItems guarded key ((items guarded key).drop 1)).openSources k = q.openSources k := fun k => by
          rw [← hSB.openEq k, hDropEq]
          have hGet1 : get guarded.queues key = some (h1 :: tl1) := by
            unfold items at hItems1
            cases hG : get guarded.queues key with
            | none => simp [hG] at hItems1
            | some xs => simp only [hG, Option.getD_some] at hItems1; rw [hItems1]
          have hNotCb : sourceCallbackFor k h1 = false := by
            unfold sourceCallbackFor; rw [hBody1, hBody]
          unfold QueueData.openSources QueueData.allItems
          dsimp only [setItems]
          congr 1
          obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm guarded.queues (fun xs => xs) key (h1 :: tl1) tl1 hGet1
          change ((put guarded.queues key tl1).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
            (guarded.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
          rw [hP2.countP_eq, hP1.countP_eq, List.cons_append, List.countP_cons, hNotCb]; rfl
        have hSubItems : ∀ it ∈ (setItems guarded key ((items guarded key).drop 1)).allItems, it ∈ guarded.allItems := by
          intro it hit
          rw [hDropEq] at hit
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          rcases put_mem_nodup guarded.queues hSB.wf.queueKeys key tl1 e hE with rfl | ⟨hOld, _⟩
          · have hGet1 : get guarded.queues key = some (h1 :: tl1) := by
              unfold items at hItems1
              cases hG : get guarded.queues key with
              | none => simp [hG] at hItems1
              | some xs => simp only [hG, Option.getD_some] at hItems1; rw [hItems1]
            exact List.mem_flatMap.mpr ⟨(key, h1 :: tl1), (get_eq_some_iff_mem _ hSB.wf.queueKeys key _).mp hGet1,
              List.mem_cons_of_mem h1 hIt⟩
          · exact List.mem_flatMap.mpr ⟨e, hOld, hIt⟩
        refine ⟨hMSet, hBelowOut, hWfFin.1, hWfFin.2, hSB.cap,
          ⟨hSB.cb.keys, fun it hit => hSB.cb.items it (hSubItems it hit)⟩,
          hOpenN,
          fun it hit msg hB => hNoErr1 it (hSubItems it hit) msg hB,
          fun it hit c hB => hCmds1 it (hSubItems it hit) c hB,
          fun j hj => ⟨(hJobs1 j hj).1, fun batch hb => ⟨((hJobs1 j hj).2 batch hb).1,
            fun it hit hId => ((hJobs1 j hj).2 batch hb).2 it (hSubItems it hit) hId⟩⟩⟩
      | error =>
        have hF1 : h1.phase = .fresh := by
          rcases hPh1 hFresh with hF1 | ⟨hP, _⟩
          · exact hF1
          · simp at hP
        have hDropEq : (items guarded key).drop 1 = tl1 := by rw [hItems1]; rfl
        have hWf1N : guarded.WellFormed surplus := (wellFormedWith_none_iff guarded).mp (by simpa using hSB.wf)
        have hReady1 : h1.phase ≠ .waiting := by rw [hF1]; intro h; cases h
        have hNoSrc1 : sourceJobsCovering guarded.jobs ((h1 :: tl1).map Item.id) = 0 := by
          have hNo := no_sourceJob_in_ready_queue hWf1N (by rw [hItems1]; rfl) hReady1
          apply sourceJobsCovering_eq_zero
          intro j hj b hw hm
          obtain ⟨x, hx, hxt⟩ := List.mem_map.mp hm
          exact hNo j hj b hw x (by rw [hItems1]; exact hx) hxt
        have hCbsEqDepth1 : sourceCbsBehind tl1 = itemDepth guarded.jobs h1 tl1 := by
          unfold itemDepth; rw [hNoSrc1, Nat.add_zero]
        have hPerm1 := queueElems_head_drop (M := M) (hooks := hooks) (rank := rank) hWf1N hItems1 hReady1
        simp only [readyHeadElem, hF1, hBody1.trans hBody, hCbsEqDepth1, hBoundEq1] at hPerm1
        obtain ⟨subP, hSubPerm, hSubPrune⟩ := queueElems_head_prune_sublist (M := M) (hooks := hooks) (rank := rank) hWf1N hItems1 hReady1 prep.command.group
        have hBelowOut : BelowMSet ElemLt bound (queueElems M (ctxRankOf hooks rank) (setItems guarded key (prune prep.command.group ((items guarded key).drop 1))))
            (queueElems M (ctxRankOf hooks rank) (changePhase q head.id .waiting)) := by
          rw [hDropEq]
          exact belowMSet_trans (belowMSet_trans (belowMSet_of_perm hSubPerm) (belowMSet_of_sublist hSubPrune))
            (belowMSet_cancel_head hPermQ hPerm1 hSB.elems)
        have hMSet : MSetLt ElemLt (queueElems M (ctxRankOf hooks rank) (setItems guarded key (prune prep.command.group ((items guarded key).drop 1))))
            (queueElems M (ctxRankOf hooks rank) q) :=
          msetLt_of_below_rest hPermQ hBelowOut
        have hOpenE : ∀ k, (setItems guarded key (prune prep.command.group ((items guarded key).drop 1))).openSources k = q.openSources k := fun k => by
          rw [← hSB.openEq k, hDropEq]
          have hGet1 : get guarded.queues key = some (h1 :: tl1) := by
            unfold items at hItems1
            cases hG : get guarded.queues key with
            | none => simp [hG] at hItems1
            | some xs => simp only [hG, Option.getD_some] at hItems1; rw [hItems1]
          have hNotCb : sourceCallbackFor k h1 = false := by
            unfold sourceCallbackFor; rw [hBody1, hBody]
          have hPruneCount : (prune prep.command.group tl1).countP (sourceCallbackFor k) = tl1.countP (sourceCallbackFor k) := by
            unfold prune
            split
            · rfl
            · rename_i hNe
              have hAuxP : ∀ (xs : List Item), (xs.filter (·.group != prep.command.group)).countP (sourceCallbackFor k) =
                  xs.countP (sourceCallbackFor k) := by
                intro xs
                induction xs with
                | nil => rfl
                | cons x xs' ih =>
                  simp only [List.filter_cons]
                  by_cases hG : (x.group != prep.command.group) = true
                  · simp only [hG, ↓reduceIte, List.countP_cons, ih]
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
                          exact (hG hT).elim
                        | _ => rfl
                    simp only [hG, Bool.false_eq_true, ↓reduceIte, List.countP_cons, hNotSrc, ih]; omega
              exact hAuxP tl1
          unfold QueueData.openSources QueueData.allItems
          dsimp only [setItems]
          congr 1
          obtain ⟨restF, hP1, hP2⟩ := flatMap_put_perm guarded.queues (fun xs => xs) key (h1 :: tl1) (prune prep.command.group tl1) hGet1
          change ((put guarded.queues key (prune prep.command.group tl1)).flatMap (fun e => e.2)).countP (sourceCallbackFor k) =
            (guarded.queues.flatMap (fun e => e.2)).countP (sourceCallbackFor k)
          rw [hP2.countP_eq, hP1.countP_eq, List.cons_append, List.countP_cons, hNotCb]
          simp only [List.countP_append, hPruneCount, Bool.false_eq_true, ↓reduceIte]; omega
        have hSubItems : ∀ it ∈ (setItems guarded key (prune prep.command.group ((items guarded key).drop 1))).allItems, it ∈ guarded.allItems := by
          intro it hit
          rw [hDropEq] at hit
          obtain ⟨e, hE, hIt⟩ := List.mem_flatMap.mp hit
          rcases put_mem_nodup guarded.queues hSB.wf.queueKeys key (prune prep.command.group tl1) e hE with rfl | ⟨hOld, _⟩
          · have hInTl : it ∈ tl1 := by
              unfold prune at hIt
              split at hIt
              · exact hIt
              · exact (List.mem_filter.mp hIt).1
            have hGet1 : get guarded.queues key = some (h1 :: tl1) := by
              unfold items at hItems1
              cases hG : get guarded.queues key with
              | none => simp [hG] at hItems1
              | some xs => simp only [hG, Option.getD_some] at hItems1; rw [hItems1]
            exact List.mem_flatMap.mpr ⟨(key, h1 :: tl1), (get_eq_some_iff_mem _ hSB.wf.queueKeys key _).mp hGet1,
              List.mem_cons_of_mem h1 hInTl⟩
          · exact List.mem_flatMap.mpr ⟨e, hOld, hIt⟩
        refine ⟨hMSet, hBelowOut, hWfFin.1, hWfFin.2, hSB.cap,
          ⟨hSB.cb.keys, fun it hit => hSB.cb.items it (hSubItems it hit)⟩,
          hOpenE,
          fun it hit msg hB => hNoErr1 it (hSubItems it hit) msg hB,
          fun it hit c hB => hCmds1 it (hSubItems it hit) c hB,
          fun j hj => ⟨(hJobs1 j hj).1, fun batch hb => ⟨((hJobs1 j hj).2 batch hb).1,
            fun it hit hId => ((hJobs1 j hj).2 batch hb).2 it (hSubItems it hit) hId⟩⟩⟩

end Tmuxspec.Server.Queue
