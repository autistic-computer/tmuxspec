import Tmuxspec.Server.QueueWfStep

namespace Tmuxspec.Server.Queue

theorem unlock_ignores_client (name : Bytes) (channel : Option Channel)
    (first second : Nat) (a b : Bool) :
    channelStep .unlock name channel first a = channelStep .unlock name channel second b := by
  rfl

theorem unlock_hands_off (name : Bytes) (ch : Channel) (held : ch.locked = true)
    (first : Nat) (rest : List Nat) (pending : ch.lockers = first :: rest)
    (item : Nat) (caller : Bool) :
    channelStep .unlock name (some ch) item caller =
      { channel := some { ch with lockers := rest }, resumed := [first] } := by
  simp [channelStep, held, pending]

theorem itemAt_allItems (q : QueueData) (id : Nat) :
    itemAt q id = q.allItems.find? (·.id == id) := by
  simp [itemAt, QueueData.allItems]

theorem itemAt_continued (q : QueueData) (id changed : Nat) (phase : Phase) :
    itemAt (changePhase q changed phase) id =
      (itemAt q id).map (fun item => if item.id == changed then { item with phase } else item) := by
  rw [itemAt_allItems, itemAt_allItems]
  have queues : (changePhase q changed phase).allItems =
      q.allItems.map (fun item => if item.id == changed then { item with phase } else item) := by
    simp [changePhase, QueueData.allItems, List.flatMap_map, List.map_flatMap]
  rw [queues, List.find?_map]
  congr 2
  funext item
  simp only [Function.comp_apply]
  split <;> rfl

theorem waiterBelongs_continue (q : QueueData) (ids : List Nat) (client item : Nat) :
    waiterBelongs (continueItems q ids) client item = waiterBelongs q client item := by
  have fold (q : QueueData) (ids : List Nat) :
      waiterBelongs (ids.foldl (fun q id => changePhase q id .continued) q) client item =
        waiterBelongs q client item := by
    induction ids generalizing q with
    | nil => rfl
    | cons id ids ih =>
      rw [List.foldl_cons, ih]
      simp only [waiterBelongs, itemAt_continued]
      cases h : itemAt q item <;> simp <;> split <;> rfl
  exact fold q ids

theorem continueItems_channels (q : QueueData) (ids : List Nat) :
    (continueItems q ids).channels = q.channels := by
  have unchanged (q : QueueData) (ids : List Nat) :
      (ids.foldl (fun q id => changePhase q id .continued) q).channels = q.channels := by
    induction ids generalizing q with
    | nil => rfl
    | cons id ids ih => exact ih _
  exact unchanged q ids

theorem continueItems_eventWaiters (q : QueueData) (ids : List Nat) :
    (continueItems q ids).eventWaiters = q.eventWaiters := by
  have unchanged (q : QueueData) (ids : List Nat) :
      (ids.foldl (fun q id => changePhase q id .continued) q).eventWaiters = q.eventWaiters := by
    induction ids generalizing q with
    | nil => rfl
    | cons id ids ih => exact ih _
  exact unchanged q ids

theorem clientLost_eventWaiters (q : QueueData) (client : Nat) :
    (clientLost q client).eventWaiters =
      q.eventWaiters.filter (fun waiter => !(waiter.pane.isNone && waiterBelongs q client waiter.item)) := by
  simp [clientLost, clientLostChannels, clientLostEvents, continueItems_eventWaiters, waiterBelongs,
    Function.comp_def]

theorem get_filterMap_channel (q : QueueData) (client : Nat)
    (rows : List (Bytes × Channel)) (name : Bytes) (ch : Channel)
    (held : ch.locked = true) (old : get rows name = some ch) :
    get (rows.filterMap fun (key, val) =>
      let val := val.dropClient q client
      if emptyChannel val then none else some (key, val)) name = some (ch.dropClient q client) := by
  induction rows with
  | nil => simp [get] at old
  | cons entry rows ih =>
    obtain ⟨key, val⟩ := entry
    by_cases eq : key = name
    · subst key
      have same : val = ch := by simpa [get] using old
      subst val
      simp [get, emptyChannel, Channel.dropClient, held]
    · have next : get rows name = some ch := by simpa [get, eq] using old
      by_cases drop : emptyChannel (val.dropClient q client) = true
      · simpa only [List.filterMap_cons, drop, ↓reduceIte] using ih next
      · simp only [List.filterMap_cons, drop, Bool.false_eq_true, ↓reduceIte]
        have different : (key == name) = false := by simp [eq]
        simpa only [get, List.find?_cons, different] using ih next

theorem clientLost_channels (q : QueueData) (client : Nat) :
    (clientLost q client).channels = q.channels.filterMap (fun (name, ch) =>
      let ch := ch.dropClient q client
      if emptyChannel ch then none else some (name, ch)) := by
  unfold clientLost clientLostChannels
  rw [continueItems_channels]
  have prior : (clientLostEvents q client).channels = q.channels := by
    simp [clientLostEvents, continueItems_channels]
  have same (id : Nat) : waiterBelongs (clientLostEvents q client) client id =
      waiterBelongs q client id := by
    unfold clientLostEvents
    rw [waiterBelongs_continue]
    rfl
  rw [prior]
  simp [Channel.dropClient, same] <;> rfl

theorem clientLost_channel_registrations (q : QueueData) (client : Nat) (name : Bytes)
    (after : Channel) (present : (name, after) ∈ (clientLost q client).channels) :
    ∃ before, (name, before) ∈ q.channels ∧ after = before.dropClient q client ∧
      emptyChannel after = false := by
  rw [clientLost_channels] at present
  obtain ⟨⟨key, before⟩, member, kept⟩ := List.mem_filterMap.mp present
  dsimp only at kept
  split at kept
  · simp at kept
  · rename_i live
    have same : (key, before.dropClient q client) = (name, after) := Option.some.inj kept
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    have notEmpty : emptyChannel (before.dropClient q client) = false := by
      cases h : emptyChannel (before.dropClient q client) <;> simp_all
    exact ⟨before, member, rfl, notEmpty⟩

theorem clientLost_locked (q : QueueData) (client : Nat) (name : Bytes) (ch : Channel)
    (old : get q.channels name = some ch) (held : ch.locked = true) :
    get (clientLost q client).channels name = some (ch.dropClient q client) := by
  rw [clientLost_channels]
  exact get_filterMap_channel q client _ name ch held old

theorem clientLost_locker (q : QueueData) (client : Nat) (name : Bytes) (ch : Channel)
    (old : get q.channels name = some ch) (held : ch.locked = true) :
    ∃ after, get (clientLost q client).channels name = some after ∧ after.locked = true ∧
      (∀ id, id ∈ after.lockers ↔ id ∈ ch.lockers ∧ waiterBelongs q client id = false) ∧
      (∀ id, id ∈ after.waiters ↔ id ∈ ch.waiters ∧ waiterBelongs q client id = false) := by
  refine ⟨ch.dropClient q client, clientLost_locked q client name ch old held, held, ?_, ?_⟩
  all_goals intro id; simp [Channel.dropClient]

theorem queues_segment (queues : List (Option Nat × List Item)) (key : Option Nat)
    (old new : List Item) (found : get queues key = some old) :
    ∃ before after : List Item,
      queues.flatMap Prod.snd = before ++ old ++ after ∧
      (put queues key new).flatMap Prod.snd = before ++ new ++ after := by
  induction queues with
  | nil => simp [get] at found
  | cons row rest ih =>
    obtain ⟨k, xs⟩ := row
    by_cases eq : k = key
    · subst k
      have h : xs = old := by simpa [get] using found
      subst xs
      exact ⟨[], rest.flatMap Prod.snd, by simp, by simp [put]⟩
    · have tail : get rest key = some old := by simpa [get, eq] using found
      obtain ⟨before, after, original, updated⟩ := ih tail
      refine ⟨xs ++ before, after, ?_, ?_⟩
      · simp [original, List.append_assoc]
      · simp [put, eq, updated, List.append_assoc]

theorem ordinaryNext_queues (p : Params) (q : QState) (key : Option Nat)
    (prep : Prepared) (step : Step) (item : Item) (tail : List Item)
    (data : QueueData) (same : DelegateSame (begun p q prep.parent) data)
    (atHead : items q.queue key = item :: tail) :
    (ordinaryNext p q key prep step data).queue.queues =
        put q.queue.queues key (remainingAfter step prep.command tail) ∧
      (ordinaryNext p q key prep step data).queue.jobs = q.queue.jobs :=
  ordinaryNext_queues_gen p q key prep step data item tail same atHead

theorem remainingAfter_sublist (step : Step) (cmd : Command) (tail : List Item) :
    (remainingAfter step cmd tail).Sublist tail := by
  unfold remainingAfter
  split
  · unfold prune
    split
    · exact List.Sublist.refl _
    · exact List.filter_sublist
  · exact List.Sublist.refl _

theorem remainingAfter_countsSource (step : Step) (cmd : Command) (tail : List Item)
    (owner : Option Nat) :
    (remainingAfter step cmd tail).countP (sourceCallbackFor owner) =
      tail.countP (sourceCallbackFor owner) := by
  unfold remainingAfter
  split
  · unfold prune
    split
    · rfl
    · rename_i nonzero
      rw [List.countP_filter]
      apply List.countP_congr
      intro x _
      have different : (0 : Nat) ≠ cmd.group := by
        intro eq
        exact nonzero (by simp [← eq])
      cases body : x.body <;> simp [sourceCallbackFor, Item.group, body, different]
  · rfl

theorem findItem_distinct (xs : List Item) (nodup : (xs.map Item.id).Nodup)
    (x : Item) (present : x ∈ xs) : xs.find? (·.id == x.id) = some x := by
  induction xs with
  | nil => simp at present
  | cons y ys ih =>
    rcases List.mem_cons.mp present with eq | later
    · subst y
      simp
    · have ne : y.id ≠ x.id := fun eq =>
        (List.nodup_cons.mp nodup).1 (eq ▸ List.mem_map.mpr ⟨x, later, rfl⟩)
      simp [ne, ih (List.nodup_cons.mp nodup).2 later]

theorem advance_ordinary_multiqueue_wellFormed (p : Params) (q : QState) (key : Option Nat)
    (item : Item) (tail : List Item) (rest : List (Option Nat)) (scan : Scan)
    (cmd : Command) (prep : Prepared) (step : Step) (data : QueueData)
    (initial : q.queue.WellFormed) (atHead : items q.queue key = item :: tail)
    (ordinary : OrdinaryStep p q key item cmd prep step data) :
    ∃ next after, advance p q (.fire key item rest) scan = .ok (next, after) ∧
      next.queue.WellFormed := by
  let next := ordinaryNext p q key prep step data
  have same' : DelegateSame (begun p q prep.parent) data := by
    simpa [ordinary.parent] using ordinary.same
  let after : Scan := ⟨rest, scan.progressed ||
    (item.phase == .fresh && !((itemAt next.queue item.id).any (·.phase == .waiting)))⟩
  refine ⟨next, after, by simp [advance, ordinary.fires, next, after], ?_⟩
  have hBegS : StructSame q.queue (begun p q prep.parent) :=
    (numbered_structSame q.queue).trans (guard_structSame p q.state (numbered q.queue) prep.parent.client "begin" _)
  have hDataS : StructSame q.queue data :=
    hBegS.trans ⟨same'.toWorkStill, same'.contexts, same'.nextId, same'.cfgFinished⟩
  have hWfD := ((wellFormedWith_none_iff q.queue).mpr initial).of_structSame hDataS
  let recData := recordStep data q.state prep step
  have hWfRec : recData.WellFormedWith none := recordStep_wf hWfD q.state prep step
  have hRecWork : WorkStill data recData := record_work data q.state prep step
  let ev := if p.literalCaller then { monitorFilter step.state recData with pendingHooks := none } else recData
  have hEvS : StructSame recData ev := by dsimp only [ev]; split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have hWfEv : ev.WellFormedWith none := hWfRec.of_structSame hEvS
  have hStepWf : ∀ d name target, d.WellFormedWith none →
      (emptyHookStep p step.state d prep name target).WellFormedWith none := by
    intro d name target hW
    unfold emptyHookStep
    dsimp only
    split
    · exact hW
    · split
      · exact hW
      · exact (freshContext_wf (hW.of_structSame (trackHook_structSame p d _ name)) _).1
  let status := completedAs step
  let hooked := emptyHookEffect p step.state ev prep (p.metadata prep.command.name) status
  have hWfHooked : hooked.WellFormedWith none := by
    dsimp only [hooked, emptyHookEffect]
    split
    · exact hStepWf ev _ _ hWfEv
    · split
      · exact hStepWf ev _ _ hWfEv
      · exact hWfEv
  let guarded := guard p step.state hooked prep.parent.client
    (if status == .error then "error" else "end") (contextAt hooked prep.parent.context).control
  have hGS : StructSame hooked guarded := guard_structSame p step.state hooked _ _ _
  have hWfG : guarded.WellFormed := (wellFormedWith_none_iff guarded).mp (hWfHooked.of_structSame hGS)
  have hAtG : items guarded key = item :: tail := by
    rw [items, hGS.queues, (emptyHookEffect_work ..).queues, hEvS.queues, hRecWork.queues, hDataS.queues]
    exact atHead
  have hDrop : (setItems guarded key (remainingAfter step prep.command tail)).WellFormed :=
    dropHead_nonSource_wf hWfG key item tail (remainingAfter step prep.command tail)
      hAtG (by simp [ordinary.fresh]) (fun owner eq => by rw [ordinary.body] at eq; cases eq)
      (remainingAfter_sublist step prep.command tail)
      (remainingAfter_countsSource step prep.command tail)
  let fin := queueAfter p step.state hooked key prep status
  have hFinEq : fin = setItems guarded key (remainingAfter step prep.command tail) := by
    unfold fin queueAfter
    by_cases failed : (step.status == .error) = true
    · have result : status = .error := by simp [status, completedAs, failed]
      have guardEq : guarded = guard p step.state hooked prep.parent.client "error"
          (contextAt hooked prep.parent.context).control := by simp [guarded, result]
      simp [result, ← guardEq, hAtG, remainingAfter, failed]
    · have result : status = .normal := by simp [status, completedAs, failed]
      have guardEq : guarded = guard p step.state hooked prep.parent.client "end"
          (contextAt hooked prep.parent.context).control := by simp [guarded, result]
      simp [result, ← guardEq, hAtG, remainingAfter, failed]
  have hWfFin : fin.WellFormed := hFinEq ▸ hDrop
  have hDeadS : StructSame fin (if fin.capture && (clientAt step.state prep.parent.client).isNone then
      guard p q.state fin prep.parent.client (if status == .error then "error" else "end")
        (contextAt fin prep.parent.context).control else fin) := by
    split
    · exact guard_structSame _ _ _ _ _ _
    · exact StructSame.refl _
  have hFlushS : ∀ d, StructSame d (flushNotices d) := fun d => by
    unfold flushNotices; split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have hNextS : StructSame fin next.queue := by
    change StructSame fin (delegatedQueue p q.state data key prep (p.metadata prep.command.name) step)
    unfold delegatedQueue
    change StructSame fin (if !p.literalCaller then fin else
      flushNotices (if fin.capture && (clientAt step.state prep.parent.client).isNone then
        guard p q.state fin prep.parent.client (if status == .error then "error" else "end")
          (contextAt fin prep.parent.context).control else fin))
    split
    · exact StructSame.refl _
    · exact hDeadS.trans (hFlushS _)
  exact (wellFormedWith_none_iff next.queue).mp (((wellFormedWith_none_iff fin).mpr hWfFin).of_structSame hNextS)

theorem action_fire_spec (p : Params) (q : QueueData) (scan : Scan)
    (key : Option Nat) (item : Item) (rest : List (Option Nat))
    (hAct : action p q scan = .fire key item rest) :
    (items q key).head? = some item ∧ item.phase ≠ .waiting := by
  unfold action at hAct
  dsimp only at hAct
  cases hDrop : scan.keys.dropWhile (fun k => !((items q k).head?.any (·.phase != .waiting))) with
  | nil =>
    simp only [hDrop] at hAct
    split at hAct
    · cases hAct
    · split at hAct
      · cases hAct
      · cases hJ : (p.chooseJob (q.jobs.map (·.id))).bind (fun id => q.jobs.find? (·.id == id)) <;> simp [hJ] at hAct
  | cons k ks =>
    simp only [hDrop] at hAct
    cases hHd : (items q k).head? with
    | none => simp [hHd] at hAct
    | some it =>
      simp only [hHd, Action.fire.injEq] at hAct
      obtain ⟨rfl, rfl, _⟩ := hAct
      have hReady : (!((items q k).head?.any (·.phase != .waiting))) = false := by
        have hAux : ∀ (l : List (Option Nat)) (pred : Option Nat → Bool),
            l.dropWhile pred = k :: ks → pred k = false := by
          intro l pred
          induction l with
          | nil => intro h; simp at h
          | cons a as ih =>
            intro h
            cases hp : pred a with
            | true =>
              simp only [List.dropWhile_cons, hp, ↓reduceIte] at h
              exact ih h
            | false =>
              simp only [List.dropWhile_cons, hp, Bool.false_eq_true, ↓reduceIte, List.cons.injEq] at h
              exact h.1 ▸ hp
        exact hAux scan.keys _ hDrop
      have hNW : it.phase ≠ .waiting := by
        intro hEq
        simp [hHd, hEq] at hReady
      exact ⟨hHd, hNW⟩

theorem action_complete_mem (p : Params) (q : QueueData) (scan : Scan) (job : Job)
    (hAct : action p q scan = .complete job) : job ∈ q.jobs := by
  unfold action at hAct
  dsimp only at hAct
  cases hDrop : scan.keys.dropWhile (fun k => !((items q k).head?.any (·.phase != .waiting))) with
  | cons k ks =>
    simp only [hDrop] at hAct
    cases hHd : (items q k).head? <;> simp [hHd] at hAct
  | nil =>
    simp only [hDrop] at hAct
    split at hAct
    · cases hAct
    · split at hAct
      · cases hAct
      · cases hCh : p.chooseJob (q.jobs.map (·.id)) with
        | none => simp [hCh] at hAct
        | some jid =>
          simp only [hCh, Option.bind_some] at hAct
          cases hFind : q.jobs.find? (·.id == jid) with
          | none => simp [hFind] at hAct
          | some j =>
            simp only [hFind, Action.complete.injEq] at hAct
            subst hAct
            exact List.mem_of_find?_eq_some hFind

theorem advance_wellFormed (p : Params) (q : QState) (scan : Scan)
    (safe : QueueSafe p) (wf : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) :
    match advance p q (action p q.queue scan) scan with
    | .ok (next, _) => next.queue.WellFormed ∧ next.queue.cfgFinished = true
    | .error r => r.HoldsQueue (fun d => d.WellFormed ∧ d.cfgFinished = true) := by
  cases hAct : action p q.queue scan with
  | stop =>
    simp only [advance, stopped]
    split <;> exact ⟨wf, hCfg⟩
  | outside reason =>
    simp [advance, Result.HoldsQueue]
  | rescan =>
    simp only [advance]
    exact ⟨wf, hCfg⟩
  | complete job =>
    have hMem := action_complete_mem p q.queue scan job hAct
    simp only [advance]
    cases hComp : completeJob p q.state q.queue job with
    | error reason => simp [Result.HoldsQueue]
    | ok data =>
      obtain ⟨hW, hC⟩ := completeJob_wf wf hCfg p q.state job hMem data hComp
      exact ⟨hW, hC.trans hCfg⟩
  | fire key item rest =>
    obtain ⟨hHd, hNW⟩ := action_fire_spec p q.queue scan key item rest hAct
    simp only [advance]
    cases hFire : fireItem p q.state q.queue key item with
    | error reason => simp [Result.HoldsQueue]
    | ok next =>
      obtain ⟨hW, hC⟩ := fireItem_wf wf safe hCfg q.state hHd hNW next hFire
      exact ⟨hW, hC.trans hCfg⟩

theorem drain_wellFormed (p : Params) (fuel : Nat) (q : QState) (scan : Scan)
    (safe : QueueSafe p) (wf : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) :
    (drain p fuel q scan).HoldsQueue (fun d => d.WellFormed ∧ d.cfgFinished = true) := by
  induction fuel generalizing q scan with
  | zero =>
    unfold drain
    cases hAct : action p q.queue scan with
    | stop =>
      simp only [stopped]
      split <;> exact ⟨wf, hCfg⟩
    | _ => simp [Result.HoldsQueue]
  | succ f ih =>
    unfold drain
    have hStep := advance_wellFormed p q scan safe wf hCfg
    cases hAdv : advance p q (action p q.queue scan) scan with
    | error r => simpa [hAdv] using hStep
    | ok pair =>
      obtain ⟨next, scan'⟩ := pair
      simp only [hAdv] at hStep
      exact ih next scan' hStep.1 hStep.2

theorem run_wellFormed (p : Params) (q : QState)
    (safe : QueueSafe p) (wf : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) :
    (run p q).HoldsQueue (fun d => d.WellFormed ∧ d.cfgFinished = true) :=
  drain_wellFormed p p.fuel q (startScan q.state) safe wf hCfg

theorem submit_wellFormed (p : Params) (q : QState) (client : Option Nat)
    (text : Bytes) (ctx : Context := {})
    (wf : q.queue.WellFormed) :
    (submit p q client text ctx).queue.WellFormed ∧
    (submit p q client text ctx).queue.cfgFinished = q.queue.cfgFinished := by
  unfold submit
  dsimp only
  let current := validCurrent (toFind p.given q.state) ctx.current
  let pctx := { p.parseContext q.state { client := client, current := current } current with
    file := none, firstLine := 0,
    flags := { (p.parseContext q.state { client := client, current := current } current).flags with oneGroup := true } }
  have hPS := parseInto_structSame p pctx q.queue false text
  let parsed := parseInto p pctx q.queue false text
  have hWf1 : parsed.1.WellFormedWith none := ((wellFormedWith_none_iff q.queue).mpr wf).of_structSame hPS
  let saved := ctx.savedTarget.or (saveContextTarget q.state current)
  let ctx' := submissionContext p client { ctx with current, savedTarget := saved }
  obtain ⟨hWf2, hHasCtx, _, hCfg2⟩ := freshContext_wf hWf1 ctx'
  let d2 := (freshContext parsed.1 ctx').1
  let sid := (freshContext parsed.1 ctx').2
  have hBodies : ∀ b ∈ (match parsed.2.1 with
      | .ok commands => submissionBodies p client commands
      | .error message => [.callback (.parseError message ctx.control)]),
      (∀ c, b = .command c → (get d2.contexts sid).isSome = true) ∧
      (∀ o, b ≠ .callback (.sourceComplete o)) := by
    cases hCmds : parsed.2.1 with
    | error msg =>
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact ⟨(fun _ eq => by cases eq), (fun _ eq => by cases eq)⟩
    | ok cmds =>
      intro b hb
      unfold submissionBodies commandBodies at hb
      rcases List.mem_append.mp hb with hCmd | hDone
      · cases cmds with
        | nil =>
          simp only [List.mem_singleton] at hCmd; subst hCmd
          exact ⟨(fun _ eq => by cases eq), (fun _ eq => by cases eq)⟩
        | cons _ _ =>
          obtain ⟨c, _, rfl⟩ := List.mem_map.mp hCmd
          exact ⟨fun _ _ => hHasCtx, fun _ eq => by cases eq⟩
      · split at hDone
        · simp only [List.mem_singleton] at hDone
          subst hDone
          exact ⟨(fun _ eq => by cases eq), (fun _ eq => by cases eq)⟩
        · simp at hDone
  obtain ⟨hWfA, hCfgA, _⟩ := append_wf hWf2 client sid _
    (fun b hb c hbc => (hBodies b hb).1 c hbc)
    (fun b hb o => (hBodies b hb).2 o)
  exact ⟨(wellFormedWith_none_iff _).mp hWfA, hCfgA.trans (hCfg2.trans hPS.cfgFinished)⟩

theorem submitArgv_wellFormed (p : Params) (q : QState) (client : Option Nat)
    (argv : List Bytes) (wf : q.queue.WellFormed) :
    (submitArgv p q client argv).queue.WellFormed ∧
    (submitArgv p q client argv).queue.cfgFinished = q.queue.cfgFinished := by
  unfold submitArgv
  dsimp only
  let pctx := { p.parseContext q.state { client := client } {} with
    file := none, firstLine := 0,
    flags := { (p.parseContext q.state { client := client } {}).flags with oneGroup := true } }
  let res := p.build pctx q.queue.env q.queue.nextGroup (Parse.splitArguments 0 argv)
  let ctrl := (clientAt q.state client).any (·.control)
  let done : List Body := if p.literalCaller && ctrl && (clientAt q.state client).any (·.session.isNone)
    then [.callback .noop] else []
  let d1 : QueueData := match res with
    | .ok (_, cursor) => { q.queue with env := cursor.env, nextGroup := cursor.nextGroup }
    | .error (_, env) => { q.queue with env }
  let bodies : List Body := match res with
    | .ok (cmds, _) => submissionBodies p client (cmds.map (commandOf none false)) ++ done
    | .error (error, _) => [.callback (.parseError error.message ctrl)]
  have hS : StructSame q.queue d1 := by
    dsimp only [d1]
    cases res <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  have hWf1 : d1.WellFormedWith none := ((wellFormedWith_none_iff q.queue).mpr wf).of_structSame hS
  let ctx := submissionContext p client {}
  obtain ⟨hWf2, hHasCtx, _, hCfg2⟩ := freshContext_wf hWf1 ctx
  have hBodies : ∀ b ∈ bodies,
      (∀ c, b = .command c → (get (freshContext d1 ctx).1.contexts (freshContext d1 ctx).2).isSome = true) ∧
      (∀ o, b ≠ .callback (.sourceComplete o)) := by
    dsimp only [bodies]
    cases hR : res with
    | error err =>
      intro b hb
      simp only [List.mem_singleton] at hb
      subst hb
      exact ⟨(fun _ eq => by cases eq), (fun _ eq => by cases eq)⟩
    | ok pair =>
      intro b hb
      rcases List.mem_append.mp hb with hSub | hInit
      · unfold submissionBodies commandBodies at hSub
        rcases List.mem_append.mp hSub with hCmd | hDone
        · cases hM : pair.1.map (commandOf none false) with
          | nil =>
            rw [hM] at hCmd
            simp only [List.mem_singleton] at hCmd; subst hCmd
            exact ⟨(fun _ eq => by cases eq), (fun _ eq => by cases eq)⟩
          | cons _ _ =>
            rw [hM] at hCmd
            obtain ⟨c, _, rfl⟩ := List.mem_map.mp hCmd
            exact ⟨fun _ _ => hHasCtx, fun _ eq => by cases eq⟩
        · split at hDone
          · simp only [List.mem_singleton] at hDone
            subst hDone
            exact ⟨(fun _ eq => by cases eq), (fun _ eq => by cases eq)⟩
          · simp at hDone
      · dsimp only [done] at hInit
        split at hInit
        · simp only [List.mem_singleton] at hInit
          subst hInit
          exact ⟨(fun _ eq => by cases eq), (fun _ eq => by cases eq)⟩
        · simp at hInit
  have hPair : (match res with
      | .ok (cmds, cursor) =>
        ({ q.queue with env := cursor.env, nextGroup := cursor.nextGroup },
          submissionBodies p client (cmds.map (commandOf none false)) ++ done)
      | .error (error, env) =>
        ({ q.queue with env }, [.callback (.parseError error.message ctrl)])) = (d1, bodies) := by
    dsimp only [d1, bodies]
    cases res <;> rfl
  let pair := match res with
    | .ok (cmds, cursor) =>
      ({ q.queue with env := cursor.env, nextGroup := cursor.nextGroup },
        submissionBodies p client (cmds.map (commandOf none false)) ++ done)
    | .error (error, env) =>
      ({ q.queue with env }, [.callback (.parseError error.message ctrl)])
  change (append (freshContext pair.1 ctx).1 client (freshContext pair.1 ctx).2 pair.2).WellFormed ∧
    (append (freshContext pair.1 ctx).1 client (freshContext pair.1 ctx).2 pair.2).cfgFinished = q.queue.cfgFinished
  have hPair' : pair = (d1, bodies) := hPair
  rw [hPair']
  obtain ⟨hWfA, hCfgA, _⟩ := append_wf hWf2 client (freshContext d1 ctx).2 bodies
    (fun b hb c hbc => (hBodies b hb).1 c hbc)
    (fun b hb o => (hBodies b hb).2 o)
  exact ⟨(wellFormedWith_none_iff _).mp hWfA, hCfgA.trans (hCfg2.trans hS.cfgFinished)⟩

theorem runText_wellFormed (p : Params) (q : QState) (client : Option Nat) (text : Bytes)
    (safe : QueueSafe p) (wf : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) :
    (runText p q client text).HoldsQueue (fun d => d.WellFormed ∧ d.cfgFinished = true) := by
  obtain ⟨hW, hC⟩ := submit_wellFormed p q client text { control := (clientAt q.state client).any (·.control) } wf
  exact run_wellFormed p _ safe hW (hC.trans hCfg)

theorem clientLostEvents_wellFormed {q : QueueData} (wf : q.WellFormed) (client : Nat) :
    (clientLostEvents q client).WellFormed ∧
    (clientLostEvents q client).cfgFinished = q.cfgFinished := by
  unfold clientLostEvents
  dsimp only
  let pred := fun (waiter : EventWaiter) => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client)
  let part := q.eventWaiters.partition pred
  have hP : part = (q.eventWaiters.filter pred, q.eventWaiters.filter (fun w => !pred w)) :=
    List.partition_eq_filter_filter (p := pred) (l := q.eventWaiters)
  have hPartEq : part.1 = q.eventWaiters.filter pred ∧ part.2 = q.eventWaiters.filter (fun w => !pred w) :=
    ⟨congrArg Prod.fst hP, congrArg Prod.snd hP⟩
  let q1 : QueueData := { q with eventWaiters := part.2 }
  have hSubEv : part.2.Sublist q.eventWaiters := by rw [hPartEq.2]; exact List.filter_sublist
  have hSubWR : q1.waitRefs.Sublist q.waitRefs := by
    unfold QueueData.waitRefs
    exact (List.Sublist.refl _).append (hSubEv.map EventWaiter.item)
  have hWf1 : q1.WellFormedWith none :=
    { (wellFormedWith_none_iff q).mpr wf with
      events := fun w hw => ((wellFormedWith_none_iff q).mpr wf).events w (hSubEv.subset hw)
      uniqueWaits := hSubWR.nodup wf.uniqueWaits }
  have hNotRef : ∀ id ∈ part.1.map EventWaiter.item, id ∉ q1.waitRefs := by
    intro id hid hIn
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hid
    rw [hPartEq.1] at hw
    obtain ⟨hwMem, hwPred⟩ := List.mem_filter.mp hw
    have hDisj := List.nodup_append.mp wf.uniqueWaits
    have hEvNd : (q.eventWaiters.map EventWaiter.item).Nodup := hDisj.2.1
    unfold QueueData.waitRefs at hIn
    rcases List.mem_append.mp hIn with hLeft | hRight
    · exact hDisj.2.2 _ hLeft w.item (List.mem_map_of_mem (f := EventWaiter.item) hwMem) rfl
    · obtain ⟨w2, hw2, hEqId⟩ := List.mem_map.mp hRight
      change w2 ∈ part.2 at hw2
      rw [hPartEq.2] at hw2
      obtain ⟨hw2Mem, hw2Not⟩ := List.mem_filter.mp hw2
      have hSameW : w2 = w := by
        have aux : ∀ (ws : List EventWaiter), (ws.map EventWaiter.item).Nodup →
            w ∈ ws → w2 ∈ ws → w2.item = w.item → w2 = w := by
          intro ws hNd h1 h2 hE
          induction ws with
          | nil => simp at h1
          | cons a as ih =>
            obtain ⟨hFr, hRest⟩ := List.nodup_cons.mp hNd
            rcases List.mem_cons.mp h1 with rfl | h1'
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · rfl
              · exact (hFr (hE ▸ List.mem_map_of_mem (f := EventWaiter.item) h2')).elim
            · rcases List.mem_cons.mp h2 with rfl | h2'
              · exact (hFr (hE.symm ▸ List.mem_map_of_mem (f := EventWaiter.item) h1')).elim
              · exact ih hRest h1' h2'
        exact aux q.eventWaiters hEvNd hwMem hw2Mem hEqId
      subst hSameW
      simp [hwPred] at hw2Not
  have hHeads : ∀ id ∈ part.1.map EventWaiter.item, ∀ x, itemAt q1 id = some x →
      ∃ entry ∈ q1.queues, entry.2.head? = some x ∧ (∃ cmd, x.body = .command cmd) := by
    intro id hid x hat
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hid
    rw [hPartEq.1] at hw
    have hwMem := (List.mem_filter.mp hw).1
    have hInOld : w.item ∈ q.waitRefs :=
      List.mem_append_right _ (List.mem_map_of_mem (f := EventWaiter.item) hwMem)
    obtain ⟨e, he, y, hHd, hyId, hCmd⟩ := ((wellFormedWith_none_iff q).mpr wf).waitRef_head hInOld
    have hyM : y ∈ q.allItems := by
      cases hL : e.2 with
      | nil => simp [hL] at hHd
      | cons hd tl =>
        simp only [hL, List.head?_cons, Option.some.injEq] at hHd
        rw [hHd] at hL
        exact (mem_allItems_iff q y).mpr ⟨e, he, by simp [hL]⟩
    have hAtY := itemAt_eq_some_of_mem q wf.distinct hyM
    rw [hyId] at hAtY
    have hEq : x = y := Option.some.inj (hat.symm.trans hAtY)
    subst hEq
    exact ⟨e, he, hHd, hCmd⟩
  obtain ⟨hWfC, hCfgC⟩ := continueItems_wf hWf1 (part.1.map EventWaiter.item) hNotRef hHeads
  exact ⟨(wellFormedWith_none_iff _).mp hWfC, hCfgC⟩

theorem clientLostChannels_wellFormed {q : QueueData} (wf : q.WellFormed) (client : Nat) :
    (clientLostChannels q client).WellFormed ∧
    (clientLostChannels q client).cfgFinished = q.cfgFinished := by
  unfold clientLostChannels
  dsimp only
  let ordered := q.channels.mergeSort (fun a b => bytesLE a.1 b.1)
  let resumed := ordered.flatMap (fun (_, ch) => (ch.waiters ++ ch.lockers).filter (waiterBelongs q client))
  let newChannels := q.channels.filterMap fun (name, ch) =>
    let ch := ch.dropClient q client
    if emptyChannel ch then none else some (name, ch)
  let q1 : QueueData := { q with channels := newChannels }
  have hChKeys : (newChannels.map Prod.fst).Nodup := by
    have aux : ∀ (cs : List (Bytes × Channel)), (cs.map Prod.fst).Nodup →
        ((cs.filterMap fun (name, ch) =>
          let ch := ch.dropClient q client
          if emptyChannel ch then none else some (name, ch)).map Prod.fst).Sublist (cs.map Prod.fst) := by
      intro cs hNd
      induction cs with
      | nil => exact List.Sublist.slnil
      | cons hd tl ih =>
        obtain ⟨k, v⟩ := hd
        simp only [List.filterMap_cons]
        cases hEmp : emptyChannel (v.dropClient q client) with
        | true =>
          simp only [↓reduceIte, List.map_cons]
          exact List.Sublist.cons k (ih (List.nodup_cons.mp hNd).2)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons]
          exact List.Sublist.cons₂ k (ih (List.nodup_cons.mp hNd).2)
    exact (aux q.channels wf.channelKeys).nodup wf.channelKeys
  have hSubChWR : (newChannels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers)).Sublist
      (q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers)) := by
    have aux : ∀ (cs : List (Bytes × Channel)),
        ((cs.filterMap fun (name, ch) =>
          let ch := ch.dropClient q client
          if emptyChannel ch then none else some (name, ch)).flatMap (fun (_, ch) => ch.waiters ++ ch.lockers)).Sublist
        (cs.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers)) := by
      intro cs
      induction cs with
      | nil => exact List.Sublist.slnil
      | cons hd tl ih =>
        obtain ⟨k, v⟩ := hd
        simp only [List.filterMap_cons]
        cases hEmp : emptyChannel (v.dropClient q client) with
        | true =>
          simp only [↓reduceIte, List.flatMap_cons]
          exact ih.trans (List.sublist_append_right _ _)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_cons, Channel.dropClient]
          exact ((List.filter_sublist).append List.filter_sublist).append ih
    exact aux q.channels
  have hSubWR : q1.waitRefs.Sublist q.waitRefs := by
    unfold QueueData.waitRefs
    exact (hSubChWR.append (List.Sublist.refl _)).append (List.Sublist.refl _)
  have hWf1 : q1.WellFormedWith none :=
    { (wellFormedWith_none_iff q).mpr wf with
      waiters := fun name ch hg id hid => by
        have hMem := (get_eq_some_iff_mem newChannels hChKeys name ch).mp hg
        obtain ⟨⟨k, oldCh⟩, hOldMem, hKept⟩ := List.mem_filterMap.mp hMem
        dsimp only at hKept
        split at hKept
        · simp at hKept
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hKept)
          have hOldG := (get_eq_some_iff_mem q.channels wf.channelKeys k oldCh).mpr hOldMem
          have hidOld : id ∈ oldCh.waiters ++ oldCh.lockers := by
            rcases List.mem_append.mp hid with hW | hL
            · exact List.mem_append_left _ (List.mem_filter.mp hW).1
            · exact List.mem_append_right _ (List.mem_filter.mp hL).1
          exact ((wellFormedWith_none_iff q).mpr wf).waiters k oldCh hOldG id hidOld
      channelKeys := hChKeys
      uniqueWaits := hSubWR.nodup wf.uniqueWaits }
  have hResumedSpec : ∀ id ∈ resumed,
      id ∈ q.channels.flatMap (fun (_, ch) => ch.waiters ++ ch.lockers) ∧
      waiterBelongs q client id = true := by
    intro id hid
    obtain ⟨⟨k, ch⟩, hOrdMem, hFilt⟩ := List.mem_flatMap.mp hid
    obtain ⟨hInCh, hBel⟩ := List.mem_filter.mp hFilt
    have hMemQ : (k, ch) ∈ q.channels := (List.mergeSort_perm q.channels _).mem_iff.mp hOrdMem
    exact ⟨List.mem_flatMap.mpr ⟨(k, ch), hMemQ, hInCh⟩, hBel⟩
  have hNotRef : ∀ id ∈ resumed, id ∉ q1.waitRefs := by
    intro id hid hIn
    obtain ⟨hInChOld, hBel⟩ := hResumedSpec id hid
    have hDisj1 := List.nodup_append.mp wf.uniqueWaits
    have hDisj2 := List.nodup_append.mp hDisj1.1
    unfold QueueData.waitRefs at hIn
    rcases List.mem_append.mp hIn with hLeft | hEv
    · rcases List.mem_append.mp hLeft with hCh | hJob
      · obtain ⟨⟨k, ch⟩, hMemC, hInC⟩ := List.mem_flatMap.mp hCh
        obtain ⟨⟨k0, oldCh⟩, _, hKept⟩ := List.mem_filterMap.mp hMemC
        dsimp only at hKept
        split at hKept
        · simp at hKept
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hKept)
          rcases List.mem_append.mp hInC with hW | hL
          · have hNot := (List.mem_filter.mp hW).2
            simp [hBel] at hNot
          · have hNot := (List.mem_filter.mp hL).2
            simp [hBel] at hNot
      · exact hDisj2.2.2 id hInChOld id hJob rfl
    · exact hDisj1.2.2 id (List.mem_append_left _ hInChOld) id hEv rfl
  have hHeads : ∀ id ∈ resumed, ∀ x, itemAt q1 id = some x →
      ∃ entry ∈ q1.queues, entry.2.head? = some x ∧ (∃ cmd, x.body = .command cmd) := by
    intro id hid x hat
    obtain ⟨hInChOld, _⟩ := hResumedSpec id hid
    have hInOld : id ∈ q.waitRefs := List.mem_append_left _ (List.mem_append_left _ hInChOld)
    obtain ⟨e, he, y, hHd, hyId, hCmd⟩ := ((wellFormedWith_none_iff q).mpr wf).waitRef_head hInOld
    have hyM : y ∈ q.allItems := by
      cases hL : e.2 with
      | nil => simp [hL] at hHd
      | cons hd tl =>
        simp only [hL, List.head?_cons, Option.some.injEq] at hHd
        rw [hHd] at hL
        exact (mem_allItems_iff q y).mpr ⟨e, he, by simp [hL]⟩
    have hAtY := itemAt_eq_some_of_mem q wf.distinct hyM
    rw [hyId] at hAtY
    have hEq : x = y := Option.some.inj (hat.symm.trans hAtY)
    subst hEq
    exact ⟨e, he, hHd, hCmd⟩
  obtain ⟨hWfC, hCfgC⟩ := continueItems_wf hWf1 resumed hNotRef hHeads
  exact ⟨(wellFormedWith_none_iff _).mp hWfC, hCfgC⟩

theorem clientLost_wellFormed {q : QueueData} (wf : q.WellFormed) (client : Nat) :
    (clientLost q client).WellFormed ∧ (clientLost q client).cfgFinished = q.cfgFinished := by
  unfold clientLost
  obtain ⟨hWfE, hCfgE⟩ := clientLostEvents_wellFormed wf client
  obtain ⟨hWfC, hCfgC⟩ := clientLostChannels_wellFormed hWfE client
  exact ⟨hWfC, hCfgC.trans hCfgE⟩

theorem sourceFile_startup_breaks_sourceDepth (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (wf : q.WellFormed) (hStart : q.cfgFinished = false)
    (hNoArgs : prep.command.args = []) (hDepth0 : (get q.sourceDepth prep.client).getD 0 = 0) :
    ∃ out, sourceFile p st q prep = .ok (out, .normal) ∧
      (get out.sourceDepth prep.client).getD 0 = 1 ∧
      out.openSources prep.client = 0 ∧ ¬ out.WellFormed := by
  have hOpen0 : q.openSources prep.client = 0 := (wf.sourceDepth prep.client).symm.trans hDepth0
  have hEq : sourceFile p st q prep =
      .ok ({ q with sourceDepth := put q.sourceDepth prep.client 1 }, .normal) := by
    simp [sourceFile, hDepth0, hNoArgs, sourceCompleted, hStart,
      Bind.bind, Except.bind, Pure.pure, Except.pure, List.mapM_nil]
  refine ⟨{ q with sourceDepth := put q.sourceDepth prep.client 1 }, hEq, ?_, ?_, ?_⟩
  · simp [get_put_same]
  · exact hOpen0
  · intro hWf
    have hSD := hWf.sourceDepth prep.client
    simp only [get_put_same, Option.getD_some] at hSD
    change (1 : Nat) = q.openSources prep.client at hSD
    omega

end Tmuxspec.Server.Queue
