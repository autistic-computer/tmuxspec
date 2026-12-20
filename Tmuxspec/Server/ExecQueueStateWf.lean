import Tmuxspec.Server.QueueStateWf
import Tmuxspec.Server.QueueBufferThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)

def QueueStateOK (st : State) (q : Queue.QueueData) : Prop :=
  q.WellFormed ∧ q.cfgFinished = true ∧ Queue.QueueClientBound st.clients.length q

def QueueResult.HoldsState (P : State → Queue.QueueData → Prop) : QueueResult → Prop
  | .done q | .blocked q => P q.state q.queue
  | .outside _ | .rejected _ | .exhausted => True

theorem keyInsert_frame {data : Queue.QueueData} {surplus : Option Nat → Nat}
    (wf : data.WellFormed surplus) (key : Option Nat) (item : Queue.Item)
    (ctx : Nat) (bodies : List Queue.Body)
    (head : (Queue.items data key).head? = some item)
    (ctxValid : ∀ b ∈ bodies, ∀ cmd, b = .command cmd →
      (Queue.get data.contexts ctx).isSome = true)
    (noSource : ∀ b ∈ bodies, ∀ owner, b ≠ .callback (.sourceComplete owner)) :
    let next := (Queue.insertAfter data item.id item.client ctx bodies).1
    next.WellFormed surplus ∧ next.cfgFinished = data.cfgFinished ∧
      (Queue.items next key).head? = some item := by
  obtain ⟨xs, hxs, _⟩ := Queue.mem_items_mem_queues (List.mem_of_head? head)
  have get := (Queue.get_eq_some_iff_mem _ wf.queueKeys key xs).mpr hxs
  have oldHead : xs.head? = some item := by simpa [Queue.items, get] using head
  have ins := Queue.insertAfter_wf ((Queue.wellFormedWith_none_iff data).mpr wf)
    item.id item.client ctx bodies ctxValid noSource
  dsimp only at ins ⊢
  obtain ⟨⟨other, tail⟩, mem, same, _, keeps⟩ := ins.2.2.2.1 (key, xs) hxs
  dsimp at same
  subst other
  have newGet := (Queue.get_eq_some_iff_mem _ ins.1.queueKeys key tail).mpr mem
  refine ⟨(Queue.wellFormedWith_none_iff _).mp ins.1, ins.2.1, ?_⟩
  simpa [Queue.items, newGet] using keeps item oldHead

theorem keyInsert_clientBound {data : Queue.QueueData} {n : Nat}
    (distinct : (data.allItems.map Queue.Item.id).Nodup)
    (bounded : Queue.QueueClientBound n data) (item : Queue.Item)
    (member : item ∈ data.allItems) (ctx : Nat) (bodies : List Queue.Body)
    (noSource : ∀ b ∈ bodies, ∀ owner, b ≠ .callback (.sourceComplete owner)) :
    Queue.QueueClientBound n (Queue.insertAfter data item.id item.client ctx bodies).1 := by
  apply bounded.insertAfter
  · intro cid xs queue ⟨other, otherMem, id⟩
    have all : other ∈ data.allItems :=
      (Queue.mem_allItems_iff data other).mpr ⟨(some cid, xs), queue, otherMem⟩
    have same := Queue.mem_allItems_unique_id data distinct all member id
    subst other
    exact bounded.clientOwn cid xs queue item otherMem
  · intro body inBodies cid source
    exact False.elim (noSource body inBodies (some cid) source)

structure KeyQueueFrame (before after : Queue.QueueData) (key : Option Nat)
    (item : Queue.Item) : Prop where
  wellFormed : ∀ {surplus}, before.WellFormed surplus → after.WellFormed surplus
  config : ∀ {surplus}, before.WellFormed surplus → after.cfgFinished = before.cfgFinished
  bounded : ∀ {n}, before.WellFormed → Queue.QueueClientBound n before →
    Queue.QueueClientBound n after
  head : ∀ {surplus}, before.WellFormed surplus → (Queue.items after key).head? = some item
  buffers : after.buffers = before.buffers

private theorem KeyQueueFrame.refl {data : Queue.QueueData} {key : Option Nat} {item : Queue.Item}
    (head : (Queue.items data key).head? = some item) : KeyQueueFrame data data key item :=
  ⟨id, fun _ => rfl, fun _ h => h, fun _ => head, rfl⟩

private theorem KeyQueueFrame.trans {before mid after : Queue.QueueData}
    {key : Option Nat} {item : Queue.Item}
    (first : KeyQueueFrame before mid key item) (second : KeyQueueFrame mid after key item) :
    KeyQueueFrame before after key item :=
  ⟨fun wf => second.wellFormed (first.wellFormed wf),
    fun wf => (second.config (first.wellFormed wf)).trans (first.config wf),
    fun wf bound => second.bounded (first.wellFormed wf) (first.bounded wf bound),
    fun wf => second.head (first.wellFormed wf), second.buffers.trans first.buffers⟩

private theorem KeyQueueFrame.of_structSame {before after : Queue.QueueData}
    {key : Option Nat} {item : Queue.Item}
    (same : Queue.StructSame before after) (buffers : after.buffers = before.buffers)
    (head : (Queue.items before key).head? = some item) : KeyQueueFrame before after key item := by
  refine ⟨fun wf => (Queue.wellFormedWith_none_iff _).mp
    (((Queue.wellFormedWith_none_iff _).mpr wf).of_structSame same), fun _ => same.cfgFinished,
    fun _ bound => bound.of_structSame same, fun _ => ?_, buffers⟩
  simpa only [Queue.items, same.queues] using head

private theorem keyInsertFrame {data : Queue.QueueData} {key : Option Nat} {item : Queue.Item}
    (head : (Queue.items data key).head? = some item) (ctx : Nat) (bodies : List Queue.Body)
    (ctxValid : ∀ b ∈ bodies, ∀ cmd, b = .command cmd →
      (Queue.get data.contexts ctx).isSome = true)
    (noSource : ∀ b ∈ bodies, ∀ owner, b ≠ .callback (.sourceComplete owner)) :
    KeyQueueFrame data (Queue.insertAfter data item.id item.client ctx bodies).1 key item := by
  have mem : item ∈ data.allItems := by
    obtain ⟨xs, hx, hi⟩ := Queue.mem_items_mem_queues (List.mem_of_head? head)
    exact (Queue.mem_allItems_iff data item).mpr ⟨(key, xs), hx, hi⟩
  refine ⟨fun wf => (keyInsert_frame wf key item ctx bodies head ctxValid noSource).1,
    fun wf => (keyInsert_frame wf key item ctx bodies head ctxValid noSource).2.1,
    fun wf bound => keyInsert_clientBound wf.distinct bound item mem ctx bodies noSource,
    fun wf => (keyInsert_frame wf key item ctx bodies head ctxValid noSource).2.2, ?_⟩
  · exact Queue.insertAfter_buffers _ _ _ _ _

private theorem insertClientKey_frame (q : QueueState) (item : Queue.Item)
    (input : QueuedClientKey) {key : Option Nat}
    (head : (Queue.items q.queue key).head? = some item) :
    KeyQueueFrame q.queue (insertClientKey q item input).queue key item := by
  apply keyInsertFrame head
  · simp
  · simp

private theorem enqueueClientKeys_frame {params : Params} {inputs : QueueInputs}
    {p : Queue.Params} {q next : QueueState} {key : Option Nat}
    {item : Queue.Item} {rest : List (Option Nat)}
    (head : (Queue.items q.queue key).head? = some item)
    (ran : enqueueClientKeys params inputs p q (.fire key item rest) = .ok next) :
    KeyQueueFrame q.queue next.queue key item := by
  unfold enqueueClientKeys at ran
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ran
  repeat' first
  | (solve | cases ran; exact KeyQueueFrame.refl head
           | cases ran; exact insertClientKey_frame _ _ _ head)
  | split at ran
  all_goals cases ran

private theorem queueKeyBinding_frame (q : QueueState) (item : Queue.Item) (event : Keys.Key)
    (target : Find.FindState) (client : Client) (commands : List Parse.Cmd) {key : Option Nat}
    (head : (Queue.items q.queue key).head? = some item) :
    KeyQueueFrame q.queue (queueKeyBinding q item event target client commands).queue key item := by
  unfold queueKeyBinding
  split
  · dsimp only
    let current : Queue.Context := {
      current := target
      savedTarget := Queue.saveContextTarget q.state target
      commandLine := (Queue.contextAt q.queue item.context).commandLine }
    let opened := Queue.freshContext q.queue current
    let groups := (Queue.groupRuns commands).zipIdx opened.1.nextGroup
    let prepared := { opened.1 with nextGroup := opened.1.nextGroup + groups.length }
    have before : KeyQueueFrame q.queue prepared key item := by
      refine ⟨?_, fun _ => rfl, fun _ bounded => bounded.of_fields rfl rfl (Nat.le_succ _), fun _ => head, rfl⟩
      intro _ wf
      have base := (Queue.freshContext_wf ((Queue.wellFormedWith_none_iff _).mpr wf) current).1
      have same : Queue.StructSame opened.1 prepared := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
      exact (Queue.wellFormedWith_none_iff _).mp (base.of_structSame same)
    apply before.trans (keyInsertFrame (data := prepared) head opened.2 _ ?_ ?_)
    · intro _ _ _ _
      simp [prepared, opened, Queue.freshContext, Queue.get_put_same]
    · generalize groups.flatMap _ = commands'
      cases commands' <;> simp [Queue.commandBodies]
  · exact keyInsertFrame head item.context [.callback (.parseError (bytes "client is read-only") false)]
      (by simp) (by simp)

private theorem optionalKeyBinding_frame (q : QueueState) (item : Queue.Item) (event : Keys.Key)
    (target : Find.FindState) (client : Client) (commands : Option (List Parse.Cmd)) {key : Option Nat}
    (head : (Queue.items q.queue key).head? = some item) :
    KeyQueueFrame q.queue (commands.elim q (queueKeyBinding q item event target client)).queue key item := by
  cases commands with
  | none => exact KeyQueueFrame.refl head
  | some commands => exact queueKeyBinding_frame q item event target client commands head

private theorem optionalInsertClientKey_frame (q : QueueState) (item : Queue.Item)
    (input : Option QueuedClientKey) {key : Option Nat}
    (head : (Queue.items q.queue key).head? = some item) :
    KeyQueueFrame q.queue (input.elim q (insertClientKey q item)).queue key item := by
  cases input with
  | none => exact KeyQueueFrame.refl head
  | some input => exact insertClientKey_frame q item input head

private theorem keyActivityEvent_frame {q : Queue.QState} {p : Queue.Params}
    {next : Queue.QState} {event : Hooks.Payload} {key : Option Nat} {item : Queue.Item}
    (head : (Queue.items q.queue key).head? = some item) (fresh : item.phase = .fresh)
    (ran : Queue.submitEvents p q [event] = .ok next) :
    KeyQueueFrame q.queue next.queue key item := by
  unfold Queue.submitEvents at ran
  obtain ⟨data, runEvent, returned⟩ := Queue.except_bind_ok ran
  cases returned
  have enqueued : Queue.enqueueEvent p q.state q.queue event = .ok data := by
    cases h : Queue.enqueueEvent p q.state q.queue event <;>
      simpa [List.foldlM, Bind.bind, Except.bind, pure, Except.pure, h] using runEvent
  have based {surplus} (wf : q.queue.WellFormed surplus) :=
    Queue.enqueueEvent_wf ((Queue.wellFormedWith_none_iff _).mpr wf)
      p q.state event true data enqueued
  refine ⟨fun wf => (Queue.wellFormedWith_none_iff _).mp (based wf).1,
    fun wf => (based wf).2.1, fun wf bound => bound.submitEvents wf.idBound ran, ?_,
    Queue.submitEvents_buffers p q [event] _ ran⟩
  · intro _ wf
    obtain ⟨xs, member, _⟩ := Queue.mem_items_mem_queues (List.mem_of_head? head)
    have oldGet := (Queue.get_eq_some_iff_mem _ wf.queueKeys key xs).mpr member
    have oldHead : xs.head? = some item := by simpa [Queue.items, oldGet] using head
    obtain ⟨⟨other, tail⟩, newMem, same, keeps⟩ := (based wf).2.2 (key, xs) member
    dsimp at same
    subst other
    have newGet := (Queue.get_eq_some_iff_mem _ (based wf).1.queueKeys key tail).mpr newMem
    simpa [Queue.items, newGet] using keeps item oldHead fresh (by simp)

private theorem noteClientKeyActivity_frame {p : Queue.Params} {g : Given} {q next : QueueState}
    {client : Client} {index wid : Nat} {key : Option Nat} {item : Queue.Item}
    (head : (Queue.items q.queue key).head? = some item) (fresh : item.phase = .fresh)
    (ran : noteClientKeyActivity p g q client index wid = .ok next) :
    KeyQueueFrame q.queue next.queue key item := by
  unfold noteClientKeyActivity at ran
  split at ran
  · cases ran; exact KeyQueueFrame.refl head
  · obtain ⟨next', event, returned⟩ := Queue.except_bind_ok ran
    cases returned
    let latest := Queue.put q.queue.latestWindowClients wid client.name
    let sized := { g with latestWindowClient := fun id => latest.lookup id }
    let sizes := if Sessions.optionNumber sized q.state (.window wid) "window-size" == 3 then
        (Sizes.planResize sized q.state [wid]).toOption.getD [] else []
    let data := { q.queue with
      latestWindowClients := latest
      deferredSizes := Sizes.recordDeferredSizes q.state q.queue.deferredSizes sizes [] }
    have activity : KeyQueueFrame q.queue data key item :=
      KeyQueueFrame.of_structSame ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ rfl head
    have posted := keyActivityEvent_frame (q := ⟨q.state, data⟩) head fresh event
    exact activity.trans posted

private theorem fireClientKey_frame {params : Params} {p : Queue.Params} {q next : QueueState}
    {key : Option Nat} {item : Queue.Item} {input : QueuedClientKey} {surplus : Option Nat → Nat}
    (wf : q.queue.WellFormed surplus)
    (head : (Queue.items q.queue key).head? = some item) (fresh : item.phase = .fresh)
    (ran : fireClientKey params p q item input = .ok next) :
    KeyQueueFrame q.queue next.queue key item := by
  let cleared := { q with clientKeys.pending := q.clientKeys.pending.filter (·.1 != item.id) }
  let staged := input.next.elim cleared (insertClientKey cleared item)
  have first := optionalInsertClientKey_frame cleared item input.next head
  unfold fireClientKey at ran
  change (do
    let some (client, i) := staged.state.clients.zipIdx.find? (fun row : Client × Nat =>
      row.1.name == input.name && row.1.created == input.created) | return staged
    let full := noteState staged
    let some result ← planClientKey params full i input.key | return staged
    let g := given params full
    let st := (applyClientKey g staged.state i result).state
    if sentTriggersAlert g st result.sent
        (staged.queue.hookMonitors.isEmpty && staged.queue.eventWaiters.all (·.pane.isSome)) then
      throw (bytes "pane output affects alerts or hooks")
    let keys := result.table.elim staged.keys fun table => (Keys.key_bindings_get_table staged.keys table true).1
    let written := { staged with state := st, keys, queue.sent := staged.queue.sent ++ result.sent }
    let bound := result.commands.elim written (queueKeyBinding written item input.key result.target client)
    let some wid := result.target.window | return bound
    noteClientKeyActivity p g bound client i wid) = .ok next at ran
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at ran
  cases clientFound : staged.state.clients.zipIdx.find? (fun row : Client × Nat =>
      row.1.name == input.name && row.1.created == input.created) with
  | none => simp only [clientFound, Except.ok.injEq] at ran; subst next; exact first
  | some found =>
    obtain ⟨client, index⟩ := found
    simp only [clientFound] at ran
    let full := noteState staged
    cases planned : planClientKey params full index input.key with
    | error _ => simp [full, planned] at ran
    | ok plan =>
      cases plan with
      | none => simp only [full, planned, Except.ok.injEq] at ran; subst next; exact first
      | some result =>
        simp only [full, planned] at ran
        split at ran
        · cases ran
        · let g := given params full
          let st := (applyClientKey g staged.state index result).state
          let keys := result.table.elim staged.keys fun table =>
            (Keys.key_bindings_get_table staged.keys table true).1
          let written := { staged with state := st, keys, queue.sent := staged.queue.sent ++ result.sent }
          have writing : KeyQueueFrame staged.queue written.queue key item :=
            KeyQueueFrame.of_structSame ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ rfl (first.head wf)
          have binding :=
            optionalKeyBinding_frame written item input.key result.target client result.commands (first.head wf)
          have bound := (first.trans writing).trans binding
          cases target : result.target.window with
          | none =>
            simp only [target, Except.ok.injEq] at ran
            subst next
            exact bound
          | some wid =>
            simp only [target] at ran
            exact bound.trans (noteClientKeyActivity_frame (bound.head wf) fresh ran)

theorem stageClientKeys_fire_frame {params : Params} {inputs : QueueInputs} {p : Queue.Params}
    {q next : QueueState} {key : Option Nat} {item : Queue.Item} {rest : List (Option Nat)}
    {surplus : Option Nat → Nat} (wf : q.queue.WellFormed surplus)
    (head : (Queue.items q.queue key).head? = some item)
    (ran : stageClientKeys params inputs p q (.fire key item rest) = .ok next) :
    KeyQueueFrame q.queue next.queue key item := by
  unfold stageClientKeys at ran
  split at ran
  · cases ran; exact KeyQueueFrame.refl head
  dsimp only at ran
  cases phase : item.phase with
  | waiting => simp [phase] at ran; subst next; exact KeyQueueFrame.refl head
  | continued => simp [phase] at ran; subst next; exact KeyQueueFrame.refl head
  | fresh =>
    simp only [phase, beq_self_eq_true, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ran
    split at ran
    · split at ran
      · cases ran; exact KeyQueueFrame.refl head
      · exact fireClientKey_frame wf head phase ran
    · split at ran
      · cases ran
      split at ran
      · cases ran
      exact enqueueClientKeys_frame head ran
    · cases ran; exact KeyQueueFrame.refl head

theorem keyStage_retains_action {p : Queue.Params} {data staged : Queue.QueueData}
    {scan : Queue.Scan} {key : Option Nat} {item : Queue.Item} {rest : List (Option Nat)}
    (selected : Queue.action p data scan = .fire key item rest)
    (head : (Queue.items staged key).head? = some item) :
    Queue.action p staged { scan with keys := rest } = .fire key item rest := by
  obtain ⟨_, ready⟩ := Queue.action_fire_spec p data scan key item rest selected
  have restKeys : ∃ tail, rest = key :: tail := by
    unfold Queue.action at selected
    dsimp only at selected
    cases found : scan.keys.dropWhile (fun k => !((Queue.items data k).head?.any (·.phase != .waiting))) with
    | nil =>
      simp only [found] at selected
      split at selected
      · cases selected
      · split at selected
        · cases selected
        · split at selected <;> cases selected
    | cons chosen tail =>
      simp only [found] at selected
      cases first : (Queue.items data chosen).head? with
      | none => simp [first] at selected
      | some front =>
        simp only [first, Queue.Action.fire.injEq] at selected
        obtain ⟨rfl, _, same⟩ := selected
        exact ⟨tail, same.symm⟩
  obtain ⟨tail, rfl⟩ := restKeys
  simp [Queue.action, head, ready]

theorem queued_queueStateOK (full : Full) : QueueStateOK (queued full).state (queued full).queue := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals simp [queued, Queue.QueueData.allItems, Queue.QueueData.openSources,
    Queue.QueueData.waitRefs, Queue.get]

theorem shiftRemoved_lt {removed len i : Nat} (hLt : i < len) :
    shiftRemoved removed len i < len := by
  unfold shiftRemoved
  split
  · omega
  · split <;> omega

theorem reindexQueue_clientBound {removed len : Nat} (hLt : removed < len) (q : Queue.QueueData)
    (b : Queue.QueueClientBound len q) :
    Queue.QueueClientBound len (reindexQueue removed len q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid xs hm hne
    obtain ⟨⟨k, orig⟩, hOrig, hEq⟩ := List.mem_map.mp hm
    cases k with
    | none => simp [reindexClient] at hEq
    | some c0 =>
      simp only [reindexClient, Option.map_some, Prod.mk.injEq, Option.some.injEq] at hEq
      obtain ⟨hShift, rfl⟩ := hEq
      have hOrigNe : orig ≠ [] := by
        intro h; subst h; exact hne rfl
      rw [← hShift]
      exact shiftRemoved_lt (b.liveQueues c0 orig hOrig hOrigNe)
  · intro cid xs hm it hit
    obtain ⟨⟨k, orig⟩, hOrig, hEq⟩ := List.mem_map.mp hm
    cases k with
    | none => simp [reindexClient] at hEq
    | some c0 =>
      simp only [reindexClient, Option.map_some, Prod.mk.injEq, Option.some.injEq] at hEq
      obtain ⟨hShift, rfl⟩ := hEq
      obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hit
      have hCl := b.clientOwn c0 orig hOrig o hO
      simp [reindexItem, reindexClient, hCl, hShift]
  · intro cid hPos
    rcases (Queue.openSources_pos_iff _ _).mp hPos with ⟨j, hJ, hS⟩ | ⟨e, hE, it, hIn, hCb⟩
    · obtain ⟨j0, hJ0, rfl⟩ := List.mem_map.mp hJ
      obtain ⟨⟨batch, hW⟩, hCl⟩ := (Queue.sourceJobFor_eq_true _ _).mp hS
      cases hCl0 : j0.prepared.client with
      | none => simp [reindexJob, reindexPrepared, reindexClient, hCl0] at hCl
      | some c0 =>
        have hShift : shiftRemoved removed len c0 = cid := by
          simpa [reindexJob, reindexPrepared, reindexClient, hCl0] using hCl
        rw [← hShift]
        apply shiftRemoved_lt
        apply b.liveOpenSources c0
        exact (Queue.openSources_pos_iff q (some c0)).mpr
          (Or.inl ⟨j0, hJ0, (Queue.sourceJobFor_eq_true _ _).mpr ⟨⟨batch, hW⟩, hCl0⟩⟩)
    · obtain ⟨⟨k, orig⟩, hOrig, rfl⟩ := List.mem_map.mp hE
      obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hIn
      have hBody := (Queue.sourceCallbackFor_eq_true _ _).mp hCb
      cases hOb : o.body with
      | command _ => simp [reindexItem, reindexBody, hOb] at hBody
      | callback cb =>
        cases cb with
        | sourceComplete o0 =>
          cases o0 with
          | none => simp [reindexItem, reindexBody, reindexCallback, reindexClient, hOb] at hBody
          | some c0 =>
            have hShift : shiftRemoved removed len c0 = cid := by
              simpa [reindexItem, reindexBody, reindexCallback, reindexClient, hOb] using hBody
            rw [← hShift]
            apply shiftRemoved_lt
            apply b.liveOpenSources c0
            exact (Queue.openSources_pos_iff q (some c0)).mpr
              (Or.inr ⟨(k, orig), hOrig, o, hO, (Queue.sourceCallbackFor_eq_true _ _).mpr hOb⟩)
        | _ => simp [reindexItem, reindexBody, reindexCallback, hOb] at hBody
  · intro job hJ hbg cmd cid hW hT
    obtain ⟨j0, hJ0, rfl⟩ := List.mem_map.mp hJ
    cases hT0 : j0.prepared.targetClient with
    | none => simp [reindexJob, reindexPrepared, reindexClient, hT0] at hT
    | some c0 =>
      have hShift : shiftRemoved removed len c0 = cid := by
        simpa [reindexJob, reindexPrepared, reindexClient, hT0] using hT
      rw [← hShift]
      exact shiftRemoved_lt (b.liveBgCommands j0 hJ0 hbg cmd c0 hW hT0)
  · intro job hJ hbg it hIt hId
    obtain ⟨j0, hJ0, rfl⟩ := List.mem_map.mp hJ
    obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
    obtain ⟨⟨k, orig⟩, hOrig, rfl⟩ := List.mem_map.mp hE
    obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hIn
    have hEq := b.fgParentOwn j0 hJ0 hbg o (List.mem_flatMap.mpr ⟨(k, orig), hOrig, hO⟩) hId
    change reindexClient removed len j0.prepared.parent.client = reindexClient removed len o.client
    rw [hEq]
  · intro job hJ hbg
    obtain ⟨j0, hJ0, rfl⟩ := List.mem_map.mp hJ
    exact b.fgParentLt j0 hJ0 hbg

theorem purgeBody_id_fields (dead : Nat) (it : Queue.Item) :
    let m : Queue.Item := { it with body := purgeBody dead it.body }
    m.id = it.id ∧ m.phase = it.phase ∧ m.context = it.context ∧ m.client = it.client :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem purgeBody_command (dead : Nat) (body : Queue.Body) (cmd : Queue.Command) :
    purgeBody dead body = .command cmd ↔ body = .command cmd := by
  cases body with
  | command c => simp [purgeBody]
  | callback cb =>
    cases cb with
    | sourceComplete o =>
      by_cases ho : o = some dead <;> simp [purgeBody, ho]
    | _ => simp [purgeBody]

theorem purgeBody_sourceCallback (dead : Nat) (k : Option Nat) (it : Queue.Item) :
    Queue.sourceCallbackFor k { it with body := purgeBody dead it.body } =
      if k == some dead then false else Queue.sourceCallbackFor k it := by
  cases hb : it.body with
  | command _ =>
    by_cases hk : k = some dead <;> simp [Queue.sourceCallbackFor, purgeBody, hb, hk]
  | callback cb =>
    cases cb with
    | sourceComplete o =>
      unfold Queue.sourceCallbackFor purgeBody
      simp only [hb]
      by_cases ho : o = some dead
      · subst ho
        simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hk : k = some dead
        · subst hk; simp
        · simp [hk, Ne.symm hk]
      · have hbo : (o == some dead) = false := beq_false_of_ne ho
        simp only [hbo, Bool.false_eq_true, ↓reduceIte]
        by_cases hk : k = some dead
        · subst hk; simp [hbo]
        · simp [hk]
    | _ =>
      by_cases hk : k = some dead <;> simp [Queue.sourceCallbackFor, purgeBody, hb, hk]

theorem sublist_flatMap_filter {α β : Type} (p : α → Bool) (f : α → List β) (xs : List α) :
    ((xs.filter p).flatMap f).Sublist (xs.flatMap f) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons, List.flatMap_cons]
    split
    · exact (List.Sublist.refl (f a)).append ih
    · exact ih.trans (List.sublist_append_right (f a) (rest.flatMap f))

theorem sublist_filterMap_of_filter {α β : Type} (p : α → Bool) (f : α → Option β) (xs : List α) :
    ((xs.filter p).filterMap f).Sublist (xs.filterMap f) := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.filter_cons]
    split
    · simp only [List.filterMap_cons]
      cases f a with
      | none => exact ih
      | some b => exact ih.cons₂ b
    · simp only [List.filterMap_cons]
      cases f a with
      | none => exact ih
      | some b => exact ih.cons b

theorem get_filterMap_assoc {α β : Type} [BEq α] [LawfulBEq α] (f : α → Nat)
    (xs : List (α × β)) (k : α) (v : β) (hGet : Queue.get xs k = some v) (hPos : f k ≠ 0) :
    Queue.get (xs.filterMap fun (a, _) => if f a == 0 then none else some (a, f a)) k = some (f k) := by
  induction xs with
  | nil => simp [Queue.get] at hGet
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    by_cases hEq : a = k
    · subst hEq
      have hB : (f a == 0) = false := beq_false_of_ne hPos
      simp only [List.filterMap_cons, hB, Bool.false_eq_true, ↓reduceIte, Queue.get, List.find?_cons, beq_self_eq_true, Option.map_some]
    · have hNe : (a == k) = false := beq_false_of_ne hEq
      have hTail : Queue.get rest k = some v := by simpa [Queue.get, hNe] using hGet
      by_cases hZ : f a = 0
      · simp only [List.filterMap_cons, hZ, beq_self_eq_true, ↓reduceIte]
        exact ih hTail
      · have hB : (f a == 0) = false := beq_false_of_ne hZ
        simp only [List.filterMap_cons, hB, Bool.false_eq_true, ↓reduceIte, Queue.get, List.find?_cons, hNe]
        exact ih hTail

theorem get_filterMap_assoc_zero {α β : Type} [BEq α] [LawfulBEq α] (f : α → Nat)
    (xs : List (α × β)) (k : α) (hZero : f k = 0) :
    Queue.get (xs.filterMap fun (a, _) => if f a == 0 then none else some (a, f a)) k = none := by
  induction xs with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    by_cases hEq : a = k
    · subst hEq
      simp only [List.filterMap_cons, hZero, beq_self_eq_true, ↓reduceIte]
      exact ih
    · have hNe : (a == k) = false := beq_false_of_ne hEq
      by_cases hZ : f a = 0
      · simp only [List.filterMap_cons, hZ, beq_self_eq_true, ↓reduceIte]
        exact ih
      · have hB : (f a == 0) = false := beq_false_of_ne hZ
        simp only [List.filterMap_cons, hB, Bool.false_eq_true, ↓reduceIte, Queue.get, List.find?_cons, hNe]
        exact ih

theorem purgeDeadClient_openSources_dead (dead : Nat) (q : Queue.QueueData) :
    (purgeDeadClient dead q).openSources (some dead) = 0 := by
  unfold Queue.QueueData.openSources Queue.QueueData.allItems purgeDeadClient
  dsimp only
  have hJ : (q.jobs.filter fun j =>
      (j.background || !((Queue.items q (some dead)).map Queue.Item.id).contains j.prepared.parent.id) &&
      match j.work with
      | .source _ => j.prepared.client != some dead
      | .commands _ => !j.background || j.prepared.targetClient != some dead
      | .shell _ _ => true).countP (Queue.sourceJobFor (some dead)) = 0 := by
    rw [List.countP_eq_zero]
    intro j hj
    have hPred := (List.mem_filter.mp hj).2
    simp only [Bool.and_eq_true] at hPred
    unfold Queue.sourceJobFor
    cases hw : j.work with
    | source _ =>
      have h2 := hPred.2
      simp only [hw, bne_iff_ne, ne_eq] at h2
      simp [h2]
    | _ => simp
  have hI : (((q.queues.filter (·.1 != some dead)).map fun (k, list) =>
      (k, list.map fun it => { it with body := purgeBody dead it.body })).flatMap Prod.snd).countP
      (Queue.sourceCallbackFor (some dead)) = 0 := by
    rw [List.countP_eq_zero]
    intro it hit
    obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hit
    obtain ⟨⟨k, orig⟩, _, rfl⟩ := List.mem_map.mp hE
    obtain ⟨o, _, rfl⟩ := List.mem_map.mp hIn
    rw [purgeBody_sourceCallback dead (some dead) o]
    simp
  exact Nat.add_eq_zero_iff.mpr ⟨hJ, hI⟩

theorem purgeDeadClient_openSources_le (dead : Nat) (q : Queue.QueueData) (k : Option Nat) :
    (purgeDeadClient dead q).openSources k ≤ q.openSources k := by
  by_cases hk : k = some dead
  · subst hk; rw [purgeDeadClient_openSources_dead]; exact Nat.zero_le _
  · unfold Queue.QueueData.openSources Queue.QueueData.allItems purgeDeadClient
    dsimp only
    have hFlat : (((q.queues.filter (·.1 != some dead)).map fun (k, list) =>
        (k, list.map fun it => { it with body := purgeBody dead it.body })).flatMap Prod.snd) =
        ((q.queues.filter (·.1 != some dead)).flatMap Prod.snd).map
          (fun it => { it with body := purgeBody dead it.body }) := by
      simp [List.flatMap_map, List.map_flatMap]
    have hI : (((q.queues.filter (·.1 != some dead)).map fun (k, list) =>
        (k, list.map fun it => { it with body := purgeBody dead it.body })).flatMap Prod.snd).countP
        (Queue.sourceCallbackFor k) ≤ (q.queues.flatMap Prod.snd).countP (Queue.sourceCallbackFor k) := by
      rw [hFlat, List.countP_map]
      have hFun : (Queue.sourceCallbackFor k ∘ fun it => { it with body := purgeBody dead it.body }) =
          Queue.sourceCallbackFor k := by
        funext it
        dsimp only [Function.comp_def]
        rw [purgeBody_sourceCallback dead k it]
        have hNe : (k == some dead) = false := beq_false_of_ne hk
        simp [hNe]
      rw [hFun]
      exact List.Sublist.countP_le (sublist_flatMap_filter _ _ _)
    exact Nat.add_le_add (List.Sublist.countP_le List.filter_sublist) hI

theorem purgeDeadClient_wellFormed (dead : Nat) (q : Queue.QueueData) (wf : q.WellFormed) :
    (purgeDeadClient dead q).WellFormed ∧ (purgeDeadClient dead q).cfgFinished = q.cfgFinished := by
  let deadIds := (Queue.items q (some dead)).map Queue.Item.id
  let mapItem : Queue.Item → Queue.Item := fun it => { it with body := purgeBody dead it.body }
  let p := purgeDeadClient dead q
  have hFlat : p.allItems = ((q.queues.filter (·.1 != some dead)).flatMap Prod.snd).map mapItem := by
    simp [p, purgeDeadClient, Queue.QueueData.allItems, mapItem, List.flatMap_map, List.map_flatMap]
  have hSubOrig : ((q.queues.filter (·.1 != some dead)).flatMap Prod.snd).Sublist q.allItems :=
    sublist_flatMap_filter _ _ _
  have hItemAt : ∀ id, (!deadIds.contains id) = true →
      Queue.itemAt p id = (Queue.itemAt q id).map mapItem := by
    intro id hNotDead
    have hFindMap : ∀ (xs : List Queue.Item),
        (xs.map mapItem).find? (fun it => it.id == id) = (xs.find? (fun it => it.id == id)).map mapItem := by
      intro xs; induction xs with
      | nil => rfl
      | cons a rs ih =>
        simp only [List.map_cons, List.find?_cons]
        have hIdEq : (mapItem a).id = a.id := rfl
        rw [hIdEq]
        cases (a.id == id) <;> simp [ih]
    have hAux : ∀ (qs : List (Option Nat × List Queue.Item)),
        (∀ xs, (some dead, xs) ∈ qs → ∀ it ∈ xs, it.id ≠ id) →
        ((qs.filter (·.1 != some dead)).map fun (k, list) => (k, list.map mapItem)).findSome?
          (fun entry => entry.2.find? (fun it => it.id == id)) =
        (qs.findSome? (fun entry => entry.2.find? (fun it => it.id == id))).map mapItem := by
      intro qs
      induction qs with
      | nil => intro _; rfl
      | cons entry rest ih =>
        intro hNoId
        obtain ⟨k, xs⟩ := entry
        by_cases hk : k = some dead
        · subst hk
          simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.findSome?_cons]
          have hNone : xs.find? (fun it => it.id == id) = none := by
            apply List.find?_eq_none.mpr
            intro it hit
            have hNe := hNoId xs (List.mem_cons_self ..) it hit
            simp [hNe]
          rw [hNone]
          exact ih (fun ys hys => hNoId ys (List.mem_cons_of_mem _ hys))
        · have hb : (k != some dead) = true := by simp [hk]
          simp only [List.filter_cons, hb, ↓reduceIte, List.map_cons, List.findSome?_cons, hFindMap]
          cases xs.find? (fun it => it.id == id) with
          | none => exact ih (fun ys hys => hNoId ys (List.mem_cons_of_mem _ hys))
          | some found => rfl
    unfold Queue.itemAt
    apply hAux q.queues
    intro xs hMem it hIt hEq
    have hGet : Queue.get q.queues (some dead) = some xs :=
      (Queue.get_eq_some_iff_mem q.queues wf.queueKeys (some dead) xs).mpr hMem
    have hInItems : it ∈ Queue.items q (some dead) := by
      unfold Queue.items; rw [hGet, Option.getD_some]; exact hIt
    have hInDead : id ∈ deadIds := List.mem_map.mpr ⟨it, hInItems, hEq⟩
    have hCont : deadIds.contains id = true := List.contains_iff_mem.mpr hInDead
    rw [hCont] at hNotDead
    cases hNotDead
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [hFlat, List.map_map]
    have hIdFun : (Queue.Item.id ∘ mapItem) = Queue.Item.id := rfl
    rw [hIdFun]
    exact (hSubOrig.map Queue.Item.id).nodup wf.distinct
  · intro item hm cmd hCmd
    rw [hFlat] at hm
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hm
    have hOrigCmd : orig.body = .command cmd := (purgeBody_command dead orig.body cmd).mp hCmd
    exact wf.contexts orig (hSubOrig.subset hOrig) cmd hOrigCmd
  · intro name ch hCh id hId
    have hMemCh : (name, ch) ∈ p.channels := by
      unfold Queue.get at hCh
      obtain ⟨pair, hF, rfl⟩ := Option.map_eq_some_iff.mp hCh
      have hK : pair.1 = name := by simpa using List.find?_some hF
      exact hK ▸ List.mem_of_find?_eq_some hF
    obtain ⟨⟨nm0, ch0⟩, hCh0Mem, hCh0Eq⟩ := List.mem_filterMap.mp hMemCh
    dsimp only at hCh0Eq
    split at hCh0Eq
    · cases hCh0Eq
    · simp only [Option.some.injEq, Prod.mk.injEq] at hCh0Eq
      obtain ⟨rfl, rfl⟩ := hCh0Eq
      have hGet0 : Queue.get q.channels nm0 = some ch0 :=
        (Queue.get_eq_some_iff_mem q.channels wf.channelKeys nm0 ch0).mpr hCh0Mem
      have hNotDead : (!deadIds.contains id) = true ∧ id ∈ ch0.waiters ++ ch0.lockers := by
        rcases List.mem_append.mp hId with hW | hL
        · exact ⟨(List.mem_filter.mp hW).2, List.mem_append_left _ (List.mem_filter.mp hW).1⟩
        · exact ⟨(List.mem_filter.mp hL).2, List.mem_append_right _ (List.mem_filter.mp hL).1⟩
      obtain ⟨orig, hAt, hPh⟩ := wf.waiters nm0 ch0 hGet0 id hNotDead.2
      exact ⟨mapItem orig, by rw [hItemAt id hNotDead.1, hAt]; rfl, hPh⟩
  · intro job hJ hBg
    obtain ⟨hJ0, hPred⟩ := List.mem_filter.mp hJ
    simp only [Bool.and_eq_true, hBg, Bool.false_or] at hPred
    obtain ⟨orig, hAt, hPh⟩ := wf.foreground job hJ0 hBg
    exact ⟨mapItem orig, by rw [hItemAt job.prepared.parent.id hPred.1, hAt]; rfl, hPh⟩
  · intro key
    change (Queue.get (q.sourceDepth.filterMap fun (k, _) =>
      let count := p.openSources k
      if count == 0 then none else some (k, count)) key).getD 0 = p.openSources key
    by_cases hZ : p.openSources key = 0
    · rw [get_filterMap_assoc_zero p.openSources q.sourceDepth key hZ, hZ]; rfl
    · have hPos : q.openSources key > 0 := by
        have hLe : p.openSources key ≤ q.openSources key := purgeDeadClient_openSources_le dead q key
        omega
      cases hG : Queue.get q.sourceDepth key with
      | none =>
        have hEq := wf.sourceDepth key
        rw [hG, Option.getD_none] at hEq
        omega
      | some v =>
        rw [get_filterMap_assoc p.openSources q.sourceDepth key v hG hZ]; rfl
  · intro w hW
    obtain ⟨hW0, hNotDead⟩ := List.mem_filter.mp hW
    obtain ⟨orig, hAt, hPh⟩ := wf.events w hW0
    exact ⟨mapItem orig, by rw [hItemAt w.item hNotDead, hAt]; rfl, hPh⟩
  · change (((q.queues.filter (·.1 != some dead)).map fun (k, list) => (k, list.map mapItem)).map Prod.fst).Nodup
    rw [List.map_map]
    have hEq : ((q.queues.filter (·.1 != some dead)).map (Prod.fst ∘ fun (k, list) => (k, list.map mapItem))) =
        (q.queues.map Prod.fst).filter (· != some dead) := by
      induction q.queues with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.filter_cons, List.map_cons]
        split <;> simp [ih]
    rw [hEq]
    exact List.filter_sublist.nodup wf.queueKeys
  · have hSubCh : (p.channels.map Prod.fst).Sublist (q.channels.map Prod.fst) := by
      have aux : ∀ (f : (Bytes × Queue.Channel) → Option (Bytes × Queue.Channel))
          (_ : ∀ x y, f x = some y → y.1 = x.1) (xs : List (Bytes × Queue.Channel)),
          ((xs.filterMap f).map Prod.fst).Sublist (xs.map Prod.fst) := by
        intro f hf xs
        induction xs with
        | nil => simp
        | cons a tl ih =>
          simp only [List.filterMap_cons, List.map_cons]
          cases hfa : f a with
          | none => exact ih.cons a.1
          | some b =>
            simp only [List.map_cons]
            rw [hf a b hfa]
            exact ih.cons_cons a.1
      apply aux _ _ q.channels
      intro ⟨nm, ch⟩ y hy
      dsimp only at hy
      split at hy
      · cases hy
      · cases hy; rfl
    exact hSubCh.nodup wf.channelKeys
  · intro item hm
    rw [hFlat] at hm
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hm
    exact wf.idBound orig (hSubOrig.subset hOrig)
  · exact (List.filter_sublist.map Queue.Job.id).nodup wf.jobIds
  · intro job hJ
    exact wf.jobBound job (List.mem_filter.mp hJ).1
  · intro job hJ hBg
    exact wf.jobContexts job (List.mem_filter.mp hJ).1 hBg
  · intro entry hE item hi
    obtain ⟨⟨k, orig⟩, hOrig, rfl⟩ := List.mem_map.mp hE
    rw [← List.map_drop] at hi
    obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hi
    exact wf.tailFresh (k, orig) (List.mem_filter.mp hOrig).1 o hO
  · intro item hm hNF
    rw [hFlat] at hm
    obtain ⟨orig, hOrig, rfl⟩ := List.mem_map.mp hm
    obtain ⟨cmd, hCmd⟩ := wf.nonFreshCommand orig (hSubOrig.subset hOrig) hNF
    exact ⟨cmd, (purgeBody_command dead orig.body cmd).mpr hCmd⟩
  · have hSubCh : (p.channels.flatMap fun (_, ch) => ch.waiters ++ ch.lockers).Sublist
        (q.channels.flatMap fun (_, ch) => ch.waiters ++ ch.lockers) := by
      have aux : ∀ (f : (Bytes × Queue.Channel) → Option (Bytes × Queue.Channel))
          (_ : ∀ x y, f x = some y → (y.2.waiters ++ y.2.lockers).Sublist (x.2.waiters ++ x.2.lockers))
          (xs : List (Bytes × Queue.Channel)),
          ((xs.filterMap f).flatMap fun (_, ch) => ch.waiters ++ ch.lockers).Sublist
            (xs.flatMap fun (_, ch) => ch.waiters ++ ch.lockers) := by
        intro f hf xs
        induction xs with
        | nil => simp
        | cons a tl ih =>
          simp only [List.filterMap_cons, List.flatMap_cons]
          cases hfa : f a with
          | none => exact ih.trans (List.sublist_append_right _ _)
          | some b =>
            simp only [List.flatMap_cons]
            exact (hf a b hfa).append ih
      apply aux _ _ q.channels
      intro ⟨nm, ch⟩ y hy
      dsimp only at hy
      split at hy
      · cases hy
      · cases hy
        exact List.filter_sublist.append List.filter_sublist
    have hSubJob : ((p.jobs.filter (!·.background)).map (·.prepared.parent.id)).Sublist
        ((q.jobs.filter (!·.background)).map (·.prepared.parent.id)) := by
      apply List.Sublist.map
      have aux : ∀ (f g : Queue.Job → Bool) (xs : List Queue.Job),
          ((xs.filter f).filter g).Sublist (xs.filter g) := by
        intro f g xs
        induction xs with
        | nil => simp
        | cons a rest ih =>
          cases hf : f a <;> cases hg : g a
          · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih
          · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih.cons a
          · simp only [List.filter_cons, hf, hg, Bool.false_eq_true, ↓reduceIte]; exact ih
          · simp only [List.filter_cons, hf, hg, ↓reduceIte]; exact ih.cons_cons a
      exact aux _ (!·.background) q.jobs
    have hSubEv : (p.eventWaiters.map Queue.EventWaiter.item).Sublist
        (q.eventWaiters.map Queue.EventWaiter.item) :=
      List.filter_sublist.map _
    unfold Queue.QueueData.waitRefs
    have hW := wf.uniqueWaits
    unfold Queue.QueueData.waitRefs at hW
    exact ((hSubCh.append hSubJob).append hSubEv).nodup hW
  · intro job hJ batch hW
    obtain ⟨hJ0, hPred⟩ := List.mem_filter.mp hJ
    obtain ⟨hBg, entry, hE, ⟨itP, hItP, hIdP⟩, ⟨itT, hItT, hIdT⟩⟩ := wf.sourceJobs job hJ0 batch hW
    simp only [Bool.and_eq_true, hBg, Bool.false_or] at hPred
    have hNotDeadEntry : entry.1 ≠ some dead := by
      intro hDeadKey
      have hGet : Queue.get q.queues (some dead) = some entry.2 :=
        (Queue.get_eq_some_iff_mem q.queues wf.queueKeys (some dead) entry.2).mpr (hDeadKey ▸ hE)
      have hInItems : itP ∈ Queue.items q (some dead) := by
        unfold Queue.items; rw [hGet, Option.getD_some]; exact hItP
      have hInDead : job.prepared.parent.id ∈ deadIds := List.mem_map.mpr ⟨itP, hInItems, hIdP⟩
      have hCont : deadIds.contains job.prepared.parent.id = true := List.contains_iff_mem.mpr hInDead
      have h1 : (!deadIds.contains job.prepared.parent.id) = true := hPred.1
      rw [hCont] at h1
      cases h1
    refine ⟨hBg, (entry.1, entry.2.map mapItem), ?_,
      ⟨mapItem itP, List.mem_map_of_mem hItP, hIdP⟩,
      ⟨mapItem itT, List.mem_map_of_mem hItT, hIdT⟩⟩
    exact List.mem_map.mpr ⟨entry, List.mem_filter.mpr ⟨hE, by simp [hNotDeadEntry]⟩, rfl⟩

theorem purgeDeadClient_clientBound (dead : Nat) (q : Queue.QueueData)
    (b : Queue.QueueClientBound (dead + 1) q) :
    Queue.QueueClientBound dead (purgeDeadClient dead q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid xs hm hne
    obtain ⟨⟨k, orig⟩, hOrigF, hEq⟩ := List.mem_map.mp hm
    obtain ⟨hOrig, hNe⟩ := List.mem_filter.mp hOrigF
    cases hEq
    have hNeDead : cid ≠ dead := by intro h; subst h; simp at hNe
    have hOrigNe : orig ≠ [] := by intro h; subst h; exact hne rfl
    have hLt := b.liveQueues cid orig hOrig hOrigNe
    omega
  · intro cid xs hm it hit
    obtain ⟨⟨k, orig⟩, hOrigF, hEq⟩ := List.mem_map.mp hm
    obtain ⟨hOrig, _⟩ := List.mem_filter.mp hOrigF
    cases hEq
    obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hit
    exact b.clientOwn cid orig hOrig o hO
  · intro cid hPos
    have hNeDead : cid ≠ dead := by
      intro h; subst h
      rw [purgeDeadClient_openSources_dead] at hPos; omega
    have hLt := b.liveOpenSources cid (Nat.lt_of_lt_of_le hPos (purgeDeadClient_openSources_le dead q (some cid)))
    omega
  · intro job hJ hbg cmd cid hW hT
    obtain ⟨hJ0, hPred⟩ := List.mem_filter.mp hJ
    simp only [Bool.and_eq_true, hbg, Bool.true_or, true_and, hW, Bool.not_true, Bool.false_or, bne_iff_ne, ne_eq] at hPred
    have hNeDead : cid ≠ dead := fun h => hPred (h ▸ hT)
    have hLt := b.liveBgCommands job hJ0 hbg cmd cid hW hT
    omega
  · intro job hJ hbg it hIt hId
    obtain ⟨hJ0, _⟩ := List.mem_filter.mp hJ
    obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
    obtain ⟨⟨k, orig⟩, hOrigF, rfl⟩ := List.mem_map.mp hE
    obtain ⟨hOrig, _⟩ := List.mem_filter.mp hOrigF
    obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hIn
    exact b.fgParentOwn job hJ0 hbg o (List.mem_flatMap.mpr ⟨(k, orig), hOrig, hO⟩) hId
  · intro job hJ hbg
    exact b.fgParentLt job (List.mem_filter.mp hJ).1 hbg

theorem purgeDeadClient_clean (dead : Nat) (q : Queue.QueueData) :
    Queue.get (purgeDeadClient dead q).queues (some dead) = none ∧
    (purgeDeadClient dead q).openSources (some dead) = 0 ∧
    (purgeDeadClient dead q).caller ≠ some dead ∧
    (∀ r ∈ (purgeDeadClient dead q).retval, r.1 ≠ dead) ∧
    (∀ j ∈ (purgeDeadClient dead q).jobs,
      (∀ b, j.work = .source b → j.prepared.client ≠ some dead) ∧
      (j.background = true → ∀ cmd, j.work = .commands cmd → j.prepared.targetClient ≠ some dead)) := by
  refine ⟨?_, purgeDeadClient_openSources_dead dead q, ?_, ?_, ?_⟩
  · unfold Queue.get purgeDeadClient
    dsimp only
    rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro e hE
    obtain ⟨⟨k, orig⟩, hF, rfl⟩ := List.mem_map.mp hE
    have hNe := (List.mem_filter.mp hF).2
    simpa [bne_iff_ne] using hNe
  · unfold purgeDeadClient; dsimp only
    split
    · intro h; cases h
    · next hNe => intro h; exact hNe (by simp [h])
  · intro r hr
    obtain ⟨_, hNe⟩ := List.mem_filter.mp hr
    simpa [bne_iff_ne] using hNe
  · intro j hj
    obtain ⟨_, hPred⟩ := List.mem_filter.mp hj
    simp only [Bool.and_eq_true] at hPred
    refine ⟨fun b hw => ?_, fun hbg cmd hw => ?_⟩
    · have h2 := hPred.2; rw [hw] at h2; simpa [bne_iff_ne] using h2
    · have h2 := hPred.2; rw [hw, hbg] at h2; simpa [bne_iff_ne] using h2

theorem fireItem_deadClient (p : Queue.Params) (st : State) (q : Queue.QueueData) (dead : Nat)
    (item : Queue.Item) (next : Queue.QState)
    (hLen : st.clients.length ≤ dead)
    (b : Queue.QueueClientBound (dead + 1) q)
    (hHead : (Queue.items q (some dead)).head? = some item)
    (ran : Queue.fireItem p st q (some dead) item = .ok next) :
    next.state = st ∧ Queue.QueueClientBound (dead + 1) next.queue := by
  have hItemIn : item ∈ Queue.items q (some dead) := List.mem_of_head? hHead
  obtain ⟨origList, hKeyMem, hItemOrig⟩ := Queue.mem_items_mem_queues hItemIn
  have hItemCl : item.client = some dead := b.clientOwn dead origList hKeyMem item hItemOrig
  have hAtNone : Queue.clientAt st item.client = none := by
    rw [hItemCl]
    simp [Queue.clientAt, List.getElem?_eq_none hLen]
  unfold Queue.fireItem at ran
  dsimp only at ran
  cases hPh : item.phase with
  | waiting => simp only [hPh] at ran; cases ran; exact ⟨rfl, b⟩
  | continued =>
    simp only [hPh] at ran; cases ran
    exact ⟨rfl, b.setItems_subset (some dead) _ (fun it hm => List.mem_of_mem_drop hm)⟩
  | fresh =>
    simp only [hPh] at ran
    let q1 := { q with number := q.number + 1 }
    have b1 : Queue.QueueClientBound (dead + 1) q1 := b.of_fields rfl rfl (Nat.le_refl _)
    cases hBody : item.body with
    | command cmd =>
      have hDeadCond : (item.client.isSome && (Queue.clientAt st item.client).isNone) = true := by
        rw [hAtNone, hItemCl]; rfl
      simp only [hBody, hDeadCond, ↓reduceIte] at ran
      cases ran
      refine ⟨rfl, b1.setItems_subset (some dead) (Queue.prune item.group ((Queue.items q1 (some dead)).drop 1)) ?_⟩
      intro it hm
      unfold Queue.prune at hm
      split at hm
      · exact List.mem_of_mem_drop hm
      · exact List.mem_of_mem_drop (List.mem_filter.mp hm).1
    | callback cb =>
      simp only [hBody] at ran
      obtain ⟨q2, hCb, hRet⟩ := Queue.except_bind_ok ran
      cases hRet
      have b2 : Queue.QueueClientBound (dead + 1) q2 := by
        unfold Queue.runCallback at hCb
        cases cb with
        | noop => cases hCb; exact b1
        | print line => cases hCb; exact b1.of_structSame (Queue.print_structSame st q1 item.client line)
        | parseError msg ctrl =>
          cases ctrl with
          | true =>
            simp only [Except.ok.injEq] at hCb; subst hCb
            let g1 := Queue.guard p st q1 item.client "begin" true
            let g2 := if (Queue.clientAt st item.client).any (·.control) then Queue.controlLine g1 item.client (bytes "parse error: " ++ msg) else g1
            have s1 := Queue.guard_structSame p st q1 item.client "begin" true
            have s2 : Queue.StructSame g1 g2 := by dsimp only [g2]; split; exact Queue.controlLine_structSame g1 _ _; exact Queue.StructSame.refl g1
            have s3 : Queue.StructSame g2 (if g2.capture then { g2 with replies := g2.replies ++ [(item.client, .error (some msg))] } else g2) := by
              split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
            exact b1.of_structSame (((s1.trans s2).trans s3).trans (Queue.guard_structSame p st _ item.client "error" true))
          | false =>
            dsimp only at hCb
            split at hCb
            · cases hCb; exact b1.of_structSame (Queue.reply_structSame q1 item.client _)
            · split at hCb
              · cases hCb
              · split at hCb
                · cases hCb; exact b1
                · cases hCb; exact b1.of_structSame (Queue.error_structSame st q1 item.client none msg)
        | sourceComplete cl =>
          simp only [Except.ok.injEq] at hCb; subst hCb
          have hFold : Queue.StructSame q1 (q1.causes.foldl (fun acc cause =>
              if (Queue.clientAt st item.client).any (·.control) then
                Queue.controlLine acc item.client (bytes "%config-error " ++ cause)
              else Queue.print st acc item.client cause) q1) :=
            Queue.foldl_structSame q1.causes _ q1 fun acc cause => by
              split
              · exact Queue.controlLine_structSame acc item.client _
              · exact Queue.print_structSame st acc item.client cause
          exact (b1.of_structSame hFold).of_fields rfl rfl (Nat.le_refl _)
        | commandDone =>
          simp only [Except.ok.injEq] at hCb; subst hCb
          let diagnosed := q1.replies.any (fun
            | (none, .error (some _)) => true
            | _ => false)
          have hS : Queue.StructSame q1 (if q1.cliSourceFailed && !diagnosed then Queue.reply q1 none (.error (some [])) else q1) := by
            split
            · exact Queue.reply_structSame q1 none _
            · exact Queue.StructSame.refl q1
          exact (b1.of_structSame hS).of_fields rfl rfl (Nat.le_refl _)
      exact ⟨rfl, b2.setItems_subset (some dead) _ (fun it hm => List.mem_of_mem_drop hm)⟩

theorem failDeadQueue_structSame (dead : Nat) (q : Queue.QueueData) :
    Queue.StructSame q (failDeadQueue dead q) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem silenced_structSame (q next : QueueState) :
    Queue.StructSame next.queue (silenced q next).queue :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem drainDeadClient_state_and_bound (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (dead fuel : Nat) (q : QueueState)
    (hSafe : ∀ q0, Queue.QueueSafe (liveQueueParams params inputs p q0))
    (hLen : q.state.clients.length ≤ dead)
    (wf : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true)
    (b : Queue.QueueClientBound (dead + 1) q.queue) :
    (drainDeadClient params inputs p dead fuel q).HoldsState
      (fun st d => st = q.state ∧ d.WellFormed ∧ d.cfgFinished = true ∧ Queue.QueueClientBound (dead + 1) d) := by
  induction fuel generalizing q with
  | zero =>
    unfold drainDeadClient
    cases (Queue.items q.queue (some dead)).head? with
    | none => exact ⟨rfl, wf, hCfg, b⟩
    | some item =>
      dsimp only
      split
      · exact ⟨rfl, wf, hCfg, b⟩
      · trivial
  | succ fuel ih =>
    unfold drainDeadClient
    cases hHd : (Queue.items q.queue (some dead)).head? with
    | none => exact ⟨rfl, wf, hCfg, b⟩
    | some item =>
      dsimp only
      by_cases hWait : item.phase = .waiting
      · simp [hWait]; exact ⟨rfl, wf, hCfg, b⟩
      · have hNotWait : (item.phase == .waiting) = false := beq_false_of_ne hWait
        simp only [hNotWait, Bool.false_eq_true, ↓reduceIte]
        have hAct : Queue.action (liveQueueParams params inputs p q) q.queue ⟨[some dead], false⟩ =
            .fire (some dead) item [some dead] := by
          unfold Queue.action
          have hNe : (item.phase != .waiting) = true := by simp [hWait]
          simp [hHd, hNe]
        have hWfAdv := Queue.advance_wellFormed (liveQueueParams params inputs p q) q.toQState
          ⟨[some dead], false⟩ (hSafe q) wf hCfg
        rw [hAct] at hWfAdv
        unfold advanceQueueCore
        cases hAdv : Queue.advance (liveQueueParams params inputs p q) q.toQState
            (.fire (some dead) item [some dead]) ⟨[some dead], false⟩ with
        | error res =>
          rw [hAdv] at hWfAdv
          simp only [hAdv]
          cases res with
          | done final | blocked final =>
            unfold Queue.advance at hAdv
            cases hF : Queue.fireItem (liveQueueParams params inputs p q) q.state q.queue (some dead) item with
            | error _ => simp [hF] at hAdv
            | ok _ => simp [hF] at hAdv
          | outside _ => simp only [advancingFailure]; split <;> trivial
          | exhausted => trivial
        | ok pair =>
          obtain ⟨next, scan'⟩ := pair
          rw [hAdv] at hWfAdv
          simp only [hAdv, routeQueueReplies]
          unfold Queue.advance at hAdv
          cases hF : Queue.fireItem (liveQueueParams params inputs p q) q.state q.queue (some dead) item with
          | error _ => simp [hF] at hAdv
          | ok next' =>
            simp only [hF, Except.ok.injEq, Prod.mk.injEq] at hAdv
            obtain ⟨rfl, _⟩ := hAdv
            obtain ⟨hStEq, bNext⟩ := fireItem_deadClient (liveQueueParams params inputs p q)
              q.state q.queue dead item next' hLen b hHd hF
            let nextKs := keyStoreAfter params inputs (liveQueueParams params inputs p q) q
              (.fire (some dead) item [some dead])
            have same := silenced_structSame q ⟨next', nextKs, q.clientKeys⟩
            have hRec := ih (silenced q ⟨next', nextKs, q.clientKeys⟩) (hStEq ▸ hLen)
              ((Queue.wellFormedWith_none_iff _).mp (((Queue.wellFormedWith_none_iff _).mpr hWfAdv.1).of_structSame same))
              hWfAdv.2 (bNext.of_structSame same)
            cases hDr : drainDeadClient params inputs p dead fuel (silenced q ⟨next', nextKs, q.clientKeys⟩) with
            | done final =>
              rw [hDr] at hRec
              exact ⟨hRec.1.trans hStEq, hRec.2⟩
            | blocked final =>
              rw [hDr] at hRec
              exact ⟨hRec.1.trans hStEq, hRec.2⟩
            | outside _ | rejected _ | exhausted => trivial

theorem authorizeSubmission_clientBound (submitted : Queue.QState) (first : Nat)
    (b : Queue.QueueClientBound submitted.state.clients.length submitted.queue) :
    Queue.QueueClientBound submitted.state.clients.length (authorizeSubmission submitted first).queue := by
  unfold authorizeSubmission
  dsimp only
  cases hC : submitted.queue.caller with
  | none => simp [Queue.clientAt]; exact b
  | some cid =>
    cases hAt : Queue.clientAt submitted.state (some cid) with
    | none => exact b
    | some peer =>
      dsimp only
      split
      · exact b
      · next msg _ =>
        have bPrior : Queue.QueueClientBound submitted.state.clients.length
            (Queue.setItems submitted.queue (some cid) ((Queue.items submitted.queue (some cid)).filter (·.id < first))) :=
          b.setItems_subset (some cid) ((Queue.items submitted.queue (some cid)).filter (·.id < first))
            (fun it hm => (List.mem_filter.mp hm).1)
        apply bPrior.append (some cid) first [.callback (.parseError msg false)]
        · intro cid' hEq; cases hEq; exact Queue.clientAt_some_lt hAt
        · intro bd hbd _ heq; simp only [List.mem_singleton] at hbd; subst hbd; cases heq

end Tmuxspec.Server.Exec
