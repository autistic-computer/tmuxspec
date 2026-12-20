import Tmuxspec.Server.QueueThm

namespace Tmuxspec.Server.Queue

variable {surplus : Option Nat → Nat}

open Parse (bytes)

theorem get_put_ne [BEq α] [LawfulBEq α] (xs : List (α × β)) (k k' : α) (v : β) (hne : k ≠ k') :
    get (put xs k v) k' = get xs k' := by
  induction xs with
  | nil => simp [get, put, hne]
  | cons head tail ih =>
    obtain ⟨old, val⟩ := head
    by_cases h1 : old = k
    · subst old
      simp [get, put, hne]
    · by_cases h2 : old = k'
      · subst old
        simp [get, put, h1]
      · simpa [get, put, h1, h2] using ih

theorem put_keys_nodup [BEq α] [LawfulBEq α] (xs : List (α × β)) (k : α) (v : β)
    (nodup : (xs.map Prod.fst).Nodup) : ((put xs k v).map Prod.fst).Nodup := by
  induction xs with
  | nil => simp [put]
  | cons head tail ih =>
    obtain ⟨old, val⟩ := head
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    by_cases h : old = k
    · subst old
      simpa [put] using List.nodup_cons.mpr ⟨fresh, rest⟩
    · simp only [put, h, beq_iff_eq, ↓reduceIte, List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, ih rest⟩
      intro mem
      have sub : ∀ a ∈ (put tail k v).map Prod.fst, a = k ∨ a ∈ tail.map Prod.fst := by
        clear nodup fresh rest ih mem
        induction tail with
        | nil => intro a ha; simp [put] at ha; exact Or.inl ha
        | cons p ps ihp =>
          intro a ha
          by_cases hp : p.1 = k
          · simp only [put, hp, beq_self_eq_true, ↓reduceIte, List.map_cons, List.mem_cons] at ha
            rcases ha with rfl | hps
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem p.1 hps)
          · simp only [put, hp, beq_iff_eq, ↓reduceIte, List.map_cons, List.mem_cons] at ha
            rcases ha with rfl | hps
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ihp a hps with rfl | hmem
              · exact Or.inl rfl
              · exact Or.inr (List.mem_cons_of_mem p.1 hmem)
      rcases sub old mem with rfl | hmem
      · exact h rfl
      · exact fresh hmem

theorem get_eq_some_iff_mem [BEq α] [LawfulBEq α] (xs : List (α × β))
    (nodup : (xs.map Prod.fst).Nodup) (k : α) (v : β) :
    get xs k = some v ↔ (k, v) ∈ xs := by
  induction xs with
  | nil => simp [get]
  | cons head tail ih =>
    obtain ⟨old, val⟩ := head
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    by_cases h : old = k
    · subst old
      constructor
      · intro hg
        have eq : val = v := by simpa [get] using hg
        subst eq
        simp
      · intro hm
        rcases List.mem_cons.mp hm with eq | hm
        · cases eq
          simp [get]
        · exact (fresh (List.mem_map.mpr ⟨(k, v), hm, rfl⟩)).elim
    · constructor
      · intro hg
        have hg' : get tail k = some v := by simpa [get, h] using hg
        exact List.mem_cons_of_mem _ ((ih rest).mp hg')
      · intro hm
        rcases List.mem_cons.mp hm with eq | hm
        · cases eq
          exact (h rfl).elim
        · simpa [get, h] using (ih rest).mpr hm

theorem put_put_same [BEq α] [LawfulBEq α] (xs : List (α × β)) (k : α) (a b : β) :
    put (put xs k a) k b = put xs k b := by
  induction xs with
  | nil => simp [put]
  | cons head tail ih =>
    obtain ⟨old, val⟩ := head
    by_cases h : old = k
    · subst old
      simp [put]
    · simp [put, h, ih]

theorem put_get_same [BEq α] [LawfulBEq α] (xs : List (α × β)) (k : α) (v : β)
    (found : get xs k = some v) : put xs k v = xs := by
  induction xs with
  | nil => simp [get] at found
  | cons head tail ih =>
    obtain ⟨old, val⟩ := head
    by_cases h : old = k
    · subst old
      have eq : val = v := by simpa [get] using found
      subst eq
      simp [put]
    · have tailFound : get tail k = some v := by simpa [get, h] using found
      simp [put, h, ih tailFound]

theorem put_mem_nodup [BEq α] [LawfulBEq α] (xs : List (α × β)) (nodup : (xs.map Prod.fst).Nodup)
    (k : α) (v : β) (e : α × β) (mem : e ∈ put xs k v) :
    e = (k, v) ∨ (e ∈ xs ∧ e.1 ≠ k) := by
  induction xs with
  | nil =>
    simp [put] at mem
    exact Or.inl mem
  | cons head tail ih =>
    obtain ⟨old, val⟩ := head
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    by_cases h : old = k
    · subst old
      simp [put] at mem
      rcases mem with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr ⟨List.mem_cons_of_mem _ hm, fun eq =>
          fresh (List.mem_map.mpr ⟨e, hm, eq⟩)⟩
    · simp [put, h] at mem
      rcases mem with rfl | hm
      · exact Or.inr ⟨List.mem_cons_self .., h⟩
      · rcases ih rest hm with rfl | ⟨ht, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨List.mem_cons_of_mem _ ht, hne⟩

theorem put_mem_self [BEq α] [LawfulBEq α] (xs : List (α × β)) (k : α) (v : β) :
    (k, v) ∈ put xs k v := by
  induction xs with
  | nil => simp [put]
  | cons head tail ih =>
    obtain ⟨old, val⟩ := head
    by_cases h : old = k
    · subst old; simp [put]
    · simp [put, h, ih]

theorem put_mem_ne [BEq α] [LawfulBEq α] (xs : List (α × β)) (k : α) (v : β)
    (e : α × β) (mem : e ∈ xs) (hne : e.1 ≠ k) : e ∈ put xs k v := by
  induction xs with
  | nil => simp at mem
  | cons head tail ih =>
    obtain ⟨old, val⟩ := head
    rcases List.mem_cons.mp mem with rfl | hm
    · simp [put, hne]
    · by_cases h : old = k
      · subst old; simp [put, hm]
      · simp [put, h, ih hm]

theorem put_flatMap_segment [BEq α] [LawfulBEq α] (xs : List (α × List β)) (k : α) (new : List β) :
    ∃ before after : List β,
      xs.flatMap Prod.snd = before ++ (get xs k).getD [] ++ after ∧
      (put xs k new).flatMap Prod.snd = before ++ new ++ after := by
  induction xs with
  | nil => exact ⟨[], [], by simp [get], by simp [put]⟩
  | cons row rest ih =>
    obtain ⟨old, vals⟩ := row
    by_cases h : old = k
    · subst old
      exact ⟨[], rest.flatMap Prod.snd, by simp [get], by simp [put]⟩
    · obtain ⟨before, after, hOld, hNew⟩ := ih
      refine ⟨vals ++ before, after, ?_, ?_⟩
      · simp [get, h, hOld, List.append_assoc]
      · simp [put, h, hNew, List.append_assoc]

theorem perm_countP {xs ys : List α} (p : α → Bool) (h : xs.Perm ys) :
    xs.countP p = ys.countP p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [List.countP_cons, ih]
  | swap x y l => simp [List.countP_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem filter_keys_nodup [BEq α] (xs : List (α × β)) (pred : α × β → Bool)
    (nodup : (xs.map Prod.fst).Nodup) : ((xs.filter pred).map Prod.fst).Nodup :=
  (List.filter_sublist.map Prod.fst).nodup nodup

theorem countP_filter_remove {xs : List α} {x : α} (key : α → Nat)
    (nodup : (xs.map key).Nodup) (mem : x ∈ xs) (p : α → Bool) :
    (xs.filter (fun y => key y != key x)).countP p + (if p x then 1 else 0) = xs.countP p := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp mem with rfl | hm
    · have keep : ys.filter (fun z => key z != key x) = ys := by
        apply List.filter_eq_self.mpr
        intro z hz
        simp only [bne_iff_ne, ne_eq]
        intro eq
        exact fresh (eq ▸ List.mem_map_of_mem (f := key) hz)
      by_cases hp : p x <;> simp [keep, hp]
    · have hne : key y ≠ key x := fun eq => fresh (eq ▸ List.mem_map_of_mem (f := key) hm)
      have hneB : (key y != key x) = true := by simp [hne]
      have step := ih rest hm
      simp only [List.filter_cons, hneB, ↓reduceIte, List.countP_cons]
      omega

theorem flatMap_nodup_mem {α : Type} {xs : List (α × List Item)}
    (nodup : ((xs.flatMap Prod.snd).map Item.id).Nodup) {e : α × List Item} (he : e ∈ xs) :
    (e.2.map Item.id).Nodup := by
  induction xs with
  | nil => simp at he
  | cons p ps ih =>
    simp only [List.flatMap_cons, List.map_append] at nodup
    have hNd := List.nodup_append.mp nodup
    rcases List.mem_cons.mp he with rfl | hp
    · exact hNd.1
    · exact ih hNd.2.1 hp

theorem flatMap_nodup_disjoint {α : Type} {xs : List (α × List Item)}
    (keys : (xs.map Prod.fst).Nodup)
    (nodup : ((xs.flatMap Prod.snd).map Item.id).Nodup)
    {e1 e2 : α × List Item} (h1 : e1 ∈ xs) (h2 : e2 ∈ xs) (hne : e1 ≠ e2)
    {x y : Item} (hx : x ∈ e1.2) (hy : y ∈ e2.2) : x.id ≠ y.id := by
  induction xs with
  | nil => simp at h1
  | cons p ps ih =>
    obtain ⟨hFresh, hKeys⟩ := List.nodup_cons.mp keys
    simp only [List.flatMap_cons, List.map_append] at nodup
    obtain ⟨_, hRest, hDisj⟩ := List.nodup_append.mp nodup
    rcases List.mem_cons.mp h1 with rfl | h1'
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact (hne rfl).elim
      · exact hDisj x.id (List.mem_map_of_mem hx) y.id
          (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e2, h2', hy⟩))
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact fun eq => hDisj y.id (List.mem_map_of_mem hy) x.id
          (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨e1, h1', hx⟩)) eq.symm
      · exact ih hKeys hRest h1' h2'

theorem find?_unique_id (xs : List Item) (nodup : (xs.map Item.id).Nodup)
    (x : Item) (mem : x ∈ xs) : xs.find? (·.id == x.id) = some x := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp mem with rfl | hm
    · simp
    · have hne : y.id ≠ x.id := fun eq => fresh (eq ▸ List.mem_map_of_mem (f := Item.id) hm)
      simp [hne, ih rest hm]

theorem itemAt_eq_some_iff (q : QueueData) (nodup : (q.allItems.map Item.id).Nodup)
    (id : Nat) (x : Item) :
    itemAt q id = some x ↔ x ∈ q.allItems ∧ x.id = id := by
  rw [show itemAt q id = q.allItems.find? (·.id == id) from by simp [itemAt, QueueData.allItems]]
  constructor
  · intro h
    exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · rintro ⟨hm, rfl⟩
    exact find?_unique_id q.allItems nodup x hm

theorem mem_allItems_iff (q : QueueData) (x : Item) :
    x ∈ q.allItems ↔ ∃ entry ∈ q.queues, x ∈ entry.2 := by
  simp [QueueData.allItems]

theorem itemAt_eq_some_of_mem (q : QueueData) (nodup : (q.allItems.map Item.id).Nodup)
    {x : Item} (mem : x ∈ q.allItems) : itemAt q x.id = some x :=
  (itemAt_eq_some_iff q nodup x.id x).mpr ⟨mem, rfl⟩

theorem mem_allItems_unique_id (q : QueueData) (nodup : (q.allItems.map Item.id).Nodup)
    {x y : Item} (hx : x ∈ q.allItems) (hy : y ∈ q.allItems) (same : x.id = y.id) : x = y := by
  have h1 := itemAt_eq_some_of_mem q nodup hx
  have h2 := itemAt_eq_some_of_mem q nodup hy
  rw [same] at h1
  exact Option.some.inj (h1.symm.trans h2)

theorem queue_head_of_nonFresh (q : QueueData)
    (tailFresh : ∀ entry ∈ q.queues, ∀ item ∈ entry.2.drop 1, item.phase = .fresh)
    {entry : Option Nat × List Item} (he : entry ∈ q.queues)
    {x : Item} (hx : x ∈ entry.2) (nf : x.phase ≠ .fresh) :
    entry.2.head? = some x := by
  cases hList : entry.2 with
  | nil => simp [hList] at hx
  | cons hd tl =>
    rw [hList] at hx
    rcases List.mem_cons.mp hx with rfl | htl
    · rfl
    · exfalso
      have := tailFresh entry he x (by simpa [hList] using htl)
      exact nf this

structure StructSame (a b : QueueData) : Prop extends WorkStill a b where
  contexts : b.contexts = a.contexts
  nextId : b.nextId = a.nextId
  cfgFinished : b.cfgFinished = a.cfgFinished

theorem StructSame.refl (q : QueueData) : StructSame q q :=
  ⟨WorkStill.refl q, rfl, rfl, rfl⟩

theorem StructSame.trans {a b c : QueueData} (ab : StructSame a b) (bc : StructSame b c) :
    StructSame a c :=
  ⟨ab.toWorkStill.trans bc.toWorkStill, bc.contexts.trans ab.contexts,
    bc.nextId.trans ab.nextId, bc.cfgFinished.trans ab.cfgFinished⟩

def PendingWait (pending : Option Nat) (item : Item) : Prop :=
  item.phase = .waiting ∨ pending = some item.id

structure QueueData.WellFormedWith (pending : Option Nat) (q : QueueData)
    (surplus : Option Nat → Nat := fun _ => 0) : Prop where
  distinct : (q.allItems.map Item.id).Nodup
  contexts : ∀ item ∈ q.allItems, ∀ cmd, item.body = .command cmd →
    (get q.contexts item.context).isSome = true
  waiters : ∀ name ch, get q.channels name = some ch →
    ∀ id ∈ ch.waiters ++ ch.lockers, ∃ item, itemAt q id = some item ∧ PendingWait pending item
  foreground : ∀ job ∈ q.jobs, job.background = false →
    ∃ item, itemAt q job.prepared.parent.id = some item ∧ PendingWait pending item
  sourceDepth : ∀ key, (get q.sourceDepth key).getD 0 = q.openSources key + surplus key
  events : ∀ waiter ∈ q.eventWaiters, ∃ item, itemAt q waiter.item = some item ∧ PendingWait pending item
  queueKeys : (q.queues.map Prod.fst).Nodup
  channelKeys : (q.channels.map Prod.fst).Nodup
  idBound : ∀ item ∈ q.allItems, item.id < q.nextId
  jobIds : (q.jobs.map Job.id).Nodup
  jobBound : ∀ job ∈ q.jobs, job.id < q.nextId
  jobContexts : ∀ job ∈ q.jobs, job.background = false →
    (get q.contexts job.prepared.parent.context).isSome = true
  tailFresh : ∀ entry ∈ q.queues, ∀ item ∈ entry.2.drop 1, item.phase = .fresh
  nonFreshCommand : ∀ item ∈ q.allItems, item.phase ≠ .fresh → ∃ cmd, item.body = .command cmd
  uniqueWaits : q.waitRefs.Nodup
  sourceJobs : ∀ job ∈ q.jobs, ∀ batch, job.work = .source batch →
    job.background = false ∧
    ∃ entry ∈ q.queues, (∃ item ∈ entry.2, item.id = job.prepared.parent.id) ∧
      (∃ item ∈ entry.2, item.id = batch.tail)
  pendingHead : ∀ pid, pending = some pid →
    ∃ entry ∈ q.queues, ∃ x, entry.2.head? = some x ∧ x.id = pid ∧ (∃ cmd, x.body = .command cmd)

theorem QueueData.WellFormedWith.paneWait {pending : Option Nat} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) {pane id : Nat} (found : (pane, id) ∈ q.paneWaits) :
    ∃ item, itemAt q id = some item ∧ PendingWait pending item := by
  obtain ⟨waiter, member, mapped⟩ := List.mem_filterMap.mp found
  cases h : waiter.pane with
  | none => simp [h] at mapped
  | some live =>
    have same : waiter.item = id := by simpa [h] using congrArg (Option.map Prod.snd) mapped
    simpa [same] using wf.events waiter member

theorem wellFormedWith_none_iff (q : QueueData) : q.WellFormedWith none surplus ↔ q.WellFormed surplus := by
  constructor
  · intro h
    refine ⟨h.distinct, h.contexts, ?_, ?_, h.sourceDepth, ?_, h.queueKeys, h.channelKeys,
      h.idBound, h.jobIds, h.jobBound, h.jobContexts, h.tailFresh, h.nonFreshCommand,
      h.uniqueWaits, h.sourceJobs⟩
    · intro name ch hg id hid
      obtain ⟨x, hx, hp⟩ := h.waiters name ch hg id hid
      exact ⟨x, hx, hp.resolve_right (by simp)⟩
    · intro job hj hbg
      obtain ⟨x, hx, hp⟩ := h.foreground job hj hbg
      exact ⟨x, hx, hp.resolve_right (by simp)⟩
    · intro w hw
      obtain ⟨x, hx, hp⟩ := h.events w hw
      exact ⟨x, hx, hp.resolve_right (by simp)⟩
  · intro h
    refine ⟨h.distinct, h.contexts, ?_, ?_, h.sourceDepth, ?_, h.queueKeys, h.channelKeys,
      h.idBound, h.jobIds, h.jobBound, h.jobContexts, h.tailFresh, h.nonFreshCommand,
      h.uniqueWaits, h.sourceJobs, fun _ hp => by simp at hp⟩
    · intro name ch hg id hid
      obtain ⟨x, hx, hp⟩ := h.waiters name ch hg id hid
      exact ⟨x, hx, Or.inl hp⟩
    · intro job hj hbg
      obtain ⟨x, hx, hp⟩ := h.foreground job hj hbg
      exact ⟨x, hx, Or.inl hp⟩
    · intro w hw
      obtain ⟨x, hx, hp⟩ := h.events w hw
      exact ⟨x, hx, Or.inl hp⟩

theorem QueueData.initial_wellFormed : ({} : QueueData).WellFormed := by
  constructor <;> simp [QueueData.allItems, QueueData.openSources, QueueData.waitRefs, get]

theorem QueueData.WellFormedWith.waitRef_spec {pending : Option Nat} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) {id : Nat} (mem : id ∈ q.waitRefs) :
    ∃ item, itemAt q id = some item ∧ PendingWait pending item := by
  unfold QueueData.waitRefs at mem
  rcases List.mem_append.mp mem with left | right
  · rcases List.mem_append.mp left with chMem | jobMem
    · obtain ⟨⟨name, ch⟩, hch, hid⟩ := List.mem_flatMap.mp chMem
      have hg := (get_eq_some_iff_mem q.channels wf.channelKeys name ch).mpr hch
      exact wf.waiters name ch hg id hid
    · obtain ⟨job, hj, rfl⟩ := List.mem_map.mp jobMem
      obtain ⟨hjm, hbg⟩ := List.mem_filter.mp hj
      exact wf.foreground job hjm (by simpa using hbg)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp right
    exact wf.events w hw

theorem QueueData.WellFormedWith.waitRef_head {pending : Option Nat} {q : QueueData}
    (wf : q.WellFormedWith pending surplus) {id : Nat} (mem : id ∈ q.waitRefs) :
    ∃ entry ∈ q.queues, ∃ item, entry.2.head? = some item ∧ item.id = id ∧
      (∃ cmd, item.body = .command cmd) := by
  obtain ⟨item, hat, hp⟩ := wf.waitRef_spec mem
  obtain ⟨hmem, hid⟩ := (itemAt_eq_some_iff q wf.distinct id item).mp hat
  rcases hp with hWait | hPend
  · obtain ⟨entry, he, hIn⟩ := (mem_allItems_iff q item).mp hmem
    have hHead := queue_head_of_nonFresh q wf.tailFresh he hIn (by simp [hWait])
    exact ⟨entry, he, item, hHead, hid, wf.nonFreshCommand item hmem (by simp [hWait])⟩
  · subst hid
    exact wf.pendingHead item.id hPend

theorem QueueData.WellFormedWith.of_structSame {pending : Option Nat} {a b : QueueData}
    (wf : a.WellFormedWith pending surplus) (same : StructSame a b) : b.WellFormedWith pending surplus := by
  have hall : b.allItems = a.allItems := by simp [QueueData.allItems, same.queues]
  have hat : ∀ id, itemAt b id = itemAt a id := fun id => by
    simp [itemAt, same.queues]
  have hwr : b.waitRefs = a.waitRefs := by
    simp [QueueData.waitRefs, same.channels, same.jobs, same.eventWaiters]
  have hos : ∀ key, b.openSources key = a.openSources key := fun key => by
    simp [QueueData.openSources, same.jobs, hall]
  refine ⟨hall ▸ wf.distinct, ?_, ?_, ?_, ?_, ?_, same.queues ▸ wf.queueKeys,
    same.channels ▸ wf.channelKeys, ?_, same.jobs ▸ wf.jobIds, ?_, ?_,
    same.queues ▸ wf.tailFresh, hall ▸ wf.nonFreshCommand, hwr ▸ wf.uniqueWaits, ?_, ?_⟩
  · intro x hx c hb
    rw [same.contexts]
    exact wf.contexts x (hall ▸ hx) c hb
  · intro name ch hg id hid
    rw [same.channels] at hg
    simpa [hat] using wf.waiters name ch hg id hid
  · intro job hj hbg
    rw [same.jobs] at hj
    simpa [hat] using wf.foreground job hj hbg
  · intro key
    rw [same.depth, hos, wf.sourceDepth]
  · intro w hw
    rw [same.eventWaiters] at hw
    simpa [hat] using wf.events w hw
  · intro x hx
    rw [same.nextId]
    exact wf.idBound x (hall ▸ hx)
  · intro job hj
    rw [same.nextId]
    exact wf.jobBound job (same.jobs ▸ hj)
  · intro job hj hbg
    rw [same.contexts]
    exact wf.jobContexts job (same.jobs ▸ hj) hbg
  · intro job hj batch hw
    rw [same.queues]
    exact wf.sourceJobs job (same.jobs ▸ hj) batch hw
  · intro pid hp
    rw [same.queues]
    exact wf.pendingHead pid hp

theorem reply_structSame (q : QueueData) (c : Option Nat) (line : Except (Option Bytes) Bytes) :
    StructSame q (reply q c line) := by
  refine ⟨reply_work q c line, reply_contexts q c line, ?_, ?_⟩
  · cases c <;> by_cases cap : q.capture <;> simp [reply, cap]
    all_goals split <;> rfl
  · cases c <;> by_cases cap : q.capture <;> simp [reply, cap]
    all_goals split <;> rfl

theorem emit_structSame (q : QueueData) (c : Option Nat) (s : Stream) (line : Bytes) :
    StructSame q (emit q c s line) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem controlLine_structSame (q : QueueData) (c : Option Nat) (line : Bytes) :
    StructSame q (controlLine q c line) := by
  unfold controlLine
  cases c with
  | none => exact emit_structSame q none .control line
  | some id =>
    dsimp only [emit]
    split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem setRetval_structSame (q : QueueData) (c : Nat) (code : Nat) :
    StructSame q (setRetval q c code) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem print_structSame (st : State) (q : QueueData) (c : Option Nat) (line : Bytes) :
    StructSame q (print st q c line) := by
  apply (reply_structSame q c (.ok line)).trans
  unfold print
  split
  · exact StructSame.refl _
  · exact emit_structSame _ _ _ _

theorem error_structSame (st : State) (q : QueueData) (c : Option Nat) (cmd : Option Command)
    (line : Bytes) : StructSame q (error st q c cmd line) := by
  apply (reply_structSame q c (.error (some line))).trans
  unfold error
  dsimp only
  split <;> (try dsimp only) <;> split <;>
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem guard_structSame (p : Params) (st : State) (q : QueueData) (c : Option Nat)
    (kind : String) (ctrl : Bool) : StructSame q (guard p st q c kind ctrl) := by
  refine ⟨guard_work p st q c kind ctrl, guard_contexts p st q c kind ctrl, ?_, ?_⟩
  · cases c <;> by_cases cap : q.capture <;> simp [guard, cap, emit]
    all_goals split <;> rfl
  · cases c <;> by_cases cap : q.capture <;> simp [guard, cap, emit]
    all_goals split <;> rfl

theorem numbered_structSame (q : QueueData) : StructSame q (numbered q) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem parseInto_structSame (p : Params) (ctx : Parse.Ctx) (q : QueueData) (v : Bool) (text : Bytes) :
    StructSame q (parseInto p ctx q v text).1 :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem monitorFilter_structSame (st : State) (q : QueueData) :
    StructSame q (monitorFilter st q) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem countHook_structSame (p : Params) (q : QueueData) (owner : Options.Node) (name : Bytes) :
    StructSame q (countHook p q owner name) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem trackHook_structSame (p : Params) (q : QueueData) (owner : Options.Node) (name : Bytes) :
    StructSame q (trackHook p q owner name) := by
  unfold trackHook
  split
  · exact countHook_structSame p q owner name
  · exact StructSame.refl q

theorem foldl_structSame (xs : List α) (f : QueueData → α → QueueData) (q : QueueData)
    (step : ∀ d a, StructSame d (f d a)) : StructSame q (xs.foldl f q) := by
  induction xs generalizing q with
  | nil => exact StructSame.refl q
  | cons x xs ih => exact (step q x).trans (ih (f q x))

theorem writeCurrent_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (id : Nat) (current : Option Find.FindState) (saved : Option Sessions.SavedTarget := none) :
    (writeCurrent q id current saved).WellFormedWith pending surplus := by
  cases current with
  | none => exact wf
  | some cur =>
    exact { wf with
      contexts := fun x hx c hb => get_put_some _ _ _ _ (wf.contexts x hx c hb)
      jobContexts := fun j hj hbg => get_put_some _ _ _ _ (wf.jobContexts j hj hbg) }

theorem recordStep_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (before : State) (prep : Prepared) (step : Step) :
    (recordStep q before prep step).WellFormedWith pending surplus := by
  unfold recordStep
  have h1 := writeCurrent_wf wf prep.parent.context step.current (step.current.bind (saveContextTarget step.state))
  have h2 := h1.of_structSame (foldl_structSame step.lines (fun d line => print before d prep.client line) _ (fun d line => print_structSame before d prep.client line))
  have h3 : (if (step.status == .error && step.error.isNone) = true then
      reply (step.lines.foldl (fun d line => print before d prep.client line)
        (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state)))) prep.client (.error none)
      else step.lines.foldl (fun d line => print before d prep.client line)
        (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state)))).WellFormedWith pending surplus := by
    split
    · exact h2.of_structSame (reply_structSame _ _ _)
    · exact h2
  cases hErr : step.error with
  | none => simpa [hErr] using h3
  | some msg =>
    have h4 := h3.of_structSame (error_structSame before _ prep.client (some prep.command) msg)
    simpa [hErr] using h4

theorem prepare_structSame (p : Params) (st : State) (q : QueueData) (item : Item) (cmd : Command)
    (md : Metadata) (out : QueueData × Prepared × Invocation × Bool)
    (ran : prepare p st q item cmd md = .ok out) :
    StructSame q out.1 ∧ out.2.1.parent = item ∧ out.2.1.command = cmd := by
  unfold prepare at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst out
    exact ⟨error_structSame st q _ (some cmd) _, rfl, rfl⟩
  · cases hSrc : targetFor p (toFind p.given st) (invocationFor p st q item)
        (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client,
          (invocationFor p st q item).current⟩ (md.targetClient.bind cmd.flag)) cmd md.source with
    | error e => simp [hSrc, Bind.bind, Except.bind] at ran
    | ok srcRes =>
      obtain ⟨_, msg1, fail1⟩ := srcRes
      simp only [hSrc, Bind.bind, Except.bind] at ran
      have s1 : StructSame q (msg1.elim q (error st q (invocationFor p st q item).client (some cmd))) := by
        cases msg1 with
        | none => exact StructSame.refl q
        | some m => exact error_structSame st q _ (some cmd) m
      split at ran
      · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
        subst out
        exact ⟨s1, rfl, rfl⟩
      · cases hTgt : targetFor p (toFind p.given st) (invocationFor p st q item)
            (Find.findClient (toFind p.given st) ⟨(invocationFor p st q item).client,
              (invocationFor p st q item).current⟩ (md.targetClient.bind cmd.flag)) cmd md.target with
        | error e => simp [hTgt] at ran
        | ok tgtRes =>
          obtain ⟨_, msg2, fail2⟩ := tgtRes
          simp only [hTgt, Pure.pure, Except.pure, Except.ok.injEq] at ran
          subst out
          have s2 : StructSame (msg1.elim q (error st q (invocationFor p st q item).client (some cmd)))
              (msg2.elim (msg1.elim q (error st q (invocationFor p st q item).client (some cmd)))
                (error st (msg1.elim q (error st q (invocationFor p st q item).client (some cmd)))
                  (invocationFor p st q item).client (some cmd))) := by
            cases msg2 with
            | none => exact StructSame.refl _
            | some m => exact error_structSame st _ _ (some cmd) m
          exact ⟨s1.trans s2, rfl, rfl⟩

theorem freshContext_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (ctx : Context) :
    (freshContext q ctx).1.WellFormedWith pending surplus ∧
      (get (freshContext q ctx).1.contexts (freshContext q ctx).2).isSome = true ∧
      (freshContext q ctx).1.queues = q.queues ∧
      (freshContext q ctx).1.cfgFinished = q.cfgFinished := by
  refine ⟨{ wf with
    contexts := fun x hx c hb => get_put_some _ _ _ _ (wf.contexts x hx c hb)
    idBound := fun x hx => Nat.lt_succ_of_lt (wf.idBound x hx)
    jobBound := fun j hj => Nat.lt_succ_of_lt (wf.jobBound j hj)
    jobContexts := fun j hj hbg => get_put_some _ _ _ _ (wf.jobContexts j hj hbg) },
    by simp [freshContext, get_put_same], rfl, rfl⟩

theorem mkItems_spec (q : QueueData) (client : Option Nat) (ctx : Nat) (bodies : List Body) :
    let (data, added) := mkItems q client ctx bodies
    data.queues = q.queues ∧ data.contexts = q.contexts ∧ data.channels = q.channels ∧
    data.jobs = q.jobs ∧ data.sourceDepth = q.sourceDepth ∧ data.eventWaiters = q.eventWaiters ∧
    data.cfgFinished = q.cfgFinished ∧ data.nextId = q.nextId + bodies.length ∧
    (added.map Item.id).Nodup ∧
    (∀ x ∈ added, q.nextId ≤ x.id ∧ x.id < q.nextId + bodies.length ∧
      x.phase = .fresh ∧ x.context = ctx ∧ x.body ∈ bodies) ∧
    (∀ owner, added.countP (sourceCallbackFor owner) =
      bodies.countP (fun b => match b with | .callback (.sourceComplete o) => o == owner | _ => false)) := by
  have helper (n : Nat) (bs : List Body) :
      let added := (bs.zipIdx n).map fun (body, id) => Item.mk id body ctx client .fresh
      (added.map Item.id).Nodup ∧
      (∀ x ∈ added, n ≤ x.id ∧ x.id < n + bs.length ∧
        x.phase = .fresh ∧ x.context = ctx ∧ x.body ∈ bs) ∧
      (∀ owner, added.countP (sourceCallbackFor owner) =
        bs.countP (fun b => match b with | .callback (.sourceComplete o) => o == owner | _ => false)) := by
    induction bs generalizing n with
    | nil => simp
    | cons b bs ih =>
      obtain ⟨hNodup, hMem, hCount⟩ := ih (n + 1)
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.zipIdx_cons, List.map_cons, List.nodup_cons]
        refine ⟨?_, hNodup⟩
        intro mem
        obtain ⟨x, hx, hEq⟩ := List.mem_map.mp mem
        have := (hMem x hx).1
        omega
      · intro x hx
        simp only [List.zipIdx_cons, List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨Nat.le_refl _, by simp, rfl, rfl, List.mem_cons_self ..⟩
        · obtain ⟨hGe, hLt, hPh, hCtx, hIn⟩ := hMem x hx
          exact ⟨by omega, by simp; omega, hPh, hCtx, List.mem_cons_of_mem _ hIn⟩
      · intro owner
        simp only [List.zipIdx_cons, List.map_cons, List.countP_cons, sourceCallbackFor]
        rw [hCount owner]
        cases b with
        | command _ => simp
        | callback cb => cases cb <;> simp
  obtain ⟨h1, h2, h3⟩ := helper q.nextId bodies
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, h2, h3⟩

theorem commandBodies_nonempty (cmds : List Command) : commandBodies cmds ≠ [] := by
  cases cmds <;> simp [commandBodies]

theorem commandBodies_noSource (cmds : List Command) (b : Body) (hb : b ∈ commandBodies cmds)
    (owner : Option Nat) : b ≠ .callback (.sourceComplete owner) := by
  cases cmds with
  | nil =>
    simp [commandBodies] at hb
    subst hb
    simp
  | cons c cs =>
    simp only [commandBodies, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    simp

theorem addItems_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (key client : Option Nat) (ctx : Nat) (bodies : List Body)
    (before mid : List Item)
    (splitOld : items q key = before ++ mid)
    (headKept : ∀ x, (before ++ mid).head? = some x → (before ++ (mkItems q client ctx bodies).2 ++ mid).head? = some x)
    (tailKept : ∀ x ∈ (before ++ (mkItems q client ctx bodies).2 ++ mid).drop 1,
      x ∈ (before ++ mid).drop 1 ∨ x ∈ (mkItems q client ctx bodies).2)
    (ctxValid : ∀ b ∈ bodies, ∀ cmd, b = .command cmd → (get q.contexts ctx).isSome = true)
    (noSrc : ∀ b ∈ bodies, ∀ owner, b ≠ .callback (.sourceComplete owner)) :
    let (data, added) := mkItems q client ctx bodies
    let next := setItems data key (before ++ added ++ mid)
    next.WellFormedWith pending surplus ∧ next.cfgFinished = q.cfgFinished ∧
    (∀ id x, itemAt q id = some x → itemAt next id = some x) ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ next.queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) := by
  have hSpec := mkItems_spec q client ctx bodies
  rcases hMk : mkItems q client ctx bodies with ⟨data, added⟩
  simp only [hMk] at hSpec ⊢
  obtain ⟨hDq, hDc, hDch, hDj, hDsd, hDev, hDcfg, hDnext, hNodupAdd, hMemAdd, hCountAdd⟩ := hSpec
  have headKept' : ∀ x, (before ++ mid).head? = some x → (before ++ added ++ mid).head? = some x := by
    simpa [hMk] using headKept
  have tailKept' : ∀ x ∈ (before ++ added ++ mid).drop 1, x ∈ (before ++ mid).drop 1 ∨ x ∈ added := by
    simpa [hMk] using tailKept
  let next := setItems data key (before ++ added ++ mid)
  obtain ⟨segPre, segPost, hOldAll, hNewAll⟩ :=
    put_flatMap_segment q.queues key (before ++ added ++ mid)
  have hOldItems : q.allItems = segPre ++ (before ++ mid) ++ segPost := by
    unfold QueueData.allItems
    rw [hOldAll]
    have : (get q.queues key).getD [] = before ++ mid := by simpa [items] using splitOld
    rw [this]
  have hNewItems : next.allItems = segPre ++ (before ++ added ++ mid) ++ segPost := by
    unfold QueueData.allItems
    change (put data.queues key (before ++ added ++ mid)).flatMap Prod.snd = _
    rw [hDq]
    exact hNewAll
  have hPerm : next.allItems.Perm (q.allItems ++ added) := by
    rw [hNewItems, hOldItems]
    have p1 : (before ++ added ++ mid).Perm ((before ++ mid) ++ added) := by
      simpa [List.append_assoc] using List.Perm.append_left before (List.perm_append_comm (l₁ := added) (l₂ := mid))
    have p2 : (segPre ++ (before ++ added ++ mid) ++ segPost).Perm (segPre ++ ((before ++ mid) ++ added) ++ segPost) :=
      (p1.append_left segPre).append_right segPost
    have p3 : (segPre ++ ((before ++ mid) ++ added) ++ segPost).Perm ((segPre ++ (before ++ mid) ++ segPost) ++ added) := by
      simpa [List.append_assoc] using
        List.Perm.append_left segPre (List.Perm.append_left (before ++ mid) (List.perm_append_comm (l₁ := added) (l₂ := segPost)))
    exact p2.trans p3
  have hDistinct : (next.allItems.map Item.id).Nodup := by
    apply (hPerm.map Item.id).symm.nodup
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨wf.distinct, hNodupAdd, ?_⟩
    intro a ha b hb eq
    subst eq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, hEq⟩ := List.mem_map.mp hb
    have h1 := wf.idBound x hx
    have h2 := (hMemAdd y hy).1
    omega
  have hItemPres : ∀ id x, itemAt q id = some x → itemAt next id = some x := by
    intro id x hat
    obtain ⟨hmem, hid⟩ := (itemAt_eq_some_iff q wf.distinct id x).mp hat
    apply (itemAt_eq_some_iff next hDistinct id x).mpr
    exact ⟨hPerm.mem_iff.mpr (List.mem_append_left _ hmem), hid⟩
  have hEntryPres : ∀ entry ∈ q.queues, ∃ entry' ∈ next.queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x) := by
    intro entry he
    by_cases hk : entry.1 = key
    · have hGet : get q.queues key = some entry.2 :=
        (get_eq_some_iff_mem q.queues wf.queueKeys key entry.2).mpr (by rwa [← hk])
      have hEq : entry.2 = before ++ mid := by simpa [items, hGet] using splitOld
      refine ⟨(key, before ++ added ++ mid), ?_, hk.symm, ?_, ?_⟩
      · change (key, before ++ added ++ mid) ∈ put data.queues key (before ++ added ++ mid)
        exact put_mem_self _ _ _
      · intro x hx
        rw [hEq] at hx
        rcases List.mem_append.mp hx with hL | hR
        · exact List.mem_append_left _ (List.mem_append_left _ hL)
        · exact List.mem_append_right _ hR
      · intro x hx
        rw [hEq] at hx
        exact headKept' x hx
    · refine ⟨entry, ?_, rfl, fun _ h => h, fun _ h => h⟩
      change entry ∈ put data.queues key (before ++ added ++ mid)
      rw [hDq]
      exact put_mem_ne q.queues key _ entry he hk
  have hAddZero : ∀ owner, added.countP (sourceCallbackFor owner) = 0 := by
    intro owner
    rw [hCountAdd owner]
    apply List.countP_eq_zero.mpr
    intro b hb
    cases b with
    | command _ => simp
    | callback cb =>
      cases cb with
      | sourceComplete o =>
        simp only [beq_iff_eq]
        intro eq
        exact noSrc (.callback (.sourceComplete o)) hb o rfl
      | _ => simp
  have hWf : next.WellFormedWith pending surplus := by
    refine ⟨hDistinct, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx c hb
      change (get data.contexts x.context).isSome = true
      rw [hDc]
      rcases List.mem_append.mp (hPerm.mem_iff.mp hx) with hOld | hNew
      · exact wf.contexts x hOld c hb
      · obtain ⟨_, _, _, hCtx, hIn⟩ := hMemAdd x hNew
        rw [hCtx]
        exact ctxValid x.body hIn c hb
    · intro name ch hg id hid
      change get data.channels name = some ch at hg
      rw [hDch] at hg
      obtain ⟨x, hat, hp⟩ := wf.waiters name ch hg id hid
      exact ⟨x, hItemPres id x hat, hp⟩
    · intro job hj hbg
      change job ∈ data.jobs at hj
      rw [hDj] at hj
      obtain ⟨x, hat, hp⟩ := wf.foreground job hj hbg
      exact ⟨x, hItemPres _ x hat, hp⟩
    · intro owner
      change (get data.sourceDepth owner).getD 0 = next.openSources owner + surplus owner
      rw [hDsd, wf.sourceDepth]
      unfold QueueData.openSources
      change q.jobs.countP (sourceJobFor owner) + q.allItems.countP (sourceCallbackFor owner) + surplus owner =
        data.jobs.countP (sourceJobFor owner) + next.allItems.countP (sourceCallbackFor owner) + surplus owner
      rw [hDj, perm_countP _ hPerm, List.countP_append, hAddZero owner, Nat.add_zero]
    · intro w hw
      change w ∈ data.eventWaiters at hw
      rw [hDev] at hw
      obtain ⟨x, hat, hp⟩ := wf.events w hw
      exact ⟨x, hItemPres _ x hat, hp⟩
    · change ((put data.queues key (before ++ added ++ mid)).map Prod.fst).Nodup
      rw [hDq]
      exact put_keys_nodup q.queues key _ wf.queueKeys
    · change (data.channels.map Prod.fst).Nodup
      rw [hDch]
      exact wf.channelKeys
    · intro x hx
      change x.id < data.nextId
      rw [hDnext]
      rcases List.mem_append.mp (hPerm.mem_iff.mp hx) with hOld | hNew
      · exact Nat.lt_of_lt_of_le (wf.idBound x hOld) (Nat.le_add_right _ _)
      · exact (hMemAdd x hNew).2.1
    · change (data.jobs.map Job.id).Nodup
      rw [hDj]
      exact wf.jobIds
    · intro job hj
      change job ∈ data.jobs at hj
      change job.id < data.nextId
      rw [hDj] at hj
      rw [hDnext]
      exact Nat.lt_of_lt_of_le (wf.jobBound job hj) (Nat.le_add_right _ _)
    · intro job hj hbg
      change job ∈ data.jobs at hj
      change (get data.contexts job.prepared.parent.context).isSome = true
      rw [hDj] at hj
      rw [hDc]
      exact wf.jobContexts job hj hbg
    · intro entry he x hx
      change entry ∈ put data.queues key (before ++ added ++ mid) at he
      rw [hDq] at he
      rcases put_mem_nodup q.queues wf.queueKeys key _ entry he with rfl | ⟨hOldE, _⟩
      · rcases tailKept' x hx with hOldT | hNew
        · cases hG : get q.queues key with
          | none =>
            have hEmpty : before ++ mid = [] := by simpa [items, hG] using splitOld.symm
            simp [hEmpty] at hOldT
          | some oldList =>
            have hEq : oldList = before ++ mid := by simpa [items, hG] using splitOld
            have hMemQ := (get_eq_some_iff_mem q.queues wf.queueKeys key oldList).mp hG
            exact wf.tailFresh (key, oldList) hMemQ x (by simpa [hEq] using hOldT)
        · exact (hMemAdd x hNew).2.2.1
      · exact wf.tailFresh entry hOldE x hx
    · intro x hx hnf
      rcases List.mem_append.mp (hPerm.mem_iff.mp hx) with hOld | hNew
      · exact wf.nonFreshCommand x hOld hnf
      · exact (hnf (hMemAdd x hNew).2.2.1).elim
    · change next.waitRefs.Nodup
      have : next.waitRefs = q.waitRefs := by
        simp [QueueData.waitRefs, next, setItems, hDch, hDj, hDev]
      rw [this]
      exact wf.uniqueWaits
    · intro job hj batch hwork
      change job ∈ data.jobs at hj
      rw [hDj] at hj
      obtain ⟨hbg, entry, he, ⟨x1, hx1, hid1⟩, ⟨x2, hx2, hid2⟩⟩ := wf.sourceJobs job hj batch hwork
      obtain ⟨entry', he', _, hSub, _⟩ := hEntryPres entry he
      exact ⟨hbg, entry', he', ⟨x1, hSub x1 hx1, hid1⟩, ⟨x2, hSub x2 hx2, hid2⟩⟩
    · intro pid hp
      obtain ⟨entry, he, x, hHead, hid, hCmd⟩ := wf.pendingHead pid hp
      obtain ⟨entry', he', _, _, hHeadPres⟩ := hEntryPres entry he
      exact ⟨entry', he', x, hHeadPres x hHead, hid, hCmd⟩
  exact ⟨hWf, hDcfg, hItemPres, hEntryPres⟩

theorem append_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (key : Option Nat) (ctx : Nat) (bodies : List Body)
    (ctxValid : ∀ b ∈ bodies, ∀ cmd, b = .command cmd → (get q.contexts ctx).isSome = true)
    (noSrc : ∀ b ∈ bodies, ∀ owner, b ≠ .callback (.sourceComplete owner)) :
    (append q key ctx bodies).WellFormedWith pending surplus ∧
    (append q key ctx bodies).cfgFinished = q.cfgFinished ∧
    (∀ id x, itemAt q id = some x → itemAt (append q key ctx bodies) id = some x) ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ (append q key ctx bodies).queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) := by
  have h := addItems_wf wf key key ctx bodies (items q key) [] (by simp)
    (fun x hx => by
      cases hList : items q key with
      | nil => simp [hList] at hx
      | cons hd tl =>
        simp [hList] at hx
        subst hx
        simp)
    (fun x hx => by
      cases hList : items q key with
      | nil =>
        simp only [hList, List.append_nil, List.nil_append] at hx
        exact Or.inr (List.mem_of_mem_drop hx)
      | cons hd tl =>
        simp only [hList, List.append_nil, List.cons_append, List.drop_succ_cons, List.drop_zero] at hx
        rcases List.mem_append.mp hx with hL | hR
        · exact Or.inl (by simp [hL])
        · exact Or.inr hR)
    ctxValid noSrc
  simpa [append, items, mkItems] using h

theorem span_split_mem (list : List Item) (anchor : Nat) (has : list.any (·.id == anchor) = true) :
    ∃ a rest, (list.span (·.id != anchor)).2 = a :: rest ∧ a.id = anchor ∧
      list = (list.span (·.id != anchor)).1 ++ a :: rest := by
  have hLoop : ∀ (acc xs : List Item),
      List.span.loop (·.id != anchor) xs acc =
        (acc.reverse ++ (xs.span (·.id != anchor)).1, (xs.span (·.id != anchor)).2) := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [List.span, List.span.loop]
    | cons y ys ihy =>
      by_cases hy : (y.id != anchor) = true
      · simp only [List.span, List.span.loop, hy]
        rw [ihy (y :: acc), ihy [y]]
        simp [List.append_assoc]
      · simp [List.span, List.span.loop, hy]
  induction list with
  | nil => simp at has
  | cons hd tl ih =>
    by_cases hEq : hd.id = anchor
    · refine ⟨hd, tl, ?_, hEq, ?_⟩ <;> simp [List.span, List.span.loop, hEq]
    · have hB : (hd.id != anchor) = true := by simp [hEq]
      have hTl : tl.any (·.id == anchor) = true := by
        simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at has
        exact has.resolve_left hEq
      obtain ⟨a, rest, hAft, hAid, hSplit⟩ := ih hTl
      have hSpan : (hd :: tl).span (·.id != anchor) =
          (hd :: (tl.span (·.id != anchor)).1, (tl.span (·.id != anchor)).2) := by
        change List.span.loop (·.id != anchor) (hd :: tl) [] = _
        simp only [List.span.loop, hB]
        rw [hLoop [hd] tl]
        rfl
      refine ⟨a, rest, ?_, hAid, ?_⟩
      · rw [hSpan]
        exact hAft
      · rw [hSpan]
        exact congrArg (hd :: ·) hSplit

theorem insertAfter_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (anchor : Nat) (client : Option Nat) (ctx : Nat) (bodies : List Body)
    (ctxValid : ∀ b ∈ bodies, ∀ cmd, b = .command cmd → (get q.contexts ctx).isSome = true)
    (noSrc : ∀ b ∈ bodies, ∀ owner, b ≠ .callback (.sourceComplete owner)) :
    let res := insertAfter q anchor client ctx bodies
    res.1.WellFormedWith pending surplus ∧ res.1.cfgFinished = q.cfgFinished ∧
    (∀ id x, itemAt q id = some x → itemAt res.1 id = some x) ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ res.1.queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) ∧
    (∀ entry ∈ q.queues, (∃ x ∈ entry.2, x.id = anchor) →
      ∃ entry' ∈ res.1.queues, entry'.1 = entry.1 ∧
        (∀ x ∈ entry.2, x ∈ entry'.2) ∧
        (∃ y ∈ entry'.2, y.id = res.2)) := by
  unfold insertAfter
  cases hFind : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none =>
    refine ⟨wf, rfl, fun _ _ h => h, fun e he => ⟨e, he, rfl, fun _ h => h, fun _ h => h⟩, ?_⟩
    intro entry he ⟨x, hx, hid⟩
    exfalso
    have hAny : entry.2.any (·.id == anchor) = true := List.any_eq_true.mpr ⟨x, hx, by simp [hid]⟩
    have := List.find?_eq_none.mp hFind entry he
    simp [hAny] at this
  | some found =>
    obtain ⟨key, list⟩ := found
    have hMemQ : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hFind
    have hHas : list.any (·.id == anchor) = true := by
      simpa using List.find?_some hFind
    obtain ⟨a, rest, hAft, hAid, hSplit⟩ := span_split_mem list anchor hHas
    have hGet : items q key = list := by
      simp [items, (get_eq_some_iff_mem q.queues wf.queueKeys key list).mpr hMemQ]
    let before := (list.span (·.id != anchor)).1
    have hSplitItems : items q key = (before ++ [a]) ++ rest := by
      rw [hGet, hSplit]; simp [before]
    have hForm : before ++ (list.span (·.id != anchor)).2.take 1 ++ (mkItems q client ctx bodies).2 ++
        (list.span (·.id != anchor)).2.drop 1 =
        (before ++ [a]) ++ (mkItems q client ctx bodies).2 ++ rest := by
      rw [hAft]; simp [before, List.append_assoc]
    have hCore := addItems_wf wf key client ctx bodies (before ++ [a]) rest hSplitItems
      (fun x hx => by
        cases hBef : before with
        | nil => simpa [hBef] using hx
        | cons b bs => simpa [hBef] using hx)
      (fun x hx => by
        cases hBef : before with
        | nil =>
          simp only [hBef, List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero] at hx ⊢
          rcases List.mem_append.mp hx with hAdd | hR
          · exact Or.inr hAdd
          · exact Or.inl hR
        | cons b bs =>
          simp only [hBef, List.cons_append, List.drop_succ_cons, List.drop_zero] at hx ⊢
          rcases List.mem_append.mp hx with hL | hR
          · rcases List.mem_append.mp hL with hB | hAdd
            · exact Or.inl (List.mem_append_left _ hB)
            · exact Or.inr hAdd
          · exact Or.inl (List.mem_append_right _ hR))
      ctxValid noSrc
    dsimp only
    rw [show ((list.span (·.id != anchor)).1 ++ (list.span (·.id != anchor)).2.take 1 ++
        (mkItems q client ctx bodies).2 ++ (list.span (·.id != anchor)).2.drop 1) =
        (before ++ [a]) ++ (mkItems q client ctx bodies).2 ++ rest from hForm]
    refine ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2, ?_⟩
    intro entry he ⟨x, hx, hid⟩
    have hSameE : entry = (key, list) := by
      have haIn : a ∈ q.allItems := (mem_allItems_iff q a).mpr ⟨(key, list), hMemQ, by rw [hSplit]; simp⟩
      have hxIn : x ∈ q.allItems := (mem_allItems_iff q x).mpr ⟨entry, he, hx⟩
      have hEqX : x = a := mem_allItems_unique_id q wf.distinct hxIn haIn (hid.trans hAid.symm)
      subst hEqX
      by_cases hEq : entry = (key, list)
      · exact hEq
      · exfalso
        exact flatMap_nodup_disjoint wf.queueKeys wf.distinct he hMemQ hEq hx (by rw [hSplit]; simp) rfl
    subst hSameE
    refine ⟨(key, (before ++ [a]) ++ (mkItems q client ctx bodies).2 ++ rest),
      put_mem_self _ _ _, rfl, ?_, ?_⟩
    · intro z hz
      rw [hSplit] at hz
      rcases List.mem_append.mp hz with hB | hAR
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hB))
      · rcases List.mem_cons.mp hAR with rfl | hR
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))
        · exact List.mem_append_right _ hR
    · cases hLast : (mkItems q client ctx bodies).2.getLast? with
      | none =>
        exact ⟨a, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))), hAid⟩
      | some lastItem =>
        have hLastMem : lastItem ∈ (mkItems q client ctx bodies).2 := by
          have go : ∀ (xs : List Item), xs.getLast? = some lastItem → lastItem ∈ xs := by
            intro xs
            induction xs with
            | nil => intro h; simp at h
            | cons z zs ihz =>
              cases zs with
              | nil => intro h; simp at h; subst h; simp
              | cons z2 zs2 =>
                intro h
                simp only [List.getLast?_cons_cons] at h
                exact List.mem_cons_of_mem _ (ihz h)
          exact go _ hLast
        exact ⟨lastItem, List.mem_append_left _ (List.mem_append_right _ hLastMem), rfl⟩

theorem continueItems_one_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (id : Nat) (notRef : id ∉ q.waitRefs)
    (headIfPresent : ∀ x, itemAt q id = some x →
      ∃ entry ∈ q.queues, entry.2.head? = some x ∧ (∃ cmd, x.body = .command cmd)) :
    (changePhase q id .continued).WellFormedWith pending surplus ∧
    (changePhase q id .continued).cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ (changePhase q id .continued).queues,
      entry'.1 = entry.1 ∧ entry'.2.map Item.id = entry.2.map Item.id) := by
  let next := changePhase q id .continued
  have hMapAll : next.allItems = q.allItems.map (fun item => if item.id == id then { item with phase := .continued } else item) := by
    simp [next, changePhase, QueueData.allItems, List.flatMap_map, List.map_flatMap]
  have hIds : next.allItems.map Item.id = q.allItems.map Item.id := by
    rw [hMapAll, List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp_apply]
    split <;> rfl
  have hDistinct : (next.allItems.map Item.id).Nodup := hIds ▸ wf.distinct
  have hItemNe : ∀ other, other ≠ id → itemAt next other = itemAt q other := by
    intro other hne
    rw [show itemAt next other = (itemAt q other).map (fun item => if item.id == id then { item with phase := .continued } else item) from by
      rw [show itemAt next other = next.allItems.find? (·.id == other) from by simp [itemAt, QueueData.allItems]]
      rw [show itemAt q other = q.allItems.find? (·.id == other) from by simp [itemAt, QueueData.allItems]]
      rw [hMapAll, List.find?_map]
      congr 2
      funext item
      simp only [Function.comp_apply]
      split <;> rfl]
    cases hAt : itemAt q other with
    | none => rfl
    | some x =>
      have hxid : x.id = other := (itemAt_eq_some_iff q wf.distinct other x).mp hAt |>.2
      simp [hxid, hne]
  have hCountSrc : ∀ owner, next.allItems.countP (sourceCallbackFor owner) = q.allItems.countP (sourceCallbackFor owner) := by
    intro owner
    rw [hMapAll, List.countP_map]
    apply List.countP_congr
    intro x _
    simp only [Function.comp_apply]
    split <;> rfl
  have hRefNe : ∀ r ∈ q.waitRefs, r ≠ id := fun r hr eq => notRef (eq ▸ hr)
  have hEntryMap : ∀ entry ∈ q.queues, ∃ entry' ∈ next.queues,
      entry'.1 = entry.1 ∧ entry'.2.map Item.id = entry.2.map Item.id := by
    intro entry he
    refine ⟨(entry.1, entry.2.map fun item => if item.id == id then { item with phase := .continued } else item),
      List.mem_map.mpr ⟨entry, he, rfl⟩, rfl, ?_⟩
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp_apply]
    split <;> rfl
  refine ⟨?_, rfl, hEntryMap⟩
  refine ⟨hDistinct, ?_, ?_, ?_, ?_, ?_, ?_, wf.channelKeys, ?_, wf.jobIds, wf.jobBound,
    wf.jobContexts, ?_, ?_, wf.uniqueWaits, ?_, ?_⟩
  · intro x hx c hb
    rw [hMapAll] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hEq : y.id = id
    · simp only [hEq, beq_self_eq_true, ↓reduceIte] at hb ⊢
      exact wf.contexts y hy c hb
    · simp only [hEq, beq_iff_eq, ↓reduceIte] at hb ⊢
      exact wf.contexts y hy c hb
  · intro name ch hg r hr
    have hrRef : r ∈ q.waitRefs := by
      unfold QueueData.waitRefs
      have hch := (get_eq_some_iff_mem q.channels wf.channelKeys name ch).mp hg
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨(name, ch), hch, hr⟩))
    rw [hItemNe r (hRefNe r hrRef)]
    exact wf.waiters name ch hg r hr
  · intro job hj hbg
    have hrRef : job.prepared.parent.id ∈ q.waitRefs := by
      unfold QueueData.waitRefs
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨job, List.mem_filter.mpr ⟨hj, by simp [hbg]⟩, rfl⟩))
    rw [hItemNe _ (hRefNe _ hrRef)]
    exact wf.foreground job hj hbg
  · intro owner
    change (get q.sourceDepth owner).getD 0 = next.openSources owner + surplus owner
    rw [wf.sourceDepth]
    unfold QueueData.openSources
    rw [hCountSrc owner]
    rfl
  · intro w hw
    have hrRef : w.item ∈ q.waitRefs := by
      unfold QueueData.waitRefs
      exact List.mem_append_right _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
    rw [hItemNe _ (hRefNe _ hrRef)]
    exact wf.events w hw
  · simp only [changePhase, List.map_map]
    have hComp : (Prod.fst ∘ fun entry : Option Nat × List Item =>
        (entry.1, entry.2.map fun item => if item.id == id then { item with phase := .continued } else item)) = Prod.fst := by
      funext ⟨_, _⟩; rfl
    rw [hComp]
    exact wf.queueKeys
  · intro x hx
    rw [hMapAll] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split
    · exact wf.idBound y hy
    · exact wf.idBound y hy
  · intro entry he x hx
    obtain ⟨oldE, hOldE, rfl⟩ := List.mem_map.mp he
    rw [← List.map_drop] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hEq : y.id = id
    · exfalso
      have hyMem : y ∈ q.allItems := (mem_allItems_iff q y).mpr ⟨oldE, hOldE, List.mem_of_mem_drop hy⟩
      have hAtY : itemAt q id = some y := (itemAt_eq_some_iff q wf.distinct id y).mpr ⟨hyMem, hEq⟩
      obtain ⟨eHead, heHead, hHead, _⟩ := headIfPresent y hAtY
      cases hList : oldE.2 with
      | nil => simp [hList] at hy
      | cons hd tl =>
        have hYtl : y ∈ tl := by simpa [hList] using hy
        have hSameE : eHead = oldE := by
          cases hEL : eHead.2 with
          | nil => simp [hEL] at hHead
          | cons eh etl =>
            simp only [hEL, List.head?_cons, Option.some.injEq] at hHead
            subst hHead
            by_cases hne : eHead = oldE
            · exact hne
            · exfalso
              exact flatMap_nodup_disjoint wf.queueKeys wf.distinct heHead hOldE hne (x := eh) (y := eh)
                (by simp [hEL]) (by simp [hList, hYtl]) rfl
        subst hSameE
        rw [hList] at hHead
        simp only [List.head?_cons, Option.some.injEq] at hHead
        subst hHead
        have hNd := flatMap_nodup_mem wf.distinct hOldE
        rw [hList, List.map_cons] at hNd
        exact (List.nodup_cons.mp hNd).1 (List.mem_map_of_mem hYtl)
    · simp only [hEq, beq_iff_eq, ↓reduceIte]
      exact wf.tailFresh oldE hOldE y hy
  · intro x hx hnf
    rw [hMapAll] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hEq : y.id = id
    · simp only [hEq, beq_iff_eq, ↓reduceIte]
      have hAtY : itemAt q id = some y := (itemAt_eq_some_iff q wf.distinct id y).mpr ⟨hy, hEq⟩
      obtain ⟨_, _, _, hCmd⟩ := headIfPresent y hAtY
      exact hCmd
    · simp only [hEq, beq_iff_eq, ↓reduceIte] at hnf ⊢
      exact wf.nonFreshCommand y hy hnf
  · intro job hj batch hw
    obtain ⟨hbg, entry, he, ⟨x1, hx1, hid1⟩, ⟨x2, hx2, hid2⟩⟩ := wf.sourceJobs job hj batch hw
    obtain ⟨entry', he', _, hIdsE⟩ := hEntryMap entry he
    have hm1 : job.prepared.parent.id ∈ entry'.2.map Item.id := by
      rw [hIdsE]; exact List.mem_map.mpr ⟨x1, hx1, hid1⟩
    have hm2 : batch.tail ∈ entry'.2.map Item.id := by
      rw [hIdsE]; exact List.mem_map.mpr ⟨x2, hx2, hid2⟩
    obtain ⟨y1, hy1, hyid1⟩ := List.mem_map.mp hm1
    obtain ⟨y2, hy2, hyid2⟩ := List.mem_map.mp hm2
    exact ⟨hbg, entry', he', ⟨y1, hy1, hyid1⟩, ⟨y2, hy2, hyid2⟩⟩
  · intro pid hp
    obtain ⟨entry, he, x, hHead, hid, hCmd⟩ := wf.pendingHead pid hp
    refine ⟨(entry.1, entry.2.map fun item => if item.id == id then { item with phase := .continued } else item),
      List.mem_map.mpr ⟨entry, he, rfl⟩,
      if x.id == id then { x with phase := .continued } else x, ?_, ?_, ?_⟩
    · cases hL : entry.2 with
      | nil => simp [hL] at hHead
      | cons hd tl =>
        simp only [hL, List.head?_cons, Option.some.injEq] at hHead
        subst hHead
        simp
    · split <;> exact hid
    · split <;> exact hCmd

theorem continueItems_wf {pending : Option Nat} {q : QueueData} (wf : q.WellFormedWith pending surplus)
    (ids : List Nat) (notRef : ∀ id ∈ ids, id ∉ q.waitRefs)
    (heads : ∀ id ∈ ids, ∀ x, itemAt q id = some x →
      ∃ entry ∈ q.queues, entry.2.head? = some x ∧ (∃ cmd, x.body = .command cmd)) :
    (continueItems q ids).WellFormedWith pending surplus ∧
    (continueItems q ids).cfgFinished = q.cfgFinished := by
  have fold (d : QueueData) (xs : List Nat) (dwf : d.WellFormedWith pending surplus)
      (hNot : ∀ id ∈ xs, id ∉ d.waitRefs)
      (hHeads : ∀ id ∈ xs, ∀ x, itemAt d id = some x →
        ∃ entry ∈ d.queues, entry.2.head? = some x ∧ (∃ cmd, x.body = .command cmd)) :
      (xs.foldl (fun acc id => changePhase acc id .continued) d).WellFormedWith pending surplus ∧
      (xs.foldl (fun acc id => changePhase acc id .continued) d).cfgFinished = d.cfgFinished := by
    induction xs generalizing d with
    | nil => exact ⟨dwf, rfl⟩
    | cons id rest ih =>
      obtain ⟨hStep, hCfg, _⟩ := continueItems_one_wf dwf id (hNot id (List.mem_cons_self ..))
        (hHeads id (List.mem_cons_self ..))
      have hRestNot : ∀ r ∈ rest, r ∉ (changePhase d id .continued).waitRefs :=
        fun r hr => hNot r (List.mem_cons_of_mem _ hr)
      have hRestHeads : ∀ r ∈ rest, ∀ x, itemAt (changePhase d id .continued) r = some x →
          ∃ entry ∈ (changePhase d id .continued).queues,
            entry.2.head? = some x ∧ (∃ cmd, x.body = .command cmd) := by
        intro r hr x hat
        have hMapAll : (changePhase d id .continued).allItems =
            d.allItems.map (fun item => if item.id == id then { item with phase := .continued } else item) := by
          simp [changePhase, QueueData.allItems, List.flatMap_map, List.map_flatMap]
        obtain ⟨hMemX, hXid⟩ := (itemAt_eq_some_iff _ hStep.distinct r x).mp hat
        rw [hMapAll] at hMemX
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hMemX
        have hYid : y.id = r := by
          by_cases hEq : y.id = id
          · simpa [hEq] using hXid
          · simpa [hEq] using hXid
        have hAtY : itemAt d r = some y := (itemAt_eq_some_iff d dwf.distinct r y).mpr ⟨hy, hYid⟩
        obtain ⟨entry, he, hHead, hCmd⟩ := hHeads r (List.mem_cons_of_mem _ hr) y hAtY
        refine ⟨(entry.1, entry.2.map fun item => if item.id == id then { item with phase := .continued } else item),
          List.mem_map.mpr ⟨entry, he, rfl⟩, ?_, ?_⟩
        · cases hL : entry.2 with
          | nil => simp [hL] at hHead
          | cons hd tl =>
            simp only [hL, List.head?_cons, Option.some.injEq] at hHead
            subst hHead
            simp
        · split <;> exact hCmd
      obtain ⟨hDone, hDoneCfg⟩ := ih (changePhase d id .continued) hStep hRestNot hRestHeads
      exact ⟨hDone, hDoneCfg.trans hCfg⟩
  obtain ⟨hWf, hCfg⟩ := fold q ids wf notRef heads
  exact ⟨hWf.of_structSame ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩, hCfg⟩

theorem changePhase_waiting_wf {q : QueueData} {pid : Nat}
    (wf : q.WellFormedWith (some pid) surplus) :
    (changePhase q pid .waiting).WellFormed surplus ∧
    (changePhase q pid .waiting).cfgFinished = q.cfgFinished := by
  let next := changePhase q pid .waiting
  have hMapAll : next.allItems = q.allItems.map (fun item => if item.id == pid then { item with phase := .waiting } else item) := by
    simp [next, changePhase, QueueData.allItems, List.flatMap_map, List.map_flatMap]
  have hIds : next.allItems.map Item.id = q.allItems.map Item.id := by
    rw [hMapAll, List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp_apply]
    split <;> rfl
  have hDistinct : (next.allItems.map Item.id).Nodup := hIds ▸ wf.distinct
  have hAt : ∀ id, itemAt next id = (itemAt q id).map (fun item => if item.id == pid then { item with phase := .waiting } else item) := by
    intro id
    rw [show itemAt next id = next.allItems.find? (·.id == id) from by simp [itemAt, QueueData.allItems]]
    rw [show itemAt q id = q.allItems.find? (·.id == id) from by simp [itemAt, QueueData.allItems]]
    rw [hMapAll, List.find?_map]
    congr 2
    funext item
    simp only [Function.comp_apply]
    split <;> rfl
  have hWait : ∀ id x, itemAt q id = some x → PendingWait (some pid) x →
      ∃ y, itemAt next id = some y ∧ y.phase = .waiting := by
    intro id x hat hp
    refine ⟨if x.id == pid then { x with phase := .waiting } else x, by rw [hAt, hat]; rfl, ?_⟩
    rcases hp with hW | hP
    · by_cases hEq : x.id = pid <;> simp [hEq, hW]
    · have hEq : x.id = pid := Option.some.inj hP.symm
      simp [hEq]
  have hCountSrc : ∀ owner, next.allItems.countP (sourceCallbackFor owner) = q.allItems.countP (sourceCallbackFor owner) := by
    intro owner
    rw [hMapAll, List.countP_map]
    apply List.countP_congr
    intro x _
    simp only [Function.comp_apply]
    split <;> rfl
  obtain ⟨eHead, heHead, xHead, hHead, hHeadId, hHeadCmd⟩ := wf.pendingHead pid rfl
  refine ⟨?_, rfl⟩
  refine ⟨hDistinct, ?_, ?_, ?_, ?_, ?_, ?_, wf.channelKeys, ?_, wf.jobIds, wf.jobBound,
    wf.jobContexts, ?_, ?_, wf.uniqueWaits, ?_⟩
  · intro x hx c hb
    rw [hMapAll] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hEq : y.id = pid
    · simp only [hEq, beq_self_eq_true, ↓reduceIte] at hb ⊢
      exact wf.contexts y hy c hb
    · simp only [hEq, beq_iff_eq, ↓reduceIte] at hb ⊢
      exact wf.contexts y hy c hb
  · intro name ch hg id hid
    obtain ⟨x, hat, hp⟩ := wf.waiters name ch hg id hid
    exact hWait id x hat hp
  · intro job hj hbg
    obtain ⟨x, hat, hp⟩ := wf.foreground job hj hbg
    exact hWait _ x hat hp
  · intro owner
    change (get q.sourceDepth owner).getD 0 = next.openSources owner + surplus owner
    rw [wf.sourceDepth]
    unfold QueueData.openSources
    rw [hCountSrc owner]
    rfl
  · intro w hw
    obtain ⟨x, hat, hp⟩ := wf.events w hw
    exact hWait _ x hat hp
  · simp only [changePhase, List.map_map]
    have hComp : (Prod.fst ∘ fun entry : Option Nat × List Item =>
        (entry.1, entry.2.map fun item => if item.id == pid then { item with phase := .waiting } else item)) = Prod.fst := by
      funext ⟨_, _⟩; rfl
    rw [hComp]
    exact wf.queueKeys
  · intro x hx
    rw [hMapAll] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    split <;> exact wf.idBound y hy
  · intro entry he x hx
    obtain ⟨oldE, hOldE, rfl⟩ := List.mem_map.mp he
    rw [← List.map_drop] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hEq : y.id = pid
    · exfalso
      have hyMem : y ∈ q.allItems := (mem_allItems_iff q y).mpr ⟨oldE, hOldE, List.mem_of_mem_drop hy⟩
      have hxHeadMem : xHead ∈ q.allItems := by
        cases hEL : eHead.2 with
        | nil => simp [hEL] at hHead
        | cons eh etl =>
          simp only [hEL, List.head?_cons, Option.some.injEq] at hHead
          exact (mem_allItems_iff q xHead).mpr ⟨eHead, heHead, by simp [hEL, hHead]⟩
      have hSameX : y = xHead := mem_allItems_unique_id q wf.distinct hyMem hxHeadMem (hEq.trans hHeadId.symm)
      subst hSameX
      cases hList : oldE.2 with
      | nil => simp [hList] at hy
      | cons hd tl =>
        have hYtl : y ∈ tl := by simpa [hList] using hy
        have hSameE : eHead = oldE := by
          cases hEL : eHead.2 with
          | nil => simp [hEL] at hHead
          | cons eh etl =>
            simp only [hEL, List.head?_cons, Option.some.injEq] at hHead
            subst hHead
            by_cases hne : eHead = oldE
            · exact hne
            · exfalso
              exact flatMap_nodup_disjoint wf.queueKeys wf.distinct heHead hOldE hne (x := eh) (y := eh)
                (by simp [hEL]) (by simp [hList, hYtl]) rfl
        subst hSameE
        rw [hList] at hHead
        simp only [List.head?_cons, Option.some.injEq] at hHead
        subst hHead
        have hNd := flatMap_nodup_mem wf.distinct hOldE
        rw [hList, List.map_cons] at hNd
        exact (List.nodup_cons.mp hNd).1 (List.mem_map_of_mem hYtl)
    · simp only [hEq, beq_iff_eq, ↓reduceIte]
      exact wf.tailFresh oldE hOldE y hy
  · intro x hx hnf
    rw [hMapAll] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    by_cases hEq : y.id = pid
    · simp only [hEq, beq_iff_eq, ↓reduceIte]
      have hxHeadMem : xHead ∈ q.allItems := by
        cases hEL : eHead.2 with
        | nil => simp [hEL] at hHead
        | cons eh etl =>
          simp only [hEL, List.head?_cons, Option.some.injEq] at hHead
          exact (mem_allItems_iff q xHead).mpr ⟨eHead, heHead, by simp [hEL, hHead]⟩
      have hSameX : y = xHead := mem_allItems_unique_id q wf.distinct hy hxHeadMem (hEq.trans hHeadId.symm)
      subst hSameX
      exact hHeadCmd
    · simp only [hEq, beq_iff_eq, ↓reduceIte] at hnf ⊢
      exact wf.nonFreshCommand y hy hnf
  · intro job hj batch hw
    obtain ⟨hbg, entry, he, ⟨x1, hx1, hid1⟩, ⟨x2, hx2, hid2⟩⟩ := wf.sourceJobs job hj batch hw
    refine ⟨hbg, (entry.1, entry.2.map fun item => if item.id == pid then { item with phase := .waiting } else item),
      List.mem_map.mpr ⟨entry, he, rfl⟩,
      ⟨if x1.id == pid then { x1 with phase := .waiting } else x1, List.mem_map.mpr ⟨x1, hx1, rfl⟩, by split <;> exact hid1⟩,
      ⟨if x2.id == pid then { x2 with phase := .waiting } else x2, List.mem_map.mpr ⟨x2, hx2, rfl⟩, by split <;> exact hid2⟩⟩

theorem dropHead_wf {q : QueueData} (wf : q.WellFormed surplus) (key : Option Nat)
    (item : Item) (tail tail' : List Item)
    (atHead : items q key = item :: tail) (notWaiting : item.phase ≠ .waiting)
    (sub : tail'.Sublist tail)
    (depthEq : ∀ owner, (get q.sourceDepth owner).getD 0 =
      q.jobs.countP (sourceJobFor owner) +
      ((setItems q key tail').allItems).countP (sourceCallbackFor owner) + surplus owner) :
    (setItems q key tail').WellFormed surplus := by
  let next := setItems q key tail'
  have hGet : get q.queues key = some (item :: tail) := by
    unfold items at atHead
    cases h : get q.queues key <;> simp_all
  have hMemKey : (key, item :: tail) ∈ q.queues :=
    (get_eq_some_iff_mem q.queues wf.queueKeys key (item :: tail)).mp hGet
  obtain ⟨segPre, segPost, hOldAll, hNewAll⟩ := put_flatMap_segment q.queues key tail'
  have hOldItems : q.allItems = segPre ++ (item :: tail) ++ segPost := by
    unfold QueueData.allItems
    rw [hOldAll, hGet]
    rfl
  have hNewItems : next.allItems = segPre ++ tail' ++ segPost := hNewAll
  have hSubAll : next.allItems.Sublist q.allItems := by
    rw [hNewItems, hOldItems]
    exact ((sub.cons item).append_left segPre).append_right segPost
  have hDistinct : (next.allItems.map Item.id).Nodup := (hSubAll.map Item.id).nodup wf.distinct
  have hWaitingNotInKey : ∀ x ∈ item :: tail, x.phase ≠ .waiting := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact notWaiting
    · have := wf.tailFresh (key, item :: tail) hMemKey x (by simpa using htl)
      simp [this]
  have hWaitRetained : ∀ id x, itemAt q id = some x → x.phase = .waiting → itemAt next id = some x := by
    intro id x hat hW
    obtain ⟨hMem, hid⟩ := (itemAt_eq_some_iff q wf.distinct id x).mp hat
    apply (itemAt_eq_some_iff next hDistinct id x).mpr
    refine ⟨?_, hid⟩
    rw [hOldItems] at hMem
    rw [hNewItems]
    rcases List.mem_append.mp hMem with hL | hR
    · rcases List.mem_append.mp hL with hPre | hMid
      · exact List.mem_append_left _ (List.mem_append_left _ hPre)
      · exact (hWaitingNotInKey x hMid hW).elim
    · exact List.mem_append_right _ hR
  refine ⟨hDistinct, ?_, ?_, ?_, depthEq, ?_, put_keys_nodup q.queues key tail' wf.queueKeys,
    wf.channelKeys, ?_, wf.jobIds, wf.jobBound, wf.jobContexts, ?_, ?_, wf.uniqueWaits, ?_⟩
  · intro x hx c hb
    exact wf.contexts x (hSubAll.subset hx) c hb
  · intro name ch hg id hid
    obtain ⟨x, hat, hW⟩ := wf.waiters name ch hg id hid
    exact ⟨x, hWaitRetained id x hat hW, hW⟩
  · intro job hj hbg
    obtain ⟨x, hat, hW⟩ := wf.foreground job hj hbg
    exact ⟨x, hWaitRetained _ x hat hW, hW⟩
  · intro w hw
    obtain ⟨x, hat, hW⟩ := wf.events w hw
    exact ⟨x, hWaitRetained _ x hat hW, hW⟩
  · intro x hx
    exact wf.idBound x (hSubAll.subset hx)
  · intro entry he x hx
    rcases put_mem_nodup q.queues wf.queueKeys key tail' entry he with rfl | ⟨hOldE, _⟩
    · have hInTail : x ∈ tail := sub.subset (List.mem_of_mem_drop hx)
      exact wf.tailFresh (key, item :: tail) hMemKey x (by simpa using hInTail)
    · exact wf.tailFresh entry hOldE x hx
  · intro x hx hnf
    exact wf.nonFreshCommand x (hSubAll.subset hx) hnf
  · intro job hj batch hwork
    obtain ⟨hbg, entry, he, ⟨x1, hx1, hid1⟩, ⟨x2, hx2, hid2⟩⟩ := wf.sourceJobs job hj batch hwork
    have hNeKey : entry.1 ≠ key := by
      intro hEq
      have h1 := (get_eq_some_iff_mem q.queues wf.queueKeys entry.1 entry.2).mpr he
      rw [hEq, hGet] at h1
      have hListEq : entry.2 = item :: tail := Option.some.inj h1.symm
      obtain ⟨xWait, hAtWait, hPhaseW⟩ := wf.foreground job hj hbg
      have hx1Mem : x1 ∈ q.allItems := (mem_allItems_iff q x1).mpr ⟨entry, he, hx1⟩
      obtain ⟨hxWaitMem, hxWaitId⟩ := (itemAt_eq_some_iff q wf.distinct _ xWait).mp hAtWait
      have hSameX : x1 = xWait := mem_allItems_unique_id q wf.distinct hx1Mem hxWaitMem (hid1.trans hxWaitId.symm)
      subst hSameX
      rw [hListEq] at hx1
      exact hWaitingNotInKey x1 hx1 hPhaseW
    exact ⟨hbg, entry, put_mem_ne q.queues key tail' entry he hNeKey, ⟨x1, hx1, hid1⟩, ⟨x2, hx2, hid2⟩⟩

theorem dropHead_nonSource_wf {q : QueueData} (wf : q.WellFormed surplus) (key : Option Nat)
    (item : Item) (tail tail' : List Item)
    (atHead : items q key = item :: tail) (notWaiting : item.phase ≠ .waiting)
    (notSrc : ∀ owner, item.body ≠ .callback (.sourceComplete owner))
    (sub : tail'.Sublist tail)
    (countEq : ∀ owner, tail'.countP (sourceCallbackFor owner) = tail.countP (sourceCallbackFor owner)) :
    (setItems q key tail').WellFormed surplus := by
  apply dropHead_wf wf key item tail tail' atHead notWaiting sub
  intro owner
  have hGet : get q.queues key = some (item :: tail) := by
    unfold items at atHead
    cases h : get q.queues key <;> simp_all
  obtain ⟨segPre, segPost, hOldAll, hNewAll⟩ := put_flatMap_segment q.queues key tail'
  have hOldItems : q.allItems = segPre ++ (item :: tail) ++ segPost := by
    unfold QueueData.allItems
    rw [hOldAll, hGet]
    rfl
  have hNewItems : (setItems q key tail').allItems = segPre ++ tail' ++ segPost := hNewAll
  have hItemFalse : sourceCallbackFor owner item = false := by
    cases hb : item.body with
    | command _ => simp [sourceCallbackFor, hb]
    | callback cb =>
      cases cb with
      | sourceComplete o =>
        exfalso
        exact notSrc o hb
      | _ => simp [sourceCallbackFor, hb]
  rw [wf.sourceDepth]
  unfold QueueData.openSources
  rw [hOldItems, hNewItems]
  simp [List.countP_append, hItemFalse, countEq owner]

theorem prune_countsSource (group : Nat) (tail : List Item) (owner : Option Nat) :
    (prune group tail).countP (sourceCallbackFor owner) = tail.countP (sourceCallbackFor owner) := by
  unfold prune
  split
  · rfl
  · rename_i nonzero
    rw [List.countP_filter]
    apply List.countP_congr
    intro x _
    have ne0 : (0 : Nat) ≠ group := fun eq => nonzero (by simp [← eq])
    cases hb : x.body <;> simp [sourceCallbackFor, Item.group, hb, ne0]

theorem prune_sublist (group : Nat) (tail : List Item) : (prune group tail).Sublist tail := by
  unfold prune
  split
  · exact List.Sublist.refl _
  · exact List.filter_sublist

theorem insertAfter_sourceComplete_wf {pending : Option Nat} {q : QueueData}
    (wf : q.WellFormedWith pending surplus)
    (anchor : Nat) (client owner : Option Nat)
    (hasAnchor : ∃ entry ∈ q.queues, ∃ x ∈ entry.2, x.id = anchor) :
    let res := insertAfter q anchor client 0 [.callback (.sourceComplete owner)]
    let next := res.1
    (next.allItems.map Item.id).Nodup ∧
    (∀ item ∈ next.allItems, ∀ cmd, item.body = .command cmd →
      (get next.contexts item.context).isSome = true) ∧
    (∀ name ch, get next.channels name = some ch →
      ∀ id ∈ ch.waiters ++ ch.lockers, ∃ item, itemAt next id = some item ∧ PendingWait pending item) ∧
    (∀ job ∈ next.jobs, job.background = false →
      ∃ item, itemAt next job.prepared.parent.id = some item ∧ PendingWait pending item) ∧
    (∀ key, next.allItems.countP (sourceCallbackFor key) =
      q.allItems.countP (sourceCallbackFor key) + (if owner == key then 1 else 0)) ∧
    (∀ waiter ∈ next.eventWaiters, ∃ item, itemAt next waiter.item = some item ∧ PendingWait pending item) ∧
    (next.queues.map Prod.fst).Nodup ∧
    (next.channels.map Prod.fst).Nodup ∧
    (∀ item ∈ next.allItems, item.id < next.nextId) ∧
    (next.jobs.map Job.id).Nodup ∧
    (∀ job ∈ next.jobs, job.id < next.nextId) ∧
    (∀ job ∈ next.jobs, job.background = false →
      (get next.contexts job.prepared.parent.context).isSome = true) ∧
    (∀ entry ∈ next.queues, ∀ item ∈ entry.2.drop 1, item.phase = .fresh) ∧
    (∀ item ∈ next.allItems, item.phase ≠ .fresh → ∃ cmd, item.body = .command cmd) ∧
    next.waitRefs.Nodup ∧
    (∀ job ∈ next.jobs, ∀ batch, job.work = .source batch →
      job.background = false ∧
      ∃ entry ∈ next.queues, (∃ item ∈ entry.2, item.id = job.prepared.parent.id) ∧
        (∃ item ∈ entry.2, item.id = batch.tail)) ∧
    (∀ pid, pending = some pid →
      ∃ entry ∈ next.queues, ∃ x, entry.2.head? = some x ∧ x.id = pid ∧ (∃ cmd, x.body = .command cmd)) ∧
    next.jobs = q.jobs ∧ next.sourceDepth = q.sourceDepth ∧ next.cfgFinished = q.cfgFinished ∧
    (∀ entry ∈ q.queues, ∃ entry' ∈ next.queues,
      entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
      (∀ x, entry.2.head? = some x → entry'.2.head? = some x)) := by
  obtain ⟨eA, heA, xA, hxA, hAid⟩ := hasAnchor
  have hAnyA : eA.2.any (·.id == anchor) = true := List.any_eq_true.mpr ⟨xA, hxA, by simp [hAid]⟩
  cases hFind : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hFind eA heA
    simp [hAnyA] at this
  | some found =>
    obtain ⟨key, list⟩ := found
    have hMemQ : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hFind
    have hHas : list.any (·.id == anchor) = true := by
      simpa using List.find?_some hFind
    obtain ⟨a, rest, hAft, _, hSplit⟩ := span_split_mem list anchor hHas
    have hGet : get q.queues key = some list :=
      (get_eq_some_iff_mem q.queues wf.queueKeys key list).mpr hMemQ
    let before := (list.span (·.id != anchor)).1
    let newItem : Item := ⟨q.nextId, .callback (.sourceComplete owner), 0, client, .fresh⟩
    let data : QueueData := { q with nextId := q.nextId + 1 }
    let next : QueueData := setItems data key ((before ++ [a]) ++ [newItem] ++ rest)
    have hRes : insertAfter q anchor client 0 [.callback (.sourceComplete owner)] = (next, q.nextId) := by
      unfold insertAfter
      rw [hFind]
      dsimp only
      rw [hAft]
      simp [next, data, newItem, mkItems, before, List.append_assoc]
    rw [hRes]
    dsimp only
    obtain ⟨segPre, segPost, hOldAll, hNewAll⟩ :=
      put_flatMap_segment q.queues key ((before ++ [a]) ++ [newItem] ++ rest)
    have hOldItems : q.allItems = segPre ++ ((before ++ [a]) ++ rest) ++ segPost := by
      unfold QueueData.allItems
      rw [hOldAll, hGet]
      simpa [before, List.append_assoc] using congrArg (fun l => segPre ++ l ++ segPost) hSplit
    have hNewItems : next.allItems = segPre ++ ((before ++ [a]) ++ [newItem] ++ rest) ++ segPost := hNewAll
    have hPerm : next.allItems.Perm (q.allItems ++ [newItem]) := by
      rw [hNewItems, hOldItems]
      have p1 : ((before ++ [a]) ++ [newItem] ++ rest).Perm (((before ++ [a]) ++ rest) ++ [newItem]) := by
        simpa [List.append_assoc] using List.Perm.append_left (before ++ [a]) (List.perm_append_comm (l₁ := [newItem]) (l₂ := rest))
      have p2 := (p1.append_left segPre).append_right segPost
      have p3 : (segPre ++ (((before ++ [a]) ++ rest) ++ [newItem]) ++ segPost).Perm
          ((segPre ++ ((before ++ [a]) ++ rest) ++ segPost) ++ [newItem]) := by
        simpa [List.append_assoc] using
          List.Perm.append_left segPre (List.Perm.append_left ((before ++ [a]) ++ rest) (List.perm_append_comm (l₁ := [newItem]) (l₂ := segPost)))
      exact p2.trans p3
    have hDistinct : (next.allItems.map Item.id).Nodup := by
      apply (hPerm.map Item.id).symm.nodup
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨wf.distinct, by simp, ?_⟩
      intro x hx y hy eq
      subst eq
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      obtain ⟨it, hit, rfl⟩ := List.mem_map.mp hx
      have := wf.idBound it hit
      simp only [newItem] at hy
      omega
    have hItemPres : ∀ id x, itemAt q id = some x → itemAt next id = some x := by
      intro id x hat
      obtain ⟨hmem, hid⟩ := (itemAt_eq_some_iff q wf.distinct id x).mp hat
      exact (itemAt_eq_some_iff next hDistinct id x).mpr
        ⟨hPerm.mem_iff.mpr (List.mem_append_left _ hmem), hid⟩
    have hEntryPres : ∀ entry ∈ q.queues, ∃ entry' ∈ next.queues,
        entry'.1 = entry.1 ∧ (∀ x ∈ entry.2, x ∈ entry'.2) ∧
        (∀ x, entry.2.head? = some x → entry'.2.head? = some x) := by
      intro entry he
      by_cases hk : entry.1 = key
      · have hGetE : get q.queues key = some entry.2 :=
          (get_eq_some_iff_mem q.queues wf.queueKeys key entry.2).mpr (by rwa [← hk])
        have hEqL : entry.2 = (before ++ [a]) ++ rest := by
          have := Option.some.inj (hGetE.symm.trans hGet)
          simpa [before, List.append_assoc] using this.trans hSplit
        refine ⟨(key, (before ++ [a]) ++ [newItem] ++ rest), put_mem_self _ _ _, hk.symm, ?_, ?_⟩
        · intro x hx
          rw [hEqL] at hx
          rcases List.mem_append.mp hx with hL | hR
          · exact List.mem_append_left _ (List.mem_append_left _ hL)
          · exact List.mem_append_right _ hR
        · intro x hx
          rw [hEqL] at hx
          cases hBef : before with
          | nil => simpa [hBef] using hx
          | cons b bs => simpa [hBef] using hx
      · exact ⟨entry, put_mem_ne q.queues key _ entry he hk, rfl, fun _ h => h, fun _ h => h⟩
    refine ⟨hDistinct, ?_, ?_, ?_, ?_, ?_, put_keys_nodup q.queues key _ wf.queueKeys,
      wf.channelKeys, ?_, wf.jobIds, ?_, wf.jobContexts, ?_, ?_, wf.uniqueWaits, ?_, ?_,
      rfl, rfl, rfl, hEntryPres⟩
    · intro x hx c hb
      rcases List.mem_append.mp (hPerm.mem_iff.mp hx) with hOld | hNew
      · exact wf.contexts x hOld c hb
      · simp [newItem] at hNew; subst hNew; simp at hb
    · intro name ch hg id hid
      obtain ⟨x, hat, hp⟩ := wf.waiters name ch hg id hid
      exact ⟨x, hItemPres id x hat, hp⟩
    · intro job hj hbg
      obtain ⟨x, hat, hp⟩ := wf.foreground job hj hbg
      exact ⟨x, hItemPres _ x hat, hp⟩
    · intro key
      rw [perm_countP _ hPerm, List.countP_append]
      simp [newItem, sourceCallbackFor]
    · intro w hw
      obtain ⟨x, hat, hp⟩ := wf.events w hw
      exact ⟨x, hItemPres _ x hat, hp⟩
    · intro x hx
      rcases List.mem_append.mp (hPerm.mem_iff.mp hx) with hOld | hNew
      · exact Nat.lt_succ_of_lt (wf.idBound x hOld)
      · simp [newItem] at hNew; subst hNew; simp [next, data, setItems]
    · intro job hj
      exact Nat.lt_succ_of_lt (wf.jobBound job hj)
    · intro entry he x hx
      rcases put_mem_nodup q.queues wf.queueKeys key _ entry he with rfl | ⟨hOldE, _⟩
      · cases hBef : before with
        | nil =>
          simp only [hBef, List.nil_append, List.cons_append, List.drop_succ_cons, List.drop_zero] at hx
          rcases List.mem_cons.mp hx with rfl | hR
          · rfl
          · exact wf.tailFresh (key, list) hMemQ x (by rw [hSplit]; simpa [before, hBef] using hR)
        | cons b bs =>
          simp only [hBef, List.cons_append, List.drop_succ_cons, List.drop_zero] at hx
          rcases List.mem_append.mp hx with hL | hR
          · rcases List.mem_append.mp hL with hB | hNew
            · exact wf.tailFresh (key, list) hMemQ x (by rw [hSplit]; simpa [before, hBef] using List.mem_append_left _ hB)
            · simp only [List.mem_singleton] at hNew; subst hNew; rfl
          · exact wf.tailFresh (key, list) hMemQ x (by rw [hSplit]; simpa [before, hBef] using List.mem_append_right _ (List.mem_cons_of_mem _ hR))
      · exact wf.tailFresh entry hOldE x hx
    · intro x hx hnf
      rcases List.mem_append.mp (hPerm.mem_iff.mp hx) with hOld | hNew
      · exact wf.nonFreshCommand x hOld hnf
      · simp only [List.mem_singleton] at hNew; subst hNew; exact (hnf rfl).elim
    · intro job hj batch hwork
      obtain ⟨hbg, entry, he, ⟨x1, hx1, hid1⟩, ⟨x2, hx2, hid2⟩⟩ := wf.sourceJobs job hj batch hwork
      obtain ⟨entry', he', _, hSub, _⟩ := hEntryPres entry he
      exact ⟨hbg, entry', he', ⟨x1, hSub x1 hx1, hid1⟩, ⟨x2, hSub x2 hx2, hid2⟩⟩
    · intro pid hp
      obtain ⟨entry, he, x, hHead, hid, hCmd⟩ := wf.pendingHead pid hp
      obtain ⟨entry', he', _, _, hHeadPres⟩ := hEntryPres entry he
      exact ⟨entry', he', x, hHeadPres x hHead, hid, hCmd⟩

end Tmuxspec.Server.Queue
