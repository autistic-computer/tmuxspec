import Tmuxspec.Server.Buffers

namespace Tmuxspec.Server.Buffers

open Tmuxspec.Parse (Bytes bytes)

theorem mergeWithin_perm (before : Buffer → Buffer → Bool) (fuel : Nat)
    (left right : List Buffer) :
    (mergeWithin before fuel left right).Perm (left ++ right) := by
  induction fuel generalizing left right with
  | zero => cases left <;> cases right <;> simp [mergeWithin]
  | succ fuel ih =>
    cases left with
    | nil => simp [mergeWithin]
    | cons a left =>
      cases right with
      | nil => simp [mergeWithin]
      | cons b right =>
        cases comparison : before a b with
        | true =>
          simpa [mergeWithin, comparison] using (ih left (b :: right)).cons a
        | false =>
          have moved : (b :: ((a :: left) ++ right)).Perm ((a :: left) ++ b :: right) :=
            List.perm_middle.symm
          simpa [mergeWithin, comparison] using ((ih (a :: left) right).cons b).trans moved

theorem mergeBuffers_perm (before : Buffer → Buffer → Bool) (left right : List Buffer) :
    (mergeBuffers before left right).Perm (left ++ right) :=
  mergeWithin_perm before _ _ _

theorem mergePass_perm (before : Buffer → Buffer → Bool) (runs : List (List Buffer)) :
    (mergePass before runs).flatten.Perm runs.flatten := by
  match runs with
  | [] => simp [mergePass]
  | [run] => simp [mergePass]
  | left :: right :: rest =>
    simpa [mergePass, List.append_assoc] using
      (mergeBuffers_perm before left right).append (mergePass_perm before rest)

theorem mergeRuns_perm (before : Buffer → Buffer → Bool) (fuel : Nat) (runs : List (List Buffer)) :
    (mergeRuns before fuel runs).Perm runs.flatten := by
  induction fuel generalizing runs with
  | zero =>
    cases runs with
    | nil => simp [mergeRuns]
    | cons run rest => cases rest <;> simp [mergeRuns]
  | succ fuel ih =>
    cases runs with
    | nil => simp [mergeRuns]
    | cons run rest =>
      cases rest with
      | nil => simp [mergeRuns]
      | cons second rest =>
        simpa only [mergeRuns] using
          (ih (mergePass before (run :: second :: rest))).trans
            (mergePass_perm before (run :: second :: rest))

theorem orderBuffers_perm (records : List Buffer) (before : Buffer → Buffer → Bool) :
    (orderBuffers records before).Perm records := by
  have singles : (records.map (fun buffer => [buffer])).flatten = records := by
    induction records with
    | nil => rfl
    | cons head tail ih => simp [ih]
  simpa only [orderBuffers, singles] using
    mergeRuns_perm before records.length (records.map (fun buffer => [buffer]))

theorem paste_walk_perm (store : Store) : (paste_walk store).Perm store.records :=
  orderBuffers_perm _ _

theorem mergeWithin_ordered (before : Buffer → Buffer → Bool)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (total : ∀ a b, before a b = false → before b a = true)
    (fuel : Nat) (left right : List Buffer) (enough : left.length + right.length ≤ fuel)
    (leftSorted : left.Pairwise (fun a b => before a b = true))
    (rightSorted : right.Pairwise (fun a b => before a b = true)) :
    (mergeWithin before fuel left right).Pairwise (fun a b => before a b = true) := by
  induction fuel generalizing left right with
  | zero =>
    cases left <;> cases right <;> simp_all [mergeWithin]
  | succ fuel ih =>
    cases left with
    | nil => simpa [mergeWithin] using rightSorted
    | cons a left =>
      cases right with
      | nil => simpa [mergeWithin] using leftSorted
      | cons b right =>
        obtain ⟨aBefore, leftSorted⟩ := List.pairwise_cons.mp leftSorted
        obtain ⟨bBefore, rightSorted⟩ := List.pairwise_cons.mp rightSorted
        cases ab : before a b with
        | true =>
          simp only [mergeWithin, ab, ite_true]
          apply List.pairwise_cons.mpr
          refine ⟨?_, ih left (b :: right) (by simp at enough ⊢; omega) leftSorted
            (List.pairwise_cons.mpr ⟨bBefore, rightSorted⟩)⟩
          intro entry member
          rcases List.mem_append.mp ((mergeWithin_perm before fuel left (b :: right)).mem_iff.mp member)
            with inLeft | inRight
          · exact aBefore entry inLeft
          · rcases List.mem_cons.mp inRight with rfl | inTail
            · exact ab
            · exact trans _ _ _ ab (bBefore entry inTail)
        | false =>
          simp only [mergeWithin, ab, Bool.false_eq_true, ite_false]
          apply List.pairwise_cons.mpr
          refine ⟨?_, ih (a :: left) right (by simp at enough ⊢; omega)
            (List.pairwise_cons.mpr ⟨aBefore, leftSorted⟩) rightSorted⟩
          intro entry member
          rcases List.mem_append.mp ((mergeWithin_perm before fuel (a :: left) right).mem_iff.mp member)
            with inLeft | inRight
          · rcases List.mem_cons.mp inLeft with rfl | inTail
            · exact total _ _ ab
            · exact trans _ _ _ (total a b ab) (aBefore entry inTail)
          · exact bBefore entry inRight

theorem mergePass_length (before : Buffer → Buffer → Bool) (runs : List (List Buffer)) :
    (mergePass before runs).length ≤ runs.length := by
  match runs with
  | [] => simp [mergePass]
  | [_] => simp [mergePass]
  | left :: right :: rest =>
    have bound := mergePass_length before rest
    simp [mergePass]
    omega

theorem mergePass_ordered (before : Buffer → Buffer → Bool)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (total : ∀ a b, before a b = false → before b a = true)
    (runs : List (List Buffer))
    (ordered : ∀ run ∈ runs, run.Pairwise (fun a b => before a b = true)) :
    ∀ run ∈ mergePass before runs, run.Pairwise (fun a b => before a b = true) := by
  match runs with
  | [] => simp [mergePass]
  | [_] => simpa [mergePass] using ordered
  | left :: right :: rest =>
    intro run member
    rcases List.mem_cons.mp member with rfl | member
    · exact mergeWithin_ordered before trans total _ _ _ (Nat.le_refl _)
        (ordered left (by simp)) (ordered right (by simp))
    · exact mergePass_ordered before trans total rest (fun row member => ordered row (by simp [member]))
        run member

theorem mergeRuns_ordered (before : Buffer → Buffer → Bool)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (total : ∀ a b, before a b = false → before b a = true)
    (fuel : Nat) (runs : List (List Buffer)) (enough : runs.length ≤ fuel + 1)
    (ordered : ∀ run ∈ runs, run.Pairwise (fun a b => before a b = true)) :
    (mergeRuns before fuel runs).Pairwise (fun a b => before a b = true) := by
  induction fuel generalizing runs with
  | zero =>
    cases runs with
    | nil => simp [mergeRuns]
    | cons run rest =>
      cases rest with
      | nil => simpa [mergeRuns] using ordered run (by simp)
      | cons next rest => simp at enough
  | succ fuel ih =>
    cases runs with
    | nil => simp [mergeRuns]
    | cons first rest =>
      cases rest with
      | nil => simpa [mergeRuns] using ordered first (by simp)
      | cons second rest =>
        simp only [mergeRuns]
        apply ih
        · have bound := mergePass_length before rest
          simp [mergePass] at enough ⊢
          omega
        · exact mergePass_ordered before trans total _ ordered

theorem orderBuffers_ordered (records : List Buffer) (before : Buffer → Buffer → Bool)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (total : ∀ a b, before a b = false → before b a = true) :
    (orderBuffers records before).Pairwise (fun a b => before a b = true) := by
  apply mergeRuns_ordered before trans total
  · simp
  · intro row member
    obtain ⟨buffer, _, rfl⟩ := List.mem_map.mp member
    simp

theorem paste_walk_newest_first (store : Store) :
    (paste_walk store).Pairwise (fun a b => b.order ≤ a.order) := by
  have ordered := orderBuffers_ordered store.records (fun a b => decide (b.order ≤ a.order))
    (fun _ _ _ ab bc => decide_eq_true (UInt32.le_trans (of_decide_eq_true bc) (of_decide_eq_true ab)))
    (fun _ _ ab => decide_eq_true (UInt32.le_of_lt (UInt32.not_le.mp (of_decide_eq_false ab))))
  simpa [paste_walk] using ordered

theorem byName_sorted (store : Store) :
    store.byName.Pairwise (fun a b => (compare a.name b.name).isLE) := by
  have ordered := orderBuffers_ordered store.records
    (fun a b => compare a.name b.name != .gt)
    (fun a b c ab bc => by
      have left : (compare a.name b.name).isLE := by cases h : compare a.name b.name <;> simp_all
      have right : (compare b.name c.name).isLE := by cases h : compare b.name c.name <;> simp_all
      have out := Std.TransCmp.isLE_trans left right
      cases h : compare a.name c.name <;> simp_all)
    (fun a b ab => by
      have gt : compare a.name b.name = .gt := by cases h : compare a.name b.name <;> simp_all
      have lt : compare b.name a.name = .lt := by
        rw [Std.OrientedCmp.eq_swap (cmp := compare) (a := b.name) (b := a.name), gt]
        rfl
      simp [lt])
  simpa [Store.byName, show ∀ o : Ordering, (o != .gt) = o.isLE from
    fun o => by cases o <;> rfl] using ordered

theorem list_by_name_sorted (store : Store) :
    (sortedBuffers store .name false).Pairwise (fun a b => (compare a.name b.name).isLE) := by
  change ({ store with records := paste_walk store } : Store).byName.Pairwise _
  exact byName_sorted _

theorem find_first_order_max {records : List Buffer} {buffer : Buffer}
    (ordered : records.Pairwise (fun a b => b.order ≤ a.order))
    (found : records.find? Buffer.isAutomatic = some buffer) :
    buffer ∈ records ∧ buffer.isAutomatic = true ∧
      ∀ entry ∈ records, entry.isAutomatic = true → entry.order ≤ buffer.order := by
  induction records with
  | nil => simp at found
  | cons head tail ih =>
    obtain ⟨before, tailSorted⟩ := List.pairwise_cons.mp ordered
    cases automatic : head.isAutomatic with
    | true =>
      simp [List.find?, automatic] at found
      subst head
      refine ⟨by simp, automatic, ?_⟩
      intro entry member _
      rcases List.mem_cons.mp member with rfl | member
      · exact UInt32.le_refl _
      · exact before entry member
    | false =>
      simp [List.find?, automatic] at found
      obtain ⟨member, kind, max⟩ := ih tailSorted found
      refine ⟨List.mem_cons_of_mem _ member, kind, ?_⟩
      intro entry inList kind
      rcases List.mem_cons.mp inList with rfl | inTail
      · simp_all
      · exact max entry inTail kind

theorem paste_get_top_greatest (store : Store) (buffer : Buffer) :
    paste_get_top store = some buffer →
      buffer ∈ store.records ∧ buffer.isAutomatic = true ∧
        ∀ entry ∈ store.records, entry.isAutomatic = true → entry.order ≤ buffer.order := by
  intro found
  obtain ⟨member, kind, max⟩ := find_first_order_max (paste_walk_newest_first store) found
  refine ⟨(paste_walk_perm store).mem_iff.mp member, kind, ?_⟩
  exact fun entry member => max entry ((paste_walk_perm store).mem_iff.mpr member)

theorem paste_get_top_none (store : Store) :
    paste_get_top store = none ↔ ∀ entry ∈ store.records, entry.isAutomatic = false := by
  simp only [paste_get_top, List.find?_eq_none, Bool.not_eq_true]
  exact ⟨fun h entry mem => h entry ((paste_walk_perm store).mem_iff.mpr mem),
    fun h entry mem => h entry ((paste_walk_perm store).mem_iff.mp mem)⟩

theorem eraseName_sublist (store : Store) (name : Bytes) :
    (eraseName store name).records.Sublist store.records :=
  List.filter_sublist

theorem eraseName_fresh (store : Store) (name : Bytes) :
    name ∉ (eraseName store name).records.map Buffer.name := by
  intro member
  obtain ⟨buffer, member, equal⟩ := List.mem_map.mp member
  have kept := (List.mem_filter.mp member).2
  simp [equal] at kept

theorem eraseName_distinct {store : Store} (distinct : store.namesDistinct) (name : Bytes) :
    (eraseName store name).namesDistinct :=
  List.Pairwise.sublist ((eraseName_sublist store name).map _) distinct

theorem eraseName_automaticCount (store : Store) (name : Bytes) :
    (eraseName store name).automaticCount ≤ store.automaticCount :=
  ((eraseName_sublist store name).filter _).length_le

theorem selectBuffer_mem {store : Store} {name : Option Bytes} {buffer : Buffer}
    (found : selectBuffer store name = some buffer) : buffer ∈ store.records := by
  cases name with
  | none =>
    exact (paste_walk_perm store).mem_iff.mp
      (List.mem_of_find?_eq_some (by simpa [selectBuffer, paste_get_top] using found))
  | some name =>
    cases empty : (Tmuxspec.Parse.Lex.cString name).isEmpty with
    | true => simp [selectBuffer, paste_get_name, empty] at found
    | false =>
      exact List.mem_of_find?_eq_some (by simpa [selectBuffer, paste_get_name, empty] using found)

theorem requireBuffer_mem {store : Store} {name : Option Bytes} {buffer : Buffer}
    {absent unknown : Bytes}
    (found : requireBuffer store name absent unknown = .ok buffer) :
    buffer ∈ store.records := by
  unfold requireBuffer at found
  cases selected : selectBuffer store name with
  | none => simp [selected] at found
  | some selectedBuffer =>
    simp [selected] at found
    exact selectBuffer_mem (found ▸ selected)

theorem paste_free_count {store : Store} {buffer : Buffer}
    (distinct : store.namesDistinct) (member : buffer ∈ store.records) :
    (paste_free store buffer).store.automaticCount + (if buffer.isAutomatic then 1 else 0) =
      store.automaticCount := by
  rcases store with ⟨records, nextIndex, nextOrder⟩
  change (records.map Buffer.name).Nodup at distinct
  change buffer ∈ records at member
  change ((records.filter (fun entry => entry.name != buffer.name)).filter Buffer.isAutomatic).length
    + (if buffer.isAutomatic then 1 else 0) = (records.filter Buffer.isAutomatic).length
  induction records with
  | nil => simp at member
  | cons head tail ih =>
    have ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with equal | inTail
    · subst head
      have retained : tail.filter (fun entry => entry.name != buffer.name) = tail := by
        apply List.filter_eq_self.mpr
        intro entry present
        apply bne_iff_ne.mpr
        intro equal
        exact fresh (List.mem_map.mpr ⟨entry, present, equal⟩)
      cases kind : buffer.isAutomatic <;> simp [retained, kind]
    · have different : head.name ≠ buffer.name := by
        intro equal
        exact fresh (List.mem_map.mpr ⟨buffer, inTail, equal.symm⟩)
      have step := ih tailDistinct inTail
      cases kind : head.isAutomatic <;> simp [different, kind] at step ⊢ <;> omega

theorem delete_buffer_exact {store : Store} {name : Option Bytes} {buffer : Buffer}
    (distinct : store.namesDistinct) (found : requireForChange store name = .ok buffer) :
    let result := delete_buffer store name
    result.error = none ∧
    result.events = [.deleted buffer.name] ∧
    result.store.nextIndex = store.nextIndex ∧ result.store.nextOrder = store.nextOrder ∧
    (∀ entry, entry ∈ result.store.records ↔ entry ∈ store.records ∧ entry.name ≠ buffer.name) ∧
    result.store.automaticCount + (if buffer.isAutomatic then 1 else 0) = store.automaticCount := by
  simp only [delete_buffer, found, Except.map, finish]
  refine ⟨trivial, rfl, rfl, rfl, ?_, paste_free_count distinct (requireBuffer_mem found)⟩
  intro entry
  simp [paste_free, eraseName, List.mem_filter]

theorem prune_spec (quota : Nat) (records : List Buffer) :
    let (kept, evicted) := prune quota records
    kept.filter Buffer.isAutomatic = (records.filter Buffer.isAutomatic).take quota ∧
    kept.filter (fun buffer => !buffer.isAutomatic) =
      records.filter (fun buffer => !buffer.isAutomatic) ∧
    evicted = (records.filter Buffer.isAutomatic).drop quota := by
  induction records generalizing quota with
  | nil => simp [prune]
  | cons buffer rest ih =>
    cases kind : buffer.isAutomatic with
    | false =>
      obtain ⟨automatic, named, evicted⟩ := ih quota
      simp [prune, kind, automatic, named, evicted]
    | true =>
      cases quota with
      | zero =>
        obtain ⟨automatic, named, evicted⟩ := ih 0
        simp [prune, kind, automatic, named, evicted]
      | succ remaining =>
        obtain ⟨automatic, named, evicted⟩ := ih remaining
        simp [prune, kind, automatic, named, evicted]

theorem prune_sublist (quota : Nat) (records : List Buffer) :
    (prune quota records).1.Sublist records := by
  induction records generalizing quota with
  | nil => simp [prune]
  | cons buffer rest ih =>
    cases kind : buffer.isAutomatic with
    | false => simpa [prune, kind] using (ih quota).cons_cons buffer
    | true =>
      cases quota with
      | zero => simpa [prune, kind] using (ih 0).cons buffer
      | succ remaining => simpa [prune, kind] using (ih remaining).cons_cons buffer

theorem probeName_fresh {names : List Bytes} {namePrefix name : Bytes}
    {fuel : Nat} {start next : UInt32}
    (success : probeName names namePrefix fuel start = some (name, next)) : name ∉ names := by
  induction fuel generalizing start with
  | zero => simp [probeName] at success
  | succ fuel ih =>
    unfold probeName at success
    dsimp only at success
    split at success
    · exact ih success
    · rename_i fresh
      cases success
      exact fresh

theorem insertBuffer_ok {store : Store} {buffer : Buffer} {events : List Event}
    {inserted : Mutation} (success : insertBuffer store buffer events = .ok inserted) :
    inserted.store.records = buffer :: store.records ∧
    inserted.store.nextIndex = store.nextIndex ∧
    inserted.store.nextOrder = store.nextOrder + 1 ∧
    inserted.events = events ++ [.changed buffer.name] := by
  unfold insertBuffer at success
  split at success
  · contradiction
  · cases success
    exact ⟨rfl, rfl, rfl, rfl⟩

theorem paste_add_insert {store : Store} {limit : BufferLimit} {now : Nat}
    {namePrefix : Option Bytes} {data : Bytes} {added : Mutation}
    (nonempty : data.isEmpty = false)
    (success : paste_add store limit now namePrefix data = .ok added) :
    let (kept, evicted) := prune (limit.value - 1) (paste_walk store)
    ∃ name, name ∉ kept.map Buffer.name ∧
      insertBuffer { store with records := kept, nextIndex := added.store.nextIndex }
        ⟨name, data, .automatic, now, store.nextOrder⟩
        (evicted.reverse.map (fun buffer => .deleted buffer.name)) = .ok added := by
  simp only [paste_add, nonempty, Bool.false_eq_true, ite_false] at success
  generalize parts : prune (limit.value - 1) (paste_walk store) = result at success ⊢
  obtain ⟨kept, evicted⟩ := result
  dsimp at success ⊢
  split at success
  · rename_i name next probe
    have properties := insertBuffer_ok success
    exact ⟨name, probeName_fresh probe, by simpa only [properties.2.1] using success⟩
  · contradiction

theorem paste_add_exact {store : Store} {limit : BufferLimit} {now : Nat}
    {namePrefix : Option Bytes} {data : Bytes} {added : Mutation}
    (nonempty : data.isEmpty = false)
    (success : paste_add store limit now namePrefix data = .ok added) :
    let walk := paste_walk store
    let automatic := walk.filter Buffer.isAutomatic
    ∃ name,
      added.store.records.filter Buffer.isAutomatic =
        ⟨name, data, .automatic, now, store.nextOrder⟩ :: automatic.take (limit.value - 1) ∧
      added.store.records.filter (fun buffer => !buffer.isAutomatic) =
        walk.filter (fun buffer => !buffer.isAutomatic) ∧
      added.store.automaticCount ≤ limit.value ∧
      added.events =
        ((automatic.drop (limit.value - 1)).reverse.map (fun buffer => .deleted buffer.name)) ++
          [.changed name] := by
  have inserted := paste_add_insert nonempty success
  have selected := prune_spec (limit.value - 1) (paste_walk store)
  generalize prune (limit.value - 1) (paste_walk store) = parts at inserted selected
  obtain ⟨kept, evicted⟩ := parts
  obtain ⟨name, _, inserted⟩ := inserted
  obtain ⟨keptAutomatic, keptNamed, dropped⟩ := selected
  obtain ⟨records, _, _, events⟩ := insertBuffer_ok inserted
  refine ⟨name, ?_, ?_, ?_, ?_⟩
  · simp [records, Buffer.isAutomatic, keptAutomatic]
  · simpa [records, Buffer.isAutomatic] using keptNamed
  · have positive := limit.positive
    simp [Store.automaticCount, records, Buffer.isAutomatic, keptAutomatic, List.length_take]
    omega
  · simp [events, dropped]

theorem paste_walk_orders_strict (store : Store) (distinct : store.liveOrdersDistinct) :
    (paste_walk store).Pairwise (fun a b => b.order < a.order) := by
  have sorted := paste_walk_newest_first store
  have unique := ((paste_walk_perm store).map Buffer.order).nodup_iff.mpr distinct
  have unequal : (paste_walk store).Pairwise (fun a b => a.order ≠ b.order) :=
    List.pairwise_map.mp unique
  exact (List.pairwise_and_iff.mpr ⟨sorted, unequal⟩).imp
    (fun h => UInt32.lt_of_le_of_ne h.1 (Ne.symm h.2))

theorem paste_add_evicts_oldest {store : Store} {limit : BufferLimit} {now : Nat}
    {namePrefix : Option Bytes} {data : Bytes} {added : Mutation}
    (nonempty : data.isEmpty = false) (success : paste_add store limit now namePrefix data = .ok added) :
    let automatic := (paste_walk store).filter Buffer.isAutomatic
    let kept := automatic.take (limit.value - 1)
    let evicted := automatic.drop (limit.value - 1)
    ∃ newBuffer : Buffer,
      newBuffer.kind = .automatic ∧ newBuffer.data = data ∧ newBuffer.order = store.nextOrder ∧
      added.store.records.filter Buffer.isAutomatic = (newBuffer :: automatic).take limit.value ∧
      (∀ buffer ∈ kept, ∀ old ∈ evicted, old.order ≤ buffer.order) ∧
      (∀ buffer ∈ store.records, buffer.kind = .named → buffer ∈ added.store.records) ∧
      added.events = evicted.reverse.map (fun buffer => .deleted buffer.name) ++
        [.changed newBuffer.name] := by
  obtain ⟨name, records, named, _, events⟩ := paste_add_exact nonempty success
  refine ⟨⟨name, data, .automatic, now, store.nextOrder⟩, rfl, rfl, rfl, ?_, ?_, ?_, events⟩
  · rw [records]
    cases eq : limit.value with
    | zero => have positive := limit.positive; omega
    | succ quota => simp
  · intro buffer kept old evicted
    exact ((paste_walk_newest_first store).filter _).rel_of_mem_take_of_mem_drop kept evicted
  · intro buffer member kind
    have kept : buffer ∈ (paste_walk store).filter (fun b => !b.isAutomatic) :=
      List.mem_filter.mpr ⟨(paste_walk_perm store).mem_iff.mpr member,
        by simp [Buffer.isAutomatic, kind]⟩
    rw [← named] at kept
    exact (List.mem_filter.mp kept).1

theorem paste_add_keeps_newest_by_order {store : Store} {limit : BufferLimit} {now : Nat}
    {namePrefix : Option Bytes} {data : Bytes} {added : Mutation}
    (nonempty : data.isEmpty = false) (success : paste_add store limit now namePrefix data = .ok added)
    (newer : ∀ buffer ∈ store.records, buffer.isAutomatic = true → buffer.order ≤ store.nextOrder) :
    ∃ newBuffer : Buffer,
      newBuffer.data = data ∧ newBuffer.kind = .automatic ∧
      let candidates := newBuffer :: (paste_walk store).filter Buffer.isAutomatic
      candidates.Pairwise (fun a b => b.order ≤ a.order) ∧
        added.store.records.filter Buffer.isAutomatic = candidates.take limit.value := by
  obtain ⟨newBuffer, kind, contents, order, kept, _, _, _⟩ :=
    paste_add_evicts_oldest nonempty success
  refine ⟨newBuffer, contents, kind, List.pairwise_cons.mpr ⟨?_, (paste_walk_newest_first _).filter _⟩, kept⟩
  intro buffer member
  obtain ⟨present, automatic⟩ := List.mem_filter.mp member
  rw [order]
  exact newer buffer ((paste_walk_perm _).mem_iff.mp present) automatic

theorem insertBuffer_distinct {store : Store} {buffer : Buffer} {events : List Event}
    {inserted : Mutation} (distinct : store.namesDistinct)
    (fresh : buffer.name ∉ store.records.map Buffer.name)
    (success : insertBuffer store buffer events = .ok inserted) : inserted.store.namesDistinct := by
  rw [Store.namesDistinct, (insertBuffer_ok success).1, List.map_cons, List.nodup_cons]
  exact ⟨fresh, distinct⟩

theorem paste_add_distinct {store : Store} {limit : BufferLimit} {now : Nat}
    {namePrefix : Option Bytes} {data : Bytes} {added : Mutation}
    (distinct : store.namesDistinct)
    (success : paste_add store limit now namePrefix data = .ok added) : added.store.namesDistinct := by
  cases nonempty : data.isEmpty with
  | true =>
    simp [paste_add, nonempty] at success
    cases success
    exact distinct
  | false =>
    have kept := prune_sublist (limit.value - 1) (paste_walk store)
    have insert := paste_add_insert nonempty success
    generalize prune (limit.value - 1) (paste_walk store) = parts at kept insert
    obtain ⟨remaining, evicted⟩ := parts
    obtain ⟨name, fresh, insert⟩ := insert
    apply insertBuffer_distinct _ fresh insert
    exact List.Pairwise.sublist (kept.map _)
      (((paste_walk_perm store).map Buffer.name).nodup_iff.mpr distinct)

theorem setNamed_distinct {store : Store} {now : Nat} {name data : Bytes} {output : Mutation}
    (distinct : store.namesDistinct) (success : setNamed store now name data = .ok output) :
    output.store.namesDistinct :=
  insertBuffer_distinct (eraseName_distinct distinct name) (eraseName_fresh store name) success

theorem paste_set_distinct {store : Store} {limit : BufferLimit} {now : Nat}
    {name : Option Bytes} {data : Bytes} {output : Mutation}
    (distinct : store.namesDistinct)
    (success : paste_set store limit now name data = .ok output) : output.store.namesDistinct := by
  cases empty : data.isEmpty with
  | true =>
    simp [paste_set, empty] at success
    cases success
    exact distinct
  | false =>
    cases name with
    | none => exact paste_add_distinct distinct (by simpa [paste_set, empty] using success)
    | some raw =>
      simp only [paste_set, empty, Bool.false_eq_true, ite_false, Option.map_some] at success
      split at success
      · contradiction
      · cases cleaned : cleanName (Tmuxspec.Parse.Lex.cString raw) with
        | error cause => simp [cleaned, Bind.bind, Except.bind] at success
        | ok name =>
          exact setNamed_distinct distinct (by simpa [cleaned, Bind.bind, Except.bind] using success)

theorem paste_set_named_count {store : Store} {limit : BufferLimit} {now : Nat}
    {name data : Bytes} {output : Mutation}
    (success : paste_set store limit now (some name) data = .ok output) :
    output.store.automaticCount ≤ store.automaticCount := by
  cases empty : data.isEmpty with
  | true =>
    simp [paste_set, empty] at success
    cases success
    exact Nat.le_refl _
  | false =>
    simp only [paste_set, empty, Bool.false_eq_true, ite_false, Option.map_some] at success
    split at success
    · contradiction
    · cases cleaned : cleanName (Tmuxspec.Parse.Lex.cString name) with
      | error cause => simp [cleaned, Bind.bind, Except.bind] at success
      | ok name =>
        have inserted : setNamed store now name data = .ok output := by
          simpa [cleaned, Bind.bind, Except.bind] using success
        have records := (insertBuffer_ok inserted).1
        simpa [Store.automaticCount, records, Buffer.isAutomatic] using
          eraseName_automaticCount store name

theorem renameRecord_distinct {store : Store} (distinct : store.namesDistinct)
    (source : Buffer) (name : Bytes) : (renameRecord store source name).store.namesDistinct := by
  unfold renameRecord
  split
  · exact distinct
  · have remaining := eraseName_distinct (eraseName_distinct distinct name) source.name
    have fresh : name ∉ (eraseName (eraseName store name) source.name).records.map Buffer.name :=
      fun member => eraseName_fresh store name
        (((eraseName_sublist (eraseName store name) source.name).map _).subset member)
    exact List.nodup_cons.mpr ⟨fresh, remaining⟩

theorem paste_rename_ok {store : Store} {oldName newName : Option Bytes} {output : Mutation}
    (success : paste_rename store oldName newName = .ok output) :
    ∃ source name,
      paste_get_name store (Tmuxspec.Parse.Lex.cString (oldName.getD [])) = some source ∧
      cleanName (Tmuxspec.Parse.Lex.cString (newName.getD [])) = .ok name ∧
      output = renameRecord store source name := by
  unfold paste_rename at success
  dsimp only at success
  split at success
  · contradiction
  · split at success
    · contradiction
    · cases cleaned : cleanName (Tmuxspec.Parse.Lex.cString (newName.getD [])) with
      | error cause => simp [cleaned, Bind.bind, Except.bind] at success
      | ok name =>
        simp only [cleaned, Bind.bind, Except.bind] at success
        split at success
        · rename_i source found
          cases success
          exact ⟨source, name, found, rfl, rfl⟩
        · contradiction

theorem paste_rename_distinct {store : Store} {oldName newName : Option Bytes} {output : Mutation}
    (distinct : store.namesDistinct) (success : paste_rename store oldName newName = .ok output) :
    output.store.namesDistinct := by
  obtain ⟨source, name, _, _, rfl⟩ := paste_rename_ok success
  exact renameRecord_distinct distinct source name

theorem paste_rename_exact {store : Store} {oldName newName : Option Bytes}
    {output : Mutation} {source : Buffer} {name : Bytes}
    (success : paste_rename store oldName newName = .ok output)
    (found : paste_get_name store (Tmuxspec.Parse.Lex.cString (oldName.getD [])) = some source)
    (cleaned : cleanName (Tmuxspec.Parse.Lex.cString (newName.getD [])) = .ok name) :
    output.store.nextIndex = store.nextIndex ∧ output.store.nextOrder = store.nextOrder ∧
      (if name = source.name then output = ⟨store, []⟩
       else output.store.records = ⟨name, source.data, .named, source.created, source.order⟩ ::
         store.records.filter (fun b => b.name != name && b.name != source.name) ∧
         output.events = (paste_get_name store name).toList.map (fun b => .deleted b.name) ++
           [.deleted source.name, .changed name]) := by
  obtain ⟨selected, destination, selectedEq, destinationEq, rfl⟩ := paste_rename_ok success
  rw [found] at selectedEq
  rw [cleaned] at destinationEq
  cases selectedEq
  cases destinationEq
  by_cases same : name = source.name
  · simp [renameRecord, same]
  · simp [renameRecord, same, eraseName, List.filter_filter, Bool.and_comm]

def isSuccess (result : Except Failure Mutation) : Prop := ∃ output, result = .ok output

def automaticCandidates (namePrefix : Bytes) : Nat → UInt32 → List Bytes
  | 0, _ => []
  | fuel + 1, index =>
    (namePrefix ++ bytes (toString index.toNat)) :: automaticCandidates namePrefix fuel (index + 1)

theorem probeName_available (names : List Bytes) (namePrefix : Bytes) (fuel : Nat)
    (index : UInt32) :
    (probeName names namePrefix fuel index).isSome = true ↔
      ∃ name ∈ automaticCandidates namePrefix fuel index, name ∉ names := by
  induction fuel generalizing index with
  | zero => simp [probeName, automaticCandidates]
  | succ fuel ih =>
    by_cases used : namePrefix ++ bytes (toString index.toNat) ∈ names
    · simp only [probeName, used, ite_true, ih, automaticCandidates]
      constructor
      · rintro ⟨name, member, fresh⟩
        exact ⟨name, List.mem_cons_of_mem _ member, fresh⟩
      · rintro ⟨name, member, fresh⟩
        rcases List.mem_cons.mp member with equal | member
        · exact (fresh (equal ▸ used)).elim
        · exact ⟨name, member, fresh⟩
    · simp only [probeName, used, ite_false, Option.isSome_some, true_iff]
      exact ⟨_, List.mem_cons_self .., used⟩

theorem paste_add_existence (store : Store) (limit : BufferLimit) (now : Nat)
    (namePrefix : Option Bytes) (data : Bytes) :
    let kept := (prune (limit.value - 1) (paste_walk store)).1
    let probe := probeName (kept.map Buffer.name)
      (Tmuxspec.Parse.Lex.cString (namePrefix.getD (bytes "buffer")))
      (min (kept.length + 1) UInt32.size) store.nextIndex
    let fresh := store.nextOrder ∉ kept.map Buffer.order
    let result := paste_add store limit now namePrefix data
    (isSuccess result ↔ data.isEmpty = true ∨ (probe.isSome = true ∧ fresh)) ∧
      (result = .error (.fault .automaticNamesExhausted) ↔ data.isEmpty = false ∧ probe = none) ∧
      (result = .error (.fault .liveOrderCollision) ↔
        data.isEmpty = false ∧ probe.isSome = true ∧ ¬fresh) ∧
      (∀ text, result ≠ .error (.error text)) := by
  dsimp only
  cases empty : data.isEmpty with
  | true => simp [paste_add, empty, isSuccess, Pure.pure, Except.pure]
  | false =>
    generalize partsEq : prune (limit.value - 1) (paste_walk store) = parts
    obtain ⟨kept, evicted⟩ := parts
    cases probe : probeName (kept.map Buffer.name)
        (Tmuxspec.Parse.Lex.cString (namePrefix.getD (bytes "buffer")))
        (min (kept.length + 1) UInt32.size) store.nextIndex with
    | none => simp [paste_add, empty, partsEq, probe, isSuccess]
    | some pair =>
      obtain ⟨name, index⟩ := pair
      have conflict : (kept.any (fun b => b.order == store.nextOrder) = true) ↔
          store.nextOrder ∈ kept.map Buffer.order := by
        simp only [List.any_eq_true, List.mem_map, beq_iff_eq]
      by_cases live : store.nextOrder ∈ kept.map Buffer.order
      · have collides := conflict.mpr live
        simp [paste_add, empty, partsEq, probe, insertBuffer, collides, live, isSuccess]
      · have clear : kept.any (fun b => b.order == store.nextOrder) = false :=
          by
            cases h : kept.any (fun b => b.order == store.nextOrder)
            · rfl
            · exact (live (conflict.mp h)).elim
        simp [paste_add, empty, partsEq, probe, insertBuffer, clear, live, isSuccess]

theorem paste_set_named_existence (store : Store) (limit : BufferLimit) (now : Nat)
    (name data : Bytes) :
    let raw := Tmuxspec.Parse.Lex.cString name
    let result := paste_set store limit now (some name) data
    let collision := ∃ b ∈ store.records, b.name ≠ escapeName raw ∧ b.order = store.nextOrder
    (isSuccess result ↔ data.isEmpty = true ∨
      (raw.isEmpty = false ∧ validName raw = true ∧ ¬collision)) ∧
    (result = .error (.error (bytes "empty buffer name")) ↔
      data.isEmpty = false ∧ raw.isEmpty = true) ∧
    (data.isEmpty = false → raw.isEmpty = false → validName raw = false →
      result = .error (.error (bytes "invalid buffer name: " ++ raw))) ∧
    (result = .error (.fault .liveOrderCollision) ↔
      data.isEmpty = false ∧ raw.isEmpty = false ∧ validName raw = true ∧ collision) := by
  dsimp only
  unfold paste_set
  simp only [Option.map_some]
  generalize Tmuxspec.Parse.Lex.cString name = raw
  cases empty : data.isEmpty with
  | true => simp [isSuccess, Pure.pure, Except.pure]
  | false =>
    cases nameEmpty : raw.isEmpty with
    | true => simp [isSuccess]
    | false =>
      cases valid : validName raw with
      | false =>
        have different : bytes "invalid buffer name: " ++ raw ≠ bytes "empty buffer name" := by
          intro same
          have len := congrArg List.length same
          simp only [List.length_append,
            show (bytes "invalid buffer name: ").length = 21 by decide +kernel,
            show (bytes "empty buffer name").length = 17 by decide +kernel] at len
          omega
        simp [cleanName, valid, Bind.bind, Except.bind, isSuccess, different]
      | true =>
        have conflict : (((eraseName store (escapeName raw)).records.any
            (fun b => b.order == store.nextOrder)) = true) ↔
            ∃ b ∈ store.records, b.name ≠ escapeName raw ∧ b.order = store.nextOrder := by
          simp [eraseName, List.any_eq_true]
        by_cases live : ∃ b ∈ store.records, b.name ≠ escapeName raw ∧ b.order = store.nextOrder
        · have collides := conflict.mpr live
          simp [cleanName, valid, Bind.bind, Except.bind, setNamed, insertBuffer, collides, live, isSuccess]
        · have clear : (eraseName store (escapeName raw)).records.any
              (fun b => b.order == store.nextOrder) = false :=
            by
              cases h : (eraseName store (escapeName raw)).records.any
                  (fun b => b.order == store.nextOrder)
              · rfl
              · exact (live (conflict.mp h)).elim
          simp [cleanName, valid, Bind.bind, Except.bind, setNamed, insertBuffer, clear, live, isSuccess]

theorem paste_set_unnamed_existence (store : Store) (limit : BufferLimit) (now : Nat) (data : Bytes) :
    paste_set store limit now none data = paste_add store limit now none data := by
  cases empty : data.isEmpty <;> simp [paste_set, paste_add, empty]

theorem paste_rename_existence (store : Store) (oldName newName : Option Bytes) :
    let old := Tmuxspec.Parse.Lex.cString (oldName.getD [])
    let new := Tmuxspec.Parse.Lex.cString (newName.getD [])
    let result := paste_rename store oldName newName
    (isSuccess result ↔ old.isEmpty = false ∧ new.isEmpty = false ∧
      validName new = true ∧ (paste_get_name store old).isSome = true) ∧
    (old.isEmpty = true → result = .error (.error (bytes "no buffer"))) ∧
    (old.isEmpty = false → new.isEmpty = true → result = .error (.error (bytes "new name is empty"))) ∧
    (old.isEmpty = false → new.isEmpty = false → validName new = false →
      result = .error (.error (bytes "invalid buffer name: " ++ new))) ∧
    (old.isEmpty = false → new.isEmpty = false → validName new = true →
      paste_get_name store old = none → result = .error (.error (bytes "no buffer " ++ old))) := by
  dsimp only
  cases old : (Tmuxspec.Parse.Lex.cString (oldName.getD [])).isEmpty <;>
    cases new : (Tmuxspec.Parse.Lex.cString (newName.getD [])).isEmpty <;>
    cases valid : validName (Tmuxspec.Parse.Lex.cString (newName.getD [])) <;>
    cases found : paste_get_name store (Tmuxspec.Parse.Lex.cString (oldName.getD [])) <;>
    simp [paste_rename, old, new, cleanName, valid, found, Bind.bind, Except.bind,
      Pure.pure, Except.pure, isSuccess]

theorem show_buffer_exact {store : Store} {name : Option Bytes} {buffer : Buffer}
    (found : requireForRead store name = .ok buffer) (sink : ShowSink) :
    show_buffer store name sink =
      match sink with
      | .raw => { store, lines := [buffer.data] }
      | .control => { store, lines := [buffer.data.takeWhile (· != 0)] }
      | .controlNonUtf8 widths =>
        match sanitizeControl widths (buffer.data.takeWhile (· != 0)) with
        | some line => { store, lines := [line] }
        | none => { store, fault := some .controlCharacterWidthUnavailable }
      | .attached => { store, view :=
          if buffer.data.isEmpty then [] else (splitLines buffer.data).map (fun line =>
            line.takeWhile (· != 0)) }
      | .missingClient => { store, fault := some .showWithoutClient } := by
  cases sink <;> simp [show_buffer, found, failure, Tmuxspec.Parse.Lex.cString] <;> rfl

theorem save_buffer_exact {store : Store} {name : Option Bytes} {buffer : Buffer}
    (path : Bytes) (append : Bool) (context : Context)
    (found : requireForRead store name = .ok buffer) :
    let expanded := context.expandPath path
    let write : FileWrite := ⟨expanded, append, buffer.data⟩
    save_buffer store name path append context =
      match context.writeResult write with
      | .error error =>
        { store, fileWrite := some write
          error := some (error.reason ++ bytes ": " ++ error.path), fileCompleted := true }
      | .ok () =>
        { store, fileWrite := some write, fileCompleted := true
          lines := if expanded = bytes "-" then [buffer.data] else [] } := by
  dsimp only
  cases result : context.writeResult ⟨context.expandPath path, append, buffer.data⟩ with
  | error error => simp [save_buffer, found, result, FileError.message]
  | ok status => cases status; simp [save_buffer, found, result]

theorem show_save_missing (store : Store) (name : Option Bytes) (sink : ShowSink)
    (path : Bytes) (append : Bool) (context : Context)
    (missing : selectBuffer store name = none) :
    let error := match name with
      | none => bytes "no buffers"
      | some raw => bytes "no buffer " ++ Tmuxspec.Parse.Lex.cString raw
    show_buffer store name sink = { store, error := some error } ∧
      save_buffer store name path append context = { store, error := some error } := by
  cases name <;> simp [show_buffer, save_buffer, requireForRead, requireBuffer, missing, failure]

theorem show_buffer_readOnly (store : Store) (name : Option Bytes) (sink : ShowSink) :
    (show_buffer store name sink).store = store := by
  cases found : requireForRead store name with
  | error cause => cases cause <;> simp [show_buffer, found, failure]
  | ok buffer =>
    cases sink <;> simp [show_buffer, found, failure]
    all_goals split <;> rfl

theorem list_buffers_readOnly (store : Store) (options : ListOptions) (expand : Format) :
    (list_buffers store options expand).store = store := by
  cases sort : options.sort with
  | none => simp [list_buffers, sort]
  | some value =>
    cases parsed : parseSort value <;> simp [list_buffers, sort, parsed, failure]

theorem paste_free_distinct {store : Store} (distinct : store.namesDistinct) (buffer : Buffer) :
    (paste_free store buffer).store.namesDistinct :=
  eraseName_distinct distinct buffer.name

theorem failure_readOnly (store : Store) (cause : Failure) :
    (failure store cause).store = store := by
  cases cause <;> rfl

theorem finish_distinct {store : Store} {result : Except Failure Mutation}
    (distinct : store.namesDistinct)
    (preserved : ∀ mutation, result = .ok mutation → mutation.store.namesDistinct) :
    (finish store result).store.namesDistinct := by
  cases result with
  | error cause => simpa [finish, failure_readOnly] using distinct
  | ok mutation => exact preserved mutation rfl

theorem delete_buffer_distinct {store : Store} (distinct : store.namesDistinct)
    (name : Option Bytes) : (delete_buffer store name).store.namesDistinct := by
  apply finish_distinct distinct
  intro mutation success
  cases found : requireForChange store name with
  | error cause => simp [found, Except.map] at success
  | ok buffer =>
    simp [found, Except.map] at success
    cases success
    exact paste_free_distinct distinct buffer

theorem writeBuffer_distinct {store : Store} (distinct : store.namesDistinct)
    (name clipboard : Option Bytes) (data : Bytes) (context : Context) :
    (writeBuffer store name data clipboard context).store.namesDistinct := by
  unfold writeBuffer
  split
  · simpa only [failure_readOnly] using distinct
  · rename_i mutation success
    exact paste_set_distinct distinct success

theorem load_buffer_distinct {store : Store} (distinct : store.namesDistinct)
    (name clipboard : Option Bytes) (path : Bytes) (context : Context) :
    (load_buffer store name path clipboard context).store.namesDistinct := by
  unfold load_buffer
  split
  · simpa only [failure_readOnly] using distinct
  · apply writeBuffer_distinct distinct

theorem set_buffer_distinct {store : Store} (distinct : store.namesDistinct)
    (options : SetOptions) (context : Context) :
    (set_buffer store options context).store.namesDistinct := by
  unfold set_buffer
  dsimp only
  split
  · apply finish_distinct distinct
    intro mutation success
    cases found : requireForChange store options.name with
    | error cause => simp [found, Bind.bind, Except.bind] at success
    | ok buffer =>
      exact paste_rename_distinct distinct (by simpa [found, Bind.bind, Except.bind] using success)
  · simpa only [failure_readOnly] using distinct
  · split
    · exact distinct
    · apply writeBuffer_distinct distinct

theorem paste_buffer_distinct {store : Store} (distinct : store.namesDistinct)
    (name : Option Bytes) (delete : Bool) (options : PasteOptions) (pane : PaneInputState) :
    (paste_buffer store name delete options pane).store.namesDistinct := by
  cases target : pane.target with
  | missing error => simpa [paste_buffer, target, failure_readOnly] using distinct
  | exited => simpa [paste_buffer, target, failure_readOnly] using distinct
  | live =>
    cases found : selectBuffer store name with
    | none => cases name <;> simpa [paste_buffer, target, found, failure_readOnly] using distinct
    | some buffer =>
      cases delete
      · simpa [paste_buffer, target, found] using distinct
      · simpa [paste_buffer, target, found] using paste_free_distinct distinct buffer

theorem save_buffer_readOnly (store : Store) (name : Option Bytes) (path : Bytes)
    (append : Bool) (context : Context) : (save_buffer store name path append context).store = store := by
  unfold save_buffer
  split
  · apply failure_readOnly
  · dsimp only
    split <;> rfl

theorem run_distinct {store : Store} {command : Tmuxspec.Parse.Cmd} {context : Context}
    {reply : Reply} (distinct : store.namesDistinct)
    (executed : run store command context = some reply) : reply.store.namesDistinct := by
  unfold run at executed
  dsimp only at executed
  split at executed
  · cases executed
    apply set_buffer_distinct distinct
  · split at executed
    · cases executed
      apply delete_buffer_distinct distinct
    · split at executed
      · cases executed
        simpa only [show_buffer_readOnly] using distinct
      · split at executed
        · cases executed
          simpa only [save_buffer_readOnly] using distinct
        · split at executed
          · cases executed
            apply load_buffer_distinct distinct
          · split at executed
            · cases executed
              simpa only [list_buffers_readOnly] using distinct
            · split at executed
              · cases executed
                apply paste_buffer_distinct distinct
              · contradiction

theorem insertBuffer_orders_distinct {store : Store} {buffer : Buffer} {events : List Event}
    {output : Mutation} (distinct : store.liveOrdersDistinct)
    (success : insertBuffer store buffer events = .ok output) :
    output.store.liveOrdersDistinct := by
  rw [Store.liveOrdersDistinct, (insertBuffer_ok success).1, List.map_cons, List.nodup_cons]
  refine ⟨?_, distinct⟩
  intro conflict
  obtain ⟨other, member, same⟩ := List.mem_map.mp conflict
  have collision : store.records.any (fun entry => entry.order == buffer.order) = true :=
    List.any_eq_true.mpr ⟨other, member, by simp [same]⟩
  simp [insertBuffer, collision] at success

theorem eraseName_orders_distinct {store : Store} (distinct : store.liveOrdersDistinct)
    (name : Bytes) : (eraseName store name).liveOrdersDistinct :=
  List.Pairwise.sublist ((eraseName_sublist store name).map _) distinct

theorem paste_add_orders_distinct {store : Store} {limit : BufferLimit} {now : Nat}
    {namePrefix : Option Bytes} {data : Bytes} {output : Mutation} (distinct : store.liveOrdersDistinct)
    (success : paste_add store limit now namePrefix data = .ok output) :
    output.store.liveOrdersDistinct := by
  cases empty : data.isEmpty with
  | true =>
    simp [paste_add, empty] at success
    cases success
    exact distinct
  | false =>
    have kept := prune_sublist (limit.value - 1) (paste_walk store)
    have inserted := paste_add_insert empty success
    generalize prune (limit.value - 1) (paste_walk store) = parts at kept inserted
    obtain ⟨remaining, evicted⟩ := parts
    obtain ⟨name, _, inserted⟩ := inserted
    apply insertBuffer_orders_distinct _ inserted
    exact List.Pairwise.sublist (kept.map _)
      (((paste_walk_perm store).map Buffer.order).nodup_iff.mpr distinct)

theorem paste_set_orders_distinct {store : Store} {limit : BufferLimit} {now : Nat}
    {name : Option Bytes} {data : Bytes} {output : Mutation} (distinct : store.liveOrdersDistinct)
    (success : paste_set store limit now name data = .ok output) :
    output.store.liveOrdersDistinct := by
  cases empty : data.isEmpty with
  | true =>
    simp [paste_set, empty] at success
    cases success
    exact distinct
  | false =>
    cases name with
    | none => exact paste_add_orders_distinct distinct (by simpa [paste_set, empty] using success)
    | some raw =>
      simp only [paste_set, empty, Bool.false_eq_true, ite_false, Option.map_some] at success
      split at success
      · contradiction
      · cases cleaned : cleanName (Tmuxspec.Parse.Lex.cString raw) with
        | error cause => simp [cleaned, Bind.bind, Except.bind] at success
        | ok name =>
          exact insertBuffer_orders_distinct (eraseName_orders_distinct distinct name)
            (show setNamed store now name data = .ok output by
              simpa [cleaned, Bind.bind, Except.bind] using success)

theorem records_eq_of_order_eq {records : List Buffer}
    (distinct : (records.map Buffer.order).Nodup) {left right : Buffer}
    (inLeft : left ∈ records) (inRight : right ∈ records) (same : left.order = right.order) :
    left = right := by
  induction records with
  | nil => simp at inLeft
  | cons head tail ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp inLeft with sameLeft | inLeft <;>
      rcases List.mem_cons.mp inRight with sameRight | inRight
    · exact sameLeft.trans sameRight.symm
    · subst left
      exact (fresh (List.mem_map.mpr ⟨right, inRight, same.symm⟩)).elim
    · subst right
      exact (fresh (List.mem_map.mpr ⟨left, inLeft, same⟩)).elim
    · exact ih unique inLeft inRight

theorem renameRecord_orders_distinct {store : Store} (distinct : store.liveOrdersDistinct)
    {source : Buffer} (member : source ∈ store.records) (name : Bytes) :
    (renameRecord store source name).store.liveOrdersDistinct := by
  unfold renameRecord
  split
  · exact distinct
  · change (source.order :: ((eraseName (eraseName store name) source.name).records.map
      Buffer.order)).Nodup
    apply List.nodup_cons.mpr
    refine ⟨?_, eraseName_orders_distinct (eraseName_orders_distinct distinct name) source.name⟩
    intro conflict
    obtain ⟨other, retained, same⟩ := List.mem_map.mp conflict
    have inStore := ((eraseName_sublist (eraseName store name) source.name).trans
      (eraseName_sublist store name)).subset retained
    have equal := records_eq_of_order_eq distinct inStore member same
    subst other
    simp [eraseName] at retained

theorem paste_rename_orders_distinct {store : Store} {oldName newName : Option Bytes}
    {output : Mutation} (distinct : store.liveOrdersDistinct)
    (success : paste_rename store oldName newName = .ok output) :
    output.store.liveOrdersDistinct := by
  obtain ⟨source, name, found, _, rfl⟩ := paste_rename_ok success
  exact renameRecord_orders_distinct distinct
    (selectBuffer_mem (name := some (Tmuxspec.Parse.Lex.cString (oldName.getD []))) found) name

theorem paste_get_top_iff_greatest {store : Store} (distinct : store.liveOrdersDistinct)
    (buffer : Buffer) :
    paste_get_top store = some buffer ↔
      buffer ∈ store.records ∧ buffer.isAutomatic = true ∧
        ∀ other ∈ store.records, other.isAutomatic = true → other.order ≤ buffer.order := by
  refine ⟨paste_get_top_greatest _ _, ?_⟩
  rintro ⟨member, automatic, greatest⟩
  cases top : paste_get_top store with
  | none =>
    have impossible := (paste_get_top_none store).mp top buffer member
    rw [automatic] at impossible
    contradiction
  | some actual =>
    obtain ⟨present, isAutomatic, max⟩ := paste_get_top_greatest _ _ top
    have equal := UInt32.le_antisymm (greatest actual present isAutomatic) (max buffer member automatic)
    rw [records_eq_of_order_eq distinct present member equal]

theorem paste_rename_walk_in_place {store : Store} {oldName newName : Option Bytes}
    {output : Mutation} {source : Buffer} {name : Bytes}
    (names : store.namesDistinct) (orders : store.liveOrdersDistinct)
    (success : paste_rename store oldName newName = .ok output)
    (found : paste_get_name store (Tmuxspec.Parse.Lex.cString (oldName.getD [])) = some source)
    (cleaned : cleanName (Tmuxspec.Parse.Lex.cString (newName.getD [])) = .ok name)
    (changed : name ≠ source.name) :
    ∃ before after,
      (paste_walk store).filter (fun b => b.name != name) = before ++ source :: after ∧
      paste_walk output.store =
        before ++ ⟨name, source.data, .named, source.created, source.order⟩ :: after := by
  let renamed : Buffer := ⟨name, source.data, .named, source.created, source.order⟩
  let kept := (paste_walk store).filter (fun b => b.name != name)
  have sourceInStore : source ∈ store.records :=
    selectBuffer_mem (name := some (Tmuxspec.Parse.Lex.cString (oldName.getD []))) found
  have member : source ∈ kept :=
    List.mem_filter.mpr ⟨(paste_walk_perm store).mem_iff.mpr sourceInStore,
      bne_iff_ne.mpr (Ne.symm changed)⟩
  obtain ⟨before, after, splitAtSource⟩ := List.append_of_mem member
  have keptNames : (kept.map Buffer.name).Nodup :=
    List.Pairwise.sublist (List.filter_sublist.map _)
      (((paste_walk_perm store).map Buffer.name).nodup_iff.mpr names)
  rw [splitAtSource, List.map_append, List.map_cons] at keptNames
  have nameFacts := List.pairwise_append.mp keptNames
  have prefixKept : before.filter (fun b => b.name != source.name) = before := by
    apply List.filter_eq_self.mpr
    intro b present
    exact bne_iff_ne.mpr (nameFacts.2.2 b.name (List.mem_map.mpr ⟨b, present, rfl⟩)
      source.name (by simp))
  have suffixKept : after.filter (fun b => b.name != source.name) = after := by
    apply List.filter_eq_self.mpr
    intro b present
    exact bne_iff_ne.mpr (Ne.symm ((List.pairwise_cons.mp nameFacts.2.1).1 b.name
      (List.mem_map.mpr ⟨b, present, rfl⟩)))
  have filteredOrders : (kept.map Buffer.order).Pairwise (fun a b => b ≤ a) :=
    List.pairwise_map.mpr ((paste_walk_newest_first store).filter _)
  have candidateSorted : (before ++ renamed :: after).Pairwise (fun a b => b.order ≤ a.order) := by
    have mapped : ((before ++ renamed :: after).map Buffer.order).Pairwise (fun a b => b ≤ a) := by
      simpa only [splitAtSource, List.map_append, List.map_cons] using filteredOrders
    exact List.pairwise_map.mp mapped
  have retained : (before ++ after).Perm
      (store.records.filter (fun b => b.name != name && b.name != source.name)) := by
    have perm := ((paste_walk_perm store).filter (fun b => b.name != name)).filter
      (fun b => b.name != source.name)
    change (kept.filter _).Perm _ at perm
    simpa [splitAtSource, prefixKept, suffixKept, List.filter_filter, Bool.and_comm] using perm
  have records := (paste_rename_exact success found cleaned).2.2
  simp only [changed, ite_false] at records
  have candidatePerm : (before ++ renamed :: after).Perm output.store.records := by
    rw [records.1]
    exact List.perm_middle.trans (retained.cons renamed)
  refine ⟨before, after, splitAtSource, ?_⟩
  apply List.Perm.eq_of_pairwise (le := fun a b => b.order ≤ a.order)
  · intro a b inWalk inCandidate ab ba
    exact records_eq_of_order_eq (paste_rename_orders_distinct orders success)
      ((paste_walk_perm output.store).mem_iff.mp inWalk)
      (candidatePerm.mem_iff.mp inCandidate) (UInt32.le_antisymm ba ab)
  · exact paste_walk_newest_first _
  · exact candidateSorted
  · exact (paste_walk_perm _).trans candidatePerm.symm

theorem paste_free_orders_distinct {store : Store} (distinct : store.liveOrdersDistinct) (buffer : Buffer) :
    (paste_free store buffer).store.liveOrdersDistinct :=
  eraseName_orders_distinct distinct buffer.name


theorem finish_orders_distinct {store : Store} {result : Except Failure Mutation}
    (distinct : store.liveOrdersDistinct)
    (preserved : ∀ mutation, result = .ok mutation → mutation.store.liveOrdersDistinct) :
    (finish store result).store.liveOrdersDistinct := by
  cases result with
  | error cause => simpa [finish, failure_readOnly] using distinct
  | ok mutation => exact preserved mutation rfl

theorem delete_buffer_orders_distinct {store : Store} (distinct : store.liveOrdersDistinct)
    (name : Option Bytes) : (delete_buffer store name).store.liveOrdersDistinct := by
  apply finish_orders_distinct distinct
  intro mutation success
  cases found : requireForChange store name with
  | error cause => simp [found, Except.map] at success
  | ok buffer =>
    simp [found, Except.map] at success
    cases success
    exact paste_free_orders_distinct distinct buffer

theorem writeBuffer_orders_distinct {store : Store} (distinct : store.liveOrdersDistinct)
    (name clipboard : Option Bytes) (data : Bytes) (context : Context) :
    (writeBuffer store name data clipboard context).store.liveOrdersDistinct := by
  unfold writeBuffer
  split
  · simpa only [failure_readOnly] using distinct
  · rename_i mutation success
    exact paste_set_orders_distinct distinct success

theorem load_buffer_orders_distinct {store : Store} (distinct : store.liveOrdersDistinct)
    (name clipboard : Option Bytes) (path : Bytes) (context : Context) :
    (load_buffer store name path clipboard context).store.liveOrdersDistinct := by
  unfold load_buffer
  split
  · simpa only [failure_readOnly] using distinct
  · apply writeBuffer_orders_distinct distinct

theorem set_buffer_orders_distinct {store : Store} (distinct : store.liveOrdersDistinct)
    (options : SetOptions) (context : Context) :
    (set_buffer store options context).store.liveOrdersDistinct := by
  unfold set_buffer
  dsimp only
  split
  · apply finish_orders_distinct distinct
    intro mutation success
    cases found : requireForChange store options.name with
    | error cause => simp [found, Bind.bind, Except.bind] at success
    | ok buffer =>
      exact paste_rename_orders_distinct distinct (by simpa [found, Bind.bind, Except.bind] using success)
  · simpa only [failure_readOnly] using distinct
  · split
    · exact distinct
    · apply writeBuffer_orders_distinct distinct

theorem paste_buffer_orders_distinct {store : Store} (distinct : store.liveOrdersDistinct)
    (name : Option Bytes) (delete : Bool) (options : PasteOptions) (pane : PaneInputState) :
    (paste_buffer store name delete options pane).store.liveOrdersDistinct := by
  cases target : pane.target with
  | missing error => simpa [paste_buffer, target, failure_readOnly] using distinct
  | exited => simpa [paste_buffer, target, failure_readOnly] using distinct
  | live =>
    cases found : selectBuffer store name with
    | none => cases name <;> simpa [paste_buffer, target, found, failure_readOnly] using distinct
    | some buffer =>
      cases delete
      · simpa [paste_buffer, target, found] using distinct
      · simpa [paste_buffer, target, found] using paste_free_orders_distinct distinct buffer


theorem run_orders_distinct {store : Store} {command : Tmuxspec.Parse.Cmd} {context : Context}
    {reply : Reply} (distinct : store.liveOrdersDistinct)
    (executed : run store command context = some reply) : reply.store.liveOrdersDistinct := by
  unfold run at executed
  dsimp only at executed
  split at executed
  · cases executed
    apply set_buffer_orders_distinct distinct
  · split at executed
    · cases executed
      apply delete_buffer_orders_distinct distinct
    · split at executed
      · cases executed
        simpa only [show_buffer_readOnly] using distinct
      · split at executed
        · cases executed
          simpa only [save_buffer_readOnly] using distinct
        · split at executed
          · cases executed
            apply load_buffer_orders_distinct distinct
          · split at executed
            · cases executed
              simpa only [list_buffers_readOnly] using distinct
            · split at executed
              · cases executed
                apply paste_buffer_orders_distinct distinct
              · contradiction

theorem insertBuffer_payload {store : Store} {buffer : Buffer} {events : List Event}
    {output : Mutation} (success : insertBuffer store buffer events = .ok output)
    (nonempty : buffer.name.isEmpty = false)
    (cName : Tmuxspec.Parse.Lex.cString buffer.name = buffer.name)
    (path : Bytes) (append : Bool) (context : Context) :
    (show_buffer output.store (some buffer.name)).lines = [buffer.data] ∧
    (save_buffer output.store (some buffer.name) path append context).fileWrite =
      some ⟨context.expandPath path, append, buffer.data⟩ := by
  have found : requireForRead output.store (some buffer.name) = .ok buffer := by
    simp [requireForRead, requireBuffer, selectBuffer, paste_get_name, cName, nonempty,
      (insertBuffer_ok success).1]
  constructor
  · rw [show_buffer_exact found]
  · rw [save_buffer_exact path append context found]
    split <;> rfl

theorem escapeName_cString (raw : Bytes) :
    Tmuxspec.Parse.Lex.cString (escapeName (Tmuxspec.Parse.Lex.cString raw)) =
      escapeName (Tmuxspec.Parse.Lex.cString raw) := by
  unfold Tmuxspec.Parse.Lex.cString
  induction raw with
  | nil => rfl
  | cons byte rest ih =>
    by_cases zero : byte = 0
    · simp [List.takeWhile, zero, escapeName]
    · by_cases slash : byte = 92
      · subst byte
        simpa [List.takeWhile, escapeName] using congrArg (fun tail => 92 :: 92 :: tail) ih
      · have keep : (byte != 0) = true := bne_iff_ne.mpr zero
        simpa [List.takeWhile, escapeName, keep, slash] using congrArg (fun tail => byte :: tail) ih

theorem escapeName_nonempty {name : Bytes} (nonempty : name.isEmpty = false) :
    (escapeName name).isEmpty = false := by
  cases name with
  | nil => contradiction
  | cons byte rest =>
    unfold escapeName
    split <;> rfl

theorem paste_set_named_payload {store : Store} {limit : BufferLimit} {now : Nat}
    {raw data : Bytes} {output : Mutation} (nonempty : data.isEmpty = false)
    (success : paste_set store limit now (some raw) data = .ok output)
    (path : Bytes) (append : Bool) (context : Context) :
    ∃ name, cleanName (Tmuxspec.Parse.Lex.cString raw) = .ok name ∧
      (show_buffer output.store (some name)).lines = [data] ∧
      (save_buffer output.store (some name) path append context).fileWrite =
        some ⟨context.expandPath path, append, data⟩ := by
  simp only [paste_set, nonempty, Bool.false_eq_true, ite_false, Option.map_some] at success
  cases empty : (Tmuxspec.Parse.Lex.cString raw).isEmpty with
  | true => simp [empty] at success
  | false =>
    by_cases valid : validName (Tmuxspec.Parse.Lex.cString raw) = true
    · simp [empty, cleanName, valid, Bind.bind, Except.bind] at success
      refine ⟨escapeName (Tmuxspec.Parse.Lex.cString raw), by simp [cleanName, valid], ?_⟩
      exact insertBuffer_payload success (escapeName_nonempty empty) (escapeName_cString raw)
        path append context
    · simp [empty, cleanName, valid, Bind.bind, Except.bind] at success

theorem writeBuffer_of_success {store : Store} {name clipboard : Option Bytes}
    {data : Bytes} {context : Context} {mutation : Mutation}
    (success : paste_set store context.limit context.now name data = .ok mutation) :
    writeBuffer store name data clipboard context =
      { store := mutation.store, events := mutation.events,
        clipboard := if data.isEmpty then none else clipboard.map (·, data) } := by
  simp [writeBuffer, success]

theorem paste_set_payload_head {store : Store} {limit : BufferLimit} {now : Nat}
    {name : Option Bytes} {data : Bytes} {mutation : Mutation} (payload : data.isEmpty = false)
    (success : paste_set store limit now name data = .ok mutation) :
    ∃ buffer, mutation.store.records.head? = some buffer ∧ buffer.data = data := by
  cases name with
  | none =>
    rw [paste_set_unnamed_existence] at success
    have added := paste_add_insert payload success
    generalize prune (limit.value - 1) (paste_walk store) = parts at added
    obtain ⟨kept, evicted⟩ := parts
    obtain ⟨name, _, inserted⟩ := added
    rw [(insertBuffer_ok inserted).1]
    exact ⟨_, rfl, rfl⟩
  | some raw =>
    simp only [paste_set, payload, Bool.false_eq_true, ite_false, Option.map_some] at success
    split at success
    · contradiction
    · cases cleaned : cleanName (Tmuxspec.Parse.Lex.cString raw) with
      | error cause => simp [cleaned, Bind.bind, Except.bind] at success
      | ok name =>
        have inserted : setNamed store now name data = .ok mutation := by
          simpa [cleaned, Bind.bind, Except.bind] using success
        rw [(insertBuffer_ok inserted).1]
        exact ⟨_, rfl, rfl⟩

theorem set_buffer_append (store : Store) (name clipboard : Option Bytes) (argument : Bytes)
    (context : Context) (nonempty : (Tmuxspec.Parse.Lex.cString argument).isEmpty = false) :
    let old := name.bind (paste_get_name store)
    let data := (old.map Buffer.data).getD [] ++ Tmuxspec.Parse.Lex.cString argument
    let reply := set_buffer store { name, data := some argument, append := true, clipboard } context
    (∀ mutation, paste_set store context.limit context.now name data = .ok mutation →
      (∃ buffer, mutation.store.records.head? = some buffer ∧ buffer.data = data) ∧
      reply =
        { store := mutation.store, events := mutation.events
          clipboard := clipboard.map (·, data) }) ∧
    (∀ cause, paste_set store context.limit context.now name data = .error cause →
      reply = failure store cause) := by
  have suffix : Tmuxspec.Parse.Lex.cString argument ≠ [] := by
    intro empty
    simp [empty] at nonempty
  have payload : (((name.bind (paste_get_name store)).map Buffer.data).getD [] ++
      Tmuxspec.Parse.Lex.cString argument).isEmpty = false := by simp [suffix]
  have replyEq :
      set_buffer store { name, data := some argument, append := true, clipboard } context =
        writeBuffer store name ((name.bind (paste_get_name store) |>.map Buffer.data).getD [] ++
          Tmuxspec.Parse.Lex.cString argument) clipboard context := by
    simp only [set_buffer, nonempty, Bool.false_eq_true, ite_false, ite_true]
  dsimp only
  constructor
  · intro mutation success
    constructor
    · exact paste_set_payload_head payload success
    · rw [replyEq, writeBuffer_of_success success]
      simp only [payload, Bool.false_eq_true, ite_false]
  · intro cause failed
    rw [replyEq, writeBuffer, failed]

theorem load_buffer_file (store : Store) (name clipboard : Option Bytes) (path : Bytes)
    (context : Context) :
    load_buffer store name path clipboard context =
      match context.readResult (context.expandPath path) with
      | .error error =>
        { store, error := some (error.reason ++ bytes ": " ++ error.path), fileCompleted := true }
      | .ok data =>
        match paste_set store context.limit context.now name data with
        | .error cause => { (failure store cause) with fileCompleted := true }
        | .ok mutation =>
          { store := mutation.store, events := mutation.events, fileCompleted := true
            clipboard := if data.isEmpty then none else clipboard.map (·, data) } := by
  cases read : context.readResult (context.expandPath path) with
  | error error => simp [load_buffer, read, failure, FileError.message]
  | ok data =>
    cases result : paste_set store context.limit context.now name data <;>
      simp [load_buffer, read, writeBuffer, result]

theorem load_buffer_record_data (store : Store) (name clipboard : Option Bytes) (path data : Bytes)
    (context : Context) (nonempty : data.isEmpty = false)
    (read : context.readResult (context.expandPath path) = .ok data)
    (success : paste_set store context.limit context.now name data = .ok mutation) :
    ∃ buffer, (load_buffer store name path clipboard context).store.records.head? = some buffer ∧
      buffer.data = data := by
  simpa only [load_buffer_file, read, success] using paste_set_payload_head nonempty success

theorem load_buffer_named_file_data (store : Store) (raw path data : Bytes)
    (clipboard : Option Bytes) (context : Context) (nonempty : data.isEmpty = false)
    (read : context.readResult (context.expandPath path) = .ok data)
    (success : paste_set store context.limit context.now (some raw) data = .ok mutation) :
    ∃ name, cleanName (Tmuxspec.Parse.Lex.cString raw) = .ok name ∧
      (show_buffer (load_buffer store (some raw) path clipboard context).store (some name)).lines =
        [data] := by
  obtain ⟨name, cleaned, shown, _⟩ :=
    paste_set_named_payload nonempty success path false context
  exact ⟨name, cleaned, by simpa [load_buffer_file, read, success, nonempty] using shown⟩

theorem list_buffers_default_format (store : Store) (sort : Option Bytes) (reverse : Bool)
    (expand : Format) :
    let listing := match sort with
      | none => some (paste_walk store)
      | some order => (parseSort order).map (fun key => sortedBuffers store key reverse)
    let reply := list_buffers store { sort, reverse } expand
    reply.store = store ∧
      (listing = none → reply.error = some (bytes "invalid sort order") ∧ reply.lines = []) ∧
      ∀ buffers, listing = some buffers →
        buffers.Perm store.records ∧ reply.error = none ∧
        reply.lines.length = buffers.length ∧
        reply.lines = buffers.map (fun buffer =>
          buffer.name ++ bytes s!": {buffer.data.length} bytes: \"" ++
            paste_make_sample buffer.data ++ bytes "\"") := by
  have sortedPerm (key : BufferSort) : (sortedBuffers store key reverse).Perm store.records := by
    unfold sortedBuffers
    dsimp only
    have sorted : (if key == .order then paste_walk store else
      orderBuffers (paste_walk store) (fun a b => compareBuffers key a b != .gt)).Perm
      store.records := by
      split
      · exact paste_walk_perm _
      · exact (orderBuffers_perm _ _).trans (paste_walk_perm _)
    split
    · exact (List.reverse_perm _).trans sorted
    · exact sorted
  cases sort with
  | none => simp [list_buffers, defaultLine, paste_walk_perm]
  | some order =>
    cases parsed : parseSort order <;> simp [list_buffers, parsed, defaultLine, failure, sortedPerm]

theorem paste_bytes_spec {store : Store} {name : Option Bytes} {buffer : Buffer}
    (found : selectBuffer store name = some buffer) (delete : Bool) (options : PasteOptions)
    (pane : PaneInputState) (live : pane.target = .live) :
    let reply := paste_buffer store name delete options pane
    let payload := options.separator.intercalate
      ((splitLines buffer.data).map (fun line => if options.raw then line else scanVis safeByte line))
    reply.pane = (if pane.inputOff then [] else if options.bracketed && pane.bracketed then
        [27, 91, 50, 48, 48, 126] ++ payload ++ [27, 91, 50, 48, 49, 126] else payload) ∧
    reply.store.records = (if delete then store.records.filter (fun b => b.name != buffer.name)
        else store.records) ∧
    reply.events = (if delete then [.deleted buffer.name] else []) ∧
    reply.store.nextIndex = store.nextIndex ∧ reply.store.nextOrder = store.nextOrder ∧
    reply.error = none := by
  have beginBytes : bytes "[200~" = [91, 50, 48, 48, 126] := by decide +kernel
  have endBytes : bytes "[201~" = [91, 50, 48, 49, 126] := by decide +kernel
  cases delete <;> cases raw : options.raw <;>
    simp [paste_buffer, found, live, pasteBytes, paste_free, eraseName, raw, beginBytes, endBytes]

theorem paste_buffer_without_payload (store : Store) (name : Option Bytes) (delete : Bool)
    (options : PasteOptions) (pane : PaneInputState) :
    (∀ error, pane.target = .missing error →
      paste_buffer store name delete options pane = { store, error := some error }) ∧
    (pane.target = .exited →
      paste_buffer store name delete options pane =
        { store, error := some (bytes "target pane has exited") }) ∧
    (pane.target = .live → selectBuffer store name = none →
      paste_buffer store name delete options pane =
        { store, error := name.map (fun raw => bytes "no buffer " ++ Parse.Lex.cString raw) }) := by
  refine ⟨?_, ?_, ?_⟩
  · intro error target
    simp [paste_buffer, target, failure]
  · intro target
    simp [paste_buffer, target, failure]
  · intro target absent
    cases name <;> simp [paste_buffer, target, absent, failure, Parse.Lex.cString]

theorem run_paste_bytes_spec {store : Store} (command : Parse.Cmd) (context : Context)
    (entry : entryName command = bytes "paste-buffer")
    (found : selectBuffer store (flagValue command 'b') = some buffer)
    (live : (context.pane (flagValue command 't')).target = .live) :
    let pane := context.pane (flagValue command 't')
    let sep := (flagValue command 's').getD (if has command 'r' then [10] else [13])
    let payload := sep.intercalate ((splitLines buffer.data).map
      (fun line => if has command 'S' then line else scanVis safeByte line))
    ∃ reply, run store command context = some reply ∧
      reply.pane = (if pane.inputOff then [] else if has command 'p' && pane.bracketed then
        [27, 91, 50, 48, 48, 126] ++ payload ++ [27, 91, 50, 48, 49, 126] else payload) ∧
      reply.store.records = (if has command 'd' then
        store.records.filter (fun b => b.name != buffer.name) else store.records) ∧
      reply.events = (if has command 'd' then [.deleted buffer.name] else []) := by
  dsimp only
  simp only [run, entry,
    show (bytes "paste-buffer" == bytes "set-buffer") = false from by decide +kernel,
    show (bytes "paste-buffer" == bytes "delete-buffer") = false from by decide +kernel,
    show (bytes "paste-buffer" == bytes "show-buffer") = false from by decide +kernel,
    show (bytes "paste-buffer" == bytes "save-buffer") = false from by decide +kernel,
    show (bytes "paste-buffer" == bytes "load-buffer") = false from by decide +kernel,
    show (bytes "paste-buffer" == bytes "list-buffers") = false from by decide +kernel,
    BEq.rfl, Bool.false_eq_true, ite_false, ite_true]
  obtain ⟨sent, records, events, _, _, _⟩ :=
    paste_bytes_spec found (has command 'd')
      { raw := has command 'S', bracketed := has command 'p',
        separator := (flagValue command 's').getD (if has command 'r' then [10] else [13]) }
      (context.pane (flagValue command 't')) live
  exact ⟨_, rfl, sent, records, events⟩

def exampleSet (store : Store) (name : Option Bytes) (data : Bytes)
    (context : Context := {}) (append : Bool := false) : Store :=
  (set_buffer store { name, data := some data, append } context).store

def exampleRename (store : Store) (name : Option Bytes) (destination : Bytes)
    (context : Context := {}) : Reply :=
  set_buffer store { name, rename := some destination, data := some (bytes "ignored") } context

def exampleFile (data : Bytes) : Context :=
  { readFile := fun _ => .ok data }

def exampleRows (store : Store) : List (Bytes × Bytes × BufferKind) :=
  (paste_walk store).map (fun buffer => (buffer.name, buffer.data, buffer.kind))

def exampleNamed : Store := exampleSet {} (some (bytes "n")) (bytes "x")

def exampleAutomatic : Store := exampleSet {} none (bytes "old")

def exampleMixed : Store := exampleSet exampleAutomatic (some (bytes "n")) (bytes "x")

def exampleThree : Store :=
  exampleSet (exampleSet exampleAutomatic none (bytes "y")) none (bytes "z")

def exampleSorted : Store :=
  exampleSet (exampleSet {} (some (bytes "b")) (bytes "x")) (some (bytes "a")) (bytes "y")

def exampleFormat : Format := fun variables template =>
  let value := fun name =>
    ((variables.find? (fun pair => pair.1 == bytes name)).map Prod.snd).getD []
  if template == bytes "#{buffer_name}" then value "buffer_name"
  else if template == bytes "#{buffer_full}:#{buffer_size}" then
    value "buffer_full" ++ bytes ":" ++ value "buffer_size"
  else template

set_option maxRecDepth 4096

example :
    let first := exampleSet {} none (bytes "x") {} true
    exampleRows (exampleSet first none (bytes "y") {} true) =
      [(bytes "buffer1", bytes "y", .automatic), (bytes "buffer0", bytes "x", .automatic)] := by decide +kernel

example :
    let first := exampleSet {} (some (bytes "buffer0")) (bytes "old")
    let added := exampleSet first none (bytes "x")
    (exampleRows added, added.nextIndex) =
      ([(bytes "buffer1", bytes "x", .automatic), (bytes "buffer0", bytes "old", .named)], 2) := by decide +kernel

example :
    let first := exampleSet exampleMixed none (bytes "y")
    let result := set_buffer first { data := some (bytes "z") } { limit := ⟨2, by decide⟩ }
    ((paste_walk result.store).map Buffer.name, result.events) =
      ([bytes "buffer2", bytes "buffer1", bytes "n"],
       [.deleted (bytes "buffer0"), .changed (bytes "buffer2")]) := by decide +kernel

example :
    let result := set_buffer exampleThree { data := some (bytes "w") } { limit := ⟨1, by decide⟩ }
    (exampleThree.automaticCount, result.store.automaticCount, result.events) =
      (3, 1, [.deleted (bytes "buffer0"), .deleted (bytes "buffer1"), .deleted (bytes "buffer2"),
        .changed (bytes "buffer3")]) := by decide +kernel

example :
    set_buffer exampleThree { data := some [] } { limit := ⟨1, by decide⟩ } =
      { store := exampleThree } := by decide +kernel

example :
    exampleRename exampleAutomatic (some (bytes "buffer0")) (bytes "buffer0") =
      { store := exampleAutomatic } := by decide +kernel

example :
    let result := exampleRename exampleMixed (some (bytes "buffer0")) (bytes "n") { now := 7 }
    (result.store.records, result.events) =
      ([⟨bytes "n", bytes "old", .named, 1, 0⟩],
       [.deleted (bytes "n"), .deleted (bytes "buffer0"), .changed (bytes "n")]) := by decide +kernel

example :
    let result := set_buffer exampleAutomatic
      { name := some (bytes "buffer0"), append := true, data := some (bytes "x") } { now := 7 }
    (result.store.records, result.events) =
      ([⟨bytes "buffer0", bytes "oldx", .named, 7, 1⟩],
       [.deleted (bytes "buffer0"), .changed (bytes "buffer0")]) := by decide +kernel

example :
    exampleRows (exampleSet {} (some (bytes "missing")) (bytes "x") {} true) =
      [(bytes "missing", bytes "x", .named)] := by decide +kernel

example :
    ((set_buffer {} { name := some [], data := some [] } {}).error,
     (set_buffer {} { name := some [], data := some (bytes "x") } {}).error) =
      (none, some (bytes "empty buffer name")) := by decide +kernel

example :
    let store := exampleSet {} (some (bytes "a\\b")) (bytes "x")
    (exampleRows store, paste_get_name store (bytes "a\\b")) =
      ([(bytes "a\\\\b", bytes "x", .named)], none) := by decide +kernel

example :
    (set_buffer {} { name := some (bytes "a\tb"), data := some (bytes "x") } {}).error =
      some (bytes "invalid buffer name: a\tb") := by decide +kernel

example :
    ((delete_buffer exampleNamed none).error,
     (show_buffer exampleNamed none).error,
     paste_buffer exampleNamed none false {} {}) =
      (some (bytes "no buffer"), some (bytes "no buffers"), { store := exampleNamed }) := by decide +kernel

example :
    ((delete_buffer {} (some (bytes "x"))).error,
     (save_buffer {} (some (bytes "x")) (bytes "file") false {}).error) =
      (some (bytes "unknown buffer: x"), some (bytes "no buffer x")) := by decide +kernel

example :
    (exampleRename exampleNamed (some (bytes "n")) []).error =
      some (bytes "new name is empty") := by decide +kernel

example :
    let store := (load_buffer {} (some (bytes "n")) (bytes "file") none
      (exampleFile [97, 0, 55, 10, 34, 92])).store
    (list_buffers store {} exampleFormat).lines =
      [bytes "n: 6 bytes: \"a\\0007\\n\"\\\\\""] := by decide +kernel

example :
    paste_make_sample (List.replicate 199 65 ++ [0xc3, 0xa9]) =
      List.replicate 199 65 ++ bytes "\\..." := by decide +kernel

example :
    paste_make_sample (List.replicate 199 65 ++ [9]) =
      List.replicate 199 65 ++ bytes "\\..." := by decide +kernel

example :
    paste_make_sample (List.replicate 200 65) = List.replicate 200 65 := by decide +kernel

example :
    (list_buffers exampleSorted { reverse := true, template := some (bytes "#{buffer_name}") }
      exampleFormat).lines = [bytes "a", bytes "b"] := by decide +kernel

example :
    (list_buffers exampleSorted
      { sort := some (bytes "order"), reverse := true, template := some (bytes "#{buffer_name}") }
      exampleFormat).lines = [bytes "b", bytes "a"] := by decide +kernel

example :
    (list_buffers exampleSorted
      { sort := some (bytes "SIZE"), reverse := true, template := some (bytes "#{buffer_name}") }
      exampleFormat).lines = [bytes "b", bytes "a"] := by decide +kernel

example :
    (list_buffers exampleSorted
      { sort := some (bytes "activity"), template := some (bytes "#{buffer_name}") }
      exampleFormat).lines = [bytes "a", bytes "b"] := by decide +kernel

example :
    ((list_buffers exampleNamed { template := some [], filter := some (bytes "00") } exampleFormat).lines,
     (list_buffers exampleNamed { template := some [], filter := some (bytes "0") } exampleFormat).lines) =
      ([[]], []) := by decide +kernel

example :
    let data : Bytes := [97, 0, 98, 10]
    let name := some (bytes "x")
    let store := (load_buffer {} name (bytes "file") none (exampleFile data)).store
    ((show_buffer store name).lines, (show_buffer store name .control).lines,
     (list_buffers store { template := some (bytes "#{buffer_full}:#{buffer_size}") } exampleFormat).lines,
     (save_buffer store name (bytes "-") false {}).lines) =
      ([data], [[97]], [bytes "a:4"], [data]) := by decide +kernel

example :
    let store := (load_buffer {} none (bytes "file") none
      (exampleFile [97, 0, 98, 10, 10, 27, 13, 9, 10])).store
    (paste_buffer store none false {} {}).pane = [97, 94, 64, 98, 13, 13, 94, 91, 13, 9, 13] := by decide +kernel

example :
    let store := (load_buffer {} none (bytes "file") none (exampleFile [97, 0, 10, 10, 98])).store
    (paste_buffer store none false { raw := true, bracketed := true, separator := [] }
      { bracketed := true }).pane =
        [27, 91, 50, 48, 48, 126, 97, 0, 98, 27, 91, 50, 48, 49, 126] := by decide +kernel

example :
    let store := (load_buffer {} none (bytes "file") none (exampleFile [120, 10])).store
    (paste_buffer store none false { bracketed := true, separator := [33] } {}).pane =
      [120, 33] := by decide +kernel

example :
    let result := paste_buffer exampleNamed (some (bytes "n")) true { bracketed := true }
      { inputOff := true, bracketed := true }
    (result.pane, result.store.records, result.events) =
      ([], [], [.deleted (bytes "n")]) := by decide +kernel

example :
    (paste_buffer {} (some (bytes "missing")) true {} { target := .exited }).error =
      some (bytes "target pane has exited") := by decide +kernel

example :
    (load_buffer {} (some []) (bytes "file") none (exampleFile []) =
      { store := {}, fileCompleted := true }) ∧
    (load_buffer {} (some []) (bytes "file") none (exampleFile [0])).error =
      some (bytes "empty buffer name") := by decide +kernel

theorem set_buffer_append_without_name_adds_new :
    let reply := set_buffer exampleAutomatic { data := some (bytes "x"), append := true } {}
    (paste_get_top reply.store).map Buffer.data = some (bytes "x") ∧
      (paste_get_name reply.store (bytes "buffer0")).map Buffer.data = some (bytes "old") := by
  decide +kernel

theorem paste_add_at_wrap_keeps_new_even_with_lower_order :
    let store : Store :=
      { records := [⟨bytes "older", [97], .automatic, 1, 4294967294⟩,
                    ⟨bytes "later", [98], .automatic, 2, 4294967295⟩] }
    let reply := set_buffer store { data := some [99] } { limit := ⟨2, by decide⟩, now := 3 }
    ((paste_walk reply.store).map Buffer.order, reply.events) =
      ([4294967295, 0], [.deleted (bytes "older"), .changed (bytes "buffer0")]) := by
  decide +kernel

theorem paste_rename_raw_records_move_to_head :
    let reply := exampleRename exampleSorted (some (bytes "b")) (bytes "c")
    (reply.store.records.map Buffer.name, (paste_walk reply.store).map Buffer.name) =
      ([bytes "c", bytes "a"], [bytes "a", bytes "c"]) := by
  decide +kernel

theorem paste_rename_equal_raw_spelling_can_change_name :
    let source := bytes "a\\\\b"
    let store := exampleSet {} (some (bytes "a\\b")) (bytes "x")
    let reply := exampleRename store (some source) source
    (reply.store.records.map Buffer.name, reply.events) =
      ([escapeName source], [.deleted source, .changed (escapeName source)]) := by
  decide +kernel

theorem load_buffer_read_error_resumes {store : Store} (name clipboard : Option Bytes)
    (path : Bytes) (context : Context) (error : FileError)
    (read : context.readResult (context.expandPath path) = .error error) :
    let reply := load_buffer store name path clipboard context
    reply.store = store ∧ reply.error = some error.message ∧
      reply.fileCompleted = true ∧ reply.abortsGroup = false := by
  simp [load_buffer_file, read, FileError.message, Reply.abortsGroup]

theorem save_buffer_write_error_resumes {store : Store} {name : Option Bytes} {buffer : Buffer}
    (path : Bytes) (append : Bool) (context : Context) (error : FileError)
    (found : requireForRead store name = .ok buffer)
    (write : context.writeResult ⟨context.expandPath path, append, buffer.data⟩ = .error error) :
    let reply := save_buffer store name path append context
    reply.store = store ∧ reply.error = some error.message ∧
      reply.fileCompleted = true ∧ reply.abortsGroup = false := by
  simp [save_buffer_exact path append context found, write, FileError.message, Reply.abortsGroup]

theorem show_buffer_control_sanitizes_by_width :
    let store := exampleSet {} none [0xc3, 0xa9]
    (show_buffer store none .control).lines = [[0xc3, 0xa9]] ∧
      (show_buffer store none (.controlNonUtf8 [([0xc3, 0xa9], 1)])).lines = [[95]] := by
  decide +kernel

example :
    let data := [65, 9, 0xe7, 0x95, 0x8c, 0xcc, 0x81, 0xff, 0, 66]
    let store := (load_buffer {} none (bytes "file") none (exampleFile data)).store
    let widths := [([0xe7, 0x95, 0x8c], 2), ([0xcc, 0x81], 0)]
    (show_buffer store none (.controlNonUtf8 widths)).lines = [bytes "A____"] := by
  decide +kernel

example :
    let context : Context := { allowStdio := false }
    let saved := save_buffer exampleAutomatic none (bytes "-") false context
    let loaded := load_buffer exampleAutomatic none (bytes "-") none context
    let error := some (bytes "Bad file descriptor: -")
    (saved.error, saved.fileCompleted, saved.abortsGroup, saved.lines) = (error, true, false, []) ∧
      (loaded.error, loaded.fileCompleted, loaded.abortsGroup, loaded.lines) = (error, true, false, []) :=
  by decide +kernel

example :
    let path := bytes "/nonexistent"
    let context : Context := { readFile := fun resolved => .error ⟨bytes "No such file or directory", resolved⟩ }
    let store := exampleSet {} none (bytes "ok")
    let loaded := load_buffer store none path none context
    (loaded.error, loaded.fileCompleted, loaded.abortsGroup) =
      (some (bytes "No such file or directory: /nonexistent"), true, false) ∧
      (show_buffer loaded.store none).lines = [bytes "ok"] := by
  decide +kernel

end Tmuxspec.Server.Buffers
