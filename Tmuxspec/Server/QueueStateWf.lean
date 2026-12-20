import Tmuxspec.Server.ExecQueue
import Tmuxspec.Server.QueueInvariant
import Tmuxspec.Server.AlertsThm
import Tmuxspec.Server.ClientsThm

namespace Tmuxspec.Server.Queue

open Parse (bytes)

theorem bestClient_lt (srv : Find.Server) (s : Find.Session) (i : Nat)
    (h : Find.Resolution.bestClient srv s = some i) : i < srv.clients.length := by
  unfold Find.Resolution.bestClient at h
  have inv : ∀ (xs : List (Find.Client × Nat)) (acc : Option (Find.Client × Nat)),
      (∀ p, acc = some p → p.2 < srv.clients.length) →
      (∀ p ∈ xs, p.2 < srv.clients.length) →
      ∀ p, xs.foldl (fun best (c, idx) =>
        if c.session.isSome && (s.attached == 0 || c.session == some s.id) &&
            (best.all fun (b, _) => Find.Resolution.newer c.activity b.activity)
        then some (c, idx) else best) acc = some p → p.2 < srv.clients.length := by
    intro xs
    induction xs with
    | nil => intro acc hAcc _ p hp; exact hAcc p hp
    | cons hd tl ih =>
      intro acc hAcc hMem p hp
      apply ih _ _ (fun q hq => hMem q (List.mem_cons_of_mem _ hq)) p hp
      intro q hq
      dsimp only at hq
      split at hq
      · cases hq; exact hMem hd (List.mem_cons_self ..)
      · exact hAcc q hq
  obtain ⟨pair, hFold, rfl⟩ := Option.map_eq_some_iff.mp h
  exact inv srv.clients.zipIdx none (fun _ h => by cases h)
    (fun p hp => by have hz := List.mem_zipIdx hp; omega)
    pair hFold

theorem currentClient_lt (srv : Find.Server) (ctx : Find.Context) (i : Nat)
    (h : Find.Resolution.currentClient srv ctx = some i) : i < srv.clients.length := by
  unfold Find.Resolution.currentClient at h
  cases hc : ctx.client with
  | none =>
    simp only [hc, Find.Resolution.clientAt, Option.bind_none] at h
    obtain ⟨s, _, hBest⟩ := Option.bind_eq_some_iff.mp h
    exact bestClient_lt srv s i hBest
  | some k =>
    cases hAt : Find.Resolution.clientAt srv (some k) with
    | none =>
      simp only [hc, hAt] at h
      obtain ⟨s, _, hBest⟩ := Option.bind_eq_some_iff.mp h
      exact bestClient_lt srv s i hBest
    | some c =>
      simp only [hc, hAt] at h
      split at h
      · cases h
        simp only [Find.Resolution.clientAt, Option.bind_some] at hAt
        exact match Nat.lt_or_ge i srv.clients.length with
          | .inl lt => lt
          | .inr ge => by simp [List.getElem?_eq_none ge] at hAt
      · cases hIn : Find.Resolution.insidePane srv c with
        | none =>
          simp only [hIn] at h
          obtain ⟨s, _, hBest⟩ := Option.bind_eq_some_iff.mp h
          exact bestClient_lt srv s i hBest
        | some wp =>
          simp only [hIn] at h
          obtain ⟨s, _, hBest⟩ := Option.bind_eq_some_iff.mp h
          exact bestClient_lt srv s i hBest

theorem findClient_lt (srv : Find.Server) (ctx : Find.Context) (target : Option Bytes) (i : Nat)
    (h : Find.findClient srv ctx target = some i) : i < srv.clients.length := by
  unfold Find.findClient at h
  cases target with
  | none => exact currentClient_lt srv ctx i h
  | some text =>
    dsimp only at h
    obtain ⟨pair, hFind, rfl⟩ := Option.map_eq_some_iff.mp h
    have hm := List.mem_of_find?_eq_some hFind
    have hz := List.mem_zipIdx hm
    omega

theorem toFind_clients_length (g : Given) (st : State) :
    (toFind g st).clients.length = st.clients.length :=
  List.length_map _

theorem clientAt_some_lt {st : State} {cid : Nat} {c : Client}
    (h : clientAt st (some cid) = some c) : cid < st.clients.length := by
  simp only [clientAt, Option.bind_some] at h
  exact match Nat.lt_or_ge cid st.clients.length with
    | .inl lt => lt
    | .inr ge => by simp [List.getElem?_eq_none ge] at h

theorem put_mem {α β : Type} [BEq α] [LawfulBEq α] (entries : List (α × β)) (k : α) (v : β)
    (e : α × β) (hm : e ∈ put entries k v) : e = (k, v) ∨ e ∈ entries := by
  induction entries with
  | nil => simp [put] at hm; exact Or.inl hm
  | cons pair rest ih =>
    obtain ⟨a, b⟩ := pair
    by_cases h : a = k
    · subst h
      simp only [put, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hm
      rcases hm with rfl | hRest
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hRest)
    · have hb : (a == k) = false := beq_false_of_ne h
      simp only [put, hb, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hm
      rcases hm with rfl | hRest
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hRest with rfl | hIn
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hIn)

theorem mem_items_mem_queues {q : QueueData} {k : Option Nat} {it : Item} (h : it ∈ items q k) :
    ∃ xs, (k, xs) ∈ q.queues ∧ it ∈ xs := by
  unfold items at h
  cases hg : get q.queues k with
  | none => simp [hg] at h
  | some xs =>
    simp only [hg, Option.getD_some] at h
    unfold get at hg
    obtain ⟨pair, hFind, rfl⟩ := Option.map_eq_some_iff.mp hg
    have hMem := List.mem_of_find?_eq_some hFind
    have hKey : pair.1 = k := beq_iff_eq.mp (by simpa using List.find?_some hFind)
    exact ⟨pair.2, hKey ▸ hMem, h⟩

theorem openSources_pos_iff (q : QueueData) (k : Option Nat) :
    q.openSources k > 0 ↔
      (∃ j ∈ q.jobs, sourceJobFor k j = true) ∨
      (∃ e ∈ q.queues, ∃ it ∈ e.2, sourceCallbackFor k it = true) := by
  unfold QueueData.openSources QueueData.allItems
  constructor
  · intro h
    have hOr : q.jobs.countP (sourceJobFor k) > 0 ∨
        (q.queues.flatMap Prod.snd).countP (sourceCallbackFor k) > 0 := by omega
    rcases hOr with hJ | hI
    · exact Or.inl (List.countP_pos_iff.mp hJ)
    · obtain ⟨it, hIt, hCb⟩ := List.countP_pos_iff.mp hI
      obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
      exact Or.inr ⟨e, hE, it, hIn, hCb⟩
  · intro h
    rcases h with ⟨j, hJ, hS⟩ | ⟨e, hE, it, hIn, hCb⟩
    · have : q.jobs.countP (sourceJobFor k) > 0 := List.countP_pos_iff.mpr ⟨j, hJ, hS⟩
      omega
    · have : (q.queues.flatMap Prod.snd).countP (sourceCallbackFor k) > 0 :=
        List.countP_pos_iff.mpr ⟨it, List.mem_flatMap.mpr ⟨e, hE, hIn⟩, hCb⟩
      omega

theorem commandBodies_no_sourceComplete (cmds : List Command) :
    ∀ b ∈ commandBodies cmds, ∀ o, b ≠ .callback (.sourceComplete o) := by
  cases cmds with
  | nil =>
    intro b hb o
    simp only [commandBodies, List.mem_singleton] at hb
    subst hb; intro h; cases h
  | cons c cs =>
    intro b hb o
    simp only [commandBodies, List.mem_map] at hb
    obtain ⟨_, _, rfl⟩ := hb
    intro h; cases h

theorem mkItems_client (q : QueueData) (client : Option Nat) (ctx : Nat) (bodies : List Body) :
    ∀ it ∈ (mkItems q client ctx bodies).2, it.client = client := by
  intro it hm
  unfold mkItems at hm
  obtain ⟨⟨bd, idx⟩, _, rfl⟩ := List.mem_map.mp hm
  rfl

theorem mkItems_body (q : QueueData) (client : Option Nat) (ctx : Nat) (bodies : List Body) :
    ∀ it ∈ (mkItems q client ctx bodies).2, it.body ∈ bodies := by
  intro it hm
  unfold mkItems at hm
  obtain ⟨⟨bd, idx⟩, hPair, rfl⟩ := List.mem_map.mp hm
  have hz := List.mem_zipIdx hPair
  have hLt : idx - q.nextId < bodies.length := by omega
  change bd ∈ bodies
  rw [hz.2.2]
  exact List.getElem_mem hLt

theorem mkItems_id_bounds (q : QueueData) (client : Option Nat) (ctx : Nat) (bodies : List Body) :
    ∀ it ∈ (mkItems q client ctx bodies).2, q.nextId ≤ it.id ∧ it.id < q.nextId + bodies.length := by
  intro it hm
  unfold mkItems at hm
  obtain ⟨⟨bd, idx⟩, hPair, rfl⟩ := List.mem_map.mp hm
  have hz := List.mem_zipIdx hPair
  exact ⟨hz.1, hz.2.1⟩

theorem sourceCallbackFor_eq_true (k : Option Nat) (it : Item) :
    sourceCallbackFor k it = true ↔ it.body = .callback (.sourceComplete k) := by
  unfold sourceCallbackFor
  cases hb : it.body with
  | command _ => simp
  | callback cb =>
    cases cb with
    | sourceComplete o => simp
    | _ => simp

theorem sourceJobFor_eq_true (k : Option Nat) (j : Job) :
    sourceJobFor k j = true ↔ (∃ b, j.work = .source b) ∧ j.prepared.client = k := by
  unfold sourceJobFor
  cases hw : j.work with
  | source b => simp
  | _ => simp

theorem nodup_id_unique {xs : List Item} (nd : (xs.map Item.id).Nodup)
    {a b : Item} (ha : a ∈ xs) (hb : b ∈ xs) (eq : a.id = b.id) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    obtain ⟨hNot, hRest⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact (hNot (List.mem_map.mpr ⟨b, hb', eq.symm⟩)).elim
    · exact (hNot (List.mem_map.mpr ⟨a, ha', eq⟩)).elim
    · exact ih hRest ha' hb'

theorem nodup_queue_entry_unique_aux (qs : List (Option Nat × List Item))
    (nd : ((qs.flatMap Prod.snd).map Item.id).Nodup)
    {e1 e2 : Option Nat × List Item} (h1 : e1 ∈ qs) (h2 : e2 ∈ qs)
    {it1 it2 : Item} (hi1 : it1 ∈ e1.2) (hi2 : it2 ∈ e2.2) (hId : it1.id = it2.id) :
    e1 = e2 := by
  induction qs with
  | nil => cases h1
  | cons hd tl ih =>
    simp only [List.flatMap_cons, List.map_append, List.nodup_append] at nd
    obtain ⟨_, hTlNd, hDisj⟩ := nd
    rcases List.mem_cons.mp h1 with hE1 | h1' <;> rcases List.mem_cons.mp h2 with hE2 | h2'
    · exact hE1.trans hE2.symm
    · subst hE1
      have hIn1 : it1.id ∈ e1.2.map Item.id := List.mem_map.mpr ⟨it1, hi1, rfl⟩
      have hIn2 : it1.id ∈ (tl.flatMap Prod.snd).map Item.id :=
        List.mem_map.mpr ⟨it2, List.mem_flatMap.mpr ⟨e2, h2', hi2⟩, hId.symm⟩
      exact (hDisj it1.id hIn1 it1.id hIn2 rfl).elim
    · subst hE2
      have hIn1 : it2.id ∈ e2.2.map Item.id := List.mem_map.mpr ⟨it2, hi2, rfl⟩
      have hIn2 : it2.id ∈ (tl.flatMap Prod.snd).map Item.id :=
        List.mem_map.mpr ⟨it1, List.mem_flatMap.mpr ⟨e1, h1', hi1⟩, hId⟩
      exact (hDisj it2.id hIn1 it2.id hIn2 rfl).elim
    · exact ih hTlNd h1' h2'

theorem nodup_queue_entry_unique {q : QueueData} (wf : q.WellFormed)
    {e1 e2 : Option Nat × List Item} (h1 : e1 ∈ q.queues) (h2 : e2 ∈ q.queues)
    {it1 it2 : Item} (hi1 : it1 ∈ e1.2) (hi2 : it2 ∈ e2.2) (hId : it1.id = it2.id) :
    e1 = e2 :=
  nodup_queue_entry_unique_aux q.queues wf.distinct h1 h2 hi1 hi2 hId

theorem own_of_head_distinct {q : QueueData} {key : Option Nat} {item : Item}
    (hDistinct : (q.allItems.map Item.id).Nodup) (hHead : (items q key).head? = some item)
    {cl : Option Nat} (hCl : ∀ cid, key = some cid → cl = some cid) :
    ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = item.id) → cl = some cid := by
  intro cid xs hm hex
  obtain ⟨it, hItM, hItId⟩ := hex
  obtain ⟨ys, hYs, hItemIn⟩ := mem_items_mem_queues (List.mem_of_head? hHead)
  have hEq := nodup_queue_entry_unique_aux q.queues hDistinct hm hYs hItM hItemIn hItId
  exact hCl cid (Prod.mk.inj hEq).1.symm

structure QueueClientBound (n : Nat) (q : QueueData) : Prop where
  liveQueues : ∀ cid xs, (some cid, xs) ∈ q.queues → xs ≠ [] → cid < n
  clientOwn : ∀ cid xs, (some cid, xs) ∈ q.queues → ∀ it ∈ xs, it.client = some cid
  liveOpenSources : ∀ cid, q.openSources (some cid) > 0 → cid < n
  liveBgCommands : ∀ job ∈ q.jobs, job.background = true → ∀ cmd cid,
    job.work = .commands cmd → job.prepared.targetClient = some cid → cid < n
  fgParentOwn : ∀ job ∈ q.jobs, job.background = false →
    ∀ it ∈ q.allItems, it.id = job.prepared.parent.id → job.prepared.parent.client = it.client
  fgParentLt : ∀ job ∈ q.jobs, job.background = false → job.prepared.parent.id < q.nextId

theorem QueueClientBound.mono {n m : Nat} {q : QueueData} (le : n ≤ m)
    (b : QueueClientBound n q) : QueueClientBound m q :=
  ⟨fun cid xs hm hne => Nat.lt_of_lt_of_le (b.liveQueues cid xs hm hne) le,
   b.clientOwn,
   fun cid h => Nat.lt_of_lt_of_le (b.liveOpenSources cid h) le,
   fun job hj hbg cmd cid hw ht => Nat.lt_of_lt_of_le (b.liveBgCommands job hj hbg cmd cid hw ht) le,
   b.fgParentOwn,
   b.fgParentLt⟩

theorem QueueClientBound.of_fields {n : Nat} {q1 q2 : QueueData}
    (b : QueueClientBound n q1) (hQ : q2.queues = q1.queues) (hJ : q2.jobs = q1.jobs)
    (hN : q1.nextId ≤ q2.nextId) : QueueClientBound n q2 := by
  have hOpen : ∀ k, q2.openSources k = q1.openSources k := by
    intro k; unfold QueueData.openSources QueueData.allItems; rw [hJ, hQ]
  have hAll : q2.allItems = q1.allItems := by unfold QueueData.allItems; rw [hQ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid xs hm hne; rw [hQ] at hm; exact b.liveQueues cid xs hm hne
  · intro cid xs hm it hit; rw [hQ] at hm; exact b.clientOwn cid xs hm it hit
  · intro cid h; rw [hOpen] at h; exact b.liveOpenSources cid h
  · intro job hj hbg cmd cid hw ht; rw [hJ] at hj; exact b.liveBgCommands job hj hbg cmd cid hw ht
  · intro job hj hbg it hit hid; rw [hJ] at hj; rw [hAll] at hit; exact b.fgParentOwn job hj hbg it hit hid
  · intro job hj hbg; rw [hJ] at hj; exact Nat.lt_of_lt_of_le (b.fgParentLt job hj hbg) hN

theorem QueueClientBound.of_structSame {n : Nat} {q1 q2 : QueueData}
    (b : QueueClientBound n q1) (same : StructSame q1 q2) : QueueClientBound n q2 :=
  b.of_fields same.queues same.jobs (Nat.le_of_eq same.nextId.symm)

theorem QueueClientBound.append {n : Nat} {q : QueueData} (b : QueueClientBound n q)
    (key : Option Nat) (ctx : Nat) (bodies : List Body)
    (hKey : ∀ cid, key = some cid → cid < n)
    (hSrc : ∀ bd ∈ bodies, ∀ cid, bd = .callback (.sourceComplete (some cid)) → cid < n) :
    QueueClientBound n (Queue.append q key ctx bodies) := by
  refine ⟨?_, ?_, ?_, b.liveBgCommands, ?_, ?_⟩
  · intro cid xs hm hne
    rcases put_mem q.queues key _ (some cid, xs) hm with hEq | hOld
    · cases hEq; exact hKey cid rfl
    · exact b.liveQueues cid xs hOld hne
  · intro cid xs hm it hit
    rcases put_mem q.queues key _ (some cid, xs) hm with hEq | hOld
    · cases hEq
      rcases List.mem_append.mp hit with hIn | hNew
      · obtain ⟨ys, hYs, hIt⟩ := mem_items_mem_queues hIn
        exact b.clientOwn cid ys hYs it hIt
      · exact mkItems_client q (some cid) ctx bodies it hNew
    · exact b.clientOwn cid xs hOld it hit
  · intro cid hPos
    rcases (openSources_pos_iff _ _).mp hPos with ⟨j, hJ, hS⟩ | ⟨e, hE, it, hIn, hCb⟩
    · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inl ⟨j, hJ, hS⟩))
    · rcases put_mem q.queues key _ e hE with rfl | hOld
      · rcases List.mem_append.mp hIn with hOldIt | hNewIt
        · obtain ⟨ys, hYs, hIt⟩ := mem_items_mem_queues hOldIt
          exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨(key, ys), hYs, it, hIt, hCb⟩))
        · exact hSrc it.body (mkItems_body q key ctx bodies it hNewIt) cid
            ((sourceCallbackFor_eq_true _ _).mp hCb)
      · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨e, hOld, it, hIn, hCb⟩))
  · intro job hj hbg it hIt hId
    obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
    rcases put_mem q.queues key _ e hE with rfl | hOld
    · rcases List.mem_append.mp hIn with hOldIt | hNewIt
      · obtain ⟨ys, hYs, hInY⟩ := mem_items_mem_queues hOldIt
        exact b.fgParentOwn job hj hbg it (List.mem_flatMap.mpr ⟨(key, ys), hYs, hInY⟩) hId
      · have hGe := (mkItems_id_bounds q key ctx bodies it hNewIt).1
        have hLt := b.fgParentLt job hj hbg
        omega
    · exact b.fgParentOwn job hj hbg it (List.mem_flatMap.mpr ⟨e, hOld, hIn⟩) hId
  · intro job hj hbg
    exact Nat.lt_of_lt_of_le (b.fgParentLt job hj hbg) (Nat.le_add_right _ _)

theorem QueueClientBound.insertAfter {n : Nat} {q : QueueData} (b : QueueClientBound n q)
    (anchor : Nat) (client : Option Nat) (ctx : Nat) (bodies : List Body)
    (hOwn : ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = anchor) → client = some cid)
    (hSrc : ∀ bd ∈ bodies, ∀ cid, bd = .callback (.sourceComplete (some cid)) → cid < n) :
    QueueClientBound n (Queue.insertAfter q anchor client ctx bodies).1 := by
  unfold Queue.insertAfter
  cases hFind : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none => exact b
  | some entry =>
    obtain ⟨key, list⟩ := entry
    dsimp only
    have hMem : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hFind
    have hAny : list.any (·.id == anchor) = true := by simpa using List.find?_some hFind
    obtain ⟨anc, hAncMem, hAncId⟩ := List.any_eq_true.mp hAny
    have hAncEq : anc.id = anchor := beq_iff_eq.mp hAncId
    have hNonEmpty : list ≠ [] := by intro h; rw [h] at hAncMem; cases hAncMem
    obtain ⟨a, rest, hSnd, _, hListEq⟩ := span_split_mem list anchor hAny
    let newItems := (mkItems q client ctx bodies).2
    let sp := list.span (·.id != anchor)
    let updated := sp.1 ++ sp.2.take 1 ++ newItems ++ sp.2.drop 1
    have hSplit : sp.1 ++ sp.2.take 1 ++ sp.2.drop 1 = list := by
      have hSnd' : sp.2 = a :: rest := hSnd
      rw [hSnd', hListEq]; simp [sp, List.append_assoc]
    have hMemUpdated : ∀ it ∈ updated, it ∈ list ∨ it ∈ newItems := by
      intro it hit
      rcases List.mem_append.mp hit with h1 | h3
      · rcases List.mem_append.mp h1 with h11 | h12
        · exact Or.inl (hSplit ▸ List.mem_append_left _ h11)
        · exact Or.inr h12
      · exact Or.inl (hSplit ▸ List.mem_append_right _ h3)
    refine ⟨?_, ?_, ?_, b.liveBgCommands, ?_, ?_⟩
    · intro cid xs hm hne
      rcases put_mem q.queues key updated (some cid, xs) hm with hEq | hOld
      · cases hEq; exact b.liveQueues cid list hMem hNonEmpty
      · exact b.liveQueues cid xs hOld hne
    · intro cid xs hm it hit
      rcases put_mem q.queues key updated (some cid, xs) hm with hEq | hOld
      · cases hEq
        have hCl : client = some cid := hOwn cid list hMem ⟨anc, hAncMem, hAncEq⟩
        rcases hMemUpdated it hit with hIn | hNew
        · exact b.clientOwn cid list hMem it hIn
        · rw [← hCl]; exact mkItems_client q client ctx bodies it hNew
      · exact b.clientOwn cid xs hOld it hit
    · intro cid hPos
      rcases (openSources_pos_iff _ _).mp hPos with ⟨j, hJ, hS⟩ | ⟨e, hE, it, hIn, hCb⟩
      · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inl ⟨j, hJ, hS⟩))
      · rcases put_mem q.queues key updated e hE with rfl | hOld
        · rcases hMemUpdated it hIn with hOldIt | hNewIt
          · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨(key, list), hMem, it, hOldIt, hCb⟩))
          · exact hSrc it.body (mkItems_body q client ctx bodies it hNewIt) cid
              ((sourceCallbackFor_eq_true _ _).mp hCb)
        · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨e, hOld, it, hIn, hCb⟩))
    · intro job hj hbg it hIt hId
      obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
      rcases put_mem q.queues key updated e hE with rfl | hOld
      · rcases hMemUpdated it hIn with hOldIt | hNewIt
        · exact b.fgParentOwn job hj hbg it (List.mem_flatMap.mpr ⟨(key, list), hMem, hOldIt⟩) hId
        · have hGe := (mkItems_id_bounds q client ctx bodies it hNewIt).1
          have hLt := b.fgParentLt job hj hbg
          omega
      · exact b.fgParentOwn job hj hbg it (List.mem_flatMap.mpr ⟨e, hOld, hIn⟩) hId
    · intro job hj hbg
      exact Nat.lt_of_lt_of_le (b.fgParentLt job hj hbg) (Nat.le_add_right _ _)

theorem insertAfter_idBound {q : QueueData} (hBound : ∀ it ∈ q.allItems, it.id < q.nextId)
    (anchor : Nat) (client : Option Nat) (ctx : Nat) (bodies : List Body) :
    let res := Queue.insertAfter q anchor client ctx bodies
    ∀ it ∈ res.1.allItems, it.id < res.1.nextId := by
  unfold Queue.insertAfter
  cases hFind : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none => exact hBound
  | some entry =>
    obtain ⟨key, list⟩ := entry
    dsimp only
    have hMem : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hFind
    have hAny : list.any (·.id == anchor) = true := by simpa using List.find?_some hFind
    obtain ⟨a, rest, hSnd, _, hListEq⟩ := span_split_mem list anchor hAny
    let newItems := (mkItems q client ctx bodies).2
    let sp := list.span (·.id != anchor)
    let updated := sp.1 ++ sp.2.take 1 ++ newItems ++ sp.2.drop 1
    have hSplit : sp.1 ++ sp.2.take 1 ++ sp.2.drop 1 = list := by
      have hSnd' : sp.2 = a :: rest := hSnd
      rw [hSnd', hListEq]; simp [sp, List.append_assoc]
    intro it hIt
    obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
    rcases put_mem q.queues key updated e hE with rfl | hOld
    · rcases List.mem_append.mp hIn with h1 | h3
      · rcases List.mem_append.mp h1 with h11 | h12
        · have hOrig : it ∈ list := hSplit ▸ List.mem_append_left _ h11
          exact Nat.lt_of_lt_of_le (hBound it (List.mem_flatMap.mpr ⟨(key, list), hMem, hOrig⟩))
            (Nat.le_add_right _ _)
        · exact (mkItems_id_bounds q client ctx bodies it h12).2
      · have hOrig : it ∈ list := hSplit ▸ List.mem_append_right _ h3
        exact Nat.lt_of_lt_of_le (hBound it (List.mem_flatMap.mpr ⟨(key, list), hMem, hOrig⟩))
          (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (hBound it (List.mem_flatMap.mpr ⟨e, hOld, hIn⟩))
        (Nat.le_add_right _ _)

theorem insertAfter_preserves_own {q : QueueData} (hBound : ∀ it ∈ q.allItems, it.id < q.nextId)
    (anchor : Nat) (client : Option Nat) (ctx : Nat) (bodies : List Body)
    (hOwn : ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = anchor) → client = some cid) :
    let res := Queue.insertAfter q anchor client ctx bodies
    ∀ cid xs, (some cid, xs) ∈ res.1.queues → (∃ it ∈ xs, it.id = res.2) → client = some cid := by
  unfold Queue.insertAfter
  cases hFind : q.queues.find? (fun entry => entry.2.any (·.id == anchor)) with
  | none => dsimp only; exact hOwn
  | some entry =>
    obtain ⟨key, list⟩ := entry
    dsimp only
    have hMem : (key, list) ∈ q.queues := List.mem_of_find?_eq_some hFind
    have hAny : list.any (·.id == anchor) = true := by simpa using List.find?_some hFind
    obtain ⟨anc, hAncMem, hAncId⟩ := List.any_eq_true.mp hAny
    have hAncEq : anc.id = anchor := beq_iff_eq.mp hAncId
    let newItems := (mkItems q client ctx bodies).2
    let sp := list.span (·.id != anchor)
    let updated := sp.1 ++ sp.2.take 1 ++ newItems ++ sp.2.drop 1
    intro cid xs hm hex
    obtain ⟨it, hItMem, hItId⟩ := hex
    rcases put_mem q.queues key updated (some cid, xs) hm with hEq | hOld
    · cases hEq
      exact hOwn cid list hMem ⟨anc, hAncMem, hAncEq⟩
    · cases hLast : newItems.getLast? with
      | none =>
        have hIdEq : it.id = anchor := by simpa [newItems, hLast] using hItId
        exact hOwn cid xs hOld ⟨it, hItMem, hIdEq⟩
      | some last =>
        have hIdEq : it.id = last.id := by simpa [newItems, hLast] using hItId
        have hLastMem : last ∈ newItems := List.mem_of_getLast? hLast
        have hGe : q.nextId ≤ last.id := (mkItems_id_bounds q client ctx bodies last hLastMem).1
        have hLt : it.id < q.nextId := hBound it (List.mem_flatMap.mpr ⟨(some cid, xs), hOld, hItMem⟩)
        omega

theorem QueueClientBound.setItems_subset {n : Nat} {q : QueueData} (b : QueueClientBound n q)
    (key : Option Nat) (xs : List Item) (hSub : ∀ it ∈ xs, it ∈ items q key) :
    QueueClientBound n (setItems q key xs) := by
  refine ⟨?_, ?_, ?_, b.liveBgCommands, ?_, b.fgParentLt⟩
  · intro cid ys hm hne
    rcases put_mem q.queues key xs (some cid, ys) hm with hEq | hOld
    · cases hEq
      cases xs with
      | nil => exact absurd rfl hne
      | cons hd tl =>
        obtain ⟨orig, hOrig, hIn⟩ := mem_items_mem_queues (hSub hd (List.mem_cons_self ..))
        exact b.liveQueues cid orig hOrig (by intro h; rw [h] at hIn; cases hIn)
    · exact b.liveQueues cid ys hOld hne
  · intro cid ys hm it hit
    rcases put_mem q.queues key xs (some cid, ys) hm with hEq | hOld
    · cases hEq
      obtain ⟨orig, hOrig, hIn⟩ := mem_items_mem_queues (hSub it hit)
      exact b.clientOwn cid orig hOrig it hIn
    · exact b.clientOwn cid ys hOld it hit
  · intro cid hPos
    rcases (openSources_pos_iff _ _).mp hPos with ⟨j, hJ, hS⟩ | ⟨e, hE, it, hIn, hCb⟩
    · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inl ⟨j, hJ, hS⟩))
    · rcases put_mem q.queues key xs e hE with rfl | hOld
      · obtain ⟨orig, hOrig, hIn'⟩ := mem_items_mem_queues (hSub it hIn)
        exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨(key, orig), hOrig, it, hIn', hCb⟩))
      · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨e, hOld, it, hIn, hCb⟩))
  · intro job hj hbg it hIt hId
    obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
    rcases put_mem q.queues key xs e hE with rfl | hOld
    · obtain ⟨orig, hOrig, hIn'⟩ := mem_items_mem_queues (hSub it hIn)
      exact b.fgParentOwn job hj hbg it (List.mem_flatMap.mpr ⟨(key, orig), hOrig, hIn'⟩) hId
    · exact b.fgParentOwn job hj hbg it (List.mem_flatMap.mpr ⟨e, hOld, hIn⟩) hId

theorem QueueClientBound.changePhase {n : Nat} {q : QueueData} (b : QueueClientBound n q)
    (id : Nat) (phase : Phase) : QueueClientBound n (Queue.changePhase q id phase) := by
  refine ⟨?_, ?_, ?_, b.liveBgCommands, ?_, b.fgParentLt⟩
  · intro cid xs hm hne
    obtain ⟨⟨k, orig⟩, hOrig, hEq⟩ := List.mem_map.mp hm
    cases hEq
    exact b.liveQueues cid orig hOrig (by intro h; subst h; exact hne rfl)
  · intro cid xs hm it hit
    obtain ⟨⟨k, orig⟩, hOrig, hEq⟩ := List.mem_map.mp hm
    cases hEq
    obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hit
    have hCl : (if o.id == id then { o with phase } else o).client = o.client := by split <;> rfl
    rw [hCl]; exact b.clientOwn cid orig hOrig o hO
  · intro cid hPos
    rcases (openSources_pos_iff _ _).mp hPos with ⟨j, hJ, hS⟩ | ⟨e, hE, it, hIn, hCb⟩
    · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inl ⟨j, hJ, hS⟩))
    · obtain ⟨⟨k, orig⟩, hOrig, rfl⟩ := List.mem_map.mp hE
      obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hIn
      have hBody : (if o.id == id then { o with phase } else o).body = o.body := by split <;> rfl
      have hCb' : sourceCallbackFor (some cid) o = true := by
        unfold sourceCallbackFor at hCb ⊢
        rwa [← hBody]
      exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨(k, orig), hOrig, o, hO, hCb'⟩))
  · intro job hj hbg it hIt hId
    obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
    obtain ⟨⟨k, orig⟩, hOrig, rfl⟩ := List.mem_map.mp hE
    obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hIn
    have hEqId : (if o.id == id then { o with phase } else o).id = o.id := by split <;> rfl
    have hEqCl : (if o.id == id then { o with phase } else o).client = o.client := by split <;> rfl
    rw [hEqCl]
    exact b.fgParentOwn job hj hbg o (List.mem_flatMap.mpr ⟨(k, orig), hOrig, hO⟩) (hEqId ▸ hId)

theorem QueueClientBound.continueItems {n : Nat} {q : QueueData} (b : QueueClientBound n q)
    (ids : List Nat) : QueueClientBound n (Queue.continueItems q ids) := by
  have hFold : ∀ (xs : List Nat) (d : QueueData), QueueClientBound n d →
      QueueClientBound n (xs.foldl (fun acc i => Queue.changePhase acc i .continued) d) := by
    intro xs
    induction xs with
    | nil => intro d hd; exact hd
    | cons i rest ih => intro d hd; exact ih _ (hd.changePhase i .continued)
  exact (hFold ids q b).of_fields rfl rfl (Nat.le_refl _)

theorem QueueClientBound.clientLost {n : Nat} {q : QueueData} (b : QueueClientBound n q)
    (client : Nat) : QueueClientBound n (Queue.clientLost q client) := by
  unfold Queue.clientLost clientLostChannels clientLostEvents
  dsimp only
  have b1 : QueueClientBound n { q with eventWaiters := (q.eventWaiters.partition
      fun waiter => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client)).2 } :=
    b.of_fields rfl rfl (Nat.le_refl _)
  have b2 := b1.continueItems ((q.eventWaiters.partition
      fun waiter => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client)).1.map EventWaiter.item)
  have b3 : QueueClientBound n { Queue.continueItems { q with eventWaiters := (q.eventWaiters.partition
      fun waiter => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client)).2 }
      ((q.eventWaiters.partition fun waiter => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client)).1.map EventWaiter.item) with
      channels := (Queue.continueItems { q with eventWaiters := (q.eventWaiters.partition
        fun waiter => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client)).2 }
        ((q.eventWaiters.partition fun waiter => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client)).1.map EventWaiter.item)).channels.filterMap
        fun (name, ch) =>
          let ch := ch.dropClient (Queue.continueItems { q with eventWaiters := (q.eventWaiters.partition
            fun waiter => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client)).2 }
            ((q.eventWaiters.partition fun waiter => waiter.pane.isNone && (itemAt q waiter.item).any (·.client == some client)).1.map EventWaiter.item)) client
          if emptyChannel ch then none else some (name, ch) } :=
    b2.of_fields rfl rfl (Nat.le_refl _)
  exact b3.continueItems _

theorem QueueClientBound.enqueueJob {n : Nat} {q : QueueData} (b : QueueClientBound n q)
    (prep : Prepared) (background : Bool) (work : Work)
    (hSrc : ∀ batch, work = .source batch → ∀ cid, prep.client = some cid → cid < n)
    (hBg : background = true → ∀ cmd cid, work = .commands cmd → prep.targetClient = some cid → cid < n)
    (hFgOwn : background = false → ∀ it ∈ q.allItems, it.id = prep.parent.id → prep.parent.client = it.client)
    (hFgLt : background = false → prep.parent.id < q.nextId) :
    QueueClientBound n (Queue.enqueueJob q prep background work).1 := by
  refine ⟨b.liveQueues, b.clientOwn, ?_, ?_, ?_, ?_⟩
  · intro cid hPos
    rcases (openSources_pos_iff _ _).mp hPos with ⟨j, hJ, hS⟩ | ⟨e, hE, it, hIn, hCb⟩
    · rcases List.mem_append.mp hJ with hOld | hNew
      · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inl ⟨j, hOld, hS⟩))
      · simp only [List.mem_singleton] at hNew; subst hNew
        obtain ⟨⟨batch, hW⟩, hCl⟩ := (sourceJobFor_eq_true _ _).mp hS
        exact hSrc batch hW cid hCl
    · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨e, hE, it, hIn, hCb⟩))
  · intro job hJ hbg cmd cid hW hT
    rcases List.mem_append.mp hJ with hOld | hNew
    · exact b.liveBgCommands job hOld hbg cmd cid hW hT
    · simp only [List.mem_singleton] at hNew; subst hNew
      exact hBg hbg cmd cid hW hT
  · intro job hJ hbg it hIt hId
    rcases List.mem_append.mp hJ with hOld | hNew
    · exact b.fgParentOwn job hOld hbg it hIt hId
    · simp only [List.mem_singleton] at hNew; subst hNew
      exact hFgOwn hbg it hIt hId
  · intro job hJ hbg
    rcases List.mem_append.mp hJ with hOld | hNew
    · exact Nat.lt_of_lt_of_le (b.fgParentLt job hOld hbg) (Nat.le_succ _)
    · simp only [List.mem_singleton] at hNew; subst hNew
      exact Nat.lt_of_lt_of_le (hFgLt hbg) (Nat.le_succ _)

theorem QueueClientBound.filterJobs {n : Nat} {q : QueueData} (b : QueueClientBound n q)
    (pred : Job → Bool) : QueueClientBound n { q with jobs := q.jobs.filter pred } := by
  refine ⟨b.liveQueues, b.clientOwn, ?_, ?_, ?_, ?_⟩
  · intro cid hPos
    rcases (openSources_pos_iff _ _).mp hPos with ⟨j, hJ, hS⟩ | ⟨e, hE, it, hIn, hCb⟩
    · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inl ⟨j, (List.mem_filter.mp hJ).1, hS⟩))
    · exact b.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨e, hE, it, hIn, hCb⟩))
  · intro job hJ hbg cmd cid hW hT
    exact b.liveBgCommands job (List.mem_filter.mp hJ).1 hbg cmd cid hW hT
  · intro job hJ hbg it hIt hId
    exact b.fgParentOwn job (List.mem_filter.mp hJ).1 hbg it hIt hId
  · intro job hJ hbg
    exact b.fgParentLt job (List.mem_filter.mp hJ).1 hbg

theorem except_bind_ok {e : Except ε α} {f : α → Except ε β} {b : β}
    (h : (e >>= f) = .ok b) : ∃ a, e = .ok a ∧ f a = .ok b := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem foldlM_ok_inv {P : σ → Prop} (f : σ → α → Except ε σ)
    (step : ∀ s a s', P s → f s a = .ok s' → P s') :
    ∀ (xs : List α) (s out : σ), P s → xs.foldlM f s = .ok out → P out := by
  intro xs
  induction xs with
  | nil => intro s out hp h; cases h; exact hp
  | cons a rest ih =>
    intro s out hp h
    obtain ⟨mid, h1, h2⟩ := except_bind_ok h
    exact ih mid out (step s a mid hp h1) h2

theorem QueueClientBound.insertHook {n : Nat} {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {name : Bytes} {target : Option Find.FindState} {client : Option Nat}
    (b : QueueClientBound n q) (hBound : ∀ it ∈ q.allItems, it.id < q.nextId)
    (hOwn : ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = prep.parent.id) → client = some cid)
    (ran : Queue.insertHook p st q prep name target client = .ok out) :
    QueueClientBound n out ∧ ∀ it ∈ out.allItems, it.id < out.nextId := by
  unfold Queue.insertHook at ran
  dsimp only at ran
  split at ran
  · cases ran; exact ⟨b, hBound⟩
  · cases hOpt : hookOption st ((target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {}) name with
    | none => simp only [hOpt, Pure.pure, Except.pure, Except.ok.injEq] at ran; subst ran; exact ⟨b, hBound⟩
    | some located =>
      obtain ⟨owner, entry⟩ := located
      simp only [hOpt] at ran
      let q1 := trackHook p q owner name
      have hS1 : StructSame q q1 := trackHook_structSame p q owner name
      have b1 : QueueClientBound n q1 := b.of_structSame hS1
      have hb1 : ∀ it ∈ q1.allItems, it.id < q1.nextId := by
        intro it hm
        have hAll : q1.allItems = q.allItems := by unfold QueueData.allItems; rw [hS1.queues]
        rw [hAll] at hm; rw [hS1.nextId]; exact hBound it hm
      let fc := freshContext q1
        { current := validCurrent (toFind p.given st) ((target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {})
          savedTarget := if p.literalCaller then saveContextTarget st (validCurrent (toFind p.given st) ((target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {})) else none
          noHooks := true
          formats := hookFormats name prep.command
          commandLine := (contextAt q prep.parent.context).commandLine }
      have b2 : QueueClientBound n fc.1 := b1.of_fields rfl rfl (Nat.le_succ _)
      have hb2 : ∀ it ∈ fc.1.allItems, it.id < fc.1.nextId := fun it hm =>
        Nat.lt_of_lt_of_le (hb1 it hm) (Nat.le_succ _)
      have hOwn2 : ∀ cid xs, (some cid, xs) ∈ fc.1.queues → (∃ it ∈ xs, it.id = prep.parent.id) → client = some cid := by
        intro cid xs hm
        have hQ : fc.1.queues = q.queues := hS1.queues
        rw [hQ] at hm; exact hOwn cid xs hm
      obtain ⟨res, hFold, hRet⟩ := except_bind_ok ran
      cases hRet
      have hInv : QueueClientBound n res.1 ∧
          (∀ it ∈ res.1.allItems, it.id < res.1.nextId) ∧
          (∀ cid xs, (some cid, xs) ∈ res.1.queues → (∃ it ∈ xs, it.id = res.2) → client = some cid) := by
        refine foldlM_ok_inv
          (P := fun (acc : QueueData × Nat) =>
            QueueClientBound n acc.1 ∧
            (∀ it ∈ acc.1.allItems, it.id < acc.1.nextId) ∧
            (∀ cid xs, (some cid, xs) ∈ acc.1.queues → (∃ it ∈ xs, it.id = acc.2) → client = some cid))
          _ ?_ _ (fc.1, prep.parent.id) res ⟨b2, hb2, hOwn2⟩ hFold
        intro acc pair mid hAcc hStep
        obtain ⟨qd, tail⟩ := acc
        obtain ⟨bQd, hbQd, hOwnQd⟩ := hAcc
        cases hPair : pair with
        | mk pk pv =>
          cases pk with
          | text _ => simp only [hPair] at hStep; cases hStep
          | index index =>
            cases pv with
            | string _ | number _ => simp only [hPair] at hStep; cases hStep
            | command text =>
              simp only [hPair] at hStep
              split at hStep
              · next cmds _ =>
                cases hStep
                refine ⟨bQd.insertAfter tail client fc.2 (commandBodies cmds) hOwnQd
                    (fun bd hbd _ heq => (commandBodies_no_sourceComplete cmds bd hbd _ heq).elim),
                  insertAfter_idBound hbQd tail client fc.2 (commandBodies cmds),
                  insertAfter_preserves_own hbQd tail client fc.2 (commandBodies cmds) hOwnQd⟩
              · let curI := (target.orElse fun _ => Find.Resolution.fromNothing (toFind p.given st) {}).getD {}
                let pcI := { p.parseContext st { client := client, current := curI } curI with
                  flags := { oneGroup := true, noAlias := true, parseOnly := true } }
                have hPS := parseInto_structSame p pcI qd false text
                cases hPr : parseInto p pcI qd false text with
                | mk qPr prPair =>
                  obtain ⟨resI, _⟩ := prPair
                  have hPS' : StructSame qd qPr := by rw [hPr] at hPS; exact hPS
                  have bPr : QueueClientBound n qPr := bQd.of_structSame hPS'
                  have hbPr : ∀ it ∈ qPr.allItems, it.id < qPr.nextId := by
                    intro it hm
                    have hAll : qPr.allItems = qd.allItems := by
                      unfold QueueData.allItems; rw [hPS'.queues]
                    rw [hAll] at hm; rw [hPS'.nextId]; exact hbQd it hm
                  have hOwnPr : ∀ cid xs, (some cid, xs) ∈ qPr.queues → (∃ it ∈ xs, it.id = tail) → client = some cid := by
                    intro cid xs hm; rw [hPS'.queues] at hm; exact hOwnQd cid xs hm
                  have hStep2 : (match (parseInto p pcI qd false text).2.1 with
                      | .error _ => Except.error (bytes "stored hook command list unavailable")
                      | .ok cmds => Except.ok (Queue.insertAfter (parseInto p pcI qd false text).1 tail client fc.2 (commandBodies cmds))) = Except.ok mid := hStep
                  rw [hPr] at hStep2
                  dsimp only at hStep2
                  cases resI with
                  | error _ => cases hStep2
                  | ok cmds =>
                    simp only [Except.ok.injEq] at hStep2
                    cases hStep2
                    refine ⟨bPr.insertAfter tail client fc.2 (commandBodies cmds) hOwnPr
                        (fun bd hbd _ heq => (commandBodies_no_sourceComplete cmds bd hbd _ heq).elim),
                      insertAfter_idBound hbPr tail client fc.2 (commandBodies cmds),
                      insertAfter_preserves_own hbPr tail client fc.2 (commandBodies cmds) hOwnPr⟩
      exact ⟨hInv.1, hInv.2.1⟩

theorem QueueClientBound.enqueueHook {n : Nat} {p : Params} {st : State} {q out : QueueData}
    {name : Bytes} {target : Find.FindState} {formats : Hooks.Fields}
    {anchor : Option Item} {onlyOwner : Option Options.Node} {expandText : Bool}
    (b : QueueClientBound n q) (hBound : ∀ it ∈ q.allItems, it.id < q.nextId)
    (hAnchor : ∀ a, anchor = some a → ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = a.id) → a.client = some cid)
    (ran : Queue.enqueueHook p st q name target formats anchor onlyOwner expandText = .ok out) :
    QueueClientBound n out ∧ ∀ it ∈ out.allItems, it.id < out.nextId := by
  unfold Queue.enqueueHook at ran
  dsimp only at ran
  have hMain : ∀ (located : Options.Located),
      (let (owner, entry) := located
       let q1 := countHook p q owner name
       let current := validCurrent (toFind p.given st) (Hooks.recover p.given st target)
       let globalHook := anchor.all (fun (item : Item) => (contextAt q1 item.context).globalHook)
       let commandLine := anchor.any (fun (item : Item) => (contextAt q1 item.context).commandLine)
       let savedTarget := saveContextTarget st current
       let (q2, ctx) := freshContext q1 { current, savedTarget, noHooks := true, formats, globalHook, commandLine }
       let client := anchor.bind Item.client
       let inv : Invocation := { client, current }
       let parseCtx := p.parseContext st inv current
       let flags := if Options.isUser name then { parseCtx.flags with oneGroup := true }
         else { oneGroup := true, noAlias := true, parseOnly := true }
       let parseCtx := { parseCtx with flags }
       ((hookEntryValues entry).foldlM (fun (q, tail) (index, text) => do
         let text ← if expandText then
           match p.expand p.given st q inv current formats text with
           | none => Except.error (bytes "hook monitor command expansion")
           | some expanded => Except.ok expanded
         else Except.ok text
         let (q, result) : QueueData × Except Bytes (List Command) :=
           match if expandText then none else p.hookCommands st owner name index text with
           | some cmds => (q, Except.ok cmds)
           | none =>
             let (q, result, _) := parseInto p parseCtx q false text
             (q, result)
         match result with
         | .error _ =>
           if Options.isUser name then return (q, tail)
           else throw (bytes "stored hook command list unavailable")
         | .ok cmds =>
           match tail with
           | none => return (Queue.append q none ctx (commandBodies cmds), none)
           | some id =>
             let (q, id) := Queue.insertAfter q id client ctx (commandBodies cmds)
             return (q, some id))
         (q2, anchor.map Item.id)).bind fun (q3, _) => Except.ok q3) = .ok out →
      QueueClientBound n out ∧ ∀ it ∈ out.allItems, it.id < out.nextId := by
    intro located hRan
    obtain ⟨owner, entry⟩ := located
    dsimp only at hRan
    let q1 := countHook p q owner name
    let fc := freshContext q1
      { current := validCurrent (toFind p.given st) (Hooks.recover p.given st target)
        savedTarget := saveContextTarget st (validCurrent (toFind p.given st) (Hooks.recover p.given st target))
        noHooks := true
        formats := formats
        globalHook := anchor.all (fun item => (contextAt q1 item.context).globalHook)
        commandLine := anchor.any (fun item => (contextAt q1 item.context).commandLine) }
    have b2 : QueueClientBound n fc.1 := b.of_fields rfl rfl (Nat.le_succ _)
    have hb2 : ∀ it ∈ fc.1.allItems, it.id < fc.1.nextId := fun it hm =>
      Nat.lt_of_lt_of_le (hBound it hm) (Nat.le_succ _)
    obtain ⟨res, hFold, hRet⟩ := except_bind_ok hRan
    cases hRet
    let client := anchor.bind Item.client
    let current := validCurrent (toFind p.given st) (Hooks.recover p.given st target)
    let inv : Invocation := { client, current }
    let baseParseCtx := p.parseContext st inv current
    let parseFlags := if Options.isUser name then { baseParseCtx.flags with oneGroup := true }
      else { oneGroup := true, noAlias := true, parseOnly := true }
    let parseCtx := { baseParseCtx with flags := parseFlags }
    have hInv : QueueClientBound n res.1 ∧
        (∀ it ∈ res.1.allItems, it.id < res.1.nextId) ∧
        (∀ id, res.2 = some id → ∀ cid xs, (some cid, xs) ∈ res.1.queues →
          (∃ it ∈ xs, it.id = id) → client = some cid) := by
      refine foldlM_ok_inv
        (P := fun (acc : QueueData × Option Nat) =>
          QueueClientBound n acc.1 ∧
          (∀ it ∈ acc.1.allItems, it.id < acc.1.nextId) ∧
          (∀ id, acc.2 = some id → ∀ cid xs, (some cid, xs) ∈ acc.1.queues →
            (∃ it ∈ xs, it.id = id) → client = some cid))
        _ ?_ (hookEntryValues entry) (fc.1, anchor.map Item.id) res
        ⟨b2, hb2, fun id hid cid xs hm hex => by
          cases hA : anchor with
          | none => simp [hA] at hid
          | some a =>
            simp only [hA, Option.map_some, Option.some.injEq] at hid
            subst hid
            have hClEq : client = a.client := by simp [client, hA]
            rw [hClEq]
            exact hAnchor a hA cid xs hm hex⟩
        hFold
      intro acc pair mid hAcc hStep
      obtain ⟨qd, tail⟩ := acc
      obtain ⟨bQd, hbQd, hTail⟩ := hAcc
      obtain ⟨index, text⟩ := pair
      dsimp only at hStep
      have hResStep : ∀ (q' : QueueData) (res : Except Bytes (List Command)),
          StructSame qd q' →
          (match res with
          | .error _ => if Options.isUser name then Except.ok (q', tail) else Except.error (bytes "stored hook command list unavailable")
          | .ok cmds =>
            match tail with
            | none => Except.ok (Queue.append q' none fc.2 (commandBodies cmds), none)
            | some id =>
              Except.ok ((Queue.insertAfter q' id client fc.2 (commandBodies cmds)).1,
                some (Queue.insertAfter q' id client fc.2 (commandBodies cmds)).2)) = Except.ok mid →
          QueueClientBound n mid.1 ∧
          (∀ it ∈ mid.1.allItems, it.id < mid.1.nextId) ∧
          (∀ id, mid.2 = some id → ∀ cid xs, (some cid, xs) ∈ mid.1.queues →
            (∃ it ∈ xs, it.id = id) → client = some cid) := by
        intro q' res hSame hAfterExp
        have bP : QueueClientBound n q' := bQd.of_structSame hSame
        have hbP : ∀ it ∈ q'.allItems, it.id < q'.nextId := by
          intro it hm
          have hAll : q'.allItems = qd.allItems := by unfold QueueData.allItems; rw [hSame.queues]
          rw [hAll] at hm; rw [hSame.nextId]; exact hbQd it hm
        have hTailP : ∀ id, tail = some id → ∀ cid xs, (some cid, xs) ∈ q'.queues →
            (∃ it ∈ xs, it.id = id) → client = some cid := by
          intro id hid cid xs hm; rw [hSame.queues] at hm; exact hTail id hid cid xs hm
        cases res with
        | error msg =>
          cases hU : Options.isUser name with
          | false => simp [hU] at hAfterExp
          | true =>
            simp only [hU, ↓reduceIte, Except.ok.injEq] at hAfterExp
            cases hAfterExp; exact ⟨bP, hbP, hTailP⟩
        | ok cmds =>
          cases tail with
          | none =>
            simp only [Except.ok.injEq] at hAfterExp
            cases hAfterExp
            refine ⟨bP.append none fc.2 (commandBodies cmds) (fun _ h => by cases h)
                (fun bd hbd _ heq => (commandBodies_no_sourceComplete cmds bd hbd _ heq).elim),
              ?_, fun _ h => by cases h⟩
            intro it hIt
            obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
            rcases put_mem q'.queues none _ e hE with rfl | hOld
            · rcases List.mem_append.mp hIn with hOldIt | hNewIt
              · obtain ⟨ys, hYs, hInY⟩ := mem_items_mem_queues hOldIt
                exact Nat.lt_of_lt_of_le (hbP it (List.mem_flatMap.mpr ⟨(none, ys), hYs, hInY⟩))
                  (Nat.le_add_right _ _)
              · exact (mkItems_id_bounds q' none fc.2 (commandBodies cmds) it hNewIt).2
            · exact Nat.lt_of_lt_of_le (hbP it (List.mem_flatMap.mpr ⟨e, hOld, hIn⟩))
                (Nat.le_add_right _ _)
          | some id =>
            simp only [Except.ok.injEq] at hAfterExp
            cases hAfterExp
            have hOwnId := hTailP id rfl
            refine ⟨bP.insertAfter id client fc.2 (commandBodies cmds) hOwnId
                (fun bd hbd _ heq => (commandBodies_no_sourceComplete cmds bd hbd _ heq).elim),
              insertAfter_idBound hbP id client fc.2 (commandBodies cmds),
              fun id' hid' => by
                cases hid'
                exact insertAfter_preserves_own hbP id client fc.2 (commandBodies cmds) hOwnId⟩
      cases hExpFlag : expandText with
      | false =>
        simp only [hExpFlag, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hStep
        cases hHc : p.hookCommands st owner name index text with
        | some cmds =>
          simp only [hHc] at hStep
          exact hResStep qd (.ok cmds) (StructSame.refl qd) (by cases tail <;> exact hStep)
        | none =>
          simp only [hHc] at hStep
          split at hStep
          · exact hResStep _ (.error []) (parseInto_structSame p parseCtx qd false text) hStep
          · exact hResStep _ (.ok _) (parseInto_structSame p parseCtx qd false text) (by cases tail <;> exact hStep)
      | true =>
        simp only [hExpFlag, ↓reduceIte] at hStep
        cases hE : p.expand p.given st qd inv current formats text with
        | none =>
          have hE' : p.expand p.given st qd { client := anchor.bind Item.client, current := validCurrent (toFind p.given st) (Hooks.recover p.given st target) }
              (validCurrent (toFind p.given st) (Hooks.recover p.given st target)) formats text = none := hE
          simp [hE', Bind.bind, Except.bind] at hStep
        | some expanded =>
          have hE' : p.expand p.given st qd { client := anchor.bind Item.client, current := validCurrent (toFind p.given st) (Hooks.recover p.given st target) }
              (validCurrent (toFind p.given st) (Hooks.recover p.given st target)) formats text = some expanded := hE
          simp only [hE', Bind.bind, Except.bind, Pure.pure, Except.pure] at hStep
          split at hStep
          · exact hResStep _ (.error []) (parseInto_structSame p parseCtx qd false expanded) hStep
          · exact hResStep _ (.ok _) (parseInto_structSame p parseCtx qd false expanded) (by cases tail <;> exact hStep)
    exact ⟨hInv.1, hInv.2.1⟩
  cases onlyOwner with
  | none =>
    dsimp only at ran
    cases hEntry : hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st target)) name with
    | none => simp only [hEntry, Pure.pure, Except.pure, Except.ok.injEq] at ran; cases ran; exact ⟨b, hBound⟩
    | some located =>
      simp only [hEntry] at ran
      exact hMain located ran
  | some owner =>
    dsimp only at ran
    cases hEntry : Options.options_get_only Options.catalog st.options owner name with
    | none => simp only [hEntry, Pure.pure, Except.pure, Except.ok.injEq] at ran; cases ran; exact ⟨b, hBound⟩
    | some located =>
      simp only [hEntry] at ran
      exact hMain located ran

theorem QueueClientBound.foldl_print {n : Nat} {st : State} {q : QueueData} {cl : Option Nat}
    {xs : List α} {f : α → Bytes} (b : QueueClientBound n q) :
    QueueClientBound n (xs.foldl (fun acc x => print st acc cl (f x)) q) := by
  induction xs generalizing q with
  | nil => exact b
  | cons x rest ih => exact ih (b.of_structSame (print_structSame st q cl (f x)))

theorem QueueClientBound.foldl_print_state {n : Nat} {st : State} {q : QueueData} {cl : Option Nat}
    {xs : List α} {f : QueueData → α → Bytes} (b : QueueClientBound n q) :
    QueueClientBound n (xs.foldl (fun acc x => print st acc cl (f acc x)) q) := by
  induction xs generalizing q with
  | nil => exact b
  | cons x rest ih => exact ih (b.of_structSame (print_structSame st q cl (f q x)))

theorem foldl_print_idBound {st : State} {q : QueueData} {cl : Option Nat}
    {xs : List α} {f : α → Bytes} (hB : ∀ it ∈ q.allItems, it.id < q.nextId) :
    let res := xs.foldl (fun acc x => print st acc cl (f x)) q
    ∀ it ∈ res.allItems, it.id < res.nextId := by
  induction xs generalizing q with
  | nil => exact hB
  | cons x rest ih =>
    apply ih
    have hS := print_structSame st q cl (f x)
    intro it hm
    have hAll : (print st q cl (f x)).allItems = q.allItems := by unfold QueueData.allItems; rw [hS.queues]
    rw [hAll] at hm; rw [hS.nextId]; exact hB it hm

theorem changePhase_idBound {q : QueueData} (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (id : Nat) (ph : Phase) :
    ∀ it ∈ (Queue.changePhase q id ph).allItems, it.id < (Queue.changePhase q id ph).nextId := by
  intro it hm
  have hMap : (Queue.changePhase q id ph).allItems =
      q.allItems.map fun o => if o.id == id then { o with phase := ph } else o := by
    simp [Queue.changePhase, QueueData.allItems, List.flatMap_map, List.map_flatMap]
  rw [hMap] at hm
  obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hm
  have hId : (if o.id == id then { o with phase := ph } else o).id = o.id := by split <;> rfl
  rw [hId]; exact hB o hO

theorem continueItems_idBound {q : QueueData} (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (ids : List Nat) :
    ∀ it ∈ (Queue.continueItems q ids).allItems, it.id < (Queue.continueItems q ids).nextId := by
  have hFold : ∀ (xs : List Nat) (d : QueueData), (∀ it ∈ d.allItems, it.id < d.nextId) →
      ∀ it ∈ (xs.foldl (fun acc i => Queue.changePhase acc i .continued) d).allItems,
        it.id < (xs.foldl (fun acc i => Queue.changePhase acc i .continued) d).nextId := by
    intro xs
    induction xs with
    | nil => intro d hd; exact hd
    | cons i rest ih => intro d hd; exact ih _ (changePhase_idBound hd i .continued)
  exact hFold ids q hB

theorem QueueClientBound.notifyEventWaiters {n : Nat} {p : Params} {st : State} {q out : QueueData}
    {ev : Hooks.Payload} (b : QueueClientBound n q) (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (ran : Queue.notifyEventWaiters p st q ev = .ok out) :
    QueueClientBound n out ∧ ∀ it ∈ out.allItems, it.id < out.nextId := by
  unfold Queue.notifyEventWaiters at ran
  obtain ⟨res, hFold, hRet⟩ := except_bind_ok ran
  cases hRet
  have hInv := foldlM_ok_inv
    (P := fun (acc : QueueData × List EventWaiter) =>
      QueueClientBound n acc.1 ∧ ∀ it ∈ acc.1.allItems, it.id < acc.1.nextId)
    _ (fun acc w mid hAcc hStep => by
      obtain ⟨qd, kept⟩ := acc
      obtain ⟨bQd, hbQd⟩ := hAcc
      dsimp only at hStep
      split at hStep
      · cases hStep; exact ⟨bQd, hbQd⟩
      · have bP : QueueClientBound n (if w.verbose = true then (eventPrintFields ev).foldl
            (fun q pair => print st q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd
            else qd) := by
          split
          · exact bQd.foldl_print
          · exact bQd
        have hbP : ∀ it ∈ (if w.verbose = true then (eventPrintFields ev).foldl
            (fun q pair => print st q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd
            else qd).allItems, it.id < (if w.verbose = true then (eventPrintFields ev).foldl
            (fun q pair => print st q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd
            else qd).nextId := by
          split
          · exact foldl_print_idBound hbQd
          · exact hbQd
        cases hWf : w.filter with
        | none =>
          simp only [hWf, Pure.pure, Except.pure, Except.ok.injEq] at hStep
          cases hStep
          exact ⟨bP.continueItems [w.item], continueItems_idBound hbP [w.item]⟩
        | some template =>
          simp only [hWf] at hStep
          split at hStep
          · cases hStep
          · next expanded _ =>
            cases hAcc : (!expanded.isEmpty && expanded != [48]) with
            | true =>
              simp only [hAcc, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
              cases hStep
              exact ⟨bP.continueItems [w.item], continueItems_idBound hbP [w.item]⟩
            | false =>
              simp only [hAcc, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
              cases hStep
              exact ⟨bP, hbP⟩)
    q.eventWaiters (q, []) res ⟨b, hB⟩ hFold
  exact ⟨hInv.1.of_fields rfl rfl (Nat.le_refl _), hInv.2⟩

theorem QueueClientBound.enqueueEvent {n : Nat} {p : Params} {st : State} {q out : QueueData}
    {ev : Hooks.Payload} {hooks : Bool} (b : QueueClientBound n q)
    (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (ran : Queue.enqueueEvent p st q ev hooks = .ok out) :
    QueueClientBound n out ∧ ∀ it ∈ out.allItems, it.id < out.nextId := by
  unfold Queue.enqueueEvent at ran
  dsimp only at ran
  split at ran
  · obtain ⟨mid, h1, h2⟩ := except_bind_ok ran
    obtain ⟨bM, hbM⟩ := b.enqueueHook hB (fun _ h => by cases h) h1
    exact bM.notifyEventWaiters hbM h2
  · exact b.notifyEventWaiters hB ran

theorem QueueClientBound.enqueueEvents {n : Nat} {p : Params} {st : State}
    {evs : List Hooks.Payload} {q out : QueueData} {hooks : Bool}
    (b : QueueClientBound n q) (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (ran : evs.foldlM (fun data event => Queue.enqueueEvent p st data event hooks) q = .ok out) :
    QueueClientBound n out ∧ ∀ it ∈ out.allItems, it.id < out.nextId :=
  foldlM_ok_inv
    (P := fun d => QueueClientBound n d ∧ ∀ it ∈ d.allItems, it.id < d.nextId)
    _ (fun d ev _ hd hStep => hd.1.enqueueEvent hd.2 hStep) evs q out ⟨b, hB⟩ ran

theorem QueueClientBound.fireCommandHook {n : Nat} {p : Params} {st : State} {q out : QueueData}
    {prep : Prepared} {name : Bytes} {target : Option Find.FindState} {client : Option Nat}
    (b : QueueClientBound n q) (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (hOwn : ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = prep.parent.id) → client = some cid)
    (ran : Queue.fireCommandHook p st q prep name target client = .ok out) :
    QueueClientBound n out ∧ ∀ it ∈ out.allItems, it.id < out.nextId := by
  unfold Queue.fireCommandHook at ran
  obtain ⟨mid, h1, h2⟩ := except_bind_ok ran
  obtain ⟨bM, hbM⟩ := b.insertHook hB hOwn h1
  split at h2
  · cases h2; exact ⟨bM, hbM⟩
  · exact bM.notifyEventWaiters hbM h2

theorem QueueClientBound.postAlerts {n : Nat} {p : Params} {q next : QState} {eff : Alerts.Effect}
    (b : QueueClientBound n q.queue) (hB : ∀ it ∈ q.queue.allItems, it.id < q.queue.nextId)
    (ran : Queue.postAlerts p q eff = .ok next) :
    QueueClientBound n next.queue ∧ ∀ it ∈ next.queue.allItems, it.id < next.queue.nextId := by
  unfold Queue.postAlerts at ran
  obtain ⟨data, hF, hRet⟩ := except_bind_ok ran
  cases hRet
  let d0 : QueueData := { q.queue with alerts := eff.timers }
  let d1 := eff.presentation.foldl presentAlert d0
  have hS : StructSame q.queue d1 :=
    (⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ : StructSame q.queue d0).trans
      (foldl_structSame eff.presentation presentAlert d0 presentAlert_structSame)
  have hb1 : ∀ it ∈ d1.allItems, it.id < d1.nextId := by
    intro it hm
    have hAll : d1.allItems = q.queue.allItems := by unfold QueueData.allItems; rw [hS.queues]
    rw [hAll] at hm; rw [hS.nextId]; exact hB it hm
  exact (b.of_structSame hS).enqueueEvents hb1 hF

theorem QueueClientBound.sampleMonitor {n : Nat} {p : Params} {st : State} {q : QueueData}
    {mon : Hooks.Monitor} {out : QueueData × Hooks.Monitor}
    (b : QueueClientBound n q) (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (ran : Queue.sampleMonitor p st q mon = .ok out) :
    QueueClientBound n out.1 ∧ ∀ it ∈ out.1.allItems, it.id < out.1.nextId := by
  unfold Queue.sampleMonitor at ran
  dsimp only at ran
  split at ran
  · cases ran; exact ⟨b, hB⟩
  · obtain ⟨res, hFold, hRet⟩ := except_bind_ok ran
    cases hRet
    exact foldlM_ok_inv
      (P := fun (acc : QueueData × Hooks.Count × List (Find.FindState × Bytes)) =>
        QueueClientBound n acc.1 ∧ ∀ it ∈ acc.1.allItems, it.id < acc.1.nextId)
      _ (fun acc t mid hAcc hStep => by
        obtain ⟨qd, count, values⟩ := acc
        obtain ⟨bQd, hbQd⟩ := hAcc
        dsimp only at hStep
        cases hExp : p.expand p.given st qd { current := t } t [] mon.spec.template with
        | none => simp [hExp] at hStep
        | some val =>
          simp only [hExp] at hStep
          split at hStep
          · obtain ⟨q1, h1, hAfter1⟩ := except_bind_ok hStep
            obtain ⟨q2, h2, hAfter2⟩ := except_bind_ok hAfter1
            cases hAfter2
            obtain ⟨b1, hb1⟩ := bQd.enqueueHook hbQd (fun _ h => by cases h) h1
            exact b1.notifyEventWaiters hb1 h2
          · cases hStep; exact ⟨bQd, hbQd⟩)
      _ _ res ⟨b, hB⟩ hFold

theorem QueueClientBound.sampleMonitors {n : Nat} {p : Params} {st : State} {q out : QueueData}
    (b : QueueClientBound n q) (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (ran : Queue.sampleMonitors p st q = .ok out) :
    QueueClientBound n out ∧ ∀ it ∈ out.allItems, it.id < out.nextId := by
  unfold Queue.sampleMonitors at ran
  obtain ⟨res, hFold, hRet⟩ := except_bind_ok ran
  cases hRet
  have hInv : QueueClientBound n res.1 ∧ ∀ it ∈ res.1.allItems, it.id < res.1.nextId := by
    refine foldlM_ok_inv
      (P := fun (acc : QueueData × List Hooks.Monitor) =>
        QueueClientBound n acc.1 ∧ ∀ it ∈ acc.1.allItems, it.id < acc.1.nextId)
      _ ?_ _ (q, []) res ⟨b, hB⟩ hFold
    intro acc m mid hAcc hStep
    obtain ⟨qd, samples⟩ := acc
    obtain ⟨pair, h1, hRet1⟩ := except_bind_ok hStep
    cases hRet1
    exact hAcc.1.sampleMonitor hAcc.2 h1
  exact ⟨hInv.1.of_fields rfl rfl (Nat.le_refl _), hInv.2⟩

theorem QueueClientBound.submitEvents {n : Nat} {p : Params} {q next : QState}
    {evs : List Hooks.Payload} (b : QueueClientBound n q.queue)
    (hB : ∀ it ∈ q.queue.allItems, it.id < q.queue.nextId)
    (ran : Queue.submitEvents p q evs = .ok next) :
    QueueClientBound n next.queue := by
  unfold Queue.submitEvents at ran
  obtain ⟨data, hF, hRet⟩ := except_bind_ok ran
  cases hRet
  exact (b.enqueueEvents hB hF).1

theorem QueueClientBound.submitInput {n : Nat} {p : Params} {q next : QState}
    {input : Alerts.Input} (b : QueueClientBound n q.queue)
    (hB : ∀ it ∈ q.queue.allItems, it.id < q.queue.nextId)
    (ran : Queue.submitInput p q input = .ok next) :
    QueueClientBound n next.queue := by
  unfold Queue.submitInput at ran
  dsimp only at ran
  let settled := Alerts.settleSelections p.given ⟨q.state, q.queue.alerts, [], []⟩
  cases hDel : Alerts.deliver p.given settled.state settled.timers input with
  | none => simp only [settled, hDel] at ran; cases ran
  | some delivered =>
    simp only [settled, hDel] at ran
    obtain ⟨mid, hPost, hAfter⟩ := except_bind_ok ran
    obtain ⟨bM, hbM⟩ := b.postAlerts hB hPost
    cases input with
    | activity _ | bell _ => cases hAfter; exact bM
    | tick _ =>
      obtain ⟨data, hSam, hRet⟩ := except_bind_ok hAfter
      cases hRet
      exact (bM.sampleMonitors hbM hSam).1

theorem QueueClientBound.submit {n : Nat} {p : Params} {q : QState} {client : Option Nat}
    {text : Bytes} {ctx : Context} (b : QueueClientBound n q.queue)
    (hClient : ∀ cid, client = some cid → cid < n) :
    QueueClientBound n (Queue.submit p q client text ctx).queue := by
  unfold Queue.submit
  dsimp only
  let current := validCurrent (toFind p.given q.state) ctx.current
  let parseCtx := { p.parseContext q.state { client := client, current := current } current with
    file := none, firstLine := 0,
    flags := { (p.parseContext q.state { client := client, current := current } current).flags with oneGroup := true } }
  have hPS := parseInto_structSame p parseCtx q.queue false text
  have b1 : QueueClientBound n (parseInto p parseCtx q.queue false text).1 := b.of_structSame hPS
  let ctx' := submissionContext p client { ctx with current, savedTarget := ctx.savedTarget.or (saveContextTarget q.state current) }
  have b2 : QueueClientBound n (freshContext (parseInto p parseCtx q.queue false text).1 ctx').1 :=
    b1.of_fields rfl rfl (Nat.le_succ _)
  apply b2.append client _ _ hClient
  intro bd hbd cid heq
  generalize (parseInto p
    { (p.parseContext q.state { client := client, current := current } current) with
      file := none, firstLine := 0,
      flags := { (p.parseContext q.state { client := client, current := current } current).flags with oneGroup := true } }
    q.queue false text).2.1 = res at hbd
  cases res with
  | error msg =>
    simp only [List.mem_singleton] at hbd; subst hbd; cases heq
  | ok cmds =>
    unfold submissionBodies at hbd
    rcases List.mem_append.mp hbd with h1 | h2
    · exact (commandBodies_no_sourceComplete cmds bd h1 _ heq).elim
    · split at h2
      · simp only [List.mem_singleton] at h2; subst h2; cases heq
      · cases h2

theorem QueueClientBound.submitArgv {n : Nat} {p : Params} {q : QState} {client : Option Nat}
    {argv : List Bytes} (b : QueueClientBound n q.queue)
    (hClient : ∀ cid, client = some cid → cid < n) :
    QueueClientBound n (Queue.submitArgv p q client argv).queue := by
  unfold Queue.submitArgv
  dsimp only
  cases p.build _ q.queue.env q.queue.nextGroup (Parse.splitArguments 0 argv) with
  | ok pair =>
    dsimp only
    have b1 : QueueClientBound n (freshContext { q.queue with env := pair.2.env, nextGroup := pair.2.nextGroup } (submissionContext p client {})).1 :=
      b.of_fields rfl rfl (Nat.le_succ _)
    apply b1.append client _ _ hClient
    intro bd hbd cid heq
    rcases List.mem_append.mp hbd with hSub | hInit
    · unfold submissionBodies at hSub
      rcases List.mem_append.mp hSub with h1 | h2
      · exact (commandBodies_no_sourceComplete _ bd h1 _ heq).elim
      · split at h2
        · simp only [List.mem_singleton] at h2; subst h2; cases heq
        · cases h2
    · split at hInit
      · simp only [List.mem_singleton] at hInit; subst hInit; cases heq
      · cases hInit
  | error pair =>
    dsimp only
    have b1 : QueueClientBound n (freshContext { q.queue with env := pair.2 } (submissionContext p client {})).1 :=
      b.of_fields rfl rfl (Nat.le_succ _)
    apply b1.append client _ _ hClient
    intro bd hbd cid heq
    simp only [List.mem_singleton] at hbd; subst hbd; cases heq

theorem QueueClientBound.insertBranch {n : Nat} {p : Params} {st : State} {q : QueueData}
    {prep : Prepared} {branch : Option Parse.Value} {timing : Option Bool}
    (b : QueueClientBound n q)
    (hBg : timing = some true → ∀ cid, prep.targetClient = some cid → cid < n)
    (hFg : timing ≠ some true →
      let client := if timing.isNone then prep.client else prep.parent.client
      ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = prep.parent.id) → client = some cid) :
    QueueClientBound n (Queue.insertBranch p st q prep branch timing).1 := by
  unfold Queue.insertBranch
  cases branch with
  | none => exact b
  | some value =>
    dsimp only
    let anchor := if timing == some false then some prep.parent else none
    have hPB : StructSame q (parseBranch p st q prep value anchor).1 := by
      unfold parseBranch
      cases value with
      | block _ => exact StructSame.refl q
      | text text => exact parseInto_structSame p _ q false text
    cases hEqP : parseBranch p st q prep value anchor with
    | mk q1 res =>
      have hPB1 : StructSame q q1 := by rw [hEqP] at hPB; exact hPB
      have b1 : QueueClientBound n q1 := b.of_structSame hPB1
      cases res with
      | error message =>
        dsimp only
        split
        · split
          · exact b1.of_fields rfl rfl (Nat.le_refl _)
          · exact b1
        · exact b1.of_structSame (error_structSame st q1 _ (some prep.command) message)
      | ok commands =>
        dsimp only
        by_cases hT : timing = some true
        · simp only [hT, beq_self_eq_true, ↓reduceIte]
          have b2 : QueueClientBound n (freshContext q1 {}).1 :=
            b1.of_fields rfl rfl (Nat.le_succ _)
          exact b2.append prep.targetClient _ (commandBodies commands) (hBg hT)
            (fun bd hbd _ heq => (commandBodies_no_sourceComplete commands bd hbd _ heq).elim)
        · have hBf : (timing == some true) = false := beq_false_of_ne hT
          simp only [hBf, Bool.false_eq_true, ↓reduceIte]
          exact b1.insertAfter prep.parent.id _ prep.parent.context (commandBodies commands)
            (fun cid xs hm => by rw [hPB1.queues] at hm; exact hFg hT cid xs hm)
            (fun bd hbd _ heq => (commandBodies_no_sourceComplete commands bd hbd _ heq).elim)

theorem QueueClientBound.sourceCompleted {n : Nat} {p : Params} {st : State} {q : QueueData}
    {prep : Prepared} {tail : Nat} {failed : Bool} {client : Option Nat}
    (b : QueueClientBound n q)
    (hOwn : ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = tail) → client = some cid)
    (hPrep : ∀ cid, prep.client = some cid → cid < n) :
    QueueClientBound n (Queue.sourceCompleted p st q prep tail failed client) := by
  unfold Queue.sourceCompleted
  split
  · exact b
  · have hS1 : StructSame q (if !failed = true then q else
        match prep.client with
        | some id => if (clientAt st prep.client).any (·.session.isNone) then setRetval q id 1 else q
        | none => if p.literalCaller then { q with cliSourceFailed := true } else q) := by
      split
      · exact StructSame.refl q
      · cases hCl : prep.client with
        | none =>
          simp only [hCl]
          split
          · exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
          · exact StructSame.refl q
        | some id =>
          simp only [hCl]
          split
          · exact setRetval_structSame q id 1
          · exact StructSame.refl q
    have b1 : QueueClientBound n _ := b.of_structSame hS1
    exact b1.insertAfter tail client 0 [.callback (.sourceComplete prep.client)]
      (fun cid xs hm => by rw [hS1.queues] at hm; exact hOwn cid xs hm)
      (fun bd hbd cid heq => by
        simp only [List.mem_singleton] at hbd; subst hbd
        exact hPrep cid (Callback.sourceComplete.inj (Body.callback.inj heq)))

theorem shellOutput_structSame (p : Params) (st : State) (q : QueueData) (job : Job)
    (command : Bytes) (result : JobResult) :
    StructSame q (shellOutput p st q job command result) := by
  unfold shellOutput
  have hStep : ∀ (code : Nat) (lines : List Bytes) (explicit : Option Nat) (client : Option Nat),
      let srv := toFind p.given st
      let q1 := lines.foldl (fun q line =>
        match explicit with
        | some pane => emit q none (.pane pane) line
        | none =>
          if job.background then
            let cl := job.prepared.targetClient.filter (fun id => (clientAt st (some id)).any (·.session.isSome))
            match (Find.fromClient srv cl {}).bind (·.pane) with
            | none => q
            | some pane => emit q none (.pane pane) line
          else print st q client line) q
      StructSame q (if !job.background && (clientAt st client).any (·.session.isNone) then
        client.elim q1 (fun id => setRetval q1 id code)
      else q1) := by
    intro code lines explicit client
    let q1 := lines.foldl (fun acc line =>
      match explicit with
      | some pane => emit acc none (.pane pane) line
      | none =>
        if job.background then
          let cl := job.prepared.targetClient.filter (fun id => (clientAt st (some id)).any (·.session.isSome))
          match (Find.fromClient (toFind p.given st) cl {}).bind (·.pane) with
          | none => acc
          | some pane => emit acc none (.pane pane) line
        else print st acc client line) q
    have hFold' : StructSame q q1 :=
      foldl_structSame lines _ q fun acc line => by
        cases explicit with
        | some pane => exact emit_structSame acc _ _ _
        | none =>
          cases hBg : job.background with
          | false => simp only [hBg, Bool.false_eq_true, ↓reduceIte]; exact print_structSame st acc _ _
          | true =>
            simp only [hBg, ↓reduceIte]
            split
            · exact StructSame.refl acc
            · exact emit_structSame acc _ _ _
    have hRet : StructSame q1
        (if (!job.background && (clientAt st client).any (·.session.isNone)) = true then
          client.elim q1 (fun id => setRetval q1 id code)
        else q1) := by
      split
      · cases client with
        | none => exact StructSame.refl q1
        | some id => exact setRetval_structSame q1 id code
      · exact StructSame.refl q1
    exact hFold'.trans hRet
  cases result with
  | exited code lines => exact hStep code _ _ _
  | signaled signal lines => exact hStep (128 + signal) _ _ _

theorem showMonitors_structSame (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (qOut : QueueData) (disp : Disposition) (ran : showMonitors p st q prep = .ok (qOut, disp)) :
    StructSame q qOut := by
  unfold showMonitors at ran
  obtain ⟨named, _, hAfter⟩ := except_bind_ok ran
  dsimp only at hAfter
  split at hAfter
  · cases hAfter; exact error_structSame st q prep.client (some prep.command) _
  · split at hAfter
    · cases hAfter; exact error_structSame st q prep.client (some prep.command) _
    · obtain ⟨lines, _, hRet⟩ := except_bind_ok hAfter
      cases hRet
      exact foldl_structSame lines (fun acc line => print st acc prep.client line) q
        (fun acc line => print_structSame st acc prep.client line)

theorem recordStep_clientBound {n : Nat} {q : QueueData} (b : QueueClientBound n q)
    (before : State) (prep : Prepared) (step : Step) :
    QueueClientBound n (recordStep q before prep step) := by
  unfold recordStep
  have hQ : (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state))).queues = q.queues ∧
      (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state))).jobs = q.jobs ∧
      q.nextId ≤ (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state))).nextId := by
    unfold writeCurrent; cases step.current <;> exact ⟨rfl, rfl, Nat.le_refl _⟩
  have b1 : QueueClientBound n (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state))) :=
    b.of_fields hQ.1 hQ.2.1 hQ.2.2
  have b2 : QueueClientBound n (step.lines.foldl (fun acc line => print before acc prep.client line)
      (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state)))) :=
    b1.foldl_print (xs := step.lines) (f := id)
  let q2 := step.lines.foldl (fun acc line => print before acc prep.client line)
      (writeCurrent q prep.parent.context step.current (step.current.bind (saveContextTarget step.state)))
  have b3 : QueueClientBound n (if step.status == .error && step.error.isNone then reply q2 prep.client (.error none) else q2) := by
    split
    · exact b2.of_structSame (reply_structSame q2 prep.client (.error none))
    · exact b2
  cases hErr : step.error with
  | none => simpa [hErr] using b3
  | some msg =>
    have b3' : QueueClientBound n (if step.status == .error && (some msg).isNone then reply q2 prep.client (.error none) else q2) := by
      simpa [hErr] using b3
    exact b3'.of_structSame (error_structSame before _ prep.client (some prep.command) msg)

theorem QueueClientBound.completeSourceFile {n : Nat} {p : Params} {st : State} {prep : Prepared}
    {q out : QueueData} {batch batch' : SourceBatch} {path : Bytes}
    (b : QueueClientBound n q) (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (hOwn : ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = batch.tail) → prep.parent.client = some cid)
    (ran : Queue.completeSourceFile p st prep q batch path = .ok (out, batch')) :
    QueueClientBound n out ∧
    (∀ cid xs, (some cid, xs) ∈ out.queues → (∃ it ∈ xs, it.id = batch'.tail) → prep.parent.client = some cid) ∧
    (∀ it ∈ out.allItems, it.id < out.nextId) ∧
    q.nextId ≤ out.nextId ∧
    (∀ it ∈ out.allItems, it.id < q.nextId → ∃ orig ∈ q.allItems, orig.id = it.id ∧ orig.client = it.client) := by
  unfold Queue.completeSourceFile at ran
  dsimp only at ran
  split at ran
  · cases ran
    have hS := error_structSame st q prep.parent.client (some prep.command) (bytes "Bad file descriptor: -")
    have hAll : (error st q prep.parent.client (some prep.command) (bytes "Bad file descriptor: -")).allItems = q.allItems := by
      unfold QueueData.allItems; rw [hS.queues]
    exact ⟨b.of_structSame hS,
      fun cid xs hm => by rw [hS.queues] at hm; exact hOwn cid xs hm,
      fun it hm => by rw [hAll] at hm; rw [hS.nextId]; exact hB it hm,
      Nat.le_of_eq hS.nextId.symm,
      fun it hm _ => ⟨it, hAll ▸ hm, rfl, rfl⟩⟩
  · cases hRead : readSource p st prep.client path with
    | none => simp [hRead] at ran
    | some res =>
      simp only [hRead] at ran
      cases res with
      | error cause =>
        cases ran
        have hS := error_structSame st q prep.parent.client (some prep.command) (cause ++ bytes ": " ++ path)
        have hAll : (error st q prep.parent.client (some prep.command) (cause ++ bytes ": " ++ path)).allItems = q.allItems := by
          unfold QueueData.allItems; rw [hS.queues]
        exact ⟨b.of_structSame hS,
          fun cid xs hm => by rw [hS.queues] at hm; exact hOwn cid xs hm,
          fun it hm => by rw [hAll] at hm; rw [hS.nextId]; exact hB it hm,
          Nat.le_of_eq hS.nextId.symm,
          fun it hm _ => ⟨it, hAll ▸ hm, rfl, rfl⟩⟩
      | ok text =>
        dsimp only at ran
        split at ran
        · cases ran; exact ⟨b, hOwn, hB, Nat.le_refl _, fun it hm _ => ⟨it, hm, rfl, rfl⟩⟩
        · let baseCtx := p.parseContext st { client := prep.client, current := prep.target } prep.target
          let anchor := (itemAt q batch.tail).getD prep.parent
          let fmtCtx := withParseFormat p st q baseCtx prep.client {} (some anchor)
          let parseCtx := { fmtCtx with
            file := some path, firstLine := 1,
            flags := { fmtCtx.flags with oneGroup := false, parseOnly := batch.parseOnly } }
          have hPS := parseInto_structSame p parseCtx q batch.verbose text
          cases hPr : parseInto p parseCtx q batch.verbose text with
          | mk qPr pair =>
            obtain ⟨res, verbose⟩ := pair
            have hPS' : StructSame q qPr := by rw [hPr] at hPS; exact hPS
            let qv := verbose.foldl (fun acc line => print st acc prep.parent.client line) qPr
            have hSv : StructSame qPr qv :=
              foldl_structSame verbose (fun acc line => print st acc prep.parent.client line) qPr
                (fun acc line => print_structSame st acc prep.parent.client line)
            have hTot : StructSame q qv := hPS'.trans hSv
            have hAllV : qv.allItems = q.allItems := by unfold QueueData.allItems; rw [hTot.queues]
            have bv : QueueClientBound n qv := b.of_structSame hTot
            have hbv : ∀ it ∈ qv.allItems, it.id < qv.nextId := by
              intro it hm; rw [hAllV] at hm; rw [hTot.nextId]; exact hB it hm
            have hOwnV : ∀ cid xs, (some cid, xs) ∈ qv.queues → (∃ it ∈ xs, it.id = batch.tail) → prep.parent.client = some cid := by
              intro cid xs hm; rw [hTot.queues] at hm; exact hOwn cid xs hm
            have hRanEq : (match parseInto p parseCtx q batch.verbose text with
                | (q, result, verbose) =>
                  let q := verbose.foldl (fun q line => print st q prep.parent.client line) q
                  match result with
                  | .error message =>
                    Except.ok ({ q with causes := q.causes ++ [message] }, { batch with failed := true })
                  | .ok cmds =>
                    if batch.parseOnly then Except.ok (q, batch)
                    else
                      let ctx := (itemAt q batch.tail).map (fun item => contextAt q item.context) |>.getD {}
                      let current := validCurrent (toFind p.given st) prep.target
                      let (q, ctxId) := freshContext q { ctx with
                        current, savedTarget := saveContextTarget st current, formats := [(bytes "current_file", path)] }
                      let (q, tail) := Queue.insertAfter q batch.tail prep.parent.client ctxId (commandBodies cmds)
                      Except.ok (q, { batch with tail })) = Except.ok (out, batch') := ran
            rw [hPr] at hRanEq
            dsimp only at hRanEq
            cases res with
            | error msg =>
              cases hRanEq
              have bCause : QueueClientBound n { qv with causes := qv.causes ++ [msg] } :=
                bv.of_fields rfl rfl (Nat.le_refl _)
              exact ⟨bCause, hOwnV, hbv, Nat.le_of_eq hTot.nextId.symm,
                fun it hm _ => ⟨it, hAllV ▸ hm, rfl, rfl⟩⟩
            | ok cmds =>
              cases hPo : batch.parseOnly with
              | true =>
                simp only [hPo, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hRanEq
                obtain ⟨rfl, rfl⟩ := hRanEq
                exact ⟨bv, hOwnV, hbv, Nat.le_of_eq hTot.nextId.symm, fun it hm _ => ⟨it, hAllV ▸ hm, rfl, rfl⟩⟩
              | false =>
                simp only [hPo, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hRanEq
                obtain ⟨rfl, rfl⟩ := hRanEq
                let ctx := (itemAt qv batch.tail).map (fun item => contextAt qv item.context) |>.getD {}
                let current := validCurrent (toFind p.given st) prep.target
                let fc := freshContext qv { ctx with
                  current, savedTarget := saveContextTarget st current, formats := [(bytes "current_file", path)] }
                have bFc : QueueClientBound n fc.1 := bv.of_fields rfl rfl (Nat.le_succ _)
                have hbFc : ∀ it ∈ fc.1.allItems, it.id < fc.1.nextId := fun it hm =>
                  Nat.lt_of_lt_of_le (hbv it hm) (Nat.le_succ _)
                have hNextLe : q.nextId ≤ (Queue.insertAfter fc.1 batch.tail prep.parent.client fc.2 (commandBodies cmds)).1.nextId := by
                  unfold Queue.insertAfter
                  split
                  · change q.nextId ≤ qv.nextId + 1; rw [hTot.nextId]; exact Nat.le_succ _
                  · change q.nextId ≤ (qv.nextId + 1) + (commandBodies cmds).length; rw [hTot.nextId]; omega
                refine ⟨bFc.insertAfter batch.tail prep.parent.client fc.2 (commandBodies cmds) hOwnV
                    (fun bd hbd _ heq => (commandBodies_no_sourceComplete cmds bd hbd _ heq).elim),
                  insertAfter_preserves_own hbFc batch.tail prep.parent.client fc.2 (commandBodies cmds) hOwnV,
                  insertAfter_idBound hbFc batch.tail prep.parent.client fc.2 (commandBodies cmds),
                  hNextLe, ?_⟩
                intro it hIt hLt
                change it ∈ (Queue.insertAfter fc.1 batch.tail prep.parent.client fc.2 (commandBodies cmds)).1.allItems at hIt
                unfold Queue.insertAfter at hIt
                cases hFind : qv.queues.find? (fun entry => entry.2.any (·.id == batch.tail)) with
                | none =>
                  have hFindFc : fc.1.queues.find? (fun entry => entry.2.any (·.id == batch.tail)) = none := hFind
                  simp only [hFindFc] at hIt; exact ⟨it, hAllV ▸ hIt, rfl, rfl⟩
                | some entry =>
                  obtain ⟨key, list⟩ := entry
                  have hFindFc : fc.1.queues.find? (fun entry => entry.2.any (·.id == batch.tail)) = some (key, list) := hFind
                  simp only [hFindFc] at hIt
                  have hMem : (key, list) ∈ fc.1.queues := List.mem_of_find?_eq_some hFindFc
                  have hAny : list.any (·.id == batch.tail) = true := by simpa using List.find?_some hFindFc
                  obtain ⟨a, rest, hSnd, _, hListEq⟩ := span_split_mem list batch.tail hAny
                  let newItems := (mkItems fc.1 prep.parent.client fc.2 (commandBodies cmds)).2
                  let sp := list.span (·.id != batch.tail)
                  let updated := sp.1 ++ sp.2.take 1 ++ newItems ++ sp.2.drop 1
                  have hSplit : sp.1 ++ sp.2.take 1 ++ sp.2.drop 1 = list := by
                    have hSnd' : sp.2 = a :: rest := hSnd
                    rw [hSnd', hListEq]; simp [sp, List.append_assoc]
                  obtain ⟨e, hE, hIn⟩ := List.mem_flatMap.mp hIt
                  rcases put_mem fc.1.queues key updated e hE with rfl | hOld
                  · rcases List.mem_append.mp hIn with h1 | h3
                    · rcases List.mem_append.mp h1 with h11 | h12
                      · have hOrig : it ∈ list := hSplit ▸ List.mem_append_left _ h11
                        exact ⟨it, hAllV ▸ List.mem_flatMap.mpr ⟨(key, list), hMem, hOrig⟩, rfl, rfl⟩
                      · have hGe := (mkItems_id_bounds fc.1 prep.parent.client fc.2 (commandBodies cmds) it h12).1
                        have hFcN : fc.1.nextId = q.nextId + 1 := by
                          change qv.nextId + 1 = q.nextId + 1; rw [hTot.nextId]
                        omega
                    · have hOrig : it ∈ list := hSplit ▸ List.mem_append_right _ h3
                      exact ⟨it, hAllV ▸ List.mem_flatMap.mpr ⟨(key, list), hMem, hOrig⟩, rfl, rfl⟩
                  · exact ⟨it, hAllV ▸ List.mem_flatMap.mpr ⟨e, hOld, hIn⟩, rfl, rfl⟩

theorem QueueClientBound.completeJob {n : Nat} {p : Params} {st : State} {q out : QueueData}
    {job : Job} (wf : q.WellFormed) (b : QueueClientBound n q) (hMem : job ∈ q.jobs)
    (ran : Queue.completeJob p st q job = .ok out) : QueueClientBound n out := by
  unfold Queue.completeJob at ran
  dsimp only at ran
  let q0 := { q with jobs := q.jobs.filter (·.id != job.id) }
  have b0 : QueueClientBound n q0 := b.filterJobs _
  have hResume : ∀ d, QueueClientBound n d →
      QueueClientBound n (if job.background = true then d else Queue.changePhase d job.prepared.parent.id .continued) := by
    intro d hd; split
    · exact hd
    · exact hd.changePhase _ _
  cases hW : job.work with
  | commands command =>
    simp only [hW] at ran
    cases ran
    apply hResume
    apply b0.insertBranch
    · intro hBg cid hT
      have hBgTrue : job.background = true := Option.some.inj hBg
      exact b.liveBgCommands job hMem hBgTrue command cid hW hT
    · intro hNotBg
      dsimp only
      intro cid xs hm hex
      have hBgFalse : job.background = false := by
        cases hb : job.background with
        | false => rfl
        | true => exact absurd (congrArg some hb) hNotBg
      obtain ⟨it, hItMem, hItId⟩ := hex
      have hCl := b.clientOwn cid xs hm it hItMem
      have hOwn := b.fgParentOwn job hMem hBgFalse it (List.mem_flatMap.mpr ⟨(some cid, xs), hm, hItMem⟩) hItId
      simpa [hBgFalse] using hOwn.trans hCl
  | shell command result =>
    simp only [hW] at ran
    cases ran
    apply hResume
    exact b0.of_structSame (shellOutput_structSame p st q0 job command result)
  | source batch =>
    simp only [hW] at ran
    obtain ⟨hBgFalse, entry, hEntryMem, ⟨itP, hItP, hIdP⟩, ⟨itT, hItT, hIdT⟩⟩ :=
      wf.sourceJobs job hMem batch hW
    have hPrepClient : ∀ cid, job.prepared.client = some cid → cid < n := by
      intro cid hCl
      have hPos : q.openSources (some cid) > 0 :=
        (openSources_pos_iff q (some cid)).mpr (Or.inl ⟨job, hMem, (sourceJobFor_eq_true _ _).mpr ⟨⟨batch, hW⟩, hCl⟩⟩)
      exact b.liveOpenSources cid hPos
    have hTailOwn : ∀ cid xs, (some cid, xs) ∈ q0.queues → (∃ it ∈ xs, it.id = batch.tail) →
        job.prepared.parent.client = some cid := by
      intro cid xs hm hex
      obtain ⟨it, hItMem, hItId⟩ := hex
      obtain ⟨kE, xsE⟩ := entry
      have hEqE := nodup_queue_entry_unique wf hm hEntryMem hItMem hItT (hItId.trans hIdT.symm)
      have hK : some cid = kE := (Prod.mk.inj hEqE).1
      have hX : xs = xsE := (Prod.mk.inj hEqE).2
      subst hK; subst hX
      have hCl := b.clientOwn cid xs hm itP hItP
      have hOwn := b.fgParentOwn job hMem hBgFalse itP (List.mem_flatMap.mpr ⟨(some cid, xs), hm, hItP⟩) hIdP
      exact hOwn.trans hCl
    cases hFiles : batch.files with
    | nil =>
      simp only [hFiles] at ran
      cases ran
      exact hResume _ (b0.sourceCompleted hTailOwn hPrepClient)
    | cons path rest =>
      simp only [hFiles] at ran
      obtain ⟨⟨mid, batch'⟩, hStep, hAfter⟩ := except_bind_ok ran
      obtain ⟨bMid, hOwnMid, _, hNextLe, hOldIt⟩ :=
        b0.completeSourceFile wf.idBound hTailOwn hStep
      split at hAfter
      · cases hAfter
        exact hResume _ (bMid.sourceCompleted hOwnMid hPrepClient)
      · cases hAfter
        refine ⟨bMid.liveQueues, bMid.clientOwn, ?_, ?_, ?_, ?_⟩
        · intro cid hPos
          rcases (openSources_pos_iff _ _).mp hPos with ⟨j, hJ, hS⟩ | ⟨e, hE, it, hIn, hCb⟩
          · rcases List.mem_append.mp hJ with hOld | hNew
            · exact bMid.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inl ⟨j, hOld, hS⟩))
            · simp only [List.mem_singleton] at hNew; subst hNew
              obtain ⟨_, hCl⟩ := (sourceJobFor_eq_true _ _).mp hS
              exact hPrepClient cid hCl
          · exact bMid.liveOpenSources cid ((openSources_pos_iff _ _).mpr (Or.inr ⟨e, hE, it, hIn, hCb⟩))
        · intro j hJ hbg cmd cid hw' ht
          rcases List.mem_append.mp hJ with hOld | hNew
          · exact bMid.liveBgCommands j hOld hbg cmd cid hw' ht
          · simp only [List.mem_singleton] at hNew; subst hNew; cases hw'
        · intro j hJ hbg it hIt hId
          rcases List.mem_append.mp hJ with hOld | hNew
          · exact bMid.fgParentOwn j hOld hbg it hIt hId
          · simp only [List.mem_singleton] at hNew; subst hNew
            have hLt : it.id < q.nextId := hId ▸ b.fgParentLt job hMem hBgFalse
            obtain ⟨orig, hOrig, hOrigId, hOrigCl⟩ := hOldIt it hIt hLt
            rw [← hOrigCl]
            exact b.fgParentOwn job hMem hBgFalse orig hOrig (hOrigId.trans hId)
        · intro j hJ hbg
          rcases List.mem_append.mp hJ with hOld | hNew
          · exact bMid.fgParentLt j hOld hbg
          · simp only [List.mem_singleton] at hNew; subst hNew
            exact Nat.lt_of_lt_of_le (b.fgParentLt job hMem hBgFalse) hNextLe

def DelegateClientSafe (p : Params) : Prop :=
  p.literalCaller = true ∧
  p.execQueued.isSome = true ∧
  ∀ exec, p.execQueued = some exec →
    ∀ st data prep inv step next,
      exec st data prep inv = some (step, next) →
      (step.status = .ok ∨ step.status = .error) →
      StructSame data next ∧
      (st.clients.length ≤ step.state.clients.length ∨
        (data.queues.all (fun entry => entry.2.all (fun it => it.id == prep.parent.id)) = true ∧
         data.jobs = [] ∧
         step.status = .ok ∧
         (p.metadata prep.command.name).afterHook = false ∧
         step.events.all (fun name => !(bytes "after-").isPrefixOf name) = true))

theorem QueueClientBound.finish {n : Nat} {p : Params} {st : State} {q out : QueueData}
    {key : Option Nat} {prep : Prepared} {metadata : Metadata} {result : Disposition}
    (b : QueueClientBound n q) (hB : ∀ it ∈ q.allItems, it.id < q.nextId)
    (hOwnParent : ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = prep.parent.id) → prep.parent.client = some cid)
    (hOwnPrep : ∀ cid xs, (some cid, xs) ∈ q.queues → (∃ it ∈ xs, it.id = prep.parent.id) → prep.client = some cid)
    (ran : Queue.finish p st q key prep metadata result = .ok out) :
    QueueClientBound n out := by
  unfold Queue.finish at ran
  obtain ⟨q1, hApp, hRet⟩ := except_bind_ok ran
  cases hRet
  have b1 : QueueClientBound n q1 := by
    unfold applyHooks at hApp
    dsimp only at hApp
    split at hApp
    · exact (b.fireCommandHook hB hOwnParent hApp).1
    · split at hApp
      · exact (b.fireCommandHook hB hOwnPrep hApp).1
      · cases hApp; exact b
  let kind := if result == .error then "error" else "end"
  let ctrl := (contextAt q prep.parent.context).control
  have b2 : QueueClientBound n (guard p st q1 prep.parent.client kind ctrl) :=
    b1.of_structSame (guard_structSame p st q1 prep.parent.client kind ctrl)
  cases result with
  | wait => exact b2.changePhase prep.parent.id .waiting
  | normal =>
    exact b2.setItems_subset key ((items _ key).drop 1) (fun it hm => List.mem_of_mem_drop hm)
  | error =>
    apply b2.setItems_subset key (prune prep.command.group ((items _ key).drop 1))
    intro it hm
    unfold prune at hm
    split at hm
    · exact List.mem_of_mem_drop hm
    · exact List.mem_of_mem_drop (List.mem_filter.mp hm).1

theorem QueueClientBound.zero_of_empty_client_queues {q : QueueData}
    (hClientEmpty : ∀ cid xs, (some cid, xs) ∈ q.queues → xs = [])
    (hJobs : q.jobs = [])
    (hNoSrc : ∀ e ∈ q.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid))) :
    QueueClientBound 0 q := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cid xs hm hne; exact absurd (hClientEmpty cid xs hm) hne
  · intro cid xs hm it hit; rw [hClientEmpty cid xs hm] at hit; cases hit
  · intro cid hPos
    rcases (openSources_pos_iff q (some cid)).mp hPos with ⟨j, hJ, _⟩ | ⟨e, hE, it, hIn, hCb⟩
    · rw [hJobs] at hJ; cases hJ
    · exact (hNoSrc e hE it hIn cid ((sourceCallbackFor_eq_true _ _).mp hCb)).elim
  · intro job hJ; rw [hJobs] at hJ; cases hJ
  · intro job hJ; rw [hJobs] at hJ; cases hJ
  · intro job hJ; rw [hJobs] at hJ; cases hJ

theorem takeCommandDone_restore_structSame (p : Params) (q data : QueueData) (key : Option Nat)
    (hs : StructSame (takeCommandDone p q key).1 data) :
    StructSame q ((takeCommandDone p q key).2.elim data (fun it => setItems data key (items data key ++ [it]))) := by
  unfold takeCommandDone at hs ⊢
  by_cases hMode : (p.literalCaller && key.isNone && p.execQueued.isSome)
  · simp only [hMode, ↓reduceIte] at hs ⊢
    cases hLast : (items q key).getLast? with
    | none => simp only [hLast] at hs ⊢; exact hs
    | some lastIt =>
      simp only [hLast] at hs ⊢
      cases hLB : lastIt.body with
      | command _ => simp only [hLB] at hs ⊢; exact hs
      | callback cb =>
        cases cb with
        | commandDone =>
          simp only [hLB, Option.elim] at hs ⊢
          have hGet : get q.queues key = some (items q key) := by
            cases hG : get q.queues key with
            | none => simp [items, hG] at hLast
            | some l => simp [items, hG]
          have hRejoin : (items q key).dropLast ++ [lastIt] = items q key := by
            have aux : ∀ (l : List Item) (x : Item), l.getLast? = some x → l.dropLast ++ [x] = l := by
              intro l; induction l with
              | nil => intro x h; simp at h
              | cons a as ih =>
                intro x h; cases as with
                | nil => simp at h; subst h; simp
                | cons b bs =>
                  simp only [List.getLast?_cons_cons] at h
                  simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.cons_append]
                  exact congrArg (a :: ·) (ih x h)
            exact aux (items q key) lastIt hLast
          have hQ1 : items data key = (items q key).dropLast := by
            simp [items, hs.queues, setItems, get_put_same]
          have hQ2 : (setItems data key (items data key ++ [lastIt])).queues = q.queues := by
            simp [setItems, hs.queues, hQ1, hRejoin, put_put_same, put_get_same _ _ _ hGet]
          exact ⟨⟨hQ2, hs.jobs, hs.channels, hs.depth, hs.eventWaiters⟩,
            hs.contexts, hs.nextId, hs.cfgFinished⟩
        | _ => simp only [hLB] at hs ⊢; exact hs
  · simp only [hMode, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    exact hs

theorem except_map_eq_ok {f : α → β} {e : Except ε α} {b : β}
    (h : Except.map f e = .ok b) : ∃ a, e = .ok a ∧ f a = b := by
  cases e with
  | error _ => cases h
  | ok a => simp only [Except.map, Except.ok.injEq] at h; exact ⟨a, rfl, h⟩

theorem QueueClientBound.fireItem {p : Params} {st : State} {q : QueueData} {next : QState}
    {key : Option Nat} {item : Item}
    (safe : DelegateClientSafe p) (wf : q.WellFormed) (hCfg : q.cfgFinished = true)
    (b : QueueClientBound st.clients.length q)
    (hHead : (items q key).head? = some item)
    (ran : Queue.fireItem p st q key item = .ok next) :
    QueueClientBound next.state.clients.length next.queue := by
  have hItemIn : item ∈ items q key := List.mem_of_head? hHead
  obtain ⟨origList, hKeyMem, hItemOrig⟩ := mem_items_mem_queues hItemIn
  unfold Queue.fireItem at ran
  dsimp only at ran
  cases hPh : item.phase with
  | waiting => simp only [hPh] at ran; cases ran; exact b
  | continued =>
    simp only [hPh] at ran; cases ran
    exact b.setItems_subset key ((items q key).drop 1) (fun it hm => List.mem_of_mem_drop hm)
  | fresh =>
    simp only [hPh] at ran
    let q1 := { q with number := q.number + 1 }
    have b1 : QueueClientBound st.clients.length q1 := b.of_fields rfl rfl (Nat.le_refl _)
    have wf1 : q1.WellFormed :=
      (wellFormedWith_none_iff q1).mp (((wellFormedWith_none_iff q).mpr wf).of_structSame
        ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩)
    cases hBody : item.body with
    | callback cb =>
      simp only [hBody] at ran
      obtain ⟨q2, hCb, hRet⟩ := except_map_eq_ok ran
      subst hRet
      have b2 : QueueClientBound st.clients.length q2 := by
        unfold runCallback at hCb
        cases cb with
        | noop => cases hCb; exact b1
        | print line => cases hCb; exact b1.of_structSame (print_structSame st q1 item.client line)
        | parseError msg ctrl =>
          cases ctrl with
          | true =>
            cases hCb
            let g1 := guard p st q1 item.client "begin" true
            let g2 := if (clientAt st item.client).any (·.control) then controlLine g1 item.client (bytes "parse error: " ++ msg) else g1
            let g3 := if g2.capture then { g2 with replies := g2.replies ++ [(item.client, .error (some msg))] } else g2
            have s1 : StructSame q1 g1 := guard_structSame p st q1 item.client "begin" true
            have s2 : StructSame g1 g2 := by
              dsimp only [g2]; split
              · exact controlLine_structSame g1 item.client _
              · exact StructSame.refl g1
            have s3 : StructSame g2 g3 := by dsimp only [g3]; split <;> exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
            exact b1.of_structSame (((s1.trans s2).trans s3).trans (guard_structSame p st g3 item.client "error" true))
          | false =>
            dsimp only at hCb
            split at hCb
            · cases hCb; exact b1.of_structSame (reply_structSame q1 item.client _)
            · split at hCb
              · cases hCb
              · split at hCb
                · cases hCb; exact b1
                · cases hCb; exact b1.of_structSame (error_structSame st q1 item.client none msg)
        | sourceComplete cl =>
          cases hCb
          have hFold : StructSame q1 (q1.causes.foldl (fun acc cause =>
              if (clientAt st item.client).any (·.control) then
                controlLine acc item.client (bytes "%config-error " ++ cause)
              else print st acc item.client cause) q1) :=
            foldl_structSame q1.causes _ q1 fun acc cause => by
              split
              · exact controlLine_structSame acc item.client _
              · exact print_structSame st acc item.client cause
          exact (b1.of_structSame hFold).of_fields rfl rfl (Nat.le_refl _)
        | commandDone =>
          cases hCb
          let diagnosed := q1.replies.any (fun | (none, .error (some _)) => true | _ => false)
          have hS : StructSame q1 (if q1.cliSourceFailed && !diagnosed then reply q1 none (.error (some [])) else q1) := by
            split
            · exact reply_structSame q1 none _
            · exact StructSame.refl q1
          exact (b1.of_structSame hS).of_fields rfl rfl (Nat.le_refl _)
      exact b2.setItems_subset key ((items q2 key).drop 1)
        (fun it hm => List.mem_of_mem_drop hm)
    | command cmd =>
      simp only [hBody] at ran
      split at ran
      · cases ran
        apply b1.setItems_subset key (prune item.group ((items q1 key).drop 1))
        intro it hm
        unfold prune at hm
        split at hm
        · exact List.mem_of_mem_drop hm
        · exact List.mem_of_mem_drop (List.mem_filter.mp hm).1
      · next hNotDead =>
        have hItemClLt : ∀ cid, item.client = some cid → cid < st.clients.length := by
          intro cid hCl
          cases hAt : clientAt st (some cid) with
          | some c => exact clientAt_some_lt hAt
          | none =>
            have hDead : (item.client.isSome && (clientAt st item.client).isNone) = true := by
              simp [hCl, hAt]
            exact absurd hDead hNotDead
        unfold fireCommand at ran
        dsimp only at ran
        let qG := guard p st q1 item.client "begin" (contextAt q1 item.context).control
        have hSg : StructSame q1 qG := guard_structSame p st q1 item.client "begin" _
        obtain ⟨⟨qP, prep, inv, failed⟩, hPrep, hAfterPrep⟩ := except_bind_ok ran
        obtain ⟨hSp, hPar, hCmd⟩ := prepare_structSame p st qG item cmd _ (qP, prep, inv, failed) hPrep
        have hS1P : StructSame q1 qP := hSg.trans hSp
        have bP : QueueClientBound st.clients.length qP := b1.of_structSame hS1P
        have wfP : qP.WellFormed :=
          (wellFormedWith_none_iff qP).mp (((wellFormedWith_none_iff q1).mpr wf1).of_structSame hS1P)
        have hCfgP : qP.cfgFinished = true := hS1P.cfgFinished.trans hCfg
        have hHeadP : (items qP key).head? = some item := by
          unfold items; rw [hS1P.queues]; exact hHead
        have hKeyParentCl : ∀ cid, key = some cid → item.client = some cid := by
          intro cid hK; subst hK; exact b.clientOwn cid origList hKeyMem item hItemOrig
        have hPrepProps :
            (∀ cid, prep.client = some cid → cid < st.clients.length) ∧
            (∀ cid, prep.targetClient = some cid → cid < st.clients.length) ∧
            (∀ cid, key = some cid → prep.client = some cid) := by
          have hInvCl : ∀ cid, (invocationFor p st qG item).client = some cid → cid < st.clients.length := by
            intro cid hCl
            unfold invocationFor at hCl
            dsimp only at hCl
            split at hCl
            · exact hItemClLt cid hCl
            · cases hIc : item.client with
              | some c =>
                simp only [hIc, Option.orElse_some, Option.some.injEq] at hCl
                subst hCl; exact hItemClLt c hIc
              | none =>
                simp only [hIc, Option.orElse_none] at hCl
                have hLt := currentClient_lt (toFind p.given st) _ cid hCl
                rwa [toFind_clients_length] at hLt
          have hInvEq : ∀ cid, item.client = some cid → (invocationFor p st qG item).client = some cid := by
            intro cid hCl
            unfold invocationFor; dsimp only
            split
            · exact hCl
            · simp [hCl]
          have hTcLt : ∀ cid, Find.findClient (toFind p.given st) ⟨(invocationFor p st qG item).client, (invocationFor p st qG item).current⟩ ((p.metadata cmd.name).targetClient.bind cmd.flag) = some cid → cid < st.clients.length := by
            intro cid hFc
            have hLt := findClient_lt (toFind p.given st) _ _ cid hFc
            rwa [toFind_clients_length] at hLt
          have hPrepForm :
              prep.client = (invocationFor p st qG item).client ∧
              prep.targetClient = Find.findClient (toFind p.given st) ⟨(invocationFor p st qG item).client, (invocationFor p st qG item).current⟩ ((p.metadata cmd.name).targetClient.bind cmd.flag) := by
            unfold prepare at hPrep
            dsimp only at hPrep
            split at hPrep
            · cases hPrep; exact ⟨rfl, rfl⟩
            · obtain ⟨⟨_, _, f1⟩, _, hAfter1⟩ := except_bind_ok hPrep
              split at hAfter1
              · cases hAfter1; exact ⟨rfl, rfl⟩
              · obtain ⟨⟨_, _, f2⟩, _, hAfter2⟩ := except_bind_ok hAfter1
                cases hAfter2; exact ⟨rfl, rfl⟩
          obtain ⟨hClEq, hTcEq⟩ := hPrepForm
          exact ⟨fun cid h => hInvCl cid (hClEq ▸ h), fun cid h => hTcLt cid (hTcEq ▸ h),
            fun cid hK => hClEq.trans (hInvEq cid (hKeyParentCl cid hK))⟩
        obtain ⟨hPrepClLt, hPrepTcLt, hKeyPrepCl⟩ := hPrepProps
        have hOwnPrepP : ∀ cid xs, (some cid, xs) ∈ qP.queues → (∃ it ∈ xs, it.id = prep.parent.id) → prep.client = some cid := by
          rw [hPar]; exact own_of_head_distinct wfP.distinct hHeadP hKeyPrepCl
        have hFgOwn : ∀ it ∈ qP.allItems, it.id = prep.parent.id → prep.parent.client = it.client := by
          intro it hIt hId
          have hAll : qP.allItems = q.allItems := by unfold QueueData.allItems; rw [hS1P.queues]
          rw [hAll] at hIt; rw [hPar] at hId ⊢
          have hEq := nodup_id_unique wf.distinct hIt
            (List.mem_flatMap.mpr ⟨(key, origList), hKeyMem, hItemOrig⟩) hId
          rw [hEq]
        have hFgLt : prep.parent.id < qP.nextId := by
          rw [hPar, hS1P.nextId]
          exact wf.idBound item (List.mem_flatMap.mpr ⟨(key, origList), hKeyMem, hItemOrig⟩)
        obtain ⟨choice, hChoice, hEnact⟩ := except_bind_ok hAfterPrep
        cases choice with
        | complete qC disp =>
          unfold enact at hEnact
          obtain ⟨qF, hFin, hRet⟩ := except_map_eq_ok hEnact
          subst hRet
          have hStepC : QueueClientBound st.clients.length qC ∧
              (qC.allItems.map Item.id).Nodup ∧
              (∀ it ∈ qC.allItems, it.id < qC.nextId) ∧
              (items qC key).head? = some item := by
            split at hChoice
            · cases hChoice; exact ⟨bP, wfP.distinct, wfP.idBound, hHeadP⟩
            · obtain ⟨hWfC, _, hHeadC, _⟩ := plan_wf wfP hCfgP p st prep hPar hBody hHeadP hPh qC disp hChoice
              refine ⟨?_, hWfC.distinct, hWfC.idBound, hHeadC⟩
              unfold plan at hChoice
              dsimp only at hChoice
              split at hChoice
              · obtain ⟨⟨qC', disp'⟩, hIf, hMap⟩ := except_map_eq_ok hChoice
                cases hMap
                unfold ifShell at hIf
                cases hArgs : prep.command.args with
                | nil => simp [hArgs] at hIf
                | cons c1 rest1 =>
                  cases rest1 with
                  | nil => simp [hArgs] at hIf
                  | cons c2 rest2 =>
                    simp only [hArgs] at hIf
                    obtain ⟨exp, _, hAfterExp⟩ := except_bind_ok hIf
                    split at hAfterExp
                    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hAfterExp
                      have hEq := congrArg Prod.fst hAfterExp
                      dsimp only at hEq; rw [← hEq]
                      exact bP.insertBranch (branch := formatBranch exp c2 rest2.head?) (timing := none)
                        (fun h => by cases h) (fun _ => hOwnPrepP)
                    · obtain ⟨outc, _, hRetE⟩ := except_bind_ok hAfterExp
                      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRetE
                      have hEq := congrArg Prod.fst hRetE
                      dsimp only at hEq; rw [← hEq]
                      exact bP.enqueueJob prep (prep.command.has 'b') (.commands _)
                        (fun _ hw => by cases hw) (fun _ _ cid _ ht => hPrepTcLt cid ht)
                        (fun _ => hFgOwn) (fun _ => hFgLt)
              · obtain ⟨⟨qC', disp'⟩, hRs, hMap⟩ := except_map_eq_ok hChoice
                cases hMap
                unfold runShell at hRs
                dsimp only at hRs
                have hBodyRs : ((do
                    let background := prep.command.has 'b'
                    if prep.command.has 'C' then
                      let some arg := prep.command.args.head? | return ← .error (bytes "run-shell -C without command")
                      let value ← match arg with
                        | .text text => (expand p st qP prep text).map Parse.Value.text
                        | .block _ => .ok arg
                      return Queue.enqueueJob qP prep background (.commands (some value))
                    match prep.command.args with
                    | [] => return Queue.enqueueJob qP prep background (.commands none)
                    | template :: args =>
                      let formats := args.zipIdx 1 |>.map fun (arg, i) => (bytes (toString i), valueText arg)
                      let shellCmd ← expand p st qP prep (valueText template) formats
                      let result ← shellResult p shellCmd
                      return Queue.enqueueJob qP prep background (.shell shellCmd result)) : Except Bytes (QueueData × Disposition)) = .ok (qC', disp') →
                    QueueClientBound st.clients.length qC' := by
                  intro h2
                  dsimp only at h2
                  split at h2
                  · cases hHd : prep.command.args.head? with
                    | none => simp [hHd] at h2
                    | some arg =>
                      simp only [hHd] at h2
                      cases arg with
                      | text text =>
                        dsimp only at h2
                        obtain ⟨val, _, hRetE⟩ := except_bind_ok (by simpa [Bind.bind, Except.bind] using h2)
                        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hRetE
                        have hEq := congrArg Prod.fst hRetE
                        dsimp only at hEq; rw [← hEq]
                        exact bP.enqueueJob prep _ (.commands (some val))
                          (fun _ hw => by cases hw) (fun _ _ cid _ ht => hPrepTcLt cid ht)
                          (fun _ => hFgOwn) (fun _ => hFgLt)
                      | block cmds =>
                        simp only [Pure.pure, Except.pure, Bind.bind, Except.bind, Except.ok.injEq] at h2
                        have hEq := congrArg Prod.fst h2
                        dsimp only at hEq; rw [← hEq]
                        exact bP.enqueueJob prep _ (.commands (some (.block cmds)))
                          (fun _ hw => by cases hw) (fun _ _ cid _ ht => hPrepTcLt cid ht)
                          (fun _ => hFgOwn) (fun _ => hFgLt)
                  · cases hArgs : prep.command.args with
                    | nil =>
                      simp only [hArgs, Pure.pure, Except.pure, Except.ok.injEq] at h2
                      have hEq := congrArg Prod.fst h2
                      dsimp only at hEq; rw [← hEq]
                      exact bP.enqueueJob prep _ (.commands none)
                        (fun _ hw => by cases hw) (fun _ _ cid _ ht => hPrepTcLt cid ht)
                        (fun _ => hFgOwn) (fun _ => hFgLt)
                    | cons tpl rs =>
                      simp only [hArgs] at h2
                      obtain ⟨sc, _, h3⟩ := except_bind_ok h2
                      obtain ⟨res, _, h4⟩ := except_bind_ok h3
                      simp only [Pure.pure, Except.pure, Except.ok.injEq] at h4
                      have hEq := congrArg Prod.fst h4
                      dsimp only at hEq; rw [← hEq]
                      exact bP.enqueueJob prep _ (.shell sc res)
                        (fun _ hw => by cases hw) (fun _ _ _ hw => by cases hw)
                        (fun _ => hFgOwn) (fun _ => hFgLt)
                have hAfterCwd : ((do
                    if let some cwd := prep.command.flag 'c' then
                      let _ ← expand p st qP prep cwd
                    let background := prep.command.has 'b'
                    if prep.command.has 'C' then
                      let some arg := prep.command.args.head? | return ← .error (bytes "run-shell -C without command")
                      let value ← match arg with
                        | .text text => (expand p st qP prep text).map Parse.Value.text
                        | .block _ => .ok arg
                      return Queue.enqueueJob qP prep background (.commands (some value))
                    match prep.command.args with
                    | [] => return Queue.enqueueJob qP prep background (.commands none)
                    | template :: args =>
                      let formats := args.zipIdx 1 |>.map fun (arg, i) => (bytes (toString i), valueText arg)
                      let shellCmd ← expand p st qP prep (valueText template) formats
                      let result ← shellResult p shellCmd
                      return Queue.enqueueJob qP prep background (.shell shellCmd result)) : Except Bytes (QueueData × Disposition)) = .ok (qC', disp') →
                    QueueClientBound st.clients.length qC' := by
                  intro hE
                  cases hC : prep.command.flag 'c' with
                  | none => exact hBodyRs (by simpa [hC] using hE)
                  | some cwd =>
                    simp only [hC] at hE
                    obtain ⟨_, _, h2⟩ := except_bind_ok hE
                    exact hBodyRs h2
                cases hDel : prep.command.flag 'd' with
                | none =>
                  simp only [hDel] at hRs
                  split at hRs
                  · cases hRs; exact bP
                  · exact hAfterCwd hRs
                | some delay =>
                  simp only [hDel] at hRs
                  cases hDc : delayCheck delay with
                  | none => simp [hDc] at hRs
                  | some ok =>
                    cases ok with
                    | false =>
                      simp only [hDc] at hRs; cases hRs
                      exact bP.of_structSame (error_structSame st qP prep.client (some prep.command) _)
                    | true =>
                      simp only [hDc] at hRs; exact hAfterCwd hRs
              · obtain ⟨⟨qC', disp'⟩, hSf, hMap⟩ := except_map_eq_ok hChoice
                cases hMap
                unfold sourceFile at hSf
                dsimp only at hSf
                split at hSf
                · cases hSf
                  exact bP.of_structSame (error_structSame st qP prep.client (some prep.command) _)
                · let qD := { qP with sourceDepth := put qP.sourceDepth prep.client ((get qP.sourceDepth prep.client).getD 0 + 1) }
                  obtain ⟨paths, _, hAfterP⟩ := except_bind_ok hSf
                  let qErr := (paths.filterMap Prod.snd).foldl (fun acc msg => error st acc prep.client (some prep.command) msg) qD
                  have hSErr : StructSame qD qErr :=
                    foldl_structSame _ _ qD fun acc msg => error_structSame st acc prep.client (some prep.command) msg
                  have bD : QueueClientBound st.clients.length qD := bP.of_fields rfl rfl (Nat.le_refl _)
                  have bErr := bD.of_structSame hSErr
                  split at hAfterP
                  · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAfterP
                    obtain ⟨rfl, rfl⟩ := hAfterP
                    exact bErr.sourceCompleted (fun cid xs hm => hOwnPrepP cid xs (hSErr.queues ▸ hm)) hPrepClLt
                  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hAfterP
                    have hEq := congrArg Prod.fst hAfterP
                    dsimp only at hEq; rw [← hEq]
                    have hAllE : qErr.allItems = qP.allItems := by unfold QueueData.allItems; rw [hSErr.queues]
                    exact bErr.enqueueJob prep false (.source _)
                      (fun _ _ cid hCl => hPrepClLt cid hCl) (fun h => by cases h)
                      (fun _ it hm => hFgOwn it (hAllE ▸ hm)) (fun _ => by rw [hSErr.nextId]; exact hFgLt)
              · obtain ⟨⟨qC', disp'⟩, hWfCmd, hMap⟩ := except_map_eq_ok hChoice
                cases hMap
                split at hWfCmd
                · unfold waitForEvent at hWfCmd
                  dsimp only at hWfCmd
                  split at hWfCmd
                  · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hWfCmd
                    obtain ⟨rfl, rfl⟩ := hWfCmd
                    exact bP.of_structSame (error_structSame st qP prep.client (some prep.command) _)
                  · split at hWfCmd
                    · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hWfCmd
                      obtain ⟨rfl, rfl⟩ := hWfCmd
                      exact bP.foldl_print_state
                    · cases hFlag : prep.command.flag 'w' with
                      | some cl =>
                        simp only [hFlag] at hWfCmd
                        cases hFindW : (qP.eventWaiters.filter (·.name == (prep.command.args.head?.map valueText |>.getD []))).find?
                            (fun w => waiterMatches st qP w.item cl) with
                        | none =>
                          simp only [hFindW, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hWfCmd
                          obtain ⟨rfl, rfl⟩ := hWfCmd
                          exact bP.of_structSame (error_structSame st qP prep.client (some prep.command) _)
                        | some waiter =>
                          simp only [hFindW, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hWfCmd
                          obtain ⟨rfl, rfl⟩ := hWfCmd
                          have bEw : QueueClientBound st.clients.length { qP with eventWaiters := qP.eventWaiters.filter (·.item != waiter.item) } :=
                            bP.of_fields rfl rfl (Nat.le_refl _)
                          exact bEw.continueItems _
                      | none =>
                        simp only [hFlag] at hWfCmd
                        split at hWfCmd
                        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hWfCmd
                          obtain ⟨rfl, rfl⟩ := hWfCmd
                          exact bP.of_structSame (error_structSame st qP prep.client (some prep.command) _)
                        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hWfCmd
                          obtain ⟨rfl, rfl⟩ := hWfCmd
                          exact bP.of_fields rfl rfl (Nat.le_refl _)
                · unfold waitFor at hWfCmd
                  dsimp only at hWfCmd
                  split at hWfCmd
                  · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hWfCmd
                    obtain ⟨rfl, rfl⟩ := hWfCmd
                    exact bP.foldl_print_state
                  · cases hFlag : prep.command.flag 'w' with
                    | some cl =>
                      simp only [hFlag, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hWfCmd
                      obtain ⟨rfl, rfl⟩ := hWfCmd
                      have hWake : ∀ (nm cl' : Bytes), QueueClientBound st.clients.length (wakeNamed st qP nm cl') := by
                        intro nm cl'
                        unfold wakeNamed
                        cases get qP.channels nm with
                        | none => exact bP
                        | some ch =>
                          dsimp only
                          have hAux : ∀ (upd : Option (Nat × Channel)),
                              QueueClientBound st.clients.length (match upd with
                                | none => qP
                                | some (id, ch') => Queue.continueItems (setChannel qP nm (if emptyChannel ch' then none else some ch')) [id]) := by
                            intro upd
                            cases upd with
                            | none => exact bP
                            | some pair =>
                              have bCh : QueueClientBound st.clients.length (setChannel qP nm (if emptyChannel pair.2 then none else some pair.2)) := by
                                unfold setChannel; split <;> exact bP.of_fields rfl rfl (Nat.le_refl _)
                              exact bCh.continueItems [pair.1]
                          exact hAux _
                      exact hWake _ cl
                    | none =>
                      simp only [hFlag, Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hWfCmd
                      obtain ⟨rfl, rfl⟩ := hWfCmd
                      have bCh : ∀ nm ch, QueueClientBound st.clients.length (setChannel qP nm ch) := fun nm ch => by
                        unfold setChannel; split <;> exact bP.of_fields rfl rfl (Nat.le_refl _)
                      have hStepCh : ∀ (ch : Option Channel) (resumed : List Nat) (msg : Option Bytes) (nm : Bytes),
                          QueueClientBound st.clients.length
                            (msg.elim (Queue.continueItems (setChannel qP nm ch) resumed)
                              (error st (Queue.continueItems (setChannel qP nm ch) resumed) prep.client (some prep.command))) := by
                        intro ch resumed msg nm
                        have bCont := (bCh nm ch).continueItems resumed
                        cases msg with
                        | none => exact bCont
                        | some m => exact bCont.of_structSame (error_structSame st _ prep.client (some prep.command) m)
                      exact hStepCh _ _ _ _
              · split at hChoice
                · obtain ⟨⟨qC', disp'⟩, hEh, hMap⟩ := except_map_eq_ok hChoice
                  cases hMap
                  unfold explicitHook at hEh
                  dsimp only at hEh
                  split at hEh
                  · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEh
                    obtain ⟨rfl, rfl⟩ := hEh
                    exact bP.of_structSame (error_structSame st qP prep.client (some prep.command) _)
                  · split at hEh
                    · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hEh
                      obtain ⟨rfl, rfl⟩ := hEh
                      exact bP.of_structSame (error_structSame st qP prep.client (some prep.command) _)
                    · obtain ⟨nm, _, hAfterNm⟩ := except_bind_ok hEh
                      split at hAfterNm
                      · split at hAfterNm
                        · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAfterNm
                          obtain ⟨rfl, rfl⟩ := hAfterNm
                          exact bP.of_structSame (error_structSame st qP prep.client (some prep.command) _)
                        · obtain ⟨qE, hEnq, hRetE⟩ := except_bind_ok hAfterNm
                          simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRetE
                          obtain ⟨rfl, rfl⟩ := hRetE
                          exact (bP.enqueueEvent wfP.idBound hEnq).1
                      · obtain ⟨qE, hEnq, hRetE⟩ := except_bind_ok hAfterNm
                        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hRetE
                        obtain ⟨rfl, rfl⟩ := hRetE
                        exact (bP.enqueueHook wfP.idBound (fun a hA => by cases hA; exact hOwnPrepP) hEnq).1
                · cases hChoice
              · split at hChoice
                · obtain ⟨⟨qC', disp'⟩, hSm, hMap⟩ := except_map_eq_ok hChoice
                  cases hMap
                  exact bP.of_structSame (showMonitors_structSame p st qP prep qC' disp' hSm)
                · cases hChoice
              all_goals first | cases hChoice | (cases hLit : p.literalCaller <;> simp [hLit] at hChoice)
          obtain ⟨bC, hDistC, hIdC, hHeadC⟩ := hStepC
          exact bC.finish hIdC
            (by rw [hPar]; exact own_of_head_distinct hDistC hHeadC hKeyParentCl)
            (by rw [hPar]; exact own_of_head_distinct hDistC hHeadC hKeyPrepCl) hFin
        | delegate =>
          unfold enact runDelegated at hEnact
          dsimp only at hEnact
          cases hEx : p.execQueued with
          | none =>
            have hSome := safe.2.1; rw [hEx] at hSome; cases hSome
          | some exec =>
            simp only [delegated, hEx] at hEnact
            cases hRun : exec st (takeCommandDone p qP key).1 prep inv with
            | none => simp [hRun] at hEnact
            | some pair =>
              obtain ⟨step, data0⟩ := pair
              simp only [hRun] at hEnact
              cases hSt : step.status with
              | outside _ => simp [finishDelegated, hSt, Bind.bind, Except.bind] at hEnact
              | ok | error =>
                have hOkOrErr : step.status = .ok ∨ step.status = .error := by rw [hSt]; simp
                obtain ⟨hS0, hClCase⟩ := safe.2.2 exec hEx st _ prep inv step data0 hRun hOkOrErr
                let data := (takeCommandDone p qP key).2.elim data0
                  (fun it => setItems data0 key (items data0 key ++ [it]))
                have hRestore : StructSame qP data :=
                  takeCommandDone_restore_structSame p qP data0 key hS0
                have hWfData : data.WellFormed :=
                  (wellFormedWith_none_iff data).mp (((wellFormedWith_none_iff qP).mpr wfP).of_structSame hRestore)
                have hHeadData : (items data key).head? = some item := by
                  unfold items; rw [hRestore.queues]; exact hHeadP
                by_cases hLe : st.clients.length ≤ step.state.clients.length
                · have bData : QueueClientBound step.state.clients.length data :=
                    (bP.of_structSame hRestore).mono hLe
                  unfold finishDelegated at hEnact
                  simp only [hSt, Bind.bind, Except.bind, Pure.pure, Except.pure] at hEnact
                  let recQ := recordStep data st prep step
                  have bRec := recordStep_clientBound bData st prep step
                  have wfRec : recQ.WellFormed :=
                    (wellFormedWith_none_iff recQ).mp (recordStep_wf ((wellFormedWith_none_iff data).mpr hWfData) st prep step)
                  have hRecWork : WorkStill data recQ := record_work data st prep step
                  have hHeadRec : (items recQ key).head? = some item := by
                    unfold items; rw [hRecWork.queues]; exact hHeadData
                  obtain ⟨d1, hDel, hAfterDel⟩ := except_bind_ok hEnact
                  obtain ⟨hWf1, _, hEnt1⟩ := delegatedEvents_wf wfRec p st prep step d1 hDel
                  have hHead1 : (items d1 key).head? = some item := by
                    obtain ⟨ys, hYs, _⟩ := mem_items_mem_queues (List.mem_of_head? hHeadRec)
                    have hEqYs : items recQ key = ys := by
                      unfold items; rw [(get_eq_some_iff_mem recQ.queues wfRec.queueKeys key ys).mpr hYs]; rfl
                    obtain ⟨e1, hE1, hK1, hFr1⟩ := hEnt1 (key, ys) hYs
                    dsimp only at hK1
                    have hGet1 : get d1.queues key = some e1.2 := by
                      rw [← hK1]; exact (get_eq_some_iff_mem d1.queues hWf1.queueKeys e1.1 e1.2).mpr hE1
                    unfold items; rw [hGet1, Option.getD_some]
                    exact hFr1 item (hEqYs ▸ hHeadRec) hPh
                  have b1 : QueueClientBound step.state.clients.length d1 := by
                    unfold delegatedEvents at hDel
                    split at hDel
                    · cases hDel; exact bRec
                    · have bRec0 : QueueClientBound step.state.clients.length { monitorFilter step.state recQ with pendingHooks := none } :=
                        bRec.of_fields rfl rfl (Nat.le_refl _)
                      exact (bRec0.enqueueEvents wfRec.idBound hDel).1
                  obtain ⟨d2, hExtra, hAfterExtra⟩ := except_bind_ok hAfterDel
                  have hInvExtra := foldlM_ok_inv
                    (P := fun d => QueueClientBound step.state.clients.length d ∧ d.WellFormed ∧ (items d key).head? = some item)
                    _ (fun d nm mid hD hStep => by
                      obtain ⟨bD, wfD, hHdD⟩ := hD
                      have hOwnD : ∀ cid xs, (some cid, xs) ∈ d.queues → (∃ it ∈ xs, it.id = prep.parent.id) → prep.client = some cid := by
                        rw [hPar]; exact own_of_head_distinct wfD.distinct hHdD hKeyPrepCl
                      obtain ⟨hWfM, _, hEntM⟩ := fireCommandHook_wf_head ((wellFormedWith_none_iff d).mpr wfD) p step.state prep nm _ prep.client mid hStep
                      have wfM : mid.WellFormed := (wellFormedWith_none_iff mid).mp hWfM
                      have hHdM : (items mid key).head? = some item := by
                        obtain ⟨ys, hYs, _⟩ := mem_items_mem_queues (List.mem_of_head? hHdD)
                        have hEqYs : items d key = ys := by
                          unfold items; rw [(get_eq_some_iff_mem d.queues wfD.queueKeys key ys).mpr hYs]; rfl
                        obtain ⟨e1, hE1, hK1, _, hFr1⟩ := hEntM (key, ys) hYs
                        dsimp only at hK1
                        have hGet1 : get mid.queues key = some e1.2 := by
                          rw [← hK1]; exact (get_eq_some_iff_mem mid.queues wfM.queueKeys e1.1 e1.2).mpr hE1
                        unfold items; rw [hGet1, Option.getD_some]
                        exact hFr1 item (hEqYs ▸ hHdD) hPh (by intro h; cases h)
                      exact ⟨(bD.fireCommandHook wfD.idBound hOwnD hStep).1, wfM, hHdM⟩)
                    _ d1 d2 ⟨b1, hWf1, hHead1⟩ hExtra
                  obtain ⟨b2, wf2, hHead2⟩ := hInvExtra
                  obtain ⟨qF, hFin, hRet⟩ := except_bind_ok hAfterExtra
                  have bWait : QueueClientBound step.state.clients.length
                      (registerPaneWait d2 prep.parent.id (splitWaitPane st prep step)) :=
                    b2.of_fields rfl rfl (Nat.le_refl _)
                  have bFin := bWait.finish wf2.idBound
                    (by rw [hPar]; exact own_of_head_distinct wf2.distinct hHead2 hKeyParentCl)
                    (by rw [hPar]; exact own_of_head_distinct wf2.distinct hHead2 hKeyPrepCl) hFin
                  rw [safe.1] at hRet
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hRet
                  cases hRet
                  have hEnd : ∀ (qG : QueueData), QueueClientBound step.state.clients.length qG →
                      QueueClientBound step.state.clients.length
                        (if qG.pendingNotices.isEmpty = true then qG else { qG with notices := qG.notices ++ qG.pendingNotices, pendingNotices := [] }) := by
                    intro qG bG; split
                    · exact bG
                    · exact bG.of_fields rfl rfl (Nat.le_refl _)
                  apply hEnd
                  split
                  · exact bFin.of_structSame (guard_structSame p st qF prep.parent.client _ _)
                  · exact bFin
                · obtain ⟨hOnlyParent, hJobsNil, hStepOk, hNoAfter, hNoExtra⟩ :=
                    hClCase.resolve_left hLe
                  have noWait : splitWaitPane st prep step = none := by
                    simp [splitWaitPane, hLe]
                  unfold finishDelegated at hEnact
                  simp only [hStepOk, noWait, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                    registerPaneWait_none, Bind.bind, Except.bind, Pure.pure, Except.pure] at hEnact
                  have hExtraNil : (if p.literalCaller then
                      (step.events.filter fun name =>
                        name != bytes "command-error" && (!((p.metadata cmd.name).afterHook) || name != bytes "after-" ++ prep.command.name)).filter
                        ((bytes "after-").isPrefixOf ·)
                      else (step.events.filter fun name =>
                        name != bytes "command-error" && (!((p.metadata cmd.name).afterHook) || name != bytes "after-" ++ prep.command.name))) = [] := by
                    rw [safe.1, if_pos rfl]
                    rw [List.filter_eq_nil_iff]
                    intro nm hNm
                    have hAll := List.all_eq_true.mp hNoExtra nm (List.mem_filter.mp hNm).1
                    cases hPfx : (bytes "after-").isPrefixOf nm <;> simp_all
                  let recQ := recordStep data st prep step
                  have hRecWork : WorkStill data recQ := record_work data st prep step
                  obtain ⟨d1, hDel, hAfterDel⟩ := except_bind_ok hEnact
                  simp only [hExtraNil, List.foldlM_nil, Pure.pure, Except.pure, Bind.bind, Except.bind] at hAfterDel
                  obtain ⟨qF, hFin, hRet⟩ := except_bind_ok hAfterDel
                  have hFinishSimple : qF = setItems (guard p step.state d1 prep.parent.client "end" (contextAt d1 prep.parent.context).control)
                      key ((items (guard p step.state d1 prep.parent.client "end" (contextAt d1 prep.parent.context).control) key).drop 1) := by
                    unfold Queue.finish applyHooks at hFin
                    rw [hCmd] at hNoAfter
                    simp only [hNoAfter, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                      Pure.pure, Except.pure, Bind.bind, Except.bind] at hFin
                    cases hFin; rfl
                  have hTakeFacts : ∀ e ∈ data.queues, ∀ it ∈ e.2,
                      it.id = prep.parent.id ∨ (e.1 = none ∧ it.body = .callback .commandDone) := by
                    intro e hE it hIn
                    rw [hRestore.queues] at hE
                    unfold takeCommandDone at hOnlyParent
                    split at hOnlyParent
                    · next hCond =>
                      have hKeyNone : key = none := by
                        have h2 : key.isNone = true := by simp only [Bool.and_eq_true] at hCond; exact hCond.1.2
                        cases key with
                        | none => rfl
                        | some _ => cases h2
                      cases hLast : (items qP key).getLast? with
                      | none =>
                        simp only [hLast] at hOnlyParent
                        exact Or.inl (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hOnlyParent e hE) it hIn))
                      | some lastIt =>
                        simp only [hLast] at hOnlyParent
                        cases hLb : lastIt.body with
                        | command _ =>
                          simp only [hLb] at hOnlyParent
                          exact Or.inl (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hOnlyParent e hE) it hIn))
                        | callback cb =>
                          cases cb with
                          | commandDone =>
                            simp only [hLb] at hOnlyParent
                            by_cases hK : e.1 = none
                            · have hEqLs : e.2 = items qP none := by
                                have hG := (get_eq_some_iff_mem qP.queues wfP.queueKeys none e.2).mpr (hK ▸ hE)
                                unfold items; rw [hG]; rfl
                              have hRejoin : (items qP none).dropLast ++ [lastIt] = items qP none := by
                                have aux : ∀ (l : List Item) (x : Item), l.getLast? = some x → l.dropLast ++ [x] = l := by
                                  intro l; induction l with
                                  | nil => intro x h; simp at h
                                  | cons a as ih =>
                                    intro x h; cases as with
                                    | nil => simp at h; subst h; simp
                                    | cons b bs =>
                                      simp only [List.getLast?_cons_cons] at h
                                      simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b bs), List.cons_append]
                                      exact congrArg (a :: ·) (ih x h)
                                exact aux (items qP none) lastIt (hKeyNone ▸ hLast)
                              rw [hEqLs, ← hRejoin] at hIn
                              rcases List.mem_append.mp hIn with hDrop | hEnd
                              · have hInPut : (none, (items qP none).dropLast) ∈ (setItems qP key (items qP key).dropLast).queues := by
                                  rw [hKeyNone]
                                  exact (get_eq_some_iff_mem _ (put_keys_nodup qP.queues none _ wfP.queueKeys) none _).mp (get_put_same _ _ _)
                                exact Or.inl (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hOnlyParent _ hInPut) it hDrop))
                              · simp only [List.mem_singleton] at hEnd; subst hEnd
                                exact Or.inr ⟨hK, hLb⟩
                            · have hInPut : e ∈ (setItems qP key (items qP key).dropLast).queues := by
                                have hNe : key ≠ e.1 := fun eq => hK (eq.symm.trans hKeyNone)
                                have hG : get (put qP.queues key (items qP key).dropLast) e.1 = some e.2 := by
                                  rw [get_put_ne _ _ _ _ hNe]
                                  exact (get_eq_some_iff_mem qP.queues wfP.queueKeys e.1 e.2).mpr hE
                                exact (get_eq_some_iff_mem _ (put_keys_nodup qP.queues key _ wfP.queueKeys) e.1 e.2).mp hG
                              exact Or.inl (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hOnlyParent e hInPut) it hIn))
                          | _ =>
                            simp only [hLb] at hOnlyParent
                            exact Or.inl (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hOnlyParent e hE) it hIn))
                    · exact Or.inl (beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hOnlyParent e hE) it hIn))
                  have hDataJobs : data.jobs = [] := by
                    have hJ1 : (takeCommandDone p qP key).1.jobs = qP.jobs := by
                      unfold takeCommandDone; dsimp only; split
                      · cases hL : (items qP key).getLast? with
                        | none => rfl
                        | some l =>
                          dsimp only
                          cases hLb : l.body with
                          | command _ => rfl
                          | callback cb => cases cb <;> rfl
                      · rfl
                    exact hRestore.jobs.trans (hJ1.symm.trans hJobsNil)
                  have hDataNoSrc : ∀ e ∈ data.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid)) := by
                    intro e hE it hIn cid
                    rcases hTakeFacts e hE it hIn with hId | ⟨_, hB⟩
                    · obtain ⟨ys, hYs, hInY⟩ := mem_items_mem_queues (List.mem_of_head? hHeadData)
                      have hEq := nodup_id_unique hWfData.distinct (List.mem_flatMap.mpr ⟨e, hE, hIn⟩)
                        (List.mem_flatMap.mpr ⟨(key, ys), hYs, hInY⟩) (hPar ▸ hId)
                      rw [hEq, hBody]; intro h; cases h
                    · rw [hB]; intro h; cases h
                  have hDelInv : ∀ (evs : List Hooks.Payload) (d d' : QueueData) (hk : Bool),
                      ((∀ cid xs, (some cid, xs) ∈ d.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                       d.jobs = [] ∧
                       (∀ e ∈ d.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid)))) →
                      evs.foldlM (fun acc ev => Queue.enqueueEvent p step.state acc ev hk) d = .ok d' →
                      ((∀ cid xs, (some cid, xs) ∈ d'.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                       d'.jobs = [] ∧
                       (∀ e ∈ d'.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid)))) := by
                    intro evs d d' hk h0 hF
                    exact foldlM_ok_inv
                      (P := fun x =>
                        (∀ cid xs, (some cid, xs) ∈ x.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                        x.jobs = [] ∧
                        (∀ e ∈ x.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid))))
                      _ (fun x ev mid hx hS => by
                        have hN : ∀ y y',
                            ((∀ cid xs, (some cid, xs) ∈ y.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                             y.jobs = [] ∧
                             (∀ e ∈ y.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid)))) →
                            Queue.notifyEventWaiters p step.state y ev = .ok y' →
                            ((∀ cid xs, (some cid, xs) ∈ y'.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                             y'.jobs = [] ∧
                             (∀ e ∈ y'.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid)))) := by
                          intro y y' hy hNy
                          unfold Queue.notifyEventWaiters at hNy
                          obtain ⟨res, hFd, hR⟩ := except_bind_ok hNy; cases hR
                          exact foldlM_ok_inv
                            (P := fun (acc : QueueData × List EventWaiter) =>
                              (∀ cid xs, (some cid, xs) ∈ acc.1.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                              acc.1.jobs = [] ∧
                              (∀ e ∈ acc.1.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid))))
                            _ (fun acc w _ hAcc hStep => by
                              obtain ⟨qd, kept⟩ := acc; dsimp only at hStep
                              split at hStep
                              · cases hStep; exact hAcc
                              · have hPr : StructSame qd (if w.verbose = true then (eventPrintFields ev).foldl
                                    (fun q pair => print step.state q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd else qd) := by
                                  split
                                  · exact foldl_structSame _ _ qd fun a pr => print_structSame step.state a _ _
                                  · exact StructSame.refl qd
                                have hP : (∀ cid xs, (some cid, xs) ∈ (if w.verbose = true then (eventPrintFields ev).foldl
                                      (fun q pair => print step.state q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd else qd).queues →
                                      ∀ it ∈ xs, it.id = prep.parent.id) ∧
                                    (if w.verbose = true then (eventPrintFields ev).foldl
                                      (fun q pair => print step.state q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd else qd).jobs = [] ∧
                                    (∀ e ∈ (if w.verbose = true then (eventPrintFields ev).foldl
                                      (fun q pair => print step.state q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd else qd).queues,
                                      ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid))) := by
                                  rw [hPr.queues, hPr.jobs]; exact hAcc
                                have hContP : (∀ cid xs, (some cid, xs) ∈ (Queue.continueItems (if w.verbose = true then (eventPrintFields ev).foldl
                                      (fun q pair => print step.state q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd else qd) [w.item]).queues →
                                      ∀ it ∈ xs, it.id = prep.parent.id) ∧
                                    (Queue.continueItems (if w.verbose = true then (eventPrintFields ev).foldl
                                      (fun q pair => print step.state q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd else qd) [w.item]).jobs = [] ∧
                                    (∀ e ∈ (Queue.continueItems (if w.verbose = true then (eventPrintFields ev).foldl
                                      (fun q pair => print step.state q ((itemAt qd w.item).bind Item.client) (pair.1 ++ ([61] : Bytes) ++ pair.2)) qd else qd) [w.item]).queues,
                                      ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid))) := by
                                  refine ⟨?_, hP.2.1, ?_⟩
                                  · intro cid xs hm it hit
                                    obtain ⟨⟨k, orig⟩, hOrig, hEq⟩ := List.mem_map.mp hm; cases hEq
                                    obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hit
                                    have hId : (if (o.id == w.item) = true then { o with phase := .continued } else o).id = o.id := by split <;> rfl
                                    rw [hId]; exact hP.1 cid orig hOrig o hO
                                  · intro e hE it hit cid
                                    obtain ⟨⟨k, orig⟩, hOrig, rfl⟩ := List.mem_map.mp hE
                                    obtain ⟨o, hO, rfl⟩ := List.mem_map.mp hit
                                    have hB : (if (o.id == w.item) = true then { o with phase := .continued } else o).body = o.body := by split <;> rfl
                                    rw [hB]; exact hP.2.2 (k, orig) hOrig o hO cid
                                cases hWf : w.filter with
                                | none =>
                                  simp only [hWf, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                                  cases hStep; exact hContP
                                | some template =>
                                  simp only [hWf] at hStep
                                  split at hStep
                                  · cases hStep
                                  · next expanded _ =>
                                    cases hAcc' : (!expanded.isEmpty && expanded != [48]) with
                                    | true =>
                                      simp only [hAcc', ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                                      cases hStep; exact hContP
                                    | false =>
                                      simp only [hAcc', Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                                      cases hStep; exact hP)
                            y.eventWaiters (y, []) res hy hFd
                        unfold Queue.enqueueEvent at hS; dsimp only at hS
                        split at hS
                        · obtain ⟨y1, h1, h2⟩ := except_bind_ok hS
                          apply hN y1 mid _ h2
                          unfold Queue.enqueueHook at h1; dsimp only at h1
                          cases hOpt : hookOption (ev.snapshot.getD step.state)
                              (validCurrent (toFind p.given (ev.snapshot.getD step.state)) (Hooks.recover p.given (ev.snapshot.getD step.state) ev.target)) ev.name with
                          | none =>
                            simp only [hOpt, Pure.pure, Except.pure, Except.ok.injEq] at h1
                            subst h1; exact hx
                          | some loc =>
                            obtain ⟨owner, entry⟩ := loc
                            simp only [hOpt] at h1
                            obtain ⟨res, hFd, hR⟩ := except_bind_ok h1; cases hR
                            have hFdInv : res.2 = none ∧
                                (∀ cid xs, (some cid, xs) ∈ res.1.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                                res.1.jobs = [] ∧
                                (∀ e ∈ res.1.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid))) := by
                              refine foldlM_ok_inv
                                (P := fun (acc : QueueData × Option Nat) => acc.2 = none ∧
                                  (∀ cid xs, (some cid, xs) ∈ acc.1.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                                  acc.1.jobs = [] ∧
                                  (∀ e ∈ acc.1.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid))))
                                _ ?_ _ _ res ⟨rfl, hx.1, hx.2.1, hx.2.2⟩ hFd
                              intro acc pr _ hAcc hSt'
                              obtain ⟨qd, tl⟩ := acc; obtain ⟨hTl, h1, h2, h3⟩ := hAcc; subst hTl
                              obtain ⟨index, text⟩ := pr
                              dsimp only at hSt'
                              simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hSt'
                              cases hHc : p.hookCommands (ev.snapshot.getD step.state) owner ev.name index text with
                              | some cmds =>
                                simp only [hHc, Pure.pure, Except.pure, Except.ok.injEq] at hSt'; cases hSt'
                                refine ⟨rfl, ?_, h2, ?_⟩
                                · intro cid xs hm
                                  rcases put_mem qd.queues none _ (some cid, xs) hm with hEq | hOld
                                  · cases hEq
                                  · exact h1 cid xs hOld
                                · intro e hE it hit cid
                                  rcases put_mem qd.queues none _ e hE with rfl | hOld
                                  · rcases List.mem_append.mp hit with hOldIt | hNewIt
                                    · obtain ⟨ys, hYs, hInY⟩ := mem_items_mem_queues hOldIt
                                      exact h3 (none, ys) hYs it hInY cid
                                    · exact commandBodies_no_sourceComplete cmds it.body (mkItems_body qd none _ _ it hNewIt) (some cid)
                                  · exact h3 e hOld it hit cid
                              | none =>
                                simp only [hHc] at hSt'
                                let curE := validCurrent (toFind p.given (ev.snapshot.getD step.state))
                                  (Hooks.recover p.given (ev.snapshot.getD step.state) ev.target)
                                let basePc := p.parseContext (ev.snapshot.getD step.state) { client := none, current := curE } curE
                                let pcE := { basePc with flags := if Options.isUser ev.name then { basePc.flags with oneGroup := true }
                                  else { oneGroup := true, noAlias := true, parseOnly := true } }
                                have hSm := parseInto_structSame p pcE qd false text
                                cases hPr : parseInto p pcE qd false text with
                                | mk qPr prPair =>
                                  obtain ⟨resP, _⟩ := prPair
                                  have hSm' : StructSame qd qPr := by rw [hPr] at hSm; exact hSm
                                  have hSt2 : (match (parseInto p pcE qd false text).2.1 with
                                      | .error _ => if Options.isUser ev.name then Except.ok ((parseInto p pcE qd false text).1, none)
                                          else Except.error (bytes "stored hook command list unavailable")
                                      | .ok cmds => Except.ok (Queue.append (parseInto p pcE qd false text).1 none
                                          (freshContext (countHook p x owner ev.name)
                                            { current := curE, savedTarget := saveContextTarget (ev.snapshot.getD step.state) curE,
                                              noHooks := true, formats := Hooks.formats ev, globalHook := true }).2
                                          (commandBodies cmds), none)) = Except.ok _ := hSt'
                                  rw [hPr] at hSt2
                                  dsimp only at hSt2
                                  cases resP with
                                  | error _ =>
                                    cases hU : Options.isUser ev.name with
                                    | false => simp [hU] at hSt2
                                    | true =>
                                      simp only [hU, ↓reduceIte, Except.ok.injEq] at hSt2
                                      cases hSt2
                                      exact ⟨rfl, fun cid xs hm => h1 cid xs (hSm'.queues ▸ hm),
                                        hSm'.jobs.trans h2, fun e hE => h3 e (hSm'.queues ▸ hE)⟩
                                  | ok cmds =>
                                    simp only [Except.ok.injEq] at hSt2
                                    cases hSt2
                                    refine ⟨rfl, ?_, hSm'.jobs.trans h2, ?_⟩
                                    · intro cid xs hm
                                      rcases put_mem qPr.queues none _ (some cid, xs) hm with hEq | hOld
                                      · cases hEq
                                      · exact h1 cid xs (hSm'.queues ▸ hOld)
                                    · intro e hE it hit cid
                                      rcases put_mem qPr.queues none _ e hE with rfl | hOld
                                      · rcases List.mem_append.mp hit with hOldIt | hNewIt
                                        · obtain ⟨ys, hYs, hInY⟩ := mem_items_mem_queues hOldIt
                                          exact h3 (none, ys) (hSm'.queues ▸ hYs) it hInY cid
                                        · exact commandBodies_no_sourceComplete cmds it.body (mkItems_body qPr none _ _ it hNewIt) (some cid)
                                      · exact h3 e (hSm'.queues ▸ hOld) it hit cid
                            exact hFdInv.2
                        · exact hN x mid hx hS)
                      evs d d' h0 hF
                  have hD1Props : (∀ cid xs, (some cid, xs) ∈ d1.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                      d1.jobs = [] ∧
                      (∀ e ∈ d1.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid))) := by
                    have hRec0 : (∀ cid xs, (some cid, xs) ∈ recQ.queues → ∀ it ∈ xs, it.id = prep.parent.id) ∧
                        recQ.jobs = [] ∧
                        (∀ e ∈ recQ.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid))) := by
                      refine ⟨?_, hRecWork.jobs.trans hDataJobs, fun e hE => hDataNoSrc e (hRecWork.queues ▸ hE)⟩
                      intro cid xs hm it hit
                      rw [hRecWork.queues] at hm
                      rcases hTakeFacts (some cid, xs) hm it hit with hEq | ⟨hN, _⟩
                      · exact hEq
                      · cases hN
                    unfold delegatedEvents at hDel
                    split at hDel
                    · cases hDel; exact hRec0
                    · exact hDelInv _ { monitorFilter step.state recQ with pendingHooks := none } d1 _ hRec0 hDel
                  have wfRec : recQ.WellFormed :=
                    (wellFormedWith_none_iff recQ).mp (recordStep_wf ((wellFormedWith_none_iff data).mpr hWfData) st prep step)
                  obtain ⟨hWf1, _, hEnt1⟩ := delegatedEvents_wf wfRec p st prep step d1 hDel
                  have hHeadRec : (items recQ key).head? = some item := by
                    unfold items; rw [hRecWork.queues]; exact hHeadData
                  have hHead1 : (items d1 key).head? = some item := by
                    obtain ⟨ys, hYs, _⟩ := mem_items_mem_queues (List.mem_of_head? hHeadRec)
                    have hEqYs : items recQ key = ys := by
                      unfold items; rw [(get_eq_some_iff_mem recQ.queues wfRec.queueKeys key ys).mpr hYs]; rfl
                    obtain ⟨e1, hE1, hK1, hFr1⟩ := hEnt1 (key, ys) hYs
                    dsimp only at hK1
                    have hGet1 : get d1.queues key = some e1.2 := by
                      rw [← hK1]; exact (get_eq_some_iff_mem d1.queues hWf1.queueKeys e1.1 e1.2).mpr hE1
                    unfold items; rw [hGet1, Option.getD_some]
                    exact hFr1 item (hEqYs ▸ hHeadRec) hPh
                  let d1G := guard p step.state d1 prep.parent.client "end" (contextAt d1 prep.parent.context).control
                  have hSg1 : StructSame d1 d1G := guard_structSame p step.state d1 prep.parent.client "end" _
                  have hSingleKey : ∀ cid, key = some cid → (items d1G (some cid)).drop 1 = [] := by
                    intro cid hK; subst hK
                    have hHdG : (items d1G (some cid)).head? = some item := by
                      unfold items; rw [hSg1.queues]; exact hHead1
                    cases hLs : items d1G (some cid) with
                    | nil => rfl
                    | cons hd tl =>
                      rw [hLs] at hHdG; cases hHdG
                      cases tl with
                      | nil => rfl
                      | cons t2 ts =>
                        have hIn2 : t2 ∈ items d1 (some cid) := by
                          have : t2 ∈ items d1G (some cid) := by rw [hLs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
                          unfold items at this ⊢; rwa [hSg1.queues] at this
                        obtain ⟨ys, hYs, _⟩ := mem_items_mem_queues hIn2
                        have hEqYs : items d1 (some cid) = ys := by
                          unfold items; rw [(get_eq_some_iff_mem d1.queues hWf1.queueKeys (some cid) ys).mpr hYs]; rfl
                        have hYsCons : ys = item :: t2 :: ts := by
                          rw [← hEqYs]; unfold items at hLs ⊢; rwa [← hSg1.queues]
                        have hT2Id : t2.id = item.id := hPar ▸ hD1Props.1 cid ys hYs t2 (by rw [hYsCons]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
                        have hSub : ys.Sublist d1.allItems := by
                          unfold QueueData.allItems
                          have aux : ∀ (l : List (Option Nat × List Item)) (x : Option Nat × List Item),
                              x ∈ l → x.2.Sublist (l.flatMap Prod.snd) := by
                            intro l x hx; induction l with
                            | nil => cases hx
                            | cons a as ih =>
                              rw [List.flatMap_cons]
                              rcases List.mem_cons.mp hx with rfl | hm
                              · exact List.sublist_append_left x.2 _
                              · exact (ih hm).trans (List.sublist_append_right _ _)
                          exact aux d1.queues (some cid, ys) hYs
                        have hNd : (ys.map Item.id).Nodup := (hSub.map Item.id).nodup hWf1.distinct
                        rw [hYsCons, List.map_cons, List.map_cons, List.nodup_cons] at hNd
                        exact (hNd.1 (hT2Id ▸ List.mem_cons_self ..)).elim
                  have hDropEmpty : ∀ cid xs, (some cid, xs) ∈ qF.queues → xs = [] := by
                    rw [hFinishSimple]
                    intro cid xs hm
                    rcases put_mem_nodup d1G.queues (hSg1.queues ▸ hWf1.queueKeys) key _ (some cid, xs) hm with hEq | ⟨hOld, hNeq⟩
                    · cases hEq; exact hSingleKey cid rfl
                    · rw [hSg1.queues] at hOld
                      cases xs with
                      | nil => rfl
                      | cons hd tl =>
                        have hHdId : hd.id = item.id := hPar ▸ hD1Props.1 cid (hd :: tl) hOld hd (List.mem_cons_self ..)
                        obtain ⟨ys, hYs, hInY⟩ := mem_items_mem_queues (List.mem_of_head? hHead1)
                        have hSameEntry := nodup_queue_entry_unique hWf1 hOld hYs (List.mem_cons_self ..) hInY hHdId
                        exact absurd (Prod.mk.inj hSameEntry).1 hNeq
                  have hJobsEmpty : qF.jobs = [] := by
                    rw [hFinishSimple]; exact hSg1.jobs.trans hD1Props.2.1
                  have hNoSrcF : ∀ e ∈ qF.queues, ∀ it ∈ e.2, ∀ cid, it.body ≠ .callback (.sourceComplete (some cid)) := by
                    rw [hFinishSimple]
                    intro e hE it hit cid
                    rcases put_mem d1G.queues key _ e hE with rfl | hOld
                    · have hInG : it ∈ items d1G key := List.mem_of_mem_drop hit
                      obtain ⟨ys, hYs, hInY⟩ := mem_items_mem_queues hInG
                      exact hD1Props.2.2 (key, ys) (hSg1.queues ▸ hYs) it hInY cid
                    · exact hD1Props.2.2 e (hSg1.queues ▸ hOld) it hit cid
                  have bFin : QueueClientBound step.state.clients.length qF :=
                    (QueueClientBound.zero_of_empty_client_queues hDropEmpty hJobsEmpty hNoSrcF).mono (Nat.zero_le _)
                  rw [safe.1] at hRet
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hRet
                  cases hRet
                  have hEnd : ∀ (qG : QueueData), QueueClientBound step.state.clients.length qG →
                      QueueClientBound step.state.clients.length
                        (if qG.pendingNotices.isEmpty = true then qG else { qG with notices := qG.notices ++ qG.pendingNotices, pendingNotices := [] }) := by
                    intro qG bG; split
                    · exact bG
                    · exact bG.of_fields rfl rfl (Nat.le_refl _)
                  apply hEnd
                  split
                  · exact bFin.of_structSame (guard_structSame p st qF prep.parent.client "end" _)
                  · exact bFin

theorem QueueClientBound.advance {p : Params} {q : QState} {scan : Scan}
    (safe : DelegateClientSafe p) (wf : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true)
    (b : QueueClientBound q.state.clients.length q.queue) :
    match Queue.advance p q (Queue.action p q.queue scan) scan with
    | .ok (next, _) => QueueClientBound next.state.clients.length next.queue
    | .error (.done final) | .error (.blocked final) => QueueClientBound final.state.clients.length final.queue
    | .error (.outside _) | .error .exhausted => True := by
  cases hAct : Queue.action p q.queue scan with
  | stop =>
    simp only [Queue.advance, stopped]
    by_cases hE : (q.queue.queues.any (fun entry => !entry.2.isEmpty)) = true
    · simp only [hE, ↓reduceIte]; exact b
    · simp only [hE, Bool.false_eq_true, ↓reduceIte]; exact b
  | outside _ =>
    simp only [Queue.advance]
  | rescan =>
    simp only [Queue.advance]
    exact b
  | complete job =>
    have hMem : job ∈ q.queue.jobs := action_complete_mem p q.queue scan job hAct
    simp only [Queue.advance]
    cases hComp : Queue.completeJob p q.state q.queue job with
    | error _ => trivial
    | ok data => exact b.completeJob wf hMem hComp
  | fire key item rest =>
    have hHd : (items q.queue key).head? = some item := by
      unfold Queue.action at hAct
      cases hD : scan.keys.dropWhile (fun k => !(items q.queue k).head?.any (·.phase != .waiting)) with
      | nil =>
        simp only [hD] at hAct
        split at hAct
        · cases hAct
        · split at hAct
          · cases hAct
          · cases hCh : (p.chooseJob (q.queue.jobs.map (·.id))).bind (fun id => q.queue.jobs.find? (·.id == id)) <;> simp [hCh] at hAct
      | cons k0 rs0 =>
        simp only [hD] at hAct
        cases hH : (items q.queue k0).head? with
        | none => simp [hH] at hAct
        | some it0 =>
          simp only [hH, Action.fire.injEq] at hAct
          obtain ⟨rfl, rfl, _⟩ := hAct
          exact hH
    simp only [Queue.advance]
    cases hFire : Queue.fireItem p q.state q.queue key item with
    | error _ => trivial
    | ok next => exact b.fireItem safe wf hCfg hHd hFire

end Tmuxspec.Server.Queue
