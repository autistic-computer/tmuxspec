import Tmuxspec.Server.SessionsWfRekey

namespace Tmuxspec.Server.Sessions

def OtherSessions (before after : State) (id : Nat) : Prop :=
  ∀ a, a.id ≠ id → (a ∈ after.sessions ↔ a ∈ before.sessions)

theorem otherSessions_refl (st : State) (id : Nat) : OtherSessions st st id :=
  fun _ _ => Iff.rfl

theorem OtherSessions.trans {a b c : State} {id : Nat}
    (ab : OtherSessions a b id) (bc : OtherSessions b c id) : OtherSessions a c id :=
  fun s ne => (bc s ne).trans (ab s ne)

theorem replaceSession_other {st : State} {s : Session} : OtherSessions st (replaceSession st s) s.id := by
  intro a ne
  constructor
  · intro ha
    rcases replaceSession_member_cases ha with rfl | hm
    · exact (ne rfl).elim
    · exact hm.1
  · exact fun ha => replaceSession_member_other ha ne

theorem replaceSession_twice {st : State} {s t : Session} (same : s.id = t.id) :
    replaceSession (replaceSession st s) t = replaceSession st t := by
  have sessions : (replaceSession (replaceSession st s) t).sessions = (replaceSession st t).sessions := by
    simp only [replaceSession, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro a ha
    by_cases eq : a.id = s.id <;> simp [same, same ▸ eq]
  cases st
  simp_all [replaceSession]

theorem selectIndex_view (s : Session) (i : Nat)
    (stamp : Option (Nat × Nat) := none) :
    (selectIndex s i stamp).id = s.id ∧ (selectIndex s i stamp).links = s.links := by
  unfold selectIndex
  split <;> exact ⟨rfl, rfl⟩

theorem select_clients (st : State) (s : Session) (i : Nat) : (select st s i).1.clients = st.clients := by
  unfold select
  split <;> rfl

theorem detach_clients (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    (detach st s l pin).1.clients = st.clients := by
  have released (a : State) (wid : Nat) (pin : Option Nat) :
      (releaseWindow a wid pin).1.clients = a.clients := by
    unfold releaseWindow
    split <;> rfl
  have destroyed :
      (destroySession st s pin).1.clients = st.clients := by
    unfold destroySession
    generalize sessionLinkOrder s = links
    let visit := fun (a : State × List String) (l : Winlink) =>
      let later := (links.dropWhile (·.index != l.index)).drop 1
      let p := if later.any (·.window == l.window) then some l.window else pin
      let (state, events) := releaseWindow a.1 l.window p
      (state, a.2 ++ ["window-unlinked"] ++ events)
    have same (ls : List Winlink) (acc : State × List String) :
        (ls.foldl visit acc).1.clients = acc.1.clients := by
      induction ls generalizing acc with
      | nil => rfl
      | cons _ _ ih =>
        rw [List.foldl_cons, ih]
        exact released _ _ _
    exact same links _
  unfold detach
  split
  · exact destroyed
  · split
    · dsimp only
      split
      · unfold dropLink
        rw [released]
        exact select_clients _ _ _
      · exact released _ _ _
    · exact released _ _ _

theorem detach_sessions_effect (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    if s.links.length = 1 then
      (detach st s l pin).1.sessions = (removeSession st s.id).sessions
    else
      ∃ t : Session, t.id = s.id ∧ t.links = s.links.filter (·.index != l.index) ∧
        (detach st s l pin).1.sessions = (replaceSession st t).sessions := by
  unfold detach
  by_cases only : s.links.length = 1
  · simp only [only, beq_self_eq_true, ite_true]
    exact destroySession_sessions _ _ _
  · simp only [beq_iff_eq, only, ite_false]
    split
    · split
      next idx _ =>
        let stamp := some (st.nextWindow, st.clock + 1)
        let t := eraseLink (selectIndex s idx stamp) l.index
        have id : t.id = s.id := (selectIndex_view s idx stamp).1
        have links : t.links = s.links.filter (·.index != l.index) :=
          congrArg (List.filter (fun q : Winlink => q.index != l.index)) (selectIndex_view s idx stamp).2
        unfold select
        split
        next same =>
          have eq : selectIndex s idx stamp = s := by simp [selectIndex, same]
          refine ⟨t, id, links, ?_⟩
          simp [dropLink, releaseWindow_sessions, clearLinkMark, t, eq]
        next different =>
          refine ⟨t, id, links, ?_⟩
          simp only [dropLink, releaseWindow_sessions]
          change (replaceSession (replaceSession st (selectIndex s idx stamp)) t).sessions = _
          rw [replaceSession_twice (s := selectIndex s idx stamp) (t := t) rfl]
      · refine ⟨eraseLink s l.index, rfl, rfl, ?_⟩
        exact releaseWindow_sessions _ _ _
    · refine ⟨eraseLink s l.index, rfl, rfl, ?_⟩
      exact releaseWindow_sessions _ _ _

theorem detach_other (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    OtherSessions st (detach st s l pin).1 s.id := by
  have path := detach_sessions_effect st s l pin
  split at path
  · intro a ne
    simp [path, removeSession, ne]
  · obtain ⟨t, id, _, path⟩ := path
    intro a ne
    rw [path]
    exact replaceSession_other a (fun h => ne (h.trans id))

theorem pending_distinct {s : Session} (valid : s.Valid) :
    (s.links.map Winlink.index).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact valid.linkOrder.imp Nat.ne_of_lt

def KillPending (old : Session) (wid : Nat) (pending : List Winlink) (st : State) : Prop :=
  ∀ s ∈ st.sessions, s.id = old.id →
    (∀ l ∈ pending, l ∈ s.links) ∧ (∀ l ∈ old.links, l.window ≠ wid → l ∈ s.links)

theorem killFromSession_open (old : Session) (wid : Nat) (acc : State × List String)
    (wf : OpenWF acc.1 [wid]) (member : old ∈ acc.1.sessions)
    (safe : old.links.all (·.window == wid) = true → dispositionNeeded acc.1 old = false) :
    let out := killFromSession old wid acc
    OpenWF out.1 [wid] ∧ OtherSessions acc.1 out.1 old.id ∧ out.1.clients = acc.1.clients := by
  unfold killFromSession
  have nd := pending_distinct (wf.registry.sessionsValid old member)
  let visit := fun (acc : State × List String) (l : Winlink) =>
    if l.window != wid then acc else
      match sessionById acc.1 old.id with
      | none => acc
      | some s =>
        let (st, emitted) := detach acc.1 s l (some wid)
        (st, acc.2 ++ emitted)
  have fold (pending : List Winlink) (a : State × List String)
      (wf : OpenWF a.1 [wid]) (rem : KillPending old wid pending a.1)
      (unique : (pending.map Winlink.index).Nodup)
      (free : old.links.all (·.window == wid) = true → dispositionNeeded a.1 old = false) :
      OpenWF (pending.foldl visit a).1 [wid] ∧ OtherSessions a.1 (pending.foldl visit a).1 old.id ∧
        (pending.foldl visit a).1.clients = a.1.clients := by
    induction pending generalizing a with
    | nil => exact ⟨wf, otherSessions_refl _ _, rfl⟩
    | cons l rest ih =>
      obtain ⟨unused, ndTail⟩ := List.nodup_cons.mp unique
      have weaken : KillPending old wid rest a.1 := fun s hs id =>
        let h := rem s hs id
        ⟨fun b hb => h.1 b (List.mem_cons_of_mem _ hb), h.2⟩
      change _ ∧ _ ∧ _
      rw [List.foldl_cons]
      by_cases victim : l.window = wid
      · cases found : sessionById a.1 old.id with
        | none => simpa [visit, victim, found] using ih a wf weaken ndTail free
        | some s =>
          obtain ⟨hs, sid⟩ := session_lookup found
          have hit := (rem s hs sid).1 l (by simp)
          have freeS (only : s.links.length = 1) : dispositionNeeded a.1 s = false := by
            have all : old.links.all (·.window == wid) = true := by
              apply List.all_eq_true.mpr
              intro q hq
              by_cases win : q.window = wid
              · simp [win]
              · have kept := (rem s hs sid).2 q hq win
                obtain ⟨onlyLink, eq⟩ := List.length_eq_one_iff.mp only
                have a : q = onlyLink := List.mem_singleton.mp (eq ▸ kept)
                have b : l = onlyLink := List.mem_singleton.mp (eq ▸ hit)
                exact (win (by rw [a, ← b, victim])).elim
            simpa [dispositionNeeded, sid] using free all
          let output := visit a l
          have eq : output.1 = (detach a.1 s l (some wid)).1 := by simp [output, visit, victim, found]
          have safe := detach_open (pin := some wid) wf hs hit freeS
          have after : OpenWF output.1 [wid] := by
            rw [eq]
            exact safe.mono (by simp)
          have stable : OtherSessions a.1 output.1 old.id := by
            simpa [eq, sid] using detach_other a.1 s l (some wid)
          have clients : output.1.clients = a.1.clients := eq ▸ detach_clients _ _ _ _
          have cont : KillPending old wid rest output.1 := by
            intro t ht tid
            rw [eq] at ht
            have effect := detach_sessions_effect a.1 s l (some wid)
            split at effect
            · have hk := List.mem_filter.mp (effect ▸ ht)
              simp [tid, sid] at hk
            · obtain ⟨changed, cid, lc, effect⟩ := effect
              rcases replaceSession_member_cases (effect ▸ ht) with rfl | ⟨_, ne⟩
              · simp only [lc, List.mem_filter]
                refine ⟨?_, ?_⟩
                · intro p hp
                  have diff : p.index ≠ l.index := fun h =>
                    unused (h ▸ List.mem_map_of_mem (f := Winlink.index) hp)
                  exact ⟨(weaken s hs sid).1 p hp, by simp [diff]⟩
                · intro p hp win
                  have belongs := (weaken s hs sid).2 p hp win
                  have order := pending_distinct (wf.registry.sessionsValid s hs)
                  have diff : p.index ≠ l.index := fun ix =>
                    win ((congrArg Winlink.window (registryId_inj Winlink.index order belongs hit ix)).trans victim)
                  exact ⟨belongs, by simp [diff]⟩
              · exact (ne (tid.trans (cid.trans sid).symm)).elim
          have finished := ih output after cont ndTail (by simpa [dispositionNeeded, clients] using free)
          exact ⟨finished.1, stable.trans finished.2.1, finished.2.2.trans clients⟩
      · simpa [visit, victim] using ih a wf weaken ndTail free
  refine fold old.links acc wf ?_ nd safe
  intro s hs id
  have eq := registryId_inj Session.id wf.registry.sessionIds hs member id
  subst s
  exact ⟨fun _ h => h, fun _ h _ => h⟩

def renumberIfCollision (g : Given) (st : State) (sid : Nat) : Bool :=
  (sessionById st sid).any fun s =>
    optionNumber g st (.session sid) "renumber-windows" != 0 && renumberCollision g st s

theorem renumber_open_if_safe {g : Given} {st : State} {s : Session} {orphans : List Nat}
    (wf : OpenWF st orphans) (hs : s ∈ st.sessions) (safe : renumberCollision g st s = false) :
    OpenWF (renumber g st s) orphans := by
  by_cases fits : s.links.length ≤ maxIndex - baseIndex g st s + 1
  · apply renumber_open wf hs
    simpa [renumberCollision, fits] using safe
  · simpa [renumber, Nat.lt_of_not_ge fits] using wf

theorem renumberIf_open {g : Given} {st : State} {sid : Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (safe : renumberIfCollision g st sid = false) :
    OpenWF (renumberIf g st sid) orphans ∧
      OtherSessions st (renumberIf g st sid) sid ∧ (renumberIf g st sid).clients = st.clients := by
  cases found : sessionById st sid with
  | none =>
    have eq : renumberIf g st sid = st := by simp [renumberIf, found]
    rw [eq]
    exact ⟨wf, otherSessions_refl _ _, rfl⟩
  | some s =>
    obtain ⟨member, id⟩ := session_lookup found
    by_cases on : (optionNumber g st (.session sid) "renumber-windows" != 0) = true
    · have eq : renumberIf g st sid = renumber g st s := by
        simp only [renumberIf, found, on, ite_true]
      rw [eq]
      have safe' : renumberCollision g st s = false := by
        simpa only [renumberIfCollision, found, Option.any_some, on, Bool.true_and] using safe
      refine ⟨renumber_open_if_safe wf member safe', ?_, ?_⟩
      · have stable (t : Session) (sameId : t.id = sid) :
            OtherSessions st (replaceSession st t) sid := sameId ▸ replaceSession_other
        unfold renumber
        dsimp only
        split
        · exact otherSessions_refl _ _
        · exact stable _ id
      · unfold renumber
        dsimp only
        split <;> rfl
    · have eq : renumberIf g st sid = st := by simp only [renumberIf, found, on, Bool.false_eq_true, ite_false]
      rw [eq]
      exact ⟨wf, otherSessions_refl _ _, rfl⟩

def killWindowFoldCollision (g : Given) (wid : Nat) (rekey : Bool) :
    List Session → State × List String → Bool
  | [], _ => false
  | s :: ss, acc =>
    let (st, events) := killFromSession s wid acc
    if rekey then
      renumberIfCollision g st s.id ||
        killWindowFoldCollision g wid rekey ss (renumberIf g st s.id, events)
    else killWindowFoldCollision g wid rekey ss (st, events)

def killWindowIdCollision (g : Given) (st : State) (wid : Nat) (rekey : Bool) : Bool :=
  killWindowFoldCollision g wid rekey (sessionsLinking st wid) (st, [])

def CanRemoveWindow (st : State) (wid : Nat) : Prop :=
  ∀ s ∈ sessionsLinking st wid,
    s.links.all (·.window == wid) = true → dispositionNeeded st s = false

theorem canKill_outcomes (st : State) (wid : Nat) :
    Outcomes (canKill st wid) (fun _ => CanRemoveWindow st wid) DeferredOutside := by
  unfold canKill CanRemoveWindow
  generalize sessionsLinking st wid = ss
  induction ss with
  | nil => simp [Outcomes, pure, Except.pure, bind, Except.bind]
  | cons s ss ih =>
    rw [List.forIn_cons]
    by_cases grouped : s.group.isSome = true
    · simp only [grouped, ite_true, bind, Except.bind]
      exact ⟨_, _, rfl⟩
    · by_cases clients : (s.links.all (·.window == wid) && dispositionNeeded st s) = true
      · simp only [grouped, clients, ite_true, bind, Except.bind]
        exact ⟨_, _, rfl⟩
      · simp only [grouped, clients, pure, Except.pure, bind, Except.bind]
        refine ih.mono (fun _ tail x hm all => ?_) (fun _ he => he)
        rcases List.mem_cons.mp hm with rfl | hm
        · simpa [all] using clients
        · exact tail _ hm all

theorem killWindow_fold_open (g : Given) (wid : Nat) (rekey : Bool) (ss : List Session)
    (acc : State × List String) (wf : OpenWF acc.1 [wid])
    (unique : (ss.map Session.id).Nodup)
    (members : ∀ s ∈ ss, s ∈ acc.1.sessions)
    (free : ∀ s ∈ ss, s.links.all (·.window == wid) = true → dispositionNeeded acc.1 s = false)
    (safe : killWindowFoldCollision g wid rekey ss acc = false) :
    OpenWF (ss.foldl (fun acc s =>
      let (st, events) := killFromSession s wid acc
      (if rekey then renumberIf g st s.id else st, events)) acc).1 [wid] := by
  induction ss generalizing acc with
  | nil => exact wf
  | cons s ss ih =>
    obtain ⟨unused, tail⟩ := List.nodup_cons.mp unique
    have killed := killFromSession_open s wid acc wf (members s (by simp)) (free s (by simp))
    let stage := killFromSession s wid acc
    let next : State × List String := (if rekey then renumberIf g stage.1 s.id else stage.1, stage.2)
    have result :
        OpenWF next.1 [wid] ∧ OtherSessions acc.1 next.1 s.id ∧ next.1.clients = acc.1.clients ∧
          killWindowFoldCollision g wid rekey ss next = false := by
      cases rekey
      · exact ⟨killed.1, killed.2.1, killed.2.2, safe⟩
      · have stageSafe : renumberIfCollision g stage.1 s.id = false ∧
            killWindowFoldCollision g wid true ss next = false := by
          simpa only [next, stage, killWindowFoldCollision, ite_true, Bool.or_eq_false_iff] using safe
        have after := renumberIf_open killed.1 stageSafe.1
        exact ⟨after.1, killed.2.1.trans after.2.1, after.2.2.trans killed.2.2, stageSafe.2⟩
    rw [List.foldl_cons]
    apply ih next result.1 tail _ _ result.2.2.2
    · intro a ha
      have ne : a.id ≠ s.id := fun eq => unused (eq ▸ List.mem_map_of_mem (f := Session.id) ha)
      exact (result.2.1 a ne).mpr (members a (List.mem_cons_of_mem _ ha))
    · intro a ha all
      simpa [dispositionNeeded, result.2.2.1] using free a (List.mem_cons_of_mem _ ha) all

theorem killWindowId_wf (g : Given) (st : State) (wid : Nat) (rekey : Bool)
    (wf : WellFormed st) (free : CanRemoveWindow st wid)
    (safe : killWindowIdCollision g st wid rekey = false) :
    WellFormed (killWindowId g st wid rekey).1 := by
  unfold killWindowId
  apply releaseWindow_close (wid := wid)
  apply killWindow_fold_open g wid rekey _ (st, []) (OpenWF.of_wellFormed wf [wid])
  · exact (List.filter_sublist.map _).nodup wf.sessionIds
  · exact fun s hs => (List.mem_filter.mp hs).1
  · exact free
  · exact safe

theorem killWindowFold_no_rekey (g : Given) (wid : Nat) (ss : List Session)
    (acc : State × List String) : killWindowFoldCollision g wid false ss acc = false := by
  induction ss generalizing acc with
  | nil => rfl
  | cons s ss ih => exact ih (killFromSession s wid acc)

end Tmuxspec.Server.Sessions
