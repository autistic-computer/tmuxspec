import Tmuxspec.Server.GroupsLinksThm
import Tmuxspec.Server.SessionsWfPlainState

namespace Tmuxspec.Server.Groups

open Sessions

def SynchronizedExcept (st : State) (exempt : Option Bytes) : Prop :=
  ∀ a ∈ st.sessions, ∀ b ∈ st.sessions, a.group.isSome = true →
    a.group = b.group → a.group ≠ exempt → a.links = b.links

def SameGroupBaseIndex (g : Given) (st : State) : Prop :=
  ∀ a ∈ st.sessions, ∀ b ∈ st.sessions, a.group.isSome = true →
    a.group = b.group → baseIndex g st a = baseIndex g st b

instance (g : Given) (st : State) : Decidable (SameGroupBaseIndex g st) :=
  inferInstanceAs (Decidable (∀ a ∈ st.sessions, ∀ b ∈ st.sessions, a.group.isSome = true →
    a.group = b.group → baseIndex g st a = baseIndex g st b))

theorem synchronized_of_except_none {st : State} (h : SynchronizedExcept st none) :
    Synchronized st := by
  intro a ha b hb named same
  apply h a ha b hb named same
  intro eq
  simp [eq] at named

theorem Synchronized.except {st : State} (h : Synchronized st) (exempt : Option Bytes) :
    SynchronizedExcept st exempt :=
  fun a ha b hb named same _ => h a ha b hb named same

theorem synchronized_of_sessions {a b : State} (same : b.sessions = a.sessions)
    (sync : Synchronized a) : Synchronized b := by
  unfold Synchronized
  rw [same]
  exact sync

theorem synchronized_of_groupLinks_subset {a b : State} (sync : Synchronized a)
    (sub : ∀ s ∈ b.sessions, ∃ s' ∈ a.sessions, s'.group = s.group ∧ s'.links = s.links) :
    Synchronized b := by
  intro x hx y hy named same
  obtain ⟨x', hx', gx, lx⟩ := sub x hx
  obtain ⟨y', hy', gy, ly⟩ := sub y hy
  exact lx.symm.trans ((sync x' hx' y' hy' (gx.symm ▸ named) (gx.trans (same.trans gy.symm))).trans ly)

theorem synchronizedExcept_of_groupLinks_subset {a b : State} {exempt : Option Bytes}
    (sync : SynchronizedExcept a exempt)
    (sub : ∀ s ∈ b.sessions, ∃ s' ∈ a.sessions, s'.group = s.group ∧ s'.links = s.links) :
    SynchronizedExcept b exempt := by
  intro x hx y hy named same ne
  obtain ⟨x', hx', gx, lx⟩ := sub x hx
  obtain ⟨y', hy', gy, ly⟩ := sub y hy
  exact lx.symm.trans ((sync x' hx' y' hy' (gx.symm ▸ named)
    (gx.trans (same.trans gy.symm)) (gx.symm ▸ ne)).trans ly)

theorem synchronized_replace_sameLinks {st : State} {s t : Session} (sync : Synchronized st)
    (mem : s ∈ st.sessions) (sameGroup : t.group = s.group) (sameLinks : t.links = s.links) :
    Synchronized (replaceSession st t) := by
  apply synchronized_of_groupLinks_subset sync
  intro a ha
  rcases replaceSession_member_cases ha with rfl | ⟨old, _⟩
  · exact ⟨s, mem, sameGroup.symm, sameLinks.symm⟩
  · exact ⟨a, old, rfl, rfl⟩

theorem synchronizedExcept_replace {st : State} {s t : Session} {exempt : Option Bytes}
    (sync : SynchronizedExcept st exempt)
    (sameGroup : t.group = s.group) (inExempt : s.group = exempt) :
    SynchronizedExcept (replaceSession st t) exempt := by
  intro a ha b hb named same ne
  rcases replaceSession_member_cases ha with rfl | ⟨ha, _⟩
  · exact (ne (sameGroup.trans inExempt)).elim
  · rcases replaceSession_member_cases hb with rfl | ⟨hb, _⟩
    · exact (ne (same.trans (sameGroup.trans inExempt))).elim
    · exact sync a ha b hb named same ne

theorem roster_syncFrom {st : State} {orphans : List Nat} {pin : Option Nat}
    (wf : OpenWF st orphans) (sid : Nat) (pinned : ∀ w, pin = some w → w ∈ orphans) :
    roster (syncFrom st sid pin).1 = roster st := by
  unfold syncFrom
  cases hs : sessionById st sid with
  | none => rfl
  | some s =>
    have loop (ps : List Session) (start : State × List Event) (wf : OpenWF start.1 orphans) :
        roster (ps.foldl (fun (state, events) peer =>
          let (state, emitted) := syncOne state sid peer.id pin
          (state, events ++ emitted)) start).1 = roster start.1 := by
      induction ps generalizing start with
      | nil => rfl
      | cons p rest ih =>
        rcases start with ⟨state, events⟩
        rw [List.foldl_cons]
        have openAfter := syncOne_open (src := sid) (dst := p.id) wf pinned
        have row := roster_syncOne wf sid p.id pin
        cases eq : syncOne state sid p.id pin with
        | mk after emitted =>
          rw [eq] at openAfter row
          dsimp only
          rw [eq]
          exact (ih (after, events ++ emitted) openAfter).trans row
    exact loop _ (st, []) wf

theorem roster_syncTo {st : State} {orphans : List Nat} (wf : OpenWF st orphans) (sid : Nat) :
    roster (syncTo st sid).1 = roster st := by
  unfold syncTo
  cases hs : sessionById st sid with
  | none => simp
  | some s =>
    simp only
    cases hp : (peers st s).find? (·.id != sid) with
    | none => simp
    | some cand => simpa [hp] using roster_syncOne wf cand.id sid none

theorem mem_peers_iff {st : State} {s p : Session} (hs : s ∈ st.sessions) :
    p ∈ peers st s ↔ p ∈ st.sessions ∧ (s.group = none ∧ p = s ∨ s.group.isSome = true ∧ p.group = s.group) := by
  unfold peers
  cases g : s.group with
  | none =>
    simp only [Option.elim_none, List.mem_singleton, Option.isSome_none, Bool.false_eq_true, false_and, or_false, true_and]
    exact ⟨fun eq => ⟨eq ▸ hs, eq⟩, fun h => h.2⟩
  | some name =>
    simp only [Option.elim_some, mem_members, Option.isSome_some, true_and, reduceCtorEq, false_and, false_or]

theorem session_of_roster {st after : State} (reg : RegistryWF st)
    (rowEq : roster after = roster st) {a : Session} (ha : a ∈ after.sessions) :
    ∃ a0 ∈ st.sessions, sessionById st a.id = some a0 ∧ a0.id = a.id ∧
      a0.group = a.group ∧ a0.groupPosition = a.groupPosition := by
  have inRoster : membership a ∈ roster st := rowEq ▸ List.mem_map_of_mem ha
  obtain ⟨a0, ha0, eq⟩ := List.mem_map.mp inRoster
  have idEq : a0.id = a.id := congrArg Prod.fst eq
  have gEq : a0.group = a.group := congrArg (fun r => r.2.1) eq
  have pEq : a0.groupPosition = a.groupPosition := congrArg (fun r => r.2.2) eq
  obtain ⟨found, hfound⟩ := find_key_exists (key := Session.id) ⟨a0, ha0, idEq⟩
  have same := registryId_inj Session.id reg.sessionIds (session_lookup hfound).1 ha0
    ((session_lookup hfound).2.trans idEq.symm)
  exact ⟨a0, ha0, same ▸ hfound, idEq, gEq, pEq⟩

theorem sessionLinks_of_mem {st : State} (reg : RegistryWF st) {s : Session} (hs : s ∈ st.sessions) :
    sessionLinks st s.id = some s.links := by
  obtain ⟨found, hfound⟩ := find_key_exists (key := Session.id) ⟨s, hs, rfl⟩
  have same := registryId_inj Session.id reg.sessionIds (session_lookup hfound).1 hs (session_lookup hfound).2
  unfold sessionLinks sessionById
  rw [hfound, Option.map_some, same]

theorem syncFrom_synchronizesExcept {st : State} {source : Session} {sid : Nat}
    {pin : Option Nat} {orphans : List Nat} (exempt : Option Bytes)
    (wf : OpenWF st orphans) (hs : sessionById st sid = some source)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (before : ∀ a ∈ st.sessions, ∀ b ∈ st.sessions, a.group.isSome = true →
      a.group = b.group → a.group ≠ source.group → a.group ≠ exempt → a.links = b.links) :
    SynchronizedExcept (syncFrom st sid pin).1 exempt := by
  have openAfter := syncFrom_open (sid := sid) wf pinned
  have rowEq := roster_syncFrom wf sid pinned
  have sMem := (session_lookup hs).1
  intro a ha b hb named same neExempt
  obtain ⟨a0, ha0, hfa, idA, gA, _⟩ := session_of_roster wf.registry rowEq ha
  obtain ⟨b0, hb0, hfb, idB, gB, _⟩ := session_of_roster wf.registry rowEq hb
  have la := sessionLinks_of_mem openAfter.registry ha
  have lb := sessionLinks_of_mem openAfter.registry hb
  rw [syncFrom_sessionLinks wf hs pinned a.id] at la
  rw [syncFrom_sessionLinks wf hs pinned b.id] at lb
  have la0 : sessionLinks st a.id = some a0.links := by simp [sessionLinks, hfa]
  have lb0 : sessionLinks st b.id = some b0.links := by simp [sessionLinks, hfb]
  rw [la0] at la
  rw [lb0] at lb
  have eqA := Option.some.inj la
  have eqB := Option.some.inj lb
  by_cases inSource : a.group = source.group
  · have aPeer : a0 ∈ peers st source := (mem_peers_iff sMem).mpr
      ⟨ha0, Or.inr ⟨inSource ▸ named, gA.trans inSource⟩⟩
    have bPeer : b0 ∈ peers st source := (mem_peers_iff sMem).mpr
      ⟨hb0, Or.inr ⟨inSource ▸ named, gB.trans (same.symm.trans inSource)⟩⟩
    have anyA : (peers st source).any (·.id == a.id) = true :=
      List.any_eq_true.mpr ⟨a0, aPeer, beq_iff_eq.mpr idA⟩
    have anyB : (peers st source).any (·.id == b.id) = true :=
      List.any_eq_true.mpr ⟨b0, bPeer, beq_iff_eq.mpr idB⟩
    simp only [anyA, ite_true] at eqA
    simp only [anyB, ite_true] at eqB
    exact eqA.symm.trans eqB
  · have notPeerA : (peers st source).any (·.id == a.id) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨p, hp, pid⟩ := List.any_eq_true.mp yes
      have pInfo := (mem_peers_iff sMem).mp hp
      have pEq : p = a0 := registryId_inj Session.id wf.registry.sessionIds pInfo.1 ha0
        ((beq_iff_eq.mp pid).trans idA.symm)
      subst pEq
      rcases pInfo.2 with ⟨sNone, rfl⟩ | ⟨_, pGrp⟩
      · simp [sNone] at gA
        rw [← gA] at named
        simp at named
      · exact inSource (gA.symm.trans pGrp)
    have notPeerB : (peers st source).any (·.id == b.id) = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨p, hp, pid⟩ := List.any_eq_true.mp yes
      have pInfo := (mem_peers_iff sMem).mp hp
      have pEq : p = b0 := registryId_inj Session.id wf.registry.sessionIds pInfo.1 hb0
        ((beq_iff_eq.mp pid).trans idB.symm)
      subst pEq
      rcases pInfo.2 with ⟨sNone, rfl⟩ | ⟨_, pGrp⟩
      · simp [sNone] at gB
        rw [← gB] at same
        simp [same] at named
      · exact inSource (same.trans (gB.symm.trans pGrp))
    simp only [notPeerA, Bool.false_eq_true, ite_false] at eqA
    simp only [notPeerB, Bool.false_eq_true, ite_false] at eqB
    rw [← eqA, ← eqB]
    exact before a0 ha0 b0 hb0 (gA.symm ▸ named) (gA.trans (same.trans gB.symm))
      (gA.symm ▸ inSource) (gA.symm ▸ neExempt)

theorem syncFrom_synchronizes {st : State} {source : Session} {sid : Nat}
    {pin : Option Nat} {orphans : List Nat} (wf : OpenWF st orphans)
    (hs : sessionById st sid = some source) (pinned : ∀ w, pin = some w → w ∈ orphans)
    (before : SynchronizedExcept st source.group) :
    Synchronized (syncFrom st sid pin).1 := by
  apply synchronized_of_except_none
  exact syncFrom_synchronizesExcept none wf hs pinned (fun a ha b hb named same neSrc _ =>
    before a ha b hb named same neSrc)

theorem syncTo_synchronizes {st : State} {recipient : Session} {sid : Nat}
    (wf : WellFormed st) (hr : sessionById st sid = some recipient)
    (others : ∀ a ∈ st.sessions, ∀ b ∈ st.sessions, a.id ≠ sid → b.id ≠ sid →
      a.group.isSome = true → a.group = b.group → a.links = b.links) :
    Synchronized (syncTo st sid).1 := by
  have rMem := (session_lookup hr).1
  have rId := (session_lookup hr).2
  cases choice : (peers st recipient).find? (·.id != sid) with
  | none =>
    have eq : (syncTo st sid).1 = st := by simp [syncTo, hr, choice]
    rw [eq]
    intro a ha b hb named same
    by_cases aSid : a.id = sid
    · have aEq : a = recipient := registryId_inj Session.id wf.sessionIds ha rMem (aSid.trans rId.symm)
      subst a
      by_cases bSid : b.id = sid
      · have bEq : b = recipient := registryId_inj Session.id wf.sessionIds hb rMem (bSid.trans rId.symm)
        subst b; rfl
      · have bPeer : b ∈ peers st recipient := (mem_peers_iff rMem).mpr ⟨hb, Or.inr ⟨named, same.symm⟩⟩
        have no := List.find?_eq_none.mp choice b bPeer
        simp [bSid] at no
    · by_cases bSid : b.id = sid
      · have bEq : b = recipient := registryId_inj Session.id wf.sessionIds hb rMem (bSid.trans rId.symm)
        subst b
        have aPeer : a ∈ peers st recipient := (mem_peers_iff rMem).mpr ⟨ha, Or.inr ⟨same ▸ named, same⟩⟩
        have no := List.find?_eq_none.mp choice a aPeer
        simp [aSid] at no
      · exact others a ha b hb aSid bSid named same
  | some cand =>
    have candMem : cand ∈ peers st recipient := List.mem_of_find?_eq_some choice
    have candNe : cand.id ≠ sid := by
      have h := List.find?_some (p := fun p : Session => p.id != sid) choice
      exact fun eq => by simp [eq] at h
    have candInfo := (mem_peers_iff rMem).mp candMem
    have candFound : sessionById st cand.id = some cand := by
      obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨cand, candInfo.1, rfl⟩
      have eq := registryId_inj Session.id wf.sessionIds (session_lookup hx).1 candInfo.1 (session_lookup hx).2
      exact eq ▸ hx
    have stepEq : syncTo st sid = syncOne st cand.id sid := by simp [syncTo, hr, choice]
    have afterWf := syncTo_wellFormed wf sid
    have rowEq := roster_syncTo (OpenWF.of_wellFormed wf []) sid
    intro a ha b hb named same
    obtain ⟨a0, ha0, hfa, idA, gA, _⟩ := session_of_roster wf.toRegistryWF rowEq ha
    obtain ⟨b0, hb0, hfb, idB, gB, _⟩ := session_of_roster wf.toRegistryWF rowEq hb
    have la := sessionLinks_of_mem afterWf.toRegistryWF ha
    have lb := sessionLinks_of_mem afterWf.toRegistryWF hb
    rw [stepEq, syncOne_copiesLinks wf.toRegistryWF candFound hr none a.id] at la
    rw [stepEq, syncOne_copiesLinks wf.toRegistryWF candFound hr none b.id] at lb
    have la0 : sessionLinks st a.id = some a0.links := by simp [sessionLinks, hfa]
    have lb0 : sessionLinks st b.id = some b0.links := by simp [sessionLinks, hfb]
    rw [la0] at la
    rw [lb0] at lb
    have eqA := Option.some.inj la
    have eqB := Option.some.inj lb
    have candGroup : cand.group = recipient.group := by
      rcases candInfo.2 with ⟨_, rfl⟩ | ⟨_, cg⟩
      · exact (candNe rId).elim
      · exact cg
    by_cases aSid : a.id = sid
    · have aEq : a0 = recipient := registryId_inj Session.id wf.sessionIds ha0 rMem (idA.trans (aSid.trans rId.symm))
      subst aEq
      simp only [aSid, ite_true] at eqA
      by_cases bSid : b.id = sid
      · simp only [bSid, ite_true] at eqB
        exact eqA.symm.trans eqB
      · simp only [bSid, ite_false] at eqB
        rw [← eqA, ← eqB]
        exact others cand candInfo.1 b0 hb0 candNe (idB.symm ▸ bSid)
          (candGroup.symm ▸ gA.symm ▸ named)
          (candGroup.trans (gA.trans (same.trans gB.symm)))
    · simp only [aSid, ite_false] at eqA
      by_cases bSid : b.id = sid
      · have bEq : b0 = recipient := registryId_inj Session.id wf.sessionIds hb0 rMem (idB.trans (bSid.trans rId.symm))
        subst bEq
        simp only [bSid, ite_true] at eqB
        rw [← eqA, ← eqB]
        exact others a0 ha0 cand candInfo.1 (idA.symm ▸ aSid) candNe
          (gA.symm ▸ named) (gA.trans (same.trans (gB.symm.trans candGroup.symm)))
      · simp only [bSid, ite_false] at eqB
        rw [← eqA, ← eqB]
        exact others a0 ha0 b0 hb0 (idA.symm ▸ aSid) (idB.symm ▸ bSid)
          (gA.symm ▸ named) (gA.trans (same.trans gB.symm))

theorem drainLinks_retains (st : State) (sid : Nat) (kept : List Winlink) (pin : Option Nat)
    (links : List Winlink) :
    SessionTreesRetained st.options (drainLinks st sid kept pin links).1.options := by
  induction links generalizing st with
  | nil => exact .refl _
  | cons l rest ih =>
    unfold drainLinks
    let nextPin := if rest.any (·.window == l.window) then some l.window else pin
    exact (releaseWindow_retains st l.window nextPin).trans (ih _)

theorem rebuildPeer_retains (st : State) (source recipient : Session) (pin : Option Nat) :
    SessionTreesRetained st.options (rebuildPeer st source recipient pin).1.options := by
  unfold rebuildPeer
  cases source.links.head? with
  | none => exact .refl _
  | some first => exact drainLinks_retains (bindReplica st source recipient first) recipient.id source.links pin _

theorem selectSlot_options (st : State) (s : Session) (idx : Nat) :
    (selectSlot st s idx).1.options = st.options := by
  unfold selectSlot
  cases h : linkAt s idx with
  | none => rfl
  | some l =>
    by_cases same : (idx == s.current) = true
    · simp [same]
    · simp only [same, Bool.false_eq_true, ite_false]
      have hs := select_options st s idx
      cases eq : select st s idx with
      | mk after rest =>
        rw [eq] at hs
        exact hs

theorem syncOne_retains (st : State) (src dst : Nat) (pin : Option Nat) :
    SessionTreesRetained st.options (syncOne st src dst pin).1.options := by
  unfold syncOne
  by_cases same : (src == dst) = true
  · simp only [same, ite_true]
    exact .refl _
  · simp only [same, Bool.false_eq_true, ite_false]
    cases hs : sessionById st src with
    | none => exact .refl _
    | some source =>
      cases hr : sessionById st dst with
      | none => exact .refl _
      | some recipient =>
        by_cases empty : source.links.isEmpty = true
        · simp only [empty, ite_true]
          exact .refl _
        · simp only [empty, Bool.false_eq_true, ite_false]
          let prepared := (chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)
          have prepOpt : prepared.1.options = st.options := by
            unfold prepared
            cases chooseOldCurrent source recipient with
            | none => rfl
            | some idx => exact selectSlot_options st recipient idx
          change SessionTreesRetained st.options (match sessionById prepared.1 src, sessionById prepared.1 dst with
            | some source, some recipient =>
              let rebuilt := rebuildPeer prepared.1 source recipient pin
              (rebuilt.1, prepared.2 ++ rebuilt.2)
            | _, _ => prepared).1.options
          cases h1 : sessionById prepared.1 src with
          | none =>
            rw [prepOpt]
            exact .refl _
          | some source' =>
            cases h2 : sessionById prepared.1 dst with
            | none =>
              rw [prepOpt]
              exact .refl _
            | some recipient' =>
              have r := rebuildPeer_retains prepared.1 source' recipient' pin
              rwa [prepOpt] at r

theorem syncFrom_retains (st : State) (sid : Nat) (pin : Option Nat) :
    SessionTreesRetained st.options (syncFrom st sid pin).1.options := by
  unfold syncFrom
  cases hs : sessionById st sid with
  | none => exact .refl _
  | some s =>
    have loop (ps : List Session) (acc : State × List Event) :
        SessionTreesRetained acc.1.options (ps.foldl (fun (state, events) peer =>
          let (state, emitted) := syncOne state sid peer.id pin
          (state, events ++ emitted)) acc).1.options := by
      induction ps generalizing acc with
      | nil => exact .refl _
      | cons p rest ih =>
        rw [List.foldl_cons]
        rcases acc with ⟨state, events⟩
        have r1 := syncOne_retains state sid p.id pin
        cases eq : syncOne state sid p.id pin with
        | mk after emitted =>
          rw [eq] at r1
          dsimp only
          rw [eq]
          exact r1.trans (ih (after, events ++ emitted))
    exact loop _ (st, [])

theorem destroyMember_retains (st : State) (s : Session) (pin : Option Nat) :
    SessionTreesRetained st.options (destroyMember st s pin).1.options := by
  unfold destroyMember
  dsimp only
  have r1 := freeSession_retains st.options s.id
  have r2 := drainLinks_retains
    { invalidateLinks (removeSession st s.id) s.id with options := Options.options_free st.options (.session s.id) }
    s.id [] pin (sessionLinkOrder s)
  exact r1.trans r2

theorem dispositionFrame_survivors {pin : Option Nat} {st next : State}
    (frame : DispositionFrame pin st next) (s : Session) (mem : s ∈ next.sessions) :
    ∃ old ∈ st.sessions, s.id = old.id ∧ s.group = old.group ∧
      s.groupPosition = old.groupPosition ∧ s.links = old.links := by
  induction frame generalizing s with
  | metadata edit eq fields =>
    rw [eq] at mem
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp mem
    exact ⟨old, present, by rw [fields], by rw [fields], by rw [fields], by rw [fields]⟩
  | prune live _ =>
    simp only [destroyMember, drainLinks_sessions, invalidateLinks, removeSession] at mem
    obtain ⟨old, present, rfl⟩ := List.mem_map.mp mem
    exact ⟨old, (List.mem_filter.mp present).1, rfl, rfl, rfl, rfl⟩
  | trans _ _ first last =>
    obtain ⟨mid, hm, id1, g1, p1, l1⟩ := last s mem
    obtain ⟨old, ho, id2, g2, p2, l2⟩ := first mid hm
    exact ⟨old, ho, id1.trans id2, g1.trans g2, p1.trans p2, l1.trans l2⟩

theorem dispositionFrame_retains {pin : Option Nat} {st next : State}
    (frame : DispositionFrame pin st next) : SessionTreesRetained st.options next.options := by
  induction frame with
  | metadata edit eq fields =>
    rw [eq]
    exact .refl _
  | prune live _ => exact destroyMember_retains _ _ pin
  | trans _ _ first last => exact first.trans last

theorem destroyMember_clients (st : State) (s : Session) (pin : Option Nat) :
    (destroyMember st s pin).1.clients = st.clients := by
  have same (state : State) (links : List Winlink) :
      (drainLinks state s.id [] pin links).1.clients = state.clients := by
    induction links generalizing state with
    | nil => rfl
    | cons l ls ih =>
      rw [drainLinks]
      dsimp only
      rw [ih]
      unfold releaseWindow
      split <;> split <;> rfl
  simp only [destroyMember, same]
  rfl

theorem destroyCandidate_retains (pin : Option Nat) (st : State) (victim : Nat)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyCandidate pin st victim dispose)
      (fun a => SessionTreesRetained st.options a.1.options) DeferredOutside := by
  unfold destroyCandidate
  cases h : sessionById st victim with
  | none => exact .refl _
  | some s =>
    cases dispose with
    | none =>
      by_cases disp : dispositionNeeded st s = true
      · simp only [disp, ite_true]
        exact ⟨_, _, rfl⟩
      · simp only [disp, Bool.false_eq_true, ite_false]
        exact destroyMember_retains st s pin
    | some dispose =>
      have ret := dispositionFrame_retains (contract st s.id pin).1
      dsimp only [completeDisposition]
      split
      · exact ret
      · exact ret.trans (destroyMember_retains _ _ _)

theorem destroyGroup_retains (st : State) (s : Session) (pin : Option Nat)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyGroup st s pin dispose)
      (fun a => SessionTreesRetained st.options a.1.options) DeferredOutside := by
  unfold destroyGroup
  have loop (ps : List Session) (acc : State × List Event) :
      Outcomes (ps.foldlM (fun (state, events) victim => do
        let (state, despawned) ← destroyCandidate pin state victim.id dispose
        return (state, events ++ despawned)) acc)
        (fun a => SessionTreesRetained acc.1.options a.1.options) DeferredOutside := by
    induction ps generalizing acc with
    | nil => exact .refl _
    | cons p rest ih =>
      rw [List.foldlM_cons]
      rcases acc with ⟨state, events⟩
      refine Outcomes.bind (P := fun a => SessionTreesRetained state.options a.1.options) ?_
        (fun next r1 => (ih next).mono (fun a r2 => r1.trans r2) (fun _ h => h))
      exact (destroyCandidate_retains pin state p.id (dispose := dispose) (contract := contract)).bind fun ⟨next, emitted⟩ r1 => r1
  exact loop _ (st, [])

theorem detachedSlot_retains (st : State) (s : Session) (l : Winlink) (pin : Option Nat) :
    SessionTreesRetained st.options (detachedSlot st s l pin).1.options := by
  unfold detachedSlot
  have d := detach_retains st s l pin
  cases eq : detach st s l pin with
  | mk state events =>
    rw [eq] at d
    dsimp only
    by_cases changed : events.contains "session-window-changed" = true
    · simp only [changed, ite_true]
      cases (sessionById state s.id).bind fun live => linkAt live live.current <;> exact d
    · simp only [changed, Bool.false_eq_true, ite_false]
      exact d

theorem detachLink_retains (st : State) (s : Session) (l : Winlink) (pin : Option Nat)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (detachLink st s l pin dispose)
      (fun a => SessionTreesRetained st.options a.1.options) DeferredOutside := by
  unfold detachLink
  by_cases only : (s.links.length == 1) = true
  · simp only [only, ite_true]
    exact destroyGroup_retains st s pin (dispose := dispose) (contract := contract)
  · simp only [only, Bool.false_eq_true, ite_false]
    have d := detachedSlot_retains st s l pin
    cases eq : detachedSlot st s l pin with
    | mk state events =>
      rw [eq] at d
      have r := syncFrom_retains state s.id pin
      cases sEq : syncFrom state s.id pin with
      | mk after synced =>
        rw [sEq] at r
        exact d.trans r

theorem baseIndex_retained {g : Given} {a b : State} {s : Session}
    (ret : SessionTreesRetained a.options b.options) (opts : OptionsMatch b)
    (mem : s ∈ b.sessions) :
    baseIndex g b s = baseIndex g a s := by
  have present : s.id ∈ b.options.sessions.map Prod.fst :=
    opts.sessions.mem_iff.mpr (List.mem_map.mpr ⟨s, mem, rfl⟩)
  have live := (sessionTree_present b.options s.id).mpr present
  have sameTree := (ret.localTree s.id).resolve_right live
  unfold baseIndex
  rw [optionNumber_session ret.global sameTree]

theorem SameGroupBaseIndex.of_retained {g : Given} {a b : State}
    (before : SameGroupBaseIndex g a) (ret : SessionTreesRetained a.options b.options)
    (opts : OptionsMatch b)
    (sub : ∀ s ∈ b.sessions, ∃ s' ∈ a.sessions, s'.id = s.id ∧ s'.group = s.group) :
    SameGroupBaseIndex g b := by
  intro x hx y hy named same
  obtain ⟨x', hx', idX, gX⟩ := sub x hx
  obtain ⟨y', hy', idY, gY⟩ := sub y hy
  rw [baseIndex_retained ret opts hx, baseIndex_retained ret opts hy]
  have bx : baseIndex g a x = baseIndex g a x' := by simp [baseIndex, idX]
  have by' : baseIndex g a y = baseIndex g a y' := by simp [baseIndex, idY]
  rw [bx, by']
  exact before x' hx' y' hy' (gX.symm ▸ named) (gX.trans (same.trans gY.symm))

theorem renumberOne_options_eq (g : Given) (st : State) (s : Session) :
    (renumberOne g st s).options = st.options := by
  unfold renumberOne
  dsimp only
  split
  · rfl
  · cases sessionById (renumber g st s) s.id <;> dsimp only <;>
      unfold renumber <;> dsimp only <;> split <;> rfl

theorem renumberGroup_options_eq (g : Given) (st : State) (sid : Nat) :
    (renumberGroup g st sid).options = st.options := by
  unfold renumberGroup
  cases hs : sessionById st sid with
  | none => rfl
  | some s =>
    dsimp only
    split
    · rfl
    · have loop (ps : List Session) (state : State) :
          (ps.foldl (renumberOne g) state).options = state.options := by
        induction ps generalizing state with
        | nil => rfl
        | cons p rest ih => rw [List.foldl_cons, ih, renumberOne_options_eq]
      exact loop _ st

def sessionGen (st : State) (sid : Nat) : Option Nat :=
  (sessionById st sid).map Session.linkGeneration

theorem sessionGen_map (st : State) (f : Session → Session) (sid : Nat)
    (ids : ∀ s, (f s).id = s.id) :
    sessionGen { st with sessions := st.sessions.map f } sid =
      ((sessionById st sid).map f).map Session.linkGeneration := by
  unfold sessionGen sessionById
  rw [List.find?_map]
  have key : (fun s => s.id == sid) ∘ f = fun s => s.id == sid := by
    funext s; simp [ids]
  rw [key]

theorem sessionGen_replace (st : State) (s : Session) (sid : Nat) :
    sessionGen (replaceSession st s) sid =
      (sessionGen st sid).map fun gen => if sid = s.id then s.linkGeneration else gen := by
  let f := fun (old : Session) => if old.id == s.id then s else old
  change sessionGen { st with sessions := st.sessions.map f } sid = _
  rw [sessionGen_map st f sid (fun a => by unfold f; split <;> simp_all)]
  cases eq : sessionById st sid with
  | none => simp [sessionGen, eq]
  | some old =>
    have id := (session_lookup eq).2
    simp [sessionGen, eq, f, id]
    split <;> rfl

theorem sessionGen_clearAlerts (st : State) (wid sid : Nat) :
    sessionGen (clearAlertsOn st wid) sid = sessionGen st sid := by
  let f (s : Session) := { s with
    linkAlerts := s.linkAlerts.filter (fun pair => !(linkAt s pair.1).any (fun (link : Winlink) => link.window == wid)) }
  change sessionGen { st with sessions := st.sessions.map f } sid = _
  rw [sessionGen_map st f sid (fun _ => rfl)]
  cases eq : sessionById st sid <;> simp [sessionGen, eq, f]

theorem sessionGen_invalidate (st : State) (invalidated sid : Nat) :
    sessionGen (invalidateLinks st invalidated) sid = sessionGen st sid := by
  let f (s : Session) := { s with dormantMark := s.dormantMark.filter (·.1.session != invalidated) }
  change sessionGen { st with sessions := st.sessions.map f } sid = _
  rw [sessionGen_map st f sid (fun _ => rfl)]
  cases eq : sessionById st sid <;> simp [sessionGen, eq, f]

theorem sessionGen_selectSlot (st : State) (s : Session) (idx sid : Nat)
    (member : s ∈ st.sessions) (wf : RegistryWF st) :
    sessionGen (selectSlot st s idx).1 sid = sessionGen st sid := by
  unfold selectSlot
  cases linkAt s idx with
  | none => rfl
  | some link =>
    by_cases same : idx = s.current
    · simp [same]
    · simp only [beq_iff_eq, same, ite_false, select]
      rw [sessionGen_clearAlerts]
      change sessionGen (replaceSession st (selectIndex s idx (some (st.nextWindow, st.clock + 1)))) sid = _
      rw [sessionGen_replace]
      cases looked : sessionById st sid with
      | none => simp [sessionGen, looked]
      | some saved =>
        have savedId := (session_lookup looked).2
        by_cases ident : sid = s.id
        · have sameSession := registryId_inj Session.id wf.sessionIds (session_lookup looked).1 member
            (savedId.trans ident)
          subst saved; subst sid
          simp [sessionGen, looked, selectIndex, same]
        · simp [sessionGen, looked, selectIndex, same, ident]

theorem sessionGen_rebuildPeer (st : State) (source recipient : Session) (sid : Nat)
    (pin : Option Nat) (nonempty : source.links ≠ []) :
    sessionGen (rebuildPeer st source recipient pin).1 sid =
      (sessionGen st sid).map fun gen => if sid = recipient.id then recipient.linkGeneration + 1 else gen := by
  unfold rebuildPeer
  cases h : source.links.head? with
  | none => exact (nonempty (List.head?_eq_none_iff.mp h)).elim
  | some first =>
    unfold sessionGen sessionById
    rw [drainLinks_sessions]
    change sessionGen (bindReplica st source recipient first) sid = _
    rw [bindReplica, sessionGen_invalidate, sessionGen_replace]
    rfl

theorem syncOne_generation {st : State} {src dst : Nat} {source recipient : Session}
    (wf : RegistryWF st) (hs : sessionById st src = some source)
    (hr : sessionById st dst = some recipient) (pin : Option Nat) (sid : Nat) :
    sessionGen (syncOne st src dst pin).1 sid =
      (sessionGen st sid).map fun gen =>
        if src ≠ dst ∧ sid = dst then gen + 1 else gen := by
  by_cases same : src = dst
  · subst dst
    simp [syncOne]
  · let prepared := (chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)
    have unchanged (q : Nat) : sessionGen prepared.1 q = sessionGen st q := by
      unfold prepared
      cases chooseOldCurrent source recipient with
      | none => rfl
      | some i => exact sessionGen_selectSlot st recipient i q (session_lookup hr).1 wf
    have unchangedLinks (q : Nat) : sessionLinks prepared.1 q = sessionLinks st q :=
      sessionLinks_prepared st source recipient q (session_lookup hr).1 wf
    have nonempty : source.links ≠ [] := by
      intro h
      obtain ⟨l, existsLink, _⟩ := (wf.sessionsValid source (session_lookup hs).1).currentLink
      simp [h] at existsLink
    have active : source.links.isEmpty = false := by
      cases eq : source.links with
      | nil => exact (nonempty eq).elim
      | cons => rfl
    have copied : sessionLinks prepared.1 src = some source.links := by
      simpa [sessionLinks, hs] using unchangedLinks src
    have client : sessionGen prepared.1 dst = some recipient.linkGeneration := by
      simpa [sessionGen, hr] using unchanged dst
    obtain ⟨template, templateFound, templateLinks⟩ := Option.map_eq_some_iff.mp copied
    obtain ⟨peer, peerFound, peerGen⟩ := Option.map_eq_some_iff.mp client
    have id := (session_lookup peerFound).2
    simp only [syncOne, beq_iff_eq, same, hs, hr, active, Bool.false_eq_true, ite_false]
    change sessionGen (match sessionById prepared.1 src, sessionById prepared.1 dst with
      | some source, some recipient =>
        let rebuilt := rebuildPeer prepared.1 source recipient pin
        (rebuilt.1, prepared.2 ++ rebuilt.2)
      | _, _ => prepared).1 sid = _
    rw [templateFound, peerFound]
    change sessionGen (rebuildPeer prepared.1 template peer pin).1 sid = _
    rw [sessionGen_rebuildPeer _ _ _ _ _ (by simpa [templateLinks] using nonempty), unchanged sid, id, peerGen]
    cases eq : sessionGen st sid with
    | none => simp
    | some g =>
      by_cases isDst : sid = dst
      · subst sid
        have gEq : g = recipient.linkGeneration := Option.some.inj (by simpa [sessionGen, hr] using eq.symm)
        simp [same, gEq]
      · simp [isDst]

theorem syncFrom_peer_generation {st : State} {source peer : Session} {src : Nat}
    {pin : Option Nat} {orphans : List Nat} (wf : OpenWF st orphans)
    (hs : sessionById st src = some source) (hp : peer ∈ peers st source)
    (distinct : peer.id ≠ src) (pinned : ∀ w, pin = some w → w ∈ orphans) :
    sessionGen (syncFrom st src pin).1 peer.id = some (peer.linkGeneration + 1) := by
  unfold syncFrom
  rw [hs]
  have sMem := (session_lookup hs).1
  have sId := (session_lookup hs).2
  have peerIds : ((peers st source).map Session.id).Nodup := by
    unfold peers
    cases source.group with
    | none => simp
    | some name =>
      apply ((members_perm st name).map Session.id).nodup_iff.mpr
      exact (List.filter_sublist.map Session.id).nodup wf.registry.sessionIds
  have loop (ps : List Session) (start : State × List Event) (wf : OpenWF start.1 orphans)
      (existsSrc : ∃ t, sessionById start.1 src = some t)
      (unique : (ps.map Session.id).Nodup)
      (genStart : ∃ g, sessionGen start.1 peer.id = some g) :
      sessionGen (ps.foldl (fun (state, events) p =>
        let (state, emitted) := syncOne state src p.id pin
        (state, events ++ emitted)) start).1 peer.id =
        (sessionGen start.1 peer.id).map fun g =>
          if ps.any (·.id == peer.id) then g + 1 else g := by
    induction ps generalizing start with
    | nil => simp
    | cons p rest ih =>
      rcases start with ⟨state, events⟩
      obtain ⟨notInRest, restNodup⟩ := List.nodup_cons.mp unique
      obtain ⟨t, ht⟩ := existsSrc
      obtain ⟨g0, hg0⟩ := genStart
      rw [List.foldl_cons]
      have nextOpen := syncOne_open (src := src) (dst := p.id) wf pinned
      have nextRow := roster_syncOne wf src p.id pin
      have nextSrc : ∃ t', sessionById (syncOne state src p.id pin).1 src = some t' := by
        obtain ⟨t0, ht0, hfound, idT, _, _⟩ := session_of_roster nextOpen.registry nextRow.symm (session_lookup ht).1
        exact ⟨t0, (session_lookup ht).2 ▸ hfound⟩
      have stepGen : sessionGen (syncOne state src p.id pin).1 peer.id =
          some (if p.id = peer.id then g0 + 1 else g0) := by
        cases hp' : sessionById state p.id with
        | none =>
          have pNe : p.id ≠ peer.id := by
            intro eq
            rw [eq] at hp'
            simp [sessionGen, hp'] at hg0
          by_cases sameP : src = p.id
          · simp [syncOne, sameP, hg0, pNe]
          · simp [syncOne, sameP, ht, hp', hg0, pNe]
        | some recp =>
          rw [syncOne_generation wf.registry ht hp' pin peer.id, hg0]
          by_cases eq : p.id = peer.id
          · rw [eq]
            simp [distinct.symm]
          · have neq : peer.id ≠ p.id := Ne.symm eq
            simp [eq, neq]
      have done := ih ((syncOne state src p.id pin).1, events ++ (syncOne state src p.id pin).2)
        nextOpen nextSrc restNodup ⟨_, stepGen⟩
      dsimp only at done ⊢
      rw [done, stepGen, hg0]
      by_cases eq : p.id = peer.id
      · have restFalse : rest.any (·.id == peer.id) = false := by
          apply Bool.eq_false_iff.mpr
          intro yes
          obtain ⟨q, hq, qid⟩ := List.any_eq_true.mp yes
          exact notInRest (eq ▸ (beq_iff_eq.mp qid) ▸ List.mem_map_of_mem hq)
        simp [eq, restFalse]
      · simp [eq]
  have peerMem : peer ∈ st.sessions := ((mem_peers_iff sMem).mp hp).1
  have peerGen : sessionGen st peer.id = some peer.linkGeneration := by
    obtain ⟨x, hx⟩ := find_key_exists (key := Session.id) ⟨peer, peerMem, rfl⟩
    have eq := registryId_inj Session.id wf.registry.sessionIds (session_lookup hx).1 peerMem (session_lookup hx).2
    subst x
    simp [sessionGen, sessionById, hx]
  have res := loop (peers st source) (st, []) wf ⟨source, hs⟩ peerIds ⟨peer.linkGeneration, peerGen⟩
  have included : (peers st source).any (·.id == peer.id) = true :=
    List.any_eq_true.mpr ⟨peer, hp, by simp⟩
  simpa [peerGen, included] using res

theorem liveTarget_none_of_absent {st : State} {saved : SavedTarget}
    (gone : sessionById st saved.2.1 = none) : liveTarget st saved = none := by
  rcases saved with ⟨target, sid, generation, birth⟩
  simp [liveTarget, gone]

theorem liveTarget_none_of_generation {st : State} {saved : SavedTarget} {s : Session}
    (found : sessionById st saved.2.1 = some s) (bumped : s.linkGeneration ≠ saved.2.2.1) :
    liveTarget st saved = none := by
  rcases saved with ⟨target, sid, generation, birth⟩
  simp [liveTarget, found, bumped]

theorem withLiveTarget_fallback {st : State} {inv : Invocation} {saved : SavedTarget}
    (dead : liveTarget st saved = none) :
    withLiveTarget st { inv with savedTarget := some saved } =
      { inv with savedTarget := some saved, current := {} } := by
  simp [withLiveTarget, dead]

end Tmuxspec.Server.Groups
