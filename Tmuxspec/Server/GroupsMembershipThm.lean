import Tmuxspec.Server.GroupsSyncThm

namespace Tmuxspec.Server.Groups

open Sessions

def membership (s : Session) : Nat × Option Bytes × Nat :=
  (s.id, s.group, s.groupPosition)

def roster (st : State) : List (Nat × Option Bytes × Nat) :=
  st.sessions.map membership

theorem GroupsOK.of_roster_subset {st after : State} (groups : GroupsOK st)
    (subset : roster after ⊆ roster st) : GroupsOK after := by
  intro a ha b hb distinct named grouped
  obtain ⟨a', ha', eqA⟩ := List.mem_map.mp (subset (List.mem_map_of_mem ha))
  obtain ⟨b', hb', eqB⟩ := List.mem_map.mp (subset (List.mem_map_of_mem hb))
  have idA : a'.id = a.id := congrArg Prod.fst eqA
  have idB : b'.id = b.id := congrArg Prod.fst eqB
  have gA : a'.group = a.group := congrArg (fun row => row.2.1) eqA
  have gB : b'.group = b.group := congrArg (fun row => row.2.1) eqB
  have pA : a'.groupPosition = a.groupPosition := congrArg (fun row => row.2.2) eqA
  have pB : b'.groupPosition = b.groupPosition := congrArg (fun row => row.2.2) eqB
  exact pA ▸ pB ▸ groups a' ha' b' hb' (by rwa [idA, idB]) (gA.symm ▸ named)
    (gA.trans (grouped.trans gB.symm))

theorem roster_replace {st : State} {old new : Session} (wf : RegistryWF st)
    (member : old ∈ st.sessions) (row : membership old = membership new) :
    roster (replaceSession st new) = roster st := by
  apply map_replace_key Session.id membership
  intro s hs id
  have eq := registryId_inj Session.id wf.sessionIds hs member (id.trans (congrArg Prod.fst row).symm)
  exact eq ▸ row

@[simp] theorem roster_clearAlerts (st : State) (wid : Nat) :
    roster (clearAlertsOn st wid) = roster st := by
  simp [roster, clearAlertsOn, List.map_map, Function.comp_def, membership]

@[simp] theorem roster_invalidateLinks (st : State) (sid : Nat) :
    roster (invalidateLinks st sid) = roster st := by
  simp [roster, invalidateLinks, List.map_map, Function.comp_def, membership]

theorem roster_selectSlot {st : State} {s : Session} (wf : RegistryWF st)
    (member : s ∈ st.sessions) (idx : Nat) :
    roster (selectSlot st s idx).1 = roster st := by
  unfold selectSlot
  cases found : linkAt s idx with
  | none => rfl
  | some link =>
    by_cases h : idx = s.current
    · simp [h]
    · simp only [beq_iff_eq, h, ite_false, select]
      rw [roster_clearAlerts]
      apply roster_replace wf member
      simp [membership, selectIndex, h]

theorem roster_rebuildPeer {st : State} {source recipient : Session}
    (wf : RegistryWF st) (mem : recipient ∈ st.sessions) (pin : Option Nat) :
    roster (rebuildPeer st source recipient pin).1 = roster st := by
  unfold rebuildPeer
  cases hFirst : source.links.head? with
  | none => rfl
  | some first =>
    unfold roster
    rw [drainLinks_sessions]
    change roster (invalidateLinks (replaceSession st (rebuildSession source recipient first))
      recipient.id) = roster st
    rw [roster_invalidateLinks]
    exact roster_replace wf mem rfl

theorem roster_preparation {st : State} {source recipient : Session}
    (wf : RegistryWF st) (mem : recipient ∈ st.sessions) :
    roster ((chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)).1 = roster st := by
  cases chooseOldCurrent source recipient with
  | none => rfl
  | some idx => exact roster_selectSlot wf mem idx

theorem roster_syncOne {st : State} {orphans : List Nat} (wf : OpenWF st orphans)
    (src dst : Nat) (pin : Option Nat) : roster (syncOne st src dst pin).1 = roster st := by
  by_cases same : src = dst
  · simp [syncOne, same]
  · cases hs : sessionById st src with
    | none => simp [syncOne, same, hs]
    | some source =>
      cases hr : sessionById st dst with
      | none => simp [syncOne, same, hs, hr]
      | some recipient =>
        by_cases empty : source.links.isEmpty = true
        · simp [syncOne, same, hs, hr, empty]
        · let prepared := (chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)
          have hprep : roster prepared.1 = roster st := roster_preparation wf.registry (session_lookup hr).1
          have opened : OpenWF prepared.1 orphans := selectSlot_preparation wf (session_lookup hr).1
          simp only [syncOne, beq_iff_eq, same, hs, hr, empty, ite_false]
          change roster (match sessionById prepared.1 src, sessionById prepared.1 dst with
            | some source, some recipient =>
              let rebuilt := rebuildPeer prepared.1 source recipient pin
              (rebuilt.1, prepared.2 ++ rebuilt.2)
            | _, _ => prepared).1 = roster st
          cases ss : sessionById prepared.1 src with
          | none => exact hprep
          | some template =>
            cases rr : sessionById prepared.1 dst with
            | none => exact hprep
            | some peer =>
              exact (roster_rebuildPeer opened.registry (session_lookup rr).1 pin).trans hprep

theorem syncFrom_groupsOK {st : State} {orphans : List Nat} {pin : Option Nat}
    (wf : OpenWF st orphans) (groups : GroupsOK st) (sid : Nat)
    (pinned : ∀ w, pin = some w → w ∈ orphans) : GroupsOK (syncFrom st sid pin).1 := by
  unfold syncFrom
  cases h : sessionById st sid with
  | none => exact groups
  | some s =>
    have loop (members : List Session) (start : State × List Event)
        (wf : OpenWF start.1 orphans) (groups : GroupsOK start.1) :
        GroupsOK (members.foldl (fun (state, events) peer =>
          let (state, new) := syncOne state sid peer.id pin
          (state, events ++ new)) start).1 := by
      induction members generalizing start with
      | nil => exact groups
      | cons peer rest ih =>
        rcases start with ⟨state, events⟩
        apply ih
        · have next := syncOne_open (src := sid) (dst := peer.id) (pin := pin) wf pinned
          cases syncOne state sid peer.id pin with
          | mk after emitted => exact next
        · have next := groups.of_roster_subset (fun {_} mem => by
              rwa [roster_syncOne wf sid peer.id pin] at mem)
          cases syncOne state sid peer.id pin with
          | mk after emitted => exact next
    exact loop _ _ wf groups


theorem syncFrom_preserves {st : State} (wf : WellFormed st) (groups : GroupsOK st) (sid : Nat) :
    WellFormed (syncFrom st sid).1 ∧ GroupsOK (syncFrom st sid).1 :=
  ⟨syncFrom_wellFormed wf sid, syncFrom_groupsOK (OpenWF.of_wellFormed wf []) groups sid (by simp)⟩

theorem syncTo_preserves {st : State} (wf : WellFormed st) (groups : GroupsOK st) (sid : Nat) :
    WellFormed (syncTo st sid).1 ∧ GroupsOK (syncTo st sid).1 := by
  refine ⟨syncTo_wellFormed wf sid, ?_⟩
  cases h : sessionById st sid with
  | none => simpa [syncTo, h] using groups
  | some s =>
    cases selected : (peers st s).find? (·.id != sid) with
    | none => simpa [syncTo, h, selected] using groups
    | some template =>
      apply groups.of_roster_subset
      intro row hm
      simpa only [syncTo, h, selected, roster_syncOne (OpenWF.of_wellFormed wf [])] using hm

theorem maximumRank_bound (members : List Session) (start : Nat) (s : Session)
    (hm : s ∈ members) :
    s.groupPosition < members.foldl (fun n s => max n (s.groupPosition + 1)) start := by
  have accum (members : List Session) (start : Nat) :
      start ≤ members.foldl (fun n s => max n (s.groupPosition + 1)) start := by
    induction members generalizing start with
    | nil => exact Nat.le_refl _
    | cons s ss ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  induction members generalizing start with
  | nil => simp at hm
  | cons a rest ih =>
    rcases List.mem_cons.mp hm with rfl | old
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
        (Nat.le_trans (Nat.le_max_right _ _) (accum rest _))
    · exact ih _ old

theorem appendMember_preserves {st : State} {s : Session} (wf : WellFormed st) (groups : GroupsOK st)
    (ms : s ∈ st.sessions) (name : Bytes) :
    WellFormed (appendMember st s name).1 ∧ GroupsOK (appendMember st s name).1 := by
  unfold appendMember
  by_cases existsGroup : s.group.isSome = true
  · simp [existsGroup, wf, groups]
  · simp only [existsGroup, Bool.false_eq_true, ite_false]
    let rank := (members st name).foldl (fun n s => max n (s.groupPosition + 1)) 0
    let updated := { s with group := some name, groupPosition := rank }
    have current := wf.sessionsValid s ms
    refine ⟨replaceSession_sameLinks (s := updated) wf ?_ ⟨current.linkOrder, current.currentLink,
      current.lastWindows⟩, ?_⟩
    · intro old hm eq
      have identity := registryId_inj Session.id wf.sessionIds hm ms eq
      subst old
      exact ⟨rfl, rfl⟩
    · intro a ha b hb distinct named grouped
      rcases replaceSession_member_cases ha with eq | ⟨ha, _⟩
      · subst a
        rcases replaceSession_member_cases hb with eq | ⟨hb, _⟩
        · subst b
          exact (distinct rfl).elim
        · have bMem : b ∈ members st name := mem_members.mpr ⟨hb, grouped.symm⟩
          exact (Nat.ne_of_lt (maximumRank_bound _ _ _ bMem)).symm
      · rcases replaceSession_member_cases hb with eq | ⟨hb, _⟩
        · subst b
          have aMem : a ∈ members st name := mem_members.mpr ⟨ha, grouped⟩
          exact Nat.ne_of_lt (maximumRank_bound _ _ _ aMem)
        · exact groups a ha b hb distinct named grouped

end Tmuxspec.Server.Groups
