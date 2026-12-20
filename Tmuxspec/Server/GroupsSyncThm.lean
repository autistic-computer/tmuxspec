import Tmuxspec.Server.GroupsDrainThm

namespace Tmuxspec.Server.Groups

open Sessions

theorem rebuildPeer_open {st : State} {source recipient : Session} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (hs : source ∈ st.sessions) (hr : recipient ∈ st.sessions)
    (pinned : ∀ w, pin = some w → w ∈ orphans) :
    OpenWF (rebuildPeer st source recipient pin).1 orphans := by
  unfold rebuildPeer
  cases first : source.links.head? with
  | none => exact wf
  | some link =>
    apply (drainLinks_open _ (bindReplica_open wf hs hr (List.mem_of_head? first))).mono
    intro w hw
    obtain ⟨before, kept⟩ := List.mem_filter.mp hw
    rcases List.mem_append.mp before with old | old
    · by_cases h : pin = some w
      · exact pinned w h
      · have covers : (sessionLinkOrder recipient).any (·.window == w) = true := by
          obtain ⟨l, hl, eq⟩ := List.mem_map.mp old
          exact List.any_eq_true.mpr ⟨l, (sessionLinkOrder_perm _).mem_iff.mpr hl,
            beq_iff_eq.mpr eq⟩
        simp [h, covers] at kept
    · exact old

theorem selectSlot_preparation {st : State} {source recipient : Session} {orphans : List Nat}
    (wf : OpenWF st orphans) (hr : recipient ∈ st.sessions) :
    OpenWF ((chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)).1 orphans := by
  cases chooseOldCurrent source recipient with
  | none => exact wf
  | some index => exact selectSlot_open wf hr index

theorem syncOne_open {st : State} {src dst : Nat} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (pinned : ∀ w, pin = some w → w ∈ orphans) :
    OpenWF (syncOne st src dst pin).1 orphans := by
  by_cases same : src = dst
  · simpa [syncOne, same] using wf
  · cases hs : sessionById st src with
    | none => simpa [syncOne, same, hs] using wf
    | some source =>
      cases hr : sessionById st dst with
      | none => simpa [syncOne, same, hs, hr] using wf
      | some recipient =>
        by_cases empty : source.links.isEmpty = true
        · simpa [syncOne, same, hs, hr, empty] using wf
        · let prepared := (chooseOldCurrent source recipient).elim (st, []) (selectSlot st recipient)
          have opened : OpenWF prepared.1 orphans := selectSlot_preparation wf (session_lookup hr).1
          simp only [syncOne, same, hs, hr, empty, beq_iff_eq, ite_false]
          change OpenWF (match sessionById prepared.1 src, sessionById prepared.1 dst with
            | some source, some recipient =>
              let rebuilt := rebuildPeer prepared.1 source recipient pin
              (rebuilt.1, prepared.2 ++ rebuilt.2)
            | _, _ => prepared).1 orphans
          cases sh : sessionById prepared.1 src with
          | none => exact opened
          | some source =>
            cases dh : sessionById prepared.1 dst with
            | none => exact opened
            | some recipient =>
              exact rebuildPeer_open opened (session_lookup sh).1 (session_lookup dh).1 pinned

theorem syncFrom_open {st : State} {sid : Nat} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (pinned : ∀ w, pin = some w → w ∈ orphans) :
    OpenWF (syncFrom st sid pin).1 orphans := by
  unfold syncFrom
  cases sessionById st sid with
  | none => exact wf
  | some source =>
    have loop (members : List Session) (start : State × List Event) (wf : OpenWF start.1 orphans) :
        OpenWF (members.foldl (fun (state, events) peer =>
          let (state, new) := syncOne state sid peer.id pin
          (state, events ++ new)) start).1 orphans := by
      induction members generalizing start with
      | nil => exact wf
      | cons peer rest ih =>
        rcases start with ⟨state, events⟩
        apply ih
        have added := syncOne_open (src := sid) (dst := peer.id) wf pinned
        cases syncOne state sid peer.id pin with
        | mk after emitted => exact added
    exact loop _ _ wf

theorem syncFrom_wellFormed {st : State} (wf : WellFormed st) (sid : Nat) :
    WellFormed (syncFrom st sid).1 :=
  (syncFrom_open (OpenWF.of_wellFormed wf []) (by simp)).close

theorem syncTo_wellFormed {st : State} (wf : WellFormed st) (sid : Nat) :
    WellFormed (syncTo st sid).1 := by
  cases hs : sessionById st sid with
  | none => simpa [syncTo, hs] using wf
  | some s =>
    cases found : (peers st s).find? (·.id != sid) with
    | none => simpa [syncTo, hs, found] using wf
    | some source =>
      simpa only [syncTo, hs, found] using
        (syncOne_open (src := source.id) (dst := sid) (pin := none)
          (OpenWF.of_wellFormed wf []) (by simp)).close

end Tmuxspec.Server.Groups
