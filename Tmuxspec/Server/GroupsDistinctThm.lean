import Tmuxspec.Server.GroupsSyncInvariantThm
import Tmuxspec.Server.GroupsRekeyThm
import Tmuxspec.Server.SessionsWfPlainState

namespace Tmuxspec.Server.Groups

open Sessions

theorem mapMetadata_distinct {st : State} (before : DistinctSessionWindows st)
    (f : Session → Session) (same : ∀ a, (f a).links = a.links) :
    DistinctSessionWindows {st with sessions := st.sessions.map f} := by
  intro a h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  rw [same]
  exact before s hs

theorem sessionLinks_distinct {st : State} (before : DistinctSessionWindows st)
    {sid : Nat} {links : List Winlink} (found : sessionLinks st sid = some links) :
    (links.map Winlink.window).Nodup := by
  obtain ⟨s, got, eq⟩ := Option.map_eq_some_iff.mp found
  exact eq ▸ before s (session_lookup got).1

theorem syncFrom_distinct {st : State} {sid : Nat} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (before : DistinctSessionWindows st)
    (pinned : ∀ w, pin = some w → w ∈ orphans) :
    DistinctSessionWindows (syncFrom st sid pin).1 := by
  cases found : sessionById st sid with
  | none => simpa [syncFrom, found] using before
  | some src =>
    have stable := syncFrom_open (sid := sid) wf pinned
    intro s member
    have eq := find_key_exists (key := Session.id) ⟨s, member, rfl⟩
    obtain ⟨there, h⟩ := eq
    change sessionById (syncFrom st sid pin).1 s.id = some there at h
    have same := registryId_inj Session.id stable.registry.sessionIds member (session_lookup h).1
      (session_lookup h).2.symm
    have looked : sessionLinks (syncFrom st sid pin).1 s.id = some s.links :=
      show (sessionById (syncFrom st sid pin).1 s.id).map Session.links = some s.links by rw [h, ← same]; rfl
    rw [syncFrom_sessionLinks wf found pinned] at looked
    obtain ⟨links, prev, out⟩ := Option.map_eq_some_iff.mp looked
    split at out
    · exact out ▸ before src (session_lookup found).1
    · exact out ▸ sessionLinks_distinct before prev

theorem destroyMember_distinct {st : State} (before : DistinctSessionWindows st) (s : Session) (pin : Option Nat) :
    DistinctSessionWindows (destroyMember st s pin).1 := by
  intro a h
  rw [destroyMember_sessions] at h
  have keep : DistinctSessionWindows (removeSession st s.id) :=
    fun x hx => before x (List.mem_filter.mp hx).1
  exact mapMetadata_distinct keep
    (fun s' => {s' with dormantMark := s'.dormantMark.filter (·.1.session != s.id)})
    (fun _ => rfl) a h

theorem detachedSlot_distinct {st : State} {s : Session} (before : DistinctSessionWindows st)
    (member : s ∈ st.sessions) (link : Winlink) (pin : Option Nat) :
    DistinctSessionWindows (detachedSlot st s link pin).1 := by
  have safe := detach_distinct (l := link) (pin := pin) before member
  unfold detachedSlot
  cases step : detach st s link pin with
  | mk state events =>
    rw [step] at safe
    dsimp only
    have erased : DistinctSessionWindows (eraseSlotAlerts state s.id link.index) := by
      apply mapMetadata_distinct safe
      intro t
      split <;> rfl
    split
    · cases (sessionById state s.id).bind (fun live => linkAt live live.current) with
      | none => exact erased
      | some w => exact mapMetadata_distinct erased _ (fun _ => rfl)
    · exact erased

theorem destroyCandidate_distinct {st : State} {pin : Option Nat} (h : DistinctSessionWindows st)
    (victim : Nat) (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyCandidate pin st victim dispose) (fun a => DistinctSessionWindows a.1) DeferredOutside := by
  unfold destroyCandidate
  cases got : sessionById st victim with
  | none => exact h
  | some s =>
    cases dispose with
    | none =>
      by_cases needed : dispositionNeeded st s = true
      · simp only [needed, ite_true]
        exact ⟨_, _, rfl⟩
      · simp only [needed]
        exact destroyMember_distinct h s pin
    | some dispose =>
      have distinct : DistinctSessionWindows (dispose st s.id pin).1 := by
        intro row mem
        obtain ⟨old, present, _, _, _, links⟩ :=
          dispositionFrame_survivors (contract st s.id pin).1 row mem
        exact links.symm ▸ h old present
      dsimp only [completeDisposition]
      split
      · exact distinct
      · exact destroyMember_distinct distinct _ pin

theorem destroyGroup_distinct {st : State} {s : Session} {pin : Option Nat} (h : DistinctSessionWindows st)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (destroyGroup st s pin dispose) (fun a => DistinctSessionWindows a.1) DeferredOutside := by
  unfold destroyGroup
  have loop (candidates : List Session) (acc : State × List Event) (h : DistinctSessionWindows acc.1) :
      Outcomes (candidates.foldlM (fun (state, events) victim => do
        let (state, emitted) ← destroyCandidate pin state victim.id dispose
        return (state, events ++ emitted)) acc) (fun a => DistinctSessionWindows a.1) DeferredOutside := by
    induction candidates generalizing acc with
    | nil => exact h
    | cons s rest ih =>
      rw [List.foldlM_cons]
      rcases acc with ⟨state, events⟩
      refine Outcomes.bind (P := fun a => DistinctSessionWindows a.1) ?_ (fun next safe => ih next safe)
      exact (destroyCandidate_distinct h s.id (dispose := dispose) (contract := contract)).map fun ⟨_, _⟩ safe => safe
  exact loop _ _ h

theorem detachLink_distinct {st : State} {s : Session} {link : Winlink} {pin : Option Nat}
    {orphans : List Nat} (before : Live st orphans) (aliases : DistinctSessionWindows st)
    (member : s ∈ st.sessions) (hosted : link ∈ s.links)
    (pinned : ∀ w, pin = some w → w ∈ orphans)
    (dispose : Option Dispose := none) (contract : DisposeContract dispose := by trivial) :
    Outcomes (detachLink st s link pin dispose) (fun a => DistinctSessionWindows a.1) DeferredOutside := by
  unfold detachLink
  by_cases only : (s.links.length == 1) = true
  · simpa only [only, ite_true] using destroyGroup_distinct (s := s) (pin := pin) aliases (dispose := dispose) (contract := contract)
  · simp only [only]
    have slot := detachedSlot_open before member hosted (fun eq => only (beq_iff_eq.mpr eq)) pinned
    have valid := detachedSlot_distinct aliases member link pin
    cases localEq : detachedSlot st s link pin with
    | mk state ev =>
      rw [localEq] at slot valid
      have after := syncFrom_distinct (sid := s.id) slot.1 valid pinned
      dsimp only at after ⊢
      cases reb : syncFrom state s.id pin with
      | mk next es =>
        rw [reb] at after
        exact after

theorem distinct_renumberSafe {st : State} {orphans : List Nat} (wf : OpenWF st orphans)
    (distinct : DistinctSessionWindows st) : RenumberSafe st :=
  fun s hs => windowHistory_nodup (wf.registry.sessionsValid s hs).lastWindows.1 (distinct s hs)

theorem renumberOne_distinct {g : Given} {st : State} {s : Session}
    (distinct : DistinctSessionWindows st) (member : s ∈ st.sessions) :
    DistinctSessionWindows (renumberOne g st s) := by
  unfold renumberOne
  dsimp only
  split
  · exact distinct
  · have d := renumber_distinct (g := g) distinct member
    cases found : sessionById (renumber g st s) s.id with
    | none => exact d
    | some t => exact distinct_replace d (d t (session_lookup found).1)

theorem renumberGroup_distinct {g : Given} {st : State} {orphans : List Nat}
    (wf : OpenWF st orphans) (distinct : DistinctSessionWindows st) (sid : Nat) :
    DistinctSessionWindows (renumberGroup g st sid) := by
  unfold renumberGroup
  cases found : sessionById st sid with
  | none => exact distinct
  | some s =>
    dsimp only
    split
    · exact distinct
    · have loop (candidates : List Session) (state : State) (before : DistinctSessionWindows state)
          (mem : ∀ a ∈ candidates, a ∈ state.sessions) (ids : (candidates.map Session.id).Nodup) :
          DistinctSessionWindows (candidates.foldl (renumberOne g) state) := by
        induction candidates generalizing state with
        | nil => exact before
        | cons a rest ih =>
          rw [List.foldl_cons]
          have nd := List.nodup_cons.mp ids
          apply ih _ (renumberOne_distinct before (mem a (by simp))) _ nd.2
          intro b hb
          have different : b.id ≠ a.id := fun h => nd.1 (h ▸ List.mem_map_of_mem (f := Session.id) hb)
          exact (renumberOne_other g state a b different).mpr (mem b (List.mem_cons_of_mem _ hb))
      apply loop _ _ distinct
      · intro a ha
        unfold peers at ha
        cases h : s.group with
        | none =>
          have eq : a = s := List.mem_singleton.mp (by simpa [h] using ha)
          exact eq ▸ (session_lookup found).1
        | some name => exact (mem_members.mp (by simpa [h] using ha)).1
      · unfold peers
        cases s.group with
        | none => simp
        | some name =>
          apply ((members_perm st name).map Session.id).nodup_iff.mpr
          exact (List.filter_sublist.map Session.id).nodup wf.registry.sessionIds

end Tmuxspec.Server.Groups
