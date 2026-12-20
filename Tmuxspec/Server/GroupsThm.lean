import Tmuxspec.Server.Groups
import Tmuxspec.Server.SessionsWfRemoval

namespace Tmuxspec.Server.Groups

open Sessions

theorem members_perm (st : State) (name : Bytes) :
    (members st name).Perm (st.sessions.filter (·.group == some name)) := by
  unfold members
  generalize st.sessions.filter _ = sessions
  induction sessions with
  | nil => exact .nil
  | cons s ss ih => exact (insertOrdered_perm _ _ _).trans (ih.cons s)

theorem mem_members {st : State} {name : Bytes} {s : Session} :
    s ∈ members st name ↔ s ∈ st.sessions ∧ s.group = some name := by
  rw [(members_perm st name).mem_iff]
  simp

theorem rebuildSession_valid {src dst : Session} {first : Winlink}
    (source : src.Valid) (recipient : dst.Valid) (firstMem : first ∈ src.links) :
    (rebuildSession src dst first).Valid := by
  refine ⟨source.linkOrder, ?_, recipient.lastWindows.1.filter _, ?_⟩
  · let wanted := if (linkAt dst dst.current).isSome then dst.current else src.current
    change ∃ l ∈ src.links, l.index = ((linkAt src wanted).map Winlink.index).getD first.index
    cases hit : linkAt src wanted with
    | none =>
      exact ⟨first, firstMem, rfl⟩
    | some l =>
      exact ⟨l, (link_lookup hit).1, rfl⟩
  · intro i hi
    obtain ⟨_, hit⟩ := List.mem_filter.mp hi
    cases eq : linkAt src i with
    | none => simp [eq] at hit
    | some l => exact ⟨l, (link_lookup eq).1, (link_lookup eq).2⟩

theorem rebuildSession_keeps_current {src dst : Session} {first old new : Winlink}
    (original : linkAt dst dst.current = some old) (kept : linkAt src dst.current = some new) :
    (rebuildSession src dst first).current = dst.current := by
  simpa [rebuildSession, original, kept] using (link_lookup kept).2

theorem mapMetadata_open {st : State} {orphans : List Nat}
    (wf : OpenWF st orphans) (f : Session → Session) (marked : Option Mark)
    (ids : ∀ s, (f s).id = s.id) (names : ∀ s, (f s).name = s.name)
    (links : ∀ s, (f s).links = s.links) (valid : ∀ s, s.Valid → (f s).Valid)
    (marks : ∀ m, marked = some m → st.marked = some m) :
    OpenWF { st with sessions := st.sessions.map f, marked } orphans := by
  let after := { st with sessions := st.sessions.map f, marked }
  have member {s : Session} (h : s ∈ st.sessions) : f s ∈ after.sessions :=
    List.mem_map_of_mem h
  have keys : after.sessions.map Session.id = st.sessions.map Session.id := by
    simp [after, List.map_map, Function.comp_def, ids]
  have registry : RegistryWF after := by
    refine { wf.registry with
      sessionIds := keys.symm ▸ wf.registry.sessionIds
      sessionOrder := ?_
      sessionBound := ?_
      sessionsValid := ?_ }
    · change (st.sessions.map f).Pairwise _
      rw [List.pairwise_map]
      simpa only [names] using wf.registry.sessionOrder
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      rw [ids]
      exact wf.registry.sessionBound s hs
    · intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact valid _ (wf.registry.sessionsValid s hs)
  refine ⟨registry, { wf.options with sessions := keys.symm ▸ wf.options.sessions },
    ?_, ?_, ?_, ?_⟩
  · intro s hs l hl
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact wf.linked _ ht l (links t ▸ hl)
  · intro w hw
    rcases wf.hosted w hw with ⟨s, hs, l, hl, eq⟩ | orphan
    · exact Or.inl ⟨f s, member hs, l, (links s).symm ▸ hl, eq⟩
    · exact Or.inr orphan
  · intro c hc id eq
    obtain ⟨s, hs, sid⟩ := wf.clients c hc id eq
    exact ⟨f s, member hs, (ids s).trans sid⟩
  · intro m hm
    obtain ⟨s, hs, l, hl, w, hw, sid, idx, wid, pane⟩ := wf.mark m (marks m hm)
    exact ⟨f s, member hs, l, (links s).symm ▸ hl, w, hw, (ids s).trans sid, idx, wid, pane⟩

theorem invalidateLinks_open {st : State} {orphans : List Nat}
    (wf : OpenWF st orphans) (sid : Nat) :
    OpenWF (invalidateLinks st sid) orphans := by
  refine mapMetadata_open wf
    (fun s => { s with dormantMark := s.dormantMark.filter (fun m => m.1.session != sid) })
    (st.marked.filter (·.session != sid)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro _ valid
    exact ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩
  · intro _ h
    exact (Option.filter_eq_some_iff.mp h).1

theorem clearAlertsOn_open {st : State} {orphans : List Nat}
    (wf : OpenWF st orphans) (wid : Nat) :
    OpenWF (clearAlertsOn st wid) orphans := by
  refine mapMetadata_open wf
    (fun s => { s with linkAlerts := s.linkAlerts.filter (fun pair => !(linkAt s pair.1).any (·.window == wid)) })
    st.marked (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro _ valid
    exact ⟨valid.linkOrder, valid.currentLink, valid.lastWindows⟩
  · exact fun _ h => h

theorem selectSlot_open {st : State} {s : Session} {orphans : List Nat}
    (wf : OpenWF st orphans) (hs : s ∈ st.sessions) (index : Nat) :
    OpenWF (selectSlot st s index).1 orphans := by
  unfold selectSlot
  cases eq : linkAt s index with
  | none => exact wf
  | some l =>
    by_cases he : (index == s.current) = true
    · simp [he, wf]
    · simp only [he, Bool.false_eq_true, ite_false]
      have selected := select_open wf hs ⟨l, (link_lookup eq).1, (link_lookup eq).2⟩
      cases plan : select st s index with
      | mk next rest =>
        simp only [plan] at selected ⊢
        exact clearAlertsOn_open selected _

theorem bindReplica_open {st : State} {src dst : Session} {first : Winlink} {orphans : List Nat}
    (wf : OpenWF st orphans) (hs : src ∈ st.sessions) (hd : dst ∈ st.sessions)
    (firstMem : first ∈ src.links) :
    OpenWF (bindReplica st src dst first) (dst.links.map Winlink.window ++ orphans) := by
  let t := rebuildSession src dst first
  let after := replaceSession st t
  have retained (s : Session) (hs : s ∈ st.sessions) (ne : s.id ≠ dst.id) :
      s ∈ after.sessions := replaceSession_member_other hs ne
  have added : t ∈ after.sessions := replaceSession_member hd rfl
  have valid := rebuildSession_valid (wf.registry.sessionsValid src hs)
    (wf.registry.sessionsValid dst hd) firstMem
  let cleared := { after with marked := after.marked.filter (·.session != dst.id) }
  have openAfter : OpenWF cleared (dst.links.map Winlink.window ++ orphans) := by
    refine ⟨{ replaceSession_open_registry (t := t) wf hd rfl rfl valid with },
      { replaceSession_options (s := t) wf.options with }, ?_, ?_, ?_, ?_⟩
    · intro s hm l hl
      rcases replaceSession_member_cases hm with rfl | ⟨hm, _⟩
      · exact wf.linked src hs l hl
      · exact wf.linked s hm l hl
    · intro w hw
      rcases wf.hosted w hw with ⟨s, hm, l, hl, eq⟩ | orphan
      · by_cases same : s.id = dst.id
        · have identity := registryId_inj Session.id wf.registry.sessionIds hm hd same
          subst s
          exact Or.inr (List.mem_append_left _ (eq ▸ List.mem_map_of_mem hl))
        · exact Or.inl ⟨s, retained s hm same, l, hl, eq⟩
      · exact Or.inr (List.mem_append_right _ orphan)
    · intro c hc id eq
      obtain ⟨s, hm, sid⟩ := wf.clients c hc id eq
      by_cases same : s.id = dst.id
      · exact ⟨t, added, same.symm.trans sid⟩
      · exact ⟨s, retained s hm same, sid⟩
    · intro m hm
      have ⟨old, kept⟩ := Option.filter_eq_some_iff.mp hm
      obtain ⟨s, hs, l, hl, w, hw, sid, idx, wid, pane⟩ := wf.mark m old
      have ne : s.id ≠ dst.id := by
        intro eq
        simp [← sid, eq] at kept
      exact ⟨s, retained s hs ne, l, hl, w, hw, sid, idx, wid, pane⟩
  have cleaned := invalidateLinks_open openAfter dst.id
  simpa [bindReplica, after, t, cleared, invalidateLinks, Option.filter_filter,
    Bool.and_self] using cleaned

end Tmuxspec.Server.Groups
