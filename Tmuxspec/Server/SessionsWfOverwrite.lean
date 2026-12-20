import Tmuxspec.Server.SessionsWfPublish

namespace Tmuxspec.Server.Sessions

def prepareSlot (st : State) (s : Session) (idx : Nat) : State × Session × List String :=
  (linkAt s idx).elim (st, s, []) (dropLink st s)

structure PreparedSlot (st : State) (s : Session) (idx : Nat) : Prop where
  staged : StagedWF (prepareSlot st s idx).1 s.id []
  member : (prepareSlot st s idx).2.1 ∈ (prepareSlot st s idx).1.sessions
  available : linkAt (prepareSlot st s idx).2.1 idx = none
  id : (prepareSlot st s idx).2.1.id = s.id
  sessions : (prepareSlot st s idx).1.sessions =
    (replaceSession st (prepareSlot st s idx).2.1).sessions
  other : OtherSessions st (prepareSlot st s idx).1 s.id
  clients : (prepareSlot st s idx).1.clients = st.clients
  current : (prepareSlot st s idx).2.1.current = s.current
  links : ∀ l ∈ s.links, l.index ≠ idx → l ∈ (prepareSlot st s idx).2.1.links
  window : ∀ w ∈ st.windows, (∀ l, linkAt s idx = some l → w.id ≠ l.window) →
    w ∈ (prepareSlot st s idx).1.windows
  windowCounter : (prepareSlot st s idx).1.nextWindow = st.nextWindow
  paneCounter : (prepareSlot st s idx).1.nextPane = st.nextPane

theorem replaceSession_self {st : State} {s : Session} (nd : (st.sessions.map Session.id).Nodup)
    (member : s ∈ st.sessions) : replaceSession st s = st := by
  have projection : (replaceSession st s).sessions = st.sessions := by
    change (st.sessions.map _) = st.sessions
    conv => rhs; rw [← List.map_id st.sessions]
    apply List.map_congr_left
    intro a hm
    by_cases id : a.id = s.id
    · simp [registryId_inj Session.id nd hm member id]
    · simp [id]
  cases st
  simp_all [replaceSession]

theorem prepareSlot_spec {st : State} {s : Session} {idx : Nat}
    (wf : StagedWF st s.id []) (member : s ∈ st.sessions) : PreparedSlot st s idx := by
  cases hit : linkAt s idx with
  | none =>
    have eq : prepareSlot st s idx = (st, s, []) := by simp [prepareSlot, hit]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [eq]
    · exact wf
    · exact member
    · exact hit
    · change st.sessions = (replaceSession st s).sessions
      rw [replaceSession_self wf.registry.sessionIds member]
    · exact otherSessions_refl _ _
    · exact fun _ hm _ => hm
    · exact fun _ hm _ => hm
  | some old =>
    obtain ⟨hm, oldIndex⟩ := link_lookup hit
    have eq : prepareSlot st s idx = dropLink st s old := by simp [prepareSlot, hit]
    have out := dropLink_stage wf member hm
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [eq]
    · exact out.1
    · exact out.2.1
    · change linkAt (eraseLink s old.index) idx = none
      apply List.find?_eq_none.mpr
      intro l hl
      have diff : l.index ≠ idx := by
        simpa [eraseLink, oldIndex] using (List.mem_filter.mp hl).2
      simp [diff]
    · rfl
    · exact out.2.2.1
    · intro other diff
      change other ∈ (dropLink st s old).1.sessions ↔ other ∈ st.sessions
      rw [out.2.2.1]
      exact replaceSession_other other diff
    · change (releaseWindow
        (clearLinkMark (replaceSession st (eraseLink s old.index)) s.id old.index) old.window).1.clients = st.clients
      unfold releaseWindow
      split <;> rfl
    · rfl
    · intro l hl diff
      change l ∈ (eraseLink s old.index).links
      simp [eraseLink, oldIndex, hl, diff]
    · intro w hw keep
      have diff := keep old hit
      change w ∈ (releaseWindow
        (clearLinkMark (replaceSession st (eraseLink s old.index)) s.id old.index) old.window).1.windows
      unfold releaseWindow
      split
      · exact hw
      · simp [dropWindow, removeWindow, replaceSession, clearLinkMark, hw, diff]
    · exact out.2.2.2.1
    · exact out.2.2.2.2

theorem preparedCurrent {st : State} {s : Session} {idx : Nat}
    (p : PreparedSlot st s idx) (valid : s.Valid)
    (keep : ((linkAt s idx).isSome && s.current == idx) = false) :
    ∃ l ∈ (prepareSlot st s idx).2.1.links, l.index = (prepareSlot st s idx).2.1.current := by
  obtain ⟨l, hl, atCurrent⟩ := valid.currentLink
  have diff : l.index ≠ idx := by
    intro eq
    have current : s.current = idx := atCurrent.symm.trans eq
    obtain ⟨q, got⟩ := find_key_exists (key := Winlink.index) ⟨l, hl, eq⟩
    change linkAt s idx = some q at got
    simp [got, current] at keep
  exact ⟨l, p.links l hl diff, atCurrent.trans p.current.symm⟩

theorem prepared_close {st : State} {s : Session} {idx : Nat}
    (p : PreparedSlot st s idx)
    (current : ∃ l ∈ (prepareSlot st s idx).2.1.links, l.index = (prepareSlot st s idx).2.1.current) :
    WellFormed (prepareSlot st s idx).1 := by
  apply OpenWF.close (p.staged.to_open ?_)
  intro a ha aid
  have id : a.id = (prepareSlot st s idx).2.1.id := aid.trans p.id.symm
  have eq := registryId_inj Session.id p.staged.registry.sessionIds ha p.member id
  exact eq.symm ▸ current

end Tmuxspec.Server.Sessions
