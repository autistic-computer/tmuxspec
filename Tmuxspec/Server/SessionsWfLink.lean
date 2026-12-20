import Tmuxspec.Server.SessionsWfStaged

namespace Tmuxspec.Server.Sessions

theorem insertedLink_members {s : Session} {l q : Winlink} :
    q ∈ (insertLink s l).links ↔ q = l ∨ q ∈ s.links := by
  exact (insertOrdered_perm (fun a b : Winlink => a.index < b.index) l s.links).mem_iff.trans
    List.mem_cons

theorem insertedLink_valid {s : Session} {l : Winlink} {pending : Nat} (force : Bool)
    (shape : SessionShape s pending) (fresh : linkAt s l.index = none)
    (current : force = false → ∃ l ∈ s.links, l.index = s.current) :
    (if force then { insertLink s l with current := l.index } else insertLink s l).Valid := by
  have order : (insertLink s l).links.Pairwise (fun a b => a.index < b.index) := by
    apply insertOrdered_pairwise (fun a b : Winlink => a.index < b.index) Nat.lt_trans shape.order
    intro old hm
    exact (Nat.lt_or_gt_of_ne ((find_none_key (key := Winlink.index) fresh old hm).symm))
  have history : (insertLink s l).lastWindows.Nodup ∧
      ∀ i ∈ (insertLink s l).lastWindows, ∃ q ∈ (insertLink s l).links, q.index = i := by
    refine ⟨shape.history.1, ?_⟩
    intro i hi
    obtain ⟨q, hq, eq⟩ := shape.history.2 i hi
    exact ⟨q, insertedLink_members.mpr (Or.inr hq), eq⟩
  cases force
  · obtain ⟨q, hq, eq⟩ := current rfl
    exact ⟨order, ⟨q, insertedLink_members.mpr (Or.inr hq), eq⟩, history⟩
  · exact ⟨order, ⟨l, insertedLink_members.mpr (Or.inl rfl), rfl⟩, history⟩

theorem addLink_open {st : State} {s : Session} {l : Winlink} {orphans : List Nat}
    (wf : StagedWF st s.id orphans) (member : s ∈ st.sessions) (force : Bool)
    (fresh : linkAt s l.index = none)
    (current : force = false → ∃ l ∈ s.links, l.index = s.current)
    (window : ∃ w ∈ st.windows, w.id = l.window) :
    let t := if force then { insertLink s l with current := l.index } else insertLink s l
    OpenWF (replaceSession st t) (orphans.filter (· != l.window)) ∧ t ∈ (replaceSession st t).sessions := by
  let t := if force then { insertLink s l with current := l.index } else insertLink s l
  have id : t.id = s.id := by cases force <;> rfl
  have name : t.name = s.name := by cases force <;> rfl
  have links : t.links = (insertLink s l).links := by cases force <;> rfl
  have valid := insertedLink_valid force (wf.sessions s member) fresh current
  have ht := replaceSession_member member id
  have keep (a : Session) (ha : a ∈ st.sessions) :
      ∃ b ∈ (replaceSession st t).sessions, b.id = a.id ∧ ∀ q ∈ a.links, q ∈ b.links := by
    by_cases eq : a.id = s.id
    · have same := registryId_inj Session.id wf.registry.sessionIds ha member eq
      subst a
      exact ⟨t, ht, id, fun q hq => links ▸ insertedLink_members.mpr (Or.inr hq)⟩
    · exact ⟨a, replaceSession_member_other ha (fun h => eq (h.trans id)), rfl, fun _ h => h⟩
  have after : StagedWF (replaceSession st t) s.id (orphans.filter (· != l.window)) := by
    refine ⟨wf.registry.replace member id name,
      wf.replaced_sessions ⟨valid.linkOrder, valid.lastWindows, fun _ => valid.currentLink⟩,
      replaceSession_options wf.options, ?_, ?_, ?_, ?_⟩
    · intro a ha q hq
      rcases replaceSession_member_cases ha with rfl | ⟨ho, _⟩
      · rw [links] at hq
        rcases insertedLink_members.mp hq with rfl | old
        · exact window
        · exact wf.linked s member q old
      · exact wf.linked a ho q hq
    · intro w hw
      by_cases eq : w.id = l.window
      · exact Or.inl ⟨t, ht, l, links ▸ insertedLink_members.mpr (Or.inl rfl), eq.symm⟩
      · rcases wf.hosted w hw with ⟨a, ha, q, hq, win⟩ | orphan
        · obtain ⟨b, hb, _, retained⟩ := keep a ha
          exact Or.inl ⟨b, hb, q, retained q hq, win⟩
        · exact Or.inr (List.mem_filter.mpr ⟨orphan, by simpa using eq⟩)
    · intro c hc id eq
      obtain ⟨a, ha, aid⟩ := wf.clients c hc id eq
      obtain ⟨b, hb, bid, _⟩ := keep a ha
      exact ⟨b, hb, bid.trans aid⟩
    · intro m hm
      obtain ⟨a, ha, q, hq, w, hw, aid, idx, wid, pane⟩ := wf.mark m hm
      obtain ⟨b, hb, bid, retained⟩ := keep a ha
      exact ⟨b, hb, q, retained q hq, w, hw, bid.trans aid, idx, wid, pane⟩
  refine ⟨after.to_open ?_, ht⟩
  intro a ha aid
  rcases replaceSession_member_cases ha with rfl | ⟨_, ne⟩
  · exact valid.currentLink
  · exact (ne (aid.trans id.symm)).elim

theorem attachLink_wf {st : State} {s : Session} {l : Winlink}
    (wf : StagedWF st s.id []) (member : s ∈ st.sessions) (detached force : Bool)
    (fresh : linkAt s l.index = none)
    (current : force = false → ∃ l ∈ s.links, l.index = s.current)
    (window : ∃ w ∈ st.windows, w.id = l.window) :
    WellFormed (attachLink st s l detached force).1 := by
  have spec := addLink_open wf member force fresh current window
  have belongs : l ∈ (insertLink s l).links := insertedLink_members.mpr (Or.inl rfl)
  cases force
  · have worlds : WellFormed (replaceSession st (insertLink s l)) := spec.1.close
    cases detached
    · exact select_wellFormed worlds spec.2 ⟨l, belongs, rfl⟩
    · exact worlds
  · have worlds : WellFormed (replaceSession st { insertLink s l with current := l.index }) := spec.1.close
    unfold attachLink
    simp only [ite_true]
    rw [replaceSession_twice (s := insertLink s l) (t := { insertLink s l with current := l.index }) rfl]
    exact tick_wellFormed worlds

theorem attachLink_sessions {st : State} {s : Session} {l : Winlink} (detached force : Bool) :
    (attachLink st s l detached force).1.sessions =
      (replaceSession st (attachLink st s l detached force).2.1).sessions ∧
    (attachLink st s l detached force).2.1.id = s.id ∧
    (attachLink st s l detached force).2.1.links = (insertLink s l).links := by
  unfold attachLink
  cases force
  · simp only [Bool.false_eq_true, ite_false]
    cases detached
    · simp only [Bool.false_eq_true, ite_false]
      unfold select
      split
      · exact ⟨rfl, rfl, rfl⟩
      · let stamp := some (st.nextWindow, st.clock + 1)
        have view := selectIndex_view (insertLink s l) l.index stamp
        refine ⟨?_, view.1, view.2⟩
        change (replaceSession (replaceSession st (insertLink s l)) (selectIndex (insertLink s l) l.index stamp)).sessions =
          (replaceSession st (selectIndex (insertLink s l) l.index stamp)).sessions
        rw [replaceSession_twice view.1.symm]
    · exact ⟨rfl, rfl, rfl⟩
  · let t := { insertLink s l with current := l.index }
    change (replaceSession (replaceSession st (insertLink s l)) t).sessions =
      (replaceSession st t).sessions ∧ t.id = s.id ∧ t.links = (insertLink s l).links
    rw [replaceSession_twice (s := insertLink s l) (t := t) rfl]
    exact ⟨rfl, rfl, rfl⟩

theorem attachLink_clients {st : State} {s : Session} {l : Winlink} (detached force : Bool) :
    (attachLink st s l detached force).1.clients = st.clients := by
  unfold attachLink
  split
  · rfl
  · split
    · rfl
    · exact select_clients _ _ _

theorem installMark_session {st : State} {s : Session} (wf : WellFormed st) (member : s ∈ st.sessions)
    (mark : Option TrackedMark) :
    ∃ t ∈ (installMark st mark).sessions, t.id = s.id ∧ t.links = s.links := by
  cases mark with
  | none => exact ⟨s, member, rfl, rfl⟩
  | some mark =>
    let visible := visibleMark st mark
    let dormant := if visible.isNone then some (mark.link, mark.window, mark.pane) else none
    let marked := { st with marked := visible }
    change ∃ t ∈ (rememberMark marked mark.origin dormant).sessions, t.id = s.id ∧ t.links = s.links
    let displaced := dormant.bind fun (ref, wid, pane) => saveDisplacedLink marked mark.origin ref wid pane
    let saved := { marked with displacedMark := displaced }
    let stored := if displaced.isSome then none else dormant
    change ∃ t ∈ (match sessionById st mark.origin with
      | some old => replaceSession saved { old with dormantMark := stored }
      | none => saved).sessions, t.id = s.id ∧ t.links = s.links
    split
    · rename_i old found
      by_cases same : s.id = old.id
      · obtain ⟨oldMem, _⟩ := session_lookup found
        have eq := registryId_inj Session.id wf.sessionIds member oldMem same
        subst old
        exact ⟨{s with dormantMark := stored}, replaceSession_member member rfl, rfl, rfl⟩
      · exact ⟨s, replaceSession_member_other member same, rfl, rfl⟩
    · exact ⟨s, member, rfl, rfl⟩

theorem installMark_options (st : State) (mark : Option TrackedMark) :
    (installMark st mark).options = st.options := by
  cases mark with
  | none => rfl
  | some mark =>
    change (rememberMark { st with marked := visibleMark st mark } mark.origin _).options = _
    unfold rememberMark
    dsimp only
    cases found : sessionById st mark.origin <;>
      simp only [sessionById] at found ⊢ <;> rw [found] <;> rfl

theorem transferMark_options (st : State) (src dst : Session) (l : Winlink) (i : Nat) :
    (transferMark st src l dst i).options = st.options :=
  installMark_options st _

theorem transferMark_wf {st : State} {src dst : Session} {l : Winlink} {i : Nat}
    (wf : WellFormed st) : WellFormed (transferMark st src l dst i) :=
  installMark_wf wf _

end Tmuxspec.Server.Sessions
