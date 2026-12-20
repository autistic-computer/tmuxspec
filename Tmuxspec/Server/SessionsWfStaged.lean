import Tmuxspec.Server.SessionsWfAllocation

namespace Tmuxspec.Server.Sessions

structure SessionShape (s : Session) (pending : Nat) : Prop where
  order : s.links.Pairwise (fun a b => a.index < b.index)
  history : s.lastWindows.Nodup ∧ ∀ i ∈ s.lastWindows, ∃ l ∈ s.links, l.index = i
  current : s.id ≠ pending → ∃ l ∈ s.links, l.index = s.current

structure RegistryShape (st : State) : Prop where
  sessionIds : (st.sessions.map Session.id).Nodup
  sessionOrder : st.sessions.Pairwise (fun a b => List.Lex (· < ·) a.name b.name)
  sessionBound : ∀ s ∈ st.sessions, s.id < st.nextSession
  windows : RegistryWF { st with sessions := [] }

structure StagedWF (st : State) (pending : Nat) (orphans : List Nat) : Prop where
  registry : RegistryShape st
  sessions : ∀ s ∈ st.sessions, SessionShape s pending
  options : OptionsMatch st
  linked : ∀ s ∈ st.sessions, ∀ l ∈ s.links, ∃ w ∈ st.windows, w.id = l.window
  hosted : ∀ w ∈ st.windows, LinkExists st.sessions w.id ∨ w.id ∈ orphans
  clients : ∀ c ∈ st.clients, ∀ id, c.session = some id → ∃ s ∈ st.sessions, s.id = id
  mark : ∀ m, st.marked = some m → MarkValid st.sessions st.windows m

theorem RegistryShape.of_open {st : State} (reg : RegistryWF st) : RegistryShape st := by
  exact ⟨reg.sessionIds, reg.sessionOrder, reg.sessionBound, { reg with
    sessionIds := by simp
    sessionOrder := by simp
    sessionBound := by simp
    sessionsValid := by simp }⟩

theorem StagedWF.of_open {st : State} {orphans : List Nat} (wf : OpenWF st orphans) (pending : Nat) :
    StagedWF st pending orphans :=
  ⟨RegistryShape.of_open wf.registry, fun s hs =>
    let valid := wf.registry.sessionsValid s hs
    ⟨valid.linkOrder, valid.lastWindows, fun _ => valid.currentLink⟩,
    wf.options, wf.linked, wf.hosted, wf.clients, wf.mark⟩

theorem StagedWF.to_open {st : State} {pending : Nat} {orphans : List Nat}
    (wf : StagedWF st pending orphans)
    (current : ∀ s ∈ st.sessions, s.id = pending → ∃ l ∈ s.links, l.index = s.current) :
    OpenWF st orphans :=
  ⟨{ wf.registry.windows with
    sessionIds := wf.registry.sessionIds
    sessionOrder := wf.registry.sessionOrder
    sessionBound := wf.registry.sessionBound
    sessionsValid := fun s hs =>
      let shape := wf.sessions s hs
      ⟨shape.order, if eq : s.id = pending then current s hs eq else shape.current eq, shape.history⟩ },
    wf.options, wf.linked, wf.hosted, wf.clients, wf.mark⟩

theorem StagedWF.mono {st : State} {pending : Nat} {a b : List Nat} (wf : StagedWF st pending a)
    (included : ∀ w ∈ a, w ∈ b) : StagedWF st pending b :=
  { wf with hosted := fun w hw => (wf.hosted w hw).imp id (included w.id) }

theorem RegistryShape.replace {st : State} {s t : Session} (wf : RegistryShape st)
    (member : s ∈ st.sessions) (sid : t.id = s.id) (name : t.name = s.name) :
    RegistryShape (replaceSession st t) := by
  have ids := map_replace_key Session.id Session.id t st.sessions (fun _ _ h => h)
  have names := map_replace_key Session.id Session.name t st.sessions (fun old hm h => by
    have eq := registryId_inj Session.id wf.sessionIds hm member (h.trans sid)
    exact (congrArg Session.name eq).trans name.symm)
  refine ⟨?_, ?_, ?_, wf.windows⟩
  · rw [show (replaceSession st t).sessions.map Session.id = _ from ids]
    exact wf.sessionIds
  · rw [← List.pairwise_map (f := Session.name)]
    change ((replaceSession st t).sessions.map Session.name).Pairwise _ 
    rw [show (replaceSession st t).sessions.map Session.name = _ from names, List.pairwise_map]
    exact wf.sessionOrder
  · intro a ha
    rcases replaceSession_member_cases ha with rfl | ⟨ha, _⟩
    · exact sid ▸ wf.sessionBound s member
    · exact wf.sessionBound a ha

theorem StagedWF.replaced_sessions {st : State} {s t : Session} {orphans : List Nat}
    (wf : StagedWF st s.id orphans) (valid : SessionShape t s.id) :
    ∀ a ∈ (replaceSession st t).sessions, SessionShape a s.id := by
  intro a ha
  rcases replaceSession_member_cases ha with rfl | ⟨ha, _⟩
  · exact valid
  · exact wf.sessions a ha

theorem eraseLink_stage {st : State} {s : Session} {l : Winlink} {orphans : List Nat}
    (wf : StagedWF st s.id orphans) (member : s ∈ st.sessions) (hl : l ∈ s.links) :
    StagedWF (clearLinkMark (replaceSession st (eraseLink s l.index)) s.id l.index)
      s.id (l.window :: orphans) := by
  let t := eraseLink s l.index
  have shape := wf.sessions s member
  have valid : SessionShape t s.id := by
    refine ⟨shape.order.sublist List.filter_sublist, ⟨shape.history.1.filter _, ?_⟩,
      fun impossible => (impossible rfl).elim⟩
    intro i hi
    have keep : i ∈ s.lastWindows ∧ i ≠ l.index := by simpa [t, eraseLink, eraseHistory] using hi
    obtain ⟨a, ha, eq⟩ := shape.history.2 i keep.1
    exact ⟨a, by simp [t, eraseLink, ha, eq, keep.2], eq⟩
  have nd : (s.links.map Winlink.index).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact shape.order.imp Nat.ne_of_lt
  have tMem : t ∈ (replaceSession st t).sessions := replaceSession_member member rfl
  have survive (a : Session) (ha : a ∈ st.sessions) (b : Winlink) (hb : b ∈ a.links)
      (safe : a.id ≠ s.id ∨ b.index ≠ l.index) :
      ∃ a' ∈ (replaceSession st t).sessions, b ∈ a'.links ∧ a'.id = a.id := by
    by_cases eq : a.id = s.id
    · have same := registryId_inj Session.id wf.registry.sessionIds ha member eq
      subst a
      exact ⟨t, tMem, by simp [t, eraseLink, hb, safe.resolve_left (by simp)], rfl⟩
    · exact ⟨a, replaceSession_member_other ha eq, hb, rfl⟩
  have registry := RegistryShape.replace (t := t) wf.registry member rfl rfl
  refine ⟨{ registry with windows := { registry.windows with } },
    wf.replaced_sessions valid, { replaceSession_options wf.options with }, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rcases replaceSession_member_cases ha with rfl | ⟨ho, _⟩
    · exact wf.linked s member b (List.mem_filter.mp hb).1
    · exact wf.linked a ho b hb
  · intro w hw
    rcases wf.hosted w hw with ⟨a, ha, b, hb, eq⟩ | old
    · by_cases wid : w.id = l.window
      · exact Or.inr (by simp [wid])
      · have safe : a.id ≠ s.id ∨ b.index ≠ l.index := by
          by_cases aid : a.id = s.id
          · apply Or.inr
            intro same
            have eqSession := registryId_inj Session.id wf.registry.sessionIds ha member aid
            subst a
            have eqLink := registryId_inj Winlink.index nd hb hl same
            exact wid (eq.symm.trans (congrArg Winlink.window eqLink))
          · exact Or.inl aid
        obtain ⟨a', ha', hb', _⟩ := survive a ha b hb safe
        exact Or.inl ⟨a', ha', b, hb', eq⟩
    · exact Or.inr (List.mem_cons_of_mem _ old)
  · intro c hc id eq
    obtain ⟨a, ha, same⟩ := wf.clients c hc id eq
    by_cases h : a.id = s.id
    · exact ⟨t, tMem, h.symm.trans same⟩
    · exact ⟨a, replaceSession_member_other ha h, same⟩
  · intro m hm
    obtain ⟨original, kept⟩ := Option.filter_eq_some_iff.mp hm
    obtain ⟨a, ha, b, hb, w, hw, sid, idx, wid, pane⟩ := wf.mark m original
    have safe : a.id ≠ s.id ∨ b.index ≠ l.index := by simpa [sid, idx] using kept
    obtain ⟨a', ha', hb', idEq⟩ := survive a ha b hb safe
    exact ⟨a', ha', b, hb', w, hw, idEq.trans sid, idx, wid, pane⟩

theorem dropWindow_stage {st : State} {wid : Nat} {w : Window} {pending : Nat} {orphans : List Nat}
    (wf : StagedWF st pending orphans) (found : windowById st wid = some w)
    (unlinked : ¬ LinkExists st.sessions wid) :
    StagedWF (dropWindow st wid) pending (orphans.filter (· != wid)) := by
  have keep (w : Window) : w ∈ (dropWindow st wid).windows ↔ w ∈ st.windows ∧ w.id ≠ wid := by
    simp [dropWindow, removeWindow]
  refine ⟨⟨wf.registry.sessionIds, wf.registry.sessionOrder, wf.registry.sessionBound,
    { removeWindow_registry wf.registry.windows wid with }⟩, wf.sessions,
    dropWindow_options found wf.registry.windows.windowIds wf.registry.windows.paneIds wf.options,
    ?_, ?_, wf.clients, ?_⟩
  · intro s hs l hl
    obtain ⟨w, hw, eq⟩ := wf.linked s hs l hl
    exact ⟨w, (keep w).mpr ⟨hw, fun h => unlinked ⟨s, hs, l, hl, eq.symm.trans h⟩⟩, eq⟩
  · intro w hw
    obtain ⟨hm, ne⟩ := (keep w).mp hw
    exact (wf.hosted w hm).imp id (fun h => by simp [h, ne])
  · intro m hm
    obtain ⟨s, hs, l, hl, w, hw, sid, i, eq, hp⟩ := wf.mark m hm
    exact ⟨s, hs, l, hl, w, (keep w).mpr ⟨hw, fun e => unlinked ⟨s, hs, l, hl, eq.symm.trans e⟩⟩,
      sid, i, eq, hp⟩

theorem releaseWindow_stage {st : State} {wid pending : Nat} {orphans : List Nat}
    (wf : StagedWF st pending orphans) :
    StagedWF (releaseWindow st wid).1 pending (orphans.filter (· != wid)) := by
  cases linked : (sessionsLinking st wid).isEmpty with
  | false =>
    have hosted : LinkExists st.sessions wid := by
      apply Classical.byContradiction
      intro absent
      have yes := sessionsLinking_empty.mpr absent
      simp [linked] at yes
    rw [show (releaseWindow st wid).1 = st by simp [releaseWindow, linked]]
    refine { wf with hosted := ?_ }
    intro w hw
    by_cases eq : w.id = wid
    · exact Or.inl (eq ▸ hosted)
    · exact (wf.hosted w hw).imp id (fun h => by simp [h, eq])
  | true =>
    cases found : windowById st wid with
    | none =>
      rw [show (releaseWindow st wid).1 = st by simp [releaseWindow, found]]
      refine { wf with hosted := ?_ }
      intro w hw
      have ne : w.id ≠ wid := find_none_key found w hw
      exact (wf.hosted w hw).imp id (fun h => by simp [h, ne])
    | some w =>
      have openAfter := dropWindow_stage wf found (sessionsLinking_empty.mp linked)
      simpa [releaseWindow, linked, found] using openAfter

theorem dropLink_stage {st : State} {s : Session} {l : Winlink}
    (wf : StagedWF st s.id []) (member : s ∈ st.sessions) (hl : l ∈ s.links) :
    let next := dropLink st s l
    StagedWF next.1 s.id [] ∧ next.2.1 ∈ next.1.sessions ∧
    next.1.sessions = (replaceSession st next.2.1).sessions ∧
    next.1.nextWindow = st.nextWindow ∧ next.1.nextPane = st.nextPane := by
  have regular := releaseWindow_stage (wid := l.window) (eraseLink_stage wf member hl)
  have sessions := releaseWindow_sessions (clearLinkMark (replaceSession st (eraseLink s l.index))
    s.id l.index) l.window none
  have shape : ∀ (before : State) (wid : Nat),
      (releaseWindow before wid).1.nextWindow = before.nextWindow ∧
      (releaseWindow before wid).1.nextPane = before.nextPane := by
    intro before wid
    unfold releaseWindow
    split <;> exact ⟨rfl, rfl⟩
  have staged : StagedWF (dropLink st s l).1 s.id [] := by
    change StagedWF (releaseWindow (clearLinkMark (replaceSession st (eraseLink s l.index))
      s.id l.index) l.window).1 s.id []
    simpa using regular
  exact ⟨staged, by
    change eraseLink s l.index ∈ (releaseWindow (clearLinkMark
      (replaceSession st (eraseLink s l.index)) s.id l.index) l.window).1.sessions
    rw [sessions]
    exact replaceSession_member member rfl, sessions, (shape _ _).1, (shape _ _).2⟩

end Tmuxspec.Server.Sessions
