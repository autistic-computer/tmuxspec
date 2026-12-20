import Tmuxspec.Server.UpdateThm
import Tmuxspec.Layout.Shape

namespace Tmuxspec.Server.Clients

open Parse (bytes)

def countedSession (c : Client) : Option Nat :=
  if c.countedExit || c.flags.contains (bytes "suspended") then none else c.session

def attachedCount (clients : List Client) (id : Nat) : Nat :=
  clients.countP (fun c => countedSession c == some id)

structure ClientsWF (st : State) : Prop where
  lastSessions : ∀ c ∈ st.clients, ∀ id, c.lastSession = some id → id ∈ st.sessions.map Session.id
  counts : ∀ s ∈ st.sessions, s.attached = attachedCount st.clients s.id

def GroupsPreserved (before after : State) : Prop :=
  ∀ a ∈ after.sessions, ∃ b ∈ before.sessions,
    a.id = b.id ∧ a.group = b.group ∧ a.groupPosition = b.groupPosition ∧ a.links = b.links

theorem GroupsPreserved.refl (st : State) : GroupsPreserved st st :=
  fun a ha => ⟨a, ha, rfl, rfl, rfl, rfl⟩

theorem GroupsPreserved.trans {a b c : State} (first : GroupsPreserved a b)
    (second : GroupsPreserved b c) : GroupsPreserved a c := by
  intro x hx
  obtain ⟨y, hy, yid, ygrp, ypos, ylinks⟩ := second x hx
  obtain ⟨z, hz, zid, zgrp, zpos, zlinks⟩ := first y hy
  exact ⟨z, hz, yid.trans zid, ygrp.trans zgrp, ypos.trans zpos, ylinks.trans zlinks⟩

structure Change (st : State) where
  state : State
  wellFormed : WellFormed st → WellFormed state
  clientsWF : WellFormed st → ClientsWF st → ClientsWF state
  groupsPreserved : GroupsPreserved st state

def unchanged (st : State) : Change st := ⟨st, id, fun _ => id, GroupsPreserved.refl st⟩

def Change.next (before : Change st) (after : Change before.state) : Change st :=
  ⟨after.state, after.wellFormed ∘ before.wellFormed,
    fun wf cf => after.clientsWF (before.wellFormed wf) (before.clientsWF wf cf),
    before.groupsPreserved.trans after.groupsPreserved⟩

theorem mapSessions_wellFormed {st : State} (wf : WellFormed st) (f : Session → Session)
    (ids : ∀ s, (f s).id = s.id) (names : ∀ s, (f s).name = s.name)
    (links : ∀ s, (f s).links = s.links) (valid : ∀ s ∈ st.sessions, (f s).Valid) :
    WellFormed { st with sessions := st.sessions.map f } := by
  have sameIds : (st.sessions.map f).map Session.id = st.sessions.map Session.id := by
    simp [List.map_map, Function.comp_def, ids]
  have sameNames : (st.sessions.map f).map Session.name = st.sessions.map Session.name := by
    simp [List.map_map, Function.comp_def, names]
  refine ⟨⟨?_, wf.windowIds, wf.paneIds, ?_, wf.windowOrder, ?_, wf.windowBound,
    wf.paneBound, ?_, wf.windowsValid⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, wf.optionsMatch.windows, wf.optionsMatch.panes⟩⟩
  · exact sameIds.symm ▸ wf.sessionIds
  · change List.Pairwise (fun a b : Session => List.Lex (· < ·) a.name b.name) (st.sessions.map f)
    rw [← List.pairwise_map (f := Session.name), sameNames, List.pairwise_map]
    exact wf.sessionOrder
  · intro s hs
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hs
    exact ids old ▸ wf.sessionBound old ho
  · intro s hs
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hs
    exact valid old ho
  · intro s hs l hl
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hs
    exact wf.linkWindows old ho l (links old ▸ hl)
  · intro w hw
    obtain ⟨s, hs, l, hl, key⟩ := wf.windowLinks w hw
    exact ⟨f s, List.mem_map_of_mem hs, l, (links s).symm ▸ hl, key⟩
  · intro c hc k hk
    obtain ⟨s, hs, key⟩ := wf.clientSessions c hc k hk
    exact ⟨f s, List.mem_map_of_mem hs, (ids s).trans key⟩
  · intro m hm
    obtain ⟨s, hs, l, hl, w, hw, sid, rest⟩ := wf.markedPane m hm
    exact ⟨f s, List.mem_map_of_mem hs, l, (links s).symm ▸ hl, w, hw, (ids s).trans sid, rest⟩
  · exact sameIds.symm ▸ wf.optionsMatch.sessions

def mapSessions (st : State) (f : Session → Session)
    (ids : ∀ s, (f s).id = s.id) (names : ∀ s, (f s).name = s.name)
    (links : ∀ s, (f s).links = s.links) (valid : ∀ s ∈ st.sessions, s.Valid → (f s).Valid)
    (counts : ∀ s, (f s).attached = s.attached)
    (group : ∀ s, (f s).group = s.group := by intro _; rfl)
    (pos : ∀ s, (f s).groupPosition = s.groupPosition := by intro _; rfl) : Change st :=
  ⟨{ st with sessions := st.sessions.map f },
    fun wf => mapSessions_wellFormed wf f ids names links (fun s hs => valid s hs (wf.sessionsValid s hs)),
    fun _ wf => ⟨by
      intro c hc k hk
      simpa [List.map_map, Function.comp_def, ids] using wf.lastSessions c hc k hk,
      by
        intro s hs
        obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hs
        rw [ids, counts]
        exact wf.counts old ho⟩,
    fun s hs => by
      obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hs
      exact ⟨old, ho, ids old, group old, pos old, links old⟩⟩

def recount (st : State) : State :=
  { st with sessions := st.sessions.map fun s =>
      { s with attached := attachedCount st.clients s.id } }

theorem recount_ids (st : State) : (recount st).sessions.map Session.id = st.sessions.map Session.id := by
  simp [recount, List.map_map, Function.comp_def]

theorem recount_wellFormed {st : State} (wf : WellFormed st) : WellFormed (recount st) :=
  mapSessions_wellFormed wf _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun s hs => let v := wf.sessionsValid s hs; ⟨v.linkOrder, v.currentLink, v.lastWindows⟩)

theorem recount_clientsWF (st : State) (lastSessions : ∀ c ∈ st.clients, ∀ id,
    c.lastSession = some id → id ∈ st.sessions.map Session.id) : ClientsWF (recount st) := by
  refine ⟨?_, ?_⟩
  · rw [recount_ids]
    exact lastSessions
  · intro s hs
    obtain ⟨old, _, rfl⟩ := List.mem_map.mp hs
    rfl

theorem recount_groupsPreserved (st : State) : GroupsPreserved st (recount st) := by
  intro s hs
  obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hs
  exact ⟨old, ho, rfl, rfl, rfl, rfl⟩

def putClients (st : State) (clients : List Client)
    (sessions : WellFormed st → ∀ c ∈ clients, ∀ k, c.session = some k →
      ∃ s ∈ st.sessions, s.id = k)
    (lastSessions : WellFormed st → ClientsWF st → ∀ c ∈ clients, ∀ k, c.lastSession = some k →
      k ∈ st.sessions.map Session.id) : Change st :=
  ⟨recount { st with clients },
    fun wf => recount_wellFormed
      ⟨⟨wf.sessionIds, wf.windowIds, wf.paneIds, wf.sessionOrder, wf.windowOrder,
        wf.sessionBound, wf.windowBound, wf.paneBound, wf.sessionsValid, wf.windowsValid⟩,
        ⟨wf.linkWindows, wf.windowLinks, sessions wf, wf.markedPane⟩,
        ⟨wf.optionsMatch.sessions, wf.optionsMatch.windows, wf.optionsMatch.panes⟩⟩,
    fun wf cf => recount_clientsWF _ (lastSessions wf cf),
    recount_groupsPreserved { st with clients }⟩

theorem mem_modify (f : α → α) (xs : List α) (i : Nat) {a : α}
    (h : a ∈ xs.modify i f) : ∃ b ∈ xs, a = b ∨ a = f b := by
  induction xs generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero =>
      rcases List.mem_cons.mp h with h | h
      · exact ⟨b, by simp, Or.inr h⟩
      · exact ⟨a, by simp [h], Or.inl rfl⟩
    | succ i =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨a, by simp, Or.inl rfl⟩
      · obtain ⟨old, ho, eq⟩ := ih i h
        exact ⟨old, by simp [ho], eq⟩

def modifyClient (st : State) (i : Nat) (f : Client → Client)
    (session : ∀ c, (f c).session = c.session ∨ (f c).session = none ∨
      (∃ s ∈ st.sessions, (f c).session = some s.id))
    (lastSession : ∀ c, (f c).lastSession = c.lastSession ∨ (f c).lastSession = c.session ∨
      (f c).lastSession = none) : Change st :=
  putClients st (st.clients.modify i f) (by
    intro wf c hc k hk
    obtain ⟨old, ho, eq⟩ := mem_modify f _ _ hc
    rcases eq with eq | eq
    · subst c
      exact wf.clientSessions old ho k hk
    · subst c
      rcases session old with same | absent | ⟨s, hs, ref⟩
      · exact wf.clientSessions old ho k (same.symm.trans hk)
      · simp [absent] at hk
      · exact ⟨s, hs, by simpa [ref] using hk⟩) (by
    intro base wf c hc k hk
    obtain ⟨old, ho, eq⟩ := mem_modify f _ _ hc
    rcases eq with eq | eq
    · subst c
      exact wf.lastSessions old ho k hk
    · subst c
      rcases lastSession old with same | current | absent
      · exact wf.lastSessions old ho k (same.symm.trans hk)
      · obtain ⟨s, hs, key⟩ := base.clientSessions old ho k (current.symm.trans hk)
        exact List.mem_map.mpr ⟨s, hs, key⟩
      · simp [absent] at hk)

def retainClients (st : State) (keep : Client × Nat → Bool) : Change st :=
  let kept := (st.clients.zipIdx.filter keep).map Prod.fst
  have source : ∀ c ∈ kept, c ∈ st.clients := by
    intro c hc
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hc
    have indexed := (List.mem_filter.mp hr).1
    have projected := List.mem_map_of_mem (f := Prod.fst) indexed
    simpa using projected
  putClients st kept (fun wf c hc => wf.clientSessions c (source c hc))
    (fun _ wf c hc => wf.lastSessions c (source c hc))

def keepSessions (st : State) (keep : Nat → Bool) : List Session :=
  st.sessions.filter (fun s => keep s.id)

def linked (sessions : List Session) (wid : Nat) : Bool :=
  sessions.any fun s => s.links.any (·.window == wid)

theorem linked_iff {ss : List Session} {wid : Nat} : linked ss wid = true ↔ LinkExists ss wid := by
  simp [linked, LinkExists, List.any_eq_true]

def pruneState (st : State) (keep : Nat → Bool) (clients : List Client) : State :=
  let sessions := keepSessions st keep
  let keepWindow := linked sessions
  { st with
    sessions := sessions
    clients := clients
    windows := st.windows.filter (fun w => keepWindow w.id)
    marked := st.marked.filter (fun m => keep m.session)
    options := { st.options with
      sessions := st.options.sessions.filter (fun p => keep p.1)
      windows := st.options.windows.filter (fun p => keepWindow p.1)
      panes := st.options.panes.filter (fun p => keepWindow p.window) } }

theorem owners_filter (ws : List Window) (keep : Nat → Bool) :
    paneOwners (ws.filter fun w => keep w.id) =
      (paneOwners ws).filter (fun pair => keep pair.2) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [paneOwners] at ih ⊢
    have all : ∀ xs : List Pane, xs.filter (fun _ => true) = xs := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [ih]
    cases h : keep w.id <;> simp [h, List.filter_map, Function.comp_def, ih, all]

theorem prune_wellFormed {st : State} (wf : WellFormed st) (keep : Nat → Bool)
    (clients : List Client)
    (live : ∀ c ∈ clients, ∀ k, c.session = some k → ∃ s ∈ keepSessions st keep, s.id = k) :
    WellFormed (pruneState st keep clients) := by
  let after := pruneState st keep clients
  have ss : after.sessions.Sublist st.sessions := List.filter_sublist
  have ws : after.windows.Sublist st.windows := List.filter_sublist
  have ps : (paneOwners after.windows).Sublist (paneOwners st.windows) := flatMap_sublist ws _
  refine ⟨⟨(ss.map _).nodup wf.sessionIds, (ws.map _).nodup wf.windowIds,
      (ps.map _).nodup wf.paneIds, wf.sessionOrder.sublist ss, wf.windowOrder.sublist ws,
      fun s hs => wf.sessionBound s (ss.mem hs), fun w hw => wf.windowBound w (ws.mem hw),
      fun p hp => wf.paneBound p ((ps.map _).mem hp),
      fun s hs => wf.sessionsValid s (ss.mem hs), fun w hw => wf.windowsValid w (ws.mem hw)⟩,
    ⟨?_, ?_, live, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro s hs l hl
    obtain ⟨w, hw, eq⟩ := wf.linkWindows s (ss.mem hs) l hl
    have link : linked after.sessions w.id = true := linked_iff.mpr ⟨s, hs, l, hl, eq.symm⟩
    exact ⟨w, List.mem_filter.mpr ⟨hw, link⟩, eq⟩
  · intro w hw
    have h : w ∈ st.windows.filter (fun w => linked after.sessions w.id) := hw
    exact linked_iff.mp (List.mem_filter.mp h).2
  · intro m hm
    have filtered : st.marked = some m ∧ keep m.session = true := Option.filter_eq_some_iff.mp hm
    obtain ⟨s, hs, l, hl, w, hw, sid, idx, wid, hp⟩ := wf.markedPane m filtered.1
    have kept : s ∈ after.sessions := List.mem_filter.mpr ⟨hs, sid ▸ filtered.2⟩
    have link : linked after.sessions w.id = true := linked_iff.mpr ⟨s, kept, l, hl, wid.symm⟩
    exact ⟨s, kept, l, hl, w, List.mem_filter.mpr ⟨hw, link⟩, sid, idx, wid, hp⟩
  · simpa [pruneState, keepSessions, List.filter_map, Function.comp_def] using
      wf.optionsMatch.sessions.filter keep
  · simpa [pruneState, List.filter_map, Function.comp_def] using
      wf.optionsMatch.windows.filter (linked (keepSessions st keep))
  · simpa [pruneState, owners_filter, List.filter_map, Function.comp_def] using
      wf.optionsMatch.panes.filter (fun pair => linked (keepSessions st keep) pair.2)

def prune (st : State) (keep : Nat → Bool) (clients : List Client)
    (live : WellFormed st → ∀ c ∈ clients, ∀ k, c.session = some k →
      ∃ s ∈ keepSessions st keep, s.id = k)
    (last : WellFormed st → ClientsWF st → ∀ c ∈ clients, ∀ k, c.lastSession = some k →
      k ∈ (keepSessions st keep).map Session.id) : Change st :=
  ⟨recount (pruneState st keep clients),
    fun wf => recount_wellFormed (prune_wellFormed wf keep clients (live wf)),
    fun wf cf => recount_clientsWF _ (last wf cf),
    fun s hs => by
      obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hs
      exact ⟨old, (List.mem_filter.mp ho).1, rfl, rfl, rfl, rfl⟩⟩

def clear (st : State) : Change st :=
  prune st (fun _ => false) [] (by simp) (by simp)

theorem eraseClient_sublist (xs : List Client) (i : Nat) : (xs.eraseIdx i).Sublist xs := by
  induction xs generalizing i with
  | nil => simp
  | cons c cs ih =>
    cases i with
    | zero => exact .cons _ (.refl _)
    | succ i => exact .cons_cons _ (ih i)

def eraseClient (st : State) (i : Nat) : Change st :=
  putClients st (st.clients.eraseIdx i)
    (fun wf c hc => wf.clientSessions c ((eraseClient_sublist _ _).mem hc))
    (fun _ wf c hc => wf.lastSessions c ((eraseClient_sublist _ _).mem hc))

end Tmuxspec.Server.Clients
