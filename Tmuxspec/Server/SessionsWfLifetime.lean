import Tmuxspec.Server.SessionsWfRename
import Tmuxspec.Server.SessionsWfSelection

namespace Tmuxspec.Server.Sessions

structure OpenWF (st : State) (orphans : List Nat) : Prop where
  registry : RegistryWF st
  options : OptionsMatch st
  linked : ∀ s ∈ st.sessions, ∀ l ∈ s.links, ∃ w ∈ st.windows, w.id = l.window
  hosted : ∀ w ∈ st.windows, LinkExists st.sessions w.id ∨ w.id ∈ orphans
  clients : ∀ c ∈ st.clients, ∀ id, c.session = some id → ∃ s ∈ st.sessions, s.id = id
  mark : ∀ m, st.marked = some m → MarkValid st.sessions st.windows m

theorem OpenWF.of_wellFormed {st : State} (h : WellFormed st) (orphans : List Nat) :
    OpenWF st orphans :=
  ⟨h.toRegistryWF, h.optionsMatch, h.linkWindows, fun w hw => Or.inl (h.windowLinks w hw),
    h.clientSessions, h.markedPane⟩

theorem OpenWF.close {st : State} (h : OpenWF st []) : WellFormed st :=
  ⟨h.registry, ⟨h.linked, fun w hw => (h.hosted w hw).resolve_right (by simp), h.clients, h.mark⟩,
    h.options⟩

theorem OpenWF.mono {st : State} {a b : List Nat} (h : OpenWF st a)
    (included : ∀ x ∈ a, x ∈ b) : OpenWF st b :=
  { h with hosted := fun w hw => (h.hosted w hw).imp id (included w.id) }

theorem sessionsLinking_empty {st : State} {wid : Nat} :
    (sessionsLinking st wid).isEmpty = true ↔ ¬ LinkExists st.sessions wid := by
  simp [sessionsLinking, LinkExists, List.filter_eq_nil_iff, List.any_eq_true]

theorem map_filter_key (f : α → β) (p : β → Bool) (xs : List α) :
    (xs.filter (fun x => p (f x))).map f = (xs.map f).filter p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p (f x) <;> simp [hp, ih]

theorem free_panes_projection (options : Options.World) (panes : List Pane) :
    (panes.foldl (fun opts p => Options.options_free opts (.pane p.id)) options).panes =
      options.panes.filter (fun p => !(panes.map Pane.id).contains p.id) := by
  induction panes generalizing options with
  | nil => exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    simp only [Options.options_free, List.filter_filter, List.map_cons, List.contains_cons,
      Bool.not_or]
    congr 1
    funext q
    by_cases h : q.id = p.id
    · simp [h]
    · have b : (q.id == p.id) = false := by simpa using h
      have c : (q.id != p.id) = true := by simpa using h
      simp [b, c]

theorem free_panes_other_keys (options : Options.World) (panes : List Pane) :
    let after := panes.foldl (fun opts p => Options.options_free opts (.pane p.id)) options
    after.sessions = options.sessions ∧ after.windows = options.windows := by
  induction panes generalizing options with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih => exact ih (Options.options_free options (.pane p.id))

theorem pane_owner_mem {st : State} {w : Window} (hw : w ∈ st.windows) {pid : Nat}
    (hp : pid ∈ w.panes.map Pane.id) : (pid, w.id) ∈ paneOwners st.windows := by
  obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hp
  exact List.mem_flatMap.mpr ⟨w, hw, List.mem_map_of_mem hm⟩

theorem dropWindow_options {st : State} {wid : Nat} {w : Window} (found : windowById st wid = some w)
    (windowIds : (st.windows.map Window.id).Nodup)
    (paneIds : ((paneOwners st.windows).map Prod.fst).Nodup)
    (trees : OptionsMatch st) : OptionsMatch (dropWindow st wid) := by
  obtain ⟨hw, widEq⟩ := window_lookup found
  subst wid
  let base := Options.options_free st.options (.window w.id)
  have keys := free_panes_other_keys base w.panes
  constructor
  · simp only [dropWindow, found, Option.elim_some]
    change (List.map Prod.fst (w.panes.foldl (fun opts p =>
      Options.options_free opts (.pane p.id)) base).sessions).Perm (st.sessions.map Session.id)
    rw [keys.1]
    exact trees.sessions
  · simp only [dropWindow, found, Option.elim_some]
    change (List.map Prod.fst (w.panes.foldl (fun opts p =>
      Options.options_free opts (.pane p.id)) base).windows).Perm
      ((st.windows.filter (·.id != w.id)).map Window.id)
    rw [keys.2]
    change ((st.options.windows.filter (·.1 != w.id)).map Prod.fst).Perm
      ((st.windows.filter (·.id != w.id)).map Window.id)
    rw [map_filter_key Prod.fst (· != w.id), map_filter_key Window.id (· != w.id)]
    exact trees.windows.filter (· != w.id)
  · simp only [dropWindow, found, Option.elim_some, free_panes_projection, removeWindow]
    let keep := fun p : Nat × Nat => !(w.panes.map Pane.id).contains p.1
    have optionKeys : (base.panes.filter (fun p => !(w.panes.map Pane.id).contains p.id)).map
        (fun p => (p.id, p.window)) = (st.options.panes.map (fun p => (p.id, p.window))).filter keep :=
      map_filter_key (fun p : Options.PaneTree => (p.id, p.window)) keep st.options.panes
    rw [optionKeys]
    refine (trees.panes.filter keep).trans (List.Perm.of_eq ?_)
    have owners : ∀ q ∈ paneOwners st.windows, keep q = (q.2 != w.id) := by
      intro q hq
      have iff : q.1 ∈ w.panes.map Pane.id ↔ q.2 = w.id := by
        constructor
        · intro pane
          have foundOwner := pane_owner_mem hw pane
          exact congrArg Prod.snd (registryId_inj Prod.fst paneIds hq foundOwner rfl)
        · intro owner
          obtain ⟨other, hm, hp⟩ := List.mem_flatMap.mp hq
          obtain ⟨pane, hmem, rfl⟩ := List.mem_map.mp hp
          have eq := registryId_inj Window.id windowIds hm hw owner
          subst other
          exact List.mem_map_of_mem hmem
      by_cases eq : q.2 = w.id
      · have contains : (w.panes.map Pane.id).contains q.1 = true := List.contains_iff_mem.mpr (iff.mpr eq)
        change (!(w.panes.map Pane.id).contains q.1) = (q.2 != w.id)
        rw [contains]
        simp [eq]
      · have contains : (w.panes.map Pane.id).contains q.1 = false := by
          cases hit : (w.panes.map Pane.id).contains q.1
          · rfl
          · exact (eq (iff.mp (List.contains_iff_mem.mp hit))).elim
        have keepId : (q.2 != w.id) = true := by simpa using eq
        change (!(w.panes.map Pane.id).contains q.1) = (q.2 != w.id)
        rw [contains, keepId]
        rfl
    rw [List.filter_congr owners]
    unfold paneOwners
    induction st.windows with
    | nil => rfl
    | cons other rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.filter_cons]
      by_cases eq : other.id = w.id
      · simp [eq, ← map_filter_key, ih]
      · have all : other.panes.filter (fun _ => other.id != w.id) = other.panes :=
          List.filter_eq_self.mpr (fun _ _ => by simpa using eq)
        simp [eq, ← map_filter_key, ih, all]

theorem dropWindow_open {st : State} {wid : Nat} {w : Window} {orphans : List Nat}
    (wf : OpenWF st orphans) (found : windowById st wid = some w)
    (unlinked : ¬ LinkExists st.sessions wid) :
    OpenWF (dropWindow st wid) (orphans.filter (· != wid)) := by
  have keep (w : Window) : w ∈ (dropWindow st wid).windows ↔ w ∈ st.windows ∧ w.id ≠ wid := by
    simp [dropWindow, removeWindow]
  refine ⟨{ removeWindow_registry wf.registry wid with }, dropWindow_options found wf.registry.windowIds wf.registry.paneIds wf.options,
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

theorem releaseWindow_open {st : State} {wid : Nat} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) :
    OpenWF (releaseWindow st wid pin).1
      (if pin = some wid then orphans else orphans.filter (· != wid)) := by
  by_cases pinned : pin = some wid
  · simpa [releaseWindow, pinned] using wf
  · simp only [pinned, ite_false]
    cases linked : (sessionsLinking st wid).isEmpty with
    | false =>
      have hosted : LinkExists st.sessions wid := by
        apply Classical.byContradiction
        intro absent
        have yes := sessionsLinking_empty.mpr absent
        simp [linked] at yes
      rw [show (releaseWindow st wid pin).1 = st by simp [releaseWindow, linked]]
      refine { wf with hosted := ?_ }
      intro w hw
      by_cases eq : w.id = wid
      · exact Or.inl (eq ▸ hosted)
      · exact (wf.hosted w hw).imp id (fun h => by simp [h, eq])
    | true =>
      cases found : windowById st wid with
      | none =>
        rw [show (releaseWindow st wid pin).1 = st by simp [releaseWindow, found]]
        refine { wf with hosted := ?_ }
        intro w hw
        have ne : w.id ≠ wid := find_none_key found w hw
        exact (wf.hosted w hw).imp id (fun h => by simp [h, ne])
      | some w =>
        have openAfter := dropWindow_open wf found (sessionsLinking_empty.mp linked)
        simpa [releaseWindow, pinned, linked, found] using openAfter

theorem releaseWindow_close {st : State} {wid : Nat} (h : OpenWF st [wid]) :
    WellFormed (releaseWindow st wid).1 :=
  OpenWF.close (by simpa using releaseWindow_open (wid := wid) (pin := none) h)

theorem disposition_clear {st : State} {s : Session} (h : dispositionNeeded st s = false) :
    ∀ c ∈ st.clients, c.session ≠ some s.id := by
  intro c hc eq
  have yes : dispositionNeeded st s = true := List.any_eq_true.mpr ⟨c, hc, by simp [eq]⟩
  simp [h] at yes

theorem removeSession_open {st : State} {s : Session} {orphans : List Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions)
    (free : dispositionNeeded st s = false) :
    OpenWF { removeSession st s.id with
      options := Options.options_free st.options (.session s.id)
      marked := st.marked.filter (·.session != s.id) } (s.links.map Winlink.window ++ orphans) := by
  let gone := { removeSession st s.id with
    options := Options.options_free st.options (.session s.id)
    marked := st.marked.filter (·.session != s.id) }
  have keep (a : Session) : a ∈ gone.sessions ↔ a ∈ st.sessions ∧ a.id ≠ s.id := by
    simp [gone, removeSession]
  refine ⟨{ removeSession_registry wf.registry s.id with }, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, wf.options.windows, wf.options.panes⟩
    change ((st.options.sessions.filter (·.1 != s.id)).map Prod.fst).Perm
      (((removeSession st s.id).sessions).map Session.id)
    unfold removeSession
    dsimp only
    rw [map_filter_key Prod.fst (· != s.id), map_filter_key Session.id (· != s.id)]
    exact wf.options.sessions.filter (· != s.id)
  · intro a ha l hl
    exact wf.linked a ((keep a).mp ha).1 l hl
  · intro w hw
    rcases wf.hosted w hw with ⟨a, ha, l, hl, eq⟩ | h
    · by_cases idEq : a.id = s.id
      · have same := registryId_inj Session.id wf.registry.sessionIds ha member idEq
        subst a
        exact Or.inr (List.mem_append_left _ (eq ▸ List.mem_map_of_mem hl))
      · exact Or.inl ⟨a, (keep a).mpr ⟨ha, idEq⟩, l, hl, eq⟩
    · exact Or.inr (List.mem_append_right _ h)
  · intro c hc sid eq
    obtain ⟨a, ha, idEq⟩ := wf.clients c hc sid eq
    exact ⟨a, (keep a).mpr ⟨ha, fun bad => disposition_clear free c hc
      (eq.trans (congrArg some (idEq.symm.trans bad)))⟩, idEq⟩
  · intro m hm
    obtain ⟨oldMark, distinct⟩ := Option.filter_eq_some_iff.mp hm
    obtain ⟨a, ha, l, hl, w, hw, sid, index, wid, pane⟩ := wf.mark m oldMark
    have ne : a.id ≠ s.id := by simpa [sid] using distinct
    exact ⟨a, (keep a).mpr ⟨ha, ne⟩, l, hl, w, hw, sid, index, wid, pane⟩

theorem destruction_tail {pre rest : List Winlink} {l : Winlink}
    (nd : ((pre ++ l :: rest).map Winlink.index).Nodup) :
    ((pre ++ l :: rest).dropWhile (·.index != l.index)).drop 1 = rest := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    have h := List.nodup_cons.mp nd
    have ne : a.index ≠ l.index := by
      intro eq
      apply h.1
      rw [eq]
      exact List.mem_map_of_mem (by simp)
    simpa [ne] using ih h.2

theorem destruction_fold_open (all rest pre : List Winlink) (pin : Option Nat)
    (prefixEq : all = pre ++ rest) (unique : (all.map Winlink.index).Nodup)
    (acc : State × List String) (orphans : List Nat)
    (wf : OpenWF acc.1 (rest.map Winlink.window ++ orphans ++ pin.toList)) :
    OpenWF (rest.foldl (fun (state, events) link =>
      let linkedLater := (all.dropWhile (·.index != link.index)).drop 1
      let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
      let (state, close) := releaseWindow state link.window linkPin
      (state, events ++ ["window-unlinked"] ++ close)) acc).1 (orphans ++ pin.toList) := by
  induction rest generalizing pre acc with
  | nil => simpa using wf
  | cons l rest ih =>
    have restEq : ((all.dropWhile (·.index != l.index)).drop 1) = rest := by
      rw [prefixEq]
      apply destruction_tail
      rw [← prefixEq]
      exact unique
    simp only [List.foldl_cons, restEq]
    refine ih (pre ++ [l]) (by simp [prefixEq, List.append_assoc]) _ ?_
    apply (releaseWindow_open wf).mono
    intro wid hm
    by_cases duplicate : rest.any (·.window == l.window) = true
    · have inside : l.window ∈ rest.map Winlink.window := by
        obtain ⟨a, ha, eq⟩ := List.any_eq_true.mp duplicate
        exact List.mem_map.mpr ⟨a, ha, beq_iff_eq.mp eq⟩
      simp only [duplicate, ite_true, List.map_cons, List.cons_append, List.mem_cons] at hm
      rcases hm with rfl | keep
      · exact List.mem_append_left _ (List.mem_append_left _ inside)
      · exact keep
    · rw [ite_eq_right duplicate] at hm
      by_cases saved : pin = some l.window
      · simp only [saved, ite_true, List.map_cons, List.cons_append, List.mem_cons] at hm
        rcases hm with rfl | keep
        · simp [saved]
        · simpa only [saved] using keep
      · rw [ite_eq_right saved] at hm
        have keep := List.mem_filter.mp hm
        have ne : wid ≠ l.window := by simpa using keep.2
        have base : wid = l.window ∨ wid ∈ rest.map Winlink.window ++ orphans ++ pin.toList := by
          simpa only [List.map_cons, List.cons_append, List.mem_cons] using keep.1
        exact base.resolve_left ne

theorem destroySession_open {st : State} {s : Session} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions)
    (free : dispositionNeeded st s = false) :
    OpenWF (destroySession st s pin).1 (orphans ++ pin.toList) := by
  let links := sessionLinkOrder s
  have perm : links.Perm s.links := sessionLinkOrder_perm _
  have nd : (links.map Winlink.index).Nodup :=
    (perm.map Winlink.index).symm.nodup (by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact (wf.registry.sessionsValid s member).linkOrder.imp Nat.ne_of_lt)
  unfold destroySession
  refine destruction_fold_open links links [] pin rfl nd _ _ ?_
  apply (removeSession_open wf member free).mono
  intro wid hm
  rcases List.mem_append.mp hm with hl | ho
  · exact List.mem_append_left _ (List.mem_append_left _ ((perm.map Winlink.window).mem_iff.mpr hl))
  · exact List.mem_append_left _ (List.mem_append_right _ ho)

end Tmuxspec.Server.Sessions
