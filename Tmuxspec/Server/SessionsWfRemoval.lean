import Tmuxspec.Server.SessionsWfLifetime

namespace Tmuxspec.Server.Sessions

theorem replaceSession_open_registry {st : State} {s t : Session} {orphans : List Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions)
    (sid : t.id = s.id) (name : t.name = s.name) (valid : t.Valid) :
    RegistryWF (replaceSession st t) :=
  replaceSession_registry wf.registry (fun a ha aid => by
    have eq := registryId_inj Session.id wf.registry.sessionIds ha member (aid.trans sid)
    simp [eq, name]) valid

theorem replaceSession_options {st : State} {s : Session} (options : OptionsMatch st) :
    OptionsMatch (replaceSession st s) := by
  refine ⟨?_, options.windows, options.panes⟩
  rw [show (replaceSession st s).sessions.map Session.id = st.sessions.map Session.id from
    map_replace_key Session.id Session.id s st.sessions (fun _ _ eq => eq)]
  exact options.sessions

theorem replaceSession_member {st : State} {s t : Session}
    (member : s ∈ st.sessions) (sid : t.id = s.id) : t ∈ (replaceSession st t).sessions := by
  have mapped := List.mem_map_of_mem
    (f := fun a : Session => if a.id == t.id then t else a) member
  simpa [replaceSession, sid] using mapped

theorem replaceSession_member_other {st : State} {s t : Session}
    (member : s ∈ st.sessions) (distinct : s.id ≠ t.id) : s ∈ (replaceSession st t).sessions := by
  have mapped := List.mem_map_of_mem
    (f := fun a : Session => if a.id == t.id then t else a) member
  simpa [replaceSession, distinct] using mapped

theorem replaceSession_member_cases {st : State} {s t : Session}
    (mem : s ∈ (replaceSession st t).sessions) :
    s = t ∨ (s ∈ st.sessions ∧ s.id ≠ t.id) := by
  obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
  split at eq
  · exact Or.inl eq.symm
  next different =>
    subst s
    exact Or.inr ⟨ha, by simpa using different⟩

theorem eraseLink_valid {s : Session} {i : Nat} (valid : s.Valid) (current : s.current ≠ i) :
    (eraseLink s i).Valid := by
  refine ⟨valid.linkOrder.sublist List.filter_sublist, ?_, ?_⟩
  · obtain ⟨l, hl, eq⟩ := valid.currentLink
    exact ⟨l, by simp [eraseLink, hl, eq, current], eq⟩
  · refine ⟨valid.lastWindows.1.filter _, ?_⟩
    intro idx hi
    have hm : idx ∈ s.lastWindows ∧ idx ≠ i := by simpa [eraseLink, eraseHistory] using hi
    obtain ⟨l, hl, eq⟩ := valid.lastWindows.2 idx hm.1
    exact ⟨l, by simp [eraseLink, hl, eq, hm.2], eq⟩

theorem current_found {s : Session} (valid : s.Valid) : 1 ≤ s.links.length := by
  obtain ⟨l, hl, _⟩ := valid.currentLink
  exact List.length_pos_of_mem hl

theorem eraseLink_open {st : State} {s : Session} {l : Winlink} {orphans : List Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions) (hl : l ∈ s.links)
    (notCurrent : s.current ≠ l.index) :
    OpenWF (clearLinkMark (replaceSession st (eraseLink s l.index)) s.id l.index)
      (l.window :: orphans) := by
  let t := eraseLink s l.index
  have valid := wf.registry.sessionsValid s member
  have nd : (s.links.map Winlink.index).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact valid.linkOrder.imp Nat.ne_of_lt
  have tMem : t ∈ (replaceSession st t).sessions := replaceSession_member member rfl
  have survive (a : Session) (ha : a ∈ st.sessions) (b : Winlink) (hb : b ∈ a.links)
      (safe : a.id ≠ s.id ∨ b.index ≠ l.index) :
      ∃ a' ∈ (replaceSession st t).sessions, b ∈ a'.links ∧ a'.id = a.id := by
    by_cases eq : a.id = s.id
    · have eqSession := registryId_inj Session.id wf.registry.sessionIds ha member eq
      subst a
      exact ⟨t, tMem, by simp [t, eraseLink, hb, safe.resolve_left (by simp)], rfl⟩
    · exact ⟨a, replaceSession_member_other ha eq, hb, rfl⟩
  refine ⟨{ replaceSession_open_registry (t := t) wf member rfl rfl (eraseLink_valid valid notCurrent) with },
    { replaceSession_options wf.options with }, ?_, ?_, ?_, ?_⟩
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

theorem dropLink_open {st : State} {s : Session} {l : Winlink} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions) (hl : l ∈ s.links)
    (notCurrent : s.current ≠ l.index) :
    OpenWF (dropLink st s l pin).1 (orphans ++ pin.toList) := by
  apply (releaseWindow_open (pin := pin) (wid := l.window)
    (eraseLink_open wf member hl notCurrent)).mono
  intro wid hm
  by_cases pinned : pin = some l.window
  · simp [pinned] at hm
    rcases hm with rfl | keep <;> simp [*]
  · rw [ite_eq_right pinned] at hm
    have keep := List.mem_filter.mp hm
    have ne : wid ≠ l.window := by simpa using keep.2
    exact List.mem_append_left _ ((List.mem_cons.mp keep.1).resolve_left ne)

theorem select_open {st : State} {s : Session} {idx : Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions)
    (destination : ∃ l ∈ s.links, l.index = idx) :
    OpenWF (select st s idx).1 orphans := by
  by_cases current : idx = s.current
  · simpa [select, current] using wf
  · let t := selectIndex s idx (some (st.nextWindow, st.clock + 1))
    have id : t.id = s.id := by simp [t, selectIndex, current]
    have name : t.name = s.name := by simp [t, selectIndex, current]
    have links : t.links = s.links := by simp [t, selectIndex, current]
    have ht : t ∈ (replaceSession st t).sessions := replaceSession_member member id
    have keep (a : Session) (ha : a ∈ st.sessions) :
        ∃ b ∈ (replaceSession st t).sessions, b.id = a.id ∧ b.links = a.links := by
      by_cases h : a.id = t.id
      · have eq := registryId_inj Session.id wf.registry.sessionIds ha member (h.trans id)
        subst a
        exact ⟨t, ht, id, links⟩
      · exact ⟨a, replaceSession_member_other ha h, rfl, rfl⟩
    simp only [select, beq_iff_eq, current, ite_false]
    refine ⟨{ replaceSession_open_registry wf member id name
      (selectIndex_valid (stamp := some (st.nextWindow, st.clock + 1))
        (wf.registry.sessionsValid s member) destination) with },
      { replaceSession_options wf.options with }, ?_, ?_, ?_, ?_⟩
    · intro a ha l hl
      rcases replaceSession_member_cases ha with eq | ⟨hm, _⟩
      · subst a
        exact wf.linked s member l (links ▸ hl)
      · exact wf.linked a hm l hl
    · intro w hw
      rcases wf.hosted w hw with ⟨a, ha, l, hl, eq⟩ | orphan
      · obtain ⟨b, hb, _, view⟩ := keep a ha
        exact Or.inl ⟨b, hb, l, view ▸ hl, eq⟩
      · exact Or.inr orphan
    · intro c hc sid eq
      obtain ⟨a, ha, h⟩ := wf.clients c hc sid eq
      obtain ⟨b, hb, bid, _⟩ := keep a ha
      exact ⟨b, hb, bid.trans h⟩
    · intro m hm
      obtain ⟨a, ha, l, hl, w, hw, aid, hi, wid, pane⟩ := wf.mark m hm
      obtain ⟨b, hb, bid, view⟩ := keep a ha
      exact ⟨b, hb, l, view ▸ hl, w, hw, bid.trans aid, hi, wid, pane⟩

theorem nextIndex_previous_diff {s : Session} (h : 1 < s.links.length)
    (ordered : s.links.Pairwise (fun a b => a.index < b.index))
    (_current : ∃ l ∈ s.links, l.index = s.current) :
    ∃ i, nextIndex s true = some i ∧ i ≠ s.current := by
  unfold nextIndex
  simp only [ite_true, Bool.false_eq_true, ite_false]
  cases found : s.links.reverse.find? (fun l => decide (l.index < s.current)) with
  | some l =>
    exact ⟨l.index, rfl, Nat.ne_of_lt (of_decide_eq_true (List.find?_some (p := fun l => decide (l.index < s.current)) (a := l) found))⟩
  | none =>
    cases head : s.links.reverse.head? with
    | none =>
      have empty : s.links.reverse = [] := List.head?_eq_none_iff.mp head
      have len := congrArg List.length empty
      simp only [List.length_reverse, List.length_nil] at len
      omega
    | some l =>
      refine ⟨l.index, rfl, ?_⟩
      intro eq
      have revOrder : s.links.reverse.Pairwise (fun a b => b.index < a.index) :=
        (List.pairwise_reverse.mpr ordered)
      obtain ⟨tail, tails⟩ := List.head?_eq_some_iff.mp head
      have lower : ∀ a ∈ tail, a.index < s.current := by
        intro a ha
        rw [← eq]
        rw [tails] at revOrder
        exact (List.pairwise_cons.mp revOrder).1 a ha
      have longer : (l :: tail).length = s.links.length := by rw [← tails, List.length_reverse]
      cases tail with
      | nil => simp at longer; omega
      | cons a rest =>
        have pred := lower a (by simp)
        have absent := List.find?_eq_none.mp found a (by simp [tails])
        simp [pred] at absent

theorem detach_open {st : State} {s : Session} {l : Winlink} {pin : Option Nat} {orphans : List Nat}
    (wf : OpenWF st orphans) (member : s ∈ st.sessions) (hl : l ∈ s.links)
    (free : s.links.length = 1 → dispositionNeeded st s = false) :
    OpenWF (detach st s l pin).1 (orphans ++ pin.toList) := by
  unfold detach
  by_cases only : s.links.length = 1
  · simpa [only] using destroySession_open (pin := pin) wf member (free only)
  · simp only [beq_iff_eq, only, ite_false]
    by_cases current : s.current = l.index
    · simp only [current, ite_true]
      let fall := ((lastIndex s).orElse fun () => nextIndex s true).filter (· != l.index)
      have valid := wf.registry.sessionsValid s member
      have choice : ∃ idx, fall = some idx := by
        cases last : lastIndex s with
        | some idx =>
          have neq : idx ≠ l.index := by
            obtain ⟨_, hp⟩ := Option.filter_eq_some_iff.mp last
            simpa [current] using hp
          exact ⟨idx, by simp [fall, last, neq]⟩
        | none =>
          have longer : 1 < s.links.length := by have := current_found valid; omega
          obtain ⟨idx, eq, ne⟩ := nextIndex_previous_diff longer valid.linkOrder valid.currentLink
          exact ⟨idx, by simp [fall, last, eq, current] at ne ⊢; exact ne⟩
      obtain ⟨idx, chosen⟩ := choice
      have which := (Option.filter_eq_some_iff.mp chosen)
      have diff : idx ≠ l.index := by simpa using which.2
      have located : ∃ a ∈ s.links, a.index = idx := by
        have eq := which.1
        cases last : lastIndex s with
        | none => exact nextIndex_link (by simpa [last] using eq)
        | some a =>
          have eqIdx : a = idx := by simpa [last] using eq
          subst a
          exact lastIndex_link valid last
      have selectWF := select_open wf member located
      have ne : idx ≠ s.current := current ▸ diff
      let updated := selectIndex s idx (some (st.nextWindow, st.clock + 1))
      have ps : updated ∈ (select st s idx).1.sessions := by
        have id : updated.id = s.id := by simp [updated, selectIndex, ne]
        simpa [select, ne, tick, updated] using replaceSession_member (t := updated) member id
      have sameLinks : updated.links = s.links := by simp [updated, selectIndex, ne]
      have newCurrent : updated.current = idx := by simp [updated, selectIndex, ne]
      have drop := dropLink_open (pin := pin) selectWF ps (sameLinks ▸ hl) (newCurrent ▸ diff)
      rw [show ((lastIndex s).orElse fun () => nextIndex s true).filter (· != l.index) =
        some idx from chosen]
      simpa [select, ne, updated] using drop
    · have drop := dropLink_open (pin := pin) wf member hl current
      simpa [current] using drop

theorem releaseWindow_sessions (st : State) (wid : Nat) (pin : Option Nat) :
    (releaseWindow st wid pin).1.sessions = st.sessions := by
  unfold releaseWindow
  split <;> rfl

theorem destroySession_sessions (st : State) (s : Session) (pin : Option Nat) :
    (destroySession st s pin).1.sessions = (removeSession st s.id).sessions := by
  unfold destroySession
  let links := sessionLinkOrder s
  have keeps (rest : List Winlink) (acc : State × List String) :
      (rest.foldl (fun (state, events) link =>
        let linkedLater := (links.dropWhile (·.index != link.index)).drop 1
        let linkPin := if linkedLater.any (·.window == link.window) then some link.window else pin
        let (state, close) := releaseWindow state link.window linkPin
        (state, events ++ ["window-unlinked"] ++ close)) acc).1.sessions = acc.1.sessions := by
    induction rest generalizing acc with
    | nil => rfl
    | cons l rest ih =>
      rw [List.foldl_cons, ih]
      exact releaseWindow_sessions _ _ _
  exact keeps links _

def DeferredOutside (e : Step) : Prop :=
  ∃ state reason, e = outside state reason

theorem atomicDeferred_preserved {st : State} {cmd : Parse.Cmd} {e : Step}
    (wf : WellFormed st) (err : DeferredOutside e) :
    Preserved st cmd (atomicOutside st e) := by
  obtain ⟨state, reason, rfl⟩ := err
  exact ⟨wf, rfl⟩

theorem finish_atomic {x : CommandM Step} {st : State} {cmd : Parse.Cmd}
    (wf : WellFormed st)
    (h : Outcomes x (fun s => s.status = .ok ∧ WellFormed s.state)
      (fun e => OrdinaryFailure st e ∨ DeferredOutside e)) :
    Preserved st cmd (atomicOutside st (finish x)) := by
  cases x with
  | ok s =>
    have hs : s.status = .ok ∧ WellFormed s.state := h
    simpa [finish, atomicOutside, hs.1] using ok_preserved st cmd hs.2 hs.1
  | error e =>
    rcases h with ordinary | later
    · rcases ordinary with ⟨msg, events, rfl⟩ | ⟨reason, rfl⟩
      · exact ordinary_preserved wf (Or.inl ⟨_, _, rfl⟩)
      · exact ⟨wf, rfl⟩
    · exact atomicDeferred_preserved wf later

theorem matchesFilter_deferred (g : Given) (st : State) (inv : Invocation)
    (target : Find.FindState) (text : Option Bytes) :
    Outcomes (matchesFilter g st inv target text) (fun _ => True) DeferredOutside := by
  cases text with
  | none => trivial
  | some f =>
    cases eq : g.expand st inv target f with
    | some text => simp [matchesFilter, expand, eq, Outcomes, Except.map]
    | none =>
      simp only [matchesFilter, expand, eq, Except.map, Outcomes]
      exact ⟨_, _, rfl⟩

theorem killSession_fold_wf (g : Given) (cmd : Parse.Cmd) (candidates : List Session)
    (acc : State × List String) (nd : (candidates.map Session.id).Nodup)
    (wf : WellFormed acc.1) (member : ∀ s ∈ candidates, s ∈ acc.1.sessions) :
    Outcomes (candidates.foldlM (fun (state, events) candidate => do
      let matching ← matchesFilter g state {} (sessionScope candidate) (flag cmd 'f')
      if !matching then return (state, events)
      if dispositionNeeded state candidate then
        throw (outside state "kill-session client disposition")
      if candidate.group.isSome then throw (outside state "kill-session session group")
      let (state, emitted) := destroySession state candidate
      return (state, events ++ emitted)) acc) (fun a => WellFormed a.1) DeferredOutside := by
  induction candidates generalizing acc with
  | nil => exact wf
  | cons s rest ih =>
    rw [List.foldlM_cons]
    have nd' := List.nodup_cons.mp nd
    refine Outcomes.bind (P := fun a => WellFormed a.1 ∧ ∀ s ∈ rest, s ∈ a.1.sessions) ?_ ?_
    · rcases acc with ⟨state, events⟩
      dsimp only
      refine (matchesFilter_deferred ..).bind fun matching _ => ?_
      split
      · exact ⟨wf, fun a ha => member a (List.mem_cons_of_mem _ ha)⟩
      · split
        next => exact ⟨_, _, rfl⟩
        next free =>
          split
          · exact ⟨_, _, rfl⟩
          · have present := member s (by simp)
            have old := destroySession_open (pin := none) (OpenWF.of_wellFormed wf []) present
              (by simpa using free)
            refine ⟨old.close, ?_⟩
            intro a ha
            have different : a.id ≠ s.id := fun eq =>
              nd'.1 (eq ▸ List.mem_map_of_mem (f := Session.id) ha)
            simp [destroySession_sessions, removeSession, member a (List.mem_cons_of_mem _ ha), different]
    · intro a ha
      exact ih a nd'.2 ha.1 ha.2

theorem killSession_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (killSession g st inv cmd) := by
  unfold killSession
  apply finish_atomic wf
  refine ((resolve_outcomes ..).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun t _ => ?_
  by_cases badFilter : (has cmd 'f' && (!has cmd 'a' || has cmd 'C')) = true
  · simp only [badFilter, ite_true]
    exact Or.inl (Or.inl ⟨_, _, rfl⟩)
  · simp only [badFilter]
    refine ((resolvedSession_outcomes st t).mono (fun _ h => h) (fun _ h => Or.inl h)).bind fun s mem => ?_
    by_cases clearHistory : has cmd 'C' = true
    · simp only [clearHistory, ite_true]
      exact ⟨rfl, wf⟩
    · simp only [clearHistory]
      by_cases grouped : (has cmd 'g' && !has cmd 'a' && s.group.isSome) = true
      · simp only [grouped, ite_true]
        exact Or.inr ⟨_, _, rfl⟩
      · simp only [grouped]
        let candidates := if has cmd 'a' then st.sessions.filter (·.id != s.id) else [s]
        have nd : (candidates.map Session.id).Nodup := by
          dsimp only [candidates]
          split
          · exact (List.filter_sublist.map _).nodup wf.sessionIds
          · simp
        have members : ∀ a ∈ candidates, a ∈ st.sessions := by
          intro a ha
          dsimp only [candidates] at ha
          split at ha
          · exact (List.mem_filter.mp ha).1
          · simpa using (show a = s from List.mem_singleton.mp ha) ▸ mem
        refine ((killSession_fold_wf g cmd candidates (st, []) nd wf members).mono
          (fun _ h => h) (fun _ h => Or.inr h)).bind fun a ha => ?_
        exact ⟨rfl, ha⟩

theorem unlinkWindow_preserved (g : Given) (st : State) (inv : Invocation) (cmd : Parse.Cmd)
    (wf : WellFormed st) : Preserved st cmd (unlinkWindow g st inv cmd) := by
  unfold unlinkWindow
  apply recalculateSizes_preserved
  unfold unlinkWindowRaw
  apply finish_preserved wf
  refine (resolve_outcomes ..).bind fun t _ => ?_
  refine (resolvedSession_outcomes st t).bind fun s mem => ?_
  refine (resolvedLink_outcomes st s t).bind fun l hl => ?_
  by_cases grouped : s.group.isSome = true
  · simp only [grouped, ite_true]
    exact Or.inr ⟨_, rfl⟩
  · simp only [grouped]
    by_cases only : (!has cmd 'k' && linkCount st l.window == 1) = true
    · simp only [only, ite_true]
      exact Or.inl ⟨_, _, rfl⟩
    · simp only [only]
      by_cases clients : (s.links.length == 1 && dispositionNeeded st s) = true
      · simp only [clients, ite_true]
        exact Or.inr ⟨_, rfl⟩
      · simp only [clients]
        have free (n : s.links.length = 1) : dispositionNeeded st s = false := by
          simpa [n] using clients
        have safe := detach_open (pin := none) (OpenWF.of_wellFormed wf []) mem hl free
        exact ok_preserved st cmd safe.close rfl

end Tmuxspec.Server.Sessions
