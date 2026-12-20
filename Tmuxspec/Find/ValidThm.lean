import Tmuxspec.Find.Target
import Tmuxspec.Find.GeometryThm

namespace Tmuxspec.Find

open Resolution

def GivenSound (g : Given) (srv : Server) : Prop :=
  (∀ w ∈ srv.windows, ∀ text id, g.position w text = some id →
    id ∈ w.panes.map Pane.id) ∧
  (∀ w ∈ srv.windows, ∀ source dir id, g.neighbor w source dir = some id →
    id ∈ w.panes.map Pane.id)

theorem geometry_given_sound (fnmatch : Bytes → Bytes → Bool) (srv : Server) :
    GivenSound ⟨fnmatch, position, neighbor⟩ srv :=
  ⟨fun _ _ _ _ h => position_mem h, fun _ _ _ _ _ h => neighbor_mem h⟩

private theorem find_key_of_mem {key : α → Nat} {xs : List α} {a : α}
    (unique : (xs.map key).Nodup) (mem : a ∈ xs) :
    xs.find? (fun b => key b == key a) = some a := by
  induction xs with
  | nil => simp at mem
  | cons b xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have ne : key b ≠ key a :=
        fun eq => fresh (eq ▸ List.mem_map_of_mem mem)
      simp [ne, ih tail mem]

private theorem session_lookup (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    sessionById srv s.id = some s :=
  find_key_of_mem wf.sessionIds mem

private theorem window_lookup (wf : WellFormed srv) (mem : w ∈ srv.windows) :
    windowById srv w.id = some w :=
  find_key_of_mem wf.windowIds mem

private theorem link_lookup (wf : WellFormed srv) (sm : s ∈ srv.sessions)
    (lm : l ∈ s.links) : linkAt s l.index = some l := by
  apply find_key_of_mem _ lm
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (wf.linkOrder s sm).imp (fun h => Nat.ne_of_lt h)

private theorem session_id {id : Nat} (h : sessionById srv id = some s) : s.id = id := by
  simpa using List.find?_some h

private theorem window_id {id : Nat} (h : windowById srv id = some w) : w.id = id := by
  simpa using List.find?_some h

private theorem link_index (h : linkAt s i = some l) : l.index = i := by
  simpa using List.find?_some h

private theorem current_link_mem (h : currentLink s = some l) : l ∈ s.links := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_of_find?_eq_some found

private theorem current_link_exists (wf : WellFormed srv) (sm : s ∈ srv.sessions) :
    ∃ l, currentLink s = some l := by
  obtain ⟨l, lm, h⟩ := wf.currentLinks s sm
  exact ⟨l, by simp [currentLink, h, link_lookup wf sm lm]⟩

private theorem window_of_link (wf : WellFormed srv) (sm : s ∈ srv.sessions)
    (lm : l ∈ s.links) : ∃ w, windowById srv l.window = some w := by
  obtain ⟨w, wm, id⟩ := wf.linkWindows s sm l lm
  exact ⟨w, id ▸ window_lookup wf wm⟩

private theorem pane_text_mem (h : paneByIdText srv text = some (w, p)) :
    w ∈ srv.windows ∧ p ∈ w.panes := by
  obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨owner, wm, pair⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨pane, pm, pair⟩ := List.mem_map.mp pair
  cases pair
  exact ⟨wm, pm⟩

private theorem active_member (wf : WellFormed srv) (hw : windowById srv wid = some w) :
    ∃ pid, w.active = some pid ∧ pid ∈ w.panes.map Pane.id := by
  obtain ⟨p, pm, act⟩ := wf.activePanes w (List.mem_of_find?_eq_some hw)
  exact ⟨p.id, act, List.mem_map_of_mem pm⟩

private theorem cycle_mem (h : cycle xs start delta = some a) : a ∈ xs := by
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_of_getElem? h

private theorem scan_one_mem {test : α → Bool} {items : List α} {a : α}
    (h : scanMatches test items = .one a) : a ∈ items := by
  unfold scanMatches at h
  split at h
  · contradiction
  next first rest eq =>
    have he : first = a := by split at h <;> simp_all
    subst a
    apply (List.dropWhile_sublist (l := items) (fun item => !test item)).subset
    rw [eq]
    simp

private theorem best_session_mem (h : bestSession srv flags test = some s) :
    s ∈ srv.sessions := by
  unfold bestSession at h
  generalize hs : srv.sessions = sessions at h ⊢
  clear hs
  suffices ∀ (items : List Session) (best : Option Session),
      items.foldl (fun best candidate =>
        if test candidate && sessionValid srv candidate &&
          best.all (fun b => sessionBetter flags candidate b)
        then some candidate else best) best = some s →
      s ∈ items ∨ best = some s by
    simpa using this sessions none h
  intro items
  induction items with
  | nil => simp
  | cons a rest ih =>
    intro best h
    rw [List.foldl_cons] at h
    rcases ih _ h with mem | picked
    · exact Or.inl (List.mem_cons_of_mem _ mem)
    · split at picked
      · cases picked
        exact Or.inl (by simp)
      · exact Or.inr picked

private theorem best_link_mem (h : bestLinkTo s wid = some l) :
    l ∈ s.links ∧ l.window = wid := by
  have first (h : firstLinkTo s wid = some l) : l ∈ s.links ∧ l.window = wid :=
    ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  unfold bestLinkTo at h
  split at h
  next cur hc =>
    split at h
    next hw =>
      cases h
      exact ⟨current_link_mem hc, by simpa using hw⟩
    next => exact first h
  next => exact first h

private def Linked (srv : Server) (st : FindState) : Prop :=
  ∃ s ∈ srv.sessions, ∃ l ∈ s.links,
    st.session = some s.id ∧ st.link = some ⟨s.id, l.index⟩ ∧ st.window = some l.window

def DestinationState (srv : Server) (st : FindState) : Prop :=
  ∃ s ∈ srv.sessions, ∃ l, currentLink s = some l ∧
    st.session = some s.id ∧ st.window = some l.window ∧ st.link = none ∧
    linkAt s st.index.toNat = none

private def WindowChoice (srv : Server) (flags : Flags) (st : FindState) : Prop :=
  Linked srv st ∨ (flags.windowIndex = true ∧ DestinationState srv st)

private theorem valid_refs (h : validState srv st = true) :
    ∃ s l w pid, sessionById srv s.id = some s ∧ linkAt s l.index = some l ∧
      windowById srv l.window = some w ∧ pid ∈ w.panes.map Pane.id ∧
      st.session = some s.id ∧ st.link = some ⟨s.id, l.index⟩ ∧
      st.window = some l.window ∧ st.pane = some pid := by
  unfold validState at h
  split at h
  next sid ref wid pid hs hr hw hp =>
    simp only [Bool.and_eq_true_iff, and_assoc] at h
    obtain ⟨rs, hl, hpane⟩ := h
    have hsid : ref.session = sid := by simpa using rs
    cases hsl : sessionById srv sid with
    | none => simp [hsl, Option.any] at hl
    | some s =>
      cases hll : linkAt s ref.index with
      | none => simp [hsl, hll, Option.any] at hl
      | some l =>
        cases hwl : windowById srv wid with
        | none => simp [hwl, Option.any] at hpane
        | some w =>
          have eq : l.window = wid := by simpa [hsl, hll, Option.any] using hl
          have hm : windowHasPane w pid = true := by simpa [hwl, Option.any] using hpane
          have idx := link_index hll
          have sidEq := session_id hsl
          have refEq : ref = ⟨s.id, l.index⟩ := by cases ref; simp_all
          refine ⟨s, l, w, pid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp⟩
          · simpa [sidEq] using hsl
          · simpa [idx] using hll
          · simpa [eq] using hwl
          · simpa [windowHasPane, List.any_eq_true] using hm
          · simpa [sidEq] using hs
          · simpa [refEq] using hr
          · simpa [eq] using hw
  next => contradiction

private theorem valid_linked (h : validState srv st = true) : Linked srv st := by
  obtain ⟨s, l, _, _, hs, hl, _, _, hsid, href, hw, _⟩ := valid_refs h
  exact ⟨s, List.mem_of_find?_eq_some hs, l, List.mem_of_find?_eq_some hl, hsid, href, hw⟩

private theorem linked_pane_valid (wf : WellFormed srv) (linked : Linked srv st)
    (hw : st.window = some wid) (lookup : windowById srv wid = some w)
    (member : pid ∈ w.panes.map Pane.id) :
    validState srv { st with pane := some pid } = true := by
  obtain ⟨s, sm, l, lm, hs, hl, hw'⟩ := linked
  have eq : l.window = wid := Option.some.inj (hw'.symm.trans hw)
  have hasPane : windowHasPane w pid = true := by
    simpa [windowHasPane, List.any_eq_true] using member
  simp [validState, hs, hl, hw', session_lookup wf sm, link_lookup wf sm lm,
    eq, lookup, hasPane]

private theorem active_valid (wf : WellFormed srv) (h : Linked srv st) :
    validState srv (useActivePane srv st) = true := by
  obtain ⟨s, sm, l, lm, hs, hl, hw⟩ := h
  obtain ⟨w, lookup⟩ := window_of_link wf sm lm
  obtain ⟨pid, ha, hm⟩ := active_member wf lookup
  simpa [useActivePane, hw, lookup, ha] using linked_pane_valid wf ⟨s, sm, l, lm, hs, hl, hw⟩ hw lookup hm

private theorem selected_valid (wf : WellFormed srv)
    (h : selectCurrent srv ctx flags = some st) : validState srv st = true := by
  unfold selectCurrent at h
  split at h
  next hm =>
    cases h
    cases hb : flags.defaultMarked <;> simp [hb, checkMarked] at hm
    exact hm
  next =>
    split at h
    next hc =>
      cases h
      exact hc
    next => exact fromClient_valid srv wf ctx.client flags st h

private theorem fromSession_exists (wf : WellFormed srv) (sm : s ∈ srv.sessions) :
    ∃ st, fromSession srv s.id = some st ∧ validState srv st = true := by
  obtain ⟨l, hl⟩ := current_link_exists wf sm
  have lm := current_link_mem hl
  obtain ⟨w, hw⟩ := window_of_link wf sm lm
  let st := fromWinlinkPane s l none
  have hs : Linked srv st := ⟨s, sm, l, lm, rfl, rfl, rfl⟩
  refine ⟨useActivePane srv { st with index := -1 }, ?_, active_valid wf ?_⟩
  · cases hc : s.current with
    | none => simp [currentLink, hc] at hl
    | some i =>
      have found : linkAt s i = some l := by simpa [currentLink, hc] using hl
      have hi := link_index found
      simp [fromSession, stateFromCurrent, session_lookup wf sm, hc, found, st,
        fromWinlinkPane, useActivePane, hw, hi]
  · exact hs


private theorem session_trial {ev : Eval} (h : getSession ev st text = .ok result) :
    ∃ s ∈ ev.srv.sessions, result = setSession st (some s) := by
  have byId {s : Session} {sid : Nat}
      (found : sessionById ev.srv sid = some s) : s ∈ ev.srv.sessions :=
    List.mem_of_find?_eq_some found
  unfold getSession at h
  dsimp only at h
  split at h
  · simp only [accept] at h
    generalize he : sessionByIdText ev.srv text = found at h
    cases found with
    | none => contradiction
    | some s =>
      obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.mp he
      exact ⟨s, byId found, (Except.ok.inj h).symm⟩
  · split at h
    next s found =>
      have sm : s ∈ ev.srv.sessions := by
        cases hn : sessionByName ev.srv text with
        | some named =>
          rw [hn] at found
          cases found
          exact List.mem_of_find?_eq_some hn
        | none =>
          rw [hn] at found
          obtain ⟨c, _, hc⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨_, _, hs⟩ := Option.bind_eq_some_iff.mp hc
          exact byId hs
      exact ⟨s, sm, (Except.ok.inj h).symm⟩
    next =>
      split at h
      · contradiction
      · split at h
        · exact ⟨_, scan_one_mem (by assumption), (Except.ok.inj h).symm⟩
        · contradiction
        · split at h
          · exact ⟨_, scan_one_mem (by assumption), (Except.ok.inj h).symm⟩
          · contradiction

private theorem useCurrentLink_linked (sm : s ∈ srv.sessions) (hs : st.session = some s.id)
    (hl : currentLink s = some l) : Linked srv (useCurrentLink st s) :=
  ⟨s, sm, l, current_link_mem hl, hs, by simp [useCurrentLink, setLink, hl],
    by simp [useCurrentLink, hl]⟩

private theorem selectLink_linked (sm : s ∈ srv.sessions) (hs : st.session = some s.id)
    (lm : l ∈ s.links) : Linked srv (selectLink st s l) :=
  ⟨s, sm, l, lm, hs, rfl, rfl⟩

private theorem bestLink_selected (sm : s ∈ srv.sessions) (hs : st.session = some s.id)
    (h : bestLink st s wid = .ok result) :
    Linked srv result ∧ result.window = some wid ∧ result.pane = st.pane := by
  cases hl : bestLinkTo s wid with
  | none => simp [bestLink, hl] at h
  | some l =>
    simp [bestLink, hl] at h
    subst result
    obtain ⟨lm, hw⟩ := best_link_mem hl
    exact ⟨selectLink_linked sm hs lm, congrArg some hw, rfl⟩

private theorem bestHost_selected {ev : Eval} (h : bestHost ev st wid = .ok result) :
    Linked ev.srv result ∧ result.window = some wid ∧ result.pane = st.pane := by
  cases hs : bestSessionWithWindow ev.srv ev.flags wid with
  | none => simp [bestHost, hs] at h
  | some s =>
    simp [bestHost, hs] at h
    exact bestLink_selected (st := setSession st (some s)) (best_session_mem hs) rfl h

private def SlotTrial (choice : FindState → Prop) (pane : Option Nat)
    (trial : Trial) : Prop :=
  match trial with
  | .ok result => choice result ∧ result.pane = pane
  | .error result => result.pane = pane

private theorem windowNames_shape {ev : Eval} (sm : s ∈ ev.srv.sessions)
    (hs : st.session = some s.id) :
    SlotTrial (Linked ev.srv) st.pane (windowNames ev st s text) := by
  have matched {test : Bytes → Bool} {l : Winlink}
      (h : scanMatches (fun l : Winlink =>
        (windowById ev.srv l.window).any (fun w => test w.name)) s.links = .one l) :
      l ∈ s.links := scan_one_mem h
  unfold windowNames
  dsimp only
  split
  · rfl
  · refine ⟨selectLink_linked sm hs ?_, rfl⟩
    rename_i l h
    split at h
    · split at h
      · contradiction
      · split at h
        · exact matched h
        · exact matched (test := fun name => hasPrefix name text) h
    · exact matched (test := (· == text)) h
  · rfl

private theorem tryLink_shape (sm : s ∈ srv.sessions) (hs : st.session = some s.id)
    (mem : ∀ l, option = some l → l ∈ s.links) :
    SlotTrial (Linked srv) st.pane (tryLink st s option) := by
  cases option with
  | none => rfl
  | some l => exact ⟨selectLink_linked sm hs (mem l rfl), rfl⟩

private theorem bestLink_shape (sm : s ∈ srv.sessions) (hs : st.session = some s.id) :
    SlotTrial (Linked srv) st.pane (bestLink st s wid) := by
  unfold bestLink
  split
  · exact ⟨selectLink_linked sm hs (best_link_mem (by assumption)).1, rfl⟩
  · rfl

private theorem windowChoice_lift {trial : Trial}
    (h : SlotTrial (Linked srv) pane trial) :
    SlotTrial (WindowChoice srv flags) pane trial := by
  cases trial with
  | ok st => exact ⟨Or.inl h.1, h.2⟩
  | error st => exact h

private theorem windowInSession_shape {ev : Eval} (wf : WellFormed ev.srv) :
    SlotTrial (WindowChoice ev.srv ev.flags) st.pane
      (getWindowInSession ev st text) := by
  unfold getWindowInSession
  dsimp only
  split
  next s found =>
    obtain ⟨sid, hs, lookup⟩ := Option.bind_eq_some_iff.mp found
    have sm : s ∈ ev.srv.sessions := List.mem_of_find?_eq_some lookup
    have hs' : st.session = some s.id := by simpa [session_id lookup] using hs
    by_cases idTarget : starts text 64 = true
    · simp only [ite_eq_left idTarget]
      cases windowByIdText ev.srv text with
      | none => rfl
      | some w =>
        by_cases has : (!sessionHas s w.id) = true
        · simp only [ite_eq_left has]; rfl
        · simp only [ite_eq_right has]
          exact windowChoice_lift (bestLink_shape (st :=
            { useCurrentLink st s with window := (some w).map (·.id) }) sm hs')
    · simp only [ite_eq_right idTarget]
      have pick {l : Winlink} (lm : l ∈ s.links) :
          SlotTrial (WindowChoice ev.srv ev.flags) st.pane (.ok (selectLink (useCurrentLink st s) s l)) :=
        ⟨Or.inl (selectLink_linked sm hs' lm), rfl⟩
      have special {option : Option Winlink} (mem : ∀ l, option = some l → l ∈ s.links) :
          SlotTrial (WindowChoice ev.srv ev.flags) st.pane (tryLink (useCurrentLink st s) s option) :=
        windowChoice_lift (tryLink_shape sm hs' mem)
      have names : SlotTrial (WindowChoice ev.srv ev.flags) st.pane
          (windowNames ev (useCurrentLink st s) s text) :=
        windowChoice_lift (windowNames_shape sm hs')
      have dest {index : Int} (hi : ev.flags.windowIndex = true)
          (missing : linkAt s index.toNat = none) :
          SlotTrial (WindowChoice ev.srv ev.flags) st.pane
            (.ok { setLink (useCurrentLink st s) s none with index }) := by
        obtain ⟨l, hl⟩ := current_link_exists wf sm
        exact ⟨Or.inr ⟨hi, s, sm, l, hl, hs', by simp [useCurrentLink, setLink, hl], rfl, missing⟩, rfl⟩
      by_cases ho : (!ev.flags.exactWindow && startsOffset text) = true
      · simp only [ite_eq_left ho]
        cases offset text with
        | none => rfl
        | some delta =>
          obtain ⟨l, hl⟩ := current_link_exists wf sm
          simp only [hl]
          have offsetTrue : startsOffset text = true := (Bool.and_eq_true_iff.mp ho).2
          by_cases hi : ev.flags.windowIndex = true
          · simp only [ite_eq_left hi]
            split
            · rfl
            · exact ⟨Or.inl (useCurrentLink_linked sm hs' hl), rfl⟩
          · simp only [ite_eq_right hi]
            cases hc : cycle s.links (·.index == l.index) delta with
            | some sel =>
              exact pick (cycle_mem hc)
            | none =>
              have notExact : (!ev.flags.exactWindow) = true := (Bool.and_eq_true_iff.mp ho).1
              simp only [ite_eq_left notExact, offsetTrue, Bool.not_true, Bool.false_eq_true, ite_false]
              split
              · exact special (fun _ h => by
                  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
                  exact List.mem_of_find?_eq_some h)
              · split
                · exact special (fun _ h => List.mem_of_head? h)
                · split
                  · exact special (fun _ h => List.mem_of_getLast? h)
                  · exact names
      · simp only [ite_eq_right ho]
        have numeric : SlotTrial (WindowChoice ev.srv ev.flags) st.pane
            (if !startsOffset text then
              if let some index := strtonum text 0 intMax then
                if let some l := linkAt s index.toNat then
                  pure (selectLink (useCurrentLink st s) s l)
                else if ev.flags.windowIndex then
                  pure { setLink (useCurrentLink st s) s none with index }
                else windowNames ev (useCurrentLink st s) s text
              else windowNames ev (useCurrentLink st s) s text
            else windowNames ev (useCurrentLink st s) s text) := by
          split
          · split
            · split
              · exact pick (List.mem_of_find?_eq_some (by assumption))
              · split
                · rename_i index _ _ absent hi
                  apply dest (index := index) hi
                  cases he : linkAt s index.toNat with
                  | none => rfl
                  | some l => exact False.elim (absent l he)
                · exact names
            · exact names
          · exact names
        by_cases he : (!ev.flags.exactWindow) = true
        · simp only [ite_eq_left he]
          split
          · exact special (fun _ h => by
              obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
              exact List.mem_of_find?_eq_some h)
          · split
            · exact special (fun _ h => List.mem_of_head? h)
            · split
              · exact special (fun _ h => List.mem_of_getLast? h)
              · exact numeric
        · simp only [ite_eq_right he]
          exact numeric
  next => rfl


private theorem window_selected {ev : Eval} (wf : WellFormed ev.srv)
    (h : getWindow ev st text only = .ok result) :
    WindowChoice ev.srv ev.flags result ∧ result.pane = st.pane := by
  unfold getWindow at h
  dsimp only at h
  split at h
  · split at h
    · obtain ⟨linked, _, pane⟩ := bestHost_selected h
      exact ⟨Or.inl linked, pane⟩
    · contradiction
  · split at h
    next ws hw =>
      have shape := windowInSession_shape (st := { st with session := ev.current.session }) wf (text := text)
      rw [hw] at shape
      cases h
      exact shape
    next ws hw =>
      have shape := windowInSession_shape (st := { st with session := ev.current.session }) wf (text := text)
      rw [hw] at shape
      have hp : ws.pane = st.pane := shape
      split at h
      · contradiction
      · simp only [bind, Except.bind] at h
        split at h
        · contradiction
        next initial hi =>
          obtain ⟨s, sm, eq⟩ := session_trial hi
          subst initial
          have lookup : (setSession ws (some s)).session.bind (sessionById ev.srv) = some s :=
            session_lookup wf sm
          rw [lookup] at h
          dsimp only at h
          obtain ⟨l, hl⟩ := current_link_exists wf sm
          have linked := useCurrentLink_linked (st := setSession ws (some s)) sm rfl hl
          split at h <;> cases h <;> exact ⟨Or.inl linked, hp⟩

private theorem selectPane_selected (h : selectPane st pane = .ok result) :
    ∃ pid, pane = some pid ∧ result = { st with pane := some pid } := by
  cases pane with
  | none => contradiction
  | some pid => exact ⟨pid, rfl, (Except.ok.inj h).symm⟩

private theorem paneAtIndex_mem {pid : Nat} (h : paneAtIndex w index = some pid) :
    pid ∈ w.panes.map Pane.id := by
  obtain ⟨p, h, eq⟩ := Option.map_eq_some_iff.mp h
  exact eq ▸ List.mem_map_of_mem (List.mem_of_getElem? h)

private theorem paneInWindow_valid {ev : Eval} (wf : WellFormed ev.srv)
    (sound : GivenSound ev.g ev.srv) (linked : Linked ev.srv st)
    (h : getPaneInWindow ev st text = .ok result) : validState ev.srv result = true := by
  unfold getPaneInWindow at h
  dsimp only at h
  split at h
  · cases hp : paneByIdText ev.srv text with
    | none => simp [hp, accept, Option.any] at h
    | some pair =>
      obtain ⟨w, p⟩ := pair
      obtain ⟨wm, pm⟩ := pane_text_mem hp
      simp only [hp, Option.any_some, Option.map_some, accept, beq_iff_eq] at h
      split at h
      next hw =>
        have eq := (Except.ok.inj h).symm
        subst result
        exact linked_pane_valid wf linked hw (window_lookup wf wm) (List.mem_map_of_mem pm)
      next => contradiction
  · split at h
    next w hw =>
      obtain ⟨wid, wi, lookup⟩ := Option.bind_eq_some_iff.mp hw
      have wm : w ∈ ev.srv.windows := List.mem_of_find?_eq_some lookup
      have use {pane : Option Nat} (hp : selectPane st pane = .ok result)
          (mem : ∀ pid, pane = some pid → pid ∈ w.panes.map Pane.id) :
          validState ev.srv result = true := by
        obtain ⟨pid, he, eq⟩ := selectPane_selected hp
        rw [eq]
        exact linked_pane_valid wf linked wi lookup (mem pid he)
      have byPosition (hp : selectPane st (ev.g.position w text) = .ok result) :
          validState ev.srv result = true :=
        use hp (fun _ he => sound.1 w wm text _ he)
      split at h
      · exact use h (fun _ he => (wf.lastPanes w wm).2 _ (List.mem_of_head? he))
      · split at h
        all_goals
          try solve
            | exact use h (fun _ he => by
                obtain ⟨source, _, found⟩ := Option.bind_eq_some_iff.mp he
                exact sound.2 w wm source _ _ found)
        have numeric (h :
            (if let some index := strtonum text 0 intMax then
              if let some pane := paneAtIndex w index.toNat then
                pure { st with pane := some pane }
              else selectPane st (ev.g.position w text)
            else selectPane st (ev.g.position w text)) = .ok result) :
            validState ev.srv result = true := by
          split at h
          · split at h
            · rename_i idx hi pid hp
              cases h
              exact linked_pane_valid wf linked wi lookup (paneAtIndex_mem hp)
            · exact byPosition h
          · exact byPosition h
        split at h
        · split at h
          · split at h
            · rename_i p hp
              obtain ⟨_, _, picked⟩ := Option.bind_eq_some_iff.mp hp
              cases h
              exact linked_pane_valid wf linked wi lookup (List.mem_map_of_mem (cycle_mem picked))
            · exact numeric h
          · contradiction
        · exact numeric h
    next => contradiction

private theorem paneInSession_valid {ev : Eval} (wf : WellFormed ev.srv)
    (sound : GivenSound ev.g ev.srv) (h : getPaneInSession ev st text = .ok result) :
    validState ev.srv result = true := by
  unfold getPaneInSession at h
  dsimp only at h
  split at h
  next s hs =>
    obtain ⟨sid, eq, found⟩ := Option.bind_eq_some_iff.mp hs
    have sm : s ∈ ev.srv.sessions := List.mem_of_find?_eq_some found
    have eq' : st.session = some s.id := by simpa [session_id found] using eq
    split at h
    · split at h
      next w p hp =>
        obtain ⟨wm, pm⟩ := pane_text_mem hp
        obtain ⟨linked, win, pane⟩ := bestLink_selected (srv := ev.srv) sm
          (st := { st with pane := (paneByIdText ev.srv text).map (·.2.id), window := some w.id })
          eq' h
        have pane' : result.pane = some p.id := by simpa [hp] using pane
        cases result
        simpa [← pane'] using
          linked_pane_valid wf linked win (window_lookup wf wm) (List.mem_map_of_mem pm)
      next => contradiction
    · obtain ⟨l, hl⟩ := current_link_exists wf sm
      have linked := useCurrentLink_linked sm eq' hl
      exact paneInWindow_valid wf sound
        (st := { useCurrentLink st s with index := (currentLink s).elim (-1) (fun l => Int.ofNat l.index) })
        linked h
  next => contradiction

private theorem pane_selected {ev : Eval} (wf : WellFormed ev.srv)
    (sound : GivenSound ev.g ev.srv) (current : validState ev.srv ev.current = true)
    (noIndex : ev.flags.windowIndex = false) (h : getPane ev st text only = .ok result) :
    validState ev.srv result = true := by
  unfold getPane at h
  dsimp only at h
  split at h
  · split at h
    next w p hp =>
      obtain ⟨wm, pm⟩ := pane_text_mem hp
      obtain ⟨linked, win, pane⟩ := bestHost_selected h
      have pane' : result.pane = some p.id := by simpa [hp] using pane
      cases result
      simpa [← pane'] using
        linked_pane_valid wf linked win (window_lookup wf wm) (List.mem_map_of_mem pm)
    next => contradiction
  · split at h
    next selected hp =>
      cases h
      exact paneInWindow_valid wf sound (st := { ev.current with pane := st.pane })
        (valid_linked (st := ev.current) current) hp
    next ws hw =>
      split at h
      · contradiction
      · simp only [bind, Except.bind] at h
        split at h
        · contradiction
        next selected hp =>
          cases h
          rcases (window_selected wf hp).1 with linked | ⟨hi, _⟩
          · exact active_valid wf linked
          · simp [noIndex] at hi


private theorem default_valid {ev : Eval} (h : validState ev.srv ev.current = true) :
    validState ev.srv (defaultTarget ev) = true := by
  unfold defaultTarget
  split
  · simpa [validState] using h
  · exact h

private def sessionStep (ev : Eval) (parts : Parts) : Result :=
  match parts.session with
  | some text => (getSession ev {} text).mapError
      (diagnostic ev.flags (ascii "can't find session: " ++ text))
  | none => .ok {}

private def windowStep (ev : Eval) (parts : Parts) (st : FindState) : Result :=
  match parts.window with
  | some text =>
    (if parts.session.isSome then getWindowInSession ev st text
      else getWindow ev st text parts.windowOnly).mapError
      (diagnostic ev.flags (ascii "can't find window: " ++ text))
  | none => .ok st

private def paneStep (ev : Eval) (parts : Parts) (st : FindState) : Result :=
  match parts.pane with
  | some text =>
    (if parts.window.isSome then getPaneInWindow ev st text
      else if parts.session.isSome then getPaneInSession ev st text
      else getPane ev st text parts.paneOnly).mapError
      (diagnostic ev.flags (ascii "can't find pane: " ++ text))
  | none =>
    if parts.window.isSome then .ok (if st.link.isSome then useActivePane ev.srv st else st)
    else if let some sid := st.session then .ok ((fromSession ev.srv sid).getD st)
    else .ok (defaultTarget ev)

private theorem resolveParts_steps {ev : Eval} :
    resolveParts ev parts =
      if parts.pane.isSome && ev.flags.windowIndex then
        .error (diagnostic ev.flags (ascii "can't specify pane here") {})
      else sessionStep ev parts >>= fun initial =>
        windowStep ev parts initial >>= paneStep ev parts := by
  unfold resolveParts
  by_cases reject : (parts.pane.isSome && ev.flags.windowIndex) = true
  · simp only [ite_eq_left reject]
    rfl
  · simp only [ite_eq_right reject]
    cases hs : parts.session <;> cases hw : parts.window <;> cases hp : parts.pane <;>
      simp only [sessionStep, windowStep, paneStep, hs, hw, hp, bind, Except.bind] <;> rfl

private theorem parts_found {ev : Eval} (wf : WellFormed ev.srv)
    (sound : GivenSound ev.g ev.srv) (current : validState ev.srv ev.current = true)
    (h : resolveParts ev parts = .ok result) :
    validState ev.srv result = true ∨
      (ev.flags.windowIndex = true ∧ DestinationState ev.srv result ∧ result.pane = none) := by
  rw [resolveParts_steps] at h
  by_cases reject : (parts.pane.isSome && ev.flags.windowIndex) = true
  · simp [reject] at h
  · simp only [ite_eq_right reject] at h
    cases hinit : sessionStep ev parts with
    | error e => simp [hinit, bind, Except.bind] at h
    | ok initial =>
      simp only [hinit, bind, Except.bind] at h
      unfold sessionStep at hinit
      have initialShape : initial = {} ∨ ∃ s ∈ ev.srv.sessions,
          initial = setSession {} (some s) := by
        cases hs : parts.session with
        | none =>
          left
          rw [hs] at hinit
          exact (Except.ok.inj hinit).symm
        | some text =>
          right
          simp only [hs, Except.mapError] at hinit
          cases ht : getSession ev {} text with
          | ok state =>
            simp [ht] at hinit
            subst initial
            exact session_trial ht
          | error state => simp [ht] at hinit
      have emptyPane : initial.pane = none := by
        rcases initialShape with rfl | ⟨_, _, rfl⟩ <;> rfl
      cases hwin : windowStep ev parts initial with
      | error e => simp [hwin] at h
      | ok win =>
        simp only [hwin] at h
        unfold windowStep at hwin
        unfold paneStep at h
        have windowShape {text : Bytes} (wpart : parts.window = some text) :
            WindowChoice ev.srv ev.flags win ∧ win.pane = initial.pane := by
          simp only [wpart] at hwin
          by_cases has : parts.session.isSome = true
          · rw [ite_eq_left has] at hwin
            cases ht : getWindowInSession ev initial text with
            | ok state =>
              rw [ht] at hwin
              cases hwin
              have shape := windowInSession_shape (st := initial) wf (text := text)
              rwa [ht] at shape
            | error state => rw [ht] at hwin; contradiction
          · rw [ite_eq_right has] at hwin
            cases ht : getWindow ev initial text parts.windowOnly with
            | ok state =>
              rw [ht] at hwin
              cases hwin
              exact window_selected wf ht
            | error state => rw [ht] at hwin; contradiction
        cases ppart : parts.pane with
        | some text =>
          have ni : ev.flags.windowIndex = false := by simpa [ppart] using reject
          left
          simp only [ppart, Except.mapError] at h
          cases wpart : parts.window with
          | some windowText =>
            rcases (windowShape wpart).1 with linked | ⟨hi, _⟩
            · simp only [wpart, Option.isSome_some, ite_true] at h
              cases ht : getPaneInWindow ev win text with
              | ok ps =>
                simp [ht] at h
                subst result
                exact paneInWindow_valid wf sound linked ht
              | error ps => simp [ht] at h
            · simp [ni] at hi
          | none =>
            simp only [wpart, Option.isSome_none, Bool.false_eq_true, ite_false] at h
            cases spart : parts.session with
            | some sessionText =>
              simp only [spart, Option.isSome_some, ite_true] at h
              cases ht : getPaneInSession ev win text with
              | ok ps =>
                simp [ht] at h
                subst result
                exact paneInSession_valid wf sound ht
              | error ps => simp [ht] at h
            | none =>
              simp only [spart, Option.isSome_none, Bool.false_eq_true, ite_false] at h
              cases ht : getPane ev win text parts.paneOnly with
              | ok ps =>
                simp [ht] at h
                subst result
                exact pane_selected wf sound current ni ht
              | error ps => simp [ht] at h
        | none =>
          simp only [ppart] at h
          cases wpart : parts.window with
          | some text =>
            obtain ⟨choice, hp⟩ := windowShape wpart
            rcases choice with linked | ⟨hi, dest⟩
            · obtain ⟨s, sm, l, lm, hs, hl, hw⟩ := linked
              simp [wpart, hl] at h
              subst result
              exact Or.inl (active_valid wf ⟨s, sm, l, lm, hs, hl, hw⟩)
            · have noLink : win.link = none := by
                obtain ⟨_, _, _, _, _, _, hn, _⟩ := dest
                exact hn
              simp [wpart, noLink] at h
              subst result
              exact Or.inr ⟨hi, dest, hp.trans emptyPane⟩
          | none =>
            rw [wpart] at hwin
            have eq : win = initial := (Except.ok.inj hwin).symm
            subst win
            rcases initialShape with rfl | ⟨s, sm, rfl⟩
            · simp [wpart] at h
              subst result
              exact Or.inl (default_valid current)
            · obtain ⟨state, found, valid⟩ := fromSession_exists wf sm
              simp [wpart, setSession, found] at h
              subst result
              exact Or.inl valid

def isClientTarget (target : Option Bytes) : Bool :=
  let text := target.getD []
  text == ascii "@" || text == ascii "{active}" || text == ascii "{current}"

private theorem withCurrent_found {ev : Eval} (wf : WellFormed ev.srv)
    (sound : GivenSound ev.g ev.srv) (current : validState ev.srv ev.current = true)
    (h : resolveWithCurrent ev ctx target type = .ok st) :
    validState ev.srv st = true ∨
      (isClientTarget target = true ∧ ∃ full, validState ev.srv full = true ∧
        st = { full with session := none }) ∨
      (ev.flags.windowIndex = true ∧ DestinationState ev.srv st ∧ st.pane = none) := by
  unfold resolveWithCurrent at h
  dsimp only at h
  split at h
  · cases h
    exact Or.inl (default_valid current)
  · split at h
    next special =>
      split at h
      next sid attached =>
        obtain ⟨client, atClient, session⟩ := Option.bind_eq_some_iff.mp attached
        obtain ⟨index, _, idx⟩ := Option.bind_eq_some_iff.mp atClient
        obtain ⟨s, sm, eq⟩ := wf.clientSessions client (List.mem_of_getElem? idx) sid session
        obtain ⟨full, found, valid⟩ := fromSession_exists wf sm
        simp [← eq, found, pure, Except.pure] at h
        exact Or.inr (Or.inl ⟨special, full, valid, h.symm⟩)
      next => contradiction
    · split at h
      · simp [fromMouse, throw, throwThe, bind, Except.bind] at h
      · split at h
        · split at h
          · cases h
            exact Or.inl (by assumption)
          · contradiction
        · rcases parts_found (ev := { ev with flags := { ev.flags with
            exactSession := ev.flags.exactSession ||
              hasExactPrefix (splitTarget (target.getD []) type).session
            exactWindow := ev.flags.exactWindow ||
              hasExactPrefix (splitTarget (target.getD []) type).window } }) wf sound current h with valid | dest
          · exact Or.inl valid
          · exact Or.inr (Or.inr dest)

theorem resolve_found_shape (wf : WellFormed srv) (sound : GivenSound g srv)
    (h : resolve g srv ctx target type flags = .found st) :
    validState srv st = true ∨
      (isClientTarget target = true ∧ ∃ full, validState srv full = true ∧
        st = { full with session := none }) ∨
      (flags.windowIndex = true ∧ DestinationState srv st ∧ st.pane = none) := by
  unfold resolve at h
  split at h
  · contradiction
  next current selected =>
    have valid := selected_valid wf selected
    simp only [valid, ite_true] at h
    cases he : resolveWithCurrent ⟨g, srv, current, flags⟩ ctx target type with
    | ok result =>
      simp [he, toOutcome] at h
      subst result
      exact withCurrent_found wf sound valid he
    | error err => simp [he, toOutcome] at h

structure ConsistentState (srv : Server) (st : FindState) : Prop where
  session : ∀ sid, st.session = some sid → ∃ s, sessionById srv sid = some s
  link : ∀ ref, st.link = some ref → ∃ s l,
    sessionById srv ref.session = some s ∧ linkAt s ref.index = some l ∧
    (∀ sid, st.session = some sid → ref.session = sid) ∧
    (∀ wid, st.window = some wid → l.window = wid)
  window : ∀ wid, st.window = some wid → ∃ w, windowById srv wid = some w
  pane : ∀ pid, st.pane = some pid → ∃ wid w,
    st.window = some wid ∧ windowById srv wid = some w ∧ pid ∈ w.panes.map Pane.id

private theorem valid_consistent (h : validState srv st = true) :
    ConsistentState srv st ∧ ConsistentState srv { st with session := none } := by
  obtain ⟨s, l, w, pid, hs, hl, hw, pm, sid, link, win, pane⟩ := valid_refs h
  have lookupSession : ∀ i, st.session = some i → ∃ s, sessionById srv i = some s := by
    intro i eq
    cases Option.some.inj (sid.symm.trans eq)
    exact ⟨s, hs⟩
  have lookupWindow : ∀ i, st.window = some i → ∃ w, windowById srv i = some w := by
    intro i eq
    cases Option.some.inj (win.symm.trans eq)
    exact ⟨w, hw⟩
  have lookupPane : ∀ i, st.pane = some i → ∃ wid w,
      st.window = some wid ∧ windowById srv wid = some w ∧ i ∈ w.panes.map Pane.id := by
    intro i eq
    cases Option.some.inj (pane.symm.trans eq)
    exact ⟨l.window, w, win, hw, pm⟩
  refine ⟨⟨lookupSession, ?_, lookupWindow, lookupPane⟩,
    ⟨by simp, ?_, lookupWindow, lookupPane⟩⟩
  · intro ref eq
    cases Option.some.inj (link.symm.trans eq)
    exact ⟨s, l, hs, hl, fun _ eq => Option.some.inj (sid.symm.trans eq),
      fun _ eq => Option.some.inj (win.symm.trans eq)⟩
  · intro ref eq
    have eq' : st.link = some ref := eq
    cases Option.some.inj (link.symm.trans eq')
    exact ⟨s, l, hs, hl, by simp, fun _ eq => Option.some.inj (win.symm.trans eq)⟩

theorem resolve_found_consistent (wf : WellFormed srv) (sound : GivenSound g srv)
    (h : resolve g srv ctx target type flags = .found st) : ConsistentState srv st := by
  rcases resolve_found_shape wf sound h with valid | ⟨_, full, valid, rfl⟩ | ⟨_, dest, noPane⟩
  · exact (valid_consistent valid).1
  · exact (valid_consistent valid).2
  · obtain ⟨s, sm, l, hl, hs, hw, noLink, _⟩ := dest
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hs, hw, noPane, noLink]
    · exact ⟨s, session_lookup wf sm⟩
    · exact window_of_link wf sm (current_link_mem hl)

theorem resolve_found_valid (wf : WellFormed srv) (sound : GivenSound g srv)
    (h : resolve g srv ctx target type flags = .found st) (noIndex : flags.windowIndex = false)
    (ordinary : isClientTarget target = false) : validState srv st = true := by
  rcases resolve_found_shape wf sound h with valid | ⟨special, _⟩ | ⟨indexMode, _⟩
  · exact valid
  · simp [ordinary] at special
  · simp [noIndex] at indexMode

theorem resolve_empty (wf : WellFormed srv) (empty : target = none ∨ target = some []) :
    resolve g srv ctx target type flags =
      match selectCurrent srv ctx flags with
      | none => .failed (ascii "no current target") (!(flags.quiet || flags.canFail)) {}
      | some current => .found (if flags.windowIndex then { current with index := -1 } else current) := by
  have ht : (target.getD []).isEmpty = true := by rcases empty with rfl | rfl <;> rfl
  unfold resolve
  cases selected : selectCurrent srv ctx flags with
  | none => rfl
  | some current =>
    simp only [selected_valid wf selected, ite_true, resolveWithCurrent, ht, toOutcome, defaultTarget]
    rfl


inductive GuardedMessage : Bytes → Prop where
  | current : GuardedMessage (ascii "no current target")
  | mouse : GuardedMessage (ascii "no mouse target")
  | marked : GuardedMessage (ascii "no marked target")
  | paneHere : GuardedMessage (ascii "can't specify pane here")
  | session (text : Bytes) : GuardedMessage (ascii "can't find session: " ++ text)
  | window (text : Bytes) : GuardedMessage (ascii "can't find window: " ++ text)
  | pane (text : Bytes) : GuardedMessage (ascii "can't find pane: " ++ text)

def FailureMessage (message : Bytes) : Prop :=
  GuardedMessage message ∨ message = ascii "no current client"

private theorem guarded_ne_client (h : GuardedMessage message) :
    message ≠ ascii "no current client" := by
  have clientHead : (ascii "no current client").head? = some 110 := by decide +kernel
  have different {pref text : Bytes} (prefixHead : pref.head? = some 99) :
      pref ++ text ≠ ascii "no current client" := by
    intro eq
    have heads := congrArg List.head? eq
    rw [List.head?_append, prefixHead, clientHead] at heads
    exact (by decide : (some (99 : UInt8)).or none ≠ some 110) heads
  cases h <;> first
    | decide +kernel
    | exact different (by decide +kernel)

private def ErrorSpec (flags : Flags) (error : FindError) : Prop :=
  (GuardedMessage error.message ∧ error.reported = !(flags.quiet || flags.canFail)) ∨
  (error.message = ascii "no current client" ∧ error.reported = true)

private theorem diagnostic_spec (h : GuardedMessage message) :
    ErrorSpec flags (diagnostic flags message st) :=
  Or.inl ⟨h, rfl⟩

private theorem mapped_error {trial : Trial}
    (messageKind : GuardedMessage message)
    (h : trial.mapError (diagnostic flags message) = .error err) :
    ErrorSpec flags err := by
  cases trial with
  | ok state => contradiction
  | error state =>
    cases h
    exact diagnostic_spec messageKind

private theorem error_of_bind {first : Result} {next : FindState → Result}
    (h : first >>= next = .error err) :
    first = .error err ∨ ∃ state, first = .ok state ∧ next state = .error err := by
  cases first with
  | error e => cases h; exact Or.inl rfl
  | ok state => exact Or.inr ⟨state, rfl, h⟩

private theorem parts_error {ev : Eval} (h : resolveParts ev parts = .error err) :
    ErrorSpec ev.flags err := by
  rw [resolveParts_steps] at h
  by_cases reject : (parts.pane.isSome && ev.flags.windowIndex) = true
  · simp only [ite_eq_left reject] at h
    cases h
    exact diagnostic_spec .paneHere
  · simp only [ite_eq_right reject] at h
    rcases error_of_bind h with session | ⟨initial, _, afterSession⟩
    · unfold sessionStep at session
      split at session
      · exact mapped_error (.session _) session
      · contradiction
    · rcases error_of_bind afterSession with window | ⟨win, _, afterWindow⟩
      · unfold windowStep at window
        split at window
        · exact mapped_error (.window _) window
        · contradiction
      · unfold paneStep at afterWindow
        split at afterWindow
        · exact mapped_error (.pane _) afterWindow
        · split at afterWindow
          · contradiction
          · split at afterWindow <;> contradiction

private theorem withCurrent_error {ev : Eval}
    (h : resolveWithCurrent ev ctx target type = .error err) : ErrorSpec ev.flags err := by
  unfold resolveWithCurrent at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · cases h
        exact Or.inr ⟨rfl, rfl⟩
    · split at h
      · simp only [fromMouse, throwThe, throw, bind, Except.bind] at h
        cases h
        exact diagnostic_spec .mouse
      · split at h
        · split at h
          · contradiction
          · change Except.error _ = Except.error _ at h
            cases h
            exact diagnostic_spec .marked
        · exact parts_error (ev := { ev with flags := { ev.flags with
            exactSession := ev.flags.exactSession ||
              hasExactPrefix (splitTarget (target.getD []) type).session
            exactWindow := ev.flags.exactWindow ||
              hasExactPrefix (splitTarget (target.getD []) type).window } }) h

private theorem resolve_error_spec
    (h : resolve g srv ctx target type flags = .failed message reported st) :
    ErrorSpec flags ⟨message, reported, st⟩ := by
  unfold resolve at h
  split at h
  · cases h
    exact diagnostic_spec .current
  next current selected =>
    split at h
    · cases run : resolveWithCurrent ⟨g, srv, current, flags⟩ ctx target type with
      | ok result => simp [run, toOutcome] at h
      | error err =>
        simp [run, toOutcome] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        cases err
        exact withCurrent_error (ev := ⟨g, srv, current, flags⟩) run
    · contradiction

theorem resolve_failed_message
    (h : resolve g srv ctx target type flags = .failed message reported st) :
    FailureMessage message := by
  rcases resolve_error_spec h with ⟨guarded, _⟩ | ⟨client, _⟩
  · exact Or.inl guarded
  · exact Or.inr client

theorem resolve_reported
    (h : resolve g srv ctx target type flags = .failed message reported st) :
    reported = true ↔ (flags.quiet = false ∧ flags.canFail = false) ∨
      message = ascii "no current client" := by
  rcases resolve_error_spec h with ⟨guarded, eq⟩ | ⟨client, eq⟩
  · change reported = !(flags.quiet || flags.canFail) at eq
    have ne := guarded_ne_client guarded
    cases q : flags.quiet <;> cases c : flags.canFail <;> simp [eq, q, c, ne]
  · exact iff_of_true eq (Or.inr client)

def eraseReported : Outcome → Outcome
  | .found st => .found st
  | .failed message _ st => .failed message false st
  | .fatal => .fatal

private def setReporting (ev : Eval) (quiet canFail : Bool) : Eval :=
  { ev with flags := { ev.flags with quiet, canFail } }

private theorem current_reporting (quiet canFail : Bool) :
    selectCurrent srv ctx { flags with quiet, canFail } = selectCurrent srv ctx flags := by
  rfl

private theorem session_reporting (quiet canFail : Bool) :
    getSession (setReporting ev quiet canFail) st text = getSession ev st text := by
  rfl

private theorem windowInSession_reporting (quiet canFail : Bool) :
    getWindowInSession (setReporting ev quiet canFail) st text = getWindowInSession ev st text := by
  rfl

private theorem window_reporting (quiet canFail : Bool) :
    getWindow (setReporting ev quiet canFail) st text only = getWindow ev st text only := by
  rfl

private theorem paneInWindow_reporting (quiet canFail : Bool) :
    getPaneInWindow (setReporting ev quiet canFail) st text = getPaneInWindow ev st text := by
  rfl

private theorem paneInSession_reporting (quiet canFail : Bool) :
    getPaneInSession (setReporting ev quiet canFail) st text = getPaneInSession ev st text := by
  rfl

private theorem pane_reporting (quiet canFail : Bool) :
    getPane (setReporting ev quiet canFail) st text only = getPane ev st text only := by
  rfl

private def eraseError (r : Result) : Except (Bytes × FindState) FindState :=
  r.mapError (fun e => (e.message, e.state))

private theorem erase_bind (first : Result) (rest : FindState → Result) :
    eraseError (first >>= rest) = eraseError first >>= fun st => eraseError (rest st) := by
  cases first <;> rfl

private theorem erase_trial (trial : Trial) (flags : Flags) (message : Bytes) :
    eraseError (trial.mapError (diagnostic flags message)) =
      trial.mapError (fun st => (message, st)) := by
  cases trial <;> rfl

private theorem erase_reject (flags : Flags) (message : Bytes) :
    eraseError (.error (diagnostic flags message {})) = .error (message, {}) :=
  rfl

private theorem parts_reporting (quiet canFail : Bool) :
    eraseError (resolveParts (setReporting ev quiet canFail) parts) =
      eraseError (resolveParts ev parts) := by
  simp only [resolveParts_steps]
  have idx : (setReporting ev quiet canFail).flags.windowIndex = ev.flags.windowIndex := rfl
  rw [idx]
  by_cases h : (parts.pane.isSome && ev.flags.windowIndex) = true
  · simp only [ite_eq_left h, erase_reject]
  · simp only [ite_eq_right h, erase_bind]
    unfold sessionStep windowStep paneStep
    cases parts.session <;> cases parts.window <;> cases parts.pane <;>
      simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true,
        ite_true, ite_false, erase_trial, session_reporting, windowInSession_reporting,
        window_reporting, paneInWindow_reporting, paneInSession_reporting, pane_reporting] <;> rfl

private theorem withCurrent_reporting (quiet canFail : Bool) :
    eraseError (resolveWithCurrent (setReporting ev quiet canFail) ctx target type) =
      eraseError (resolveWithCurrent ev ctx target type) := by
  unfold resolveWithCurrent
  dsimp only
  by_cases empty : (target.getD []).isEmpty = true
  · simp only [ite_eq_left empty]
    rfl
  · simp only [ite_eq_right empty]
    by_cases client : isClientTarget target = true
    · simp only [isClientTarget] at client
      simp only [ite_eq_left client]
      rfl
    · simp only [isClientTarget] at client
      simp only [ite_eq_right client]
      by_cases mouse : ((target.getD [] == ascii "=") || (target.getD [] == ascii "{mouse}")) = true
      · simp only [ite_eq_left mouse, fromMouse]
        change eraseError (.error (diagnostic _ (ascii "no mouse target") {})) =
          eraseError (.error (diagnostic _ (ascii "no mouse target") {}))
        simp only [erase_reject]
      · simp only [ite_eq_right mouse]
        by_cases marked : ((target.getD [] == ascii "~") || (target.getD [] == ascii "{marked}")) = true
        · simp only [ite_eq_left marked]
          by_cases checked : checkMarked ev.srv = true
          · have checked' : checkMarked (setReporting ev quiet canFail).srv = true := checked
            simp only [ite_eq_left checked, ite_eq_left checked']
            rfl
          · have checked' : ¬ checkMarked (setReporting ev quiet canFail).srv = true := checked
            simp only [ite_eq_right checked, ite_eq_right checked']
            change eraseError (.error (diagnostic _ (ascii "no marked target") {})) =
              eraseError (.error (diagnostic _ (ascii "no marked target") {}))
            simp only [erase_reject]
        · simp only [ite_eq_right marked]
          exact parts_reporting (ev := { ev with flags := { ev.flags with
            exactSession := ev.flags.exactSession ||
              hasExactPrefix (splitTarget (target.getD []) type).session
            exactWindow := ev.flags.exactWindow ||
              hasExactPrefix (splitTarget (target.getD []) type).window } }) quiet canFail

private theorem erase_outcome {left right : Result} (h : eraseError left = eraseError right) :
    eraseReported (toOutcome left) = eraseReported (toOutcome right) := by
  cases left <;> cases right <;> simp [eraseError, Except.mapError, eraseReported, toOutcome] at h ⊢ <;> exact h

private theorem resolve_reporting (quiet canFail : Bool) :
    eraseReported (resolve g srv ctx target type {flags with quiet, canFail}) =
      eraseReported (resolve g srv ctx target type flags) := by
  unfold resolve
  rw [current_reporting]
  cases h : selectCurrent srv ctx flags with
  | none => rfl
  | some current =>
    by_cases hv : validState srv current = true
    · simp only [hv, ite_true]
      exact erase_outcome (withCurrent_reporting (ev := ⟨g, srv, current, flags⟩) quiet canFail)
    · simp only [ite_eq_right hv]

theorem resolve_quiet_only_silences (g : Given) (srv : Server) (ctx : Context)
    (target : Option Bytes) (type : FindType) (flags : Flags) :
    (eraseReported (resolve g srv ctx target type {flags with quiet := true}) =
      eraseReported (resolve g srv ctx target type flags)) ∧
    (eraseReported (resolve g srv ctx target type {flags with canFail := true}) =
      eraseReported (resolve g srv ctx target type flags)) :=
  ⟨resolve_reporting true flags.canFail, resolve_reporting flags.quiet true⟩

end Tmuxspec.Find
