import Tmuxspec.Server.AlertsThm
import Tmuxspec.Server.QueueWaitThm

namespace Tmuxspec.Server.Alerts

open Parse (bytes)
open Sessions (optionNumber)

theorem checkLink_events_mono (g : Given) (k : Kind) (acc : Effect × List Nat) (row : Nat × Winlink)
    (ev : Hooks.Payload) (h : ev ∈ acc.1.events) :
    ev ∈ (checkLink g k acc row).1.events := by
  obtain ⟨e, al⟩ := acc
  unfold checkLink
  simp only [Id.run, pure]
  cases sessionById e.state row.1 with
  | none => exact h
  | some s =>
    by_cases hSkip : (k != .bell && hasBit (mask s row.2.index) k) = true
    · simp only [hSkip, ↓reduceIte]; exact h
    · simp only [hSkip, ↓reduceIte]
      by_cases hAct : (!actionApplies g (if s.current != row.2.index || s.attached == 0 then
          { e.state with sessions := e.state.sessions.map fun ss =>
              if ss.id == row.1 then noteLink ss row.2.index k else ss }
          else e.state) s row.2 k) = true
      · simp only [hAct, ↓reduceIte]; exact h
      · simp only [hAct, ↓reduceIte]
        by_cases hAl : al.contains row.1 = true
        · simp only [hAl, ↓reduceIte]; exact List.mem_append_left _ h
        · simp only [hAl, ↓reduceIte]; exact List.mem_append_left _ h

theorem foldl_checkLink_events_mono (g : Given) (k : Kind) (rows : List (Nat × Winlink))
    (acc : Effect × List Nat) (ev : Hooks.Payload) (h : ev ∈ acc.1.events) :
    ev ∈ (rows.foldl (checkLink g k) acc).1.events := by
  induction rows generalizing acc with
  | nil => exact h
  | cons r rs ih => exact ih _ (checkLink_events_mono g k acc r ev h)

theorem actionApplies_eq_of_options (g : Given) (st1 st2 : State) (s : Session) (l : Winlink) (k : Kind)
    (hOpt : st1.options = st2.options) :
    actionApplies g st1 s l k = actionApplies g st2 s l k := by
  unfold actionApplies optionNumber
  rw [hOpt]

theorem monitored_eq_of_options (g : Given) (st1 st2 : State) (w : Nat) (k : Kind)
    (hOpt : st1.options = st2.options) :
    monitored g st1 w k = monitored g st2 w k := by
  unfold monitored optionNumber
  rw [hOpt]

theorem checkLink_emits_when_eligible (g : Given) (k : Kind) (e : Effect) (al : List Nat)
    (sid : Nat) (l : Winlink) (s : Session)
    (hFound : sessionById e.state sid = some s)
    (hFresh : k = .bell ∨ hasBit (mask s l.index) k = false)
    (hAct : actionApplies g e.state s l k = true) :
    let next := (checkLink g k (e, al) (sid, l)).1
    next.state.options = e.state.options ∧
    Hooks.forLink next.state (bytes ("alert-" ++ k.name)) sid l ∈ next.events := by
  have hNotSkip : (k != .bell && hasBit (mask s l.index) k) = false := by
    rcases hFresh with rfl | hF
    · rfl
    · simp [hF]
  have hOpt : (checkLink g k (e, al) (sid, l)).1.state.options = e.state.options :=
    checkLink_options g k (e, al) (sid, l)
  refine ⟨hOpt, ?_⟩
  let st1 := if s.current != l.index || s.attached == 0 then
    { e.state with sessions := e.state.sessions.map fun ss =>
        if ss.id == sid then noteLink ss l.index k else ss }
    else e.state
  have hSt1Opt : st1.options = e.state.options := by
    dsimp only [st1]; split <;> rfl
  have hAct1 : actionApplies g st1 s l k = true := by
    rw [actionApplies_eq_of_options g st1 e.state s l k hSt1Opt]
    exact hAct
  have hNotAct : (!actionApplies g st1 s l k) = false := by simp [hAct1]
  have hStEq : (checkLink g k (e, al) (sid, l)).1.state = st1 := by
    unfold checkLink
    simp only [Id.run, pure, hFound, hNotSkip, Bool.false_eq_true, ↓reduceIte,
      show actionApplies g (if s.current != l.index || s.attached == 0 then
        { e.state with sessions := e.state.sessions.map fun ss =>
            if ss.id == sid then noteLink ss l.index k else ss }
        else e.state) s l k = true from hAct1,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl
  change Hooks.forLink (checkLink g k (e, al) (sid, l)).1.state (bytes ("alert-" ++ k.name)) sid l ∈
    (checkLink g k (e, al) (sid, l)).1.events
  rw [hStEq]
  unfold checkLink
  simp only [Id.run, pure, hFound, hNotSkip, Bool.false_eq_true, ↓reduceIte,
    show actionApplies g (if s.current != l.index || s.attached == 0 then
      { e.state with sessions := e.state.sessions.map fun ss =>
          if ss.id == sid then noteLink ss l.index k else ss }
      else e.state) s l k = true from hAct1,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  by_cases hAl : al.contains sid = true
  · simp only [hAl, ↓reduceIte, List.mem_append, List.mem_singleton]
    exact Or.inr rfl
  · simp only [hAl, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton]
    exact Or.inr rfl

theorem foldl_checkLink_emits_event (g : Given) (k : Kind) (rows : List (Nat × Winlink))
    (e : Effect) (al : List Nat) (sid : Nat) (l : Winlink) (s : Session)
    (hFound : sessionById e.state sid = some s)
    (hMem : (sid, l) ∈ rows)
    (hUniq : ∀ r ∈ rows, r.1 = sid → r.2.index = l.index → r.2 = l)
    (hFresh : k = .bell ∨ hasBit (mask s l.index) k = false)
    (hAct : actionApplies g e.state s l k = true) :
    ∃ stSnap, stSnap.options = e.state.options ∧
      Hooks.forLink stSnap (bytes ("alert-" ++ k.name)) sid l ∈ (rows.foldl (checkLink g k) (e, al)).1.events := by
  induction rows generalizing e al s with
  | nil => cases hMem
  | cons row rest ih =>
    simp only [List.foldl_cons]
    by_cases hHit : row.1 = sid ∧ row.2.index = l.index
    · have hRowL : row.2 = l := hUniq row (List.mem_cons_self ..) hHit.1 hHit.2
      have hRowEq : row = (sid, l) := Prod.ext hHit.1 hRowL
      subst hRowEq
      obtain ⟨hOpt1, hEv1⟩ := checkLink_emits_when_eligible g k e al sid l s hFound hFresh hAct
      exact ⟨(checkLink g k (e, al) (sid, l)).1.state, hOpt1,
        foldl_checkLink_events_mono g k rest _ _ hEv1⟩
    · have hMemRest : (sid, l) ∈ rest := by
        rcases List.mem_cons.mp hMem with hEq | hIn
        · exact (hHit ⟨congrArg Prod.fst hEq.symm, congrArg (Winlink.index ∘ Prod.snd) hEq.symm⟩).elim
        · exact hIn
      have hOr : sid ≠ row.1 ∨ l.index ≠ row.2.index := by
        by_cases h1 : sid = row.1
        · exact Or.inr (fun h2 => hHit ⟨h1.symm, h2.symm⟩)
        · exact Or.inl h1
      obtain ⟨s1, hF1, hId1, hCur1, hAtt1, hLnk1, hOther1, _, _⟩ :=
        checkLink_mask g k (e, al) row sid s hFound
      have hMask1 : mask s1 l.index = mask s l.index := hOther1 l.index hOr
      have hOpt1 : (checkLink g k (e, al) row).1.state.options = e.state.options :=
        checkLink_options g k (e, al) row
      have hFresh1 : k = .bell ∨ hasBit (mask s1 l.index) k = false := by
        rw [hMask1]; exact hFresh
      have hAct1 : actionApplies g (checkLink g k (e, al) row).1.state s1 l k = true := by
        unfold actionApplies at hAct ⊢
        rw [show optionNumber g (checkLink g k (e, al) row).1.state (.session s1.id) (k.name ++ "-action") =
            optionNumber g e.state (.session s.id) (k.name ++ "-action") by
          unfold optionNumber; rw [hOpt1, hId1]]
        rw [hCur1]
        exact hAct
      obtain ⟨stSnap, hOptSnap, hEvSnap⟩ :=
        ih (checkLink g k (e, al) row).1 (checkLink g k (e, al) row).2 s1 hF1 hMemRest
          (fun r hr => hUniq r (List.mem_cons_of_mem row hr)) hFresh1 hAct1
      exact ⟨stSnap, hOptSnap.trans hOpt1, hEvSnap⟩

theorem hasBit_or_self (m : Nat) (k : Kind) : hasBit (m ||| k.bit) k = true := by
  have h1 : (m ||| k.bit) &&& k.bit = (m &&& k.bit) ||| (k.bit &&& k.bit) :=
    Nat.and_or_distrib_right m k.bit k.bit
  have h2 : k.bit &&& k.bit = k.bit := Nat.and_self k.bit
  cases k with
  | bell =>
    unfold hasBit
    rw [h1, h2]
    have hPos : (m &&& 1) ||| 1 ≠ 0 := by
      intro h0
      have hBit := congrArg (fun n => Nat.testBit n 0) h0
      simp at hBit
    simp [Kind.bit, hPos]
  | activity =>
    unfold hasBit
    rw [h1, h2]
    have hPos : (m &&& 2) ||| 2 ≠ 0 := by
      intro h0
      have hBit := congrArg (fun n => Nat.testBit n 1) h0
      have h21 : Nat.testBit 2 1 = true := by decide
      simp [h21] at hBit
    simp [Kind.bit, hPos]
  | silence =>
    unfold hasBit
    rw [h1, h2]
    have hPos : (m &&& 4) ||| 4 ≠ 0 := by
      intro h0
      have hBit := congrArg (fun n => Nat.testBit n 2) h0
      have h42 : Nat.testBit 4 2 = true := by decide
      simp [h42] at hBit
    simp [Kind.bit, hPos]

theorem session_link_unique_index (st : State) (wf : WellFormed st) (s : Session) (l1 l2 : Winlink)
    (hS : s ∈ st.sessions) (h1 : l1 ∈ s.links) (h2 : l2 ∈ s.links) (hIdx : l1.index = l2.index) :
    l1 = l2 := by
  have hOrd : s.links.Pairwise (fun a b => a.index < b.index) := (wf.sessionsValid s hS).linkOrder
  have hGen : ∀ (ls : List Winlink), ls.Pairwise (fun a b => a.index < b.index) →
      ∀ a ∈ ls, ∀ b ∈ ls, a.index = b.index → a = b := by
    intro ls
    induction ls with
    | nil => intro _ a ha; cases ha
    | cons x xs ih =>
      intro hpw a ha b hb hab
      rw [List.pairwise_cons] at hpw
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · have hlt := hpw.1 b hb'; omega
      · have hlt := hpw.1 a ha'; omega
      · exact ih hpw.2 a ha' b hb' hab
  exact hGen s.links hOrd l1 h1 l2 h2 hIdx

theorem sessionById_unique (st : State) (wf : WellFormed st) (s1 s2 : Session)
    (h1 : s1 ∈ st.sessions) (h2 : s2 ∈ st.sessions) (hId : s1.id = s2.id) :
    s1 = s2 := by
  have hNodup : (st.sessions.map Session.id).Nodup := wf.sessionIds
  have hGen : ∀ (ss : List Session), (ss.map Session.id).Nodup →
      ∀ a ∈ ss, ∀ b ∈ ss, a.id = b.id → a = b := by
    intro ss
    induction ss with
    | nil => intro _ a ha; cases ha
    | cons x xs ih =>
      intro hnd a ha b hb hab
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (hab ▸ List.mem_map_of_mem hb')).elim
      · exact (hnd.1 (hab.symm ▸ List.mem_map_of_mem ha')).elim
      · exact ih hnd.2 a ha' b hb' hab
  exact hGen st.sessions hNodup s1 h1 s2 h2 hId

theorem sessionById_of_mem (st : State) (wf : WellFormed st) (s : Session) (hS : s ∈ st.sessions) :
    sessionById st s.id = some s := by
  unfold sessionById
  cases hF : st.sessions.find? (·.id == s.id) with
  | none =>
    have hAll := List.find?_eq_none.mp hF s hS
    simp at hAll
  | some s0 =>
    have hMem := List.mem_of_find?_eq_some hF
    have hEq : s0.id = s.id := by simpa using List.find?_some hF
    rw [sessionById_unique st wf s0 s hMem hS hEq]

theorem deliver_two_sessions_marks_both_and_emits_hooks (g : Given) (st : State) (timers : Timers)
    (pane : Nat) (k : Kind) (hk : k = .bell ∨ k = .activity)
    (win : Window) (pn : Pane)
    (s1 s2 : Session) (l1 l2 : Winlink)
    (wf : WellFormed st) (hPane : paneById st pane = some (win, pn))
    (hNoPend : timers.pending.lookup win.id = none)
    (hMon : monitored g st win.id k = true)
    (hS1 : s1 ∈ st.sessions) (hS2 : s2 ∈ st.sessions) (hNe : s1.id ≠ s2.id)
    (hL1 : l1 ∈ s1.links) (hL1W : l1.window = win.id)
    (hL2 : l2 ∈ s2.links) (hL2W : l2.window = win.id) :
    ∃ e, deliver g st timers (paneInput pane k) = some e ∧
      WellFormed e.state ∧
      (∃ s1', sessionById e.state s1.id = some s1' ∧
        ((s1.current ≠ l1.index ∨ s1.attached = 0) →
          mask s1' l1.index = mask s1 l1.index ||| k.bit ∧ hasBit (mask s1' l1.index) k = true)) ∧
      (∃ s2', sessionById e.state s2.id = some s2' ∧
        ((s2.current ≠ l2.index ∨ s2.attached = 0) →
          mask s2' l2.index = mask s2 l2.index ||| k.bit ∧ hasBit (mask s2' l2.index) k = true)) ∧
      ((k = .bell ∨ hasBit (mask s1 l1.index) k = false) → actionApplies g st s1 l1 k = true →
        ∃ st1, st1.options = st.options ∧ Hooks.forLink st1 (bytes ("alert-" ++ k.name)) s1.id l1 ∈ e.events) ∧
      ((k = .bell ∨ hasBit (mask s2 l2.index) k = false) → actionApplies g st s2 l2 k = true →
        ∃ st2, st2.options = st.options ∧ Hooks.forLink st2 (bytes ("alert-" ++ k.name)) s2.id l2 ∈ e.events) := by
  have _ := hNe
  obtain ⟨e, hDel, hWfE, hOptE, hMasks⟩ :=
    deliver_pane_linkAlerts g st timers pane k hk win pn wf hPane hNoPend hMon
  have hF1 := sessionById_of_mem st wf s1 hS1
  have hF2 := sessionById_of_mem st wf s2 hS2
  obtain ⟨s1', hF1', _, _, _, _, hM1⟩ := hMasks s1.id s1 hF1
  obtain ⟨s2', hF2', _, _, _, _, hM2⟩ := hMasks s2.id s2 hF2
  have hEmit : ∀ (s : Session) (l : Winlink),
      s ∈ st.sessions → l ∈ s.links → l.window = win.id →
      (k = .bell ∨ hasBit (mask s l.index) k = false) → actionApplies g st s l k = true →
      ∃ stSnap, stSnap.options = st.options ∧ Hooks.forLink stSnap (bytes ("alert-" ++ k.name)) s.id l ∈ e.events := by
    intro s l hS hL hLW hFresh hAct
    let init : Effect := ⟨st, refreshLinks st timers, [], []⟩
    have hDelEq : deliver g st timers (paneInput pane k) = atPane g init pane k := by
      rcases hk with rfl | rfl <;> rfl
    let st1 : State := if k == .activity then noteActivity st win.id (refreshLinks st timers).now else st
    have hAtEq : atPane g init pane k =
        some (enqueue g (panePayload g { init with state := st1 } pane win.id ("pane-" ++ k.name)) win.id k) := by
      unfold atPane
      simp only [init, hPane, Bind.bind, Option.bind]
      rcases hk with rfl | rfl <;> rfl
    have hEeq : e = enqueue g (panePayload g { init with state := st1 } pane win.id ("pane-" ++ k.name)) win.id k := by
      have hBoth := hDel.symm.trans (hDelEq.trans hAtEq)
      exact Option.some.inj hBoth
    rw [hEeq]
    let e1 := panePayload g { init with state := st1 } pane win.id ("pane-" ++ k.name)
    have hSt1Opt : st1.options = st.options := by dsimp only [st1]; split <;> rfl
    have hMon1 : monitored g e1.state win.id k = true := by
      rw [monitored_eq_of_options g e1.state st win.id k hSt1Opt]; exact hMon
    unfold enqueue
    dsimp only
    let tsR := resetTimer g e1.state e1.timers win.id
    have hLookupR : tsR.pending.lookup win.id = none := by
      have hGen : ∀ (ps : List (Nat × Nat)), ps.lookup win.id = none →
          (ps.map fun (id, flags) => (id, if id == win.id then flags &&& 3 else flags)).lookup win.id = none := by
        intro ps
        induction ps with
        | nil => intro _; rfl
        | cons pair rest ih =>
          obtain ⟨id, fl⟩ := pair
          intro hL
          simp only [List.map_cons, List.lookup_cons] at hL ⊢
          by_cases hEq : win.id = id
          · subst hEq; simp at hL
          · have hne : (win.id == id) = false := by simp [hEq]
            simp only [hne] at hL ⊢
            exact ih hL
      exact hGen timers.pending hNoPend
    have hPendEq : (((win.id, (tsR.pending.lookup win.id).getD 0 ||| k.bit) ::
        tsR.pending.filter (·.1 != win.id)).lookup win.id).getD 0 = k.bit := by
      rw [hLookupR]; simp
    let e2 : Effect := { e1 with timers := { tsR with
      pending := (win.id, (tsR.pending.lookup win.id).getD 0 ||| k.bit) :: tsR.pending.filter (·.1 != win.id) } }
    have hMon2 : monitored g e2.state win.id k = true := hMon1
    have hStepCW : checkWindow g e2 win.id =
        ((e2.timers.links.filter (fun (_, link) => link.window == win.id)).foldl (checkLink g k) (e2, [])).1 := by
      unfold checkWindow
      rw [hPendEq]
      rcases hk with rfl | rfl
      · have hb1 : hasBit Kind.bell.bit .bell = true := rfl
        have hb2 : hasBit Kind.bell.bit .activity = false := rfl
        have hb3 : hasBit Kind.bell.bit .silence = false := rfl
        simp only [List.foldl_cons, List.foldl_nil, hb1, hb2, hb3, hMon2, Bool.and_true,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      · have hb1 : hasBit Kind.activity.bit .bell = false := rfl
        have hb2 : hasBit Kind.activity.bit .activity = true := rfl
        have hb3 : hasBit Kind.activity.bit .silence = false := rfl
        simp only [List.foldl_cons, List.foldl_nil, hb1, hb2, hb3, hMon2, Bool.and_true,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have hMonEnq : monitored g e1.state win.id k = true := hMon1
    change ∃ stSnap, stSnap.options = st.options ∧
      Hooks.forLink stSnap (bytes ("alert-" ++ k.name)) s.id l ∈
        (if monitored g e1.state win.id k = true then
          let effect := checkWindow g e2 win.id
          let scheduled := effect.timers.scheduled.filter (· != win.id)
          let timers := { effect.timers with pending := tsR.pending.filter (·.1 != win.id), scheduled }
          { effect with timers }
        else e2).events
    rw [if_pos hMonEnq]
    change ∃ stSnap, stSnap.options = st.options ∧
      Hooks.forLink stSnap (bytes ("alert-" ++ k.name)) s.id l ∈ (checkWindow g e2 win.id).events
    rw [hStepCW]
    have hS1Found : ∃ s1s, sessionById e2.state s.id = some s1s ∧
        s1s.id = s.id ∧ s1s.current = s.current ∧ s1s.linkAlerts = s.linkAlerts := by
      change ∃ s1s, sessionById st1 s.id = some s1s ∧ _
      dsimp only [st1]
      by_cases hKA : (k == .activity) = true
      · simp only [hKA, ↓reduceIte]
        have hF := sessionById_of_mem st wf s hS
        unfold noteActivity
        rw [sessionById_map_id st _ s.id (fun ss => by split <;> rfl), hF]
        simp only [Option.map_some]
        refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> (split <;> rfl)
      · simp only [hKA, Bool.false_eq_true, ↓reduceIte]
        exact ⟨s, sessionById_of_mem st wf s hS, rfl, rfl, rfl⟩
    obtain ⟨s1s, hF1s, hId1s, hCur1s, hLA1s⟩ := hS1Found
    have hMemLinks : (s.id, l) ∈ e2.timers.links.filter (fun (_, link) => link.window == win.id) := by
      apply List.mem_filter.mpr
      refine ⟨?_, by simp [hLW]⟩
      change (s.id, l) ∈ (refreshLinks st timers).links
      exact (refreshLinks_mem st timers s.id l).mpr ⟨s, hS, rfl, hL⟩
    have hUniq : ∀ r ∈ e2.timers.links.filter (fun (_, link) => link.window == win.id),
        r.1 = s.id → r.2.index = l.index → r.2 = l := by
      intro r hr hr1 hr2
      have hInRef : (r.1, r.2) ∈ (refreshLinks st timers).links := (List.mem_filter.mp hr).1
      obtain ⟨sr, hSrMem, hSrId, hRLink⟩ := (refreshLinks_mem st timers r.1 r.2).mp hInRef
      have hSrEq : sr = s := sessionById_unique st wf sr s hSrMem hS (hSrId.trans hr1)
      subst hSrEq
      exact session_link_unique_index st wf sr r.2 l hS hRLink hL hr2
    have hFresh1 : k = .bell ∨ hasBit (mask s1s l.index) k = false := by
      have hM : mask s1s l.index = mask s l.index := by unfold mask; rw [hLA1s]
      rw [hM]; exact hFresh
    have hAct1 : actionApplies g e2.state s1s l k = true := by
      unfold actionApplies at hAct ⊢
      have hOptEq : optionNumber g e2.state (.session s1s.id) (k.name ++ "-action") =
          optionNumber g st (.session s.id) (k.name ++ "-action") := by
        unfold optionNumber; dsimp only [e2, e1, panePayload]; rw [hId1s, hSt1Opt]
      rw [hOptEq, hCur1s]; exact hAct
    obtain ⟨stSnap, hSnapOpt, hSnapMem⟩ :=
      foldl_checkLink_emits_event g k _ e2 [] s.id l s1s hF1s hMemLinks hUniq hFresh1 hAct1
    exact ⟨stSnap, hSnapOpt.trans hSt1Opt, hSnapMem⟩
  refine ⟨e, hDel, hWfE, ⟨s1', hF1', ?_⟩, ⟨s2', hF2', ?_⟩, hEmit s1 l1 hS1 hL1 hL1W, hEmit s2 l2 hS2 hL2 hL2W⟩
  · intro hElig
    have hAny : s1.links.any (fun l => l.window == win.id && l.index == l1.index) = true :=
      List.any_eq_true.mpr ⟨l1, hL1, by simp [hL1W]⟩
    have hCond : (s1.current != l1.index || s1.attached == 0) = true := by
      rcases hElig with hC | hA
      · simp [hC]
      · simp [hA]
    have hEq := hM1 l1.index
    simp only [hAny, hCond, Bool.and_self, ↓reduceIte] at hEq
    exact ⟨hEq, hEq ▸ hasBit_or_self _ k⟩
  · intro hElig
    have hAny : s2.links.any (fun l => l.window == win.id && l.index == l2.index) = true :=
      List.any_eq_true.mpr ⟨l2, hL2, by simp [hL2W]⟩
    have hCond : (s2.current != l2.index || s2.attached == 0) = true := by
      rcases hElig with hC | hA
      · simp [hC]
      · simp [hA]
    have hEq := hM2 l2.index
    simp only [hAny, hCond, Bool.and_self, ↓reduceIte] at hEq
    exact ⟨hEq, hEq ▸ hasBit_or_self _ k⟩

theorem resetTimer_zero_drops_deadline_and_pending (g : Given) (st : State) (timers : Timers) (wid : Nat)
    (hZero : optionNumber g st (.window wid) "monitor-silence" = 0) :
    let ts' := resetTimer g st timers wid
    (∀ d ∈ ts'.deadlines, d.1 ≠ wid) ∧
    (ts'.pending.lookup wid).getD 0 &&& 4 = 0 := by
  have hToNat : (optionNumber g st (.window wid) "monitor-silence").toNat = 0 := by
    rw [hZero]; rfl
  constructor
  · intro d hd
    unfold resetTimer at hd
    simp only [hToNat, beq_self_eq_true, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq] at hd
    exact hd.2
  · unfold resetTimer
    dsimp only
    have hGen : ∀ (ps : List (Nat × Nat)),
        ((ps.map fun (id, flags) => (id, if id == wid then flags &&& 3 else flags)).lookup wid).getD 0 &&& 4 = 0 := by
      intro ps
      induction ps with
      | nil => simp
      | cons pair rest ih =>
        obtain ⟨id, fl⟩ := pair
        simp only [List.map_cons, List.lookup_cons]
        by_cases hEq : wid = id
        · subst hEq
          simp only [beq_self_eq_true, ↓reduceIte, Option.getD_some]
          rw [Nat.and_assoc]
          have h34 : (3 : Nat) &&& 4 = 0 := rfl
          rw [h34]
          simp
        · have hne : (wid == id) = false := by simp [hEq]
          simp only [hne]
          exact ih
    exact hGen timers.pending

theorem mem_takeWhile_mem {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (h : x ∈ xs.takeWhile p) : x ∈ xs := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    simp only [List.takeWhile_cons] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (ih hx)
    · cases h

theorem advanceDeadlines_no_wid (g : Given) (wid limit fuel : Nat) (e : Effect)
    (wf : WellFormed e.state)
    (hNoDead : ∀ d ∈ e.timers.deadlines, d.1 ≠ wid)
    (hLinksOk : ∀ r ∈ e.timers.links, ∀ s, sessionById e.state r.1 = some s → r.2 ∈ s.links)
    (hNoEv : ∀ ev ∈ e.events, ev.target.window ≠ some wid) :
    let e' := advanceDeadlines g limit fuel e
    WellFormed e'.state ∧
    (∀ d ∈ e'.timers.deadlines, d.1 ≠ wid) ∧
    (∀ ev ∈ e'.events, ev.target.window ≠ some wid) ∧
    (∀ sid s, sessionById e.state sid = some s →
      ∃ s', sessionById e'.state sid = some s' ∧
        s'.id = s.id ∧ s'.links = s.links ∧
        ∀ j l, linkAt s j = some l → l.window = wid → mask s' j = mask s j) := by
  induction fuel generalizing e with
  | zero =>
    refine ⟨wf, hNoDead, hNoEv, fun sid s hF => ⟨s, hF, rfl, rfl, fun _ _ _ _ => rfl⟩⟩
  | succ n ih =>
    unfold advanceDeadlines
    dsimp only
    let due := (e.timers.deadlines.filter (·.2 ≤ limit)).mergeSort (fun a b => a.2 ≤ b.2)
    cases hHead : due.head? with
    | none =>
      refine ⟨wf, hNoDead, hNoEv, fun sid s hF => ⟨s, hF, rfl, rfl, fun _ _ _ _ => rfl⟩⟩
    | some pair =>
      obtain ⟨_, deadline⟩ := pair
      let windows := (due.takeWhile (·.2 == deadline)).map Prod.fst
      have hWinNe : ∀ w ∈ windows, w ≠ wid := by
        intro w hw
        obtain ⟨p, hpMem, rfl⟩ := List.mem_map.mp hw
        have hpDue : p ∈ due := mem_takeWhile_mem _ _ p hpMem
        have hpFilt : p ∈ e.timers.deadlines.filter (·.2 ≤ limit) :=
          (List.mergeSort_perm _ _).mem_iff.mp hpDue
        exact hNoDead p (List.mem_filter.mp hpFilt).1
      let expire := fun (ef : Effect) (w : Nat) =>
        if (windowById ef.state w).isSome then enqueue g ef w .silence
        else { ef with timers := { ef.timers with deadlines := ef.timers.deadlines.filter (·.1 != w) } }
      have hStepOne : ∀ (ef : Effect) (w : Nat), w ≠ wid →
          WellFormed ef.state →
          (∀ d ∈ ef.timers.deadlines, d.1 ≠ wid) →
          (∀ r ∈ ef.timers.links, ∀ s, sessionById ef.state r.1 = some s → r.2 ∈ s.links) →
          (∀ ev ∈ ef.events, ev.target.window ≠ some wid) →
          WellFormed (expire ef w).state ∧
          (∀ d ∈ (expire ef w).timers.deadlines, d.1 ≠ wid) ∧
          (∀ r ∈ (expire ef w).timers.links, ∀ s, sessionById (expire ef w).state r.1 = some s → r.2 ∈ s.links) ∧
          (∀ ev ∈ (expire ef w).events, ev.target.window ≠ some wid) ∧
          (∀ sid s, sessionById ef.state sid = some s →
            ∃ s', sessionById (expire ef w).state sid = some s' ∧
              s'.id = s.id ∧ s'.links = s.links ∧
              ∀ j l, linkAt s j = some l → l.window = wid → mask s' j = mask s j) := by
        intro ef w hWne hWfEf hDeadEf hLnkEf hEvEf
        dsimp only [expire]
        by_cases hSome : (windowById ef.state w).isSome = true
        · simp only [hSome, ↓reduceIte]
          have hDeadR : ∀ d ∈ (resetTimer g ef.state ef.timers w).deadlines, d.1 ≠ wid := by
            intro d hd
            unfold resetTimer at hd
            dsimp only at hd
            split at hd
            · exact hDeadEf d (List.mem_filter.mp hd).1
            · rcases List.mem_append.mp hd with hIn | hNew
              · exact hDeadEf d (List.mem_filter.mp hIn).1
              · rw [List.mem_singleton.mp hNew]; exact hWne
          have hCheckOne : ∀ (kk : Kind) (rows : List (Nat × Winlink)) (acc : Effect × List Nat),
              (∀ r ∈ rows, r.2.window = w) →
              (∀ r ∈ rows, r ∈ acc.1.timers.links) →
              WellFormed acc.1.state →
              (∀ d ∈ acc.1.timers.deadlines, d.1 ≠ wid) →
              (∀ r ∈ acc.1.timers.links, ∀ s, sessionById acc.1.state r.1 = some s → r.2 ∈ s.links) →
              (∀ ev ∈ acc.1.events, ev.target.window ≠ some wid) →
              let res := (rows.foldl (checkLink g kk) acc).1
              WellFormed res.state ∧
              (∀ d ∈ res.timers.deadlines, d.1 ≠ wid) ∧
              (∀ r ∈ res.timers.links, ∀ s, sessionById res.state r.1 = some s → r.2 ∈ s.links) ∧
              (∀ ev ∈ res.events, ev.target.window ≠ some wid) ∧
              (∀ sid s, sessionById acc.1.state sid = some s →
                ∃ s', sessionById res.state sid = some s' ∧
                  s'.id = s.id ∧ s'.links = s.links ∧
                  ∀ j l, linkAt s j = some l → l.window = wid → mask s' j = mask s j) := by
            intro kk rows
            induction rows with
            | nil =>
              intro acc _ _ hW hD hL hE
              exact ⟨hW, hD, hL, hE, fun sid s hF => ⟨s, hF, rfl, rfl, fun _ _ _ _ => rfl⟩⟩
            | cons row rs ihR =>
              intro acc hRW hRIn hW hD hL hE
              have hRowW : row.2.window = w := hRW row (List.mem_cons_self ..)
              have hRowInT : row ∈ acc.1.timers.links := hRIn row (List.mem_cons_self ..)
              have hT1 : (checkLink g kk acc row).1.timers = acc.1.timers := by
                obtain ⟨a, b⟩ := acc; unfold checkLink; simp only [Id.run, pure]
                repeat' split
                all_goals rfl
              have hW1 : WellFormed (checkLink g kk acc row).1.state :=
                (shape_wellFormed _).mp ((checkLink_shape g kk acc row).symm ▸ (shape_wellFormed acc.1.state).mpr hW)
              have hD1 : ∀ d ∈ (checkLink g kk acc row).1.timers.deadlines, d.1 ≠ wid := by
                rw [hT1]; exact hD
              have hL1 : ∀ r ∈ (checkLink g kk acc row).1.timers.links, ∀ s,
                  sessionById (checkLink g kk acc row).1.state r.1 = some s → r.2 ∈ s.links := by
                rw [hT1]
                intro r hr s hFs
                cases hOld : sessionById acc.1.state r.1 with
                | none =>
                  have hNone : sessionById (checkLink g kk acc row).1.state r.1 = none := by
                    rw [checkLink_state_eq]
                    cases sessionById acc.1.state row.1 with
                    | none => exact hOld
                    | some sr =>
                      by_cases hSk : (kk != .bell && hasBit (mask sr row.2.index) kk) = true
                      · simp only [hSk, ↓reduceIte]; exact hOld
                      · simp only [hSk, Bool.false_eq_true, ↓reduceIte]
                        by_cases hEd : (sr.current != row.2.index || sr.attached == 0) = true
                        · simp only [hEd, ↓reduceIte]
                          rw [sessionById_map_id acc.1.state _ r.1 (fun ss => by by_cases h : (ss.id == row.1) = true <;> simp [h, noteLink]), hOld]
                          rfl
                        · simp only [hEd, Bool.false_eq_true, ↓reduceIte]; exact hOld
                  rw [hNone] at hFs; cases hFs
                | some sOld =>
                  obtain ⟨s', hF', _, _, _, hLnk', _, _, _⟩ := checkLink_mask g kk acc row r.1 sOld hOld
                  rw [hF'] at hFs; injection hFs with hEq; subst hEq
                  rw [hLnk']; exact hL r hr sOld hOld
              have hE1 : ∀ ev ∈ (checkLink g kk acc row).1.events, ev.target.window ≠ some wid := by
                intro ev hev
                rcases checkLink_events_mem g kk acc.1 acc.2 row ev hev with hOld | hNew
                · exact hE ev hOld
                · rw [hNew]
                  unfold Hooks.forLink
                  dsimp only
                  cases sessionById (checkLink g kk acc row).1.state row.1 with
                  | none => simp
                  | some sr =>
                    simp only [Option.map_some, Option.getD_some, Sessions.fromLink, hRowW, ne_eq, Option.some.injEq]
                    exact hWne
              obtain ⟨hW2, hD2, hL2, hE2, hM2⟩ :=
                ihR (checkLink g kk acc row) (fun r hr => hRW r (List.mem_cons_of_mem row hr))
                  (fun r hr => hT1.symm ▸ hRIn r (List.mem_cons_of_mem row hr)) hW1 hD1 hL1 hE1
              refine ⟨hW2, hD2, hL2, hE2, fun sid s hF => ?_⟩
              obtain ⟨s1, hF1, hId1, _, _, hLnk1, hOther1, _, _⟩ := checkLink_mask g kk acc row sid s hF
              obtain ⟨s2, hF2, hId2, hLnk2, hM2s⟩ := hM2 sid s1 hF1
              refine ⟨s2, hF2, hId2.trans hId1, hLnk2.trans hLnk1, fun j l hAt hLW => ?_⟩
              have hAt1 : linkAt s1 j = some l := by unfold linkAt; rw [hLnk1]; exact hAt
              have hStep2 := hM2s j l hAt1 hLW
              rw [hStep2]
              by_cases hSidEq : sid = row.1
              · have hOr : sid ≠ row.1 ∨ j ≠ row.2.index := by
                  right
                  intro hJeq
                  have hRowL : row.2 ∈ s.links := hL row hRowInT s (hSidEq ▸ hF)
                  have hLMem : l ∈ s.links := List.mem_of_find?_eq_some hAt
                  have hLIdx : l.index = j := by simpa using List.find?_some hAt
                  have hSMem : s ∈ acc.1.state.sessions := List.mem_of_find?_eq_some hF
                  have hSame := session_link_unique_index acc.1.state hW s l row.2 hSMem hLMem hRowL (hLIdx.trans hJeq)
                  rw [hSame, hRowW] at hLW
                  exact hWne hLW
                exact hOther1 j hOr
              · exact hOther1 j (Or.inl hSidEq)
          unfold enqueue
          dsimp only
          let tsR := resetTimer g ef.state ef.timers w
          let ef1 : Effect := { ef with timers := { tsR with
            pending := (w, (tsR.pending.lookup w).getD 0 ||| Kind.silence.bit) :: tsR.pending.filter (·.1 != w) } }
          by_cases hMonW : monitored g ef1.state w .silence = true
          · have hMonW' : monitored g ef.state w .silence = true := hMonW
            simp only [hMonW', ↓reduceIte]
            have hFoldK : ∀ (ks : List Kind) (flags : Nat) (ef0 : Effect),
                ef0.timers.links = ef1.timers.links →
                WellFormed ef0.state →
                (∀ d ∈ ef0.timers.deadlines, d.1 ≠ wid) →
                (∀ r ∈ ef0.timers.links, ∀ s, sessionById ef0.state r.1 = some s → r.2 ∈ s.links) →
                (∀ ev ∈ ef0.events, ev.target.window ≠ some wid) →
                let links := ef1.timers.links.filter (fun (_, link) => link.window == w)
                let res := ks.foldl (fun e kind =>
                  if hasBit flags kind && monitored g e.state w kind then
                    (links.foldl (checkLink g kind) (e, [])).1 else e) ef0
                WellFormed res.state ∧
                (∀ d ∈ res.timers.deadlines, d.1 ≠ wid) ∧
                (∀ r ∈ res.timers.links, ∀ s, sessionById res.state r.1 = some s → r.2 ∈ s.links) ∧
                (∀ ev ∈ res.events, ev.target.window ≠ some wid) ∧
                (∀ sid s, sessionById ef0.state sid = some s →
                  ∃ s', sessionById res.state sid = some s' ∧
                    s'.id = s.id ∧ s'.links = s.links ∧
                    ∀ j l, linkAt s j = some l → l.window = wid → mask s' j = mask s j) := by
              intro ks flags
              induction ks with
              | nil =>
                intro ef0 _ hW hD hL hE
                exact ⟨hW, hD, hL, hE, fun sid s hF => ⟨s, hF, rfl, rfl, fun _ _ _ _ => rfl⟩⟩
              | cons kk ks' ihK =>
                intro ef0 hLnkEq hW hD hL hE
                simp only [List.foldl_cons]
                by_cases hC : (hasBit flags kk && monitored g ef0.state w kk) = true
                · simp only [hC, ↓reduceIte]
                  have hRowIn0 : ∀ r ∈ ef1.timers.links.filter (fun (_, link) => link.window == w), r ∈ ef0.timers.links := by
                    intro r hr; rw [hLnkEq]; exact (List.mem_filter.mp hr).1
                  have hLnkPres : ((ef1.timers.links.filter (fun (_, link) => link.window == w)).foldl (checkLink g kk) (ef0, [])).1.timers.links = ef1.timers.links := by
                    have hGenL : ∀ (rs : List (Nat × Winlink)) (acc : Effect × List Nat),
                        (rs.foldl (checkLink g kk) acc).1.timers = acc.1.timers := by
                      intro rs
                      induction rs with
                      | nil => intro acc; rfl
                      | cons r rr ihRR =>
                        intro acc
                        have hOne : (checkLink g kk acc r).1.timers = acc.1.timers := by
                          obtain ⟨a, b⟩ := acc; unfold checkLink; simp only [Id.run, pure]
                          repeat' split
                          all_goals rfl
                        exact (ihRR _).trans hOne
                    rw [hGenL, hLnkEq]
                  obtain ⟨hW1, hD1, hL1, hE1, hM1⟩ :=
                    hCheckOne kk (ef1.timers.links.filter (fun (_, link) => link.window == w)) (ef0, [])
                      (fun r hr => by simpa using (List.mem_filter.mp hr).2) hRowIn0 hW hD hL hE
                  obtain ⟨hW2, hD2, hL2, hE2, hM2⟩ := ihK _ hLnkPres hW1 hD1 hL1 hE1
                  refine ⟨hW2, hD2, hL2, hE2, fun sid s hF => ?_⟩
                  obtain ⟨s1, hF1, hId1, hLnk1, hM1s⟩ := hM1 sid s hF
                  obtain ⟨s2, hF2, hId2, hLnk2, hM2s⟩ := hM2 sid s1 hF1
                  refine ⟨s2, hF2, hId2.trans hId1, hLnk2.trans hLnk1, fun j l hAt hLW => ?_⟩
                  have hAt1 : linkAt s1 j = some l := by unfold linkAt; rw [hLnk1]; exact hAt
                  exact (hM2s j l hAt1 hLW).trans (hM1s j l hAt hLW)
                · simp only [hC, Bool.false_eq_true, ↓reduceIte]
                  exact ihK ef0 hLnkEq hW hD hL hE
            have hLnkEf1 : ∀ r ∈ ef1.timers.links, ∀ s, sessionById ef1.state r.1 = some s → r.2 ∈ s.links := hLnkEf
            exact hFoldK [.bell, .activity, .silence] ((ef1.timers.pending.lookup w).getD 0) ef1 rfl hWfEf hDeadR hLnkEf1 hEvEf
          · have hMonW' : monitored g ef.state w .silence = false := by
              cases hM : monitored g ef.state w .silence
              · rfl
              · exact (hMonW hM).elim
            simp only [hMonW', Bool.false_eq_true, ↓reduceIte]
            exact ⟨hWfEf, hDeadR, hLnkEf, hEvEf, fun sid s hF => ⟨s, hF, rfl, rfl, fun _ _ _ _ => rfl⟩⟩
        · simp only [hSome, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hWfEf, fun d hd => hDeadEf d (List.mem_filter.mp hd).1, hLnkEf, hEvEf,
            fun sid s hF => ⟨s, hF, rfl, rfl, fun _ _ _ _ => rfl⟩⟩
      have hFoldW : ∀ (ws : List Nat) (ef : Effect),
          (∀ w ∈ ws, w ≠ wid) →
          WellFormed ef.state →
          (∀ d ∈ ef.timers.deadlines, d.1 ≠ wid) →
          (∀ r ∈ ef.timers.links, ∀ s, sessionById ef.state r.1 = some s → r.2 ∈ s.links) →
          (∀ ev ∈ ef.events, ev.target.window ≠ some wid) →
          let res := ws.foldl expire ef
          WellFormed res.state ∧
          (∀ d ∈ res.timers.deadlines, d.1 ≠ wid) ∧
          (∀ r ∈ res.timers.links, ∀ s, sessionById res.state r.1 = some s → r.2 ∈ s.links) ∧
          (∀ ev ∈ res.events, ev.target.window ≠ some wid) ∧
          (∀ sid s, sessionById ef.state sid = some s →
            ∃ s', sessionById res.state sid = some s' ∧
              s'.id = s.id ∧ s'.links = s.links ∧
              ∀ j l, linkAt s j = some l → l.window = wid → mask s' j = mask s j) := by
        intro ws
        induction ws with
        | nil =>
          intro ef _ hW hD hL hE
          exact ⟨hW, hD, hL, hE, fun sid s hF => ⟨s, hF, rfl, rfl, fun _ _ _ _ => rfl⟩⟩
        | cons w ws' ihW =>
          intro ef hWsNe hW hD hL hE
          simp only [List.foldl_cons]
          obtain ⟨hW1, hD1, hL1, hE1, hM1⟩ := hStepOne ef w (hWsNe w (List.mem_cons_self ..)) hW hD hL hE
          obtain ⟨hW2, hD2, hL2, hE2, hM2⟩ :=
            ihW (expire ef w) (fun x hx => hWsNe x (List.mem_cons_of_mem w hx)) hW1 hD1 hL1 hE1
          refine ⟨hW2, hD2, hL2, hE2, fun sid s hF => ?_⟩
          obtain ⟨s1, hF1, hId1, hLnk1, hM1s⟩ := hM1 sid s hF
          obtain ⟨s2, hF2, hId2, hLnk2, hM2s⟩ := hM2 sid s1 hF1
          refine ⟨s2, hF2, hId2.trans hId1, hLnk2.trans hLnk1, fun j l hAt hLW => ?_⟩
          have hAt1 : linkAt s1 j = some l := by unfold linkAt; rw [hLnk1]; exact hAt
          exact (hM2s j l hAt1 hLW).trans (hM1s j l hAt hLW)
      let eMid : Effect := { e with timers := { e.timers with now := max e.timers.now deadline } }
      obtain ⟨hWM, hDM, hLM, hEM, hMM⟩ := hFoldW windows eMid hWinNe wf hNoDead hLinksOk hNoEv
      obtain ⟨hWF, hDF, hEF, hMF⟩ := ih (windows.foldl expire eMid) hWM hDM hLM hEM
      refine ⟨hWF, hDF, hEF, fun sid s hF => ?_⟩
      obtain ⟨s1, hF1, hId1, hLnk1, hM1s⟩ := hMM sid s hF
      obtain ⟨s2, hF2, hId2, hLnk2, hM2s⟩ := hMF sid s1 hF1
      refine ⟨s2, hF2, hId2.trans hId1, hLnk2.trans hLnk1, fun j l hAt hLW => ?_⟩
      have hAt1 : linkAt s1 j = some l := by unfold linkAt; rw [hLnk1]; exact hAt
      exact (hM2s j l hAt1 hLW).trans (hM1s j l hAt hLW)

theorem monitor_silence_zero_drops_timer (g : Given) (st : State) (timers : Timers)
    (wid seconds : Nat)
    (wf : WellFormed st)
    (hZero : optionNumber g st (.window wid) "monitor-silence" = 0) :
    let ts' := resetTimer g st timers wid
    (∀ d ∈ ts'.deadlines, d.1 ≠ wid) ∧
    (ts'.pending.lookup wid).getD 0 &&& 4 = 0 ∧
    ∃ e, deliver g st ts' (.tick seconds) = some e ∧
      (∀ d ∈ e.timers.deadlines, d.1 ≠ wid) ∧
      (∀ ev ∈ e.events, ev.target.window ≠ some wid) ∧
      (∀ sid s, sessionById st sid = some s →
        ∃ s', sessionById e.state sid = some s' ∧
          ∀ j l, linkAt s j = some l → l.window = wid → mask s' j = mask s j) := by
  obtain ⟨hDead, hPend⟩ := resetTimer_zero_drops_deadline_and_pending g st timers wid hZero
  let ts' := resetTimer g st timers wid
  let init : Effect := ⟨st, refreshLinks st ts', [], []⟩
  have hLinksOk : ∀ r ∈ init.timers.links, ∀ s, sessionById st r.1 = some s → r.2 ∈ s.links := by
    intro r hr s hFs
    obtain ⟨s0, hS0Mem, hS0Id, hRLink⟩ := (refreshLinks_mem st ts' r.1 r.2).mp hr
    have hSMem : s ∈ st.sessions := List.mem_of_find?_eq_some hFs
    have hSId : s.id = r.1 := by simpa using List.find?_some hFs
    have hEq := sessionById_unique st wf s0 s hS0Mem hSMem (hS0Id.trans hSId.symm)
    rw [← hEq]; exact hRLink
  obtain ⟨_, hDF, hEF, hMF⟩ :=
    advanceDeadlines_no_wid g wid (init.timers.now + seconds) (seconds + 1) init wf hDead hLinksOk
      (fun _ h => nomatch h)
  refine ⟨hDead, hPend, advanceTime g init seconds, rfl, hDF, hEF, fun sid s hF => ?_⟩
  obtain ⟨s', hF', _, _, hM⟩ := hMF sid s hF
  exact ⟨s', hF', hM⟩

theorem alerts_clear_current_after_settle (g : Given) (st : State) (timers : Timers)
    (s : Session) (l : Winlink)
    (wf : WellFormed st)
    (hS : s ∈ st.sessions)
    (hSel : linkAt s s.current = some l)
    (hNoSched : timers.scheduled = [])
    (hCond : s.attached ≠ 0 ∨ monitored g st l.window .activity = false) :
    let e : Effect := ⟨st, timers, [], []⟩
    ∃ s' ∈ (settleSelections g (selectWindow g e l.window)).state.sessions,
      s'.id = s.id ∧ s'.current = s.current ∧ mask s' s'.current = 0 := by
  dsimp only
  let e : Effect := ⟨st, timers, [], []⟩
  let eSel := selectWindow g e l.window
  have hSelClear : ∃ sSel, sessionById eSel.state s.id = some sSel ∧
      sSel.id = s.id ∧ sSel.current = s.current ∧ sSel.attached = s.attached ∧
      mask sSel sSel.current = 0 := by
    have hMem : l ∈ s.links := List.mem_of_find?_eq_some hSel
    have hF := sessionById_of_mem st wf s hS
    unfold eSel selectWindow noteActivity clearWindow
    dsimp only
    rw [List.map_map, sessionById_map_id st _ s.id (fun ss => by dsimp only [Function.comp_def]; split <;> rfl), hF]
    simp only [Option.map_some, Function.comp_def]
    have hAny : (clearWindowLinks s l.window).links.any (·.window == l.window) = true :=
      List.any_eq_true.mpr ⟨l, hMem, by simp⟩
    simp only [hAny, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, clearWindowLinks_mask s s.current l hSel⟩
  obtain ⟨sSel, hFSel, hIdSel, hCurSel, hAttSel, hMaskSel⟩ := hSelClear
  have hOptSel : eSel.state.options = st.options := rfl
  by_cases hMon : monitored g st l.window .activity = true
  · have hAtt : s.attached ≠ 0 := by
      rcases hCond with hA | hF
      · exact hA
      · rw [hF] at hMon; cases hMon
    have hMonSel : monitored g eSel.state l.window .activity = true := by
      rw [monitored_eq_of_options g eSel.state st l.window .activity hOptSel]; exact hMon
    have hSched : eSel.timers.scheduled = [l.window] := by
      have hMon0 : monitored g (noteActivity (clearWindow st l.window) l.window timers.now) l.window .activity = true := hMonSel
      unfold eSel selectWindow resetTimer
      dsimp only [e]
      simp [hNoSched, hMon0]
    have hPend : (eSel.timers.pending.lookup l.window).getD 0 = Kind.activity.bit := by
      unfold eSel selectWindow; simp [Kind.bit]
    have hSettleEq : (settleSelections g eSel).state = (checkWindow g eSel l.window).state := by
      unfold settleSelections; rw [hSched]; rfl
    change ∃ s' ∈ (settleSelections g eSel).state.sessions, _
    rw [hSettleEq]
    obtain ⟨s', hF', hId', hCur', _, _, hMask'⟩ :=
      checkWindow_single_mask g eSel l.window .activity hPend hMonSel s.id sSel hFSel
    refine ⟨s', List.mem_of_find?_eq_some hF', hId'.trans hIdSel, hCur'.trans hCurSel, ?_⟩
    rw [hCur']
    have hM := hMask' sSel.current
    have hNotElig : (sSel.current != sSel.current || sSel.attached == 0) = false := by
      rw [hAttSel]; simp [hAtt]
    simp only [hNotElig, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hM
    exact hM.trans hMaskSel
  · have hMonF : monitored g eSel.state l.window .activity = false := by
      rw [monitored_eq_of_options g eSel.state st l.window .activity hOptSel]
      cases hM : monitored g st l.window .activity
      · rfl
      · exact (hMon hM).elim
    have hSched : eSel.timers.scheduled = [] := by
      have hMon0 : monitored g (noteActivity (clearWindow st l.window) l.window timers.now) l.window .activity = false := hMonF
      unfold eSel selectWindow resetTimer
      dsimp only [e]
      simp [hNoSched, hMon0]
    have hSettleEq : (settleSelections g eSel).state = eSel.state := by
      unfold settleSelections; rw [hSched]; rfl
    change ∃ s' ∈ (settleSelections g eSel).state.sessions, _
    rw [hSettleEq]
    exact ⟨sSel, List.mem_of_find?_eq_some hFSel, hIdSel, hCurSel, hMaskSel⟩

theorem alerts_settle_detached_activity_rearms (g : Given) (st : State) (timers : Timers)
    (s : Session) (l : Winlink)
    (wf : WellFormed st)
    (hS : s ∈ st.sessions)
    (hSel : linkAt s s.current = some l)
    (hNoSched : timers.scheduled = [])
    (hDetached : s.attached = 0)
    (hMon : monitored g st l.window .activity = true) :
    let e : Effect := ⟨st, refreshLinks st timers, [], []⟩
    ∃ s' ∈ (settleSelections g (selectWindow g e l.window)).state.sessions,
      s'.id = s.id ∧ s'.current = s.current ∧
      mask s' s'.current = 2 ∧ hasBit (mask s' s'.current) .activity = true := by
  dsimp only
  let e : Effect := ⟨st, refreshLinks st timers, [], []⟩
  let eSel := selectWindow g e l.window
  have hMem : l ∈ s.links := List.mem_of_find?_eq_some hSel
  have hIdx : l.index = s.current := by simpa using List.find?_some hSel
  have hSelClear : ∃ sSel, sessionById eSel.state s.id = some sSel ∧
      sSel.id = s.id ∧ sSel.current = s.current ∧ sSel.attached = 0 ∧
      mask sSel sSel.current = 0 := by
    have hF := sessionById_of_mem st wf s hS
    unfold eSel selectWindow noteActivity clearWindow
    dsimp only
    rw [List.map_map, sessionById_map_id st _ s.id (fun ss => by dsimp only [Function.comp_def]; split <;> rfl), hF]
    simp only [Option.map_some, Function.comp_def]
    have hAny : (clearWindowLinks s l.window).links.any (·.window == l.window) = true :=
      List.any_eq_true.mpr ⟨l, hMem, by simp⟩
    simp only [hAny, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, hDetached, clearWindowLinks_mask s s.current l hSel⟩
  obtain ⟨sSel, hFSel, hIdSel, hCurSel, hAttSel, hMaskSel⟩ := hSelClear
  have hOptSel : eSel.state.options = st.options := rfl
  have hMonSel : monitored g eSel.state l.window .activity = true := by
    rw [monitored_eq_of_options g eSel.state st l.window .activity hOptSel]; exact hMon
  have hSched : eSel.timers.scheduled = [l.window] := by
    have hMon0 : monitored g (noteActivity (clearWindow st l.window) l.window timers.now) l.window .activity = true := hMonSel
    unfold eSel selectWindow resetTimer
    dsimp only [e]
    simp [refreshLinks, hNoSched, hMon0]
  have hPend : (eSel.timers.pending.lookup l.window).getD 0 = Kind.activity.bit := by
    unfold eSel selectWindow; simp [Kind.bit]
  have hSettleEq : (settleSelections g eSel).state = (checkWindow g eSel l.window).state := by
    unfold settleSelections; rw [hSched]; rfl
  change ∃ s' ∈ (settleSelections g eSel).state.sessions, _
  rw [hSettleEq]
  obtain ⟨s', hF', hId', hCur', _, _, hMask'⟩ :=
    checkWindow_single_mask g eSel l.window .activity hPend hMonSel s.id sSel hFSel
  refine ⟨s', List.mem_of_find?_eq_some hF', hId'.trans hIdSel, hCur'.trans hCurSel, ?_, ?_⟩
  · rw [hCur']
    have hM := hMask' sSel.current
    have hInL : (s.id, l) ∈ eSel.timers.links := by
      change (s.id, l) ∈ (refreshLinks st timers).links
      exact (refreshLinks_mem st timers s.id l).mpr ⟨s, hS, rfl, hMem⟩
    have hAny : eSel.timers.links.any (fun r => r.1 == s.id && r.2.window == l.window && r.2.index == sSel.current) = true :=
      List.any_eq_true.mpr ⟨(s.id, l), hInL, by simp [hIdx, hCurSel]⟩
    simp only [hAny, hAttSel, beq_self_eq_true, Bool.or_true, Bool.and_self, ↓reduceIte, hMaskSel, Kind.bit] at hM
    exact hM
  · rw [hCur']
    have hM := hMask' sSel.current
    have hInL : (s.id, l) ∈ eSel.timers.links := by
      change (s.id, l) ∈ (refreshLinks st timers).links
      exact (refreshLinks_mem st timers s.id l).mpr ⟨s, hS, rfl, hMem⟩
    have hAny : eSel.timers.links.any (fun r => r.1 == s.id && r.2.window == l.window && r.2.index == sSel.current) = true :=
      List.any_eq_true.mpr ⟨(s.id, l), hInL, by simp [hIdx, hCurSel]⟩
    simp only [hAny, hAttSel, beq_self_eq_true, Bool.or_true, Bool.and_self, ↓reduceIte, hMaskSel, Kind.bit] at hM
    rw [hM]
    rfl

theorem created_window_activity_on_attach :
    let g := { Queue.Cases.given with catalog := Options.catalog }
    let before := { Queue.Cases.state with clients := [] }
    let s := before.sessions.head!
    let layout : Tmuxspec.Layout := ⟨.pane 2 80 24, 3, none, none, none, {}⟩
    let window : Window :=
      { id := 1, name := bytes "empty", layout, focus := Focus.init layout, panes := [{ id := 2 }] }
    let created := { before with
      sessions := [{ s with links := s.links ++ [⟨1, 1⟩] }]
      windows := before.windows ++ [window]
      nextWindow := 2, nextPane := 3
      options := Options.addWindow before.options 1 }
    let pending := settleSelections g (afterSelection g before ⟨created, {}, [], []⟩)
    let options := Options.options_replace pending.state.options (.window 1)
      ⟨bytes "monitor-activity", .scalar (.number 1)⟩
    let enabled := { pending with state := { pending.state with options } }
    let client : Client := { name := bytes "control", session := some 0 }
    let connected := { enabled.state with
      clients := [client]
      sessions := enabled.state.sessions.map fun ss => { ss with attached := 1 } }
    let attached := attach g { enabled with state := connected } 0
    (sessionById enabled.state 0).map (mask · 1) = some 0 ∧
      (sessionById attached.state 0).map (fun ss => (mask ss 0, mask ss 1)) = some (0, 2) := by
  dsimp only
  constructor <;> decide +kernel

end Tmuxspec.Server.Alerts

namespace Tmuxspec.Server.Queue

open Parse (bytes)

theorem runInput_alert_two_sessions_runs_both_hooks (p : Params) (st : State) (q : QueueData)
    (pane : Nat) (k : Alerts.Kind) (hk : k = .bell ∨ k = .activity)
    (win : Window) (pn : Pane)
    (s1 s2 : Session) (l1 l2 : Winlink)
    (owner : Options.Node) (entry : Options.Entry) (bodyText : Bytes) (hookCmd : Command)
    (exec : State → QueueData → Prepared → Invocation → Option (Step × QueueData))
    (renderLine : Hooks.Fields → Bytes) (f : Nat)
    (hCurrent : p.literalCaller = true)
    (hExec : p.execQueued = some exec)
    (wf : WellFormed st)
    (hClients : st.clients = [])
    (hSessions : st.sessions = [s1, s2])
    (hNe : s1.id ≠ s2.id)
    (hL1s : s1.links = [l1]) (hL2s : s2.links = [l2])
    (hL1W : l1.window = win.id) (hL2W : l2.window = win.id)
    (hPane : paneById st pane = some (win, pn))
    (hMon : Alerts.monitored p.given st win.id k = true)
    (hElig1 : s1.current ≠ l1.index ∨ s1.attached = 0)
    (hElig2 : s2.current ≠ l2.index ∨ s2.attached = 0)
    (hFresh1 : k = .bell ∨ Alerts.hasBit (Alerts.mask s1 l1.index) k = false)
    (hFresh2 : k = .bell ∨ Alerts.hasBit (Alerts.mask s2 l2.index) k = false)
    (hAct1 : Alerts.actionApplies p.given st s1 l1 k = true)
    (hAct2 : Alerts.actionApplies p.given st s2 l2 k = true)
    (hNoPaneHook : Hooks.registered p.given.catalog st (bytes ("pane-" ++ k.name)) = false)
    (hAlertReg : Hooks.registered p.given.catalog st (bytes ("alert-" ++ k.name)) = true)
    (hAlertOpt : ∀ (st' : State) (cur : Find.FindState), st'.options = st.options →
      hookOption st' cur (bytes ("alert-" ++ k.name)) = some (owner, entry))
    (hAlertVals : hookEntryValues entry = [(0, bodyText)])
    (hAlertCmds : ∀ st', st'.options = st.options →
      p.hookCommands st' owner (bytes ("alert-" ++ k.name)) 0 bodyText = some [hookCmd])
    (hMetaHook : p.metadata hookCmd.name = {})
    (hNoParsed : hookCmd.parsed = none)
    (hDelHook : ∀ st' d prep, prep.command = hookCmd → plan p st' d prep = .ok .delegate)
    (hExecHook : ∀ st' d prep inv, prep.command = hookCmd →
      exec st' d prep inv = some ({
        state := st'
        status := .ok
        lines := [renderLine (contextAt d prep.parent.context).formats] }, d))
    (hNoSched : q.alerts.scheduled = [])
    (hNoLinks : q.alerts.links = [])
    (hNoPend : q.alerts.pending.lookup win.id = none)
    (hQueues : q.queues = [])
    (hJobs : q.jobs = [])
    (hCapture : q.capture = true)
    (hEvW : q.eventWaiters = [])
    (hPending : q.pendingNotices = [])
    (hPendingHooks : q.pendingHooks = none)
    (hFuel : p.fuel = f + 4) :
    ∃ final : QState,
      runInput p ⟨st, q⟩ (Alerts.paneInput pane k) = .done final ∧
      (∃ s1' s2',
        sessionById final.state s1.id = some s1' ∧
        sessionById final.state s2.id = some s2' ∧
        Alerts.hasBit (Alerts.mask s1' l1.index) k = true ∧
        Alerts.hasBit (Alerts.mask s2' l2.index) k = true) ∧
      (∃ st1 st2,
        final.queue.replies = q.replies ++
          [(none, .ok (renderLine (Hooks.formats (Hooks.forLink st1 (bytes ("alert-" ++ k.name)) s1.id l1)))),
           (none, .ok (renderLine (Hooks.formats (Hooks.forLink st2 (bytes ("alert-" ++ k.name)) s2.id l2))))]) ∧
      (∀ entry ∈ final.queue.queues, entry.2 = []) := by
  let alertName := bytes ("alert-" ++ k.name)
  let ts0 := Alerts.refreshLinks st q.alerts
  have hLinks0 : ts0.links = [(s1.id, l1), (s2.id, l2)] := by
    unfold ts0 Alerts.refreshLinks
    simp [hNoLinks, hSessions, hL1s, hL2s]
  let init : Alerts.Effect := ⟨st, ts0, [], []⟩
  have hSettle : Alerts.settleSelections p.given ⟨st, q.alerts, [], []⟩ = ⟨st, q.alerts, [], []⟩ := by
    unfold Alerts.settleSelections
    simp only [hNoSched, List.foldl_nil]
    congr 1
    cases hA : q.alerts
    simp_all
  let stMid : State := if k == .activity then Alerts.noteActivity st win.id ts0.now else st
  have hStMidOpt : stMid.options = st.options := by dsimp only [stMid]; split <;> rfl
  have hStMidClients : stMid.clients = [] := by dsimp only [stMid]; split <;> exact hClients
  have hStMidSess : ∃ ms1 ms2, stMid.sessions = [ms1, ms2] ∧
      ms1.id = s1.id ∧ ms1.current = s1.current ∧ ms1.attached = s1.attached ∧ ms1.links = [l1] ∧ ms1.linkAlerts = s1.linkAlerts ∧
      ms2.id = s2.id ∧ ms2.current = s2.current ∧ ms2.attached = s2.attached ∧ ms2.links = [l2] ∧ ms2.linkAlerts = s2.linkAlerts := by
    dsimp only [stMid]
    by_cases hKA : (k == .activity) = true
    · simp only [hKA, ↓reduceIte]
      unfold Alerts.noteActivity
      have hAny1 : s1.links.any (·.window == win.id) = true := by simp [hL1s, hL1W]
      have hAny2 : s2.links.any (·.window == win.id) = true := by simp [hL2s, hL2W]
      simp only [hSessions, List.map_cons, List.map_nil, hAny1, hAny2, ↓reduceIte]
      exact ⟨_, _, rfl, rfl, rfl, rfl, hL1s, rfl, rfl, rfl, rfl, hL2s, rfl⟩
    · simp only [hKA, Bool.false_eq_true, ↓reduceIte]
      exact ⟨s1, s2, hSessions, rfl, rfl, rfl, hL1s, rfl, rfl, rfl, rfl, hL2s, rfl⟩
  obtain ⟨ms1, ms2, hMSess, hM1Id, hM1Cur, hM1Att, hM1L, hM1LA, hM2Id, hM2Cur, hM2Att, hM2L, hM2LA⟩ := hStMidSess
  let paneEv := Hooks.forPane p.given stMid (bytes ("pane-" ++ k.name)) win.id pane
  let e1 : Alerts.Effect := { init with state := stMid, events := [paneEv] }
  let tsR := Alerts.resetTimer p.given stMid ts0 win.id
  have hLookupR : tsR.pending.lookup win.id = none := by
    have hGen : ∀ (ps : List (Nat × Nat)), ps.lookup win.id = none →
        (ps.map fun (id, flags) => (id, if id == win.id then flags &&& 3 else flags)).lookup win.id = none := by
      intro ps
      induction ps with
      | nil => intro _; rfl
      | cons pair rest ih =>
        obtain ⟨id, fl⟩ := pair
        intro hL
        simp only [List.map_cons, List.lookup_cons] at hL ⊢
        by_cases hEq : win.id = id
        · subst hEq; simp at hL
        · have hne : (win.id == id) = false := by simp [hEq]
          simp only [hne] at hL ⊢; exact ih hL
    exact hGen q.alerts.pending hNoPend
  have hMonMid : Alerts.monitored p.given stMid win.id k = true := by
    rw [Alerts.monitored_eq_of_options p.given stMid st win.id k hStMidOpt]; exact hMon
  let e2 : Alerts.Effect := { e1 with timers := { tsR with
    pending := (win.id, (tsR.pending.lookup win.id).getD 0 ||| k.bit) :: tsR.pending.filter (·.1 != win.id) } }
  have hActTransfer : ∀ (stA stB : State) (sA sB : Session) (l : Winlink),
      stA.options = stB.options → sA.id = sB.id → sA.current = sB.current →
      Alerts.actionApplies p.given stA sA l k = Alerts.actionApplies p.given stB sB l k := by
    intro stA stB sA sB l hO hId hCur
    unfold Alerts.actionApplies Sessions.optionNumber
    rw [hO, hId, hCur]
  have hCL1 : ∃ st1,
      (Alerts.checkLink p.given k (e2, []) (s1.id, l1)).1.state = st1 ∧
      (Alerts.checkLink p.given k (e2, []) (s1.id, l1)).1.events = [paneEv, Hooks.forLink st1 alertName s1.id l1] ∧
      (Alerts.checkLink p.given k (e2, []) (s1.id, l1)).1.presentation = [] ∧
      st1.options = st.options ∧ st1.clients = [] ∧
      st1.sessions = [Alerts.noteLink ms1 l1.index k, ms2] := by
    have hFind1 : sessionById stMid s1.id = some ms1 := by
      simp [sessionById, hMSess, hM1Id]
    have hNotSkip1 : (k != .bell && Alerts.hasBit (Alerts.mask ms1 l1.index) k) = false := by
      have hM : Alerts.mask ms1 l1.index = Alerts.mask s1 l1.index := by unfold Alerts.mask; rw [hM1LA]
      rw [hM]; rcases hFresh1 with rfl | hF
      · rfl
      · simp [hF]
    have hElig1B : (ms1.current != l1.index || ms1.attached == 0) = true := by
      rw [hM1Cur, hM1Att]
      rcases hElig1 with hC | hA
      · simp [hC]
      · simp [hA]
    have hNe21 : (ms2.id == s1.id) = false := by rw [hM2Id]; simp [Ne.symm hNe]
    let st1 : State := { stMid with sessions := [Alerts.noteLink ms1 l1.index k, ms2] }
    have hAct1' : Alerts.actionApplies p.given st1 ms1 l1 k = true := by
      rw [hActTransfer st1 st ms1 s1 l1 hStMidOpt hM1Id hM1Cur]; exact hAct1
    have hMsg1 : Alerts.messages p.given st1 ms1 l1 k = [] := by
      unfold Alerts.messages; simp [st1, hStMidClients]
    have hNotAct1 : (!Alerts.actionApplies p.given st1 ms1 l1 k) = false := by simp [hAct1']
    refine ⟨st1, ?_, ?_, ?_, hStMidOpt, hStMidClients, rfl⟩
    · unfold Alerts.checkLink
      simp only [Id.run, pure, e2, e1, hFind1, hNotSkip1, Bool.false_eq_true, ↓reduceIte,
        hElig1B, hMSess, List.map_cons, List.map_nil, hM1Id, beq_self_eq_true, hNe21]
      simp only [show Alerts.actionApplies p.given { stMid with sessions := [Alerts.noteLink ms1 l1.index k, ms2] } ms1 l1 k = true from hAct1',
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    · unfold Alerts.checkLink
      simp only [Id.run, pure, e2, e1, hFind1, hNotSkip1, Bool.false_eq_true, ↓reduceIte,
        hElig1B, hMSess, List.map_cons, List.map_nil, hM1Id, beq_self_eq_true, hNe21]
      simp only [show Alerts.actionApplies p.given { stMid with sessions := [Alerts.noteLink ms1 l1.index k, ms2] } ms1 l1 k = true from hAct1',
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, alertName]
      split <;> rfl
    · unfold Alerts.checkLink
      simp only [Id.run, pure, e2, e1, hFind1, hNotSkip1, Bool.false_eq_true, ↓reduceIte,
        hElig1B, hMSess, List.map_cons, List.map_nil, hM1Id, beq_self_eq_true, hNe21]
      simp only [show Alerts.actionApplies p.given { stMid with sessions := [Alerts.noteLink ms1 l1.index k, ms2] } ms1 l1 k = true from hAct1',
        Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        show Alerts.messages p.given { stMid with sessions := [Alerts.noteLink ms1 l1.index k, ms2] } ms1 l1 k = [] from hMsg1,
        List.nil_append]
      split <;> rfl
  obtain ⟨st1, hSt1Eq, hEv1Eq, hPr1Eq, hSt1Opt, hSt1Cl, hSt1Sess⟩ := hCL1
  let acc1 := Alerts.checkLink p.given k (e2, []) (s1.id, l1)
  have hCL2 : ∃ st2,
      (Alerts.checkLink p.given k acc1 (s2.id, l2)).1.state = st2 ∧
      (Alerts.checkLink p.given k acc1 (s2.id, l2)).1.events =
        [paneEv, Hooks.forLink st1 alertName s1.id l1, Hooks.forLink st2 alertName s2.id l2] ∧
      (Alerts.checkLink p.given k acc1 (s2.id, l2)).1.presentation = [] ∧
      st2.options = st.options ∧ st2.clients = [] ∧
      st2.sessions = [Alerts.noteLink ms1 l1.index k, Alerts.noteLink ms2 l2.index k] := by
    have hNe12 : ((Alerts.noteLink ms1 l1.index k).id == s2.id) = false := by
      change (ms1.id == s2.id) = false; rw [hM1Id]; simp [hNe]
    have hFind2 : sessionById st1 s2.id = some ms2 := by
      simp [sessionById, hSt1Sess, hNe12, hM2Id]
    have hNotSkip2 : (k != .bell && Alerts.hasBit (Alerts.mask ms2 l2.index) k) = false := by
      have hM : Alerts.mask ms2 l2.index = Alerts.mask s2 l2.index := by unfold Alerts.mask; rw [hM2LA]
      rw [hM]; rcases hFresh2 with rfl | hF
      · rfl
      · simp [hF]
    have hElig2B : (ms2.current != l2.index || ms2.attached == 0) = true := by
      rw [hM2Cur, hM2Att]
      rcases hElig2 with hC | hA
      · simp [hC]
      · simp [hA]
    let st2 : State := { st1 with sessions := [Alerts.noteLink ms1 l1.index k, Alerts.noteLink ms2 l2.index k] }
    have hAct2' : Alerts.actionApplies p.given st2 ms2 l2 k = true := by
      rw [hActTransfer st2 st ms2 s2 l2 hSt1Opt hM2Id hM2Cur]; exact hAct2
    have hMsg2 : Alerts.messages p.given st2 ms2 l2 k = [] := by
      unfold Alerts.messages; simp [st2, hSt1Cl]
    have hSt1Eq' : acc1.1.state = st1 := hSt1Eq
    have hEv1Eq' : acc1.1.events = [paneEv, Hooks.forLink st1 alertName s1.id l1] := hEv1Eq
    have hPr1Eq' : acc1.1.presentation = [] := hPr1Eq
    refine ⟨st2, ?_, ?_, ?_, hSt1Opt, hSt1Cl, rfl⟩
    · unfold Alerts.checkLink
      simp only [Id.run, pure, hSt1Eq', hFind2, hNotSkip2, Bool.false_eq_true, ↓reduceIte,
        hElig2B, hSt1Sess, List.map_cons, List.map_nil, hNe12, hM2Id, beq_self_eq_true]
      simp only [show Alerts.actionApplies p.given { st1 with sessions := [Alerts.noteLink ms1 l1.index k, Alerts.noteLink ms2 l2.index k] } ms2 l2 k = true from hAct2',
        Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
    · unfold Alerts.checkLink
      simp only [Id.run, pure, hSt1Eq', hFind2, hNotSkip2, Bool.false_eq_true, ↓reduceIte,
        hElig2B, hSt1Sess, List.map_cons, List.map_nil, hNe12, hM2Id, beq_self_eq_true]
      simp only [show Alerts.actionApplies p.given { st1 with sessions := [Alerts.noteLink ms1 l1.index k, Alerts.noteLink ms2 l2.index k] } ms2 l2 k = true from hAct2',
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEv1Eq', alertName]
      split <;> rfl
    · unfold Alerts.checkLink
      simp only [Id.run, pure, hSt1Eq', hFind2, hNotSkip2, Bool.false_eq_true, ↓reduceIte,
        hElig2B, hSt1Sess, List.map_cons, List.map_nil, hNe12, hM2Id, beq_self_eq_true]
      simp only [show Alerts.actionApplies p.given { st1 with sessions := [Alerts.noteLink ms1 l1.index k, Alerts.noteLink ms2 l2.index k] } ms2 l2 k = true from hAct2',
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, hPr1Eq',
        show Alerts.messages p.given { st1 with sessions := [Alerts.noteLink ms1 l1.index k, Alerts.noteLink ms2 l2.index k] } ms2 l2 k = [] from hMsg2,
        List.nil_append]
      split <;> rfl
  obtain ⟨st2, hSt2Eq, hEv2Eq, hPr2Eq, hSt2Opt, hSt2Cl, hSt2Sess⟩ := hCL2
  let ev1 := Hooks.forLink st1 alertName s1.id l1
  let ev2 := Hooks.forLink st2 alertName s2.id l2
  have hDeliver : ∃ eDel : Alerts.Effect,
      Alerts.deliver p.given st q.alerts (Alerts.paneInput pane k) = some eDel ∧
      eDel.state = st2 ∧ eDel.events = [paneEv, ev1, ev2] ∧ eDel.presentation = [] := by
    have hDelEq : Alerts.deliver p.given st q.alerts (Alerts.paneInput pane k) = Alerts.atPane p.given init pane k := by
      rcases hk with rfl | rfl <;> rfl
    rw [hDelEq]
    unfold Alerts.atPane
    simp only [init, hPane, Bind.bind, Option.bind]
    have hAtE : (if k == .activity then { init with state := Alerts.noteActivity st win.id ts0.now } else init) =
        { init with state := stMid } := by
      dsimp only [stMid]; split <;> rfl
    have hPP : Alerts.panePayload p.given { init with state := stMid } pane win.id ("pane-" ++ k.name) = e1 := rfl
    have hEnq : Alerts.enqueue p.given e1 win.id k =
        { Alerts.checkWindow p.given e2 win.id with timers :=
          { (Alerts.checkWindow p.given e2 win.id).timers with
            pending := tsR.pending.filter (·.1 != win.id)
            scheduled := (Alerts.checkWindow p.given e2 win.id).timers.scheduled.filter (· != win.id) } } := by
      unfold Alerts.enqueue
      dsimp only
      have hM : Alerts.monitored p.given e1.state win.id k = true := hMonMid
      simp only [hM, ↓reduceIte]
      rfl
    have hCW : Alerts.checkWindow p.given e2 win.id = (Alerts.checkLink p.given k acc1 (s2.id, l2)).1 := by
      unfold Alerts.checkWindow
      have hPendEq : (e2.timers.pending.lookup win.id).getD 0 = k.bit := by
        simp [e2, hLookupR]
      have hLinksFilt : e2.timers.links.filter (fun (_, link) => link.window == win.id) = [(s1.id, l1), (s2.id, l2)] := by
        change ts0.links.filter (fun (_, link) => link.window == win.id) = _
        rw [hLinks0]; simp [hL1W, hL2W]
      rw [hPendEq, hLinksFilt]
      have hMonE2 : Alerts.monitored p.given e2.state win.id k = true := hMonMid
      rcases hk with rfl | rfl
      · have hb1 : Alerts.hasBit Alerts.Kind.bell.bit .bell = true := rfl
        have hb2 : Alerts.hasBit Alerts.Kind.bell.bit .activity = false := rfl
        have hb3 : Alerts.hasBit Alerts.Kind.bell.bit .silence = false := rfl
        simp only [List.foldl_cons, List.foldl_nil, hb1, hb2, hb3, hMonE2, Bool.and_true,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
      · have hb1 : Alerts.hasBit Alerts.Kind.activity.bit .bell = false := rfl
        have hb2 : Alerts.hasBit Alerts.Kind.activity.bit .activity = true := rfl
        have hb3 : Alerts.hasBit Alerts.Kind.activity.bit .silence = false := rfl
        simp only [List.foldl_cons, List.foldl_nil, hb1, hb2, hb3, hMonE2, Bool.and_true,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
    refine ⟨Alerts.enqueue p.given e1 win.id k, ?_, ?_, ?_, ?_⟩
    · rw [hAtE, hPP]
    · rw [hEnq, hCW]; exact hSt2Eq
    · rw [hEnq, hCW]; exact hEv2Eq
    · rw [hEnq, hCW]; exact hPr2Eq
  obtain ⟨eDel, hDelEq, hDelSt, hDelEv, hDelPr⟩ := hDeliver
  have hEnqPane : ∀ d : QueueData, d.eventWaiters = [] → enqueueEvent p st2 d paneEv true = .ok d := by
    intro d hEW
    unfold enqueueEvent
    have hRegF : Hooks.registered p.given.catalog (paneEv.snapshot.getD st2) paneEv.name = false := by
      change Hooks.registered p.given.catalog stMid (bytes ("pane-" ++ k.name)) = false
      simpa [Hooks.registered, hStMidOpt] using hNoPaneHook
    simp only [hRegF, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
    unfold notifyEventWaiters
    simp only [hEW, List.foldlM_nil, Bind.bind, Except.bind, Pure.pure, Except.pure, List.reverse_nil]
    cases d; simp_all
  have hEnqAlert : ∀ (d : QueueData) (ev : Hooks.Payload) (stEv : State) (curItems : List Item),
      ev.name = alertName → ev.snapshot = some stEv → stEv.options = st.options →
      d.queues = (if curItems.isEmpty then [] else [(none, curItems)]) →
      d.eventWaiters = [] →
      ∃ d' it,
        enqueueEvent p st2 d ev true = .ok d' ∧
        d'.queues = [(none, curItems ++ [it])] ∧
        d'.jobs = d.jobs ∧ d'.capture = d.capture ∧ d'.pendingNotices = d.pendingNotices ∧
        d'.pendingHooks = d.pendingHooks ∧ d'.replies = d.replies ∧ d'.eventWaiters = [] ∧
        it.client = none ∧ it.phase = .fresh ∧ it.body = .command hookCmd ∧
        (contextAt d' it.context).formats = Hooks.formats ev ∧
        (∀ x ∈ curItems, x.context < d.nextId → contextAt d' x.context = contextAt d x.context) ∧
        (∀ x ∈ curItems, x.context < d.nextId → x.context < d'.nextId) ∧
        it.context < d'.nextId := by
    intro d ev stEv curItems hEvN hEvS hEvOpt hDQ hEW
    let dC := countHook p d owner alertName
    let newCtx : Context := {
      current := validCurrent (toFind p.given stEv) (Hooks.recover p.given stEv ev.target)
      savedTarget := saveContextTarget stEv (validCurrent (toFind p.given stEv) (Hooks.recover p.given stEv ev.target))
      noHooks := true
      formats := Hooks.formats ev
      globalHook := true }
    let fc := freshContext dC newCtx
    let dApp := append fc.1 none fc.2 [.command hookCmd]
    let it : Item := ⟨fc.1.nextId, .command hookCmd, fc.2, none, .fresh⟩
    have hAppQ : dApp.queues = [(none, curItems ++ [it])] := by
      cases curItems with
      | nil =>
        simp only [List.isEmpty_nil, ↓reduceIte] at hDQ
        simp [dApp, append, items, setItems, fc, freshContext, dC, countHook, hDQ, get, put, mkItems, it]
      | cons a as =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hDQ
        simp [dApp, append, items, setItems, fc, freshContext, dC, countHook, hDQ, get, put, mkItems, it]
    have hEnqHook : enqueueHook p stEv d ev.name ev.target (Hooks.formats ev) none none false = .ok dApp := by
      unfold enqueueHook
      rw [hEvN]
      have hOptEv := hAlertOpt stEv (validCurrent (toFind p.given stEv) (Hooks.recover p.given stEv ev.target)) hEvOpt
      have hCmdEv := hAlertCmds stEv hEvOpt
      simp only [alertName, hOptEv, hAlertVals, List.foldlM_cons, List.foldlM_nil, Bool.false_eq_true, ↓reduceIte,
        hCmdEv, Bind.bind, Except.bind, Pure.pure, Except.pure, commandBodies, List.map_cons, List.map_nil]
      rfl
    have hNotif : notifyEventWaiters p st2 dApp ev = .ok { dApp with eventWaiters := [] } := by
      unfold notifyEventWaiters
      have hAppEW : dApp.eventWaiters = [] := hEW
      simp [hAppEW, Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨{ dApp with eventWaiters := [] }, it, ?_, hAppQ, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · unfold enqueueEvent
      have hSnap : ev.snapshot.getD st2 = stEv := by rw [hEvS]; rfl
      have hRegT : Hooks.registered p.given.catalog stEv ev.name = true := by
        rw [hEvN]
        simpa [Hooks.registered, hEvOpt] using hAlertReg
      simp only [hSnap, hRegT, Bool.and_self, ↓reduceIte, Bind.bind, Except.bind, hEnqHook]
      exact hNotif
    · change (contextAt dApp fc.2).formats = Hooks.formats ev
      simp [contextAt, dApp, append, setItems, mkItems, fc, freshContext, get_put_same, newCtx]
    · intro x _ hLt
      have hNeCtx : d.nextId ≠ x.context := Nat.ne_of_gt hLt
      change contextAt dApp x.context = contextAt d x.context
      simp [contextAt, dApp, append, setItems, mkItems, fc, freshContext, dC, countHook,
        get_put_ne _ d.nextId x.context _ hNeCtx]
    · intro x _ hLt
      change x.context < d.nextId + 1 + 1; omega
    · change d.nextId < d.nextId + 1 + 1; omega
  let d0 : QueueData := { q with alerts := eDel.timers }
  have hSub0 : ∃ dSub it1 it2,
      submitInput p ⟨st, q⟩ (Alerts.paneInput pane k) = .ok ⟨st2, dSub⟩ ∧
      dSub.queues = [(none, [it1, it2])] ∧ dSub.jobs = [] ∧ dSub.capture = true ∧
      dSub.pendingNotices = [] ∧ dSub.pendingHooks = none ∧ dSub.replies = q.replies ∧
      it1.client = none ∧ it1.phase = .fresh ∧ it1.body = .command hookCmd ∧
      (contextAt dSub it1.context).formats = Hooks.formats ev1 ∧
      it2.client = none ∧ it2.phase = .fresh ∧ it2.body = .command hookCmd ∧
      (contextAt dSub it2.context).formats = Hooks.formats ev2 := by
    obtain ⟨d1, it1, hE1, hQ1, hJ1, hCap1, hPN1, hPH1, hRep1, hEW1, hI1Cl, hI1Ph, hI1B, hI1Fmt, _, _, hI1CtxLt⟩ :=
      hEnqAlert d0 ev1 st1 [] rfl rfl hSt1Opt hQueues hEvW
    obtain ⟨d2, it2, hE2, hQ2, hJ2, hCap2, hPN2, hPH2, hRep2, _, hI2Cl, hI2Ph, hI2B, hI2Fmt, hKeepCtx, _, _⟩ :=
      hEnqAlert d1 ev2 st2 [it1] rfl rfl hSt2Opt (by simp [hQ1]) hEW1
    have hI1Fmt2 : (contextAt d2 it1.context).formats = Hooks.formats ev1 := by
      rw [hKeepCtx it1 (List.mem_cons_self ..) hI1CtxLt, hI1Fmt]
    refine ⟨d2, it1, it2, ?_, by simpa using hQ2, hJ2.trans hJ1 |>.trans hJobs,
      hCap2.trans hCap1 |>.trans hCapture, hPN2.trans hPN1 |>.trans hPending,
      hPH2.trans hPH1 |>.trans hPendingHooks, hRep2.trans hRep1,
      hI1Cl, hI1Ph, hI1B, hI1Fmt2, hI2Cl, hI2Ph, hI2B, hI2Fmt⟩
    unfold submitInput postAlerts
    dsimp only
    rw [hSettle, hDelEq]
    simp only [List.nil_append, Bind.bind, Except.bind, hDelPr, List.foldl_nil, hDelEv, hDelSt,
      List.foldlM_cons, List.foldlM_nil]
    have hP0 := hEnqPane d0 hEvW
    rw [hP0]; simp only [Except.bind, hE1, hE2, Pure.pure, Except.pure]
    rcases hk with rfl | rfl <;> rfl
  obtain ⟨dSub, it1, it2, hSub, hSubQ, hSubJ, hSubCap, hSubPN, hSubPH, hSubRep,
    hI1Cl, hI1Ph, hI1B, hI1Fmt, hI2Cl, hI2Ph, hI2B, hI2Fmt⟩ := hSub0
  have hStart : startScan st2 = ⟨[none], false⟩ := by simp [startScan, hSt2Cl]
  have hSrvCl : (toFind p.given st2).clients = [] := by simp [toFind, hSt2Cl]
  have hCurCl : ∀ cur, Find.Resolution.currentClient (toFind p.given st2) ⟨none, cur⟩ = none := by
    intro cur
    unfold Find.Resolution.currentClient
    cases Find.Resolution.bestSession (toFind p.given st2) {} (fun _ => true) <;>
      simp [Find.Resolution.bestClient, hSrvCl]
  have hFindCl : ∀ cur, Find.findClient (toFind p.given st2) ⟨none, cur⟩ none = none := by
    intro cur; unfold Find.findClient; exact hCurCl cur
  let defTarg := (Find.fromClient (toFind p.given st2) none {}).getD {}
  have hOkNE : (Status.ok == Status.error) = false := rfl
  obtain ⟨hPF, _, _⟩ := phase_ne_waiting
  have hStepOne : ∀ (d : QueueData) (it : Item) (rest : List Item) (prog : Bool) (line : Bytes),
      d.queues = [(none, it :: rest)] → d.jobs = [] → d.capture = true → d.pendingNotices = [] → d.pendingHooks = none →
      it.client = none → it.phase = .fresh → it.body = .command hookCmd →
      (∀ x ∈ rest, x.phase ≠ .waiting) →
      (∀ l, rest.getLast? = some l → ∃ c', l.body = .command c') →
      renderLine (contextAt d it.context).formats = line →
      ∃ d', advance p ⟨st2, d⟩ (action p d ⟨[none], prog⟩) ⟨[none], prog⟩ = .ok (⟨st2, d'⟩, ⟨[none], true⟩) ∧
        d'.queues = [(none, rest)] ∧ d'.jobs = [] ∧ d'.capture = true ∧ d'.pendingNotices = [] ∧ d'.pendingHooks = none ∧
        d'.replies = d.replies ++ [(none, .ok line)] ∧ d'.contexts = d.contexts := by
    intro d it rest prog line hDQ hDJ hDCap hDPN hDPH hICl hIPh hIBod hRestNotWait hLastCmd hLine
    have hAct : action p d ⟨[none], prog⟩ = .fire none it [none] := by
      unfold action; simp [items, hDQ, get, hIPh, hPF]
    rw [hAct]
    let dNum := numbered d
    have hInvCl : (invocationFor p st2 dNum it).client = none := by
      unfold invocationFor; simp only [hICl]; split <;> simp [Option.orElse, hCurCl]
    let prep0 : Prepared := ⟨none, none, defTarg, it, hookCmd⟩
    have hPrep : prepare p st2 dNum it hookCmd {} = .ok (dNum, prep0, invocationFor p st2 dNum it, false) := by
      unfold prepare; dsimp only [targetFor]
      simp [hInvCl, hFindCl, defTarg, prep0, Pure.pure, Except.pure, Bind.bind, Except.bind]
    have hTakeEq : takeCommandDone p dNum none = (dNum, none) := by
      unfold takeCommandDone
      simp only [hCurrent, hExec, Option.isNone_none, Option.isSome_some, Bool.and_self, ↓reduceIte,
        items, dNum, numbered, hDQ, get, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
      cases hRest : rest with
      | nil => simp [hIBod]
      | cons r rs =>
        have hGL : (it :: r :: rs).getLast? = (r :: rs).getLast? := rfl
        rw [hGL]
        cases hL : (r :: rs).getLast? with
        | none => rfl
        | some last =>
          obtain ⟨c', hCB⟩ := hLastCmd last (by rw [hRest]; exact hL)
          simp [hCB]
    let dRec : QueueData := { dNum with replies := d.replies ++ [(none, .ok line)] }
    have hRecEq : recordStep dNum st2 prep0 { state := st2, status := .ok, lines := [line] } = dRec := by
      simp [recordStep, writeCurrent, print, reply, clientAt, hDCap, hOkNE, prep0, dRec, dNum, numbered]
    let dDel : QueueData := { monitorFilter st2 dRec with pendingHooks := none }
    have hDelEq : delegatedEvents p st2 dRec prep0 { state := st2, status := .ok, lines := [line] } = .ok dDel := by
      unfold delegatedEvents
      simp [hCurrent, prep0, hNoParsed, eventsFromOccurrences, Hooks.clientEvents, monitorFilter, dRec, dNum, numbered, hDPH,
        dDel, Pure.pure, Except.pure]
    have hApp : applyHooks p st2 dDel prep0 {} .normal = .ok dDel := by
      unfold applyHooks
      have hNE : (Disposition.normal == Disposition.error) = false := rfl
      simp [hNE]
    have hFire : fireItem p st2 d none it = .ok ⟨st2, setItems dDel none rest⟩ := by
      unfold fireItem
      simp only [hIPh, hIBod, hICl, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold fireCommand; dsimp only
      have hG0 : guard p st2 dNum it.client "begin" (contextAt dNum it.context).control = dNum := by
        simp [hICl, guard]
      change (Except.bind (prepare p st2 (guard p st2 dNum it.client "begin" (contextAt dNum it.context).control) it hookCmd (p.metadata hookCmd.name)) _) = _
      rw [hG0, hMetaHook, hPrep]
      simp only [Except.bind, Bool.false_eq_true, ↓reduceIte, hDelHook st2 dNum prep0 rfl, enact]
      unfold runDelegated delegated
      rw [hTakeEq, hExec]
      dsimp only
      have hRun := hExecHook st2 dNum prep0 (invocationFor p st2 dNum it) rfl
      have hLineEq : renderLine (contextAt dNum prep0.parent.context).formats = line := hLine
      rw [hLineEq] at hRun
      rw [hRun]
      simp only [Option.elim_none]
      unfold finishDelegated
      simp only [splitWaitPane, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.isSome_none, registerPaneWait_none, Bind.bind,
        Except.bind, Pure.pure, Except.pure, hRecEq, hDelEq, List.filter_nil, ite_self, List.foldlM_nil]
      unfold finish
      rw [hApp]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, prep0, hICl]
      have hDelQ : dDel.queues = [(none, it :: rest)] := hDQ
      have hSetPN : (setItems dDel none rest).pendingNotices = [] := hDPN
      simp [hCurrent, guard, items, hDelQ, get, hSetPN]
    let dOut := setItems dDel none rest
    have hOutQ : dOut.queues = [(none, rest)] := by
      have hDelQ : dDel.queues = [(none, it :: rest)] := hDQ
      simp [dOut, setItems, hDelQ, put]
    have hNotWait : (itemAt dOut it.id).any (·.phase == .waiting) = false := by
      unfold itemAt
      simp only [hOutQ, List.findSome?_cons, List.findSome?_nil]
      cases hF : rest.find? (·.id == it.id) with
      | none => rfl
      | some x =>
        have hXNe := hRestNotWait x (List.mem_of_find?_eq_some hF)
        simp [hXNe]
    refine ⟨dOut, ?_, hOutQ, hDJ, hDCap, hDPN, rfl, rfl, rfl⟩
    unfold advance; dsimp only
    change (match fireItem p st2 d none it with | _ => _) = _
    rw [hFire]
    change (Except.ok (QState.mk st2 dOut, Scan.mk [none] (prog || (it.phase == .fresh && !((itemAt dOut it.id).any (·.phase == .waiting))))) : Except Result _) = _
    rw [hNotWait, hIPh]
    cases prog <;> rfl
  obtain ⟨d1, hAdv1, hQ1, hJ1, hCap1, hPN1, hPH1, hRep1, hCtx1⟩ :=
    hStepOne dSub it1 [it2] false (renderLine (Hooks.formats ev1)) hSubQ hSubJ hSubCap hSubPN hSubPH
      hI1Cl hI1Ph hI1B
      (fun x hx => by rw [List.mem_singleton.mp hx, hI2Ph]; intro h; cases h)
      (fun l hl => by simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; exact ⟨hookCmd, hI2B⟩)
      (by rw [hI1Fmt])
  obtain ⟨d2, hAdv2, hQ2, hJ2, _, _, _, hRep2, _⟩ :=
    hStepOne d1 it2 [] true (renderLine (Hooks.formats ev2)) hQ1 hJ1 hCap1 hPN1 hPH1
      hI2Cl hI2Ph hI2B
      (fun _ h => nomatch h)
      (fun _ hl => by simp at hl)
      (by simp only [contextAt, hCtx1]; change renderLine (contextAt dSub it2.context).formats = _; rw [hI2Fmt])
  have hRescan : advance p ⟨st2, d2⟩ (action p d2 ⟨[none], true⟩) ⟨[none], true⟩ =
      .ok (⟨st2, d2⟩, ⟨[none], false⟩) := by
    have hAct : action p d2 ⟨[none], true⟩ = .rescan := by
      unfold action; simp [items, hQ2, get]
    rw [hAct]; simp [advance, hStart]
  have hStop : advance p ⟨st2, d2⟩ (action p d2 ⟨[none], false⟩) ⟨[none], false⟩ =
      .error (.done ⟨st2, d2⟩) := by
    have hAct : action p d2 ⟨[none], false⟩ = .stop := by
      unfold action; simp [items, hQ2, get, hJ2]
    rw [hAct]; simp [advance, stopped, hQ2]
  refine ⟨⟨st2, d2⟩, ?_, ?_, ⟨st1, st2, ?_⟩, ?_⟩
  · unfold runInput
    change (match submitInput p ⟨st, q⟩ (Alerts.paneInput pane k) with | .ok q => run p q | .error r => .outside r) = _
    rw [hSub]
    dsimp only
    unfold run; rw [hFuel, hStart]
    simp only [drain, hAdv1, hAdv2, hRescan, hStop]
  · refine ⟨Alerts.noteLink ms1 l1.index k, Alerts.noteLink ms2 l2.index k, ?_, ?_, ?_, ?_⟩
    · simp [sessionById, hSt2Sess, Alerts.noteLink, hM1Id]
    · have hNe12 : (ms1.id == s2.id) = false := by rw [hM1Id]; simp [hNe]
      simp [sessionById, hSt2Sess, Alerts.noteLink, hNe12, hM2Id]
    · rw [Alerts.mask_noteLink_same]; exact Alerts.hasBit_or_self _ k
    · rw [Alerts.mask_noteLink_same]; exact Alerts.hasBit_or_self _ k
  · rw [hRep2, hRep1, hSubRep, List.append_assoc]; rfl
  · intro entry hMem
    rw [hQ2] at hMem
    rw [List.mem_singleton.mp hMem]

end Tmuxspec.Server.Queue
