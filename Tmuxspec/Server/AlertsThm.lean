import Tmuxspec.Server.AlertsQueue
import Tmuxspec.Server.QueueInvariant

namespace Tmuxspec.Server.Alerts

def sessionShape (s : Session) : Session :=
  { s with linkAlerts := [], windowActivity := [] }

def shape (st : State) : State :=
  { st with sessions := st.sessions.map sessionShape }

theorem shape_map (st : State) (f : Session → Session)
    (same : ∀ s, sessionShape (f s) = sessionShape s) :
    shape { st with sessions := st.sessions.map f } = shape st := by
  simp [shape, List.map_map, Function.comp_def, same]

theorem noteActivity_shape (st : State) (window time : Nat) :
    shape (noteActivity st window time) = shape st := by
  apply shape_map
  intro s
  unfold sessionShape
  split <;> rfl

theorem checkLink_shape (g : Given) (kind : Kind) (acc : Effect × List Nat)
    (row : Nat × Winlink) :
    shape (checkLink g kind acc row).1.state = shape acc.1.state := by
  obtain ⟨effect, alerted⟩ := acc
  have changed (id index : Nat) :
      shape { effect.state with sessions := effect.state.sessions.map (fun ss =>
        if ss.id == id then noteLink ss index kind else ss) } = shape effect.state := by
    apply shape_map
    intro s
    split <;> rfl
  unfold checkLink
  dsimp only
  repeat' split
  all_goals first | rfl | exact changed row.1 row.2.index

theorem foldl_shape (xs : List α) (init : β) (state : β → State) (step : β → α → β)
    (frame : ∀ a b, shape (state (step a b)) = shape (state a)) :
    shape (state (xs.foldl step init)) = shape (state init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => exact (ih (step init x)).trans (frame init x)

theorem checkWindow_shape (g : Given) (e : Effect) (window : Nat) :
    shape (checkWindow g e window).state = shape e.state := by
  unfold checkWindow
  apply foldl_shape _ _ Effect.state
  intro a k
  split
  · exact foldl_shape _ (a, []) (fun acc => acc.1.state) (checkLink g k) (checkLink_shape g k)
  · rfl

theorem settleSelections_shape (g : Given) (e : Effect) :
    shape (settleSelections g e).state = shape e.state := by
  unfold settleSelections
  apply foldl_shape _ _ Effect.state
  intro a w
  exact checkWindow_shape g a w

theorem enqueue_shape (g : Given) (e : Effect) (window : Nat) (kind : Kind) :
    shape (enqueue g e window kind).state = shape e.state := by
  unfold enqueue
  dsimp only
  split
  · exact checkWindow_shape g _ _
  · rfl

theorem advanceDeadlines_shape (g : Given) (limit fuel : Nat) (e : Effect) :
    shape (advanceDeadlines g limit fuel e).state = shape e.state := by
  induction fuel generalizing e with
  | zero => rfl
  | succ fuel ih =>
    rw [advanceDeadlines]
    dsimp only
    split
    · rfl
    · rename_i row found
      refine (ih _).trans ?_
      apply foldl_shape _ _ Effect.state
      intro a w
      split
      · exact enqueue_shape g a w .silence
      · rfl

theorem atPane_shape (g : Given) (e : Effect) (pane : Nat) (kind : Kind) (next : Effect)
    (delivered : atPane g e pane kind = some next) : shape next.state = shape e.state := by
  unfold atPane at delivered
  cases h : paneById e.state pane with
  | none => simp [h, Bind.bind, Option.bind] at delivered
  | some row =>
    simp only [h, Bind.bind, Option.bind, Option.some.injEq] at delivered
    rw [← delivered, enqueue_shape]
    dsimp only [panePayload]
    split
    · exact noteActivity_shape _ _ _
    · rfl

theorem deliver_shape (g : Given) (st : State) (timers : Timers) (input : Input) (e : Effect)
    (delivered : deliver g st timers input = some e) : shape e.state = shape st := by
  cases input with
  | activity pane => exact atPane_shape g ⟨st, refreshLinks st timers, [], []⟩ pane .activity e delivered
  | bell pane => exact atPane_shape g ⟨st, refreshLinks st timers, [], []⟩ pane .bell e delivered
  | tick seconds =>
    simp only [deliver, Option.some.injEq] at delivered
    rw [← delivered]
    exact advanceDeadlines_shape g _ _ _

theorem shape_ids (st : State) : (shape st).sessions.map Session.id = st.sessions.map Session.id := by
  simp [shape, List.map_map, Function.comp_def, sessionShape]

theorem shape_sessionValid (st : State) : (∀ s ∈ (shape st).sessions, s.Valid) ↔
    (∀ s ∈ st.sessions, s.Valid) := by
  have valid (s : Session) : (sessionShape s).Valid ↔ s.Valid :=
    ⟨fun v => ⟨v.linkOrder, v.currentLink, v.lastWindows⟩,
      fun v => ⟨v.linkOrder, v.currentLink, v.lastWindows⟩⟩
  simp [shape, valid]

theorem shape_exists_session (st : State) (test : Session → Prop)
    (same : ∀ s, test (sessionShape s) ↔ test s) :
    (∃ s ∈ (shape st).sessions, test s) ↔ ∃ s ∈ st.sessions, test s := by
  constructor
  · rintro ⟨s, present, h⟩
    obtain ⟨old, mem, rfl⟩ := List.mem_map.mp present
    exact ⟨old, mem, (same old).mp h⟩
  · rintro ⟨s, present, h⟩
    exact ⟨sessionShape s, List.mem_map.mpr ⟨s, present, rfl⟩, (same s).mpr h⟩

theorem shape_linkExists (st : State) (w : Nat) :
    LinkExists (shape st).sessions w ↔ LinkExists st.sessions w :=
  shape_exists_session st _ (fun _ => Iff.rfl)

theorem shape_markValid (st : State) (m : Mark) :
    MarkValid (shape st).sessions st.windows m ↔ MarkValid st.sessions st.windows m :=
  shape_exists_session st _ (fun _ => Iff.rfl)

theorem shape_wellFormed (st : State) : WellFormed (shape st) ↔ WellFormed st := by
  have order : (shape st).sessions.Pairwise (fun a b => List.Lex (· < ·) a.name b.name) ↔
      st.sessions.Pairwise (fun a b => List.Lex (· < ·) a.name b.name) := by
    simp [shape, List.pairwise_map, sessionShape]
  have bound : (∀ s ∈ (shape st).sessions, s.id < st.nextSession) ↔
      (∀ s ∈ st.sessions, s.id < st.nextSession) := by
    simp [shape, sessionShape]
  have linkWindows :
      (∀ s ∈ (shape st).sessions, ∀ l ∈ s.links, ∃ w ∈ st.windows, w.id = l.window) ↔
      (∀ s ∈ st.sessions, ∀ l ∈ s.links, ∃ w ∈ st.windows, w.id = l.window) := by
    simp [shape, sessionShape]
  have clientSessions (id : Nat) :
      (∃ s ∈ (shape st).sessions, s.id = id) ↔ (∃ s ∈ st.sessions, s.id = id) :=
    shape_exists_session st _ (fun _ => Iff.rfl)
  constructor
  · intro good
    exact {
      sessionIds := shape_ids st ▸ good.sessionIds
      windowIds := good.windowIds
      paneIds := good.paneIds
      sessionOrder := order.mp good.sessionOrder
      windowOrder := good.windowOrder
      sessionBound := bound.mp good.sessionBound
      windowBound := good.windowBound
      paneBound := good.paneBound
      sessionsValid := (shape_sessionValid st).mp good.sessionsValid
      windowsValid := good.windowsValid
      linkWindows := linkWindows.mp good.linkWindows
      windowLinks := fun w present => (shape_linkExists st w.id).mp (good.windowLinks w present)
      clientSessions := fun c member id attached =>
        (clientSessions id).mp (good.clientSessions c member id attached)
      markedPane := fun m marked => (shape_markValid st m).mp (good.markedPane m marked)
      optionsMatch := ⟨shape_ids st ▸ good.optionsMatch.sessions,
        good.optionsMatch.windows, good.optionsMatch.panes⟩ }
  · intro good
    exact {
      sessionIds := (shape_ids st).symm ▸ good.sessionIds
      windowIds := good.windowIds
      paneIds := good.paneIds
      sessionOrder := order.mpr good.sessionOrder
      windowOrder := good.windowOrder
      sessionBound := bound.mpr good.sessionBound
      windowBound := good.windowBound
      paneBound := good.paneBound
      sessionsValid := (shape_sessionValid st).mpr good.sessionsValid
      windowsValid := good.windowsValid
      linkWindows := linkWindows.mpr good.linkWindows
      windowLinks := fun w present => (shape_linkExists st w.id).mpr (good.windowLinks w present)
      clientSessions := fun c member id attached =>
        (clientSessions id).mpr (good.clientSessions c member id attached)
      markedPane := fun m marked => (shape_markValid st m).mpr (good.markedPane m marked)
      optionsMatch := ⟨(shape_ids st).symm ▸ good.optionsMatch.sessions,
        good.optionsMatch.windows, good.optionsMatch.panes⟩ }

theorem clearWindowLinks_mask (s : Session) (index : Nat) (l : Winlink)
    (linked : linkAt s index = some l) : mask (clearWindowLinks s l.window) index = 0 := by
  have cleared : (clearWindowLinks s l.window).linkAlerts.lookup index = none := by
    apply List.lookup_eq_none_iff.mpr
    intro pair present
    obtain ⟨key, value⟩ := pair
    by_cases same : index = key
    · subst key
      simp [clearWindowLinks, linked] at present
    · simp [same]
  simp [mask, cleared]

theorem clearWindow_reverse (st : State) (window : Nat) (s : Session)
    (present : s ∈ st.sessions) (index : Nat) (l : Winlink)
    (linked : linkAt s index = some l) (belongs : l.window = window) :
    ∃ s' ∈ (clearWindow st window).sessions, s'.id = s.id ∧ mask s' index = 0 := by
  subst window
  exact ⟨clearWindowLinks s l.window, List.mem_map.mpr ⟨s, present, rfl⟩,
    rfl, clearWindowLinks_mask s index l linked⟩

theorem alerts_clear_current (g : Given) (e : Effect) (s : Session)
    (present : s ∈ e.state.sessions) (l : Winlink) (selected : linkAt s s.current = some l) :
    ∃ s' ∈ (selectWindow g e l.window).state.sessions, s'.id = s.id ∧
      s'.current = s.current ∧ mask s' s'.current = 0 := by
  let cleared := clearWindowLinks s l.window
  let updated := { cleared with
    windowActivity := (l.window, (e.timers.now, 0)) ::
      cleared.windowActivity.filter (·.1 != l.window) }
  have member : l ∈ s.links := List.mem_of_find?_eq_some selected
  have kept : updated ∈ (selectWindow g e l.window).state.sessions := by
    unfold selectWindow noteActivity clearWindow
    simp only [List.map_map]
    apply List.mem_map.mpr
    refine ⟨s, present, ?_⟩
    simp [cleared, updated, clearWindowLinks]
    intro absent
    exact (absent l member rfl).elim
  exact ⟨updated, kept, rfl, rfl, clearWindowLinks_mask s s.current l selected⟩

theorem bit_and_seven (k : Kind) : k.bit &&& 7 = k.bit := by
  cases k <;> rfl

theorem mask_or_bit (m : Nat) (k : Kind) : ((m &&& 7) ||| k.bit) &&& 7 = (m &&& 7) ||| k.bit := by
  have h1 : ((m &&& 7) ||| k.bit) &&& 7 = ((m &&& 7) &&& 7) ||| (k.bit &&& 7) :=
    Nat.and_or_distrib_right (m &&& 7) k.bit 7
  have h2 : (m &&& 7) &&& 7 = m &&& 7 := by
    rw [Nat.and_assoc]
    rfl
  rw [h1, h2, bit_and_seven]

theorem hasBit_or_same (m : Nat) (k : Kind) (h : hasBit (m &&& 7) k = true) :
    (m &&& 7) ||| k.bit = m &&& 7 := by
  have hLt : m &&& 7 < 8 := by
    have := Nat.and_le_right (n := m) (m := 7)
    omega
  cases k with
  | bell =>
    simp only [hasBit, Kind.bit, bne_iff_ne, ne_eq] at h ⊢
    generalize m &&& 7 = n at h hLt ⊢
    match n, hLt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp_all
  | activity =>
    simp only [hasBit, Kind.bit, bne_iff_ne, ne_eq] at h ⊢
    generalize m &&& 7 = n at h hLt ⊢
    match n, hLt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp_all
  | silence =>
    simp only [hasBit, Kind.bit, bne_iff_ne, ne_eq] at h ⊢
    generalize m &&& 7 = n at h hLt ⊢
    match n, hLt with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp_all

theorem lookup_filter_ne {α : Type} [BEq α] [LawfulBEq α] (xs : List (α × β)) (k j : α) (hne : j ≠ k) :
    (xs.filter (·.1 != k)).lookup j = xs.lookup j := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    by_cases hak : a = k
    · subst hak
      have hneB : (j == a) = false := by simp [hne]
      simp [List.filter_cons, List.lookup_cons, hneB, ih]
    · have hakB : (a != k) = true := by simp [hak]
      simp only [List.filter_cons, hakB, ↓reduceIte, List.lookup_cons]
      cases j == a <;> simp [ih]

theorem mask_noteLink_same (s : Session) (idx : Nat) (k : Kind) :
    mask (noteLink s idx k) idx = mask s idx ||| k.bit := by
  unfold mask noteLink
  simp only [List.lookup_cons, beq_self_eq_true, Option.getD_some]
  exact mask_or_bit _ k

theorem mask_noteLink_ne (s : Session) (idx j : Nat) (k : Kind) (hne : j ≠ idx) :
    mask (noteLink s idx k) j = mask s j := by
  unfold mask noteLink
  have hneB : (j == idx) = false := by simp [hne]
  simp only [List.lookup_cons, hneB, lookup_filter_ne _ idx j hne]

theorem sessionById_map_id (st : State) (f : Session → Session) (sid : Nat)
    (keep : ∀ s, (f s).id = s.id) :
    sessionById { st with sessions := st.sessions.map f } sid = (sessionById st sid).map f := by
  unfold sessionById
  rw [List.find?_map]
  congr 2
  funext s
  simp [Function.comp_def, keep s]

theorem checkLink_options (g : Given) (k : Kind) (acc : Effect × List Nat) (row : Nat × Winlink) :
    (checkLink g k acc row).1.state.options = acc.1.state.options := by
  obtain ⟨e, al⟩ := acc
  unfold checkLink
  dsimp only
  repeat' split
  all_goals rfl

theorem checkLink_state_eq (g : Given) (k : Kind) (e : Effect) (al : List Nat) (row : Nat × Winlink) :
    (checkLink g k (e, al) row).1.state =
      match sessionById e.state row.1 with
      | none => e.state
      | some s =>
        if k != .bell && hasBit (mask s row.2.index) k then e.state
        else if s.current != row.2.index || s.attached == 0 then
          { e.state with sessions := e.state.sessions.map fun ss =>
              if ss.id == row.1 then noteLink ss row.2.index k else ss }
        else e.state := by
  unfold checkLink
  simp only [Id.run, pure]
  cases sessionById e.state row.1 with
  | none => rfl
  | some s =>
    by_cases hSkip : (k != .bell && hasBit (mask s row.2.index) k) = true
    · simp only [hSkip, ↓reduceIte]
    · simp only [hSkip, ↓reduceIte]
      by_cases hAct : (!actionApplies g (if s.current != row.2.index || s.attached == 0 then
          { e.state with sessions := e.state.sessions.map fun ss =>
              if ss.id == row.1 then noteLink ss row.2.index k else ss }
          else e.state) s row.2 k) = true
      · simp only [hAct, ↓reduceIte]; rfl
      · simp only [hAct, ↓reduceIte]
        by_cases hAl : al.contains row.1 = true
        · simp only [hAl, ↓reduceIte]; rfl
        · simp only [hAl, ↓reduceIte]; rfl

theorem checkLink_events_mem (g : Given) (k : Kind) (e : Effect) (al : List Nat) (row : Nat × Winlink)
    (ev : Hooks.Payload) (h : ev ∈ (checkLink g k (e, al) row).1.events) :
    ev ∈ e.events ∨
      ev = Hooks.forLink (checkLink g k (e, al) row).1.state (Parse.bytes ("alert-" ++ k.name)) row.1 row.2 := by
  rw [checkLink_state_eq]
  unfold checkLink at h
  simp only [Id.run, pure] at h
  cases hS : sessionById e.state row.1 with
  | none => simp only [hS] at h; exact Or.inl h
  | some s =>
    simp only [hS] at h ⊢
    by_cases hSkip : (k != .bell && hasBit (mask s row.2.index) k) = true
    · simp only [hSkip, ↓reduceIte] at h; exact Or.inl h
    · simp only [hSkip, ↓reduceIte] at h ⊢
      let st1 := if s.current != row.2.index || s.attached == 0 then
        { e.state with sessions := e.state.sessions.map fun ss =>
            if ss.id == row.1 then noteLink ss row.2.index k else ss }
        else e.state
      by_cases hAct : (!actionApplies g st1 s row.2 k) = true
      · simp only [st1, hAct, ↓reduceIte] at h; exact Or.inl h
      · simp only [st1, hAct, ↓reduceIte] at h
        by_cases hAl : al.contains row.1 = true
        · simp only [hAl, ↓reduceIte] at h
          rcases List.mem_append.mp h with h1 | h2
          · exact Or.inl h1
          · simp only [List.mem_singleton] at h2; exact Or.inr h2
        · simp only [hAl, ↓reduceIte] at h
          rcases List.mem_append.mp h with h1 | h2
          · exact Or.inl h1
          · simp only [List.mem_singleton] at h2; exact Or.inr h2

theorem checkLink_mask (g : Given) (k : Kind) (acc : Effect × List Nat) (row : Nat × Winlink)
    (sid : Nat) (s : Session) (found : sessionById acc.1.state sid = some s) :
    ∃ s', sessionById (checkLink g k acc row).1.state sid = some s' ∧
      s'.id = s.id ∧ s'.current = s.current ∧ s'.attached = s.attached ∧ s'.links = s.links ∧
      (∀ j, (sid ≠ row.1 ∨ j ≠ row.2.index) → mask s' j = mask s j) ∧
      (sid = row.1 → (s.current ≠ row.2.index ∨ s.attached = 0) →
        mask s' row.2.index = mask s row.2.index ||| k.bit) ∧
      (sid = row.1 → s.current = row.2.index → s.attached ≠ 0 →
        mask s' row.2.index = mask s row.2.index) := by
  obtain ⟨e, al⟩ := acc
  obtain ⟨rid, link⟩ := row
  rw [checkLink_state_eq]
  cases hS : sessionById e.state rid with
  | none =>
    refine ⟨s, found, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, fun _ _ _ => rfl⟩
    intro hEq
    subst hEq
    rw [hS] at found
    cases found
  | some rs =>
    by_cases hSkip : (k != .bell && hasBit (mask rs link.index) k) = true
    · simp only [hSkip, ↓reduceIte]
      refine ⟨s, found, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, fun _ _ _ => rfl⟩
      intro hEq _
      subst hEq
      have hSame : rs = s := Option.some.inj (hS.symm.trans found)
      subst hSame
      have hBit : hasBit (mask rs link.index) k = true := (Bool.and_eq_true _ _).mp hSkip |>.2
      exact (hasBit_or_same _ k hBit).symm
    · simp only [hSkip, ↓reduceIte]
      by_cases hEdit : (rs.current != link.index || rs.attached == 0) = true
      · simp only [hEdit, ↓reduceIte]
        let f : Session → Session := fun ss => if ss.id == rid then noteLink ss link.index k else ss
        have hfId : ∀ ss, (f ss).id = ss.id := fun ss => by
          dsimp only [f]; split <;> rfl
        have hFind : sessionById { e.state with sessions := e.state.sessions.map f } sid = some (f s) := by
          rw [sessionById_map_id e.state f sid hfId, found]; rfl
        have hsId : s.id = sid := by
          unfold sessionById at found
          simpa using List.find?_some found
        refine ⟨f s, hFind, hfId s, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only [f]; split <;> rfl
        · dsimp only [f]; split <;> rfl
        · dsimp only [f]; split <;> rfl
        · intro j hOr
          dsimp only [f]
          by_cases hSid : s.id = rid
          · have hEqRid : sid = rid := hsId.symm.trans hSid
            have hNeJ : j ≠ link.index := hOr.resolve_left (fun h => h hEqRid)
            simp only [hSid, beq_self_eq_true, ↓reduceIte]
            exact mask_noteLink_ne s link.index j k hNeJ
          · simp only [hSid, beq_iff_eq, ↓reduceIte]
        · intro hEq _
          have hSid : s.id = rid := hsId.trans hEq
          simp only [f, hSid, beq_self_eq_true, ↓reduceIte]
          exact mask_noteLink_same s link.index k
        · intro hEq hCur hAtt
          subst hEq
          have hSame : rs = s := Option.some.inj (hS.symm.trans found)
          subst hSame
          simp [hCur, hAtt] at hEdit
      · simp only [hEdit, ↓reduceIte]
        refine ⟨s, found, rfl, rfl, rfl, rfl, fun _ _ => rfl, ?_, fun _ _ _ => rfl⟩
        intro hEq hElig
        subst hEq
        have hSame : rs = s := Option.some.inj (hS.symm.trans found)
        subst hSame
        exfalso
        rcases hElig with hCur | hAtt
        · have : (rs.current != link.index) = true := by simp [hCur]
          simp [this] at hEdit
        · simp [hAtt] at hEdit

theorem foldl_checkLink_mask (g : Given) (k : Kind) (rows : List (Nat × Winlink))
    (e : Effect) (alerted : List Nat) (sid : Nat) (s : Session)
    (found : sessionById e.state sid = some s) :
    ∃ s', sessionById (rows.foldl (checkLink g k) (e, alerted)).1.state sid = some s' ∧
      s'.id = s.id ∧ s'.current = s.current ∧ s'.attached = s.attached ∧ s'.links = s.links ∧
      ∀ j, mask s' j =
        if rows.any (fun r => r.1 == sid && r.2.index == j) && (s.current != j || s.attached == 0) then
          mask s j ||| k.bit
        else mask s j := by
  induction rows generalizing e alerted s with
  | nil =>
    exact ⟨s, found, rfl, rfl, rfl, rfl, fun j => by simp⟩
  | cons row rest ih =>
    obtain ⟨s1, hF1, hId1, hCur1, hAtt1, hLnk1, hOther1, hHit1, hSkip1⟩ :=
      checkLink_mask g k (e, alerted) row sid s found
    obtain ⟨s2, hF2, hId2, hCur2, hAtt2, hLnk2, hMask2⟩ :=
      ih (checkLink g k (e, alerted) row).1 (checkLink g k (e, alerted) row).2 s1 hF1
    refine ⟨s2, hF2, hId2.trans hId1, hCur2.trans hCur1, hAtt2.trans hAtt1, hLnk2.trans hLnk1, ?_⟩
    intro j
    rw [hMask2 j, hCur1, hAtt1]
    cases hElig : (s.current != j || s.attached == 0) with
    | false =>
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hCur : s.current = j := by
        cases hC : s.current == j
        · simp [bne, hC] at hElig
        · simpa using hC
      have hAtt : s.attached ≠ 0 := by
        intro ha; simp [ha] at hElig
      by_cases hHit : sid = row.1 ∧ j = row.2.index
      · obtain ⟨hSidEq, hIdxEq⟩ := hHit
        rw [hIdxEq]
        exact hSkip1 hSidEq (hCur.trans hIdxEq) hAtt
      · have hOr : sid ≠ row.1 ∨ j ≠ row.2.index := by
          by_cases h1 : sid = row.1
          · exact Or.inr (fun h2 => hHit ⟨h1, h2⟩)
          · exact Or.inl h1
        exact hOther1 j hOr
    | true =>
      have hEligP : s.current ≠ j ∨ s.attached = 0 := by
        rcases Bool.or_eq_true_iff.mp hElig with h1 | h2
        · exact Or.inl (by simpa using h1)
        · exact Or.inr (by simpa using h2)
      simp only [Bool.and_true, List.any_cons]
      cases hRow : (row.1 == sid && row.2.index == j) with
      | true =>
        have hSidEq : sid = row.1 := (by simpa using (Bool.and_eq_true _ _).mp hRow |>.1 : row.1 = sid).symm
        have hIdxEq : j = row.2.index := (by simpa using (Bool.and_eq_true _ _).mp hRow |>.2 : row.2.index = j).symm
        simp only [Bool.true_or, ↓reduceIte]
        have hM1 : mask s1 j = mask s j ||| k.bit := by
          rw [hIdxEq]; exact hHit1 hSidEq (by rwa [← hIdxEq])
        rw [hM1]
        cases rest.any (fun r => r.1 == sid && r.2.index == j) with
        | false => rfl
        | true => simp only [↓reduceIte]; rw [Nat.or_assoc, Nat.or_self]
      | false =>
        simp only [Bool.false_or]
        have hOr : sid ≠ row.1 ∨ j ≠ row.2.index := by
          by_cases h1 : sid = row.1
          · subst h1
            right; intro h2; subst h2; simp at hRow
          · exact Or.inl h1
        rw [hOther1 j hOr]

theorem foldl_checkLink_options (g : Given) (k : Kind) (rows : List (Nat × Winlink))
    (acc : Effect × List Nat) :
    (rows.foldl (checkLink g k) acc).1.state.options = acc.1.state.options := by
  induction rows generalizing acc with
  | nil => rfl
  | cons r rs ih => exact (ih _).trans (checkLink_options g k acc r)

theorem checkWindow_single_mask (g : Given) (e : Effect) (win : Nat) (k : Kind)
    (hPend : (e.timers.pending.lookup win).getD 0 = k.bit)
    (hMon : monitored g e.state win k = true)
    (sid : Nat) (s : Session) (found : sessionById e.state sid = some s) :
    ∃ s', sessionById (checkWindow g e win).state sid = some s' ∧
      s'.id = s.id ∧ s'.current = s.current ∧ s'.attached = s.attached ∧ s'.links = s.links ∧
      ∀ j, mask s' j =
        if e.timers.links.any (fun r => r.1 == sid && r.2.window == win && r.2.index == j) &&
            (s.current != j || s.attached == 0) then
          mask s j ||| k.bit
        else mask s j := by
  have hStep : checkWindow g e win =
      ((e.timers.links.filter (fun (_, link) => link.window == win)).foldl (checkLink g k) (e, [])).1 := by
    unfold checkWindow
    rw [hPend]
    cases k with
    | bell =>
      have hb1 : hasBit Kind.bell.bit .bell = true := rfl
      have hb2 : hasBit Kind.bell.bit .activity = false := rfl
      have hb3 : hasBit Kind.bell.bit .silence = false := rfl
      simp only [List.foldl_cons, List.foldl_nil, hb1, hb2, hb3, hMon, Bool.and_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | activity =>
      have hb1 : hasBit Kind.activity.bit .bell = false := rfl
      have hb2 : hasBit Kind.activity.bit .activity = true := rfl
      have hb3 : hasBit Kind.activity.bit .silence = false := rfl
      simp only [List.foldl_cons, List.foldl_nil, hb1, hb2, hb3, hMon, Bool.and_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    | silence =>
      have hb1 : hasBit Kind.silence.bit .bell = false := rfl
      have hb2 : hasBit Kind.silence.bit .activity = false := rfl
      have hb3 : hasBit Kind.silence.bit .silence = true := rfl
      simp only [List.foldl_cons, List.foldl_nil, hb1, hb2, hb3, hMon, Bool.and_true,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hStep]
  obtain ⟨s', hF, hId, hCur, hAtt, hLnk, hM⟩ :=
    foldl_checkLink_mask g k (e.timers.links.filter (fun (_, link) => link.window == win)) e [] sid s found
  refine ⟨s', hF, hId, hCur, hAtt, hLnk, fun j => ?_⟩
  rw [hM j]
  have hAnyEq : (e.timers.links.filter (fun (_, link) => link.window == win)).any (fun r => r.1 == sid && r.2.index == j) =
      e.timers.links.any (fun r => r.1 == sid && r.2.window == win && r.2.index == j) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true]
    constructor
    · rintro ⟨r, ⟨hr, hw⟩, h1, h2⟩
      exact ⟨r, hr, ⟨h1, hw⟩, h2⟩
    · rintro ⟨r, hr, ⟨h1, hw⟩, h2⟩
      exact ⟨r, ⟨hr, hw⟩, h1, h2⟩
  rw [hAnyEq]

theorem refreshLinks_mem (st : State) (timers : Timers) (sid : Nat) (l : Winlink) :
    (sid, l) ∈ (refreshLinks st timers).links ↔ ∃ s ∈ st.sessions, s.id = sid ∧ l ∈ s.links := by
  unfold refreshLinks
  let observed := st.sessions.flatMap fun s => s.links.map (s.id, ·)
  have hObs : (sid, l) ∈ observed ↔ ∃ s ∈ st.sessions, s.id = sid ∧ l ∈ s.links := by
    simp only [observed, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨s, hs, l', hl', h1, h2⟩; subst h2; exact ⟨s, hs, h1, hl'⟩
    · rintro ⟨s, hs, h1, hl⟩; exact ⟨s, hs, l, hl, h1, rfl⟩
  rw [← hObs, List.mem_append]
  constructor
  · rintro (hK | hN)
    · have hC : observed.contains (sid, l) = true := (List.mem_filter.mp hK).2
      exact List.contains_iff_mem.mp hC
    · exact (List.mem_filter.mp hN).1
  · intro hIn
    by_cases hInK : (sid, l) ∈ timers.links.filter observed.contains
    · exact Or.inl hInK
    · refine Or.inr (List.mem_filter.mpr ⟨hIn, ?_⟩)
      simp only [Bool.not_eq_true']
      cases hC : (timers.links.filter observed.contains).contains (sid, l) with
      | false => rfl
      | true => exact (hInK (by simpa using hC)).elim

def paneInput (pane : Nat) : Kind → Input
  | .bell => .bell pane
  | .activity => .activity pane
  | .silence => .tick 0

theorem deliver_pane_linkAlerts (g : Given) (st : State) (timers : Timers)
    (pane : Nat) (k : Kind) (hk : k = .bell ∨ k = .activity)
    (win : Window) (pn : Pane)
    (wf : WellFormed st) (hPane : paneById st pane = some (win, pn))
    (hNoPend : timers.pending.lookup win.id = none)
    (hMon : monitored g st win.id k = true) :
    ∃ e, deliver g st timers (paneInput pane k) = some e ∧
      WellFormed e.state ∧ e.state.options = st.options ∧
      ∀ sid s, sessionById st sid = some s →
        ∃ s', sessionById e.state sid = some s' ∧
          s'.id = s.id ∧ s'.current = s.current ∧ s'.attached = s.attached ∧ s'.links = s.links ∧
          ∀ j, mask s' j =
            if s.links.any (fun l => l.window == win.id && l.index == j) &&
                (s.current != j || s.attached == 0) then
              mask s j ||| k.bit
            else mask s j := by
  let init : Effect := ⟨st, refreshLinks st timers, [], []⟩
  have hDel : deliver g st timers (paneInput pane k) = atPane g init pane k := by
    rcases hk with rfl | rfl <;> rfl
  let st1 : State := if k == .activity then noteActivity st win.id (refreshLinks st timers).now else st
  have hAtEq : atPane g init pane k =
      some (enqueue g (panePayload g { init with state := st1 } pane win.id ("pane-" ++ k.name)) win.id k) := by
    unfold atPane
    simp only [init, hPane, Bind.bind, Option.bind]
    rcases hk with rfl | rfl <;> rfl
  rw [hDel, hAtEq]
  let e1 := panePayload g { init with state := st1 } pane win.id ("pane-" ++ k.name)
  let eOut := enqueue g e1 win.id k
  have hMonOpt : ∀ (stA stB : State), stA.options = stB.options → monitored g stA win.id k = monitored g stB win.id k := by
    intro stA stB hOpt
    unfold monitored Sessions.optionNumber
    rw [hOpt]
  refine ⟨eOut, rfl, ?_, ?_, ?_⟩
  · have hShape := atPane_shape g init pane k eOut hAtEq
    exact (shape_wellFormed eOut.state).mp (hShape.symm ▸ (shape_wellFormed st).mpr wf)
  · have hSt1Opt : st1.options = st.options := by
      dsimp only [st1]; split <;> rfl
    have hE1Mon : monitored g e1.state win.id k = true := (hMonOpt e1.state st hSt1Opt).trans hMon
    have hEnqOpt : eOut.state.options = e1.state.options := by
      unfold eOut enqueue
      simp only [hE1Mon, ↓reduceIte]
      unfold checkWindow
      dsimp only
      have aux : ∀ (ks : List Kind) (flags : Nat) (links : List (Nat × Winlink)) (ef : Effect),
          (ks.foldl (fun e kind =>
            if hasBit flags kind && monitored g e.state win.id kind then
              (links.foldl (checkLink g kind) (e, [])).1 else e) ef).state.options = ef.state.options := by
        intro ks flags links
        induction ks with
        | nil => intro ef; rfl
        | cons hd tl ih =>
          intro ef
          simp only [List.foldl_cons]
          refine (ih _).trans ?_
          split
          · exact foldl_checkLink_options g hd links (ef, [])
          · rfl
      exact aux _ _ _ _
    exact hEnqOpt.trans hSt1Opt
  · intro sid s hSid
    have hSt1Opt : st1.options = st.options := by dsimp only [st1]; split <;> rfl
    have hE1Mon : monitored g e1.state win.id k = true := (hMonOpt e1.state st hSt1Opt).trans hMon
    have hPend0 : ((resetTimer g e1.state e1.timers win.id).pending.lookup win.id).getD 0 = 0 := by
      have hLookup : (resetTimer g e1.state e1.timers win.id).pending.lookup win.id = none := by
        unfold resetTimer
        apply List.lookup_eq_none_iff.mpr
        intro pair hMem
        obtain ⟨⟨wid, fl⟩, hIn, hEq⟩ := List.mem_map.mp hMem
        have hNe : win.id ≠ wid := by
          intro eq; subst eq
          have hB := List.lookup_eq_none_iff.mp hNoPend (win.id, fl) hIn
          simp at hB
        have hFst : pair.1 = wid := by cases hEq; rfl
        simp [hFst, hNe]
      simp [hLookup]
    have hEnqStep : eOut.state = (checkWindow g { e1 with
        timers := { resetTimer g e1.state e1.timers win.id with
          pending := (win.id, k.bit) :: (resetTimer g e1.state e1.timers win.id).pending.filter (·.1 != win.id) } } win.id).state := by
      unfold eOut enqueue
      simp only [hPend0, Nat.zero_or, hE1Mon, ↓reduceIte]
    have hSid1 : ∃ s1, sessionById e1.state sid = some s1 ∧
        s1.id = s.id ∧ s1.current = s.current ∧ s1.attached = s.attached ∧
        s1.links = s.links ∧ (∀ j, mask s1 j = mask s j) := by
      change ∃ s1, sessionById st1 sid = some s1 ∧ _
      dsimp only [st1]
      split
      · let f := fun (ss : Session) =>
          if ss.links.any (·.window == win.id) then
            { ss with windowActivity := (win.id, ((refreshLinks st timers).now, 0)) :: ss.windowActivity.filter (·.1 != win.id) }
          else ss
        have hfId : ∀ ss, (f ss).id = ss.id := fun ss => by dsimp only [f]; split <;> rfl
        have hF : sessionById (noteActivity st win.id (refreshLinks st timers).now) sid = some (f s) := by
          rw [noteActivity, sessionById_map_id st f sid hfId, hSid]; rfl
        refine ⟨f s, hF, hfId s, ?_, ?_, ?_, ?_⟩
        · dsimp only [f]; split <;> rfl
        · dsimp only [f]; split <;> rfl
        · dsimp only [f]; split <;> rfl
        · intro j; dsimp only [f]; split <;> rfl
      · exact ⟨s, hSid, rfl, rfl, rfl, rfl, fun _ => rfl⟩
    obtain ⟨s1, hF1, hId1, hCur1, hAtt1, hLnk1, hM1⟩ := hSid1
    rw [hEnqStep]
    obtain ⟨s', hF', hId', hCur', hAtt', hLnk', hM'⟩ :=
      checkWindow_single_mask g { e1 with
        timers := { resetTimer g e1.state e1.timers win.id with
          pending := (win.id, k.bit) :: (resetTimer g e1.state e1.timers win.id).pending.filter (·.1 != win.id) } }
        win.id k (by simp) hE1Mon sid s1 hF1
    refine ⟨s', hF', hId'.trans hId1, hCur'.trans hCur1, hAtt'.trans hAtt1, hLnk'.trans hLnk1, ?_⟩
    intro j
    rw [hM' j, hCur1, hAtt1, hM1 j]
    have hLinksEq : (resetTimer g e1.state e1.timers win.id).links.any
          (fun r => r.1 == sid && r.2.window == win.id && r.2.index == j) =
        s.links.any (fun l => l.window == win.id && l.index == j) := by
      have hRL : (resetTimer g e1.state e1.timers win.id).links = (refreshLinks st timers).links := rfl
      rw [hRL]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨⟨r1, l⟩, hMem, ⟨rfl, hW⟩, hIdx⟩
        obtain ⟨sx, hsx, hsxId, hlx⟩ := (refreshLinks_mem st timers r1 l).mp hMem
        have hEqS : sx = s := by
          have findS : ∀ (ss : List Session), (ss.map Session.id).Nodup → sx ∈ ss →
              ss.find? (·.id == sx.id) = some sx := by
            intro ss hNd hM
            induction ss with
            | nil => simp at hM
            | cons a as ih =>
              obtain ⟨hFr, hRest⟩ := List.nodup_cons.mp hNd
              rcases List.mem_cons.mp hM with rfl | hM'
              · simp
              · have hNe : a.id ≠ sx.id := fun eq => hFr (eq ▸ List.mem_map_of_mem (f := Session.id) hM')
                simp [hNe, ih hRest hM']
          have hFoundX : sessionById st r1 = some sx := by
            unfold sessionById
            have := findS st.sessions wf.sessionIds hsx
            rwa [hsxId] at this
          exact Option.some.inj (hFoundX.symm.trans hSid)
        subst hEqS
        exact ⟨l, hlx, hW, hIdx⟩
      · rintro ⟨l, hl, hW, hIdx⟩
        have hsMem : s ∈ st.sessions := List.mem_of_find?_eq_some hSid
        have hsId : s.id = sid := by unfold sessionById at hSid; simpa using List.find?_some hSid
        exact ⟨(sid, l), (refreshLinks_mem st timers sid l).mpr ⟨s, hsMem, hsId, hl⟩, ⟨rfl, hW⟩, hIdx⟩
    rw [hLinksEq]

end Tmuxspec.Server.Alerts

namespace Tmuxspec.Server.Queue

open Parse (bytes)

def Result.HoldsStateQueue (P : State → Prop) (Q : QueueData → Prop) : Result → Prop
  | .done q | .blocked q => P q.state ∧ Q q.queue
  | .outside _ | .exhausted => True

theorem runEvents_preserves (p : Params) (P : State → Prop) (preserves : PreservesAll p P)
    (q : QState) (events : List Hooks.Payload) (initial : P q.state) :
    (runEvents p q events).Holds P := by
  unfold runEvents submitEvents
  cases h : events.foldlM (fun data event => enqueueEvent p q.state data event) q.queue with
  | error reason => simp [Bind.bind, Except.bind, Result.Holds]
  | ok data =>
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    exact run_preserves_all p P preserves { q with queue := data } initial

theorem presentAlert_structSame (data : QueueData) (item : Alerts.Presentation) :
    StructSame data (presentAlert data item) := by
  unfold presentAlert
  have s1 : StructSame data (if item.bell then emit data (some item.client) .terminal [7] else data) := by
    split
    · exact emit_structSame data (some item.client) .terminal [7]
    · exact StructSame.refl data
  cases item.message with
  | none => exact s1
  | some msg => exact s1.trans (emit_structSame _ (some item.client) .status msg)

theorem enqueueEvents_foldlM_wf (p : Params) (st : State) (events : List Hooks.Payload)
    (q out : QueueData) (wf : q.WellFormed)
    (ran : events.foldlM (fun data event => enqueueEvent p st data event) q = .ok out) :
    out.WellFormed ∧ out.cfgFinished = q.cfgFinished := by
  induction events generalizing q with
  | nil =>
    simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨wf, rfl⟩
  | cons ev rest ih =>
    simp only [List.foldlM_cons, Bind.bind, Except.bind] at ran
    cases hStep : enqueueEvent p st q ev true with
    | error _ => simp [hStep] at ran
    | ok mid =>
      simp only [hStep] at ran
      obtain ⟨hWf1, hCfg1, _⟩ := enqueueEvent_wf ((wellFormedWith_none_iff q).mpr wf) p st ev true mid hStep
      obtain ⟨hWf2, hCfg2⟩ := ih mid ((wellFormedWith_none_iff mid).mp hWf1) ran
      exact ⟨hWf2, hCfg2.trans hCfg1⟩

theorem submitEvents_wellFormed (p : Params) (q : QState) (events : List Hooks.Payload)
    (next : QState) (wfQ : q.queue.WellFormed)
    (ran : submitEvents p q events = .ok next) :
    next.state = q.state ∧ next.queue.WellFormed ∧ next.queue.cfgFinished = q.queue.cfgFinished := by
  unfold submitEvents at ran
  simp only [Bind.bind, Except.bind] at ran
  cases hF : events.foldlM (fun data event => enqueueEvent p q.state data event) q.queue with
  | error _ => simp [hF] at ran
  | ok data =>
    simp only [hF, Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    obtain ⟨hW, hC⟩ := enqueueEvents_foldlM_wf p q.state events q.queue data wfQ hF
    exact ⟨rfl, hW, hC⟩

theorem postAlerts_wellFormed (p : Params) (q : QState) (effect : Alerts.Effect)
    (next : QState) (wfQ : q.queue.WellFormed)
    (ran : postAlerts p q effect = .ok next) :
    next.state = effect.state ∧ next.queue.WellFormed ∧ next.queue.cfgFinished = q.queue.cfgFinished := by
  unfold postAlerts at ran
  simp only [Bind.bind, Except.bind] at ran
  let d0 : QueueData := { q.queue with alerts := effect.timers }
  have hS0 : StructSame q.queue d0 := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  let d1 := effect.presentation.foldl presentAlert d0
  have hS1 : StructSame d0 d1 := foldl_structSame effect.presentation presentAlert d0 presentAlert_structSame
  have hWf1 : d1.WellFormed := (wellFormedWith_none_iff d1).mp (((wellFormedWith_none_iff q.queue).mpr wfQ).of_structSame (hS0.trans hS1))
  cases hF : effect.events.foldlM (fun data event => enqueueEvent p effect.state data event) d1 with
  | error _ => simp [d1, d0, hF] at ran
  | ok data =>
    simp only [d1, d0, hF, Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    obtain ⟨hW, hC⟩ := enqueueEvents_foldlM_wf p effect.state effect.events d1 data hWf1 hF
    exact ⟨rfl, hW, hC.trans (hS1.cfgFinished.trans hS0.cfgFinished)⟩

theorem sampleMonitor_wf (p : Params) (st : State) (q : QueueData) (mon : Hooks.Monitor)
    (out : QueueData × Hooks.Monitor) (wf : q.WellFormed)
    (ran : sampleMonitor p st q mon = .ok out) :
    out.1.WellFormed ∧ out.1.cfgFinished = q.cfgFinished := by
  unfold sampleMonitor at ran
  dsimp only at ran
  split at ran
  · simp only [Pure.pure, Except.pure, Except.ok.injEq] at ran
    subst ran
    exact ⟨wf, rfl⟩
  · simp only [Bind.bind, Except.bind] at ran
    let now := q.alerts.now
    let stepFn : QueueData × Hooks.Count × List (Find.FindState × Bytes) → Find.FindState →
        Except Bytes (QueueData × Hooks.Count × List (Find.FindState × Bytes)) := fun (q, count, values) target => do
      let inv : Invocation := { current := target }
      let some value := p.expand p.given st q inv target [] mon.spec.template
        | throw (bytes "hook monitor format expansion")
      let key := monitorKey mon.spec.subject target
      let old := get mon.previous key
      let values := put values key value
      if Hooks.monitorChange mon.truthOnly old value then
        let event := monitorPayload mon st target value (old.getD [])
        let q ← enqueueHook p st q event.name event.target (Hooks.formats event) none (some mon.owner) true
        let q ← notifyEventWaiters p st q event
        return (q, ⟨count.fires + 1, now⟩, values)
      return (q, count, values)
    have hFold : ∀ (ts : List Find.FindState) (d : QueueData) (cnt : Hooks.Count)
        (vals : List (Find.FindState × Bytes)) (res : QueueData × Hooks.Count × List (Find.FindState × Bytes)),
        d.WellFormed →
        ts.foldlM stepFn (d, cnt, vals) = .ok res →
        res.1.WellFormed ∧ res.1.cfgFinished = d.cfgFinished := by
      intro ts
      induction ts with
      | nil =>
        intro d cnt vals res dwf h
        simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨dwf, rfl⟩
      | cons t rest ih =>
        intro d cnt vals res dwf h
        rw [List.foldlM_cons] at h
        simp only [Bind.bind, Except.bind] at h
        cases hStep : stepFn (d, cnt, vals) t with
        | error _ => simp [hStep] at h
        | ok mid =>
          simp only [hStep] at h
          have hMidWf : mid.1.WellFormed ∧ mid.1.cfgFinished = d.cfgFinished := by
            dsimp only [stepFn] at hStep
            simp only [Bind.bind, Except.bind] at hStep
            cases hExp : p.expand p.given st d { current := t } t [] mon.spec.template with
            | none => simp [hExp, throw, MonadExceptOf.throw] at hStep
            | some value =>
              simp only [hExp] at hStep
              split at hStep
              · cases hEh : enqueueHook p st d (monitorPayload mon st t value ((get mon.previous (monitorKey mon.spec.subject t)).getD [])).name
                    (monitorPayload mon st t value ((get mon.previous (monitorKey mon.spec.subject t)).getD [])).target
                    (Hooks.formats (monitorPayload mon st t value ((get mon.previous (monitorKey mon.spec.subject t)).getD [])))
                    none (some mon.owner) true with
                | error _ => simp [hEh] at hStep
                | ok d1 =>
                  simp only [hEh] at hStep
                  obtain ⟨hWf1, hCfg1, _⟩ := enqueueHook_wf ((wellFormedWith_none_iff d).mpr dwf) p st _ _ _ none (some mon.owner) true d1 hEh
                  cases hNot : notifyEventWaiters p st d1 (monitorPayload mon st t value ((get mon.previous (monitorKey mon.spec.subject t)).getD [])) with
                  | error _ => simp [hNot] at hStep
                  | ok d2 =>
                    simp only [hNot, Pure.pure, Except.pure, Except.ok.injEq] at hStep
                    subst hStep
                    obtain ⟨hWf2, hCfg2, _⟩ := notifyEventWaiters_wf hWf1 p st _ d2 hNot
                    exact ⟨(wellFormedWith_none_iff d2).mp hWf2, hCfg2.trans hCfg1⟩
              · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hStep
                subst hStep
                exact ⟨dwf, rfl⟩
          obtain ⟨hWf3, hCfg3⟩ := ih mid.1 mid.2.1 mid.2.2 res hMidWf.1 h
          exact ⟨hWf3, hCfg3.trans hMidWf.2⟩
    change (Except.bind ((Hooks.monitorTargets st mon).foldlM stepFn
      (q, mon.count, match mon.spec.subject with | .allPanes | .allWindows => [] | _ => mon.previous))
      fun res => Except.ok (res.1, { mon with previous := res.2.2, count := res.2.1, due := now + 1 })) = .ok out at ran
    cases hF : (Hooks.monitorTargets st mon).foldlM stepFn (q, mon.count, match mon.spec.subject with | .allPanes | .allWindows => [] | _ => mon.previous) with
    | error _ => simp [hF, Except.bind] at ran
    | ok res =>
      simp only [hF, Except.bind, Except.ok.injEq] at ran
      subst ran
      exact hFold _ q mon.count _ res wf hF

theorem sampleMonitors_wf (p : Params) (st : State) (q out : QueueData) (wf : q.WellFormed)
    (ran : sampleMonitors p st q = .ok out) :
    out.WellFormed ∧ out.cfgFinished = q.cfgFinished := by
  unfold sampleMonitors at ran
  simp only [Bind.bind, Except.bind] at ran
  let stepFn : QueueData × List Hooks.Monitor → Hooks.Monitor →
      Except Bytes (QueueData × List Hooks.Monitor) := fun (q, samples) monitor => do
    let (q, monitor) ← sampleMonitor p st q monitor
    return (q, monitor :: samples)
  have hFold : ∀ (ms : List Hooks.Monitor) (d : QueueData) (acc : List Hooks.Monitor)
      (res : QueueData × List Hooks.Monitor),
      d.WellFormed →
      ms.foldlM stepFn (d, acc) = .ok res →
      res.1.WellFormed ∧ res.1.cfgFinished = d.cfgFinished := by
    intro ms
    induction ms with
    | nil =>
      intro d acc res dwf h
      simp only [List.foldlM_nil, Pure.pure, Except.pure, Except.ok.injEq] at h
      subst h
      exact ⟨dwf, rfl⟩
    | cons m rest ih =>
      intro d acc res dwf h
      simp only [List.foldlM_cons, stepFn, Bind.bind, Except.bind] at h
      cases hS : sampleMonitor p st d m with
      | error _ => simp [hS] at h
      | ok pair =>
        simp only [hS, Pure.pure, Except.pure] at h
        obtain ⟨hWf1, hCfg1⟩ := sampleMonitor_wf p st d m pair dwf hS
        obtain ⟨hWf2, hCfg2⟩ := ih pair.1 (pair.2 :: acc) res hWf1 h
        exact ⟨hWf2, hCfg2.trans hCfg1⟩
  change (Except.bind ((q.hookMonitors.filter (monitorLive st)).foldlM stepFn (q, []))
    fun res => Except.ok { res.1 with hookMonitors := res.2.reverse }) = .ok out at ran
  cases hF : (q.hookMonitors.filter (monitorLive st)).foldlM stepFn (q, []) with
  | error _ => simp [hF, Except.bind] at ran
  | ok res =>
    simp only [hF, Except.bind, Except.ok.injEq] at ran
    subst ran
    obtain ⟨hW, hC⟩ := hFold _ q [] res wf hF
    have hS : StructSame res.1 { res.1 with hookMonitors := res.2.reverse } :=
      ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
    exact ⟨(wellFormedWith_none_iff _).mp (((wellFormedWith_none_iff res.1).mpr hW).of_structSame hS), hC⟩

theorem submitInput_shape (p : Params) (q : QState) (input : Alerts.Input) (next : QState)
    (submitted : submitInput p q input = .ok next) :
    Alerts.shape next.state = Alerts.shape q.state := by
  unfold submitInput at submitted
  let initial : Alerts.Effect := ⟨q.state, q.queue.alerts, [], []⟩
  let settled := Alerts.settleSelections p.given initial
  change (do
    let some delivered := Alerts.deliver p.given settled.state settled.timers input
      | throw (bytes "no such alert pane")
    let state ← postAlerts p q { delivered with
      events := settled.events ++ delivered.events
      presentation := settled.presentation ++ delivered.presentation }
    match input with
    | .tick _ => return { state with queue := ← sampleMonitors p state.state state.queue }
    | _ => return state) = .ok next at submitted
  cases h : Alerts.deliver p.given settled.state settled.timers input with
  | none => simp [h, throw, MonadExceptOf.throw] at submitted
  | some delivered =>
    let combined : Alerts.Effect := { delivered with
      events := settled.events ++ delivered.events
      presentation := settled.presentation ++ delivered.presentation }
    have frame := (Alerts.deliver_shape p.given settled.state settled.timers input delivered h).trans
      (Alerts.settleSelections_shape p.given initial)
    have postShape (state : QState) (post : postAlerts p q combined = .ok state) :
        state.state = delivered.state := by
      simp only [postAlerts, Bind.bind, Except.bind] at post
      split at post <;> simp_all [Pure.pure, Except.pure]
      exact congrArg QState.state post.symm
    simp only [h] at submitted
    change (postAlerts p q combined >>= _) = .ok next at submitted
    cases hpost : postAlerts p q combined with
    | error reason => simp [hpost, Bind.bind, Except.bind] at submitted
    | ok state =>
      have post := postShape state hpost
      simp only [hpost, Bind.bind, Except.bind] at submitted
      cases input with
      | activity _ | bell _ =>
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at submitted
        rw [← submitted, post]
        exact frame
      | tick _ =>
        cases sampled : sampleMonitors p state.state state.queue with
        | error reason => simp [sampled, Bind.bind, Except.bind] at submitted
        | ok data =>
          simp [sampled, Bind.bind, Except.bind, Pure.pure, Except.pure] at submitted
          rw [← submitted]
          exact congrArg Alerts.shape post |>.trans frame

theorem submitInput_wellFormed (p : Params) (q : QState) (input : Alerts.Input) (next : QState)
    (wfS : WellFormed q.state) (wfQ : q.queue.WellFormed)
    (submitted : submitInput p q input = .ok next) :
    WellFormed next.state ∧ next.queue.WellFormed ∧ next.queue.cfgFinished = q.queue.cfgFinished := by
  have hWfS : WellFormed next.state :=
    (Alerts.shape_wellFormed next.state).mp
      ((submitInput_shape p q input next submitted).symm ▸ (Alerts.shape_wellFormed q.state).mpr wfS)
  refine ⟨hWfS, ?_⟩
  unfold submitInput at submitted
  let initial : Alerts.Effect := ⟨q.state, q.queue.alerts, [], []⟩
  let settled := Alerts.settleSelections p.given initial
  change (do
    let some delivered := Alerts.deliver p.given settled.state settled.timers input
      | throw (bytes "no such alert pane")
    let state ← postAlerts p q { delivered with
      events := settled.events ++ delivered.events
      presentation := settled.presentation ++ delivered.presentation }
    match input with
    | .tick _ => return { state with queue := ← sampleMonitors p state.state state.queue }
    | _ => return state) = .ok next at submitted
  cases h : Alerts.deliver p.given settled.state settled.timers input with
  | none => simp [h, throw, MonadExceptOf.throw] at submitted
  | some delivered =>
    let combined : Alerts.Effect := { delivered with
      events := settled.events ++ delivered.events
      presentation := settled.presentation ++ delivered.presentation }
    simp only [h] at submitted
    change (postAlerts p q combined >>= _) = .ok next at submitted
    cases hpost : postAlerts p q combined with
    | error reason => simp [hpost, Bind.bind, Except.bind] at submitted
    | ok state =>
      obtain ⟨_, hWf1, hCfg1⟩ := postAlerts_wellFormed p q combined state wfQ hpost
      simp only [hpost, Bind.bind, Except.bind] at submitted
      cases input with
      | activity _ | bell _ =>
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at submitted
        subst submitted
        exact ⟨hWf1, hCfg1⟩
      | tick _ =>
        cases sampled : sampleMonitors p state.state state.queue with
        | error reason => simp [sampled, Bind.bind, Except.bind] at submitted
        | ok data =>
          simp only [sampled, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at submitted
          subst submitted
          obtain ⟨hWf2, hCfg2⟩ := sampleMonitors_wf p state.state state.queue data hWf1 sampled
          exact ⟨hWf2, hCfg2.trans hCfg1⟩

theorem run_state_queue_wellFormed (p : Params) (preserves : PreservesAll p WellFormed)
    (safe : QueueSafe p) (q : QState)
    (wfS : WellFormed q.state) (wfQ : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) :
    (run p q).HoldsStateQueue WellFormed (fun d => d.WellFormed ∧ d.cfgFinished = true) := by
  have hS := run_preserves_all p WellFormed preserves q wfS
  have hQ := run_wellFormed p q safe wfQ hCfg
  cases hR : run p q with
  | done r =>
    simp only [hR, Result.Holds] at hS
    simp only [hR, Result.HoldsQueue] at hQ
    exact ⟨hS, hQ⟩
  | blocked r =>
    simp only [hR, Result.Holds] at hS
    simp only [hR, Result.HoldsQueue] at hQ
    exact ⟨hS, hQ⟩
  | outside _ => trivial
  | exhausted => trivial

theorem runEvents_state_queue_wellFormed (p : Params) (preserves : PreservesAll p WellFormed)
    (safe : QueueSafe p) (q : QState) (events : List Hooks.Payload)
    (wfS : WellFormed q.state) (wfQ : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) :
    (runEvents p q events).HoldsStateQueue WellFormed (fun d => d.WellFormed ∧ d.cfgFinished = true) := by
  unfold runEvents
  cases hSub : submitEvents p q events with
  | error _ => trivial
  | ok next =>
    obtain ⟨hSt, hWfQ, hCfgQ⟩ := submitEvents_wellFormed p q events next wfQ hSub
    exact run_state_queue_wellFormed p preserves safe next (hSt.symm ▸ wfS) hWfQ (hCfgQ.trans hCfg)

theorem runInput_wellFormed (p : Params) (preserves : PreservesAll p WellFormed)
    (q : QState) (input : Alerts.Input) (initial : WellFormed q.state) :
    (runInput p q input).Holds WellFormed := by
  unfold runInput
  cases h : submitInput p q input with
  | error reason => trivial
  | ok supplied =>
    exact run_preserves_all p WellFormed preserves supplied
      ((Alerts.shape_wellFormed supplied.state).mp
        ((submitInput_shape p q input supplied h).symm ▸ (Alerts.shape_wellFormed q.state).mpr initial))

theorem runInput_state_queue_wellFormed (p : Params) (preserves : PreservesAll p WellFormed)
    (safe : QueueSafe p) (q : QState) (input : Alerts.Input)
    (wfS : WellFormed q.state) (wfQ : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) :
    (runInput p q input).HoldsStateQueue WellFormed (fun d => d.WellFormed ∧ d.cfgFinished = true) := by
  unfold runInput
  cases hSub : submitInput p q input with
  | error _ => trivial
  | ok supplied =>
    obtain ⟨hWfS, hWfQ, hCfgQ⟩ := submitInput_wellFormed p q input supplied wfS wfQ hSub
    exact run_state_queue_wellFormed p preserves safe supplied hWfS hWfQ (hCfgQ.trans hCfg)

theorem run_idle_done (p : Params) (q : QState)
    (hEmpty : ∀ e ∈ q.queue.queues, e.2 = []) (hJobs : q.queue.jobs = []) :
    run p q = .done q := by
  have hReadyFalse : ∀ k, (items q.queue k).head?.any (·.phase != .waiting) = false := by
    intro k
    unfold items get
    cases hF : q.queue.queues.find? (·.1 == k) with
    | none => rfl
    | some e =>
      have hNil := hEmpty e (List.mem_of_find?_eq_some hF)
      simp [hNil]
  have hDropNil : ∀ keys : List (Option Nat),
      keys.dropWhile (fun k => !((items q.queue k).head?.any (·.phase != .waiting))) = [] := by
    intro keys
    induction keys with
    | nil => rfl
    | cons k ks ih => simp [List.dropWhile_cons, hReadyFalse k, ih]
  have hAct : action p q.queue (startScan q.state) = .stop := by
    unfold action startScan
    simp [hDropNil, hJobs]
  have hStop : stopped q = .done q := by
    unfold stopped
    have hAny : q.queue.queues.any (fun entry => !entry.2.isEmpty) = false := by
      cases hA : q.queue.queues.any (fun entry => !entry.2.isEmpty) with
      | false => rfl
      | true =>
        obtain ⟨e, he, hne⟩ := List.any_eq_true.mp hA
        simp [hEmpty e he] at hne
    simp [hAny]
  unfold run
  cases p.fuel with
  | zero => simp [drain, hAct, hStop]
  | succ f => simp [drain, hAct, advance, hStop]

theorem runInput_pane_done_linkAlerts (p : Params) (q : QState)
    (pane : Nat) (k : Alerts.Kind) (hk : k = .bell ∨ k = .activity)
    (win : Window) (pn : Pane)
    (wfS : WellFormed q.state) (wfQ : q.queue.WellFormed)
    (hIdle : ∀ e ∈ q.queue.queues, e.2 = []) (hJobs : q.queue.jobs = [])
    (hNoEvW : q.queue.eventWaiters = []) (hNoSched : q.queue.alerts.scheduled = [])
    (hNoPend : q.queue.alerts.pending.lookup win.id = none)
    (hPane : paneById q.state pane = some (win, pn))
    (hMon : Alerts.monitored p.given q.state win.id k = true)
    (hNoHooks : ∀ name, Hooks.registered p.given.catalog q.state name = false) :
    ∃ next,
      runInput p q (Alerts.paneInput pane k) = .done next ∧
      WellFormed next.state ∧ next.queue.WellFormed ∧
      next.queue.cfgFinished = q.queue.cfgFinished ∧
      ∀ sid s, sessionById q.state sid = some s →
        ∃ s', sessionById next.state sid = some s' ∧
          s'.id = s.id ∧ s'.current = s.current ∧ s'.attached = s.attached ∧ s'.links = s.links ∧
          ∀ j, Alerts.mask s' j =
            if s.links.any (fun l => l.window == win.id && l.index == j) &&
                (s.current != j || s.attached == 0) then
              Alerts.mask s j ||| k.bit
            else Alerts.mask s j := by
  let input : Alerts.Input := Alerts.paneInput pane k
  have hSettle : Alerts.settleSelections p.given ⟨q.state, q.queue.alerts, [], []⟩ =
      ⟨q.state, { q.queue.alerts with scheduled := [] }, [], []⟩ := by
    simp [Alerts.settleSelections, hNoSched]
  obtain ⟨e, hDel, hWfE, hOptE, hMasks⟩ := Alerts.deliver_pane_linkAlerts p.given q.state
    { q.queue.alerts with scheduled := [] } pane k hk win pn wfS hPane hNoPend hMon
  have hRegFalse : ∀ (st1 : State) (name : Bytes), st1.options = q.state.options →
      Hooks.registered p.given.catalog st1 name = false := by
    intro st1 name hOpt
    have := hNoHooks name
    simpa [Hooks.registered, hOpt] using this
  have hEvNoop : ∀ (evs : List Hooks.Payload) (d : QueueData),
      d.eventWaiters = [] →
      (∀ ev ∈ evs, (ev.snapshot.getD e.state).options = q.state.options) →
      evs.foldlM (fun data event => enqueueEvent p e.state data event) d = .ok d := by
    intro evs
    induction evs with
    | nil => intro d _ _; rfl
    | cons ev rest ih =>
      intro d hEW hOpts
      have hReg := hRegFalse (ev.snapshot.getD e.state) ev.name (hOpts ev (List.mem_cons_self ..))
      have hOne : enqueueEvent p e.state d ev true = .ok d := by
        unfold enqueueEvent notifyEventWaiters
        simp only [hReg, hEW, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          List.foldlM_nil, Bind.bind, Except.bind, Pure.pure, Except.pure, List.reverse_nil]
        congr 1
        cases d
        simp_all
      simp only [List.foldlM_cons, Bind.bind, Except.bind, hOne]
      exact ih d hEW (fun x hx => hOpts x (List.mem_cons_of_mem ev hx))
  have hAllSnapOpt : ∀ ev ∈ e.events, (ev.snapshot.getD e.state).options = q.state.options := by
    have hCL : ∀ (kk : Alerts.Kind) (rows : List (Nat × Winlink)) (acc : Alerts.Effect × List Nat),
        acc.1.state.options = q.state.options →
        (∀ ev' ∈ acc.1.events, (ev'.snapshot.getD e.state).options = q.state.options) →
        (rows.foldl (Alerts.checkLink p.given kk) acc).1.state.options = q.state.options ∧
        ∀ ev' ∈ (rows.foldl (Alerts.checkLink p.given kk) acc).1.events,
          (ev'.snapshot.getD e.state).options = q.state.options := by
      intro kk rows
      induction rows with
      | nil => intro acc hO hE; exact ⟨hO, hE⟩
      | cons r rs ih =>
        intro acc hO hE
        have hOptNext : (Alerts.checkLink p.given kk acc r).1.state.options = q.state.options :=
          (Alerts.checkLink_options p.given kk acc r).trans hO
        apply ih _ hOptNext
        intro ev' hev'
        rcases Alerts.checkLink_events_mem p.given kk acc.1 acc.2 r ev' hev' with hOld | hNew
        · exact hE ev' hOld
        · rw [hNew]
          simp only [Hooks.forLink, Option.getD_some]
          exact hOptNext
    have hCW : ∀ (ef : Alerts.Effect), ef.state.options = q.state.options →
        (∀ ev' ∈ ef.events, (ev'.snapshot.getD e.state).options = q.state.options) →
        ∀ ev' ∈ (Alerts.checkWindow p.given ef win.id).events,
          (ev'.snapshot.getD e.state).options = q.state.options := by
      intro ef hO hE
      unfold Alerts.checkWindow
      have hFoldK : ∀ (ks : List Alerts.Kind) (flags : Nat) (links : List (Nat × Winlink)) (ef0 : Alerts.Effect),
          ef0.state.options = q.state.options →
          (∀ ev' ∈ ef0.events, (ev'.snapshot.getD e.state).options = q.state.options) →
          (ks.foldl (fun ef kind =>
            if Alerts.hasBit flags kind && Alerts.monitored p.given ef.state win.id kind then
              (links.foldl (Alerts.checkLink p.given kind) (ef, [])).1 else ef) ef0).state.options = q.state.options ∧
          ∀ ev' ∈ (ks.foldl (fun ef kind =>
            if Alerts.hasBit flags kind && Alerts.monitored p.given ef.state win.id kind then
              (links.foldl (Alerts.checkLink p.given kind) (ef, [])).1 else ef) ef0).events,
            (ev'.snapshot.getD e.state).options = q.state.options := by
        intro ks flags links
        induction ks with
        | nil => intro ef0 h0 hE0; exact ⟨h0, hE0⟩
        | cons kk ks' ih =>
          intro ef0 h0 hE0
          simp only [List.foldl_cons]
          apply ih
          · split
            · exact (hCL kk links (ef0, []) h0 hE0).1
            · exact h0
          · split
            · exact (hCL kk links (ef0, []) h0 hE0).2
            · exact hE0
      exact (hFoldK _ _ _ ef hO hE).2
    have hDelEq : Alerts.deliver p.given q.state { q.queue.alerts with scheduled := [] } (Alerts.paneInput pane k) =
        Alerts.atPane p.given ⟨q.state, Alerts.refreshLinks q.state { q.queue.alerts with scheduled := [] }, [], []⟩ pane k := by
      rcases hk with rfl | rfl <;> rfl
    rw [hDelEq] at hDel
    unfold Alerts.atPane at hDel
    simp only [hPane, Bind.bind, Option.bind, Option.some.injEq] at hDel
    intro ev hEv
    rw [← hDel] at hEv
    let e0 : Alerts.Effect := ⟨q.state, Alerts.refreshLinks q.state { q.queue.alerts with scheduled := [] }, [], []⟩
    let eMid : Alerts.Effect := if k == .activity then { e0 with state := Alerts.noteActivity q.state win.id e0.timers.now } else e0
    let eInit : Alerts.Effect := Alerts.panePayload p.given eMid pane win.id ("pane-" ++ k.name)
    have hInitOpt : eInit.state.options = q.state.options := by
      dsimp only [eInit, Alerts.panePayload, eMid]; split <;> rfl
    have hEvInit : ∀ ev' ∈ eInit.events, (ev'.snapshot.getD e.state).options = q.state.options := by
      intro ev' hev'
      have hMidNil : eMid.events = [] := by dsimp only [eMid]; split <;> rfl
      simp only [eInit, Alerts.panePayload, hMidNil, List.nil_append, List.mem_singleton] at hev'
      subst hev'
      simp only [Hooks.forPane, Option.getD_some]
      exact hInitOpt
    change ev ∈ (Alerts.enqueue p.given eInit win.id k).events at hEv
    unfold Alerts.enqueue at hEv
    dsimp only at hEv
    by_cases hM : Alerts.monitored p.given eInit.state win.id k = true
    · simp only [hM, ↓reduceIte] at hEv
      exact hCW { eInit with timers := { Alerts.resetTimer p.given eInit.state eInit.timers win.id with
          pending := (win.id, ((Alerts.resetTimer p.given eInit.state eInit.timers win.id).pending.lookup win.id).getD 0 ||| k.bit) ::
            (Alerts.resetTimer p.given eInit.state eInit.timers win.id).pending.filter (·.1 != win.id) } }
        hInitOpt hEvInit ev hEv
    · simp only [hM, ↓reduceIte] at hEv
      exact hEvInit ev hEv
  let d0 : QueueData := { q.queue with alerts := e.timers }
  let d1 : QueueData := e.presentation.foldl presentAlert d0
  have hPresS : StructSame q.queue d1 :=
    (show StructSame q.queue d0 from ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩).trans
      (foldl_structSame e.presentation presentAlert d0 presentAlert_structSame)
  have hPost : postAlerts p q e = .ok ⟨e.state, d1⟩ := by
    unfold postAlerts
    simp only [Bind.bind, Except.bind]
    have hEW1 : d1.eventWaiters = [] := hPresS.eventWaiters.trans hNoEvW
    rw [hEvNoop e.events d1 hEW1 hAllSnapOpt]
    rfl
  have hSub : submitInput p q input = .ok ⟨e.state, d1⟩ := by
    unfold submitInput
    dsimp only [input]
    rw [hSettle, hDel]
    simp only [List.nil_append, Bind.bind, Except.bind]
    have hComb : ({ e with events := e.events, presentation := e.presentation } : Alerts.Effect) = e := rfl
    rw [hComb, hPost]
    dsimp only [Alerts.paneInput]
    rcases hk with rfl | rfl <;> rfl
  obtain ⟨hWfS', hWfQ', hCfg'⟩ := submitInput_wellFormed p q input ⟨e.state, d1⟩ wfS wfQ hSub
  have hRun : run p ⟨e.state, d1⟩ = .done ⟨e.state, d1⟩ :=
    run_idle_done p ⟨e.state, d1⟩ (fun entry he => hIdle entry (hPresS.queues ▸ he))
      (hPresS.jobs.trans hJobs)
  refine ⟨⟨e.state, d1⟩, ?_, hWfS', hWfQ', hCfg', hMasks⟩
  unfold runInput
  change (match submitInput p q input with | .ok q => run p q | .error reason => .outside reason) = _
  rw [hSub]
  exact hRun

end Tmuxspec.Server.Queue
