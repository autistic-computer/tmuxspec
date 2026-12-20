import Tmuxspec.Find.DispatchThm
import Tmuxspec.Find.ValidThm

namespace Tmuxspec.Find.Strong

open Resolution

def sessionStep (ev : Eval) (parts : Parts) : Result :=
  match parts.session with
  | some text => (getSession ev {} text).mapError
      (diagnostic ev.flags (ascii "can't find session: " ++ text))
  | none => .ok {}

def windowStep (ev : Eval) (parts : Parts) (st : FindState) : Result :=
  match parts.window with
  | some text =>
    (if parts.session.isSome then getWindowInSession ev st text
      else getWindow ev st text parts.windowOnly).mapError
      (diagnostic ev.flags (ascii "can't find window: " ++ text))
  | none => .ok st

def paneStep (ev : Eval) (parts : Parts) (st : FindState) : Result :=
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

theorem resolveParts_steps {ev : Eval} :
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

theorem error_of_bind {first : Result} {next : FindState → Result}
    (h : first >>= next = .error err) :
    first = .error err ∨ ∃ state, first = .ok state ∧ next state = .error err := by
  cases first with
  | error e => cases h; exact Or.inl rfl
  | ok state => exact Or.inr ⟨state, rfl, h⟩

def searchedParts (target : Option Bytes) (type : FindType) : Parts :=
  let p := splitTarget (target.getD []) type
  { p with session := preparePart p.session (hasExactPrefix p.session) []
           window := preparePart p.window (hasExactPrefix p.window) windowAliases
           pane := preparePart p.pane false paneAliases }

inductive SearchedFailure (p : Parts) : Bytes → Prop where
  | current : SearchedFailure p (ascii "no current target")
  | client : SearchedFailure p (ascii "no current client")
  | mouse : SearchedFailure p (ascii "no mouse target")
  | marked : SearchedFailure p (ascii "no marked target")
  | paneHere : SearchedFailure p (ascii "can't specify pane here")
  | session : p.session = some text → SearchedFailure p (ascii "can't find session: " ++ text)
  | window : p.window = some text → SearchedFailure p (ascii "can't find window: " ++ text)
  | pane : p.pane = some text → SearchedFailure p (ascii "can't find pane: " ++ text)

theorem searched_failure_of_map {trial : Trial} (kind : SearchedFailure p message)
    (h : trial.mapError (diagnostic flags message) = .error err) :
    SearchedFailure p err.message := by
  cases trial with
  | ok state => contradiction
  | error state =>
    cases h
    exact kind

theorem searched_failure_parts {ev : Eval} (h : resolveParts ev parts = .error err) :
    SearchedFailure parts err.message := by
  rw [resolveParts_steps] at h
  by_cases reject : (parts.pane.isSome && ev.flags.windowIndex) = true
  · simp only [ite_eq_left reject] at h
    cases h
    exact .paneHere
  · simp only [ite_eq_right reject] at h
    rcases error_of_bind h with session | ⟨initial, _, afterSession⟩
    · unfold sessionStep at session
      split at session
      · exact searched_failure_of_map (.session (by assumption)) session
      · contradiction
    · rcases error_of_bind afterSession with window | ⟨win, _, afterWindow⟩
      · unfold windowStep at window
        split at window
        · exact searched_failure_of_map (.window (by assumption)) window
        · contradiction
      · unfold paneStep at afterWindow
        split at afterWindow
        · exact searched_failure_of_map (.pane (by assumption)) afterWindow
        · split at afterWindow
          · contradiction
          · split at afterWindow <;> contradiction

theorem searched_failure_withCurrent {ev : Eval}
    (h : resolveWithCurrent ev ctx target type = .error err) :
    SearchedFailure (searchedParts target type) err.message := by
  unfold resolveWithCurrent at h
  dsimp only at h
  split at h
  · contradiction
  · split at h
    · split at h
      · contradiction
      · cases h
        exact .client
    · split at h
      · simp only [fromMouse, throwThe, throw, bind, Except.bind] at h
        cases h
        exact .mouse
      · split at h
        · split at h
          · contradiction
          · change Except.error _ = Except.error _ at h
            cases h
            exact .marked
        · exact searched_failure_parts h

theorem resolve_failed_message
    (h : resolve g srv ctx target type flags = .failed message reported st) :
    SearchedFailure (searchedParts target type) message := by
  unfold resolve at h
  split at h
  · cases h
    exact .current
  next current selected =>
    split at h
    · cases run : resolveWithCurrent ⟨g, srv, current, flags⟩ ctx target type with
      | ok result => simp [run, toOutcome] at h
      | error err =>
        simp [run, toOutcome] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact searched_failure_withCurrent run
    · contradiction

theorem validState_refs_present (h : validState srv st = true) :
    st.session.isSome = true ∧ st.link.isSome = true ∧
      st.window.isSome = true ∧ st.pane.isSome = true := by
  unfold validState at h
  split at h
  · simp_all
  · contradiction

theorem resolve_found_valid (wf : WellFormed srv) (sound : GivenSound g srv)
    (h : resolve g srv ctx target type flags = .found st)
    (ordinary : isClientTarget target = false) :
    validState srv st = true ↔ st.link.isSome = true := by
  constructor
  · exact fun v => (validState_refs_present v).2.1
  · intro link
    rcases resolve_found_shape wf sound h with v | ⟨special, _⟩ | ⟨_, dest, _⟩
    · exact v
    · simp [ordinary] at special
    · obtain ⟨_, _, _, _, _, _, absent, _⟩ := dest
      simp [absent] at link

theorem scan_one_mem {test : α → Bool} {items : List α} {a : α}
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

theorem session_trial_hit {ev : Eval} (h : getSession ev st text = .ok result) :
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

def SafeIndex (st : FindState) : Prop :=
  st.link.isSome = true ∨ 0 ≤ st.index

def SafeIndexTrial : Trial → Prop
  | .ok st => SafeIndex st
  | .error _ => True

theorem selectLink_safeIndex : SafeIndex (selectLink st s l) := Or.inl rfl

theorem tryLink_safeIndex : SafeIndexTrial (tryLink st s opt) := by
  cases opt
  · trivial
  · exact selectLink_safeIndex

theorem bestLink_safeIndex : SafeIndexTrial (bestLink st s wid) := by
  unfold bestLink
  split
  · exact selectLink_safeIndex
  · trivial

theorem windowNames_safeIndex : SafeIndexTrial (windowNames ev st s text) := by
  rw [window_names_order]
  cases windowNameChoices ev.g ev.srv ev.flags.exactWindow s text with
  | nil => trivial
  | cons l rest => cases rest <;> first | exact selectLink_safeIndex | trivial

theorem windowInSession_safeIndex (mode : ev.flags.windowIndex = true) :
    SafeIndexTrial (getWindowInSession ev st text) := by
  unfold getWindowInSession
  dsimp only
  split
  next s lookup =>
    by_cases id : starts text 64 = true
    · simp only [ite_eq_left id]
      cases windowByIdText ev.srv text with
      | none => trivial
      | some w =>
        by_cases has : (!sessionHas s w.id) = true
        · simp [has, bind, Except.bind, throw, MonadExceptOf.throw, throwThe, SafeIndexTrial]
        · simp only [ite_eq_right has]
          exact bestLink_safeIndex
    · simp only [ite_eq_right id]
      by_cases offsetForm : (!ev.flags.exactWindow && startsOffset text) = true
      · simp only [ite_eq_left offsetForm]
        cases offset text with
        | none => trivial
        | some delta =>
          cases hl : currentLink s with
          | none => trivial
          | some l =>
            simp only [mode, ite_true]
            split
            · trivial
            · exact Or.inl (by simp [useCurrentLink, setLink, hl])
      · simp only [ite_eq_right offsetForm, mode, ite_true]
        have numeric : SafeIndexTrial
            (if !startsOffset text then
              if let some index := strtonum text 0 intMax then
                if let some l := linkAt s index.toNat then
                  pure (selectLink (useCurrentLink st s) s l)
                else pure { setLink (useCurrentLink st s) s none with index }
              else windowNames ev (useCurrentLink st s) s text
            else windowNames ev (useCurrentLink st s) s text) := by
          split
          · split
            · rename_i i parsed
              split
              · exact selectLink_safeIndex
              · exact Or.inr (strtonum_bounds parsed).1
            · exact windowNames_safeIndex
          · exact windowNames_safeIndex
        by_cases exactMode : (!ev.flags.exactWindow) = true
        · simp only [ite_eq_left exactMode]
          split
          · exact tryLink_safeIndex
          · split
            · exact tryLink_safeIndex
            · split
              · exact tryLink_safeIndex
              · exact numeric
        · simp only [ite_eq_right exactMode]
          exact numeric
  next => trivial

theorem window_safeIndex (wf : WellFormed ev.srv) (mode : ev.flags.windowIndex = true) :
    SafeIndexTrial (getWindow ev st text only) := by
  cases id : starts text 64 with
  | true =>
    simp only [getWindow, id, ite_true]
    cases windowByIdText ev.srv text with
    | none => trivial
    | some w =>
      simp only [bestHost]
      split
      · exact bestLink_safeIndex
      · trivial
  | false =>
    rw [getWindow_fallback id]
    cases hit : getWindowInSession ev { st with session := ev.current.session } text with
    | ok found =>
      have safe := windowInSession_safeIndex
        (st := { st with session := ev.current.session }) (text := text) mode
      rwa [hit] at safe
    | error retained =>
      cases only
      · cases h : getSession ev retained text with
        | error err => simp only [h, Bool.false_eq_true, ite_false, Except.bind, SafeIndexTrial]
        | ok found =>
          obtain ⟨s, mem, rfl⟩ := session_trial_hit h
          obtain ⟨l, _, _, _, _, current, _⟩ := current_objects wf mem
          simp only [h, Except.bind, setSession, Option.map_some, Option.bind_some,
            session_by_id wf mem, mode, ite_true, Bool.false_eq_true, ite_false]
          exact Or.inl (by simp [useCurrentLink, setLink, current])
      · trivial

theorem parts_safeIndex (wf : WellFormed ev.srv) (valid : validState ev.srv ev.current = true)
    (mode : ev.flags.windowIndex = true) (h : resolveParts ev parts = .ok st) : SafeIndex st := by
  rw [resolveParts_steps] at h
  cases hp : parts.pane with
  | some p => simp [hp, mode] at h
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false] at h
    cases hs : sessionStep ev parts with
    | error err => simp [hs, bind, Except.bind] at h
    | ok initial =>
      simp only [hs, bind, Except.bind] at h
      cases hw : parts.window with
      | some w =>
        let trial := if parts.session.isSome then getWindowInSession ev initial w
          else getWindow ev initial w parts.windowOnly
        have safe : SafeIndexTrial trial := by
          dsimp only [trial]
          split
          · exact windowInSession_safeIndex mode
          · exact window_safeIndex wf mode
        have step : windowStep ev parts initial = trial.mapError
            (diagnostic ev.flags (ascii "can't find window: " ++ w)) := by
          simp only [windowStep, hw, trial]
        rw [step] at h
        cases ht : trial with
        | error err => simp only [ht, Except.mapError] at h; contradiction
        | ok win =>
          simp only [ht, Except.mapError, paneStep, hp, hw, Option.isSome_some, ite_true] at h
          by_cases linked : win.link.isSome = true
          · simp only [linked, ite_true] at h
            cases h
            exact Or.inl linked
          · simp only [linked] at h
            cases h
            rwa [ht] at safe
      | none =>
        simp only [windowStep, hw, paneStep, hp, Option.isSome_none,
          Bool.false_eq_true, ite_false] at h
        have defaultSafe : SafeIndex (defaultTarget ev) :=
          Or.inl (by simpa only [defaultTarget, mode, ite_true] using
            (validState_refs_present valid).2.1)
        cases hsession : parts.session with
        | none =>
          simp [sessionStep, hsession] at hs
          subst initial
          cases h
          exact defaultSafe
        | some text =>
          simp only [sessionStep, hsession, Except.mapError] at hs
          cases ht : getSession ev {} text with
          | error err => simp [ht] at hs
          | ok out =>
            simp [ht] at hs
            subst out
            obtain ⟨s, mem, rfl⟩ := session_trial_hit ht
            obtain ⟨l, _, _, _, _, cur, _⟩ := current_objects wf mem
            simp [setSession, from_session wf mem] at h
            subst st
            exact Or.inl (by simp [sessionTargetState, cur])

theorem resolve_nonnegative_slot (wf : WellFormed srv)
    (h : resolve g srv ctx target type flags = .found st)
    (mode : flags.windowIndex = true) (session : st.session.isSome = true)
    (noLink : st.link = none) : 0 ≤ st.index := by
  unfold resolve at h
  split at h
  · contradiction
  next current cur =>
    have valid := selected_valid wf cur
    simp only [valid, ite_true] at h
    cases run : resolveWithCurrent ⟨g, srv, current, flags⟩ ctx target type with
    | error err => simp [run, toOutcome] at h
    | ok result =>
      simp [run, toOutcome] at h
      subst result
      have safe : SafeIndex st := by
        unfold resolveWithCurrent at run
        dsimp only at run
        split at run
        · cases run
          exact Or.inl (by simpa [defaultTarget, mode] using (validState_refs_present valid).2.1)
        · split at run
          · split at run
            · cases run
              contradiction
            · contradiction
          · split at run
            · simp [fromMouse, throwThe, throw, bind, Except.bind] at run
            · split at run
              · split at run
                · rename_i hmark
                  cases run
                  exact Or.inl (validState_refs_present hmark).2.1
                · contradiction
              · exact parts_safeIndex wf valid mode run
      exact safe.resolve_left (by simp [noLink])

theorem resolve_found_consistent (wf : WellFormed srv) (sound : GivenSound g srv)
    (h : resolve g srv ctx target type flags = .found st) :
    ConsistentState srv st ∧ st.window.isSome = true ∧
      ((st.link.isSome = true ∧ st.pane.isSome = true) ∨
        (flags.windowIndex = true ∧ DestinationState srv st ∧ st.pane = none ∧ 0 ≤ st.index)) ∧
      (st.session = none → isClientTarget target = true) := by
  refine ⟨Tmuxspec.Find.resolve_found_consistent wf sound h, ?_, ?_, ?_⟩
  · rcases resolve_found_shape wf sound h with v | ⟨_, full, v, rfl⟩ | ⟨_, dest, _⟩
    · exact (validState_refs_present v).2.2.1
    · exact (validState_refs_present v).2.2.1
    · obtain ⟨_, _, _, _, _, hw, _, _⟩ := dest
      simp [hw]
  · rcases resolve_found_shape wf sound h with v | ⟨_, full, v, rfl⟩ | ⟨mode, dest, pane⟩
    · exact Or.inl ⟨(validState_refs_present v).2.1, (validState_refs_present v).2.2.2⟩
    · exact Or.inl ⟨(validState_refs_present v).2.1, (validState_refs_present v).2.2.2⟩
    · have ⟨_, _, _, _, hs, _, hl, _⟩ := dest
      exact Or.inr ⟨mode, dest, pane, resolve_nonnegative_slot wf h mode (by simp [hs]) hl⟩
  · intro none
    rcases resolve_found_shape wf sound h with v | ⟨special, _⟩ | ⟨_, dest, _⟩
    · simpa [none] using (validState_refs_present v).1
    · exact special
    · obtain ⟨_, _, _, _, hs, _, _, _⟩ := dest
      simp [none] at hs

end Tmuxspec.Find.Strong
