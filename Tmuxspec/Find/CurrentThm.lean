import Tmuxspec.Find.NamesThm

namespace Tmuxspec.Find

open Resolution

namespace Strong

theorem find_key_of_mem [BEq β] [LawfulBEq β] {items : List α} {key : α → β}
    (distinct : items.Pairwise (fun a b => key a ≠ key b)) {item : α} (mem : item ∈ items) :
    items.find? (fun a => key a == key item) = some item := by
  induction items with
  | nil => simp at mem
  | cons a rest ih =>
    obtain ⟨ahead, tail⟩ := List.pairwise_cons.mp distinct
    rcases List.mem_cons.mp mem with he | hm
    · subst a
      simp
    · have hne := ahead item hm
      simpa [List.find?_cons, hne] using ih tail hm

theorem keys_distinct [DecidableEq β] {items : List α} {key : α → β}
    (h : (items.map key).Nodup) : items.Pairwise (fun a b => key a ≠ key b) := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    exact List.pairwise_cons.mpr
      ⟨fun b hb he => h.1 (List.mem_map.mpr ⟨b, hb, he.symm⟩), ih h.2⟩

theorem lex_name_irrefl (name : Bytes) : ¬ List.Lex (· < ·) name name := by
  induction name with
  | nil => intro h; cases h
  | cons b rest ih =>
    intro h
    cases h with
    | rel h => exact UInt8.lt_irrefl b h
    | cons h => exact ih h

theorem session_by_name (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    sessionByName srv s.name = some s := by
  apply find_key_of_mem _ mem
  refine wf.sessionOrder.imp ?_
  intro a b h (he : a.name = b.name)
  rw [← he] at h
  exact lex_name_irrefl a.name h

theorem session_by_id (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    sessionById srv s.id = some s :=
  find_key_of_mem (keys_distinct wf.sessionIds) mem

theorem window_by_id (wf : WellFormed srv) (mem : w ∈ srv.windows) :
    windowById srv w.id = some w :=
  find_key_of_mem (keys_distinct wf.windowIds) mem

theorem link_at_index (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (link : l ∈ s.links) : linkAt s l.index = some l :=
  find_key_of_mem ((wf.linkOrder s mem).imp (fun h => Nat.ne_of_lt h)) link

theorem current_objects (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    ∃ l ∈ s.links, ∃ w ∈ srv.windows,
      s.current = some l.index ∧ currentLink s = some l ∧ windowById srv l.window = some w := by
  obtain ⟨l, hl, hc⟩ := wf.currentLinks s mem
  obtain ⟨w, hw, hid⟩ := wf.linkWindows s mem l hl
  refine ⟨l, hl, w, hw, hc, ?_, ?_⟩
  · simp [currentLink, hc, link_at_index wf mem hl]
  · rw [← hid]
    exact window_by_id wf hw

theorem from_session (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    fromSession srv s.id = some (sessionTargetState srv s) := by
  obtain ⟨l, hl, w, _, hc, hcur, hw⟩ := current_objects wf mem
  simp [fromSession, stateFromCurrent, session_by_id wf mem, hc, link_at_index wf mem hl,
    hw, sessionTargetState, hcur]

theorem selected_valid (wf : WellFormed srv)
    (current : selectCurrent srv ctx flags = some state) : validState srv state = true := by
  unfold selectCurrent at current
  split at current
  next marked =>
    cases current
    cases prefer : flags.defaultMarked <;> simp [prefer, checkMarked] at marked
    exact marked
  next =>
    split at current
    next valid => cases current; exact valid
    next => exact fromClient_valid srv wf ctx.client flags state current

theorem split_first_absent {delimiter : UInt8} {text : Bytes}
    (absent : delimiter ∉ text) : splitFirst text delimiter = (text, none) := by
  have taken : text.takeWhile (· != delimiter) = text := by
    induction text with
    | nil => rfl
    | cons b tail ih =>
      have hb : b ≠ delimiter := fun h => absent (h ▸ List.mem_cons_self)
      have ht : delimiter ∉ tail := fun h => absent (List.mem_cons_of_mem b h)
      simp [hb, ih ht]
  simp [splitFirst, taken]

theorem split_first_append {delimiter : UInt8} {text tail : Bytes}
    (absent : delimiter ∉ text) :
    splitFirst (text ++ delimiter :: tail) delimiter = (text, some tail) := by
  have taken : (text ++ delimiter :: tail).takeWhile (· != delimiter) = text := by
    induction text with
    | nil => simp
    | cons b rest ih =>
      have hb : b ≠ delimiter := fun h => absent (h ▸ List.mem_cons_self)
      have ht : delimiter ∉ rest := fun h => absent (List.mem_cons_of_mem b h)
      simp [hb, ih ht]
  simp [splitFirst, taken]

theorem no_whole_target_of_colon {text : Bytes} (colon : 58 ∈ text) :
    ¬ WholeTarget text := by
  intro h
  have absent : ∀ t ∈ [ascii "@", ascii "{active}", ascii "{current}", ascii "=",
      ascii "{mouse}", ascii "~", ascii "{marked}"], (58 : UInt8) ∉ t := by decide +kernel
  exact absent text h colon

theorem ordinary_resolve (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some state)
    (nonempty : text ≠ []) (ordinary : ¬ WholeTarget text)
    (parts : splitTarget text type = p) :
    resolve g srv ctx (some text) type flags =
      toOutcome (resolveParts ⟨g, srv, state, { flags with
        exactSession := flags.exactSession || hasExactPrefix p.session
        exactWindow := flags.exactWindow || hasExactPrefix p.window }⟩
        { p with
          session := preparePart p.session (hasExactPrefix p.session) []
          window := preparePart p.window (hasExactPrefix p.window) windowAliases
          pane := preparePart p.pane false paneAliases }) := by
  have excluded : text ≠ ascii "@" ∧ text ≠ ascii "{active}" ∧
      text ≠ ascii "{current}" ∧ text ≠ ascii "=" ∧ text ≠ ascii "{mouse}" ∧
      text ≠ ascii "~" ∧ text ≠ ascii "{marked}" := by
    simpa [WholeTarget] using ordinary
  obtain ⟨ha, hb, hc, hd, he, hf, hh⟩ := excluded
  simp [resolve, cur, selected_valid wf cur, resolveWithCurrent, parts, nonempty,
    ha, hb, hc, hd, he, hf, hh]

theorem prepare_plain {text : Bytes} {aliases : List (String × String)}
    (nonempty : text ≠ []) (alias : applyAliases aliases text = text) :
    preparePart (some text) false aliases = some text := by
  simp [preparePart, nonempty, alias]

theorem bind_session_outcome (wf : WellFormed srv) (ev : Eval) (hev : ev.srv = srv)
    (trial : getSession ev {} text =
      match candidate with
      | some s => .ok (setSession {} (some s))
      | none => .error ({} : FindState))
    (mem : ∀ s, candidate = some s → s ∈ srv.sessions) :
    toOutcome (resolveParts ev { session := some text }) =
      sessionTargetOutcome srv ev.flags text candidate := by
  cases candidate with
  | none => simp [resolveParts, trial, toOutcome, diagnostic, sessionTargetOutcome,
      targetFailure, Except.mapError, Except.bind, bind]
  | some s =>
    have hs := from_session wf (mem s rfl)
    simp [resolveParts, trial, toOutcome, sessionTargetOutcome, setSession, hev, hs,
      Except.mapError, Except.bind, Except.pure, bind, pure]

theorem scan_as_filter (test : α → Bool) (items : List α) :
    scanMatches test items =
      match items.filter test with
      | [] => .zero
      | [a] => .one a
      | a :: _ :: _ => .many a := by
  induction items with
  | nil => rfl
  | cons a rest ih =>
    cases hit : test a with
    | false => simpa [scanMatches, List.dropWhile_cons, hit] using ih
    | true =>
      have any : rest.any test = !(rest.filter test).isEmpty := by
        clear ih
        induction rest with
        | nil => rfl
        | cons b tail ih =>
          cases h : test b <;> simp [h, ih]
      simp only [scanMatches, List.dropWhile_cons, hit, Bool.not_true,
        Bool.false_eq_true, ite_false, List.filter_cons_of_pos hit]
      rw [any]
      cases rest.filter test <;> rfl

theorem session_valid_of_mem (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    sessionValid srv s = true := by
  obtain ⟨_, _, w, hw, _, hcur, lookup⟩ := current_objects wf mem
  obtain ⟨p, _, active⟩ := wf.activePanes w hw
  simp [sessionValid, session_by_id wf mem, hcur, lookup, active]

theorem fold_best_none (test : α → Bool) (better : α → α → Bool)
    (xs : List α) (initial : Option α) :
    xs.foldl (fun best a => if test a && best.all (better a) then some a else best)
      initial = none ↔ initial = none ∧ ∀ a ∈ xs, test a = false := by
  induction xs generalizing initial with
  | nil => simp
  | cons a tail ih =>
    simp only [List.foldl_cons, ih, List.forall_mem_cons]
    cases initial with
    | none => cases test a <;> simp
    | some b => cases test a <;> cases hb : better a b <;> simp [hb]

theorem fold_best_mem (test : α → Bool) (better : α → α → Bool)
    (xs : List α) (initial : Option α) :
    xs.foldl (fun best a => if test a && best.all (better a) then some a else best)
      initial = some a → a ∈ xs ∨ initial = some a := by
  induction xs generalizing initial with
  | nil => simp
  | cons first tail ih =>
    intro h
    rw [List.foldl_cons] at h
    rcases ih _ h with hm | hs
    · exact Or.inl (List.mem_cons_of_mem _ hm)
    · split at hs
      · exact Or.inl (List.mem_cons.mpr (Or.inl ((Option.some.inj hs).symm)))
      · exact Or.inr hs

theorem bestSession_mem (hit : bestSession srv flags test = some s) : s ∈ srv.sessions :=
  (fold_best_mem (fun a => test a && sessionValid srv a) (sessionBetter flags)
    srv.sessions none hit).resolve_right (by simp)

theorem defaultSession_exists (wf : WellFormed srv) (nonempty : srv.sessions ≠ []) :
    ∃ sid i, defaultSession srv flags = some (sid, i) ∧ ∃ s ∈ srv.sessions, s.id = sid := by
  have bestNonempty : bestSession srv flags (fun _ => true) ≠ none := by
    intro h
    have miss := (fold_best_none (sessionValid srv) (sessionBetter flags) srv.sessions none).mp h
    cases he : srv.sessions with
    | nil => exact nonempty he
    | cons s rest =>
      have mem : s ∈ srv.sessions := by simp [he]
      have invalid := miss.2 s mem
      rw [session_valid_of_mem wf mem] at invalid
      contradiction
  cases hb : bestSession srv flags (fun _ => true) with
  | none => contradiction
  | some s =>
    have hm := bestSession_mem hb
    obtain ⟨l, _, _, _, _, hc, _⟩ := current_objects wf hm
    exact ⟨s.id, l.index, by simp [defaultSession, hb, hc], s, hm, rfl⟩

theorem stateFromCurrent_exists (wf : WellFormed srv) (mem : s ∈ srv.sessions) (i : Int) :
    stateFromCurrent srv s.id i = some { sessionTargetState srv s with index := i } := by
  obtain ⟨l, hl, w, _, hc, hcur, hw⟩ := current_objects wf mem
  simp [stateFromCurrent, sessionTargetState, session_by_id wf mem, hc, hcur,
    link_at_index wf mem hl, hw]

theorem selectCurrent_order :
    selectCurrent srv ctx flags =
      if flags.defaultMarked && validState srv srv.marked then some srv.marked
      else if validState srv ctx.current then some ctx.current
      else fromClient srv ctx.client flags := rfl

theorem fromClient_exists (wf : WellFormed srv) (nonempty : srv.sessions ≠ []) :
    ∃ state, fromClient srv client flags = some state := by
  obtain ⟨sid, i, hd, s, hm, rfl⟩ := defaultSession_exists (flags := flags) wf nonempty
  have useDefault : ∃ state, (do
      let (sid, i) ← defaultSession srv flags
      stateFromCurrent srv sid i) = some state := by
    exact ⟨{ sessionTargetState srv s with index := i }, by simp [hd, stateFromCurrent_exists wf hm i]⟩
  unfold fromClient clientDefault
  cases hclient : clientAt srv client with
  | none => exact useDefault
  | some c =>
    cases hsession : c.session with
    | some id =>
      obtain ⟨index, hi, hc⟩ := Option.bind_eq_some_iff.mp hclient
      have cm : c ∈ srv.clients := List.mem_of_getElem? hc
      obtain ⟨cs, csm, eq⟩ := wf.clientSessions c cm id hsession
      exact ⟨{ sessionTargetState srv cs with index := -1 },
        by simp [hsession, ← eq, stateFromCurrent_exists wf csm (-1)]⟩
    | none =>
      simp only [hsession, Option.bind, bind]
      cases insidePane srv c with
      | none => exact useDefault
      | some wp =>
        obtain ⟨w, p⟩ := wp
        cases hb : bestSessionWithWindow srv flags w.id with
        | none => simpa [hb, bind, Option.bind] using useDefault
        | some host =>
          cases hl : bestLinkTo host w.id with
          | none => simpa [hb, hl, bind, Option.bind] using useDefault
          | some l =>
            have hm := bestSession_mem hb
            exact ⟨{ sessionTargetState srv host with index := l.index },
              by simp [hb, hl, stateFromCurrent_exists wf hm l.index]⟩

theorem selectCurrent_exists (wf : WellFormed srv) (nonempty : srv.sessions ≠ []) :
    ∃ state, selectCurrent srv ctx flags = some state := by
  unfold selectCurrent
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  · exact fromClient_exists wf nonempty

theorem resolve_marked (wf : WellFormed srv) (textIsMark : text = ascii "~" ∨ text = ascii "{marked}") :
    resolve g srv ctx (some text) type flags =
      match selectCurrent srv ctx flags with
      | none => targetFailure flags "no current target" []
      | some _ =>
        if checkMarked srv then .found srv.marked else targetFailure flags "no marked target" [] := by
  cases h : selectCurrent srv ctx flags with
  | none => simp [resolve, h, targetFailure]
  | some current =>
    have valid := selected_valid wf h
    simp only [resolve, h, valid, ite_true]
    have ne : text.isEmpty = false := by rcases textIsMark with rfl | rfl <;> decide +kernel
    have noClient : (text == ascii "@" || text == ascii "{active}" || text == ascii "{current}") = false := by
      rcases textIsMark with rfl | rfl <;> decide +kernel
    have noMouse : (text == ascii "=" || text == ascii "{mouse}") = false := by
      rcases textIsMark with rfl | rfl <;> decide +kernel
    have isMark : (text == ascii "~" || text == ascii "{marked}") = true := by
      rcases textIsMark with rfl | rfl <;> decide +kernel
    cases mark : checkMarked srv <;> simp [resolveWithCurrent, ne, noClient, noMouse, isMark,
      mark, targetFailure, toOutcome, diagnostic, bind, pure, Except.bind, Except.pure,
      throw, MonadExceptOf.throw, throwThe]

theorem selectCurrent_attached (wf : WellFormed srv)
    (noMark : (flags.defaultMarked && checkMarked srv) = false)
    (noQueue : validState srv ctx.current = false)
    (client : clientAt srv ctx.client = some c) (attached : c.session = some s.id)
    (mem : s ∈ srv.sessions) :
    selectCurrent srv ctx flags = some (sessionTargetState srv s) := by
  simp [selectCurrent, noMark, noQueue, fromClient, clientDefault, client, attached,
    stateFromCurrent_exists wf mem (-1), sessionTargetState]

theorem resolve_marked_nonempty (wf : WellFormed srv) (nonempty : srv.sessions ≠ [])
    (textIsMark : text = ascii "~" ∨ text = ascii "{marked}") :
    resolve g srv ctx (some text) type flags =
      if checkMarked srv then .found srv.marked else targetFailure flags "no marked target" [] := by
  obtain ⟨_, cur⟩ := selectCurrent_exists (ctx := ctx) (flags := flags) wf nonempty
  rw [resolve_marked wf textIsMark, cur]

end Strong
end Tmuxspec.Find
