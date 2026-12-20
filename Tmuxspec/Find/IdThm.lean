import Tmuxspec.Find.DispatchThm
import Tmuxspec.Find.RankThm

namespace Tmuxspec.Find.Strong

open Resolution

theorem whole_target_sigil (h : WholeTarget (sigil :: digits)) (nonempty : digits ≠ []) :
    sigil = 123 := by
  have heads : ∀ t ∈ [ascii "@", ascii "{active}", ascii "{current}", ascii "=",
      ascii "{mouse}", ascii "~", ascii "{marked}"],
      1 < (t : Bytes).length → t.head? = some 123 := by decide +kernel
  have size : 1 < (sigil :: digits).length := by cases digits <;> simp_all
  simpa using heads _ h size

theorem find_key_none [BEq β] [LawfulBEq β] {items : List α}
    {key : α → β} {k : β} (h : ∀ a ∈ items, key a ≠ k) :
    items.find? (fun a => key a == k) = none := by
  rw [List.find?_eq_none]
  intro a ha
  simpa using h a ha


theorem window_id_alias (digits : Bytes) : applyAliases windowAliases (64 :: digits) =
    64 :: digits := by
  have noneFound : windowAliases.find? (fun (key, _) => ascii key == 64 :: digits) = none := by
    apply find_key_none (key := fun pair : String × String => ascii pair.1)
    intro a ha he
    have first : ∀ pair ∈ windowAliases, (ascii pair.1).head? = some (123 : UInt8) := by decide +kernel
    have same := congrArg List.head? he
    rw [first a ha] at same
    have unequal : (123 : UInt8) ≠ 64 := by decide +kernel
    exact unequal (Option.some.inj same)
  simp [applyAliases, noneFound]

theorem pane_id_alias (digits : Bytes) : applyAliases paneAliases (37 :: digits) =
    37 :: digits := by
  have noneFound : paneAliases.find? (fun (key, _) => ascii key == 37 :: digits) = none := by
    apply find_key_none (key := fun pair : String × String => ascii pair.1)
    intro a ha he
    have first : ∀ pair ∈ paneAliases, (ascii pair.1).head? = some (123 : UInt8) := by decide +kernel
    have same := congrArg List.head? he
    rw [first a ha] at same
    have unequal : (123 : UInt8) ≠ 37 := by decide +kernel
    exact unequal (Option.some.inj same)
  simp [applyAliases, noneFound]

theorem fold_best_accepts (test : α → Bool) (better : α → α → Bool)
    (xs : List α) (initial : Option α)
    (accepted : ∀ b, initial = some b → test b = true)
    (hit : xs.foldl (fun best a => if test a && best.all (better a) then some a else best)
      initial = some s) : test s = true := by
  induction xs generalizing initial with
  | nil => exact accepted s hit
  | cons a rest ih =>
    rw [List.foldl_cons] at hit
    split at hit
    · rename_i choose
      exact ih (some a) (fun b eq => by cases eq; exact (Bool.and_eq_true_iff.mp choose).1) hit
    · exact ih initial accepted hit

theorem best_session_hosts (result : bestSessionWithWindow srv flags window = some s) :
    s ∈ srv.sessions ∧ sessionHas s window = true := by
  have accepted := fold_best_accepts (fun a => sessionHas a window && sessionValid srv a)
    (sessionBetter flags) srv.sessions none (by simp) result
  exact ⟨bestSession_mem result, (Bool.and_eq_true_iff.mp accepted).1⟩

theorem first_link_window (h : firstLinkTo s window = some l) :
    l ∈ s.links ∧ l.window = window := by
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem best_link_exists (h : sessionHas s window = true) :
    ∃ l ∈ s.links, bestLinkTo s window = some l ∧ l.window = window := by
  cases first : firstLinkTo s window with
  | none => simp [sessionHas, first] at h
  | some l =>
    obtain ⟨mem, id⟩ := first_link_window first
    cases current : currentLink s with
    | none => exact ⟨l, mem, by simp [bestLinkTo, current, first], id⟩
    | some c =>
      by_cases same : c.window = window
      · exact ⟨c, currentLink_mem current, by simp [bestLinkTo, current, same], same⟩
      · exact ⟨l, mem, by simp [bestLinkTo, current, same, first], id⟩

theorem best_host_trial (ev : Eval) (state : FindState) (window : Nat) :
    bestHost ev state window =
      match rankedHost ev.srv ev.flags window with
      | none => .error state
      | some (s, l) => .ok { fromWinlinkPane s l state.pane with window := some window } := by
  cases best : bestSessionWithWindow ev.srv ev.flags window with
  | none => simp [bestHost, rankedHost, best, bind, Option.bind]
  | some s =>
    obtain ⟨l, _, link, id⟩ := best_link_exists (best_session_hosts best).2
    simp [bestHost, best, bestLink, link, rankedHost, bind, Option.bind, pure,
      selectLink, setSession, setLink, fromWinlinkPane, id]

theorem decimal_excludes (bad : (b < 48 || b > 57) = true)
    (hit : decimal limit acc xs = some n) : b ∉ xs := by
  induction xs generalizing acc with
  | nil => simp
  | cons a tail ih =>
    unfold decimal at hit
    split at hit
    · contradiction
    · rename_i allowed
      dsimp only at hit
      split at hit
      · contradiction
      · intro occurs
        rcases List.mem_cons.mp occurs with rfl | occurs
        · exact allowed bad
        · exact ih hit occurs

theorem dropWhile_excludes {xs : Bytes} (test : UInt8 → Bool) (skip : test b = false)
    (noByte : b ∉ xs.dropWhile test) : b ∉ xs := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    by_cases h : test a = true
    · rw [List.dropWhile_cons, ite_eq_left h] at noByte
      intro hm
      rcases List.mem_cons.mp hm with rfl | hm
      · simp [skip] at h
      · exact ih noByte hm
    · simpa [List.dropWhile_cons, h] using noByte

theorem strtonum_excludes
    (space : (b == 32 || (b >= 9 && b <= 13)) = false)
    (sign : b ≠ 45 ∧ b ≠ 43) (digit : (b < 48 || b > 57) = true)
    (hit : strtonum text lo hi = some i) : b ∉ text := by
  apply dropWhile_excludes (fun byte => byte == 32 || (byte >= 9 && byte <= 13)) space
  let stripped := text.dropWhile fun byte => byte == 32 || (byte >= 9 && byte <= 13)
  let negative := starts stripped 45
  let digits := if negative || starts stripped 43 then stripped.drop 1 else stripped
  let limit := if negative then 9223372036854775808 else 9223372036854775807
  change b ∉ stripped
  change (if digits.isEmpty then none else (decimal limit 0 digits).bind fun m =>
    let value := if negative then -(Int.ofNat m) else Int.ofNat m
    if lo <= value && value <= hi then some value else none) = some i at hit
  have found : ∃ m, decimal limit 0 digits = some m := by
    by_cases empty : digits.isEmpty = true
    · simp [empty] at hit
    · cases parsed : decimal limit 0 digits with
      | none => simp [empty, parsed] at hit
      | some m => exact ⟨m, rfl⟩
  obtain ⟨m, hm⟩ := found
  have absent := decimal_excludes digit hm
  dsimp only [digits, negative] at absent
  cases hs : stripped with
  | nil => simp
  | cons a rest =>
    by_cases neg : a = 45
    · subst a
      simpa [hs, starts, sign.1, Ne.symm sign.1] using absent
    by_cases pos : a = 43
    · subst a
      simpa [hs, starts, sign.2, Ne.symm sign.2] using absent
    · simpa [hs, starts, neg, pos] using absent

theorem idSuffix_spelling (hit : strtonum suffix 0 uintMax = some i) :
    suffix ≠ [] ∧ 58 ∉ suffix ∧ 46 ∉ suffix := by
  refine ⟨?_, strtonum_excludes (by decide) (by decide) (by decide) hit,
    strtonum_excludes (by decide) (by decide) (by decide) hit⟩
  intro h
  subst suffix
  contradiction

theorem idSpelling (hit : strtonum suffix 0 uintMax = some i)
    (sigil : UInt8) (sig : sigil = 36 ∨ sigil = 64 ∨ sigil = 37) :
    BareSpelling (sigil :: suffix) := by
  obtain ⟨ne, colon, dot⟩ := idSuffix_spelling hit
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rcases sig with rfl | rfl | rfl <;> simpa using colon
  · rcases sig with rfl | rfl | rfl <;> simpa using dot
  · intro whole
    have eq := whole_target_sigil whole ne
    rcases sig with rfl | rfl | rfl <;> contradiction

theorem idFromText_cons (hit : strtonum suffix 0 uintMax = some i) :
    idFromText sigil (sigil :: suffix) = some i.toNat := by
  simp [idFromText, starts, hit]

theorem resolve_session_id (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (parsed : strtonum suffix 0 uintMax = some i) :
    resolve g srv ctx (some (36 :: suffix)) type flags =
      sessionTargetOutcome srv flags (36 :: suffix) (sessionById srv i.toNat) := by
  have bare := idSpelling parsed 36 (Or.inl rfl)
  have parts : splitTarget (36 :: suffix) type = { session := some (36 :: suffix) } := by
    rw [split_bare_target bare]
    rfl
  rw [ordinary_resolve wf cur bare.1 bare.2.2.2 parts]
  have part := prepare_plain (by simp : (36 :: suffix : Bytes) ≠ [])
    (by rfl : applyAliases [] (36 :: suffix) = 36 :: suffix)
  simp only [show hasExactPrefix (some (36 :: suffix)) = false from rfl, part]
  change toOutcome (resolveParts ⟨g, srv, current, flags⟩ { session := some (36 :: suffix) }) = _
  apply bind_session_outcome (ev := ⟨g, srv, current, flags⟩) wf rfl
  · cases hit : sessionById srv i.toNat <;>
      simp [getSession, sessionByIdText, idFromText_cons parsed, starts, hit, accept, setSession]
  · intro s hit
    exact List.mem_of_find?_eq_some hit

theorem resolve_window_id (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (parsed : strtonum suffix 0 uintMax = some i) :
    resolve g srv ctx (some (64 :: suffix)) type flags =
      match windowById srv i.toNat with
      | none => targetFailure flags "can't find window: " (64 :: suffix)
      | some w =>
        match rankedHost srv flags w.id with
        | none => targetFailure flags "can't find window: " (64 :: suffix) { window := some w.id }
        | some (s, l) => .found { fromWinlinkPane s l w.active with window := some w.id } := by
  have bare := idSpelling parsed 64 (Or.inr (Or.inl rfl))
  have splitText : splitTarget (64 :: suffix) type = { window := some (64 :: suffix) } := by
    rw [split_bare_target bare]
    rfl
  rw [ordinary_resolve wf cur bare.1 bare.2.2.2 splitText]
  have lookup : windowByIdText srv (64 :: suffix) = windowById srv i.toNat := by
    simp [windowByIdText, idFromText_cons parsed]
  have part := prepare_plain (by simp : (64 :: suffix : Bytes) ≠ []) (window_id_alias suffix)
  simp only [show hasExactPrefix (some (64 :: suffix)) = false from rfl, part]
  change toOutcome (resolveParts ⟨g, srv, current, flags⟩ { window := some (64 :: suffix) }) = _
  cases hit : windowById srv i.toNat with
  | none =>
    simp [resolveParts, getWindow, starts, lookup, hit, targetFailure, diagnostic, toOutcome,
      Except.mapError, Except.bind, Except.pure, bind, pure, throw, MonadExceptOf.throw, throwThe]
  | some w =>
    have same : windowById srv w.id = some w := window_by_id wf (List.mem_of_find?_eq_some hit)
    cases host : rankedHost srv flags w.id with
    | none =>
      simp [resolveParts, getWindow, starts, lookup, hit, best_host_trial, host,
        targetFailure, diagnostic, toOutcome, Except.mapError, Except.bind, Except.pure, bind, pure]
    | some pair =>
      obtain ⟨s, l⟩ := pair
      simp [resolveParts, getWindow, starts, lookup, hit, best_host_trial, host,
        fromWinlinkPane, useActivePane, same, toOutcome, Except.mapError, Except.bind,
        Except.pure, bind, pure]

theorem resolve_pane_id (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (parsed : strtonum suffix 0 uintMax = some i) :
    resolve g srv ctx (some (37 :: suffix)) type flags =
      if flags.windowIndex then targetFailure flags "can't specify pane here" []
      else match paneById srv i.toNat with
        | none => targetFailure flags "can't find pane: " (37 :: suffix)
        | some (w, p) =>
          match rankedHost srv flags w.id with
          | none => targetFailure flags "can't find pane: " (37 :: suffix) { window := some w.id, pane := some p.id }
          | some (s, l) => .found { fromWinlinkPane s l (some p.id) with window := some w.id } := by
  have bare := idSpelling parsed 37 (Or.inr (Or.inr rfl))
  have splitText : splitTarget (37 :: suffix) type = { pane := some (37 :: suffix) } := by
    rw [split_bare_target bare]
    rfl
  rw [ordinary_resolve wf cur bare.1 bare.2.2.2 splitText]
  have lookup : paneByIdText srv (37 :: suffix) = paneById srv i.toNat := by
    simp [paneByIdText, idFromText_cons parsed]
  have part := prepare_plain (by simp : (37 :: suffix : Bytes) ≠ []) (pane_id_alias suffix)
  simp only [part]
  change toOutcome (resolveParts ⟨g, srv, current, flags⟩ { pane := some (37 :: suffix) }) = _
  cases index : flags.windowIndex with
  | true =>
    simp [resolveParts, index, targetFailure, diagnostic, toOutcome, bind, Except.bind,
      throw, MonadExceptOf.throw, throwThe]
  | false =>
    cases hit : paneById srv i.toNat with
    | none =>
      simp [resolveParts, getPane, starts, lookup, hit, index, targetFailure, diagnostic, toOutcome,
        Except.mapError, Except.bind, Except.pure, bind, pure, throw, MonadExceptOf.throw, throwThe]
    | some pair =>
      obtain ⟨w, p⟩ := pair
      cases host : rankedHost srv flags w.id with
      | none =>
        simp [resolveParts, getPane, starts, lookup, hit, index, best_host_trial, host,
          targetFailure, diagnostic, toOutcome, Except.mapError, Except.bind, Except.pure, bind, pure]
      | some pair =>
        obtain ⟨s, l⟩ := pair
        simp [resolveParts, getPane, starts, lookup, hit, index, best_host_trial, host,
          fromWinlinkPane, toOutcome, Except.mapError, Except.bind, Except.pure, bind, pure]

theorem resolve_window_id_in_session (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (parsed : strtonum suffix 0 uintMax = some i) :
    resolve g srv ctx (some (s.name ++ 58 :: 64 :: suffix)) type flags =
      windowOutcome srv flags (64 :: suffix)
        (match windowById srv i.toNat with
        | none => .error { useCurrentLink (sessionSeed s) s with window := none }
        | some w => bestLink { useCurrentLink (sessionSeed s) s with window := some w.id } s w.id) := by
  have dot : 46 ∉ (64 :: suffix : Bytes) := by simpa using (idSuffix_spelling parsed).2.2
  have part := prepare_plain (by simp : (64 :: suffix : Bytes) ≠ []) (window_id_alias suffix)
  apply resolve_window_trial wf mem sessionPart dot part
  intro current
  cases hw : windowById srv i.toNat with
  | none =>
    simp [getWindowInSession, sessionSeed, setSession, starts, session_by_id wf mem,
      windowByIdText, idFromText_cons parsed, hw, bind, Except.bind, throw, MonadExceptOf.throw, throwThe]
  | some w =>
    cases has : sessionHas s w.id with
    | true =>
      simp [getWindowInSession, sessionSeed, setSession, starts, session_by_id wf mem,
        windowByIdText, idFromText_cons parsed, hw, has]
    | false =>
      have noLink : bestLinkTo s w.id = none := by
        cases hl : bestLinkTo s w.id with
        | none => rfl
        | some l =>
          obtain ⟨lm, lw, _⟩ := bestLink_spec (wf.linkOrder s mem) hl
          have := sessionHas_iff.mpr ⟨l, lm, lw⟩
          rw [has] at this
          contradiction
      simp [getWindowInSession, sessionSeed, setSession, starts, session_by_id wf mem,
        windowByIdText, idFromText_cons parsed, hw, has, bestLink, noLink,
        bind, Except.bind, throw, MonadExceptOf.throw, throwThe]

theorem resolve_pane_id_in_window (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (hwin : strtonum wsuffix 0 uintMax = some wi)
    (hpane : strtonum psuffix 0 uintMax = some pi) :
    resolve g srv ctx (some ((64 :: wsuffix) ++ 46 :: 37 :: psuffix)) type flags =
      if flags.windowIndex then targetFailure flags "can't specify pane here" []
      else
        match windowById srv wi.toNat with
        | none => targetFailure flags "can't find window: " (64 :: wsuffix)
        | some w =>
          match rankedHost srv flags w.id with
          | none => targetFailure flags "can't find window: " (64 :: wsuffix) { window := some w.id }
          | some (s, l) =>
            let base := { fromWinlinkPane s l none with window := some w.id }
            match paneById srv pi.toNat with
            | none => targetFailure flags "can't find pane: " (37 :: psuffix) base
            | some (owner, p) =>
              paneOutcome flags (37 :: psuffix) (accept (w.id == owner.id) { base with pane := some p.id }) := by
  have colon : 58 ∉ ((64 :: wsuffix) ++ 46 :: 37 :: psuffix : Bytes) := by
    simp [(idSuffix_spelling hwin).2.1, (idSuffix_spelling hpane).2.1]
  have dot : 46 ∉ (64 :: wsuffix : Bytes) := by simpa using (idSuffix_spelling hwin).2.2
  have wp := prepare_plain (by simp : (64 :: wsuffix : Bytes) ≠ []) (window_id_alias wsuffix)
  have pp := prepare_plain (by simp : (37 :: psuffix : Bytes) ≠ []) (pane_id_alias psuffix)
  cases index : flags.windowIndex with
  | true =>
    simp only [ite_true]
    have ordinary : ¬ WholeTarget ((64 :: wsuffix) ++ 46 :: 37 :: psuffix) := by
      intro whole
      have eq := whole_target_sigil whole (by simp)
      contradiction
    have parts : splitTarget ((64 :: wsuffix) ++ 46 :: 37 :: psuffix) type =
        { window := some (64 :: wsuffix), pane := some (37 :: psuffix), paneOnly := true } := by
      have split := split_first_append (tail := 37 :: psuffix) dot
      simp only [splitTarget, split_first_absent colon, split, Option.isSome_some, ite_true]
    exact resolve_prepared_pane_rejected wf cur (by simp) ordinary parts pp index
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [resolve_window_pane_dispatch wf cur colon dot wp pp index]
    change (match getWindow ⟨g, srv, current, flags⟩ {} (64 :: wsuffix) false with
        | .error st => targetFailure flags "can't find window: " (64 :: wsuffix) st
        | .ok st => paneOutcome flags (37 :: psuffix)
            (getPaneInWindow ⟨g, srv, current, flags⟩ st (37 :: psuffix))) = _
    cases hitWin : windowById srv wi.toNat with
    | none =>
      simp [getWindow, starts, windowByIdText, idFromText_cons hwin, hitWin,
        bind, Except.bind, throw, MonadExceptOf.throw, throwThe]
    | some w =>
      cases host : rankedHost srv flags w.id with
      | none =>
        simp [getWindow, starts, windowByIdText, idFromText_cons hwin, hitWin, best_host_trial, host]
      | some sl =>
        obtain ⟨s, l⟩ := sl
        cases hitPane : paneById srv pi.toNat with
        | none =>
          simp [getWindow, starts, windowByIdText, idFromText_cons hwin, hitWin, best_host_trial, host,
            paneOutcome, getPaneInWindow, paneByIdText, idFromText_cons hpane, hitPane, accept, fromWinlinkPane]
        | some wp =>
          obtain ⟨owner, p⟩ := wp
          simp [getWindow, starts, windowByIdText, idFromText_cons hwin, hitWin, best_host_trial, host,
            getPaneInWindow, paneByIdText, idFromText_cons hpane, hitPane, fromWinlinkPane]

theorem resolve_pane_id_in_session (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (parsed : strtonum suffix 0 uintMax = some i) :
    resolve g srv ctx (some (s.name ++ 58 :: 46 :: 37 :: suffix)) type flags =
      if flags.windowIndex then targetFailure flags "can't specify pane here" []
      else paneOutcome flags (37 :: suffix)
        (match paneById srv i.toNat with
        | none => .error (sessionSeed s)
        | some (w, p) =>
          bestLink { sessionSeed s with window := some w.id, pane := some p.id } s w.id) := by
  have ne : srv.sessions ≠ [] := by intro h; simp [h] at mem
  obtain ⟨current, cur⟩ := selectCurrent_exists (ctx := ctx) (flags := flags) wf ne
  have colon : 58 ∈ s.name ++ 58 :: 46 :: 37 :: suffix := by simp
  have nonempty : s.name ++ 58 :: 46 :: 37 :: suffix ≠ [] := by
    intro h
    simp [h] at colon
  have parts : splitTarget (s.name ++ 58 :: 46 :: 37 :: suffix) type =
      { session := some s.name, window := some [], pane := some (37 :: suffix),
        windowOnly := true, paneOnly := true } := by
    have dot : splitFirst (46 :: 37 :: suffix) 46 = ([], some (37 :: suffix)) := by simp [splitFirst]
    simp [splitTarget, split_first_append sessionPart.noColon, dot]
  rw [ordinary_resolve wf cur nonempty (no_whole_target_of_colon colon) parts]
  have ep : hasExactPrefix (some s.name) = false := sessionPart.noExact
  have pp := prepare_plain (by simp : (37 :: suffix : Bytes) ≠ []) (pane_id_alias suffix)
  simp only [ep, Bool.or_false, prepare_plain sessionPart.nonempty
    (by rfl : applyAliases [] s.name = s.name), pp]
  let ev : Eval := ⟨g, srv, current, flags⟩
  change toOutcome (resolveParts ev
    { session := some s.name, pane := some (37 :: suffix), windowOnly := true, paneOnly := true }) = _
  have session : getSession ev {} s.name = .ok (sessionSeed s) := by
    simp [getSession, sessionPart.noSessionId, ev, session_by_name wf mem, sessionSeed,
      pure, Except.pure]
  cases index : flags.windowIndex with
  | true =>
    simp [resolveParts, index, ev, toOutcome, diagnostic, targetFailure,
      bind, Except.bind, throw, MonadExceptOf.throw, throwThe]
  | false =>
    cases hit : paneById srv i.toNat with
    | none =>
      simp [resolveParts, session, getPaneInSession, index, ev, sessionSeed, setSession,
        session_by_id wf mem, starts, paneByIdText, idFromText_cons parsed, hit,
        toOutcome, diagnostic, paneOutcome, targetFailure, Except.bind, Except.pure,
        Except.mapError, bind, pure, throw, MonadExceptOf.throw, throwThe]
    | some wp =>
      obtain ⟨w, p⟩ := wp
      cases hl : bestLink { sessionSeed s with window := some w.id, pane := some p.id } s w.id <;>
        simp only [sessionSeed, setSession, Option.map_some] at hl <;>
        simp [resolveParts, session, getPaneInSession, index, ev, sessionSeed, setSession,
          session_by_id wf mem, starts, paneByIdText, idFromText_cons parsed, hit, hl,
          toOutcome, diagnostic, paneOutcome, targetFailure, Except.bind, Except.pure,
          Except.mapError, bind, pure]

end Tmuxspec.Find.Strong
