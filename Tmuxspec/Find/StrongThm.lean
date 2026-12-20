import Tmuxspec.Find.CurrentThm

namespace Tmuxspec.Find.Strong

open Resolution

def uniqueMatch : List α → Option α
  | [item] => some item
  | _ => none

theorem exact_candidate_mem (h : exactSessionOrClient srv text = some s) :
    s ∈ srv.sessions := by
  unfold exactSessionOrClient at h
  cases exactName : sessionByName srv text with
  | some hit =>
    simp [exactName] at h
    subst s
    exact List.mem_of_find?_eq_some exactName
  | none =>
    cases client : clientAt srv (findClient srv {} (some text)) with
    | none => simp [exactName, client, bind, Option.bind] at h
    | some c =>
      cases sid : c.session with
      | none => simp [exactName, client, sid, bind, Option.bind] at h
      | some id =>
        simp [exactName, client, sid, bind, Option.bind] at h
        exact List.mem_of_find?_eq_some h

theorem session_trial (notId : starts text 36 = false) :
    getSession ev {} text =
      match (exactSessionOrClient ev.srv text).orElse (fun () =>
        if ev.flags.exactSession then none
        else match sessionPrefixes ev.srv text with
          | [] => uniqueMatch (sessionPatterns ev.g ev.srv text)
          | a :: rest => uniqueMatch (a :: rest)) with
      | some s => .ok (setSession {} (some s))
      | none => .error ({} : FindState) := by
  have notId' : ¬ starts text 36 = true := by simp [notId]
  simp only [getSession, notId']
  cases hit : exactSessionOrClient ev.srv text with
  | some s =>
    have nameOrClient := hit
    unfold exactSessionOrClient at nameOrClient
    rw [nameOrClient]
    rfl
  | none =>
    have nameOrClient := hit
    unfold exactSessionOrClient at nameOrClient
    rw [nameOrClient]
    simp only [Option.orElse_none, scan_as_filter, sessionPrefixes, sessionPatterns]
    cases exactFlag : ev.flags.exactSession with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases ev.srv.sessions.filter (fun s => hasPrefix s.name text) with
      | nil =>
        cases ev.srv.sessions.filter (fun s => ev.g.fnmatch text s.name) with
        | nil => rfl
        | cons a rest => cases rest <;> rfl
      | cons a rest => cases rest <;> rfl

theorem unique_match_mem {xs : List α} (h : uniqueMatch xs = some a) : a ∈ xs := by
  cases xs with
  | nil => cases h
  | cons item rest =>
    cases rest with
    | nil => simpa [uniqueMatch] using h.symm
    | cons => cases h

theorem session_choice_mem {flags : Flags}
    (h : ((exactSessionOrClient srv text).orElse fun () =>
      if flags.exactSession then none
      else match sessionPrefixes srv text with
        | [] => uniqueMatch (sessionPatterns g srv text)
        | a :: rest => uniqueMatch (a :: rest)) = some s) : s ∈ srv.sessions := by
  cases exactCandidate : exactSessionOrClient srv text with
  | some hit =>
    simp [exactCandidate] at h
    subst s
    exact exact_candidate_mem exactCandidate
  | none =>
    simp only [exactCandidate, Option.orElse_none] at h
    split at h
    next => cases h
    next =>
      split at h
      next =>
        exact (List.mem_filter.mp (unique_match_mem h)).1
      next a rest hp =>
        have hs := unique_match_mem h
        rw [← hp] at hs
        exact (List.mem_filter.mp hs).1

theorem session_name (wf : WellFormed srv) (nonempty : srv.sessions ≠ [])
    (name : PlainName text) :
    resolve g srv ctx (some text) .session flags =
      sessionTargetOutcome srv flags text
        ((exactSessionOrClient srv text).orElse fun () =>
          if flags.exactSession then none
          else match sessionPrefixes srv text with
            | [] => uniqueMatch (sessionPatterns g srv text)
            | a :: rest => uniqueMatch (a :: rest)) := by
  obtain ⟨current, cur⟩ := selectCurrent_exists (ctx := ctx) (flags := flags) wf nonempty
  have parts : splitTarget text .session = { session := some text } := by
    simp [splitTarget, split_first_absent name.noColon, split_first_absent name.noDot,
      name.noSessionId, name.noWindowId, name.noPaneId]
  rw [ordinary_resolve wf cur name.nonempty name.ordinary parts]
  have exactPrefix : hasExactPrefix (some text) = false := name.noExact
  simp only [exactPrefix, Bool.or_false, prepare_plain name.nonempty (by rfl : applyAliases [] text = text)]
  exact bind_session_outcome (ev := ⟨g, srv, current, flags⟩) wf rfl
    (session_trial name.noSessionId) (fun _ h => session_choice_mem (flags := flags) h)

theorem session_exact_wins (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (name : PlainName s.name) :
    resolve g srv ctx (some s.name) .session flags = .found (sessionTargetState srv s) := by
  have ne : srv.sessions ≠ [] := by intro h; simp [h] at mem
  simpa [exactSessionOrClient, session_by_name wf mem, sessionTargetOutcome] using
    session_name (g := g) (ctx := ctx) (flags := flags) wf ne name

theorem session_prefix (wf : WellFormed srv) (name : PlainName text)
    (absent : exactSessionOrClient srv text = none)
    (prefixes : sessionPrefixes srv text = first :: rest) :
    resolve g srv ctx (some text) .session flags =
      sessionTargetOutcome srv flags text
        (if flags.exactSession then none else uniqueMatch (first :: rest)) := by
  have ne : srv.sessions ≠ [] := by
    intro h
    simp [sessionPrefixes, h] at prefixes
  simpa [absent, prefixes] using session_name (g := g) (ctx := ctx) (flags := flags) wf ne name

def exactSessionChoice (srv : Server) (text : Bytes) : Option Session :=
  if starts text 36 then sessionByIdText srv text else exactSessionOrClient srv text

theorem session_exact_flag (wf : WellFormed srv) (nonempty : text ≠ [])
    (noColon : 58 ∉ text) (noDot : 46 ∉ text) :
    resolve g srv ctx (some (61 :: text)) .session flags =
      match selectCurrent srv ctx flags with
      | none => targetFailure flags "no current target" []
      | some _ => sessionTargetOutcome srv flags text (exactSessionChoice srv text) := by
  cases cur : selectCurrent srv ctx flags with
  | none => simp [resolve, cur, targetFailure]
  | some current =>
    have parts : splitTarget (61 :: text) .session = { session := some (61 :: text) } := by
      have nc : 58 ∉ (61 :: text : Bytes) := by simpa using noColon
      have nd : 46 ∉ (61 :: text : Bytes) := by simpa using noDot
      simp [splitTarget, split_first_absent nc, split_first_absent nd, starts]
    have ordinary : ¬ WholeTarget (61 :: text) := by
      intro h
      have heads : ∀ t ∈ [ascii "@", ascii "{active}", ascii "{current}", ascii "=",
          ascii "{mouse}", ascii "~", ascii "{marked}"],
          t.head? = some 61 → t = [61] := by decide +kernel
      exact nonempty (List.cons.inj (heads _ h rfl)).2
    rw [ordinary_resolve wf cur (by simp) ordinary parts]
    have ep : hasExactPrefix (some (61 :: text)) = true := rfl
    have ew : hasExactPrefix none = false := rfl
    have prep : preparePart (some (61 :: text)) true [] = some text := by
      simp [preparePart, nonempty, applyAliases]
    simp only [ep, ew, Bool.or_true, Bool.or_false, prep]
    let ev : Eval := ⟨g, srv, current, { flags with exactSession := true }⟩
    change toOutcome (resolveParts ev { session := some text }) = _
    apply bind_session_outcome (ev := ev) wf rfl
    · cases id : starts text 36 with
      | false =>
        rw [session_trial id]
        simp only [exactSessionChoice, id, Bool.false_eq_true, ite_false]
        cases exactSessionOrClient srv text <;> rfl
      | true =>
        cases lookup : sessionByIdText srv text <;>
          simp [getSession, ev, exactSessionChoice, id, lookup, accept, setSession]
    · intro s h
      cases id : starts text 36 with
      | false =>
        exact exact_candidate_mem (by simpa [exactSessionChoice, id] using h)
      | true =>
        simp only [exactSessionChoice, id, ite_true, sessionByIdText] at h
        obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp h
        exact List.mem_of_find?_eq_some hit

end Tmuxspec.Find.Strong
