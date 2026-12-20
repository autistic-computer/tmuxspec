import Tmuxspec.Find.CurrentThm

namespace Tmuxspec.Find.Strong

open Resolution

def sessionSeed (s : Session) : FindState := setSession {} (some s)

def windowOutcome (srv : Server) (flags : Flags) (text : Bytes) : Trial → Outcome
  | .ok st => .found (if st.link.isSome then useActivePane srv st else st)
  | .error st => targetFailure flags "can't find window: " text st

theorem split_window_target (noColon : 58 ∉ session) (noDot : 46 ∉ raw) :
    splitTarget (session ++ 58 :: raw) type =
      { session := some session, window := some raw, windowOnly := true } := by
  simp [splitTarget, split_first_append noColon, split_first_absent noDot]

theorem resolve_window_trial (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (noDot : 46 ∉ raw)
    (prepared : preparePart (some raw) (hasExactPrefix (some raw)) windowAliases = some text)
    (result : ∀ current, getWindowInSession
      ⟨g, srv, current, { flags with exactWindow := flags.exactWindow || hasExactPrefix (some raw) }⟩
      (sessionSeed s) text = trial) :
    resolve g srv ctx (some (s.name ++ 58 :: raw)) type flags =
      windowOutcome srv flags text trial := by
  have ne : srv.sessions ≠ [] := by intro h; simp [h] at mem
  obtain ⟨current, cur⟩ := selectCurrent_exists (ctx := ctx) (flags := flags) wf ne
  have colon : 58 ∈ s.name ++ 58 :: raw := by simp
  have nonempty : s.name ++ 58 :: raw ≠ [] := by
    intro h
    simp [h] at colon
  rw [ordinary_resolve wf cur nonempty (no_whole_target_of_colon colon)
    (split_window_target sessionPart.noColon noDot)]
  have ep : hasExactPrefix (some s.name) = false := sessionPart.noExact
  simp only [ep, Bool.or_false, prepare_plain sessionPart.nonempty
    (by rfl : applyAliases [] s.name = s.name), prepared]
  let ev : Eval :=
    ⟨g, srv, current, { flags with exactWindow := flags.exactWindow || hasExactPrefix (some raw) }⟩
  change toOutcome (resolveParts ev
    { session := some s.name, window := some text, windowOnly := true }) = _
  have session : getSession ev {} s.name = .ok (sessionSeed s) := by
    simp [getSession, sessionPart.noSessionId, ev, session_by_name wf mem, sessionSeed,
      pure, Except.pure]
  have win : getWindowInSession ev (sessionSeed s) text = trial := result current
  cases trial <;>
    simp [resolveParts, session, win, ev, toOutcome, diagnostic, targetFailure, windowOutcome,
      Except.bind, Except.mapError, bind, pure, Except.pure]

def namesTrial (state : FindState) (s : Session) : List Winlink → Trial
  | [] => .error (setLink state s none)
  | [l] => .ok (selectLink state s l)
  | l :: _ :: _ => .error (setLink state s (some l))

def windowMatchLinks (srv : Server) (s : Session) (test : Bytes → Bool) : List Winlink :=
  s.links.filter fun l => (windowById srv l.window).any fun w => test w.name

def windowNameChoices (g : Given) (srv : Server) (exact : Bool) (s : Session)
    (text : Bytes) : List Winlink :=
  match windowNameLinks srv s text with
  | [] =>
    if exact then [] else
      match windowMatchLinks srv s (fun name => hasPrefix name text) with
      | [] => windowMatchLinks srv s (g.fnmatch text)
      | hits => hits
  | hits => hits

theorem window_names_order :
    windowNames ev state s text =
      namesTrial state s (windowNameChoices ev.g ev.srv ev.flags.exactWindow s text) := by
  unfold windowNames windowNameChoices
  simp only [scan_as_filter, windowNameLinks, windowMatchLinks]
  generalize s.links.filter (fun l => (windowById ev.srv l.window).any
    (fun w => w.name == text)) = exacts
  generalize s.links.filter (fun l => (windowById ev.srv l.window).any
    (fun w => hasPrefix w.name text)) = prefixes
  generalize s.links.filter (fun l => (windowById ev.srv l.window).any
    (fun w => ev.g.fnmatch text w.name)) = patterns
  cases exacts with
  | nil =>
    cases ev.flags.exactWindow
    · cases prefixes with
      | nil => cases patterns with
        | nil => rfl
        | cons l rest => cases rest <;> rfl
      | cons l rest => cases rest <;> rfl
    · rfl
  | cons l rest => cases rest <;> rfl

structure WindowNameLookup (flags : Flags) (s : Session) (text : Bytes) : Prop where
  noId : starts text 64 = false
  noSpecial : flags.exactWindow = false →
    startsOffset text = false ∧ text ≠ ascii "!" ∧ text ≠ ascii "^" ∧ text ≠ ascii "$"
  noIndex : startsOffset text = false → ∀ i, strtonum text 0 intMax = some i →
    linkAt s i.toNat = none ∧ flags.windowIndex = false

theorem window_name_path (lookup : sessionById ev.srv s.id = some s)
    (h : WindowNameLookup ev.flags s text) :
    getWindowInSession ev (sessionSeed s) text =
      windowNames ev (useCurrentLink (sessionSeed s) s) s text := by
  cases he : ev.flags.exactWindow with
  | true =>
    cases ho : startsOffset text with
    | true =>
      simp [getWindowInSession, sessionSeed, setSession, lookup, h.noId, he, ho, Option.bind]
    | false =>
      cases parsed : strtonum text 0 intMax with
      | none =>
        simp [getWindowInSession, sessionSeed, setSession, lookup, h.noId, he, ho, parsed, Option.bind]
      | some i =>
        obtain ⟨hl, hm⟩ := h.noIndex ho i parsed
        simp [getWindowInSession, sessionSeed, setSession, lookup, h.noId, he, ho, parsed,
          hl, hm, Option.bind]
  | false =>
    obtain ⟨ho, hlast, hfirst, hend⟩ := h.noSpecial he
    cases parsed : strtonum text 0 intMax with
    | none =>
      simp [getWindowInSession, sessionSeed, setSession, lookup, h.noId, he, ho,
        hlast, hfirst, hend, parsed, Option.bind]
    | some i =>
      obtain ⟨hl, hm⟩ := h.noIndex ho i parsed
      simp [getWindowInSession, sessionSeed, setSession, lookup, h.noId, he, ho,
        hlast, hfirst, hend, parsed, hl, hm, Option.bind]

theorem resolve_window_names (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (noDot : 46 ∉ raw)
    (prepared : preparePart (some raw) (hasExactPrefix (some raw)) windowAliases = some text)
    (name : WindowNameLookup
      { flags with exactWindow := flags.exactWindow || hasExactPrefix (some raw) } s text) :
    resolve g srv ctx (some (s.name ++ 58 :: raw)) type flags =
      windowOutcome srv flags text (namesTrial (useCurrentLink (sessionSeed s) s) s
        (windowNameChoices g srv (flags.exactWindow || hasExactPrefix (some raw)) s text)) := by
  apply resolve_window_trial wf mem sessionPart noDot prepared
  intro current
  rw [window_name_path (session_by_id wf mem) name, window_names_order]

theorem window_exact_wins (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (noDot : 46 ∉ raw)
    (prepared : preparePart (some raw) (hasExactPrefix (some raw)) windowAliases = some text)
    (name : WindowNameLookup
      { flags with exactWindow := flags.exactWindow || hasExactPrefix (some raw) } s text)
    (hits : windowNameLinks srv s text = [l]) :
    resolve g srv ctx (some (s.name ++ 58 :: raw)) type flags =
      .found (fromWinlinkPane s l ((windowById srv l.window).bind (·.active))) := by
  simpa [windowNameChoices, hits, windowOutcome, namesTrial, selectLink, setLink,
    useActivePane, useCurrentLink, sessionSeed, setSession, fromWinlinkPane] using
    resolve_window_names (g := g) (ctx := ctx) (type := type) wf mem sessionPart noDot prepared name

theorem window_ambiguous (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (noDot : 46 ∉ raw)
    (prepared : preparePart (some raw) (hasExactPrefix (some raw)) windowAliases = some text)
    (name : WindowNameLookup
      { flags with exactWindow := flags.exactWindow || hasExactPrefix (some raw) } s text)
    (hits : windowNameLinks srv s text = first :: second :: rest) :
    resolve g srv ctx (some (s.name ++ 58 :: raw)) type flags =
      targetFailure flags "can't find window: " text
        { session := some s.id, link := some ⟨s.id, first.index⟩,
          window := (currentLink s).map (·.window) } := by
  simpa [windowNameChoices, hits, windowOutcome, namesTrial, setLink, useCurrentLink,
    sessionSeed, setSession] using
    resolve_window_names (g := g) (ctx := ctx) (type := type) wf mem sessionPart noDot prepared name

end Tmuxspec.Find.Strong
