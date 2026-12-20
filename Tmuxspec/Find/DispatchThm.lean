import Tmuxspec.Find.IndexThm

namespace Tmuxspec.Find.Strong

open Resolution

def BareSpelling (text : Bytes) : Prop :=
  text ≠ [] ∧ 58 ∉ text ∧ 46 ∉ text ∧ ¬ WholeTarget text

theorem split_bare_target (bare : BareSpelling text) :
    splitTarget text type =
      if starts text 36 then { session := some text }
      else if starts text 64 then { window := some text }
      else if starts text 37 then { pane := some text }
      else match type with
        | .session => { session := some text }
        | .window => { window := some text }
        | .pane => { pane := some text } := by
  cases type <;> simp [splitTarget, split_first_absent bare.2.1, split_first_absent bare.2.2.1]

theorem getWindow_fallback (noId : starts text 64 = false) :
    getWindow ev state text only =
      match getWindowInSession ev { state with session := ev.current.session } text with
      | .ok win => .ok win
      | .error retained =>
        if only then .error retained else
          (getSession ev retained text).bind fun selected =>
            match selected.session.bind (sessionById ev.srv) with
            | none => .error selected
            | some s =>
              let st := useCurrentLink selected s
              .ok (if ev.flags.windowIndex then st
                else { st with index := (currentLink s).elim (-1) (fun l => Int.ofNat l.index) }) := by
  simp only [getWindow, noId, Bool.false_eq_true, ite_false]
  cases getWindowInSession ev { state with session := ev.current.session } text with
  | ok => rfl
  | error retained =>
    cases only
    · cases h : getSession ev retained text with
      | error st => simp [h, bind, Except.bind]
      | ok st =>
        cases hsid : st.session.bind (sessionById ev.srv) <;>
          simp [h, hsid, bind, Except.bind, pure, Except.pure, throw, MonadExceptOf.throw, throwThe]
    · rfl

theorem getPane_fallback (noId : starts text 37 = false) :
    getPane ev state text only =
      match getPaneInWindow ev { ev.current with pane := state.pane } text with
      | .ok pane => .ok pane
      | .error retained =>
        if only then .error retained else
          (getWindow ev retained text false).map (useActivePane ev.srv) := by
  simp only [getPane, noId, Bool.false_eq_true, ite_false]
  cases getPaneInWindow ev { ev.current with pane := state.pane } text with
  | ok => rfl
  | error retained => cases only <;> cases getWindow ev retained text false <;> rfl

theorem resolve_bare_window_dispatch (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (bare : BareSpelling raw) (noSession : starts raw 36 = false)
    (noPane : starts raw 37 = false)
    (prepared : preparePart (some raw) (hasExactPrefix (some raw)) windowAliases = some text) :
    resolve g srv ctx (some raw) .window flags =
      windowOutcome srv flags text (getWindow
        ⟨g, srv, current, { flags with exactWindow := flags.exactWindow || hasExactPrefix (some raw) }⟩
        {} text false) := by
  have parts : splitTarget raw .window = { window := some raw } := by
    rw [split_bare_target bare]
    simp [noSession, noPane]
  rw [ordinary_resolve wf cur bare.1 bare.2.2.2 parts]
  simp only [show hasExactPrefix none = false from rfl, Bool.or_false, prepared]
  change toOutcome (resolveParts
    ⟨g, srv, current, { flags with exactWindow := flags.exactWindow || hasExactPrefix (some raw) }⟩
    { window := some text }) = _
  cases h : getWindow
      ⟨g, srv, current, { flags with exactWindow := flags.exactWindow || hasExactPrefix (some raw) }⟩
      {} text false <;>
    simp [resolveParts, h, toOutcome, targetFailure, diagnostic, windowOutcome,
      Except.bind, Except.pure, Except.mapError, bind, pure]

def paneOutcome (flags : Flags) (text : Bytes) : Trial → Outcome
  | .ok st => .found st
  | .error st => targetFailure flags "can't find pane: " text st

theorem resolve_bare_pane_dispatch (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (bare : BareSpelling raw) (noSession : starts raw 36 = false)
    (noWindow : starts raw 64 = false)
    (prepared : preparePart (some raw) false paneAliases = some text) :
    resolve g srv ctx (some raw) .pane flags =
      if flags.windowIndex then targetFailure flags "can't specify pane here" []
      else paneOutcome flags text (getPane ⟨g, srv, current, flags⟩ {} text false) := by
  have parts : splitTarget raw .pane = { pane := some raw } := by
    rw [split_bare_target bare]
    simp [noSession, noWindow]
  rw [ordinary_resolve wf cur bare.1 bare.2.2.2 parts]
  simp only [show hasExactPrefix none = false from rfl, Bool.or_false, prepared]
  change toOutcome (resolveParts ⟨g, srv, current, flags⟩ { pane := some text }) = _
  cases hi : flags.windowIndex <;> cases h : getPane ⟨g, srv, current, flags⟩ {} text false <;>
    simp [resolveParts, hi, h, toOutcome, targetFailure, diagnostic, paneOutcome,
      Except.bind, Except.pure, Except.mapError, bind, pure, throw, MonadExceptOf.throw, throwThe]

def unqualifiedPaneTarget (dotted : Bool) (text : Bytes) : Bytes :=
  if dotted then 46 :: text else text

theorem resolve_unqualified_pane_dispatch (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (bare : BareSpelling raw) (noSession : starts raw 36 = false)
    (noWindow : starts raw 64 = false)
    (prepared : preparePart (some raw) false paneAliases = some text) (dotted : Bool) :
    resolve g srv ctx (some (unqualifiedPaneTarget dotted raw)) .pane flags =
      if flags.windowIndex then targetFailure flags "can't specify pane here" []
      else paneOutcome flags text (getPane ⟨g, srv, current, flags⟩ {} text dotted) := by
  cases dotted with
  | false => exact resolve_bare_pane_dispatch wf cur bare noSession noWindow prepared
  | true =>
    have nc : 58 ∉ (46 :: raw : Bytes) := by simpa using bare.2.1
    have ordinary : ¬ WholeTarget (46 :: raw) := by
      intro hh
      have absent : ∀ t ∈ [ascii "@", ascii "{active}", ascii "{current}", ascii "=",
          ascii "{mouse}", ascii "~", ascii "{marked}"], (46 : UInt8) ∉ t := by decide +kernel
      exact absent _ hh List.mem_cons_self
    have hd : splitFirst (46 :: raw) 46 = ([], some raw) := by simp [splitFirst]
    have parts : splitTarget (46 :: raw) .pane =
        { window := some [], pane := some raw, paneOnly := true } := by
      simp [splitTarget, split_first_absent nc, hd]
    change resolve g srv ctx (some (46 :: raw)) .pane flags = _
    rw [ordinary_resolve wf cur (by simp) ordinary parts]
    simp only [show hasExactPrefix none = false from rfl,
      show hasExactPrefix (some []) = false from rfl, Bool.or_false, prepared]
    change toOutcome (resolveParts ⟨g, srv, current, flags⟩ { pane := some text, paneOnly := true }) = _
    cases hi : flags.windowIndex <;> cases h : getPane ⟨g, srv, current, flags⟩ {} text true <;>
      simp [resolveParts, hi, h, toOutcome, targetFailure, diagnostic, paneOutcome,
        Except.bind, Except.pure, Except.mapError, bind, pure, throw, MonadExceptOf.throw, throwThe]

theorem resolve_prepared_pane_rejected (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (nonempty : raw ≠ []) (ordinary : ¬ WholeTarget raw) (split : splitTarget raw type = parts)
    (prepared : preparePart parts.pane false paneAliases = some text)
    (index : flags.windowIndex = true) :
    resolve g srv ctx (some raw) type flags = targetFailure flags "can't specify pane here" [] := by
  rw [ordinary_resolve wf cur nonempty ordinary split]
  simp [resolveParts, prepared, index, toOutcome, diagnostic, targetFailure,
    bind, Except.bind, throw, MonadExceptOf.throw, throwThe]

theorem resolve_window_pane_dispatch (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (colon : 58 ∉ win ++ 46 :: pane) (dot : 46 ∉ win)
    (wprep : preparePart (some win) (hasExactPrefix (some win)) windowAliases = some wtext)
    (pprep : preparePart (some pane) false paneAliases = some ptext)
    (index : flags.windowIndex = false) :
    resolve g srv ctx (some (win ++ 46 :: pane)) type flags =
      let ev : Eval :=
        ⟨g, srv, current, { flags with exactWindow := flags.exactWindow || hasExactPrefix (some win) }⟩
      match getWindow ev {} wtext false with
      | .error st => targetFailure flags "can't find window: " wtext st
      | .ok st => paneOutcome flags ptext (getPaneInWindow ev st ptext) := by
  have hd : 46 ∈ win ++ 46 :: pane := by simp
  have ordinary : ¬ WholeTarget (win ++ 46 :: pane) := by
    intro h
    have noDot : ∀ t ∈ [ascii "@", ascii "{active}", ascii "{current}", ascii "=",
        ascii "{mouse}", ascii "~", ascii "{marked}"], (46 : UInt8) ∉ t := by decide +kernel
    exact noDot _ h hd
  have nonempty : win ++ 46 :: pane ≠ [] := by
    intro h
    simp [h] at hd
  have parts : splitTarget (win ++ 46 :: pane) type =
      { window := some win, pane := some pane, paneOnly := true } := by
    simp [splitTarget, split_first_absent colon, split_first_append dot]
  rw [ordinary_resolve wf cur nonempty ordinary parts]
  simp only [show hasExactPrefix none = false from rfl, Bool.or_false, wprep, pprep]
  let ev : Eval :=
    ⟨g, srv, current, { flags with exactWindow := flags.exactWindow || hasExactPrefix (some win) }⟩
  change toOutcome (resolveParts ev { window := some wtext, pane := some ptext, paneOnly := true }) = _
  change _ = (match getWindow ev {} wtext false with
    | .error st => targetFailure flags "can't find window: " wtext st
    | .ok st => paneOutcome flags ptext (getPaneInWindow ev st ptext))
  have hIndex : ev.flags.windowIndex = false := index
  cases h : getWindow ev {} wtext false with
  | error st =>
    simp [resolveParts, h, hIndex, toOutcome, targetFailure, diagnostic,
      Except.bind, Except.pure, Except.mapError, bind, pure,
      show ev.flags.quiet = flags.quiet from rfl, show ev.flags.canFail = flags.canFail from rfl]
  | ok st =>
    cases hp : getPaneInWindow ev st ptext <;>
      simp [resolveParts, h, hIndex, hp, toOutcome, targetFailure, diagnostic, paneOutcome,
        Except.bind, Except.pure, Except.mapError, bind, pure, show ev.flags.quiet = flags.quiet from rfl,
        show ev.flags.canFail = flags.canFail from rfl]

theorem resolve_pane_index (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (colon : 58 ∉ win ++ 46 :: pane) (dot : 46 ∉ win)
    (wprep : preparePart (some win) (hasExactPrefix (some win)) windowAliases = some wtext)
    (pprep : preparePart (some pane) false paneAliases = some ptext)
    (index : flags.windowIndex = false)
    (selected : getWindow
        ⟨g, srv, current, { flags with exactWindow := flags.exactWindow || hasExactPrefix (some win) }⟩
        {} wtext false = .ok st)
    (wlookup : st.window.bind (windowById srv) = some w)
    (wm : w ∈ srv.windows) (noId : starts ptext 37 = false)
    (unsigned : startsOffset ptext = false) (notLast : ptext ≠ ascii "!")
    (notDirection : (paneDirections.find? (fun (key, _) => ascii key == ptext)) = none)
    (parsed : strtonum ptext 0 intMax = some j)
    (atOrAbove : w.paneBaseIndex ≤ j.toNat)
    (paneAt : w.panes[j.toNat - w.paneBaseIndex]? = some p) :
    resolve g srv ctx (some (win ++ 46 :: pane)) type flags = .found { st with pane := some p.id } := by
  have bound := (strtonum_bounds parsed).2
  have jb : j.toNat ≤ uintMax.toNat := by
    unfold intMax at bound
    unfold uintMax
    omega
  have bb : w.paneBaseIndex ≤ uintMax.toNat := by
    have b := (wf.windowBounds w wm).2.2
    unfold uintMax
    omega
  rw [resolve_window_pane_dispatch wf cur colon dot wprep pprep index]
  simp [selected, paneOutcome, getPaneInWindow, noId, wlookup, notLast, notDirection,
    unsigned, parsed, paneAtIndex_from_base bb jb atOrAbove, paneAt, pure, Except.pure]

end Tmuxspec.Find.Strong
