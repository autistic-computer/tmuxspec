import Tmuxspec.Find.Target

namespace Tmuxspec.Find

open Resolution

def WholeTarget (text : Bytes) : Prop :=
  text ∈ [ascii "@", ascii "{active}", ascii "{current}", ascii "=", ascii "{mouse}",
    ascii "~", ascii "{marked}"]

structure PlainName (name : Bytes) : Prop where
  nonempty : name ≠ []
  noColon : 58 ∉ name
  noDot : 46 ∉ name
  noSessionId : starts name 36 = false
  noWindowId : starts name 64 = false
  noPaneId : starts name 37 = false
  noExact : starts name 61 = false
  ordinary : ¬ WholeTarget name

structure DecimalDigits (digits : Bytes) (number : Nat) : Prop where
  nonempty : digits ≠ []
  allDigits : ∀ byte ∈ digits, 48 ≤ byte ∧ byte ≤ 57
  value : digits.foldl (fun n byte => n * 10 + (byte.toNat - 48)) 0 = number

def sessionTargetState (srv : Server) (s : Session) : FindState :=
  let link := currentLink s
  { session := some s.id, link := link.map (fun l => ⟨s.id, l.index⟩),
    window := link.map (·.window), pane := (link.bind fun l => windowById srv l.window).bind
      (·.active) }

def targetFailure (flags : Flags) (label : String) (text : Bytes) (state : FindState := {}) :
    Outcome :=
  .failed (ascii label ++ text) (!(flags.quiet || flags.canFail)) state

def sessionTargetOutcome (srv : Server) (flags : Flags) (text : Bytes) :
    Option Session → Outcome
  | some s => .found (sessionTargetState srv s)
  | none => targetFailure flags "can't find session: " text

def exactSessionOrClient (srv : Server) (text : Bytes) : Option Session :=
  (sessionByName srv text).orElse fun () => do
    let c ← clientAt srv (findClient srv {} (some text))
    c.session.bind (sessionById srv)

def sessionPrefixes (srv : Server) (text : Bytes) : List Session :=
  srv.sessions.filter fun s => hasPrefix s.name text

def sessionPatterns (g : Given) (srv : Server) (text : Bytes) : List Session :=
  srv.sessions.filter fun s => g.fnmatch text s.name

private def uniqueMatch : List α → Option α
  | [item] => some item
  | _ => none

private theorem find_key_none [BEq β] [LawfulBEq β] {items : List α}
    {key : α → β} {k : β} (h : ∀ a ∈ items, key a ≠ k) :
    items.find? (fun a => key a == k) = none := by
  rw [List.find?_eq_none]
  intro a ha
  simpa using h a ha

private theorem find_key_of_mem [BEq β] [LawfulBEq β] {items : List α} {key : α → β}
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

private theorem keys_distinct [DecidableEq β] {items : List α} {key : α → β}
    (h : (items.map key).Nodup) : items.Pairwise (fun a b => key a ≠ key b) := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    exact List.pairwise_cons.mpr
      ⟨fun b hb he => h.1 (List.mem_map.mpr ⟨b, hb, he.symm⟩), ih h.2⟩

private theorem lex_name_irrefl (name : Bytes) : ¬ List.Lex (· < ·) name name := by
  induction name with
  | nil => intro h; cases h
  | cons b rest ih =>
    intro h
    cases h with
    | rel h => exact UInt8.lt_irrefl b h
    | cons h => exact ih h

private theorem session_by_name (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    sessionByName srv s.name = some s := by
  apply find_key_of_mem _ mem
  refine wf.sessionOrder.imp ?_
  intro a b h (he : a.name = b.name)
  rw [← he] at h
  exact lex_name_irrefl a.name h

private theorem session_by_id (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    sessionById srv s.id = some s :=
  find_key_of_mem (keys_distinct wf.sessionIds) mem

private theorem window_by_id (wf : WellFormed srv) (mem : w ∈ srv.windows) :
    windowById srv w.id = some w :=
  find_key_of_mem (keys_distinct wf.windowIds) mem

private theorem link_at_index (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (link : l ∈ s.links) : linkAt s l.index = some l :=
  find_key_of_mem ((wf.linkOrder s mem).imp (fun h => Nat.ne_of_lt h)) link

private theorem current_objects (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    ∃ l ∈ s.links, ∃ w ∈ srv.windows,
      s.current = some l.index ∧ currentLink s = some l ∧ windowById srv l.window = some w := by
  obtain ⟨l, hl, hc⟩ := wf.currentLinks s mem
  obtain ⟨w, hw, hid⟩ := wf.linkWindows s mem l hl
  refine ⟨l, hl, w, hw, hc, ?_, ?_⟩
  · simp [currentLink, hc, link_at_index wf mem hl]
  · rw [← hid]
    exact window_by_id wf hw

private theorem from_session (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    fromSession srv s.id = some (sessionTargetState srv s) := by
  obtain ⟨l, hl, w, _, hc, hcur, hw⟩ := current_objects wf mem
  simp [fromSession, stateFromCurrent, session_by_id wf mem, hc, link_at_index wf mem hl,
    hw, sessionTargetState, hcur]

private theorem selected_valid (wf : WellFormed srv)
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

private theorem split_first_absent {delimiter : UInt8} {text : Bytes}
    (absent : delimiter ∉ text) : splitFirst text delimiter = (text, none) := by
  have taken : text.takeWhile (· != delimiter) = text := by
    induction text with
    | nil => rfl
    | cons b tail ih =>
      have hb : b ≠ delimiter := fun h => absent (h ▸ List.mem_cons_self)
      have ht : delimiter ∉ tail := fun h => absent (List.mem_cons_of_mem b h)
      simp [hb, ih ht]
  simp [splitFirst, taken]

private theorem split_first_append {delimiter : UInt8} {text tail : Bytes}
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

private theorem no_whole_target_of_colon {text : Bytes} (colon : 58 ∈ text) :
    ¬ WholeTarget text := by
  intro h
  have absent : ∀ t ∈ [ascii "@", ascii "{active}", ascii "{current}", ascii "=",
      ascii "{mouse}", ascii "~", ascii "{marked}"], (58 : UInt8) ∉ t := by decide +kernel
  exact absent text h colon

private theorem whole_target_sigil (h : WholeTarget (sigil :: digits)) (nonempty : digits ≠ []) :
    sigil = 123 := by
  have heads : ∀ t ∈ [ascii "@", ascii "{active}", ascii "{current}", ascii "=",
      ascii "{mouse}", ascii "~", ascii "{marked}"],
      1 < (t : Bytes).length → t.head? = some 123 := by decide +kernel
  have size : 1 < (sigil :: digits).length := by cases digits <;> simp_all
  simpa using heads _ h size

private theorem ordinary_resolve (wf : WellFormed srv)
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

private theorem prepare_plain {text : Bytes} {aliases : List (String × String)}
    (nonempty : text ≠ []) (alias : applyAliases aliases text = text) :
    preparePart (some text) false aliases = some text := by
  simp [preparePart, nonempty, alias]

private theorem bind_session_outcome (wf : WellFormed srv) (ev : Eval) (hev : ev.srv = srv)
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

private theorem scan_as_filter (test : α → Bool) (items : List α) :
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

private theorem exact_candidate_mem (h : exactSessionOrClient srv text = some s) :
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

private theorem session_trial (notId : starts text 36 = false) :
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

private theorem unique_match_mem {xs : List α} (h : uniqueMatch xs = some a) : a ∈ xs := by
  cases xs with
  | nil => cases h
  | cons item rest =>
    cases rest with
    | nil => simpa [uniqueMatch] using h.symm
    | cons => cases h

private theorem session_choice_mem {flags : Flags}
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

private theorem resolve_session_plain_or_exact (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current) (plain : PlainName text)
    (exact : Bool) :
    resolve g srv ctx (some (if exact then 61 :: text else text)) .session flags =
      sessionTargetOutcome srv flags text
        ((exactSessionOrClient srv text).orElse fun () =>
          if flags.exactSession || exact then none
          else match sessionPrefixes srv text with
            | [] => uniqueMatch (sessionPatterns g srv text)
            | a :: rest => uniqueMatch (a :: rest)) := by
  have noColon : 58 ∉ (if exact then 61 :: text else text) := by
    cases exact <;> simp [plain.noColon]
  have noDot : 46 ∉ (if exact then 61 :: text else text) := by
    cases exact <;> simp [plain.noDot]
  have nonempty : (if exact then 61 :: text else text) ≠ [] := by
    cases exact <;> simp [plain.nonempty]
  have ordinary : ¬ WholeTarget (if exact then 61 :: text else text) := by
    cases exact with
    | false => exact plain.ordinary
    | true =>
      intro h
      have := whole_target_sigil h plain.nonempty
      contradiction
  have parts : splitTarget (if exact then 61 :: text else text) .session =
      { session := some (if exact then 61 :: text else text) } := by
    cases exact with
    | false =>
      simp [splitTarget, split_first_absent plain.noColon, split_first_absent plain.noDot,
        plain.noSessionId, plain.noWindowId, plain.noPaneId]
    | true =>
      have nc : 58 ∉ (61 :: text : Bytes) := by simpa using noColon
      have nd : 46 ∉ (61 :: text : Bytes) := by simpa using noDot
      simp [splitTarget, split_first_absent nc, split_first_absent nd, starts]
  have prefixed : hasExactPrefix (some (if exact then 61 :: text else text)) = exact := by
    cases exact with
    | false => exact plain.noExact
    | true => rfl
  have prepared : preparePart (some (if exact then 61 :: text else text)) exact [] =
      some text := by
    cases exact <;> simp [preparePart, plain.nonempty, applyAliases]
  rw [ordinary_resolve wf cur nonempty ordinary parts]
  simp only [prefixed, prepared]
  let ev : Eval := ⟨g, srv, current, { flags with exactSession := flags.exactSession || exact }⟩
  change toOutcome (resolveParts ev { session := some text }) = _
  exact bind_session_outcome (ev := ev) wf rfl (session_trial plain.noSessionId)
    (fun _ h => session_choice_mem (flags := ev.flags) h)

theorem session_exact_wins (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current) (plain : PlainName s.name)
    (mem : s ∈ srv.sessions) :
    resolve g srv ctx (some s.name) .session flags = .found (sessionTargetState srv s) := by
  simpa [exactSessionOrClient, session_by_name wf mem, sessionTargetOutcome] using
    resolve_session_plain_or_exact (g := g) wf cur plain false

theorem session_prefix (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current) (plain : PlainName text)
    (noName : sessionByName srv text = none) (noClient : findClient srv {} (some text) = none)
    (prefixes : sessionPrefixes srv text = first :: rest) :
    resolve g srv ctx (some text) .session flags =
      sessionTargetOutcome srv flags text
        (if flags.exactSession then none else if rest.isEmpty then some first else none) := by
  cases rest <;>
    simpa [exactSessionOrClient, noName, noClient, clientAt, bind, Option.bind,
      prefixes, uniqueMatch] using
    resolve_session_plain_or_exact (g := g) wf cur plain false

theorem session_pattern (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current) (plain : PlainName text)
    (noName : sessionByName srv text = none) (noClient : findClient srv {} (some text) = none)
    (noPrefix : sessionPrefixes srv text = []) :
    resolve g srv ctx (some text) .session flags =
      sessionTargetOutcome srv flags text
        (if flags.exactSession then none else
          match sessionPatterns g srv text with
          | [s] => some s
          | _ => none) := by
  have result := resolve_session_plain_or_exact (g := g) wf cur plain false
  have same : uniqueMatch (sessionPatterns g srv text) =
      (match sessionPatterns g srv text with | [s] => some s | _ => none) := by
    cases sessionPatterns g srv text with
    | nil => rfl
    | cons x xs => cases xs <;> rfl
  simpa [exactSessionOrClient, noName, noClient, clientAt, bind, Option.bind, noPrefix, same]
    using result

theorem session_exact_flag (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current) (plain : PlainName text) :
    resolve g srv ctx (some (61 :: text)) .session flags =
      sessionTargetOutcome srv flags text (exactSessionOrClient srv text) := by
  simpa using resolve_session_plain_or_exact (g := g) wf cur plain true

private theorem decimal_value {digits : Bytes} (valid : ∀ b ∈ digits, 48 ≤ b ∧ b ≤ 57)
    (limit start : Nat) :
    decimal limit start digits =
      if (digits ≠ []) ∧ limit < digits.foldl (fun n b => n * 10 + (b.toNat - 48)) start
      then none else some (digits.foldl (fun n b => n * 10 + (b.toNat - 48)) start) := by
  have monotone (xs : Bytes) (n : Nat) :
      n ≤ xs.foldl (fun v b => v * 10 + (b.toNat - 48)) n := by
    induction xs generalizing n with
    | nil => simp
    | cons b rest ih =>
      simp only [List.foldl_cons]
      exact Nat.le_trans (by omega) (ih _)
  induction digits generalizing start with
  | nil => simp [decimal]
  | cons b rest ih =>
    have ⟨low, high⟩ := valid b List.mem_cons_self
    have hrest : ∀ byte ∈ rest, 48 ≤ byte ∧ byte ≤ 57 :=
      fun byte hb => valid byte (List.mem_cons_of_mem b hb)
    let next := start * 10 + (b.toNat - 48)
    have step : decimal limit start (b :: rest) =
        if limit < next then none else decimal limit next rest := by
      simp only [decimal, next, UInt8.not_lt.mpr low, UInt8.not_lt.mpr high, decide_false,
        Bool.or_self, Bool.false_eq_true, ite_false]
    rw [step]
    simp only [List.foldl_cons,
      ← show next = start * 10 + (b.toNat - 48) from rfl]
    by_cases over : limit < next
    · have total := Nat.lt_of_lt_of_le over (monotone rest next)
      simp [over, total]
    · rw [ite_eq_right over, ih hrest]
      cases rest <;> simp [over]

private theorem digit_not (hd : DecimalDigits digits n) {byte : UInt8}
    (bad : byte < 48 ∨ 57 < byte) : byte ∉ digits := by
  intro mem
  obtain ⟨lo, hi⟩ := hd.allDigits byte mem
  exact bad.elim (fun h => (UInt8.not_lt.mpr lo) h) (fun h => (UInt8.not_lt.mpr hi) h)

private theorem unsigned_id_text (hd : DecimalDigits digits n) {sigil : UInt8} :
    idFromText sigil (sigil :: digits) = if n ≤ uintMax.toNat then some n else none := by
  obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil hd.nonempty
  have bmem : b ∈ b :: rest := List.mem_cons_self
  have bne (byte : UInt8) (bad : byte < 48 ∨ 57 < byte) : b ≠ byte :=
    fun h => digit_not hd bad (h ▸ bmem)
  have space := bne 32 (by decide +kernel)
  have minus := bne 45 (by decide +kernel)
  have plus := bne 43 (by decide +kernel)
  have noWhite : ¬ b ≤ 13 := by
    intro h
    exact (UInt8.not_lt.mpr (hd.allDigits b bmem).1) (UInt8.lt_of_le_of_lt h (by decide +kernel))
  have conversion := decimal_value hd.allDigits 9223372036854775807 0
  have conversion : decimal 9223372036854775807 0 (b :: rest) =
      if 9223372036854775807 < n then none else some n := by
    rw [hd.value] at conversion
    simpa using conversion
  have upper : ((n : Int) ≤ uintMax) ↔ n ≤ uintMax.toNat := by
    change ((n : Int) ≤ (4294967295 : Nat)) ↔ n ≤ 4294967295
    exact Int.ofNat_le
  by_cases large : 9223372036854775807 < n
  · have outOfRange : ¬ n ≤ uintMax.toNat := by
      have : uintMax.toNat = 4294967295 := by decide +kernel
      omega
    simp [idFromText, starts, strtonum, space, noWhite, minus, plus,
      conversion, large, outOfRange, bind, Option.bind]
  · by_cases range : n ≤ uintMax.toNat <;>
      simp [idFromText, starts, strtonum, space, noWhite, minus, plus,
        conversion, large, upper, range, bind, Option.bind]

private theorem id_text_lookup {items : List α} {key : α → Nat}
    (bounds : ∀ a ∈ items, key a ≤ uintMax.toNat)
    (hd : DecimalDigits digits n) (sigil : UInt8) :
    (idFromText sigil (sigil :: digits)).bind (fun id => items.find? (fun a => key a == id)) =
      items.find? (fun a => key a == n) := by
  rw [unsigned_id_text hd]
  by_cases range : n ≤ uintMax.toNat
  · simp [range]
  · simp only [range, ↓reduceIte, Option.bind_none]
    symm
    exact find_key_none (fun a h he => range (he ▸ bounds a h))

private theorem split_id_target (hd : DecimalDigits digits n)
    (sigil : UInt8) (which : sigil = 36 ∨ sigil = 64 ∨ sigil = 37) :
    splitTarget (sigil :: digits) type =
      if sigil = 36 then { session := some (sigil :: digits) }
      else if sigil = 64 then { window := some (sigil :: digits) }
      else { pane := some (sigil :: digits) } := by
  have noColon : 58 ∉ sigil :: digits := by
    rcases which with rfl | rfl | rfl <;> simp [digit_not hd (byte := 58) (by decide +kernel)]
  have noDot : 46 ∉ sigil :: digits := by
    rcases which with rfl | rfl | rfl <;> simp [digit_not hd (byte := 46) (by decide +kernel)]
  rcases which with rfl | rfl | rfl <;>
    simp [splitTarget, split_first_absent noColon, split_first_absent noDot, starts]

private theorem ordinary_id_target (hd : DecimalDigits digits n) (sigil : UInt8)
    (which : sigil = 36 ∨ sigil = 64 ∨ sigil = 37) :
    ¬ WholeTarget (sigil :: digits) := by
  intro h
  have hs := whole_target_sigil h hd.nonempty
  rcases which with rfl | rfl | rfl <;> contradiction

private theorem window_id_alias (digits : Bytes) : applyAliases windowAliases (64 :: digits) =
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

private theorem pane_id_alias (digits : Bytes) : applyAliases paneAliases (37 :: digits) =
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

theorem resolve_session_id (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current) (hd : DecimalDigits digits n) :
    resolve g srv ctx (some (36 :: digits)) type flags =
      sessionTargetOutcome srv flags (36 :: digits) (sessionById srv n) := by
  have splitText : splitTarget (36 :: digits) type = { session := some (36 :: digits) } :=
    split_id_target hd 36 (Or.inl rfl)
  rw [ordinary_resolve wf cur (by simp) (ordinary_id_target hd 36 (Or.inl rfl)) splitText]
  change toOutcome (resolveParts ⟨g, srv, current, flags⟩ { session := some (36 :: digits) }) = _
  apply bind_session_outcome (ev := ⟨g, srv, current, flags⟩) wf rfl
  · have lookup : sessionByIdText srv (36 :: digits) = sessionById srv n :=
      id_text_lookup wf.idBounds.1 hd 36
    cases hit : sessionById srv n <;>
      simp [getSession, starts, lookup, hit, accept, setSession]
  · intro s hs
    exact List.mem_of_find?_eq_some hs

private theorem rank_fold (accept valid : α → Bool) (better : α → α → Bool)
    (items : List α) (best : Option α) :
    match items.foldl (fun prev item =>
        if accept item && valid item && (prev.all fun b => better item b) then some item else prev) best with
    | none => best = none ∧ ∀ item ∈ items, (accept item && valid item) = false
    | some a => (a ∈ items ∧ (accept a && valid a) = true) ∨ best = some a := by
  induction items generalizing best with
  | nil => cases best <;> simp
  | cons a rest ih =>
    rw [List.foldl_cons]
    cases take : (accept a && valid a && (best.all fun b => better a b)) with
    | true =>
      have ha := (Bool.and_eq_true_iff.mp take).1
      simp only [↓reduceIte]
      cases folded : rest.foldl (fun prev item =>
          if accept item && valid item && (prev.all fun b => better item b) then some item else prev) (some a) with
      | none =>
        have pick := ih (some a)
        rw [folded] at pick
        have impossible : some a = none := pick.1
        cases impossible
      | some hit =>
        have pick := ih (some a)
        rw [folded] at pick
        rcases pick with ⟨mem, ht⟩ | hitEq
        · exact Or.inl ⟨List.mem_cons_of_mem _ mem, ht⟩
        · cases hitEq
          exact Or.inl ⟨List.mem_cons_self, ha⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have pick := ih best
      cases folded : rest.foldl (fun prev item =>
          if accept item && valid item && (prev.all fun b => better item b) then some item else prev) best with
      | none =>
        rw [folded] at pick
        obtain ⟨rfl, absent⟩ := pick
        refine ⟨rfl, fun item mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | h
        · simpa using take
        · exact absent item h
      | some hit =>
        rw [folded] at pick
        rcases pick with ⟨mem, ht⟩ | hs
        · exact Or.inl ⟨List.mem_cons_of_mem _ mem, ht⟩
        · exact Or.inr hs

private theorem session_valid_of_mem (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    sessionValid srv s = true := by
  obtain ⟨_, _, w, hw, _, hcur, lookup⟩ := current_objects wf mem
  obtain ⟨p, _, active⟩ := wf.activePanes w hw
  simp [sessionValid, session_by_id wf mem, hcur, lookup, active]

private theorem ranked_session_spec (srv : Server) (flags : Flags) (window : Nat) :
    match bestSessionWithWindow srv flags window with
    | none => ∀ item ∈ srv.sessions, (sessionHas item window && sessionValid srv item) = false
    | some a => a ∈ srv.sessions ∧ (sessionHas a window && sessionValid srv a) = true := by
  have folded := rank_fold (fun s => sessionHas s window) (sessionValid srv)
    (sessionBetter flags) srv.sessions none
  have same : bestSessionWithWindow srv flags window =
      srv.sessions.foldl (fun prev s =>
        if sessionHas s window && sessionValid srv s && (prev.all fun b => sessionBetter flags s b)
        then some s else prev) none := rfl
  rw [← same] at folded
  cases host : bestSessionWithWindow srv flags window <;> rw [host] at folded <;> simpa using folded

private theorem best_session_hosts (result : bestSessionWithWindow srv flags window = some s) :
    s ∈ srv.sessions ∧ sessionHas s window = true := by
  have ranked := ranked_session_spec srv flags window
  rw [result] at ranked
  exact ⟨ranked.1, (Bool.and_eq_true_iff.mp ranked.2).1⟩

private theorem no_best_session (wf : WellFormed srv)
    (result : bestSessionWithWindow srv flags window = none) :
    ∀ s ∈ srv.sessions, sessionHas s window = false := by
  have ranked := ranked_session_spec srv flags window
  rw [result] at ranked
  intro s hs
  simpa [session_valid_of_mem wf hs] using ranked s hs

private theorem first_link_window (h : firstLinkTo s window = some l) :
    l ∈ s.links ∧ l.window = window := by
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem current_link_mem (h : currentLink s = some l) : l ∈ s.links := by
  cases hc : s.current with
  | none => simp [currentLink, hc] at h
  | some i =>
    have hit : linkAt s i = some l := by simpa [currentLink, hc] using h
    exact List.mem_of_find?_eq_some hit

private theorem best_link_exists (h : sessionHas s window = true) :
    ∃ l ∈ s.links, bestLinkTo s window = some l ∧ l.window = window := by
  cases first : firstLinkTo s window with
  | none => simp [sessionHas, first] at h
  | some l =>
    obtain ⟨mem, id⟩ := first_link_window first
    cases current : currentLink s with
    | none => exact ⟨l, mem, by simp [bestLinkTo, current, first], id⟩
    | some c =>
      by_cases same : c.window = window
      · exact ⟨c, current_link_mem current, by simp [bestLinkTo, current, same], same⟩
      · exact ⟨l, mem, by simp [bestLinkTo, current, same, first], id⟩

def rankedHost (srv : Server) (flags : Flags) (window : Nat) : Option (Session × Winlink) := do
  let s ← bestSessionWithWindow srv flags window
  let l ← bestLinkTo s window
  return (s, l)

theorem ranked_host_none_iff (wf : WellFormed srv) :
    rankedHost srv flags window = none ↔
      ∀ s ∈ srv.sessions, ∀ l ∈ s.links, l.window ≠ window := by
  have hit (s : Session) (l : Winlink) (mem : l ∈ s.links) (equal : l.window = window) :
      sessionHas s window = true := by
    unfold sessionHas firstLinkTo
    rw [List.isSome_find?]
    exact List.any_eq_true.mpr ⟨l, mem, by simp [equal]⟩
  cases best : bestSessionWithWindow srv flags window with
  | none =>
    simp [rankedHost, best, bind, Option.bind]
    intro s hs l hl he
    have := no_best_session wf best s hs
    rw [hit s l hl he] at this
    contradiction
  | some s =>
    obtain ⟨mem, hosts⟩ := best_session_hosts best
    obtain ⟨l, hl, link, id⟩ := best_link_exists hosts
    simp [rankedHost, best, link, bind, Option.bind, pure]
    exact ⟨s, mem, l, hl, id⟩

private theorem best_host_trial (ev : Eval) (state : FindState) (window : Nat) :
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

theorem resolve_window_id (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current) (hd : DecimalDigits digits n) :
    resolve g srv ctx (some (64 :: digits)) type flags =
      match windowById srv n with
      | none => targetFailure flags "can't find window: " (64 :: digits)
      | some w =>
        match rankedHost srv flags w.id with
        | none => targetFailure flags "can't find window: " (64 :: digits)
            { window := some w.id }
        | some (s, l) => .found { fromWinlinkPane s l w.active with window := some w.id } := by
  have splitText : splitTarget (64 :: digits) type = { window := some (64 :: digits) } :=
    split_id_target hd 64 (Or.inr (Or.inl rfl))
  rw [ordinary_resolve wf cur (by simp) (ordinary_id_target hd 64 (Or.inr (Or.inl rfl))) splitText]
  have lookup : windowByIdText srv (64 :: digits) = windowById srv n :=
    id_text_lookup wf.idBounds.2.1 hd 64
  have part : preparePart (some (64 :: digits)) false windowAliases = some (64 :: digits) :=
    prepare_plain (by simp) (window_id_alias digits)
  have notExact : hasExactPrefix (some (64 :: digits)) = false := rfl
  simp only [notExact, part]
  change toOutcome (resolveParts ⟨g, srv, current, flags⟩ { window := some (64 :: digits) }) = _
  cases hit : windowById srv n with
  | none =>
    simp [resolveParts, getWindow, starts, lookup, hit, targetFailure, diagnostic, toOutcome,
      Except.mapError, Except.bind, Except.pure, bind, pure, throw, MonadExceptOf.throw, throwThe]
  | some w =>
    have same : windowById srv w.id = some w := window_by_id wf (List.mem_of_find?_eq_some hit)
    cases host : rankedHost srv flags w.id with
    | none =>
      simp [resolveParts, getWindow, starts, lookup, hit, best_host_trial, host,
        targetFailure, diagnostic, toOutcome, Except.mapError, Except.bind, Except.pure,
        bind, pure]
    | some pair =>
      obtain ⟨s, l⟩ := pair
      simp [resolveParts, getWindow, starts, lookup, hit, best_host_trial, host,
        fromWinlinkPane, useActivePane, same, toOutcome, Except.mapError, Except.bind,
        Except.pure, bind, pure]

theorem resolve_pane_id (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current) (hd : DecimalDigits digits n) :
    resolve g srv ctx (some (37 :: digits)) type flags =
      if flags.windowIndex then targetFailure flags "can't specify pane here" []
      else match paneById srv n with
        | none => targetFailure flags "can't find pane: " (37 :: digits)
        | some (w, p) =>
          match rankedHost srv flags w.id with
          | none => targetFailure flags "can't find pane: " (37 :: digits)
              { window := some w.id, pane := some p.id }
          | some (s, l) => .found { fromWinlinkPane s l (some p.id) with window := some w.id } := by
  have splitText : splitTarget (37 :: digits) type = { pane := some (37 :: digits) } :=
    split_id_target hd 37 (Or.inr (Or.inr rfl))
  rw [ordinary_resolve wf cur (by simp) (ordinary_id_target hd 37 (Or.inr (Or.inr rfl))) splitText]
  have lookup : paneByIdText srv (37 :: digits) = paneById srv n :=
    id_text_lookup wf.idBounds.2.2 hd 37
  have part : preparePart (some (37 :: digits)) false paneAliases = some (37 :: digits) :=
    prepare_plain (by simp) (pane_id_alias digits)
  simp only [part]
  change toOutcome (resolveParts ⟨g, srv, current, flags⟩ { pane := some (37 :: digits) }) = _
  cases index : flags.windowIndex with
  | true =>
    simp [resolveParts, index, targetFailure, diagnostic, toOutcome, bind, Except.bind,
      throw, MonadExceptOf.throw, throwThe]
  | false =>
    cases hit : paneById srv n with
    | none =>
      simp [resolveParts, getPane, starts, lookup, hit, index, targetFailure, diagnostic, toOutcome,
        Except.mapError, Except.bind, Except.pure, bind, pure, throw, MonadExceptOf.throw, throwThe]
    | some pair =>
      obtain ⟨w, p⟩ := pair
      cases host : rankedHost srv flags w.id with
      | none =>
        simp [resolveParts, getPane, starts, lookup, hit, index, best_host_trial, host,
          targetFailure, diagnostic, toOutcome, Except.mapError, Except.bind, Except.pure,
        bind, pure]
      | some pair =>
        obtain ⟨s, l⟩ := pair
        simp [resolveParts, getPane, starts, lookup, hit, index, best_host_trial, host,
          fromWinlinkPane, toOutcome, Except.mapError, Except.bind, Except.pure, bind, pure]

structure SessionNamePart (name : Bytes) : Prop where
  nonempty : name ≠ []
  noColon : 58 ∉ name
  noSessionId : starts name 36 = false
  noExact : starts name 61 = false

structure PlainWindowName (name : Bytes) : Prop extends PlainName name where
  noOffset : startsOffset name = false
  noIndex : strtonum name 0 intMax = none
  noLast : name ≠ ascii "!"
  noFirst : name ≠ ascii "^"
  noEnd : name ≠ ascii "$"

def windowNameLinks (srv : Server) (s : Session) (name : Bytes) : List Winlink :=
  s.links.filter fun l => (windowById srv l.window).any (fun w => w.name == name)

private theorem window_name_trial (s : Session) (lookup : sessionById ev.srv s.id = some s)
    (plain : PlainWindowName name) :
    getWindowInSession ev (setSession {} (some s)) name =
      windowNames ev (useCurrentLink (setSession {} (some s)) s) s name := by
  cases exact : ev.flags.exactWindow <;>
    simp [getWindowInSession, setSession, lookup, plain.noWindowId, plain.noOffset,
      plain.noIndex, plain.noLast, plain.noFirst, plain.noEnd, exact, Option.bind]

private theorem window_trial_exact (hits : windowNameLinks ev.srv s name = first :: rest) :
    windowNames ev state s name =
      if rest.isEmpty then .ok (selectLink state s first)
      else .error (setLink state s (some first)) := by
  unfold windowNameLinks at hits
  cases rest <;> simp [windowNames, scan_as_filter, hits]

private theorem resolve_window_name (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (sessionPart : SessionNamePart s.name) (mem : s ∈ srv.sessions)
    (plain : PlainWindowName name) (unaliased : applyAliases windowAliases name = name)
    (hits : windowNameLinks srv s name = first :: rest) :
    resolve g srv ctx (some (s.name ++ 58 :: name)) type flags =
      if rest.isEmpty then .found (fromWinlinkPane s first
        ((windowById srv first.window).bind (·.active)))
      else targetFailure flags "can't find window: " name
        { session := some s.id, link := some ⟨s.id, first.index⟩,
          window := (currentLink s).map (·.window) } := by
  have parts : splitTarget (s.name ++ 58 :: name) type =
      { session := some s.name, window := some name, windowOnly := true } := by
    simp [splitTarget, split_first_append sessionPart.noColon, split_first_absent plain.noDot]
  have colon : 58 ∈ s.name ++ 58 :: name := by simp
  have nonempty : s.name ++ 58 :: name ≠ [] := by
    intro h
    rw [h] at colon
    exact List.not_mem_nil colon
  rw [ordinary_resolve wf cur nonempty (no_whole_target_of_colon colon) parts]
  have preparedSession : preparePart (some s.name) false [] = some s.name :=
    prepare_plain sessionPart.nonempty rfl
  have preparedWindow := prepare_plain plain.nonempty unaliased
  have es : hasExactPrefix (some s.name) = false := sessionPart.noExact
  have ew : hasExactPrefix (some name) = false := plain.noExact
  simp only [es, ew, Bool.or_false, preparedSession, preparedWindow]
  let ev : Eval := ⟨g, srv, current, flags⟩
  change toOutcome (resolveParts ev
    { session := some s.name, window := some name, windowOnly := true }) = _
  have session : getSession ev {} s.name = .ok (setSession {} (some s)) := by
    simp [getSession, sessionPart.noSessionId, show ev.srv = srv from rfl,
      session_by_name wf mem, pure, Except.pure]
  have win : getWindowInSession ev (setSession {} (some s)) name =
      if rest.isEmpty then .ok (selectLink (useCurrentLink (setSession {} (some s)) s) s first)
      else .error (setLink (useCurrentLink (setSession {} (some s)) s) s (some first)) :=
    (window_name_trial s (session_by_id wf mem) plain).trans (window_trial_exact hits)
  simp only [ev, setSession, Option.map_some] at win
  cases rest <;>
    simp [resolveParts, session, win, toOutcome, diagnostic, targetFailure, selectLink,
      setLink, useCurrentLink, setSession, useActivePane, fromWinlinkPane, Except.bind,
      Except.mapError, bind, pure, Except.pure, ev]

theorem window_exact_wins (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (sessionPart : SessionNamePart s.name) (mem : s ∈ srv.sessions)
    (plain : PlainWindowName name) (unaliased : applyAliases windowAliases name = name)
    (hits : windowNameLinks srv s name = [l]) :
    resolve g srv ctx (some (s.name ++ 58 :: name)) type flags =
      .found (fromWinlinkPane s l ((windowById srv l.window).bind (·.active))) :=
  resolve_window_name wf cur sessionPart mem plain unaliased hits

theorem window_ambiguous (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (sessionPart : SessionNamePart s.name) (mem : s ∈ srv.sessions)
    (plain : PlainWindowName name) (unaliased : applyAliases windowAliases name = name)
    (hits : windowNameLinks srv s name = first :: second :: rest) :
    resolve g srv ctx (some (s.name ++ 58 :: name)) type flags =
      targetFailure flags "can't find window: " name
        { session := some s.id, link := some ⟨s.id, first.index⟩,
          window := (currentLink s).map (·.window) } :=
  resolve_window_name wf cur sessionPart mem plain unaliased hits

private theorem find_key_iff [BEq β] [LawfulBEq β] {items : List α} {key : α → β}
    (distinct : items.Pairwise (fun a b => key a ≠ key b)) :
    items.find? (fun a => key a == k) = some item ↔ item ∈ items ∧ key item = k := by
  constructor
  · intro lookup
    exact ⟨List.mem_of_find?_eq_some lookup, by simpa using List.find?_some lookup⟩
  · rintro ⟨mem, rfl⟩
    exact find_key_of_mem distinct mem

theorem id_lookups_exact (wf : WellFormed srv) :
    (sessionById srv n = some s ↔ s ∈ srv.sessions ∧ s.id = n) ∧
    (windowById srv n = some w ↔ w ∈ srv.windows ∧ w.id = n) ∧
    (paneById srv n = some (w, p) ↔ w ∈ srv.windows ∧ p ∈ w.panes ∧ p.id = n) := by
  refine ⟨find_key_iff (keys_distinct wf.sessionIds), find_key_iff (keys_distinct wf.windowIds), ?_⟩
  unfold paneById
  rw [find_key_iff (keys_distinct wf.paneIds)]
  simp [ownedPanes, and_assoc]

theorem session_target_state_exact (wf : WellFormed srv) (mem : s ∈ srv.sessions) :
    ∃ l ∈ s.links, ∃ w ∈ srv.windows, ∃ p ∈ w.panes,
      s.current = some l.index ∧ w.id = l.window ∧ w.active = some p.id ∧
      sessionTargetState srv s = { fromWinlinkPane s l (some p.id) with index := -1 } := by
  obtain ⟨l, hl, w, hw, hc, hcur, lookup⟩ := current_objects wf mem
  obtain ⟨p, hp, active⟩ := wf.activePanes w hw
  refine ⟨l, hl, w, hw, p, hp, hc, ?_, active, ?_⟩
  · simpa using List.find?_some lookup
  · simp [sessionTargetState, hcur, lookup, active, fromWinlinkPane]

private def witnessPane (id : Nat) : Pane :=
  ⟨id, [], false, 0, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 1⟩, true, false, false⟩

private def witnessWindow (id : Nat) (name : String) : Window :=
  ⟨id, ascii name, 1, 1, [witnessPane id], some id, [], [id], none, 0, .off⟩

private def witnessAlpha (duplicates : Bool) : Session :=
  ⟨10, ascii "alpha", ⟨0, 0⟩, 0,
    [⟨0, 2⟩, ⟨1, 1⟩] ++ (if duplicates then [⟨2, 1⟩] else []), some 1, []⟩

private def witnessSigil : Session :=
  ⟨20, ascii "$10", ⟨0, 0⟩, 0, [⟨4, 2⟩], some 4, []⟩

private def witnessServer (duplicates : Bool := false) : Server :=
  ⟨[witnessSigil, witnessAlpha duplicates], [witnessWindow 1 "{start}", witnessWindow 2 "regular"],
    [], {}⟩

private theorem witness_wf (duplicates : Bool) : WellFormed (witnessServer duplicates) := by
  cases duplicates <;> constructor <;>
    simp [witnessServer, witnessAlpha, witnessSigil, witnessWindow, witnessPane, ownedPanes,
      rectInRange, uintMax, intMax] <;>
    try decide +kernel

private def witnessGiven : Given :=
  ⟨fun text name => text == ascii "pattern" && name == ascii "alpha",
    fun _ _ => none, fun _ _ _ => none⟩

private def witnessQuery (duplicates : Bool) (text : String) (type : FindType) (flags : Flags) :
    Outcome :=
  resolve witnessGiven (witnessServer duplicates) {} (some (ascii text)) type flags

private theorem pane_index_counterexample :
    (selectCurrent (witnessServer false) {} { windowIndex := true }).isSome = true ∧
    (paneById (witnessServer false) 1).isSome = true ∧
    (rankedHost (witnessServer false) { windowIndex := true } 1).isSome = true ∧
    witnessQuery false "%1" .pane { windowIndex := true } =
      .failed (ascii "can't specify pane here") true {} := by decide +kernel

private theorem exact_session_counterexamples :
    sessionPrefixes (witnessServer false) (ascii "alp") = [witnessAlpha false] ∧
    sessionPatterns witnessGiven (witnessServer false) (ascii "pattern") = [witnessAlpha false] ∧
    sessionPrefixes (witnessServer false) (ascii "pattern") = [] ∧
    exactSessionOrClient (witnessServer false) (ascii "alp") = none ∧
    exactSessionOrClient (witnessServer false) (ascii "pattern") = none ∧
    (selectCurrent (witnessServer false) {} { exactSession := true }).isSome = true ∧
    witnessQuery false "alp" .session { exactSession := true } =
      .failed (ascii "can't find session: alp") true {} ∧
    witnessQuery false "pattern" .session { exactSession := true } =
      .failed (ascii "can't find session: pattern") true {} := by decide +kernel

private theorem exact_flag_window_counterexample :
    witnessQuery false "=alp" .window {} =
      .found ⟨some 10, some ⟨10, 1⟩, some 1, some 1, 1⟩ := by decide +kernel

private theorem witness_alias_plain : PlainWindowName (ascii "{start}") := by
  constructor
  · constructor <;> first | decide +kernel | (unfold WholeTarget; decide +kernel)
  all_goals decide +kernel

private theorem window_alias_counterexamples :
    (selectCurrent (witnessServer false) {} {}).isSome = true ∧
    (selectCurrent (witnessServer true) {} {}).isSome = true ∧
    windowNameLinks (witnessServer false) (witnessAlpha false) (ascii "{start}") = [⟨1, 1⟩] ∧
    windowNameLinks (witnessServer true) (witnessAlpha true) (ascii "{start}") =
      [⟨1, 1⟩, ⟨2, 1⟩] ∧
    witnessQuery false "alpha:{start}" .window {} =
      .found ⟨some 10, some ⟨10, 0⟩, some 2, some 2, 0⟩ ∧
    witnessQuery true "alpha:{start}" .window {} =
      .found ⟨some 10, some ⟨10, 0⟩, some 2, some 2, 0⟩ := by decide +kernel

private theorem window_session_sigil_counterexample :
    sessionByName (witnessServer false) (ascii "$10") = some witnessSigil ∧
    windowNameLinks (witnessServer false) witnessSigil (ascii "regular") = [⟨4, 2⟩] ∧
    witnessQuery false "$10:regular" .window {} =
      .found ⟨some 10, some ⟨10, 0⟩, some 2, some 2, 0⟩ := by decide +kernel

end Tmuxspec.Find
