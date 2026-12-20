import Tmuxspec.Find.WindowThm

namespace Tmuxspec.Find.Strong

open Resolution

theorem strtonum_bounds (h : strtonum text lo hi = some i) : lo ≤ i ∧ i ≤ hi := by
  let stripped := text.dropWhile fun byte => byte == 32 || (byte >= 9 && byte <= 13)
  let negative := starts stripped 45
  let digits := if negative || starts stripped 43 then stripped.drop 1 else stripped
  let limit := if negative then 9223372036854775808 else 9223372036854775807
  change (if digits.isEmpty then none else (decimal limit 0 digits).bind fun m =>
    let value := if negative then -(Int.ofNat m) else Int.ofNat m
    if lo <= value && value <= hi then some value else none) = some i at h
  by_cases empty : digits.isEmpty = true
  · simp [empty] at h
  · cases parsed : decimal limit 0 digits with
    | none => simp [empty, parsed] at h
    | some m =>
      let value := if negative then -(Int.ofNat m) else Int.ofNat m
      have result : (if lo <= value ∧ value <= hi then some value else none) = some i := by
        simpa [empty, parsed, value] using h
      by_cases bounds : lo ≤ value ∧ value ≤ hi
      · have eq : value = i := by simpa [bounds] using result
        exact eq ▸ bounds
      · simp [bounds] at result

theorem linkAt_index (h : linkAt s i = some l) : l.index = i := by
  simpa using List.find?_some h

theorem currentLink_mem (h : currentLink s = some l) : l ∈ s.links := by
  obtain ⟨_, _, hit⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_of_find?_eq_some hit

theorem resolve_window_index (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (noDot : 46 ∉ raw)
    (prepared : preparePart (some raw) (hasExactPrefix (some raw)) windowAliases = some text)
    (noId : starts text 64 = false) (unsigned : startsOffset text = false)
    (tokens : text ≠ ascii "!" ∧ text ≠ ascii "^" ∧ text ≠ ascii "$")
    (number : strtonum text 0 intMax = some i) (existsAt : linkAt s i.toNat = some l) :
    resolve g srv ctx (some (s.name ++ 58 :: raw)) type flags =
      .found (fromWinlinkPane s l ((windowById srv l.window).bind (·.active))) ∧
      (l.index : Int) = i ∧ validState srv
        (fromWinlinkPane s l ((windowById srv l.window).bind (·.active))) = true := by
  have parsed := strtonum_bounds number
  have hi : (l.index : Int) = i := by
    rw [linkAt_index existsAt, Int.toNat_of_nonneg parsed.1]
  let state := fromWinlinkPane s l ((windowById srv l.window).bind (·.active))
  have found : resolve g srv ctx (some (s.name ++ 58 :: raw)) type flags = .found state := by
    have h := resolve_window_trial (g := g) (ctx := ctx) (flags := flags) (type := type)
      wf mem sessionPart noDot prepared (trial := .ok (selectLink (useCurrentLink (sessionSeed s) s) s l))
    rw [h]
    · rfl
    · intro current
      simp [getWindowInSession, sessionSeed, setSession, session_by_id wf mem, noId, unsigned,
        tokens.1, tokens.2.1, tokens.2.2, number, existsAt, pure, Except.pure]
  refine ⟨found, hi, ?_⟩
  have lm : l ∈ s.links := List.mem_of_find?_eq_some existsAt
  obtain ⟨w, wm, eq⟩ := wf.linkWindows s mem l lm
  have lookup : windowById srv l.window = some w := eq ▸ window_by_id wf wm
  obtain ⟨p, pm, active⟩ := wf.activePanes w wm
  simp [fromWinlinkPane, lookup, active, validState, session_by_id wf mem,
    link_at_index wf mem lm, windowHasPane, List.any_eq_true]
  exact ⟨p, pm, rfl⟩

theorem resolve_missing_window_index (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (noDot : 46 ∉ raw)
    (prepared : preparePart (some raw) (hasExactPrefix (some raw)) windowAliases = some text)
    (noId : starts text 64 = false) (unsigned : startsOffset text = false)
    (tokens : text ≠ ascii "!" ∧ text ≠ ascii "^" ∧ text ≠ ascii "$")
    (number : strtonum text 0 intMax = some i) (missing : linkAt s i.toNat = none)
    (index : flags.windowIndex = true) :
    resolve g srv ctx (some (s.name ++ 58 :: raw)) type flags =
      .found { session := some s.id, window := (currentLink s).map (·.window), index := i } ∧
      0 ≤ i := by
  refine ⟨?_, (strtonum_bounds number).1⟩
  have h := resolve_window_trial (g := g) (ctx := ctx) (flags := flags) (type := type)
    wf mem sessionPart noDot prepared
    (trial := .ok { setLink (useCurrentLink (sessionSeed s) s) s none with index := i })
  rw [h]
  · rfl
  · intro current
    simp [getWindowInSession, sessionSeed, setSession, session_by_id wf mem, noId, unsigned,
      tokens.1, tokens.2.1, tokens.2.2, number, missing, index, pure, Except.pure]

theorem resolve_window_offset (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (noDot : 46 ∉ raw)
    (prepared : preparePart (some raw) (hasExactPrefix (some raw)) windowAliases = some text)
    (id : starts text 64 = false) (sign : startsOffset text = true) (parsed : offset text = some delta)
    (ordinary : flags.windowIndex = false)
    (inexact : (flags.exactWindow || hasExactPrefix (some raw)) = false)
    (current : currentLink s = some l) :
    ∃ pos selected, s.links.findIdx? (·.index == l.index) = some pos ∧
      s.links[((Int.ofNat pos + delta) % Int.ofNat s.links.length).toNat]? = some selected ∧
      resolve g srv ctx (some (s.name ++ 58 :: raw)) type flags =
        .found (fromWinlinkPane s selected ((windowById srv selected.window).bind (·.active))) := by
  have hi : (s.links.findIdx? (·.index == l.index)).isSome = true := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨l, currentLink_mem current, by simp⟩
  obtain ⟨pos, hp⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨hl, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hp
  let dest := (((pos : Int) + delta) % (s.links.length : Int)).toNat
  have hlen : (0 : Int) < (s.links.length : Int) := by omega
  have hlt : dest < s.links.length := by
    have lo := Int.emod_nonneg ((pos : Int) + delta) (by omega : (s.links.length : Int) ≠ 0)
    have hi := Int.emod_lt_of_pos ((pos : Int) + delta) hlen
    dsimp only [dest]
    omega
  have hs : s.links[dest]? = some s.links[dest] := List.getElem?_eq_getElem hlt
  have cycleHit : cycle s.links (·.index == l.index) delta = some s.links[dest] := by
    simp [cycle, hp]
    exact hs
  refine ⟨pos, s.links[dest], hp, hs, ?_⟩
  have h := resolve_window_trial (g := g) (ctx := ctx) (flags := flags) (type := type)
    wf mem sessionPart noDot prepared
    (trial := .ok (selectLink (useCurrentLink (sessionSeed s) s) s s.links[dest]))
  rw [h]
  · rfl
  · intro state
    simp [getWindowInSession, sessionSeed, setSession, session_by_id wf mem, id, sign, parsed,
      current, inexact, ordinary, cycleHit, pure, Except.pure]

inductive WindowEndpoint where
  | previous | first | last

def WindowEndpoint.text : WindowEndpoint → Bytes
  | .previous => ascii "!"
  | .first => ascii "^"
  | .last => ascii "$"

def WindowEndpoint.link (s : Session) : WindowEndpoint → Option Winlink
  | .previous => s.lastWindows.head?.bind (linkAt s)
  | .first => s.links.head?
  | .last => s.links.getLast?

theorem resolve_window_endpoint (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (inexact : flags.exactWindow = false)
    (endpoint : WindowEndpoint) :
    resolve g srv ctx (some (s.name ++ 58 :: endpoint.text)) type flags =
      match endpoint.link s with
      | some l => .found (fromWinlinkPane s l ((windowById srv l.window).bind (·.active)))
      | none => targetFailure flags "can't find window: " endpoint.text
          { session := some s.id, window := (currentLink s).map (·.window) } := by
  have noDot : 46 ∉ endpoint.text := by cases endpoint <;> decide +kernel
  have prepared : preparePart (some endpoint.text) (hasExactPrefix (some endpoint.text))
      windowAliases = some endpoint.text := by cases endpoint <;> decide +kernel
  rw [resolve_window_trial wf mem sessionPart noDot prepared
    (trial := tryLink (useCurrentLink (sessionSeed s) s) s (endpoint.link s))]
  · cases endpoint.link s <;> rfl
  · intro current
    have noId : starts endpoint.text 64 = false := by cases endpoint <;> decide +kernel
    have noOffset : startsOffset endpoint.text = false := by cases endpoint <;> decide +kernel
    have noExact : hasExactPrefix (some endpoint.text) = false := by cases endpoint <;> decide +kernel
    have diffFirst : ascii "^" ≠ ascii "!" := by decide +kernel
    have diffLast : ascii "$" ≠ ascii "!" ∧ ascii "$" ≠ ascii "^" := by decide +kernel
    simp only [getWindowInSession, sessionSeed, setSession, Option.map_some, Option.bind_some,
      session_by_id wf mem, noId, noExact, noOffset, inexact, Bool.or_false,
      Bool.false_eq_true, Bool.not_false, Bool.true_and, ite_true, ite_false]
    cases endpoint <;> simp [WindowEndpoint.text, WindowEndpoint.link, diffFirst, diffLast.1, diffLast.2]

theorem paneAtIndex_from_base (baseBound : w.paneBaseIndex ≤ uintMax.toNat)
    (indexBound : j ≤ uintMax.toNat) (atOrAbove : w.paneBaseIndex ≤ j) :
    paneAtIndex w j = w.panes[j - w.paneBaseIndex]?.map (·.id) := by
  have hb : w.paneBaseIndex < uintMax.toNat + 1 := by omega
  have hm : j - w.paneBaseIndex < uintMax.toNat + 1 := by omega
  have eq : uintMax.toNat + 1 + j - w.paneBaseIndex =
      uintMax.toNat + 1 + (j - w.paneBaseIndex) := by omega
  simp [paneAtIndex, Nat.mod_eq_of_lt hb, eq, Nat.add_mod_left, Nat.mod_eq_of_lt hm]

theorem resolve_window_offset_destination (wf : WellFormed srv) (mem : s ∈ srv.sessions)
    (sessionPart : SessionNamePart s.name) (noDot : 46 ∉ raw)
    (prepared : preparePart (some raw) (hasExactPrefix (some raw)) windowAliases = some text)
    (noId : starts text 64 = false) (sign : startsOffset text = true)
    (parsed : offset text = some delta) (mode : flags.windowIndex = true)
    (inexact : (flags.exactWindow || hasExactPrefix (some raw)) = false)
    (current : currentLink s = some l)
    (range : 0 ≤ Int.ofNat l.index + delta ∧ Int.ofNat l.index + delta ≤ intMax) :
    resolve g srv ctx (some (s.name ++ 58 :: raw)) type flags = .found
      { fromWinlinkPane s l ((windowById srv l.window).bind (·.active)) with
        index := Int.ofNat l.index + delta } := by
  have h := resolve_window_trial (g := g) (ctx := ctx) (flags := flags) (type := type)
    wf mem sessionPart noDot prepared
    (trial := .ok { useCurrentLink (sessionSeed s) s with index := Int.ofNat l.index + delta })
  rw [h]
  · simp [windowOutcome, useCurrentLink, setLink, current, sessionSeed, setSession,
      useActivePane, fromWinlinkPane]
  · intro state
    change 0 ≤ (l.index : Int) + delta ∧ (l.index : Int) + delta ≤ intMax at range
    have low : ¬(l.index : Int) + delta < 0 := by omega
    have high : ¬intMax < (l.index : Int) + delta := by omega
    simp [getWindowInSession, sessionSeed, setSession, session_by_id wf mem, noId, sign, parsed,
      current, inexact, mode, low, high, pure, Except.pure]

theorem first_link_lowest {links : List Winlink} (sorted : links.Pairwise (fun a b : Winlink => a.index < b.index))
    (first : links.head? = some l) :
    l ∈ links ∧ ∀ other ∈ links, l.index ≤ other.index := by
  cases links with
  | nil => contradiction
  | cons a tail =>
    cases first
    refine ⟨List.mem_cons_self, ?_⟩
    intro other mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_refl _
    · exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 other mem)

theorem last_link_highest {links : List Winlink} (sorted : links.Pairwise (fun a b : Winlink => a.index < b.index))
    (last : links.getLast? = some l) :
    l ∈ links ∧ ∀ other ∈ links, other.index ≤ l.index := by
  refine ⟨List.mem_of_getLast? last, ?_⟩
  induction links with
  | nil => simp at last
  | cons a tail ih =>
    cases tail with
    | nil => simp_all
    | cons b rest =>
      have ht : (b :: rest).getLast? = some l := by simpa using last
      have pair := List.pairwise_cons.mp sorted
      intro other mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact Nat.le_of_lt (pair.1 l (List.mem_of_getLast? ht))
      · exact ih pair.2 ht other mem

end Tmuxspec.Find.Strong
