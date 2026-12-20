import Tmuxspec.Find.DispatchThm
import Tmuxspec.Find.LayoutBridge
import Tmuxspec.Find.Resolve

namespace Tmuxspec.Find.Strong

open Resolution

def positionText (word : PositionWord) (braced : Bool) : Bytes :=
  if braced then 123 :: (word.bytes ++ [125]) else word.bytes

theorem resolve_position_prepared {id : Nat} (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (lookup : current.window.bind (windowById srv) = some w)
    (index : flags.windowIndex = false) (bare : BareSpelling raw)
    (notSession : starts raw 36 = false) (notWindow : starts raw 64 = false)
    (prepared : preparePart (some raw) false paneAliases = some text)
    (notId : starts text 37 = false) (notLast : text ≠ ascii "!")
    (notDirection : (paneDirections.find? (fun (key, _) => ascii key == text)) = none)
    (notOffset : startsOffset text = false) (notIndex : strtonum text 0 intMax = none)
    (hit : position w text = some id) (dotted : Bool) :
    resolveTarget srv ctx (some (unqualifiedPaneTarget dotted raw)) .pane flags = .found { current with pane := some id } := by
  unfold resolveTarget
  rw [resolve_unqualified_pane_dispatch wf cur bare notSession notWindow prepared dotted]
  simp [index, given, getPane, getPaneInWindow, paneOutcome, notId, notLast, notDirection,
    notOffset, notIndex, lookup, hit, selectPane, accept, pure, Except.pure]

theorem resolve_position_lookup {id : Nat} (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (lookup : current.window.bind (windowById srv) = some w)
    (index : flags.windowIndex = false) (word : PositionWord) (braced : Bool)
    (hit : position w word.bytes = some id) (dotted : Bool) :
    resolveTarget srv ctx (some (unqualifiedPaneTarget dotted (positionText word braced))) .pane flags =
      .found { current with pane := some id } := by
  have syntaxFacts : BareSpelling (positionText word braced) ∧
      starts (positionText word braced) 36 = false ∧ starts (positionText word braced) 64 = false ∧
      preparePart (some (positionText word braced)) false paneAliases = some word.bytes := by
    cases word with
    | corner right bottom =>
      cases right <;> cases bottom <;> cases braced <;> unfold BareSpelling WholeTarget <;> decide +kernel
    | _ =>
      cases braced <;> unfold BareSpelling WholeTarget <;> decide +kernel
  have routeFacts : starts word.bytes 37 = false ∧ word.bytes ≠ ascii "!" ∧
      (paneDirections.find? (fun (key, _) => ascii key == word.bytes)) = none ∧
      startsOffset word.bytes = false ∧ strtonum word.bytes 0 intMax = none := by
    cases word with
    | corner right bottom => cases right <;> cases bottom <;> decide +kernel
    | _ => decide +kernel
  exact resolve_position_prepared wf cur lookup index syntaxFacts.1 syntaxFacts.2.1
    syntaxFacts.2.2.1 syntaxFacts.2.2.2 routeFacts.1 routeFacts.2.1 routeFacts.2.2.1
    routeFacts.2.2.2.1 routeFacts.2.2.2.2 hit dotted

theorem resolve_position {c : Cell} (layout : WF c) (bounds : PositionBounds c)
    (ids : c.paneIds.Nodup) (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (lookup : current.window.bind (windowById srv) = some (windowOf c f))
    (index : flags.windowIndex = false) (word : PositionWord) (braced dotted : Bool) :
    ∃ id, position (windowOf c f) word.bytes = some id ∧
      resolveTarget srv ctx (some (unqualifiedPaneTarget dotted (positionText word braced))) .pane flags =
        .found { current with pane := some id } := by
  obtain ⟨id, hit⟩ := position_some layout bounds ids f word
  exact ⟨id, hit, resolve_position_lookup wf cur lookup index word braced hit dotted⟩

theorem resolve_position_corner {c : Cell} (layout : WF c) (bounds : PositionBounds c)
    (ids : c.paneIds.Nodup) (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (lookup : current.window.bind (windowById srv) = some (windowOf c f))
    (index : flags.windowIndex = false) (right bottom braced dotted : Bool) :
    let word := PositionWord.corner right bottom
    ∃ q ∈ c.panes 0 0, q.2.has (word.point c) = true ∧
      (∀ r ∈ c.panes 0 0, r.2.has (word.point c) = true → r = q) ∧
      resolveTarget srv ctx (some (unqualifiedPaneTarget dotted (positionText word braced))) .pane flags =
        .found { current with pane := some q.1 } := by
  obtain ⟨q, mem, atPoint, unique, hit⟩ := position_corner layout bounds ids f right bottom
  exact ⟨q, mem, atPoint, unique, resolve_position_lookup wf cur lookup index _ braced hit dotted⟩

def directionKey : Direction → String
  | .up => "{up-of}"
  | .down => "{down-of}"
  | .left => "{left-of}"
  | .right => "{right-of}"

def directionText (d : Direction) : Bytes := ascii (directionKey d)

theorem resolve_neighbor_lookup {id : Nat} (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (lookup : current.window.bind (windowById srv) = some w)
    (index : flags.windowIndex = false) (d : Direction)
    (hit : w.active.bind (fun src => neighbor w src d) = some id) (dotted : Bool) :
    resolveTarget srv ctx (some (unqualifiedPaneTarget dotted (directionText d))) .pane flags =
      .found { current with pane := some id } := by
  have spelling : BareSpelling (directionText d) ∧
      starts (directionText d) 36 = false ∧ starts (directionText d) 64 = false ∧
      preparePart (some (directionText d)) false paneAliases = some (directionText d) ∧
      starts (directionText d) 37 = false ∧ directionText d ≠ ascii "!" := by
    cases d <;> unfold BareSpelling WholeTarget <;> decide +kernel
  have route : paneDirections.find? (fun (key, _) => ascii key == directionText d) =
      some (directionKey d, d) := by cases d <;> decide +kernel
  unfold resolveTarget
  rw [resolve_unqualified_pane_dispatch wf cur spelling.1 spelling.2.1 spelling.2.2.1
    spelling.2.2.2.1 dotted]
  simp [index, given, getPane, getPaneInWindow, paneOutcome, spelling.2.2.2.2.1,
    spelling.2.2.2.2.2, lookup, route, hit, selectPane, accept,
    pure, Except.pure]

theorem resolve_neighbor {c : Cell} (layout : WF c) (ids : c.paneIds.Nodup)
    (wf : WellFormed srv) (cur : selectCurrent srv ctx flags = some current)
    (lookup : current.window.bind (windowById srv) = some (windowOf c f))
    (index : flags.windowIndex = false) (d : Direction) (dotted : Bool)
    (source : Nat × Tmuxspec.Rect) (sourceMem : source ∈ c.panes 0 0)
    (active : (windowOf c f).active = some source.1)
    (span : rectStart (directionAxis d) source.2 ≠ 0 ∨
      rectEnd (directionAxis d) source.2 ≠ c.sz (directionAxis d)) :
    ∃ q ∈ c.panes 0 0, q.1 ≠ source.1 ∧ NeighborEdges c source.2 q.2 d ∧
      resolveTarget srv ctx (some (unqualifiedPaneTarget dotted (directionText d))) .pane flags =
        .found { current with pane := some q.1 } := by
  obtain ⟨id, hit⟩ := (neighbor_some layout ids f sourceMem d).mpr span
  obtain ⟨q, qm, eq, ne, edges⟩ := neighbor_adjacent layout ids f sourceMem d hit
  have actual : (windowOf c f).active.bind (fun src => neighbor (windowOf c f) src d) =
      some q.1 := by simp [active, eq, hit]
  exact ⟨q, qm, ne, edges, resolve_neighbor_lookup wf cur lookup index d actual dotted⟩


theorem starts_of_absent (h : b ∉ text) : starts text b = false := by
  cases text with
  | nil => rfl
  | cons k tail =>
    have ne : k ≠ b := fun eq => h (eq ▸ List.mem_cons_self)
    simp [starts, ne]

theorem position_word_head (word : PositionWord) :
    ∃ b rest, word.bytes = b :: rest ∧ 97 ≤ b.toNat := by
  cases word with
  | top => exact ⟨116, _, rfl, by decide⟩
  | bottom => exact ⟨98, _, rfl, by decide⟩
  | left => exact ⟨108, _, rfl, by decide⟩
  | right => exact ⟨114, _, rfl, by decide⟩
  | corner right bottom =>
    cases right <;> cases bottom
    · exact ⟨116, _, rfl, by decide⟩
    · exact ⟨98, _, rfl, by decide⟩
    · exact ⟨116, _, rfl, by decide⟩
    · exact ⟨98, _, rfl, by decide⟩

theorem strtonum_letter (letter : 65 ≤ b.toNat) :
    strtonum (b :: rest) lo hi = none := by
  have lower : (13 : UInt8) < b := by
    apply UInt8.lt_iff_toNat_lt.mpr
    simp
    omega
  have above : (57 : UInt8) < b := by
    apply UInt8.lt_iff_toNat_lt.mpr
    simp
    omega
  have ne (k : UInt8) (small : k.toNat < 65) : b ≠ k := by
    intro he
    rw [he] at letter
    omega
  have whitespace : (b == 32 || (b >= 9 && b <= 13)) = false := by
    simp [ne 32 (by decide), UInt8.not_le.mpr lower]
  have sign : starts (b :: rest) 45 = false ∧ starts (b :: rest) 43 = false := by
    simp [starts, ne 45 (by decide), ne 43 (by decide)]
  simp [strtonum, whitespace, sign.1, sign.2, decimal, above]

theorem resolve_position_casefold {c : Cell} (layout : WF c) (bounds : PositionBounds c)
    (ids : c.paneIds.Nodup) (wf : WellFormed srv)
    (cur : selectCurrent srv ctx flags = some current)
    (lookup : current.window.bind (windowById srv) = some (windowOf c f))
    (index : flags.windowIndex = false) (word : PositionWord)
    (fold : raw.map Geometry.asciiLower = word.bytes) (dotted : Bool) :
    ∃ id, position (windowOf c f) word.bytes = some id ∧
      resolveTarget srv ctx (some (unqualifiedPaneTarget dotted raw)) .pane flags = .found { current with pane := some id } := by
  have allAbsent (b : UInt8) (hb : b ∈ ([33, 36, 37, 46, 58, 61, 64, 123, 126] : Bytes)) :
      b ∉ raw := by
    have fixed : ∀ k ∈ ([33, 36, 37, 46, 58, 61, 64, 123, 126] : Bytes),
        Geometry.asciiLower k = k := by decide +kernel
    have forbidden : ∀ k ∈ ([33, 36, 37, 46, 58, 61, 64, 123, 126] : Bytes),
        k ∉ word.bytes := by
      cases word with
      | corner right bottom => cases right <;> cases bottom <;> decide +kernel
      | _ => decide +kernel
    intro found
    apply forbidden b hb
    rw [← fold, ← fixed b hb]
    exact List.mem_map_of_mem found
  have lacksBrace : 123 ∉ raw := allAbsent _ (by decide)
  have available : ∃ b rest, raw = b :: rest ∧ 65 ≤ b.toNat := by
    obtain ⟨b, tail, hw, grade⟩ := position_word_head word
    cases raw with
    | nil => simp [hw] at fold
    | cons first rest =>
      have hd : Geometry.asciiLower first = b := by
        rw [hw, List.map_cons] at fold
        exact (List.cons.inj fold).1
      refine ⟨first, rest, rfl, ?_⟩
      by_cases valid : (65 : UInt8) ≤ first
      · exact valid
      · have he : Geometry.asciiLower first = first := by simp [Geometry.asciiLower, valid]
        rw [he] at hd
        rw [hd]
        omega
  have nonempty : raw ≠ [] := by obtain ⟨_, _, rfl, _⟩ := available; simp
  have noWhole : ¬ WholeTarget raw := by
    intro whole
    have guarded : ∀ t ∈ [ascii "@", ascii "{active}", ascii "{current}", ascii "=",
        ascii "{mouse}", ascii "~", ascii "{marked}"],
        (61 : UInt8) ∈ t ∨ (64 : UInt8) ∈ t ∨ (123 : UInt8) ∈ t ∨ (126 : UInt8) ∈ t := by
      decide +kernel
    rcases guarded raw whole with h | h | h | h <;> exact allAbsent _ (by decide) h
  have notAlias : ∀ item ∈ paneAliases, (123 : UInt8) ∈ ascii item.1 := by decide +kernel
  have notDirection : ∀ item ∈ paneDirections, (123 : UInt8) ∈ ascii item.1 := by decide +kernel
  have fa : (paneAliases.find? (fun (key, _) => ascii key == raw)) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨key, value⟩ hm
    have distinct : ascii key ≠ raw := fun eq => lacksBrace (eq ▸ notAlias _ hm)
    simp [distinct]
  have fd : (paneDirections.find? (fun (key, _) => ascii key == raw)) = none := by
    apply List.find?_eq_none.mpr
    rintro ⟨key, value⟩ hm
    have distinct : ascii key ≠ raw := fun eq => lacksBrace (eq ▸ notDirection _ hm)
    simp [distinct]
  have prep := prepare_plain nonempty (by simp [applyAliases, fa] : applyAliases paneAliases raw = raw)
  have bang : (33 : UInt8) ∈ ascii "!" := by decide +kernel
  have last : raw ≠ ascii "!" := fun eq => allAbsent 33 (by decide) (eq ▸ bang)
  have offset : startsOffset raw = false := by
    obtain ⟨first, rest, rfl, letter⟩ := available
    have noSign (b : UInt8) (small : b.toNat < 65) : first ≠ b := by
      intro eq
      rw [eq] at letter
      omega
    simp [startsOffset, starts, noSign 43 (by decide), noSign 45 (by decide)]
  have numeric : strtonum raw 0 intMax = none := by
    obtain ⟨b, tail, rfl, letter⟩ := available
    exact strtonum_letter letter
  have canonical : word.bytes.map Geometry.asciiLower = word.bytes := by
    cases word with
    | corner right bottom => cases right <;> cases bottom <;> decide +kernel
    | _ => decide +kernel
  obtain ⟨id, hit⟩ := position_some layout bounds ids f word
  have hitRaw : position (windowOf c f) raw = some id := by
    simpa only [position, canonical, fold] using hit
  exact ⟨id, hit, resolve_position_prepared wf cur lookup index
    ⟨nonempty, allAbsent 58 (by decide), allAbsent 46 (by decide), noWhole⟩
    (starts_of_absent (allAbsent 36 (by decide))) (starts_of_absent (allAbsent 64 (by decide)))
    prep (starts_of_absent (allAbsent 37 (by decide))) last fd offset numeric hitRaw dotted⟩

end Tmuxspec.Find.Strong
