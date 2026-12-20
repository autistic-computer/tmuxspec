import Tmuxspec.Layout.JsonReadThm
import Tmuxspec.Layout.FloatingPrintThm

namespace Tmuxspec.LayoutV2

open LayoutJson

private theorem intField_bounds {fields : Fields} {key name : String} {lo hi n : Int}
    (read : intField fields key name lo hi = .ok n) : lo ≤ n ∧ n ≤ hi := by
  unfold intField at read
  obtain ⟨value, _, result⟩ := except_bind_result read
  split at result
  · rename_i bounded
    have eq : value = n := Except.ok.inj result
    subst n
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using bounded
  · contradiction

private theorem geometry_fits {fields : Fields} {g : Geometry}
    (read : geometry fields = .ok g) : g.Fits := by
  unfold geometry at read
  obtain ⟨w, width, rest⟩ := except_bind_result read
  obtain ⟨h, height, rest⟩ := except_bind_result rest
  obtain ⟨x, horizontal, rest⟩ := except_bind_result rest
  obtain ⟨y, vertical, result⟩ := except_bind_result rest
  have eq : (⟨x, y, w.toNat, h.toNat⟩ : Geometry) = g := Except.ok.inj result
  subst g
  have hw := intField_bounds width
  have hh := intField_bounds height
  have hx := intField_bounds horizontal
  have hy := intField_bounds vertical
  change 1 ≤ w.toNat ∧ w.toNat ≤ 10000 ∧ 1 ≤ h.toNat ∧ h.toNat ≤ 10000 ∧
    -10000 ≤ x ∧ x ≤ 10000 ∧ -10000 ≤ y ∧ y ≤ 10000
  omega

private theorem optionalNat_bound {fields : Fields} {key name : String} {hi : Int} {n : Nat}
    (read : optionalNat fields key name hi = .ok (some n)) : (n : Int) ≤ hi := by
  unfold optionalNat at read
  split at read
  · cases parsed : intField fields key name 0 hi with
    | error err => simp [parsed, Except.map] at read
    | ok value =>
      have eq : value.toNat = n := by simpa [parsed, Except.map, Function.comp_def] using read
      obtain ⟨nonneg, bounded⟩ := intField_bounds parsed
      omega
  · simp at read

private theorem readLeaf_bounds {fields : Fields} {leaf : Leaf} (read : readLeaf fields = .ok leaf) :
    leaf.index ≤ 2147483647 ∧ ∀ rank, leaf.last = some rank → rank ≤ 2147483647 := by
  unfold readLeaf at read
  split at read
  · contradiction
  · obtain ⟨index, readIndex, rest⟩ := except_bind_result read
    have finish (active : Option Bool) (finished : (do
        let last ← if active.isSome then Except.ok none else optionalNat fields "l" "last" 2147483647
        let floating ← optionalNat fields "z" "floating zindex" 2147483646
        pure (⟨index.toNat, active, last, floating⟩ : Leaf)) = .ok leaf) :
        leaf.index ≤ 2147483647 ∧ ∀ rank, leaf.last = some rank → rank ≤ 2147483647 := by
      have resultBounds (last : Option Nat)
          (done : (do
            let floating ← optionalNat fields "z" "floating zindex" 2147483646
            pure (⟨index.toNat, active, last, floating⟩ : Leaf)) = .ok leaf)
          (bound : ∀ rank, last = some rank → rank ≤ 2147483647) :
          leaf.index ≤ 2147483647 ∧ ∀ rank, leaf.last = some rank → rank ≤ 2147483647 := by
        obtain ⟨floating, _, result⟩ := except_bind_result done
        have eq : (⟨index.toNat, active, last, floating⟩ : Leaf) = leaf := Except.ok.inj result
        subst leaf
        refine ⟨?_, bound⟩
        change index.toNat ≤ 2147483647
        have bounded := intField_bounds readIndex
        omega
      split at finished
      · obtain ⟨last, readLast, done⟩ := except_bind_result finished
        have eq : none = last := Except.ok.inj readLast
        subst last
        exact resultBounds none done (by simp)
      · obtain ⟨last, readLast, done⟩ := except_bind_result finished
        apply resultBounds last done
        intro rank eq
        subst last
        have bounded := optionalNat_bound readLast
        omega
    split at rest
    · obtain ⟨active, _, finished⟩ := except_bind_result rest
      exact finish active finished
    · exact finish none rest

private theorem readLeaf_snapshot_bounds {fields : Fields} {pane : Pane}
    (read : readLeaf fields = .ok pane.asRead) : pane.index ≤ 2147483647 ∧ pane.mark.Fits := by
  obtain ⟨index, last⟩ := readLeaf_bounds read
  cases mark : pane.mark with
  | active | unmarked =>
    exact ⟨by simpa [Pane.asRead, mark] using index, by simp [PaneMark.Fits]⟩
  | last rank =>
    refine ⟨by simpa [Pane.asRead, mark] using index, ?_⟩
    simpa only [mark, PaneMark.Fits] using last rank (by simp [Pane.asRead, mark])

private theorem mapped_snapshot_fits {budget : Nat} {values : List Value} {children : List Snapshot}
    (sound : ∀ {value : Value} {s : Snapshot}, readCell budget value = .ok s.asRead → s.Fits budget)
    (read : values.mapM (readCell budget) = .ok (Snapshot.asReadList children)) :
    values.length = children.length ∧ ∀ s ∈ children, s.Fits budget := by
  induction values generalizing children with
  | nil =>
    cases children <;> simp_all [pure, Except.pure, Snapshot.asReadList]
  | cons value rest ih =>
    rw [List.mapM_cons] at read
    obtain ⟨first, head, read⟩ := except_bind_result read
    obtain ⟨tail, next, result⟩ := except_bind_result read
    have joined : first :: tail = Snapshot.asReadList children := Except.ok.inj result
    cases children with
    | nil => simp [Snapshot.asReadList] at joined
    | cons child children =>
      change first :: tail = child.asRead :: Snapshot.asReadList children at joined
      injection joined with firstEq tailEq
      subst first
      subst tail
      obtain ⟨len, all⟩ := ih next
      simp only [List.length_cons, len, eq_self, List.mem_cons, true_and]
      intro s mem
      rcases mem with rfl | mem
      · exact sound head
      · exact all s mem

private theorem readCell_snapshot_fits {budget : Nat} {value : Value} {s : Snapshot}
    (read : readCell budget value = .ok s.asRead) : s.Fits budget := by
  induction budget generalizing value s with
  | zero => cases value <;> simp [readCell] at read
  | succ budget ih =>
    cases value <;> try simp [readCell] at read
    case object fields =>
      obtain ⟨kind, _, rest⟩ := except_bind_result read
      obtain ⟨rect, readGeometry, rest⟩ := except_bind_result rest
      cases kind with
      | none =>
        obtain ⟨leaf, leafRead, result⟩ := except_bind_result rest
        have same : ParsedCell.pane rect leaf = s.asRead := Except.ok.inj result
        cases s with
        | pane r pane =>
          change ParsedCell.pane rect leaf = .pane (Rect.asRead r) pane.asRead at same
          injection same with geometryEq leafEq
          subst rect
          subst leaf
          obtain ⟨index, mark⟩ := readLeaf_snapshot_bounds leafRead
          exact .pane (geometry_fits readGeometry) index mark
        | node => contradiction
      | some axis =>
        obtain ⟨children, _, rest⟩ := except_bind_result rest
        split at rest
        · contradiction
        · rename_i wide
          change (children.mapM (readCell budget)).map (ParsedCell.node axis rect) = .ok s.asRead at rest
          cases parsed : children.mapM (readCell budget) with
          | error err => simp [parsed, Except.map] at rest
          | ok trees =>
            have same : ParsedCell.node axis rect trees = s.asRead := by
              simpa [parsed, Except.map] using rest
            cases s with
            | pane => contradiction
            | node dir r kids =>
              change ParsedCell.node axis rect trees = .node dir (Rect.asRead r)
                (Snapshot.asReadList kids) at same
              injection same with dirEq geometryEq childrenEq
              subst rect
              subst trees
              obtain ⟨len, all⟩ := mapped_snapshot_fits (fun h => ih h) parsed
              exact .node (geometry_fits readGeometry) (by omega) all

private theorem checked_snapshot_ranks {s : Snapshot}
    (accepted : validateLeaves s.asRead = .ok s.asRead) : s.ValidRanks := by
  unfold validateLeaves at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  rename_i active
  split at accepted
  · contradiction
  rename_i nonempty
  split at accepted
  · contradiction
  rename_i indices
  split at accepted
  · contradiction
  split at accepted
  · contradiction
  rename_i last
  have present : s.asRead.leaves ≠ [] := by
    intro empty
    simp [empty] at nonempty
  exact ⟨Nat.le_of_not_gt active, present, by simpa using indices,
    by simpa using last⟩

theorem read_render_iff (s : Snapshot) :
    read (bytes (String.ofList ("{\"V\":2,\"L\":".toList ++ s.render ++ ['}']))) = .ok s.asRead ↔
      s.Fits 199 ∧ s.ValidRanks := by
  constructor
  · intro readBack
    unfold read at readBack
    obtain ⟨_, _, interpreted⟩ := except_bind_result readBack
    obtain ⟨checks, _, cellRead⟩ := interpret_checked interpreted
    exact ⟨readCell_snapshot_fits cellRead, checked_snapshot_ranks checks⟩
  · rintro ⟨fits, ranks⟩
    simp only [read, print_bytes_no_leading_space, decode_print fits.decode, bind, Except.bind,
      interpret_own_value fits ranks]

theorem read_print_iff {l : Layout} {f : Focus} {base : Nat} {s : Snapshot} {output : String}
    (snapshot : prepare l f base = some s) (printed : printV2 l f base = some output) :
    read (bytes output) = .ok s.asRead ↔ s.Fits 199 ∧ s.ValidRanks := by
  have rendered : output = String.ofList ("{\"V\":2,\"L\":".toList ++ s.render ++ ['}']) := by
    simpa [printV2, printChars, snapshot] using printed.symm
  rw [rendered, read_render_iff]

private def rankedPaneTail (p : Pane) (rank : Nat) : List PrintedField :=
  markTexts p.mark ++ [numberText "i" p.index, numberText "z" rank, idText p.id]

theorem readLeaf_printed_rank (g : Geometry) (p : Pane) (rank : Nat)
    (index : p.index ≤ 2147483647) (markFits : p.mark.Fits) (rankFits : rank ≤ 2147483646) :
    readLeaf (cellFields "p" g ++ (rankedPaneTail p rank).map PrintedField.entry) =
      .ok { p.asRead with zindex := some rank } := by
  have ip : (p.index : Int) ≤ 2147483647 := by omega
  have iz : (rank : Int) ≤ 2147483646 := by omega
  cases mark : p.mark with
  | last n =>
    have il : (n : Int) ≤ 2147483647 := by
      simp [mark, PaneMark.Fits] at markFits
      omega
    simp (disch := decide) [readLeaf, rankedPaneTail, markTexts, numberText, idText,
      stringText, PrintedField.entry, cellFields, typed, intField, number, optionalNat,
      Pane.asRead, mark, ip, iz, il, bind, Except.bind, pure, Except.pure, Except.map]
  | active | unmarked =>
    simp (disch := decide) [readLeaf, rankedPaneTail, markTexts, numberText, idText,
      stringText, PrintedField.entry, cellFields, typed, intField, number, optionalNat,
      Pane.asRead, mark, ip, iz, bind, Except.bind, pure, Except.pure, Except.map]

theorem read_floatLeafChars (f : Focus) (base id index rank : Nat) (r : Rect)
    (geom : (Rect.asRead r).Fits) (idx : base + index ≤ 2147483647)
    (mark : (paneMark f id).Fits) (rankFits : rank ≤ 2147483646) :
    let p : Pane := ⟨id, base + index, paneMark f id⟩
    read (bytes (String.ofList ("{\"V\":2,\"L\":".toList ++
      Floating.Tree.floatLeafChars f base id index rank r ++ ['}']))) =
      .ok (.pane (Rect.asRead r) { p.asRead with zindex := some rank }) := by
  let p : Pane := ⟨id, base + index, paneMark f id⟩
  dsimp only
  let texts := headerTexts 'p' r ++ rankedPaneTail p rank
  have names : (texts.map PrintedField.key).Nodup := by
    cases hm : p.mark <;>
      simp only [texts, headerTexts, rankedPaneTail, markTexts, hm, stringText, numberText,
        idText, List.cons_append, List.nil_append, List.map_cons, List.map_nil] <;> decide
  have valid : ∀ t ∈ texts, t.Valid 198 := by
    intro t mem
    rcases List.mem_append.mp mem with hg | hp
    · exact headerTexts_valid _ _ _ (quoted_of_test (by decide))
        ⟨Nat.le_trans geom.2.1 (by decide), Nat.le_trans geom.2.2.2.1 (by decide)⟩ t hg
    · by_cases hz : t = numberText "z" rank
      · subst t
        exact numberText_valid _ _ _ (quoted_of_test (by decide)) (by omega) (by omega)
      · apply paneTail_valid _ p (Nat.le_trans idx (by decide))
        · have fits : p.mark.Fits := mark
          cases hm : p.mark with
          | active | unmarked => trivial
          | last n =>
            rw [hm, PaneMark.Fits] at fits
            exact Nat.le_trans fits (by decide)
        · simp only [rankedPaneTail, paneTail, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at hp ⊢
          rcases hp with h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact (hz h).elim
          · exact Or.inr (Or.inr h)
  obtain ⟨atoms, emits, source⟩ := spell_fields 198 texts names valid
  have raw : atomBytes (.punct .openObj :: atoms) =
      charsBytes (Floating.Tree.floatLeafChars f base id index rank r) := by
    change 123 :: atomBytes atoms = _
    rw [source]
    change 123 :: printedFields (headerTexts 'p' r ++ rankedPaneTail p rank) = _
    rw [headerTexts_bytes 'p' r _ (by cases hm : p.mark <;> simp [rankedPaneTail, markTexts, hm])]
    cases hm : paneMark f id <;>
      simp only [p, rankedPaneTail, markTexts, hm, Floating.Tree.floatLeafChars, printedFields,
        PrintedField.prefix, numberText, stringText, idText, renderMark, charsBytes_append,
        charsBytes_toList, integerBytes_nat, digitsBytes, List.append_assoc, List.cons_append,
        List.nil_append] <;> rfl
  have decoded := decode_layout_envelope (.object emits) raw
  let fields := cellFields "p" (Rect.asRead r) ++ (rankedPaneTail p rank).map PrintedField.entry
  rw [show texts.map PrintedField.entry = fields by simp [texts, fields, headerTexts_entries]] at decoded
  have geomRead : geometry fields = .ok (Rect.asRead r) := geometry_own_fields _ _ _ geom
  have kind : cellKind fields = .ok none := by rfl
  have leaf := readLeaf_printed_rank (Rect.asRead r) p rank idx mark rankFits
  let wire := bytes (String.ofList ("{\"V\":2,\"L\":".toList ++
    Floating.Tree.floatLeafChars f base id index rank r ++ ['}']))
  have noSpace : wire.dropWhile cSpace = wire := by
    simp only [wire, bytes_ofList, charsBytes_append, charsBytes_toList]
    rfl
  change read wire = _
  rw [read, noSpace, show readValue wire = _ from decoded]
  let parsedPane := ParsedCell.pane (Rect.asRead r) { p.asRead with zindex := some rank }
  have parsed : readCell 199 (.object fields) = .ok parsedPane := by
    rw [readCell]
    simp only [kind, geomRead, show readLeaf fields = _ from leaf, bind, Except.bind,
      pure, Except.pure, parsedPane]
  have checked : validateLeaves parsedPane = .ok parsedPane := by
    cases hm : p.mark <;>
      simp only [parsedPane, validateLeaves, ParsedCell.leaves, Pane.asRead, hm] <;> rfl
  let envelope : Fields := [(bytes "V", .num 2), (bytes "L", .object fields)]
  have version : number envelope "V" = .ok 2 := rfl
  change interpret (.object envelope) = .ok parsedPane
  simp only [interpret, version, bind, Except.bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  change (readCell 199 (.object fields)).bind validateLeaves = .ok parsedPane
  rw [parsed]
  exact checked

theorem read_printV2_float_pane (f : Focus) (ids zOrder : List Nat) (base id index rank : Nat)
    (r : Rect) (position : ids.idxOf? id = some index)
    (ordered : (zOrder.filter (Floating.Tree.pane id r true).isFloat).idxOf? id = some rank)
    (geom : (Rect.asRead r).Fits) (idx : base + index ≤ 2147483647)
    (mark : (paneMark f id).Fits) (rankFits : rank ≤ 2147483646) :
    let p : Pane := ⟨id, base + index, paneMark f id⟩
    ((Floating.Tree.pane id r true).printV2 ids zOrder f base).map (fun wire => read (bytes wire)) =
      some (.ok (.pane (Rect.asRead r) { p.asRead with zindex := some rank })) := by
  let wire := String.ofList ("{\"V\":2,\"L\":".toList ++
    Floating.Tree.floatLeafChars f base id index rank r ++ ['}'])
  have rendered : (Floating.Tree.pane id r true).render ids
      (zOrder.filter (Floating.Tree.pane id r true).isFloat) f base =
      some (Floating.Tree.floatLeafChars f base id index rank r) := by
    simp only [Floating.Tree.render, position, ordered, ↓reduceIte, Option.map_some, bind,
      Option.bind, Floating.Tree.floatLeafChars, List.append_assoc]
    rfl
  have printed : (Floating.Tree.pane id r true).printV2 ids zOrder f base = some wire := by
    rw [Floating.Tree.printV2, rendered, Option.map_some]
    rfl
  rw [printed, Option.map_some]
  exact congrArg some (read_floatLeafChars f base id index rank r geom idx mark rankFits)

theorem prepareSelection_ok_iff {panes windowId : Nat} {root : ParsedCell} {prepared : Cell}
    (geometry : WF root.toCell) :
    prepareSelection panes root windowId = .ok prepared ↔
      0 < panes ∧ panes ≤ LayoutV1.paneCount root.toCell ∧
        root.leaves.any (·.zindex.isSome) = false ∧
        ∃ trimmed, LayoutV1.trim (LayoutV1.paneCount root.toCell - panes) root.toCell = some trimmed ∧
          prepared = trimmed := by
  by_cases count : 0 < panes ∧ panes ≤ LayoutV1.paneCount root.toCell
  · have nonzero := Nat.ne_of_gt count.1
    have within := Nat.not_lt.mpr count.2
    simp only [prepareSelection, nonzero, within, ite_false, count.1, count.2, true_and]
    cases floating : root.leaves.any (·.zindex.isSome)
    · cases cut : LayoutV1.trim (LayoutV1.paneCount root.toCell - panes) root.toCell with
      | none => simp
      | some trimmed =>
        have wf := LayoutV1.trim_wf geometry cut
        simp [LayoutV1.repair_wf wf, (wfb_iff _).mpr wf, eq_comm]
    · simp
  · by_cases empty : panes = 0
    · subst panes
      simp [prepareSelection]
    · have short : LayoutV1.paneCount root.toCell < panes := by omega
      simp [prepareSelection, empty, short, Nat.not_le.mpr short]

theorem accepted_read_applies_iff {input : Bytes} {root : ParsedCell}
    (accepted : read input = .ok root) (geometry : WF root.toCell)
    (l : Layout) (f : Focus) (windowId : Nat) :
    (∃ after, selectLayoutV2Bytes l f input windowId = .ok after) ↔
      let panes := l.paneIds.length
      0 < panes ∧ panes ≤ LayoutV1.paneCount root.toCell ∧
        root.leaves.any (·.zindex.isSome) = false ∧
        LayoutV1.RemovalsPossible (LayoutV1.paneCount root.toCell - panes) root.toCell.shape := by
  simp only [selectLayoutV2Bytes, accepted, Except.mapError, bind, Except.bind]
  constructor
  · rintro ⟨⟨after, focus⟩, applied⟩
    obtain ⟨prepared, preparedOk, _⟩ := apply_focus_exact applied
    obtain ⟨positive, within, noFloats, trimmed, cut, _⟩ :=
      (prepareSelection_ok_iff geometry).mp preparedOk
    exact ⟨positive, within, noFloats, LayoutV1.trim_succeeds_iff.mp ⟨trimmed, cut⟩⟩
  · rintro ⟨positive, within, noFloats, removable⟩
    obtain ⟨trimmed, cut⟩ := LayoutV1.trim_succeeds_iff.mpr removable
    have prepared : prepareSelection l.paneIds.length root windowId = .ok trimmed :=
      (prepareSelection_ok_iff geometry).mpr ⟨positive, within, noFloats, trimmed, cut, rfl⟩
    simp only [apply, prepared, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl⟩

end Tmuxspec.LayoutV2
