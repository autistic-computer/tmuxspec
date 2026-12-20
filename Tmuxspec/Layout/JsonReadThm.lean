import Tmuxspec.Layout.JsonReadCases
import Tmuxspec.Layout.JsonFocusThm
import Tmuxspec.Layout.JsonRunThm
import Tmuxspec.Layout.JsonTrimThm
import Tmuxspec.Layout.JsonRefitThm
import Tmuxspec.Layout.JsonDecodeTree

namespace Tmuxspec.LayoutV2

open LayoutJson LayoutV1 LayoutIds

theorem length_paneIds (c : Cell) : c.paneIds.length = paneCount c := by
  induction c using Cell.induct with
  | hp => rfl
  | hn d sx sy cs ih =>
    simp only [ids_node, paneCount]
    induction cs with
    | nil => rfl
    | cons c cs ht =>
      simp [paneCountList, ih c (by simp), ht (fun q hq => ih q (by simp [hq]))]

theorem prepare_facts {panes windowId : Nat} {root : ParsedCell} {prepared : Cell}
    (h : prepareSelection panes root windowId = .ok prepared) :
    WF prepared ∧ prepared.paneIds.length = panes := by
  unfold prepareSelection at h
  dsimp only at h
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i enough
  split at h
  · contradiction
  split at h
  · contradiction
  rename_i trimmed ht
  split at h
  · rename_i check
    simp only [Except.ok.injEq] at h
    subst prepared
    refine ⟨(wfb_iff _).mp check, ?_⟩
    rw [length_paneIds, count_repairRoot]
    have count := count_trim _ _ ht
    omega
  · contradiction

theorem boundPanes_perm {indices panes : List Nat} (len : indices.length = panes.length) :
    ((sortRanks (fun a b => a.1 ≤ b.1) (bindPanes indices panes)).map (·.2)).Perm panes := by
  unfold bindPanes
  let positions := (sortRanks (fun a b => a.1 ≤ b.1) indices.zipIdx).map Prod.snd
  change ((sortRanks (fun a b => a.1 ≤ b.1) (positions.zip panes)).map Prod.snd).Perm panes
  have hp : positions.length = panes.length := by
    have hp := (sortRanks_perm (fun (a b : Nat × Nat) => a.1 ≤ b.1) indices.zipIdx).length_eq
    simpa [positions, len] using hp
  have perm : (sortRanks (fun a b => a.1 ≤ b.1) (positions.zip panes)).Perm (positions.zip panes) :=
    sortRanks_perm _ _
  simpa only [List.map_snd_zip (Nat.le_of_eq hp.symm)] using perm.map Prod.snd

theorem assign_facts {root : Cell} {indices panes : List Nat}
    (wf : WF root) (len : indices.length = panes.length) (count : paneCount root = panes.length) :
    WF (assign root (bindPanes indices panes)) ∧
      (assign root (bindPanes indices panes)).paneIds.Perm panes := by
  let assigned := (sortRanks (fun a b => a.1 ≤ b.1) (bindPanes indices panes)).map Prod.snd
  change WF (root.assignIds assigned).1 ∧ (root.assignIds assigned).1.paneIds.Perm panes
  have perm : assigned.Perm panes := boundPanes_perm len
  have hl := perm.length_eq
  obtain ⟨ids, rest⟩ := assignIds_append root assigned (by omega)
  have nil : (root.assignIds assigned).2 = [] := List.length_eq_zero_iff.mp (by omega)
  have he : (root.assignIds assigned).1.paneIds = assigned := by simpa [nil] using ids
  refine ⟨wf_assignIds wf _, ?_⟩
  rwa [he]

theorem apply_facts {l l' : Layout} {f f' : Focus} {p : ParsedCell} {windowId : Nat}
    (h : apply l f p windowId = .ok (l', f')) :
    WF l'.root ∧ l'.paneIds = l.paneIds ∧ l'.root.paneIds.Perm l.paneIds ∧
      (f.active ∈ l.paneIds → f'.LiveIn l'.root.paneIds) := by
  cases prep : prepareSelection l.paneIds.length p windowId with
  | error e => simp [apply, prep, Functor.map, Except.map] at h
  | ok root =>
    simp only [apply, prep, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨wf, count⟩ := prepare_facts prep
    obtain ⟨wf', ids⟩ := assign_facts wf count (by simpa [length_paneIds] using count)
    refine ⟨wf', ?_, ids, ?_⟩
    · generalize assign root (bindPanes root.paneIds l.paneIds) = chosen
      split
      · rename_i eq
        cases order : l.paneOrder with
        | none => simpa [Layout.paneIds, order, Cell.paneIds] using eq
        | some ps => simp [Layout.paneIds, order]
      · simp [Layout.paneIds]
    · intro active
      apply Focus.LiveIn.subset (applyFocus_live active ?_) (fun _ h => ids.mem_iff.mpr h)
      exact ((boundRecords_ids _ _ _).trans (bindPanes_ids _ _)).subset

theorem selectLayoutV2_wf_focus {l l' : Layout} {f f' : Focus} {input : String} {windowId : Nat}
    (h : selectLayoutV2 l f input windowId = .ok (l', f')) :
    WF l'.root ∧ l'.paneIds = l.paneIds ∧ l'.root.paneIds.Perm l.paneIds ∧
      (f.active ∈ l.paneIds → f'.LiveIn l'.root.paneIds) := by
  cases hr : read (bytes input) with
  | error e => simp [selectLayoutV2, selectLayoutV2Bytes, hr, Except.mapError, bind, Except.bind] at h
  | ok root =>
    exact apply_facts (by simpa [selectLayoutV2, selectLayoutV2Bytes, hr, Except.mapError, bind, Except.bind] using h)

theorem selectLayoutV2_wf {l l' : Layout} {f f' : Focus} {input : String} {windowId : Nat}
    (h : selectLayoutV2 l f input windowId = .ok (l', f')) :
    WF l'.root ∧ l'.paneIds = l.paneIds ∧ l'.root.paneIds.Perm l.paneIds := by
  obtain ⟨wf, listed, ids, _⟩ := selectLayoutV2_wf_focus h
  exact ⟨wf, listed, ids⟩

theorem selectLayoutV2_focus_live {l l' : Layout} {f f' : Focus} {input : String}
    {windowId : Nat} (h : selectLayoutV2 l f input windowId = .ok (l', f'))
    (active : f.active ∈ l.paneIds) : f'.LiveIn l'.root.paneIds :=
  (selectLayoutV2_wf_focus h).2.2.2 active

theorem selectLayoutV2_last_nodup {l l' : Layout} {f f' : Focus} {input : String} {windowId : Nat}
    (unique : l.paneIds.Nodup)
    (h : selectLayoutV2 l f input windowId = .ok (l', f')) : f'.last.Nodup := by
  cases hr : LayoutV2.read (LayoutJson.bytes input) with
  | error e => simp [selectLayoutV2, selectLayoutV2Bytes, hr, Except.mapError, bind, Except.bind] at h
  | ok root =>
    have applied : LayoutV2.apply l f root windowId = .ok (l', f') := by
      simpa [selectLayoutV2, selectLayoutV2Bytes, hr, Except.mapError, bind, Except.bind] using h
    cases hp : LayoutV2.prepareSelection l.paneIds.length root windowId with
    | error e => simp [LayoutV2.apply, hp, bind, Except.bind] at applied
    | ok prepared =>
      simp only [LayoutV2.apply, hp, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at applied
      obtain ⟨_, rfl⟩ := applied
      exact LayoutV2.applyFocus_last_nodup
        (List.Nodup.sublist ((LayoutV2.boundRecords_ids _ _ _).trans (LayoutV2.bindPanes_ids _ _)) unique)

theorem apply_history_iff {l l' : Layout} {f f' : Focus} {p : ParsedCell} {windowId : Nat}
    (h : apply l f p windowId = .ok (l', f')) (unique : l.paneIds.Nodup) :
    f'.HistoryOk ↔ ∃ prepared, prepareSelection l.paneIds.length p windowId = .ok prepared ∧
      let records := boundRecords p.leaves prepared.paneIds (bindPanes prepared.paneIds l.paneIds)
      ∀ entry ∈ records, entry.2 = markedActive f.active records → entry.1.last = none := by
  cases prep : prepareSelection l.paneIds.length p windowId with
  | error e => simp [apply, prep, bind, Except.bind] at h
  | ok prepared =>
    simp only [apply, prep, bind, Except.bind, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    let records := boundRecords p.leaves prepared.paneIds (bindPanes prepared.paneIds l.paneIds)
    have recordsUnique : (records.map Prod.snd).Nodup :=
      List.Nodup.sublist ((boundRecords_ids _ _ _).trans (bindPanes_ids _ _)) unique
    rw [applyFocus_history_iff recordsUnique]
    constructor
    · intro clear
      exact ⟨prepared, rfl, clear⟩
    · rintro ⟨chosen, eq, clear⟩
      cases eq
      exact clear

theorem selectLayoutV2_focus_ok_iff {l l' : Layout} {f f' : Focus} {input : String}
    {windowId : Nat} (h : selectLayoutV2 l f input windowId = .ok (l', f'))
    (unique : l.paneIds.Nodup) :
    f'.HistoryOk ↔ ∃ p prepared, read (bytes input) = .ok p ∧
      prepareSelection l.paneIds.length p windowId = .ok prepared ∧
      let records := boundRecords p.leaves prepared.paneIds (bindPanes prepared.paneIds l.paneIds)
      ∀ entry ∈ records, entry.2 = markedActive f.active records → entry.1.last = none := by
  cases parsed : read (bytes input) with
  | error e => simp [selectLayoutV2, selectLayoutV2Bytes, parsed, Except.mapError, bind, Except.bind] at h
  | ok p =>
    have applied : apply l f p windowId = .ok (l', f') := by
      simpa [selectLayoutV2, selectLayoutV2Bytes, parsed, Except.mapError, bind, Except.bind] using h
    constructor
    · intro valid
      obtain ⟨prepared, prep, clear⟩ := (apply_history_iff applied unique).mp valid
      exact ⟨p, prepared, rfl, prep, clear⟩
    · rintro ⟨parsed, prepared, eq, prep, clear⟩
      cases eq
      exact (apply_history_iff applied unique).mpr ⟨prepared, prep, clear⟩

theorem selectLayoutStringBytes_json_accepted {l l' : Layout} {f f' : Focus}
    {input : Bytes} (json : isJsonBytes input = true)
    (accepted : selectLayoutStringBytes l f input = .done l' f' false) :
    ∃ p, read input = .ok p ∧ apply l f p = .ok (l', f') := by
  unfold selectLayoutStringBytes at accepted
  rw [if_pos json] at accepted
  cases parsed : read input with
  | error e => simp [selectLayoutV2Bytes, parsed, Except.mapError, bind, Except.bind] at accepted
  | ok p =>
    simp only [selectLayoutV2Bytes, parsed, Except.mapError, bind, Except.bind] at accepted
    cases applied : apply l f p with
    | error e => cases e <;> simp [applied] at accepted
    | ok state =>
      obtain ⟨newLayout, newFocus⟩ := state
      simp only [applied, LayoutStringResult.done.injEq, and_true] at accepted
      obtain ⟨rfl, rfl⟩ := accepted
      exact ⟨p, rfl, applied⟩

theorem selectLayoutStringBytes_focus {l l' : Layout} {f f' : Focus} {input : Bytes}
    (json : isJsonBytes input = true)
    (accepted : selectLayoutStringBytes l f input = .done l' f' false) :
    ∃ p prepared, read input = .ok p ∧
      (p.leaves.filter (·.active == some true)).length ≤ 1 ∧
      prepareSelection l.paneIds.length p 0 = .ok prepared ∧
      let records := boundRecords p.leaves prepared.paneIds (bindPanes prepared.paneIds l.paneIds)
      f'.active = markedActive f.active records ∧ f'.last = (rankedHistory records).map Prod.snd := by
  obtain ⟨p, parsed, applied⟩ := selectLayoutStringBytes_json_accepted json accepted
  obtain ⟨prepared, prep, focus⟩ := apply_focus_exact applied
  exact ⟨p, prepared, parsed, read_active_bound parsed, prep,
    congrArg Focus.active focus, congrArg Focus.last focus⟩

theorem selectLayoutStringBytes_focus_spec {l l' : Layout} {f f' : Focus} {input : Bytes}
    (json : isJsonBytes input = true)
    (accepted : selectLayoutStringBytes l f input = .done l' f' false) :
    ∃ p prepared, read input = .ok p ∧
      (p.leaves.filter (·.active == some true)).length ≤ 1 ∧
      (p.leaves.filterMap Leaf.last).Nodup ∧
      prepareSelection l.paneIds.length p 0 = .ok prepared ∧
      let positions := (prepared.paneIds.zipIdx.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd
      let records := (positions.zip l.paneIds).filterMap fun (pos, pane) => do
        let index ← prepared.paneIds[pos]?
        let leaf ← p.leaves.find? (·.index == index)
        return (leaf, pane)
      let active := records.filter (fun record => record.1.active == some true)
      active.length ≤ 1 ∧
      f'.active = (active.head?.map Prod.snd).getD f.active ∧
      f'.last = ((records.filterMap fun (leaf, pane) => leaf.last.map (·, pane)).mergeSort
        (fun a b => a.1 ≤ b.1)).map Prod.snd ∧
      (f'.active ∈ f'.last ↔
        ∃ record ∈ records, record.2 = f'.active ∧ record.1.last.isSome = true) ∧
      (l.paneIds.Nodup → (f'.active ∈ f'.last ↔ active = [] ∧
        ∃ record ∈ records, record.2 = f.active ∧ record.1.last.isSome = true)) := by
  obtain ⟨p, parsed, applied⟩ := selectLayoutStringBytes_json_accepted json accepted
  obtain ⟨prepared, prep, focus⟩ := apply_focus_exact applied
  have index : prepared.paneIds.Nodup :=
    List.Nodup.sublist (prepared_paneIds prep) (read_focus_ranks parsed).1
  have positions := bindPanes_positions (indices := prepared.paneIds) (ids := l.paneIds)
    (prepare_facts prep).2
  have unique := boundRecords_index_nodup (leaves := p.leaves) index positions
  have ranks := (read_focus_ranks parsed).2
  have active := read_active_bound parsed
  have sorted := sortRanks_eq_mergeSort_of_nodup Prod.fst prepared.paneIds.zipIdx
    (by rwa [List.zipIdx_map_fst])
  have binding : bindPanes prepared.paneIds l.paneIds =
      ((prepared.paneIds.zipIdx.mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd).zip l.paneIds := by
    unfold bindPanes
    rw [sorted]
  refine ⟨p, prepared, parsed, active, ranks, prep, ?_⟩
  dsimp only
  rw [← binding]
  refine ⟨boundRecords_active_bound active unique, ?_⟩
  rw [focus]
  obtain ⟨chosen, history⟩ := applyFocus_plain (f := f) (boundRecords_last_nodup ranks unique)
  refine ⟨chosen, history, applyFocus_last_mem, ?_⟩
  intro ids
  have sub := (boundRecords_ids p.leaves prepared.paneIds _).trans (bindPanes_ids prepared.paneIds l.paneIds)
  exact applyFocus_active_last_iff (List.Nodup.sublist sub ids)
    (fun _ member marked => read_marked_last parsed (boundRecords_leaf_mem member) marked)

theorem selectLayoutStringBytes_focus_ok_iff {l l' : Layout} {f f' : Focus} {input : Bytes}
    (json : isJsonBytes input = true) (accepted : selectLayoutStringBytes l f input = .done l' f' false)
    (unique : l.paneIds.Nodup) :
    (f'.LiveIn l'.root.paneIds ∧ f'.HistoryOk) ↔
      ∃ p prepared, read input = .ok p ∧
        prepareSelection l.paneIds.length p 0 = .ok prepared ∧
        let records := boundRecords p.leaves prepared.paneIds (bindPanes prepared.paneIds l.paneIds)
        markedActive f.active records ∈ l.paneIds ∧
          ∀ entry ∈ records, entry.2 = markedActive f.active records → entry.1.last = none := by
  obtain ⟨p, parsed, applied⟩ := selectLayoutStringBytes_json_accepted json accepted
  obtain ⟨prepared, prep, focus⟩ := apply_focus_exact applied
  let records := boundRecords p.leaves prepared.paneIds (bindPanes prepared.paneIds l.paneIds)
  have sub : (records.map Prod.snd).Sublist l.paneIds :=
    (boundRecords_ids _ _ _).trans (bindPanes_ids _ _)
  have panes := (apply_facts applied).2.2.1
  have placed : records.map Prod.snd ⊆ l'.root.paneIds := fun _ h => panes.mem_iff.mpr (sub.subset h)
  rw [focus, applyFocus_live_iff placed, panes.mem_iff,
    applyFocus_history_iff (List.Nodup.sublist sub unique)]
  constructor
  · intro ok
    exact ⟨p, prepared, parsed, prep, ok⟩
  · rintro ⟨q, candidate, eq, checked, ok⟩
    have same : p = q := Except.ok.inj (parsed.symm.trans eq)
    subst q
    have samePrep : prepared = candidate := Except.ok.inj (prep.symm.trans checked)
    subst candidate
    exact ok

theorem selectLayoutStringBytes_multiple_active {input : Bytes} {l : Layout} {f : Focus}
    {fs : Fields} {v : Value} {p : ParsedCell} (json : isJsonBytes input = true)
    (value : readValue (input.dropWhile cSpace) = .ok (.object fs)) (version : number fs "V" = .ok 2)
    (layout : typed fs "L" "an object" layoutObject = .ok v)
    (tree : readCell 199 v = .ok p) (multiple : 1 < (p.leaves.filter (·.active == some true)).length) :
    selectLayoutStringBytes l f input = .rejected (.text "more than one active pane") := by
  simp [selectLayoutStringBytes, json, selectLayoutV2Bytes, read, value,
    interpret_rejects_multiple_active version layout tree multiple, Except.mapError, bind, Except.bind]

theorem selectLayoutV2_tiles {l l' : Layout} {f f' : Focus} {input : String} {windowId : Nat}
    (h : selectLayoutV2 l f input windowId = .ok (l', f')) :
    Tiles l'.root ∧ (f.active ∈ l.paneIds → f'.LiveIn l'.root.paneIds) :=
  ⟨tiles_of_wf (selectLayoutV2_wf h).1, selectLayoutV2_focus_live h⟩

theorem selectLayoutV2_refit_tiles {l l' : Layout} {f f' : Focus} {input : String} {windowId : Nat}
    (h : selectLayoutV2 l f input windowId = .ok (l', f')) : Tiles l'.refit.root :=
  tiles_of_wf (l'.refit_wf (selectLayoutV2_wf h).1)

theorem no_empty_split_of_wf {c : Cell} (wf : WF c) : c.hasEmptySplit = false := by
  induction c using Cell.induct with
  | hp => rfl
  | hn d sx sy cs ih =>
    obtain ⟨len, good, spanSize⟩ := wf_node_iff.mp wf
    have all : Cell.hasEmptySplitList cs = false := by
      clear wf len spanSize
      induction cs with
      | nil => rfl
      | cons c cs tail =>
        simp [Cell.hasEmptySplitList, ih c (by simp) (good c (by simp)).1,
          tail (fun c hc => ih c (by simp [hc])) (fun c hc => good c (by simp [hc]))]
    cases cs with
    | nil => simp at len
    | cons c cs => exact all

theorem print_without_empty_split (l : Layout) (f : Focus) (base : Nat) :
    printWindowV2 l f base false = printV2 l f base := rfl

theorem print_with_empty_split (l : Layout) (f : Focus) (base : Nat) :
    printWindowV2 l f base true = none := rfl

theorem printable_iff {root : Cell} {panes : List Nat} :
    Printable panes root ↔ root.hasEmptySplit = false ∧ ∀ id ∈ root.paneIds, id ∈ panes := by
  induction root using Cell.induct with
  | hp id w h =>
    constructor
    · intro h
      cases h with
      | pane h => exact ⟨rfl, by simpa using h⟩
    · rintro ⟨_, h⟩
      exact Printable.pane (h id (by simp))
  | hn d w h cs ih =>
    have hl : Cell.hasEmptySplitList cs = false ↔ ∀ c ∈ cs, c.hasEmptySplit = false := by
      clear ih
      induction cs with
      | nil => simp [Cell.hasEmptySplitList]
      | cons c cs tail => simp [Cell.hasEmptySplitList, tail, or_imp, forall_and]
    rw [Cell.hasEmptySplit, Bool.or_eq_false_iff, hl, ids_node]
    constructor
    · intro h
      cases h with
      | node ne good =>
        refine ⟨⟨List.isEmpty_eq_false_iff.mpr ne, fun c hc => ((ih c hc).mp (good c hc)).1⟩, ?_⟩
        intro id hid
        obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hid
        exact ((ih c hc).mp (good c hc)).2 id hm
    · rintro ⟨⟨ne, shape⟩, attached⟩
      refine Printable.node (List.isEmpty_eq_false_iff.mp ne) ?_
      intro c hc
      apply (ih c hc).mpr
      exact ⟨shape c hc, fun id hm => attached id (List.mem_flatMap.mpr ⟨c, hc, hm⟩)⟩

theorem printable_of_snapshot (panes : List Nat) (f : Focus) (base : Nat)
    {root : Cell} {x y : Nat} {s : Snapshot} (hs : snapshot panes f base x y root = some s) :
    Printable panes root := by
  induction root using Cell.induct generalizing x y s with
  | hp id w h =>
    cases hi : panes.idxOf? id with
    | none => simp [snapshot, hi] at hs
    | some index =>
      apply Printable.pane
      by_cases hn : id ∈ panes
      · exact hn
      · simp [List.idxOf?_eq_none_iff.mpr hn] at hi
  | hn d w h cs ih =>
    have ne : cs ≠ [] := by
      rintro rfl
      simp [snapshot] at hs
    refine Printable.node ne ?_
    have listGood :
        ∀ x y ss, snapshotList panes f base d x y cs = some ss →
          ∀ c ∈ cs, Printable panes c := by
      clear hs ne
      induction cs with
      | nil => simp
      | cons head tail ihTail =>
        intro x y ss h
        cases hs : snapshot panes f base x y head with
        | none => simp [snapshotList, hs] at h
        | some first =>
          cases ht : snapshotList panes f base d (stepX d x head) (stepY d y head) tail with
          | none => simp [snapshotList, hs, ht] at h
          | some rest =>
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hc
            · exact ih c (by simp) hs
            · exact ihTail (fun p hp => ih p (by simp [hp])) _ _ _ ht _ hc
    cases hp : snapshotList panes f base d x y cs with
    | none => simp [snapshot, ne, hp] at hs
    | some ss => exact listGood _ _ _ hp

theorem printV2_none_iff (l : Layout) (f : Focus) (base : Nat) (emptySplit : Bool) :
    printWindowV2 l f base emptySplit = none ↔
      emptySplit = true ∨ l.root.hasEmptySplit = true ∨ ∃ id ∈ l.root.paneIds, id ∉ l.paneIds := by
  have hp : (∃ s, prepare l f base = some s) ↔ Printable l.paneIds l.root := by
    exact ⟨fun ⟨_, hs⟩ => printable_of_snapshot _ _ _ hs, fun h => snapshot_exists _ _ h _ _⟩
  cases emptySplit
  · simp only [print_without_empty_split, printV2, printChars, Option.map_eq_none_iff,
      Bool.false_eq_true, false_or]
    rw [← Option.not_isSome_iff_eq_none, Option.isSome_iff_exists, hp, printable_iff]
    classical
    cases empty : l.root.hasEmptySplit
    · simp only [Bool.false_eq_true, false_or, true_and]
      constructor
      · intro h
        obtain ⟨id, hbad⟩ := Classical.not_forall.mp h
        by_cases hid : id ∈ l.root.paneIds
        · exact ⟨id, hid, fun attached => hbad (fun _ => attached)⟩
        · exact False.elim (hbad (fun hm => False.elim (hid hm)))
      · rintro ⟨id, hm, hbad⟩ good
        exact hbad (good id hm)
    · simp
  · simp [print_with_empty_split]

theorem printV2_plain_none_iff (l : Layout) (f : Focus) (base : Nat) :
    printV2 l f base = none ↔
      l.root.hasEmptySplit = true ∨ ∃ id ∈ l.root.paneIds, id ∉ l.paneIds := by
  simpa [print_without_empty_split] using printV2_none_iff l f base false

@[simp] theorem field_nil (key : String) : field [] key = none := rfl

@[simp] theorem field_cons_eq (key : String) (v : Value) (rest : Fields) :
    field ((bytes key, v) :: rest) key = some v := by
  simp [field]

@[simp] theorem field_cons_ne (key other : String) (v : Value) (rest : Fields)
    (hne : bytes other ≠ bytes key) :
    field ((bytes other, v) :: rest) key = field rest key := by
  simp [field, hne]

def Rect.asRead (r : Tmuxspec.Rect) : Geometry :=
  ⟨signedOffset32 r.x, signedOffset32 r.y, r.w, r.h⟩

def Geometry.Fits (g : Geometry) : Prop :=
  1 ≤ g.w ∧ g.w ≤ 10000 ∧ 1 ≤ g.h ∧ g.h ≤ 10000 ∧
    -10000 ≤ g.x ∧ g.x ≤ 10000 ∧ -10000 ≤ g.y ∧ g.y ≤ 10000

def PaneMark.asFields : PaneMark → Fields
  | .active => [(bytes "a", .bool true)]
  | .last i => [(bytes "l", .num i)]
  | .unmarked => []

def PaneMark.Fits : PaneMark → Prop
  | .last rank => rank ≤ 2147483647
  | _ => True

def Pane.asRead (p : Pane) : Leaf :=
  match p.mark with
  | .active => ⟨p.index, some true, none, none⟩
  | .last rank => ⟨p.index, none, some rank, none⟩
  | .unmarked => ⟨p.index, none, none, none⟩

def cellFields (kind : String) (g : Geometry) : Fields :=
  [(bytes "t", .str (bytes kind)), (bytes "w", .num g.w), (bytes "h", .num g.h),
    (bytes "x", .num g.x), (bytes "y", .num g.y)]

def paneFields (g : Geometry) (p : Pane) : Fields :=
  cellFields "p" g ++ p.mark.asFields ++
    [(bytes "i", .num p.index), (bytes "I", .str (bytes ("%" ++ toString p.id)))]

def axis (d : Dir) : String :=
  match d with
  | .lr => "h"
  | .tb => "v"

mutual
def Snapshot.asRead : Snapshot → ParsedCell
  | .pane r p => .pane (Rect.asRead r) p.asRead
  | .node d r cs => .node d (Rect.asRead r) (asReadList cs)
def Snapshot.asReadList : List Snapshot → List ParsedCell
  | [] => []
  | c :: cs => c.asRead :: asReadList cs
end

mutual
def Snapshot.asValue : Snapshot → Value
  | .pane r p => .object (paneFields (Rect.asRead r) p)
  | .node d r cs => .object
      (cellFields (axis d) (Rect.asRead r) ++ [(bytes "c", .array (asValues cs))])
def Snapshot.asValues : List Snapshot → List Value
  | [] => []
  | c :: cs => c.asValue :: asValues cs
end

def Snapshot.envelope (s : Snapshot) : Value :=
  .object [(bytes "V", .num 2), (bytes "L", s.asValue)]

inductive Snapshot.Fits : Nat → Snapshot → Prop where
  | pane {budget r p} : (Rect.asRead r).Fits → p.index ≤ 2147483647 →
      p.mark.Fits → Fits (budget + 1) (.pane r p)
  | node {budget d r cs} : (Rect.asRead r).Fits → 2 ≤ cs.length →
      (∀ c ∈ cs, Fits budget c) → Fits (budget + 1) (.node d r cs)

abbrev JsonIntMax : Nat := 9223372036854775807

def PaneMark.DecodeFits : PaneMark → Prop
  | .last rank => rank ≤ JsonIntMax
  | _ => True

inductive Snapshot.DecodeFits : Nat → Snapshot → Prop where
  | pane {budget r p} : r.w ≤ JsonIntMax ∧ r.h ≤ JsonIntMax → p.index ≤ JsonIntMax →
      p.mark.DecodeFits → DecodeFits (budget + 1) (.pane r p)
  | node {budget d r cs} : r.w ≤ JsonIntMax ∧ r.h ≤ JsonIntMax →
      (∀ c ∈ cs, DecodeFits budget c) → DecodeFits (budget + 1) (.node d r cs)

theorem Snapshot.Fits.decode {n : Nat} {s : Snapshot} (h : s.Fits n) : s.DecodeFits n := by
  induction h with
  | @pane budget r p rect index mark =>
    refine .pane ?_ (by unfold JsonIntMax; omega) ?_
    · exact ⟨Nat.le_trans rect.2.1 (by decide), Nat.le_trans rect.2.2.2.1 (by decide)⟩
    · cases hm : p.mark <;> simp [hm, PaneMark.Fits, PaneMark.DecodeFits] at mark ⊢
      exact Nat.le_trans mark (by decide)
  | @node budget d r cs rect len kids ih =>
    exact .node ⟨Nat.le_trans rect.2.1 (by decide), Nat.le_trans rect.2.2.2.1 (by decide)⟩ ih

theorem signedOffset_json_bound (n : Nat) :
    -9223372036854775808 ≤ signedOffset32 n ∧ signedOffset32 n ≤ 9223372036854775807 := by
  have h : n % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  by_cases hb : n % 4294967296 < 2147483648
  · simp only [signedOffset32, hb, ite_true]
    omega
  · simp only [signedOffset32, hb, ite_false]
    omega

def numberText (key : String) (n : Int) : PrintedField :=
  ⟨bytes key, .num n, integerBytes n⟩

def stringText (key : String) (raw : Bytes) : PrintedField :=
  ⟨bytes key, .str raw, 34 :: raw ++ [34]⟩

def headerTexts (kind : Char) (r : Tmuxspec.Rect) : List PrintedField :=
  [stringText "t" (charsBytes [kind]), numberText "w" r.w, numberText "h" r.h,
    numberText "x" (signedOffset32 r.x), numberText "y" (signedOffset32 r.y)]

def markTexts : PaneMark → List PrintedField
  | .active => [⟨bytes "a", .bool true, bytes "true"⟩]
  | .last rank => [numberText "l" rank]
  | .unmarked => []

def idText (id : Nat) : PrintedField := stringText "I" (37 :: digitsBytes id)

def paneTail (p : Pane) : List PrintedField :=
  markTexts p.mark ++ [numberText "i" p.index, idText p.id]

@[simp] theorem integerBytes_nat (n : Nat) : integerBytes (n : Int) = digitsBytes n := rfl

@[simp] theorem charsBytes_signed (n : Int) : charsBytes (signedDigits n) = integerBytes n := by
  cases n with
  | ofNat k => rfl
  | negSucc k =>
    change charsBytes (['-'] ++ Nat.toDigits 10 (k + 1)) = _
    rw [charsBytes_append]
    rfl

theorem numberText_valid (n : Nat) (key : String) (v : Int)
    (keySafe : (Atom.quoted (bytes key)).Valid)
    (lo : -9223372036854775808 ≤ v) (hi : v ≤ 9223372036854775807) :
    (numberText key v).Valid n := ⟨keySafe, spells_integer n v lo hi⟩

theorem headerTexts_valid (n : Nat) (kind : Char) (r : Tmuxspec.Rect)
    (q : (Atom.quoted (charsBytes [kind])).Valid) (fit : r.w ≤ JsonIntMax ∧ r.h ≤ JsonIntMax) :
    ∀ t ∈ headerTexts kind r, t.Valid n := by
  obtain ⟨hw, hh⟩ := fit
  unfold JsonIntMax at hw hh
  have hx := signedOffset_json_bound r.x
  have hy := signedOffset_json_bound r.y
  intro t ht
  simp only [headerTexts, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact ⟨quoted_of_test (raw := bytes "t") (by decide), spells_string _ _ q⟩
  all_goals exact numberText_valid _ _ _ (quoted_of_test (by decide)) (by omega) (by omega)

theorem idText_valid (n id : Nat) : (idText id).Valid n := by
  have raw : (Atom.quoted (37 :: digitsBytes id)).Valid := by
    refine ⟨by simp, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hm
    · decide
    · exact digitByte_plain (digitByte_mem id hm)
  exact ⟨quoted_of_test (raw := bytes "I") (by decide), spells_string _ _ raw⟩

theorem paneTail_valid (n : Nat) (p : Pane) (idx : p.index ≤ JsonIntMax)
    (mark : p.mark.DecodeFits) : ∀ t ∈ paneTail p, t.Valid n := by
  unfold JsonIntMax at idx
  have ti : (numberText "i" p.index).Valid n :=
    numberText_valid _ _ _ (quoted_of_test (by decide)) (by omega) (by omega)
  have mid : ∀ t ∈ markTexts p.mark, t.Valid n := by
    cases h : p.mark with
    | active =>
      intro t hm
      have eq : t = ⟨bytes "a", .bool true, bytes "true"⟩ := by simpa [markTexts] using hm
      subst t
      exact ⟨quoted_of_test (by decide), spells_true _⟩
    | last rank =>
      intro t hm
      have eq : t = numberText "l" rank := by simpa [markTexts] using hm
      have bound : rank ≤ 9223372036854775807 := by simpa [h, PaneMark.DecodeFits, JsonIntMax] using mark
      subst t
      exact numberText_valid _ _ _ (quoted_of_test (by decide)) (by omega) (by omega)
    | unmarked => simp [markTexts]
  intro t ht
  simp only [paneTail, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with hm | rfl | rfl
  · exact mid t hm
  · exact ti
  · exact idText_valid _ _

theorem headerTexts_entries (kind : Char) (r : Tmuxspec.Rect) :
    (headerTexts kind r).map PrintedField.entry =
      cellFields (String.ofList [kind]) (Rect.asRead r) := rfl

theorem paneTail_entries (p : Pane) :
    (paneTail p).map PrintedField.entry =
      p.mark.asFields ++ [(bytes "i", .num p.index), (bytes "I", .str (bytes ("%" ++ toString p.id)))] := by
  have idBytes : bytes ("%" ++ p.id.repr) = 37 :: digitsBytes p.id := by
    rw [Nat.repr_eq_ofList_toDigits, ← String.ofList_toList (s := "%")]
    rw [← String.ofList_append, bytes_ofList, charsBytes_append]
    rfl
  cases h : p.mark <;>
    simp [paneTail, markTexts, h, numberText, idText, stringText, PrintedField.entry, PaneMark.asFields, idBytes]

theorem headerTexts_bytes (kind : Char) (r : Tmuxspec.Rect) (tail : List PrintedField)
    (ne : tail ≠ []) :
    123 :: printedFields (headerTexts kind r ++ tail) =
      charsBytes (header kind r) ++ 44 :: printedFields tail := by
  cases tail with
  | nil => contradiction
  | cons f fs =>
    simp only [header, charsBytes_append, charsBytes_toList, charsBytes_signed]
    simp only [headerTexts, List.cons_append, List.nil_append, printedFields, PrintedField.prefix,
      numberText, stringText, integerBytes_nat, digitsBytes, List.append_assoc]
    rfl

theorem paneTail_bytes (p : Pane) :
    44 :: printedFields (paneTail p) =
      charsBytes (renderMark p.mark ++ ",\"i\":".toList ++ Nat.toDigits 10 p.index ++
        ",\"I\":\"%".toList ++ Nat.toDigits 10 p.id ++ "\"}".toList) := by
  cases h : p.mark <;>
    simp only [paneTail, markTexts, h, printedFields, PrintedField.prefix, numberText, idText,
      stringText, renderMark, charsBytes_append, charsBytes_toList, integerBytes_nat, digitsBytes,
      List.append_assoc, List.nil_append, List.cons_append] <;> rfl

theorem emit_children (n : Nat) (cs : List Snapshot)
    (emit : ∀ c ∈ cs, ∃ fields as, c.asValue = .object fields ∧
      Emission n (.object fields) as ∧ atomBytes as = charsBytes c.render) :
    ∃ as, Emission n (.members (Snapshot.asValues cs)) as ∧
      atomBytes as = charsBytes (Snapshot.renderList cs) ++ [93] := by
  induction cs with
  | nil => exact ⟨_, .noMembers, rfl⟩
  | cons c cs ih =>
    obtain ⟨fields, as, val, emits, raw⟩ := emit c (by simp)
    cases cs with
    | nil =>
      refine ⟨as ++ [.punct .closeArr], ?_, ?_⟩
      · simpa [Snapshot.asValues, val] using Emission.lastMember emits
      · simp [atomBytes_append, raw, Snapshot.renderList]
        rfl
    | cons d cs =>
      obtain ⟨rest, hrest, brest⟩ := ih (fun c hc => emit c (by simp [hc]))
      refine ⟨as ++ .punct .comma :: rest, ?_, ?_⟩
      · simpa [Snapshot.asValues, val] using Emission.nextMember
          (show Snapshot.asValues (d :: cs) ≠ [] by simp [Snapshot.asValues]) emits hrest
      · change atomBytes (as ++ .punct .comma :: rest) = _
        rw [atomBytes_append, raw]
        change charsBytes c.render ++ 44 :: atomBytes rest = _
        rw [brest]
        simp only [Snapshot.renderList, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          charsBytes_append, List.append_assoc]
        rfl

theorem snapshot_emission {n : Nat} {s : Snapshot} (h : s.DecodeFits n) :
    ∃ fs as, s.asValue = .object fs ∧ Emission n (.object fs) as ∧
      atomBytes as = charsBytes s.render := by
  induction h with
  | @pane budget r p fit idx mark =>
    let text := headerTexts 'p' r ++ paneTail p
    have names : (text.map PrintedField.key).Nodup := by
      cases h : p.mark <;>
        simp only [text, headerTexts, paneTail, markTexts, h, stringText, numberText, idText,
          List.cons_append, List.nil_append, List.map_cons, List.map_nil] <;> decide
    have valid : ∀ t ∈ text, t.Valid budget := by
      intro t ht
      rcases List.mem_append.mp ht with hm | hm
      · exact headerTexts_valid _ _ _ (quoted_of_test (by decide)) fit t hm
      · exact paneTail_valid _ _ idx mark t hm
    obtain ⟨body, hb, raw⟩ := spell_fields budget text names valid
    refine ⟨_, .punct .openObj :: body, ?_, .object hb, ?_⟩
    · simp [text, Snapshot.asValue, paneFields, headerTexts_entries, paneTail_entries]
    · change 123 :: atomBytes body = _
      rw [raw, headerTexts_bytes 'p' r _ (by cases h : p.mark <;> simp [paneTail, markTexts, h]),
        paneTail_bytes]
      simp [Snapshot.render, charsBytes_append, List.append_assoc]
  | @node budget d r cs fit kids ih =>
    obtain ⟨body, ebody, bbody⟩ := emit_children budget cs ih
    let child : PrintedField := ⟨bytes "c", .array (Snapshot.asValues cs), 91 :: atomBytes body⟩
    let kind : Char := match d with | .lr => 'h' | .tb => 'v'
    let text := headerTexts kind r ++ [child]
    have names : (text.map PrintedField.key).Nodup := by
      simp only [text, headerTexts, stringText, numberText, child, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil]
      decide
    have kindSafe : (Atom.quoted (charsBytes [kind])).Valid := by
      cases d <;> apply quoted_of_test <;> decide
    have valid : ∀ t ∈ text, t.Valid budget := by
      intro t ht
      rcases List.mem_append.mp ht with hm | hm
      · exact headerTexts_valid _ _ _ kindSafe fit t hm
      · obtain rfl := List.mem_singleton.mp hm
        exact ⟨quoted_of_test (raw := bytes "c") (by decide), spells_array ebody⟩
    obtain ⟨inner, hinner, raw⟩ := spell_fields budget text names valid
    refine ⟨_, .punct .openObj :: inner, ?_, .object hinner, ?_⟩
    · cases d <;> simp [text, kind, child, Snapshot.asValue, axis, headerTexts_entries, PrintedField.entry]
    · change 123 :: atomBytes inner = _
      rw [raw, headerTexts_bytes kind r [child] (by simp)]
      simp only [Snapshot.render, charsBytes_append, charsBytes_toList, printedFields, child,
        PrintedField.prefix, bbody, List.append_assoc, List.cons_append]
      rfl

theorem decode_layout_envelope {fields : Fields} {cell : List Atom} {rendered : List Char}
    (ecell : Emission 199 (.object fields) cell) (raw : atomBytes cell = charsBytes rendered) :
    readValue (bytes (String.ofList ("{\"V\":2,\"L\":".toList ++ rendered ++ ['}']))) =
      .ok (.object [(bytes "V", .num 2), (bytes "L", .object fields)]) := by
  let fs := [numberText "V" 2, ⟨bytes "L", .object fields, atomBytes cell⟩]
  have names : (fs.map PrintedField.key).Nodup := by
    change [bytes "V", bytes "L"].Nodup
    decide
  have valid : ∀ t ∈ fs, t.Valid 199 := by
    intro t ht
    simp only [fs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact numberText_valid _ _ _ (quoted_of_test (by decide)) (by decide) (by decide)
    · exact ⟨quoted_of_test (raw := bytes "L") (by decide), spells_object ecell⟩
  obtain ⟨body, ebody, rbody⟩ := spell_fields 199 fs names valid
  have result := decode_emission (Emission.object ebody)
  have out : atomBytes (.punct .openObj :: body) =
      charsBytes ("{\"V\":2,\"L\":".toList ++ rendered ++ ['}']) := by
    change 123 :: atomBytes body = _
    rw [rbody]
    simp only [fs, printedFields, PrintedField.prefix, numberText, raw, charsBytes_append,
      charsBytes_toList, List.append_assoc, List.cons_append, List.nil_append]
    rfl
  have leading : (atomBytes (.punct .openObj :: body)).dropWhile cSpace =
      atomBytes (.punct .openObj :: body) := rfl
  rw [leading, out] at result
  simpa only [bytes_ofList, fs, PrintedField.entry, numberText, List.map_cons,
    List.map_nil] using result

theorem decode_print {s : Snapshot} (fits : s.DecodeFits 199) :
    readValue (bytes (String.ofList ("{\"V\":2,\"L\":".toList ++ s.render ++ ['}']))) =
      .ok s.envelope := by
  obtain ⟨fields, cell, val, emitted, raw⟩ := snapshot_emission fits
  simpa [Snapshot.envelope, val] using decode_layout_envelope emitted raw

theorem geometry_own_fields (g : Geometry) (kind : String) (suffix : Fields) (h : g.Fits) :
    geometry (cellFields kind g ++ suffix) = .ok g := by
  obtain ⟨hw, hw', hh, hh', hx, hx', hy, hy'⟩ := h
  have iw : (1 : Int) ≤ g.w ∧ (g.w : Int) ≤ 10000 := by omega
  have ih : (1 : Int) ≤ g.h ∧ (g.h : Int) ≤ 10000 := by omega
  simp (disch := decide) [geometry, intField, number, typed, cellFields, iw.1, iw.2,
    ih.1, ih.2, hx, hx', hy, hy', bind, Except.bind, pure, Except.pure]

theorem pane_leaf_own_fields (g : Geometry) (p : Pane) (hi : p.index ≤ 2147483647)
    (hm : p.mark.Fits) :
    readLeaf (paneFields g p) = .ok p.asRead := by
  have ip : (p.index : Int) ≤ 2147483647 := by omega
  cases mark : p.mark with
  | active =>
    simp (disch := decide) [readLeaf, paneFields, cellFields, typed, intField, number,
      optionalNat, PaneMark.asFields, Pane.asRead, mark, ip, bind, Except.bind, pure, Except.pure,
      Except.map]
  | last rank =>
    have ir : (rank : Int) ≤ 2147483647 := by
      simp [mark, PaneMark.Fits] at hm
      omega
    simp (disch := decide) [readLeaf, paneFields, cellFields, typed, intField, number,
      optionalNat, PaneMark.asFields, Pane.asRead, mark, ip, ir, bind, Except.bind, pure, Except.pure,
      Except.map]
  | unmarked =>
    simp (disch := decide) [readLeaf, paneFields, cellFields, typed, intField, number,
      optionalNat, PaneMark.asFields, Pane.asRead, mark, ip, bind, Except.bind, pure, Except.pure]

theorem readCell_own_value {s : Snapshot} {n : Nat} (h : s.Fits n) :
    readCell n s.asValue = .ok s.asRead := by
  induction h with
  | @pane budget r p geom index mark =>
    have kind : cellKind (paneFields (Rect.asRead r) p) = .ok none := by
      simp (disch := decide) [cellKind, paneFields, cellFields, typed, bind, Except.bind, pure, Except.pure]
    have readGeom : geometry (paneFields (Rect.asRead r) p) = .ok (Rect.asRead r) := by
      rw [paneFields, List.append_assoc, geometry_own_fields _ _ _ geom]
    simp [Snapshot.asValue, Snapshot.asRead, readCell, kind, readGeom,
      pane_leaf_own_fields _ _ index mark, bind, Except.bind, pure, Except.pure]
  | @node budget d r cs geom len kids ih =>
    have all : (Snapshot.asValues cs).mapM (readCell budget) = .ok (Snapshot.asReadList cs) := by
      clear geom len kids
      induction cs with
      | nil => rfl
      | cons c cs tail =>
        simp [Snapshot.asValues, Snapshot.asReadList, List.mapM_cons, ih c (by simp),
          tail (fun c hc => ih c (by simp [hc])), bind, Except.bind, pure, Except.pure]
    have sz : (Snapshot.asValues cs).length = cs.length := by
      clear all len kids ih
      induction cs with
      | nil => rfl
      | cons c cs hs => simp [Snapshot.asValues, hs]
    have hp : bytes "h" ≠ bytes "p" := by decide
    have vp : bytes "v" ≠ bytes "p" := by decide
    have vh : bytes "v" ≠ bytes "h" := by decide
    have kind : cellKind
        (cellFields (axis d) (Rect.asRead r) ++ [(bytes "c", .array (Snapshot.asValues cs))]) =
        .ok (some d) := by
      cases d <;> simp [cellKind, cellFields, axis, typed, hp, vp, vh, bind,
        Except.bind, pure, Except.pure]
    simp only [Snapshot.asValue, Snapshot.asRead, readCell, kind, geometry_own_fields _ _ _ geom,
      bind, Except.bind]
    simp (disch := decide) [typed, cellFields, sz, Nat.not_lt_of_ge len, all,
      pure, Except.pure]

mutual
theorem no_floats_snapshot (s : Snapshot) : s.asRead.leaves.any (·.zindex.isSome) = false := by
  cases s with
  | pane r p => cases h : p.mark <;> simp [Snapshot.asRead, ParsedCell.leaves, Pane.asRead, h]
  | node d r cs => exact no_floats_snapshotList cs
theorem no_floats_snapshotList (cs : List Snapshot) :
    (ParsedCell.leavesList (Snapshot.asReadList cs)).any (·.zindex.isSome) = false := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [Snapshot.asReadList, ParsedCell.leavesList, List.any_append,
      no_floats_snapshot c, no_floats_snapshotList cs]
end

def Snapshot.ValidRanks (s : Snapshot) : Prop :=
  let leaves := s.asRead.leaves
  (leaves.filter (·.active == some true)).length ≤ 1 ∧
    leaves ≠ [] ∧ distinctRanks (leaves.map (·.index)) = true ∧
    distinctRanks (leaves.filterMap (·.last)) = true

theorem interpret_own_value {s : Snapshot} (fits : s.Fits 199) (ranks : s.ValidRanks) :
    interpret s.envelope = .ok s.asRead := by
  obtain ⟨one, ne, indices, hist⟩ := ranks
  have floats : s.asRead.leaves.filterMap (·.zindex) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro leaf member
    have none := List.any_eq_false.mp (no_floats_snapshot s) leaf member
    cases h : leaf.zindex <;> simp_all
  have checked : validateLeaves s.asRead = .ok s.asRead := by
    simp [validateLeaves, Nat.not_lt_of_ge one, ne, indices, floats, hist]
    rfl
  have step : readCell 199 s.asValue = .ok s.asRead := readCell_own_value fits
  cases s <;>
    simp (disch := decide) [interpret, Snapshot.envelope, Snapshot.asValue, typed, number,
      Snapshot.asValue] at step ⊢ <;>
    simp [bind, Except.bind, step, checked]

theorem print_bytes_no_leading_space (s : Snapshot) :
    let wire := bytes (String.ofList ("{\"V\":2,\"L\":".toList ++ s.render ++ ['}']))
    wire.dropWhile cSpace = wire := by
  dsimp only
  simp only [bytes_ofList, charsBytes_append, charsBytes_toList]
  rfl


mutual
def Snapshot.model (label : Pane → Nat) : Snapshot → Cell
  | .pane r p => .pane (label p) r.w r.h
  | .node d r cs => .node d r.w r.h (modelList label cs)
def Snapshot.modelList (label : Pane → Nat) : List Snapshot → List Cell
  | [] => []
  | c :: cs => c.model label :: modelList label cs
end

mutual
theorem read_model (s : Snapshot) : s.asRead.toCell = s.model Pane.index := by
  cases s with
  | pane r p =>
    cases mark : p.mark <;> simp [Snapshot.asRead, ParsedCell.toCell, Snapshot.model,
      Pane.asRead, mark, Rect.asRead]
  | node d r cs =>
    simp [Snapshot.asRead, ParsedCell.toCell, Snapshot.model, Rect.asRead, read_modelList cs]
theorem read_modelList (cs : List Snapshot) :
    ParsedCell.toCells (Snapshot.asReadList cs) = Snapshot.modelList Pane.index cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [Snapshot.asReadList, ParsedCell.toCells, Snapshot.modelList, read_model c, read_modelList cs]
end

mutual
theorem model_assign (s : Snapshot) (old new : Pane → Nat) (tail : List Nat) :
    (s.model old).assignIds (s.leaves.map new ++ tail) = (s.model new, tail) := by
  cases s with
  | pane => rfl
  | node d r cs =>
    simp [Snapshot.model, Snapshot.leaves, Cell.assignIds, modelList_assign cs old new tail]
theorem modelList_assign (cs : List Snapshot) (old new : Pane → Nat) (tail : List Nat) :
    Cell.assignIdsList ((Snapshot.leavesList cs).map new ++ tail) (Snapshot.modelList old cs) =
      (Snapshot.modelList new cs, tail) := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [Snapshot.leavesList, Snapshot.modelList, Cell.assignIdsList, List.append_assoc,
      model_assign c old new ((Snapshot.leavesList cs).map new ++ tail),
      modelList_assign cs old new tail]
end

mutual
theorem model_snapshot (c : Cell) (panes : List Nat) (f : Focus) (base x y : Nat)
    (s : Snapshot) (hs : snapshot panes f base x y c = some s) : s.model Pane.id = c := by
  cases c with
  | pane id sx sy =>
    cases idx : panes.idxOf? id <;> simp [snapshot, idx] at hs
    subst s
    rfl
  | node d sx sy cs =>
    cases cs with
    | nil => simp [snapshot] at hs
    | cons child children =>
      cases hl : snapshotList panes f base d x y (child :: children) <;> simp [snapshot, hl] at hs
      subst s
      simp [Snapshot.model, model_snapshotList (child :: children) panes f base d x y _ hl]
theorem model_snapshotList (cs : List Cell) (panes : List Nat) (f : Focus)
    (base : Nat) (d : Dir) (x y : Nat) (ss : List Snapshot)
    (hs : snapshotList panes f base d x y cs = some ss) :
    Snapshot.modelList Pane.id ss = cs := by
  cases cs with
  | nil => cases hs; rfl
  | cons c cs =>
    cases hc : snapshot panes f base x y c with
    | none => simp [snapshotList, hc] at hs
    | some first =>
      cases ht : snapshotList panes f base d (stepX d x c) (stepY d y c) cs <;>
        simp [snapshotList, hc, ht] at hs
      subst ss
      simp [Snapshot.modelList, model_snapshot c panes f base x y first hc,
        model_snapshotList cs panes f base d _ _ _ ht]
end

mutual
def ParsedCell.eraseMetadata : ParsedCell → ParsedCell
  | .pane r _ => .pane r ⟨0, none, none, none⟩
  | .node d r cs => .node d r (eraseMetadataList cs)
def ParsedCell.eraseMetadataList : List ParsedCell → List ParsedCell
  | [] => []
  | c :: cs => c.eraseMetadata :: eraseMetadataList cs
end

mutual
def normalGeometry (x y : Nat) : Cell → ParsedCell
  | .pane _ w h => .pane ⟨signedOffset32 x, signedOffset32 y, w, h⟩ ⟨0, none, none, none⟩
  | .node d w h cs => .node d ⟨signedOffset32 x, signedOffset32 y, w, h⟩
      (normalGeometryList d x y cs)
def normalGeometryList (d : Dir) (x y : Nat) : List Cell → List ParsedCell
  | [] => []
  | c :: cs => normalGeometry x y c :: normalGeometryList d (stepX d x c) (stepY d y c) cs
end

mutual
theorem snapshot_geometry (c : Cell) (panes : List Nat) (f : Focus) (base x y : Nat)
    (s : Snapshot) (hs : snapshot panes f base x y c = some s) :
    s.asRead.eraseMetadata = normalGeometry x y c := by
  cases c with
  | pane id sx sy =>
    cases idx : panes.idxOf? id <;> simp [snapshot, idx] at hs
    subst s
    rfl
  | node d sx sy cs =>
    cases cs with
    | nil => simp [snapshot] at hs
    | cons child children =>
      cases hl : snapshotList panes f base d x y (child :: children) <;> simp [snapshot, hl] at hs
      subst s
      simp [Snapshot.asRead, ParsedCell.eraseMetadata, Rect.asRead, normalGeometry,
        snapshot_geometryList (child :: children) panes f base d x y _ hl]
theorem snapshot_geometryList (cs : List Cell) (panes : List Nat) (f : Focus)
    (base : Nat) (d : Dir) (x y : Nat) (ss : List Snapshot)
    (hs : snapshotList panes f base d x y cs = some ss) :
    ParsedCell.eraseMetadataList (Snapshot.asReadList ss) = normalGeometryList d x y cs := by
  cases cs with
  | nil => cases hs; rfl
  | cons c cs =>
    cases hc : snapshot panes f base x y c with
    | none => simp [snapshotList, hc] at hs
    | some first =>
      cases ht : snapshotList panes f base d (stepX d x c) (stepY d y c) cs <;>
        simp [snapshotList, hc, ht] at hs
      subst ss
      simp [Snapshot.asReadList, ParsedCell.eraseMetadataList, normalGeometryList,
        snapshot_geometry c panes f base x y first hc,
        snapshot_geometryList cs panes f base d _ _ _ ht]
end

@[simp] theorem mapIds_sx (c : Cell) (fn : Nat → Nat) : (c.mapIds fn).sx = c.sx := by
  cases c <;> rfl

@[simp] theorem mapIds_sy (c : Cell) (fn : Nat → Nat) : (c.mapIds fn).sy = c.sy := by
  cases c <;> rfl

mutual
theorem normalGeometry_map (c : Cell) (x y : Nat) (fn : Nat → Nat) :
    normalGeometry x y (c.mapIds fn) = normalGeometry x y c := by
  cases c with
  | pane => rfl
  | node d w h cs =>
    simp [Cell.mapIds, normalGeometry, normalGeometryList_map cs d x y fn]
theorem normalGeometryList_map (cs : List Cell) (d : Dir) (x y : Nat) (fn : Nat → Nat) :
    normalGeometryList d x y (Cell.mapIdsList fn cs) = normalGeometryList d x y cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [Cell.mapIdsList, normalGeometryList, stepX, stepY, normalGeometry_map c _ _ fn,
      normalGeometryList_map cs d _ _ fn]
end


theorem prepare_own_selection {s : Snapshot} {panes windowId : Nat} (wf : WF (s.model Pane.id))
    (nonempty : panes ≠ 0) (count : paneCount s.asRead.toCell = panes) :
    prepareSelection panes s.asRead windowId = .ok s.asRead.toCell := by
  have eq := model_assign s Pane.id Pane.index []
  simp only [List.append_nil] at eq
  have wfi : WF s.asRead.toCell := by
    rw [read_model]
    simpa [eq] using wf_assignIds wf (s.leaves.map Pane.index)
  simp [prepareSelection, count, nonempty, no_floats_snapshot, trim, repair_wf wfi,
    (wfb_iff _).mpr wfi]

theorem snapshot_leaves (panes : List Nat) (f : Focus) (base : Nat) (c : Cell) (x y : Nat)
    (s : Snapshot) (hs : snapshot panes f base x y c = some s) :
    s.leaves = c.paneIds.map (fun id => ⟨id, absoluteIndex panes base id, paneMark f id⟩) := by
  induction c using Cell.induct generalizing x y s with
  | hp id sx sy =>
    cases hi : panes.idxOf? id <;> simp [snapshot, hi] at hs
    subst s
    simp [Snapshot.leaves, absoluteIndex, hi]
  | hn dir sx sy children ih =>
    have childLeaves : ∀ x y ss, snapshotList panes f base dir x y children = some ss →
        Snapshot.leavesList ss = (idsList children).map
          (fun id => ⟨id, absoluteIndex panes base id, paneMark f id⟩) := by
      clear hs
      induction children with
      | nil => intro x y ss h; cases h; rfl
      | cons child children tail =>
        intro x y ss h
        cases hf : snapshot panes f base x y child with
        | none => simp [snapshotList, hf] at h
        | some first =>
          cases hr : snapshotList panes f base dir (stepX dir x child) (stepY dir y child) children with
          | none => simp [snapshotList, hf, hr] at h
          | some rest =>
            simp [snapshotList, hf, hr] at h
            subst ss
            simp only [Snapshot.leavesList, List.flatMap_cons, List.map_append]
            rw [ih child (by simp) x y first hf, tail (fun c hm => ih c (by simp [hm])) _ _ _ hr]
    cases children with
    | nil => simp [snapshot] at hs
    | cons child children =>
      cases ht : snapshotList panes f base dir x y (child :: children) with
      | none => simp [snapshot, ht] at hs
      | some ss =>
        simp [snapshot, ht] at hs
        subst s
        rw [ids_node]
        exact childLeaves _ _ _ ht

mutual
theorem model_paneIds (s : Snapshot) (label : Pane → Nat) :
    (s.model label).paneIds = s.leaves.map label := by
  cases s with
  | pane r p => rfl
  | node d r cs =>
    simp [Snapshot.model, Snapshot.leaves, model_paneIds_list cs label]
theorem model_paneIds_list (cs : List Snapshot) (label : Pane → Nat) :
    idsList (Snapshot.modelList label cs) = (Snapshot.leavesList cs).map label := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [Snapshot.modelList, Snapshot.leavesList, model_paneIds c label, model_paneIds_list cs label]
end

mutual
theorem read_leaves (s : Snapshot) : s.asRead.leaves = s.leaves.map Pane.asRead := by
  cases s with
  | pane r p => rfl
  | node d r cs => exact read_leaves_list cs
theorem read_leaves_list (cs : List Snapshot) :
    ParsedCell.leavesList (Snapshot.asReadList cs) = (Snapshot.leavesList cs).map Pane.asRead := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [Snapshot.asReadList, ParsedCell.leavesList, Snapshot.leavesList, read_leaves c, read_leaves_list cs]
end



def paneRecord (ids : List Nat) (base : Nat) (f : Focus) (id : Nat) : Leaf :=
  (Pane.mk id (absoluteIndex ids base id) (paneMark f id)).asRead

theorem paneRecord_index (ids : List Nat) (base : Nat) (f : Focus) (id : Nat) :
    (paneRecord ids base f id).index = absoluteIndex ids base id := by
  unfold paneRecord
  cases paneMark f id <;> rfl

theorem absoluteIndex_injective {ids : List Nat} {base a b : Nat}
    (ha : a ∈ ids) (hb : b ∈ ids) (eq : absoluteIndex ids base a = absoluteIndex ids base b) :
    a = b := by
  cases hx : ids.idxOf? a with
  | none => exact False.elim ((List.idxOf?_eq_none_iff.mp hx) ha)
  | some i =>
    cases hy : ids.idxOf? b with
    | none => exact False.elim ((List.idxOf?_eq_none_iff.mp hy) hb)
    | some j =>
      have hj : i = j := by simp [absoluteIndex, hx, hy] at eq; omega
      subst j
      obtain ⟨_, h₁, _⟩ := List.idxOf?_eq_some_iff.mp hx
      obtain ⟨_, h₂, _⟩ := List.idxOf?_eq_some_iff.mp hy
      exact h₁.symm.trans h₂

theorem filterMap_eq_map_on {α β : Type} (xs : List α) (f : α → Option β) (g : α → β)
    (h : ∀ x ∈ xs, f x = some (g x)) : xs.filterMap f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem find_paneRecord {order ids : List Nat} {base : Nat} {f : Focus} {id : Nat}
    (live : order.Perm ids) (mem : id ∈ order) :
    (order.map (paneRecord ids base f)).find? (·.index == absoluteIndex ids base id) =
      some (paneRecord ids base f id) := by
  let p := fun leaf : Leaf => leaf.index == absoluteIndex ids base id
  let records := order.map (paneRecord ids base f)
  have target : paneRecord ids base f id ∈ records := List.mem_map.mpr ⟨id, mem, rfl⟩
  change records.find? p = _
  cases h : records.find? p with
  | none =>
    have bad := List.find?_eq_none.mp h _ target
    simp [p, paneRecord_index] at bad
  | some leaf =>
    have pred := List.find?_some h
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
    simp [p, paneRecord_index] at pred
    rw [absoluteIndex_injective (live.mem_iff.mp hj) (live.mem_iff.mp mem) pred]

theorem boundRecords_own {order ids : List Nat} {base : Nat} {f : Focus}
    (live : order.Perm ids) (unique : ids.Nodup) :
    let indices := order.map (absoluteIndex ids base)
    (boundRecords (order.map (paneRecord ids base f)) indices (bindPanes indices ids)).Perm
      (order.map fun id => (paneRecord ids base f id, id)) := by
  let indices := order.map (absoluteIndex ids base)
  let select := fun (p : Nat × Nat) => do
    let index ← indices[p.1]?
    let leaf ← (order.map (paneRecord ids base f)).find? (fun leaf : Leaf => leaf.index == index)
    return (leaf, p.2)
  have perm := (paneBindings (base := base) live unique).filterMap select
  dsimp only
  change (List.filterMap select (bindPanes indices ids)).Perm _
  have each (p : Nat × Nat) (hp : p ∈ order.zipIdx.map Prod.swap) :
      select p = some (paneRecord ids base f p.2, p.2) := by
    obtain ⟨pq, hm, rfl⟩ := List.mem_map.mp hp
    have look := List.mem_zipIdx_iff_getElem?.mp hm
    have keep : pq.1 ∈ order := List.mem_of_getElem? look
    have index : indices[pq.2]? = some (absoluteIndex ids base pq.1) := by simp [indices, look]
    dsimp only [select, Prod.swap]
    rw [index]
    simp only [bind, Option.bind]
    rw [find_paneRecord live keep]
    rfl
  have de := filterMap_eq_map_on _ select _ each
  rw [de] at perm
  let tag := fun id => (paneRecord ids base f id, id)
  have tags : (order.zipIdx.map Prod.swap).map (fun p => tag p.2) = order.map tag := by
    rw [List.map_map]
    change order.zipIdx.map (tag ∘ Prod.fst) = _
    rw [← List.map_map, List.zipIdx_map_fst]
  rw [tags] at perm
  exact perm

theorem paneRecord_active {_ids : List Nat} {_base : Nat} {f : Focus} {id : Nat}
    (h : (paneRecord _ids _base f id).active = some true) : id = f.active := by
  by_cases eq : id = f.active
  · exact eq
  · unfold paneRecord paneMark at h
    simp only [eq, ite_false] at h
    split at h <;> simp [Pane.asRead] at h

theorem paneRecord_last (ids : List Nat) (base : Nat) (f : Focus) (ok : f.HistoryOk) (id : Nat) :
    (paneRecord ids base f id).last = f.last.idxOf? id := by
  by_cases eq : id = f.active
  · subst id
    simp [paneRecord, paneMark, Pane.asRead, List.idxOf?_eq_none_iff.mpr ok.2]
  · cases h : f.last.idxOf? id <;> simp [paneRecord, paneMark, Pane.asRead, eq, h]

theorem adjacent_distinct (ranks : List Nat) (unique : ranks.Nodup) :
    (ranks.zip (ranks.drop 1)).all (fun (a, b) => a != b) = true := by
  induction ranks with
  | nil => rfl
  | cons a ranks ih =>
    cases ranks with
    | nil => rfl
    | cons b rest =>
      obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
      have diff : a ≠ b := fun eq => absent (eq ▸ List.mem_cons_self)
      simpa [diff] using ih tail

theorem distinctRanks_of_nodup {ranks : List Nat} (unique : ranks.Nodup) :
    distinctRanks ranks = true :=
  adjacent_distinct _ ((sortRanks_perm _ _).symm.nodup unique)

theorem paneRecord_marks_active (ids : List Nat) (base : Nat) (f : Focus) (id : Nat) :
    ((paneRecord ids base f id).active == some true) = (id == f.active) := by
  unfold paneRecord paneMark
  by_cases eq : id = f.active
  · simp [eq, Pane.asRead]
  · cases h : f.last.idxOf? id <;> simp [eq, h, Pane.asRead]

theorem active_filter_length (ids : List Nat) (active : Nat) (unique : ids.Nodup) :
    (ids.filter (· == active)).length ≤ 1 := by
  induction ids with
  | nil => simp
  | cons id ids ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp unique
    by_cases eq : id = active
    · subst id
      have empty : ids.filter (· == active) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro p h
        have ⟨hm, he⟩ := List.mem_filter.mp h
        exact absent ((by simpa using he : p = active) ▸ hm)
      simp [empty]
    · simpa [eq] using ih tail

theorem printable_has_panes {ids : List Nat} {c : Cell} (h : Printable ids c) :
    c.paneIds ≠ [] := by
  induction h with
  | pane => simp
  | @node d w h cs ne children ih =>
    cases cs with
    | nil => exact False.elim (ne rfl)
    | cons child rest =>
      simp only [ids_node, List.flatMap_cons]
      intro eq
      exact ih child (by simp) (List.append_eq_nil_iff.mp eq).1

theorem paneRecord_last_some {ids : List Nat} {base : Nat} {f : Focus} {id rank : Nat}
    (h : (paneRecord ids base f id).last = some rank) :
    f.last.idxOf? id = some rank := by
  unfold paneRecord paneMark at h
  split at h
  · simp [Pane.asRead] at h
  · cases index : f.last.idxOf? id <;> simp [Pane.asRead, index] at h ⊢
    exact h

theorem snapshot_validRanks {l : Layout} {f : Focus} {base : Nat} {s : Snapshot}
    (snapshot : prepare l f base = some s) (unique : l.root.paneIds.Nodup) :
    s.ValidRanks := by
  have printable := printable_of_snapshot _ _ _ snapshot
  have attached : l.root.paneIds ⊆ l.paneIds := (printable_iff.mp printable).2
  have leaves := snapshot_leaves l.paneIds f base l.root 0 0 s snapshot
  have records : s.asRead.leaves = l.root.paneIds.map (paneRecord l.paneIds base f) := by
    simp [read_leaves, leaves, paneRecord, List.map_map, Function.comp_def]
  unfold Snapshot.ValidRanks
  rw [records]
  refine ⟨?_, ?_, distinctRanks_of_nodup ?_, distinctRanks_of_nodup ?_⟩
  · simpa [List.filter_map, Function.comp_def, paneRecord_marks_active] using
      active_filter_length _ _ unique
  · intro eq
    exact printable_has_panes printable (List.map_eq_nil_iff.mp eq)
  · rw [List.map_map, List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact unique.imp_of_mem (fun ha hb ne eq => ne
      (absoluteIndex_injective (attached ha) (attached hb) (by
        simpa [Function.comp_def, paneRecord_index] using eq)))
  · rw [List.filterMap_map, List.nodup_iff_pairwise_ne, List.pairwise_filterMap]
    apply unique.imp
    intro a b ne x hx y hy he
    subst y
    have ha : f.last.idxOf? a = some x := paneRecord_last_some hx
    have hb : f.last.idxOf? b = some x := paneRecord_last_some hy
    obtain ⟨_, ea, _⟩ := List.idxOf?_eq_some_iff.mp ha
    obtain ⟨_, eb, _⟩ := List.idxOf?_eq_some_iff.mp hb
    exact ne (ea.symm.trans eb)

theorem read_print {l : Layout} {f : Focus} {base : Nat} {s : Snapshot} {output : String}
    (snapshot : prepare l f base = some s) (printed : printV2 l f base = some output)
    (fits : s.Fits 199) (unique : l.root.paneIds.Nodup) :
    read (bytes output) = .ok s.asRead := by
  have ranks := snapshot_validRanks snapshot unique
  have printedBytes : output = String.ofList ("{\"V\":2,\"L\":".toList ++ s.render ++ ['}']) := by
    simpa [printV2, printChars, snapshot] using printed.symm
  subst output
  simp only [read, print_bytes_no_leading_space, decode_print fits.decode, bind, Except.bind,
    interpret_own_value fits ranks]

theorem forms_agree {l : Layout} {f : Focus} {base : Nat} {s : Snapshot} {output : String}
    (wf : WF l.root) (classicFits : LayoutV1.Fits (maxDepth + 1) 0 0 l.root)
    (snapshot : prepare l f base = some s) (printed : printV2 l f base = some output)
    (fits : s.Fits 199) (unique : l.root.paneIds.Nodup) :
    (read (bytes output)).toOption.map ParsedCell.eraseMetadata =
      (LayoutV1.parse (LayoutV1.print l.root)).map (normalGeometry 0 0) := by
  rw [read_print snapshot printed fits unique, LayoutV1.parse_print wf classicFits]
  change some s.asRead.eraseMetadata = some (normalGeometry 0 0 (l.root.mapIds (fun _ => 0)))
  rw [normalGeometry_map]
  exact congrArg some (snapshot_geometry l.root l.paneIds f base 0 0 s snapshot)

theorem history_ranked {order : List Nat} {f : Focus} (unique : order.Nodup)
    (alive : f.LiveIn order) (ok : f.HistoryOk) :
    (order.filterMap fun id => (f.last.idxOf? id).map (·, id)).Perm
      (f.last.zipIdx.map Prod.swap) := by
  let survivors := order.filter (fun id => f.last.contains id)
  have perm : survivors.Perm f.last := by
    apply (List.perm_ext_iff_of_nodup (unique.filter _) ok.1).mpr
    intro id
    constructor
    · intro h
      exact List.contains_iff_mem.mp (List.mem_filter.mp h).2
    · intro h
      exact List.mem_filter.mpr ⟨alive.2 h, List.contains_iff_mem.mpr h⟩
  let withRank := fun id => (f.last.idxOf? id).map (·, id)
  have computed : order.filterMap withRank = survivors.filterMap withRank := by
    unfold survivors
    clear perm alive unique ok
    induction order with
    | nil => rfl
    | cons id order ih =>
      by_cases h : id ∈ f.last
      · have yes : f.last.contains id = true := List.contains_iff_mem.mpr h
        simp only [List.filter_cons, yes, ite_true, List.filterMap_cons, ih]
      · have no : f.last.contains id = false := by
          cases he : f.last.contains id
          · rfl
          · exact False.elim (h (List.contains_iff_mem.mp he))
        have none : withRank id = none := by simp [withRank, List.idxOf?_eq_none_iff.mpr h]
        simp only [List.filter_cons, no, Bool.false_eq_true, ite_false, List.filterMap_cons,
          none, ih]
  have tagged : f.last.filterMap withRank = f.last.zipIdx.map Prod.swap := by
    have each (p : Nat × Nat) (hp : p ∈ f.last.zipIdx) :
        (withRank ∘ Prod.fst) p = some p.swap := by
      obtain ⟨id, i⟩ := p
      obtain ⟨hi, h⟩ := List.mem_zipIdx' hp
      have rank : f.last.idxOf? id = some i := by
        rw [h]
        exact idxOf_at ok.1 hi
      simp [withRank, rank]
    calc
      _ = (f.last.zipIdx.map Prod.fst).filterMap withRank :=
        congrArg (List.filterMap withRank) (List.zipIdx_map_fst _ _).symm
      _ = _ := by rw [List.filterMap_map]; exact filterMap_eq_map_on _ _ _ each
  rw [computed, ← tagged]
  exact perm.filterMap _

theorem applyFocus_own {f : Focus} {ids order : List Nat} {base : Nat} {records : List (Leaf × Nat)}
    (unique : order.Nodup) (alive : f.LiveIn order) (ok : f.HistoryOk)
    (bound : records.Perm (order.map fun id => (paneRecord ids base f id, id))) :
    applyFocus f records = f := by
  have active : ((records.find? (fun p => p.1.active == some true)).map (·.2)).getD f.active =
      f.active := by
    cases h : records.find? (fun p => p.1.active == some true) with
    | none => rfl
    | some pair =>
      have hm := bound.mem_iff.mp (List.mem_of_find?_eq_some h)
      have mark := List.find?_some h
      obtain ⟨id, _, rfl⟩ := List.mem_map.mp hm
      exact paneRecord_active (by simpa using mark)
  let getLast := fun (p : Leaf × Nat) => p.1.last.map (·, p.2)
  have marked := bound.filterMap getLast
  have perm : (records.filterMap getLast).Perm (f.last.zipIdx.map Prod.swap) := by
    apply marked.trans
    simpa [List.filterMap_map, Function.comp_def, getLast, paneRecord_last _ _ _ ok] using
      history_ranked unique alive ok
  unfold applyFocus
  dsimp only
  rw [active, sort_ranked_pairs perm]


theorem select_own_json_of_print {l : Layout} {f : Focus} {base windowId : Nat}
    {s : Snapshot} {output : String}
    (wf : WF l.root) (snapshot : prepare l f base = some s)
    (printed : printV2 l f base = some output)
    (fits : s.Fits 199)
    (panes : l.root.paneIds.Perm l.paneIds) (unique : l.paneIds.Nodup)
    (live : f.LiveIn l.root.paneIds) (history : f.HistoryOk) :
    selectLayoutV2 l f output windowId = .ok (l, f) := by
  have leaves := snapshot_leaves l.paneIds f base l.root 0 0 s snapshot
  have ids : s.leaves.map Pane.id = l.root.paneIds := by
    simp [leaves, List.map_map, Function.comp_def]
  have indices : s.asRead.toCell.paneIds = l.root.paneIds.map (absoluteIndex l.paneIds base) := by
    rw [read_model, model_paneIds, leaves]
    simp [List.map_map, Function.comp_def]
  have records : s.asRead.leaves = l.root.paneIds.map (paneRecord l.paneIds base f) := by
    simp [read_leaves, leaves, paneRecord, List.map_map, Function.comp_def]
  have nonempty : l.paneIds ≠ [] := by
    intro h
    have member := panes.mem_iff.mp live.1
    simp [h] at member
  have count : paneCount s.asRead.toCell = l.paneIds.length := by
    rw [← length_paneIds, indices, List.length_map, panes.length_eq]
  have bindingOrder :
      (sortRanks (fun (a b : Nat × Nat) => a.1 ≤ b.1)
        (bindPanes s.asRead.toCell.paneIds l.paneIds)).map Prod.snd = s.leaves.map Pane.id := by
    rw [ids, indices]
    exact paneBinding_order panes unique
  have restoredFocus :
      applyFocus f (boundRecords s.asRead.leaves s.asRead.toCell.paneIds
        (bindPanes s.asRead.toCell.paneIds l.paneIds)) = f := by
    rw [indices, records]
    exact applyFocus_own (panes.symm.nodup unique) live history (boundRecords_own panes unique)
  have model := model_snapshot l.root l.paneIds f base 0 0 s snapshot
  have prep := prepare_own_selection (windowId := windowId) (model ▸ wf)
    (by simpa using nonempty) count
  have assigned : assign s.asRead.toCell (bindPanes s.asRead.toCell.paneIds l.paneIds) = l.root := by
    unfold assign
    rw [bindingOrder, read_model]
    simpa using congrArg Prod.fst ((model_assign s Pane.index Pane.id []).trans
      (congrArg (fun c => (c, [])) model))
  have parsed := read_print snapshot printed fits (panes.symm.nodup unique)
  simp only [selectLayoutV2, selectLayoutV2Bytes, parsed, Except.mapError,
    bind, Except.bind, apply, prep, pure, Except.pure]
  simp only [assigned, restoredFocus]
  have order : (if l.root.paneIds == l.paneIds then l.paneOrder else some l.paneIds) = l.paneOrder := by
    cases giv : l.paneOrder <;> simp [giv, Layout.paneIds, Cell.paneIds]
  rw [order]

theorem rect_fits {r : Rect} (w : 1 ≤ r.w) (h : 1 ≤ r.h)
    (wmax : r.w ≤ LayoutV1.maximum) (hmax : r.h ≤ LayoutV1.maximum)
    (x : r.x ≤ LayoutV1.maximum) (y : r.y ≤ LayoutV1.maximum) :
    (Rect.asRead r).Fits := by
  unfold LayoutV1.maximum at wmax hmax x y
  have normalize (n : Nat) (hn : n ≤ 10000) : signedOffset32 n = n := by
    simp [signedOffset32, Nat.mod_eq_of_lt (show n < 4294967296 by omega),
      show n < 2147483648 by omega]
  simp only [Rect.asRead, Geometry.Fits, normalize _ x, normalize _ y]
  omega

theorem paneMark_fits (f : Focus) (id : Nat) (bound : f.last.length ≤ 2147483648) :
    (paneMark f id).Fits := by
  unfold paneMark
  split
  · trivial
  · split
    · rename_i rank hr
      have ⟨lt, _, _⟩ := List.idxOf?_eq_some_iff.mp hr
      change rank ≤ 2147483647
      omega
    · trivial

mutual
theorem snapshot_fits (panes : List Nat) (f : Focus) (base : Nat) (c : Cell)
    (bounds : base + panes.length ≤ 2147483648) (history : f.last.length ≤ 2147483648)
    {x y budget : Nat} {s : Snapshot}
    (geometry : LayoutV1.Fits budget x y c) (wf : WF c)
    (built : snapshot panes f base x y c = some s) : s.Fits budget := by
  cases c with
  | pane id w h =>
    cases geometry with
    | pane wb hb xb yb =>
      cases hi : panes.idxOf? id with
      | none => simp [snapshot, hi] at built
      | some index =>
        simp [snapshot, hi] at built
        subst s
        have ⟨lt, _, _⟩ := List.idxOf?_eq_some_iff.mp hi
        obtain ⟨wp, hp⟩ := wf_pane_iff.mp wf
        have rank : base + index ≤ 2147483647 := by omega
        exact .pane (rect_fits wp hp wb hb xb yb) rank (paneMark_fits f id history)
  | node d w h cs =>
    cases geometry with
    | node wb hb xb yb geom =>
      obtain ⟨wp, hp⟩ := wf_sizes wf
      obtain ⟨len, children, _⟩ := wf_node_iff.mp wf
      have ne : cs.isEmpty = false := by cases cs <;> simp_all
      cases hl : snapshotList panes f base d x y cs with
      | none => simp [snapshot, ne, hl] at built
      | some kids =>
        simp [snapshot, ne, hl] at built
        subst s
        obtain ⟨length, fits⟩ := snapshotList_fits panes f base cs bounds history geom
          (fun child hm => (children child hm).1) hl
        exact .node (rect_fits wp hp wb hb xb yb) (length ▸ len) fits
theorem snapshotList_fits (panes : List Nat) (f : Focus) (base : Nat) (cs : List Cell)
    (bounds : base + panes.length ≤ 2147483648) (history : f.last.length ≤ 2147483648)
    {d : Dir} {x y budget : Nat} {ss : List Snapshot}
    (geometry : LayoutV1.FitsList budget d x y cs) (wf : ∀ c ∈ cs, WF c)
    (built : snapshotList panes f base d x y cs = some ss) :
    cs.length = ss.length ∧ ∀ s ∈ ss, s.Fits budget := by
  cases cs with
  | nil => cases built; simp
  | cons c cs =>
    cases geometry with
    | cons geom others =>
      cases hf : snapshot panes f base x y c with
      | none => simp [snapshotList, hf] at built
      | some first =>
        cases ht : snapshotList panes f base d (stepX d x c) (stepY d y c) cs with
        | none => simp [snapshotList, hf, ht] at built
        | some rest =>
          simp [snapshotList, hf, ht] at built
          subst ss
          have head := snapshot_fits panes f base c bounds history geom (wf c (by simp)) hf
          obtain ⟨len, tail⟩ := snapshotList_fits panes f base cs bounds history others
            (fun child hm => wf child (List.mem_cons_of_mem _ hm)) ht
          refine ⟨by simpa using congrArg Nat.succ len, ?_⟩
          intro child member
          rcases List.mem_cons.mp member with rfl | member
          · exact head
          · exact tail child member
end

theorem print_dispatches_json {l : Layout} {f : Focus} {base : Nat} {out : String}
    (printed : printV2 l f base = some out) : isJsonBytes (bytes out) = true := by
  cases h : prepare l f base with
  | none => simp [printV2, printChars, h] at printed
  | some s =>
    have eq : out = String.ofList ("{\"V\":2,\"L\":".toList ++ s.render ++ ['}']) := by
      simpa [printV2, printChars, h] using printed.symm
    subst out
    simp only [isJsonBytes, bytes_ofList, charsBytes_append, charsBytes_toList]
    rfl

theorem select_own_json {l : Layout} {f : Focus} {base : Nat}
    (wf : WF l.root) (geometry : LayoutV1.Fits 199 0 0 l.root)
    (bounds : base + l.paneIds.length ≤ 2147483648)
    (panes : l.root.paneIds.Perm l.paneIds) (unique : l.paneIds.Nodup)
    (live : f.LiveIn l.root.paneIds) (history : f.HistoryOk) :
    ∃ out, printV2 l f base = some out ∧
      selectLayoutStringBytes l f (bytes out) = .done l f false := by
  have attached : l.root.paneIds ⊆ l.paneIds := fun _ h => panes.mem_iff.mp h
  have ok := printable_of_wf wf attached
  obtain ⟨out, printed⟩ := Option.isSome_iff_exists.mp (printV2_isSome l f base ok)
  obtain ⟨s, snapshot⟩ := snapshot_exists f base ok 0 0
  have historyBound : f.last.length ≤ 2147483648 := by
    have sub : f.last ⊆ l.paneIds := fun _ h => attached (live.2 h)
    have len : f.last.length ≤ l.paneIds.length := history.1.length_le_of_subset sub
    omega
  have fits := snapshot_fits _ _ _ _ bounds historyBound geometry wf snapshot
  have selected := select_own_json_of_print (windowId := 0) wf snapshot printed fits panes unique live history
  refine ⟨out, printed, ?_⟩
  have accepted : selectLayoutV2Bytes l f (bytes out) = .ok (l, f) := selected
  simp [selectLayoutStringBytes, print_dispatches_json printed, accepted]

theorem refitRetained_without_manual {l : Layout} (unset : l.manual = none) :
    l.refitRetained = l := by
  simp [Layout.refitRetained, Layout.refit, unset]

theorem select_own_json_refitted {l : Layout} {f : Focus} {base : Nat}
    (wf : WF l.root) (geometry : LayoutV1.Fits 199 0 0 l.root)
    (bounds : base + l.paneIds.length ≤ 2147483648)
    (panes : l.root.paneIds.Perm l.paneIds) (unique : l.paneIds.Nodup)
    (live : f.LiveIn l.root.paneIds) (history : f.HistoryOk) :
    ∃ out, printV2 l f base = some out ∧
      (match selectLayoutStringBytes l f (bytes out) with
      | .done after focus _ => some (after.refitRetained, focus)
      | _ => none) = some
        (match l.manual with
         | none => l
         | some (w, h) => { l with root := resizeWindow 0 w h l.root }, f) := by
  obtain ⟨out, printed, selected⟩ := select_own_json wf geometry bounds panes unique live history
  refine ⟨out, printed, ?_⟩
  cases mode : l.manual <;>
    simp [selected, Layout.refitRetained, no_empty_split_of_wf wf, Layout.refit, mode]

theorem select_own_json_run (w h : Nat) (actions : List Focus.Action) (base : Nat)
    (width : 1 ≤ w) (height : 1 ≤ h)
    (safe : (Layout.init w h).RunSafe (layoutCommands actions))
    (focusSafe : Focus.FollowsPaneLists (Layout.init w h) actions) :
    let (l, f) := Focus.run w h actions
    LayoutV1.Fits 199 0 0 l.root → base + l.paneIds.length ≤ 2147483648 →
    ∃ out, printV2 l f base = some out ∧
      selectLayoutStringBytes l f (bytes out) = .done l f false ∧
      (match selectLayoutStringBytes l f (bytes out) with
      | .done after focus _ => some (after.refitRetained, focus)
      | _ => none) = some (l, f) ∧
      (match selectLayoutStringBytes l f (bytes out) with
      | .done after focus empty => printWindowV2 after.refitRetained focus base empty
      | _ => none) = some out := by
  let state := Focus.run w h actions
  dsimp only
  change LayoutV1.Fits 199 0 0 state.1.root → base + state.1.paneIds.length ≤ 2147483648 → _
  intro fits bounds
  have run : state.1 = (Layout.init w h).run (layoutCommands actions) := run_layout _ _
  have initIds : (Layout.init w h).IdsOk := by
    change GoodIds 1 [0] ∧ GoodIds 1 [0]
    simp [GoodIds]
  have wf : WF state.1.root := by
    rw [run]
    exact Layout.run_wf_of_safe _ _ (Layout.init_wf width height) safe
  have perm : state.1.root.paneIds.Perm state.1.paneIds := by
    rw [run]
    exact Layout.run_panePerm (List.Perm.refl _) initIds safe
  have unique : state.1.paneIds.Nodup := by
    rw [run]
    exact (Layout.run_idsOk _ _ initIds).2.1
  have sound : state.2.LiveIn state.1.root.paneIds ∧ state.2.HistoryOk :=
    focus_ok w h actions focusSafe
  obtain ⟨out, printed, selected⟩ := select_own_json wf fits bounds perm unique sound.1 sound.2
  have fixed : state.1.refit = state.1 := by
    rw [run]
    exact Layout.run_refit_fixed _ _ (Layout.init_wf width height) rfl safe
  have retained : state.1.refitRetained = state.1 := by
    simpa [Layout.refitRetained, no_empty_split_of_wf wf] using fixed
  have restored : selectLayoutStringBytes state.1 state.2 (bytes out) =
      .done state.1 state.2 false := selected
  refine ⟨out, printed, selected, ?_, ?_⟩
  · change (match selectLayoutStringBytes state.1 state.2 (bytes out) with
      | .done after focus _ => some (after.refitRetained, focus)
      | _ => none) = some (state.1, state.2)
    simp [restored, retained]
  · change (match selectLayoutStringBytes state.1 state.2 (bytes out) with
      | .done after focus empty => printWindowV2 after.refitRetained focus base empty
      | _ => none) = some out
    rw [restored]
    change printV2 state.1.refitRetained state.2 base = some out
    rwa [retained]

set_option Elab.async false in
example :
    let l := Layout.init 80 24
    let wire := r#"{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0,"l":0}}"#
    (match selectLayoutString l (Focus.init l) wire with
      | .done _ focus false => some (focus.active, focus.last)
      | _ => none) = some (0, [0]) := by
  decide +kernel

set_option Elab.async false in
example :
    let l := Layout.init 80 24
    let wire := r#"{"V":2,"L":{"t":"p","w":80,"h":24,"x":0,"y":0,"i":0}}"#
    (match selectLayoutString l ⟨1, []⟩ wire with
      | .done after focus false => after.root.paneIds.contains focus.active
      | _ => true) = false := by
  decide +kernel

example :
    let l : Layout := { Layout.init 3 1 with root := .node .lr 3 1 [.pane 0 1 1, .pane 0 1 1] }
    let f := Focus.init l
    let activeCount := (prepare l f 0).map fun s =>
      (s.asRead.leaves.filter (·.active == some true)).length
    (l.root.wfb, l.root.paneIds.contains f.active, f.last, activeCount) =
      (true, true, [], some 2) := by
  decide

example :
    let l : Layout := { Layout.init 1 1 with manual := some (2, 1) }
    (l.root.wfb, l.root.sx, l.refitRetained.root.sx) = (true, 1, 2) := by
  decide

end Tmuxspec.LayoutV2
