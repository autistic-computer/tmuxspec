import Tmuxspec.Server.PanesWfArrange
import Tmuxspec.Layout.IdsThm

namespace Tmuxspec.LayoutV1.PaneIds

open Cell LayoutIds LayoutV1

def countResult (r : Option Cell) : Nat := (r.map paneCount).getD 0

theorem countList_append (as bs : List Cell) :
    paneCountList (as ++ bs) = paneCountList as + paneCountList bs := by
  induction as with
  | nil => simp [paneCountList]
  | cons a as ih => simp [paneCountList, ih, Nat.add_assoc]

theorem countList_reverse (cs : List Cell) :
    paneCountList cs.reverse = paneCountList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [List.reverse_cons, countList_append, paneCountList, ih, Nat.add_comm]

mutual
theorem count_removeEmpty (c : Cell) : countResult (removeEmpty c) = paneCount c := by
  cases c with
  | pane => rfl
  | node d sx sy cs =>
    have hc := countList_removeEmpty cs
    cases hs : removeEmptyList cs <;> simp_all [removeEmpty, countResult, paneCount, paneCountList]
theorem countList_removeEmpty (cs : List Cell) :
    paneCountList (removeEmptyList cs) = paneCountList cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    have hc := count_removeEmpty c
    cases h : removeEmpty c <;>
      simp_all [removeEmptyList, countResult, paneCountList, countList_removeEmpty cs]
end

theorem count_grow (d : Dir) (n : Nat) (c : Cell) :
    paneCount (c.grow d n) = paneCount c := by
  have hc (c : Cell) : c.paneIds.length = paneCount c := by
    induction c using Cell.induct with
    | hp => rfl
    | hn d sx sy cs ih =>
      simp only [ids_node, paneCount]
      induction cs with
      | nil => rfl
      | cons c cs ht =>
        simp [paneCountList, ih c (by simp), ht (fun q hq => ih q (by simp [hq]))]
  rw [← hc, ← hc, ids_grow]

theorem countList_giveSpace (d : Dir) (n : Nat) (cs : List Cell) :
    paneCountList (giveSpace d n cs) = paneCountList cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc := count_removeEmpty c
    cases he : removeEmpty c <;> simp_all [giveSpace, paneCountList, countResult, count_grow]

theorem count_collapse (d : Dir) (sx sy : Nat) (cs : List Cell) :
    paneCount (collapse d sx sy cs) = paneCountList cs := by
  cases cs with
  | nil => rfl
  | cons c cs => cases cs <;> simp [collapse, paneCount, paneCountList]

theorem count_trimOne (fuel : Nat) (c : Cell) {r : Option Cell}
    (h : trimOne fuel c = some r) : countResult r + 1 = paneCount c := by
  induction fuel generalizing c r with
  | zero => simp [trimOne] at h
  | succ fuel ih =>
    cases c with
    | pane => cases h; rfl
    | node d sx sy cs =>
      simp only [trimOne] at h
      cases he : cs.reverse with
      | nil => simp [he] at h
      | cons c prev =>
        have hc : paneCountList cs = paneCount c + paneCountList prev := by
          rw [← countList_reverse cs, he, paneCountList]
        cases ht : trimOne fuel c with
        | none => simp [he, ht] at h
        | some result =>
          have hi := ih c ht
          cases result with
          | none =>
            simp [he, ht] at h
            subst r
            simp [countResult, paneCount, count_collapse, countList_reverse,
              countList_giveSpace, hc] at hi ⊢
            omega
          | some child =>
            simp [he, ht] at h
            subst r
            change paneCount child + 1 = paneCount c at hi
            change paneCountList ((if paneCount child = 0 then
              giveSpace d (c.sz d + 1) prev else prev).reverse ++ [child]) + 1 = paneCountList cs
            rw [countList_append, countList_reverse, paneCountList, hc]
            split <;> (try rw [countList_giveSpace]) <;> simp only [paneCountList] <;> omega

theorem count_trim (extra : Nat) (c : Cell) {r : Cell}
    (h : trim extra c = some r) : paneCount r + extra = paneCount c := by
  induction extra generalizing c with
  | zero => cases h; simp
  | succ extra ih =>
    cases he : trimOne (maxDepth + 1) c with
    | none => simp [trim, he] at h
    | some result =>
      cases result with
      | none => simp [trim, he] at h
      | some c' =>
        have ht : trim extra c' = some r := by simpa [trim, he] using h
        have hh := ih c' ht
        have hc : paneCount c' + 1 = paneCount c := count_trimOne _ _ he
        omega

theorem count_repairRoot (c : Cell) : paneCount (repairRoot c) = paneCount c := by
  cases c with
  | pane => rfl
  | node => simp only [repairRoot]; split <;> rfl

theorem count_validate (c : Cell) {r : Cell} (h : validate c = some r) :
    paneCount r = paneCount c := by
  have hc := count_removeEmpty c
  cases he : removeEmpty c with
  | none => simp [validate, he] at h
  | some c' =>
    by_cases hcheck : layoutCheck (repairRoot c') = true
    · have hv : repairRoot c' = r := by simpa [validate, he, hcheck] using h
      subst r
      exact (count_repairRoot c').trans (by simpa [he, countResult] using hc)
    · simp [validate, he, hcheck] at h

theorem count_prepare (n : Nat) (c : Cell) {r : Cell} (h : prepare n c = .done r) :
    paneCount r = n := by
  simp only [prepare] at h
  split at h
  · contradiction
  · rename_i hn
    have hle : n ≤ paneCount c := by simp at hn; omega
    split at h
    · contradiction
    · rename_i trimmed ht
      split at h
      · contradiction
      · rename_i result hv
        cases h
        have hcount := count_trim _ _ ht
        rw [count_validate _ hv]
        omega

mutual
theorem assignIds_append (c : Cell) (ids : List Nat) (h : paneCount c ≤ ids.length) :
    let result := c.assignIds ids
    result.1.paneIds ++ result.2 = ids ∧ result.2.length + paneCount c = ids.length := by
  cases c with
  | pane id sx sy =>
    cases ids with
    | nil => simp [paneCount] at h
    | cons next rest => simp [assignIds, paneCount]
  | node d sx sy cs =>
    simpa only [assignIds, ids_node, paneCount] using assignIdsList_append cs ids h
theorem assignIdsList_append (cs : List Cell) (ids : List Nat)
    (h : paneCountList cs ≤ ids.length) :
    let result := assignIdsList ids cs
    idsList result.1 ++ result.2 = ids ∧ result.2.length + paneCountList cs = ids.length := by
  cases cs with
  | nil => simp [assignIdsList, paneCountList]
  | cons c cs =>
    simp only [paneCountList] at h
    obtain ⟨ha, hl⟩ := assignIds_append c ids (by omega)
    obtain ⟨hb, hm⟩ := assignIdsList_append cs (c.assignIds ids).2 (by omega)
    change (c.assignIds ids).1.paneIds ++ idsList (assignIdsList (c.assignIds ids).2 cs).1 ++
        (assignIdsList (c.assignIds ids).2 cs).2 = ids ∧
      (assignIdsList (c.assignIds ids).2 cs).2.length + (paneCount c + paneCountList cs) = ids.length
    exact ⟨by rw [List.append_assoc, hb, ha], by omega⟩
end

theorem select_ids {s : String} {ids : List Nat} {r : Cell}
    (h : select s ids = .done r) : r.paneIds = ids := by
  simp only [select] at h
  split at h
  · contradiction
  · rename_i c hc
    split at h
    · rename_i prepared hp
      cases h
      have hcount := count_prepare ids.length c hp
      obtain ⟨ha, hl⟩ := assignIds_append prepared ids (by omega)
      have hnil : (prepared.assignIds ids).2 = [] := List.length_eq_zero_iff.mp (by omega)
      simpa [hnil] using ha
    · contradiction
    · contradiction

end Tmuxspec.LayoutV1.PaneIds

namespace Tmuxspec.Server.Panes.ArrangementIds

open Cell LayoutIds

theorem ids_spreadSizes (d : Dir) (each rest : Nat) (cs : List Cell) :
    idsList (spreadSizes d each rest cs) = idsList cs :=
  LayoutIds.ids_spreadSizes d each rest cs

theorem spreadPlan_ids {d : Dir} {size : Nat} {cs rs : List Cell}
    (h : spreadPlan d size cs = some rs) : idsList rs = idsList cs := by
  simp only [spreadPlan] at h
  split at h
  · cases h; rfl
  · split at h
    · contradiction
    · cases h; exact ids_spreadSizes _ _ _ _

@[simp] theorem ids_axisPane (d : Dir) (size cross id : Nat) :
    (axisPane d size cross id).paneIds = [id] := rfl

@[simp] theorem ids_axisNode (d : Dir) (size cross : Nat) (cs : List Cell) :
    (axisNode d size cross cs).paneIds = idsList cs := ids_node _ _ _ _

theorem arrangeLeaves_ids {d : Dir} {size cross initial : Nat} {ids : List Nat}
    {r : Cell} (h : Preset.arrangeLeaves d size cross initial ids = some r) : r.paneIds = ids := by
  simp only [Preset.arrangeLeaves] at h
  cases he : spreadPlan d size (ids.map (axisPane d initial cross)) with
  | none => simp [he] at h
  | some cs =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst r
    have hi : idsList (ids.map (axisPane d initial cross)) = ids := by
      induction ids with
      | nil => rfl
      | cons id ids ih => simp_all [List.flatMap_map]
    simpa [hi] using spreadPlan_ids he

theorem mainOther_ids {d : Dir} {cross secondary : Nat} {ids : List Nat} {r : Cell}
    (h : Preset.mainOther d cross secondary ids = some r) : r.paneIds = ids := by
  cases ids with
  | nil => exact arrangeLeaves_ids h
  | cons id ids =>
    cases ids with
    | nil => cases h; rfl
    | cons next ids => exact arrangeLeaves_ids h

theorem main_ids {d : Dir} {side : Preset.MainSide} {root : Cell} {id : Nat}
    {ids : List Nat} {opts : Preset.Options} {r : Cell}
    (h : Preset.main d side root id ids opts = some r) :
    List.Perm r.paneIds (id :: ids) := by
  simp only [Preset.main] at h
  cases he : Preset.mainOther d (max (Preset.minimumSpan ids.length) (root.sz d.flip))
    (Preset.mainSizes d (root.sz d) opts).2 ids with
  | none => simp [he] at h
  | some minor =>
    simp only [he, Option.map_some, Option.some.injEq] at h
    subst r
    cases side <;> simp [Preset.mainChildren, mainOther_ids he]

theorem gridPanes_ids (width lastWidth height : Nat) (ids : List Nat) :
    idsList (Preset.gridPanes width lastWidth height ids) = ids := by
  induction ids with
  | nil => rfl
  | cons id ids ih => cases ids <;> simp [Preset.gridPanes, ih]

theorem gridRow_ids (sx width height : Nat) (ids : List Nat) :
    (Preset.gridRow sx width height ids).paneIds = ids := by
  cases ids with
  | nil => rfl
  | cons id ids => cases ids <;> simp [Preset.gridRow, gridPanes_ids]


theorem gridRows_exact (sx width height lastHeight columns rows : Nat) (ids : List Nat)
    (covers : ids.length ≤ rows * columns) :
    idsList (Preset.gridRows sx width height lastHeight columns rows ids) = ids := by
  induction rows generalizing ids with
  | zero =>
    simp only [Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at covers
    simp [covers, Preset.gridRows]
  | succ rows ih =>
    cases ids with
    | nil => rfl
    | cons a as =>
      simp only [Preset.gridRows, List.flatMap_cons, gridRow_ids]
      have fits : ((a :: as).drop columns).length ≤ rows * columns := by
        rw [List.length_drop]
        rw [Nat.succ_mul] at covers
        omega
      change (a :: as).take columns ++ idsList _ = _
      rw [ih _ fits, List.take_append_drop]

theorem gridRows_cell_bound (sx width height lastHeight columns rows : Nat) (ids : List Nat) :
    (idsList (Preset.gridRows sx width height lastHeight columns rows ids)).length ≤ rows * columns := by
  induction rows generalizing ids with
  | zero => simp [Preset.gridRows]
  | succ rows ih =>
    cases ids with
    | nil => simp [Preset.gridRows]
    | cons i is =>
      simp only [Preset.gridRows, List.flatMap_cons, gridRow_ids, List.length_append, List.length_take,
        Nat.succ_mul]
      have tail : (List.flatMap Cell.paneIds
          (Preset.gridRows sx width height lastHeight columns rows ((i :: is).drop columns))).length ≤
          rows * columns := ih _
      have head : min columns (i :: is).length ≤ columns := Nat.min_le_left _ _
      simpa only [Nat.add_comm] using Nat.add_le_add head tail

def TiledCapacity (l : Layout) : Prop :=
  let dims := Preset.shape l.paneIds l.presetOptions
  l.paneIds.length ≤ dims.1 * dims.2

theorem grid_capacity {count maxColumns fuel rows columns : Nat}
    (enough : count ≤ rows + fuel) (positive : 0 < columns) :
    count ≤ (Preset.grid count maxColumns fuel rows columns).1 *
      (Preset.grid count maxColumns fuel rows columns).2 := by
  induction fuel generalizing rows columns with
  | zero =>
    change count ≤ rows * columns
    exact Nat.le_trans (by simpa using enough) (Nat.le_mul_of_pos_right _ positive)
  | succ fuel ih =>
    rw [Preset.grid]
    split
    · rename_i fits
      exact Nat.le_trans fits (Nat.mod_le _ _)
    · dsimp only
      by_cases add : wrap32 ((rows + 1) * columns) < count ∧ (maxColumns = 0 ∨ columns < maxColumns)
      · simpa only [ite_eq_left add] using ih (rows := rows + 1) (columns := columns + 1)
          (by omega) (by omega)
      · simpa only [ite_eq_right add] using ih (rows := rows + 1) (columns := columns)
          (by omega) positive

theorem tiled_capacity_of_count_unwrapped {l : Layout} (count : l.paneIds.length < 4294967296) :
    TiledCapacity l := by
  unfold TiledCapacity Preset.shape wrap32
  rw [Nat.mod_eq_of_lt count]
  exact grid_capacity (by omega) (by decide)

theorem tiled_capacity_full_wrap {l : Layout} (length : l.paneIds.length = 4294967296) :
    ¬ TiledCapacity l := by
  have shape : Preset.shape l.paneIds l.presetOptions = (1, 1) := by
    unfold Preset.shape
    rw [length]
    rfl
  unfold TiledCapacity
  rw [shape, length]
  decide

theorem tiled_grid_loses_ids {l : Layout} (capacity : ¬ TiledCapacity l) :
    (Preset.tiledGrid l.root l.paneIds l.presetOptions).paneIds.length < l.paneIds.length := by
  unfold TiledCapacity at capacity
  unfold Preset.tiledGrid
  cases dims : Preset.shape l.paneIds l.presetOptions with
  | mk rows columns =>
    rw [dims] at capacity
    simp only [ids_node]
    let width := Preset.gridSize l.root.sx columns
    let height := Preset.gridSize l.root.sy rows
    let last := wrap32 (height + (l.root.sy - Preset.gridSpan height rows))
    exact Nat.lt_of_le_of_lt (gridRows_cell_bound l.root.sx width height last columns rows l.paneIds)
      (Nat.lt_of_not_ge capacity)

theorem tiled_full_count_result {l : Layout} (count : l.paneIds.length = 4294967296) :
    ∃ root, Preset.tiled.select l.root l.paneIds l.presetOptions = some root ∧
      root.paneIds.length < l.paneIds.length := by
  have shape : Preset.shape l.paneIds l.presetOptions = (1, 1) := by
    unfold Preset.shape
    rw [count]
    rfl
  refine ⟨_, ?_, tiled_grid_loses_ids (tiled_capacity_full_wrap count)⟩
  cases h : l.paneIds with
  | nil => simp [h] at count
  | cons i tail =>
    cases tail with
    | nil => simp [h] at count
    | cons j js =>
      rw [h] at shape
      simp [Preset.select, shape]

theorem preset_exact {p : Preset} {l : Layout} {r : Cell}
    (same : l.paneIds.Perm l.root.paneIds)
    (capacity : p = .tiled → TiledCapacity l)
    (done : p.select l.root l.paneIds l.presetOptions = some r) :
    l.paneIds.Perm r.paneIds := by
  cases h : l.paneIds with
  | nil =>
    simp only [h, Preset.select, Option.some.injEq] at done
    exact done ▸ (h ▸ same)
  | cons i is =>
    cases is with
    | nil =>
      simp only [h, Preset.select, Option.some.injEq] at done
      exact done ▸ (h ▸ same)
    | cons j js =>
      rw [h] at done
      cases p with
      | evenHorizontal | evenVertical =>
        rw [show r.paneIds = i :: j :: js from arrangeLeaves_ids done]
      | mainHorizontal | mainHorizontalMirrored | mainVertical | mainVerticalMirrored =>
        exact (main_ids done).symm
      | tiled =>
        simp only [Preset.select] at done
        split at done
        · cases done
          have fit := capacity rfl
          unfold TiledCapacity at fit
          rw [h] at fit
          unfold Preset.tiledGrid
          cases dims : Preset.shape (i :: j :: js) l.presetOptions with
          | mk rows columns =>
            rw [dims] at fit
            rw [ids_node, gridRows_exact _ _ _ _ _ _ _ fit]
        · contradiction

theorem arranged_cells {before after : Layout} {c : Cmd} {extra : Nat}
    (listed : before.paneIds.Perm before.root.paneIds) (kind : Arrangement c)
    (capacity : c = .preset .tiled → TiledCapacity before)
    (done : before.exec c extra = .done after) :
    before.paneIds.Perm after.refit.root.paneIds := by
  rw [ids_refit]
  rcases kind with ⟨p, rfl⟩ | ⟨i, rfl⟩ | ⟨raw, rfl⟩
  · simp only [Layout.exec] at done
    split at done
    · rename_i root built
      cases done
      exact preset_exact listed (fun same => capacity (congrArg Cmd.preset same)) built
    · contradiction
  · simp only [Layout.exec] at done
    split at done
    · rename_i root spread
      cases done
      rw [spread_ids before.root spread]
      exact listed
    · contradiction
    · contradiction
  · simp only [Layout.exec] at done
    split at done
    · rename_i root chosen
      cases done
      rw [LayoutV1.PaneIds.select_ids chosen]
    · contradiction
    · contradiction

private theorem tiled_done_loses_ids {before after : Layout}
    (done : before.exec (.preset .tiled) = .done after) (overflow : ¬ TiledCapacity before) :
    after.root.paneIds.length < before.paneIds.length := by
  simp only [Layout.exec] at done
  split at done
  · rename_i root built
    cases done
    cases ids : before.paneIds with
    | nil => exact (overflow (tiled_capacity_of_count_unwrapped (by simp [ids]))).elim
    | cons i rest =>
      cases rest with
      | nil => exact (overflow (tiled_capacity_of_count_unwrapped (by simp [ids]))).elim
      | cons j rest =>
        rw [ids] at built
        simp only [Preset.select] at built
        split at built
        · cases built
          simpa only [ids] using tiled_grid_loses_ids overflow
        · contradiction
  · contradiction

end Tmuxspec.Server.Panes.ArrangementIds

namespace Tmuxspec.Server.Panes

open ArrangementIds

def TiledOverflow (mode : LayoutSelection) (g : Given) (st : State) (inv : Invocation)
    (cmd : Command) : Prop :=
  ∃ t w after,
    resolveTarget g st inv (flag cmd 't') (if mode = .select then .pane else .window) {} = .found t ∧
    targetWindow st t = some w ∧ arrangementChoice mode st cmd t w = some (.preset .tiled) ∧
    (arrangementBefore g st w).exec (.preset .tiled) = .done after ∧
    (scrollbarExtraOption g st w).isSome = true ∧
    ¬ TiledCapacity (arrangementBefore g st w)

private theorem layoutSelection_wellFormed_of_noOverflow (mode : LayoutSelection) (g : Given) {st : State}
    (inv : Invocation) (cmd : Command) (wf : WellFormed st)
    (capacity : ¬ TiledOverflow mode g st inv cmd) : WellFormed (arrangeLayout mode g st inv cmd).state := by
  unfold arrangeLayout withWindow withTarget
  cases hit : resolveTarget g st inv (flag cmd 't') (if mode = .select then .pane else .window) {} with
  | found t =>
    simp only
    cases selected : targetWindow st t with
    | none => exact wf
    | some w =>
      have ho := targetWindow_mem selected
      have saved : WellFormed (saveLayoutFor g st inv w) := (setOption_preserves _ _ _ _).wf wf
      have changed (c : Cmd) (after : Layout)
          (choice : arrangementChoice mode st cmd t w = some c)
          (kind : Arrangement c)
          (done : (arrangementBefore g st w).exec c (scrollbarExtra g st w) = .done after)
          (hsb : ¬ (scrollbarExtraOption g st w).isNone = true) :
          WellFormed (replaceWindow (saveLayoutFor g st inv w)
            (withLayout w (balanceBorder (paneBorder g st w) (arrangementBefore g st w)
              (after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)) c (scrollbarExtra g st w)) w.focus)) := by
        let before := arrangementBefore g st w
        have old := wf.windowsValid w ho
        have same : before.paneIds = w.layout.paneIds := rfl
        have order : before.paneOrder = some before.paneIds := rfl
        have sbSome : (scrollbarExtraOption g st w).isSome = true := by
          cases h : scrollbarExtraOption g st w with
          | none => exact False.elim (hsb (by simp [h]))
          | some _ => rfl
        have perm := arranged_cells (c := c) (before := before) (same.symm ▸ old.paneCells) kind
          (fun eq => by
            subst c
            apply Classical.byContradiction
            exact fun over => capacity ⟨t, w, after, hit, selected, choice, done, sbSome, over⟩) done
        let fitted := after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)
        let final := balanceBorder (paneBorder g st w) before fitted c (scrollbarExtra g st w)
        have kept := balanceBorder_ids (paneBorder g st w) before fitted c (scrollbarExtra g st w)
        have fittedIds : fitted.paneIds = after.refit.paneIds := by
          rw [refitBorder_ids, refit_ids]
        have listed := kept.1.trans (fittedIds.trans ((arrangement_order order kind done).trans same))
        have cells : final.paneIds.Perm final.root.paneIds := by
          rw [listed, kept.2]
          change w.layout.paneIds.Perm fitted.root.paneIds
          rw [ids_refitBorder]
          rw [LayoutIds.ids_refit] at perm
          exact same ▸ perm
        have valid : (withLayout w final w.focus).Valid := by
          refine ⟨?_, old.paneOrder.trans listed.symm, cells, ?_, ?_⟩
          · intro empty
            have emp := List.perm_nil.mp (empty ▸ cells)
            have oldEmpty := listed ▸ emp
            exact old.layoutHasPane (List.nil_perm.mp (oldEmpty ▸ old.paneCells))
          · exact old.activePane
          · exact ⟨old.lastPanes.1, fun id h => old.lastPanes.2 id h⟩
        apply replaceWindow_samePanes_wellFormed saved valid
        intro prior member key
        have equal := same_of_mem_nodup_map wf.windowIds member ho key
        rw [equal]
        exact List.Perm.refl _
      simp only [Id.run, Pure.pure]
      generalize eq : (if (mode == LayoutSelection.next || has cmd 'n') = true then _ else _) = choice
      have choiceEq : arrangementChoice mode st cmd t w = choice := eq
      have possible : ∀ c, choice = some c → Arrangement c := by
        rw [← eq]
        intro c hc
        repeat' first | contradiction | (cases hc; first | exact .inl ⟨_, rfl⟩ | exact .inr (.inl ⟨_, rfl⟩) | exact .inr (.inr ⟨_, rfl⟩)) | split at hc
        all_goals
          first
          | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact .inr (.inl ⟨_, rfl⟩))
          | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact .inr (.inr ⟨_, rfl⟩))
          | (obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hc; exact .inl ⟨_, rfl⟩)
      cases picked : choice with
      | none => exact saved
      | some c =>
        try dsimp only
        repeat' first
          | exact wf
          | exact saved
          | exact (arrangeJson_preserves g st inv w ho wf _ _ _ _).wf wf
          | exact (balanceOnNoop_frame g st inv w wf ho _ (scrollbarExtra g st w)).1
          | (apply changed _ _ (choiceEq.trans (by assumption)) (possible _ (by assumption)) (by assumption) (by assumption))
          | split
  | failed => dsimp only [failedTarget]; split <;> exact wf
  | fatal => exact wf

theorem layoutSelection_wellFormed (mode : LayoutSelection) (g : Given) {st : State}
    (inv : Invocation) (cmd : Command) (wf : WellFormed st) :
    WellFormed (arrangeLayout mode g st inv cmd).state ↔ ¬ TiledOverflow mode g st inv cmd := by
  refine ⟨?_, layoutSelection_wellFormed_of_noOverflow mode g inv cmd wf⟩
  intro valid overflow
  obtain ⟨t, w, after, hit, selected, choice, done, sbSome, over⟩ := overflow
  have sbNone : (scrollbarExtraOption g st w).isNone = false := by
    cases h : scrollbarExtraOption g st w with
    | none => simp [h] at sbSome
    | some _ => rfl
  let before := arrangementBefore g st w
  let fitted := after.refitBorder (paneBorder g st w) (scrollbarExtra g st w)
  let final := balanceBorder (paneBorder g st w) before fitted (.preset .tiled) (scrollbarExtra g st w)
  let updated := withLayout w final w.focus
  have built : (arrangeLayout mode g st inv cmd).state =
      replaceWindow (saveLayoutFor g st inv w) updated := by
    unfold arrangeLayout withWindow withTarget
    simp only [hit, selected, Id.run, Pure.pure]
    generalize eq : (if (mode == LayoutSelection.next || has cmd 'n') = true then _ else _) = picked
    have chosen : picked = some (.preset .tiled) := eq.symm.trans choice
    have ran : (arrangementBefore g st w).exec (.preset .tiled) (scrollbarExtra g st w) =
        .done after := done
    unfold arrangementBefore at ran
    simp only [chosen, ran, sbNone, Bool.false_eq_true, ite_false, success]
    rfl
  have savedMember : w ∈ (saveLayoutFor g st inv w).windows := targetWindow_mem selected
  have member : updated ∈ (replaceWindow (saveLayoutFor g st inv w) updated).windows :=
    List.mem_map.mpr ⟨w, savedMember, by simp [updated, withLayout]⟩
  have cells := (valid.windowsValid updated (built.symm ▸ member)).paneCells
  change final.paneIds.Perm final.root.paneIds at cells
  have len := cells.length_eq
  have ids := balanceBorder_ids (paneBorder g st w) before fitted (.preset .tiled) (scrollbarExtra g st w)
  have ordered := arrangement_order (before := before) (by rfl) (.inl ⟨.tiled, rfl⟩) done
  rw [ids.1, refitBorder_ids, ← refit_ids 0, ordered, ids.2, ids_refitBorder] at len
  exact Nat.ne_of_lt (tiled_done_loses_ids done over) len.symm

end Tmuxspec.Server.Panes
