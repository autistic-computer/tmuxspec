import Tmuxspec.Server.PanesFloatingJsonThm

namespace Tmuxspec.Server.Panes

open Tmuxspec.LayoutIds
open Tmuxspec.Parse (bytes)

theorem spreadTo_shape (d : Dir) (size : Nat) (c : Cell) (extra : Nat) :
    (c.spreadTo d size extra).shape = c.shape := by
  unfold Cell.spreadTo
  split
  · exact Cell.shape_grow _ _ _
  · exact Cell.shape_shrink _ _ _

theorem spreadSizes_shape (d : Dir) (each rest : Nat) (cs : List Cell) (extra : Nat := 0) :
    Cell.shapes (spreadSizes d each rest cs extra) = Cell.shapes cs := by
  induction cs generalizing rest with
  | nil => simp [spreadSizes]
  | cons c cs ih =>
    simp only [spreadSizes]
    split <;> simp [Cell.shapes, spreadTo_shape, ih]

theorem spreadPlan_shape {d : Dir} {size extra : Nat} {cs cs' : List Cell}
    (h : spreadPlan d size cs extra = some cs') :
    Cell.shapes cs' = Cell.shapes cs := by
  unfold spreadPlan at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · cases h; exact spreadSizes_shape d _ _ cs extra

theorem spreadCell_shape {d : Dir} {size extra : Nat} {cs cs' : List Cell}
    (h : spreadCell d size cs extra = .changed cs') :
    Cell.shapes cs' = Cell.shapes cs := by
  unfold spreadCell at h
  cases hp : spreadPlan d size cs extra with
  | none => simp [hp] at h
  | some bal =>
    simp only [hp] at h
    split at h
    · cases h
    · cases h; exact spreadPlan_shape hp

mutual
theorem spreadOut_shape {target extra : Nat} {c c' : Cell}
    (h : spreadOut target c extra = .changed c') : c'.shape = c.shape := by
  cases c with
  | pane id sx sy =>
    simp only [spreadOut] at h
    split at h <;> cases h
  | node d sx sy cs =>
    simp only [spreadOut] at h
    cases hcs : spreadOutList target cs extra with
    | missing => simp [hcs] at h
    | undefined => simp [hcs] at h
    | changed cs' =>
      simp only [hcs] at h
      cases h
      simp [Cell.shape, spreadOutList_shape hcs]
    | unchanged =>
      simp only [hcs] at h
      cases hsc : spreadCell d (pick d sx sy) cs extra with
      | changed cs' =>
        simp only [hsc] at h
        cases h
        simp [Cell.shape, spreadCell_shape hsc]
      | missing => simp [hsc] at h
      | unchanged => simp [hsc] at h
      | undefined => simp [hsc] at h
theorem spreadOutList_shape {target extra : Nat} {cs cs' : List Cell}
    (h : spreadOutList target cs extra = .changed cs') : Cell.shapes cs' = Cell.shapes cs := by
  cases cs with
  | nil => simp [spreadOutList] at h
  | cons c rest =>
    simp only [spreadOutList] at h
    cases hc : spreadOut target c extra with
    | unchanged => simp [hc] at h
    | undefined => simp [hc] at h
    | changed c' =>
      simp only [hc] at h
      cases h
      simp [Cell.shapes, spreadOut_shape hc]
    | missing =>
      simp only [hc] at h
      cases hrest : spreadOutList target rest extra with
      | changed rest' =>
        simp only [hrest] at h
        cases h
        simp [Cell.shapes, spreadOutList_shape hrest]
      | missing => simp [hrest] at h
      | unchanged => simp [hrest] at h
      | undefined => simp [hrest] at h
end

theorem refit_shape (l : Layout) : l.refit.root.shape = l.root.shape := by
  unfold Layout.refit
  cases l.manual with
  | none => rfl
  | some p => exact Cell.resizeWindow_shape p.1 p.2 l.root

theorem spreadOverflow_false_of_lt (d : Dir) (each rest : Nat) (cs : List Cell)
    (heach : each < 2147483647) (hcs : ∀ c ∈ cs, c.sz d < 2147483647) :
    spreadOverflow d each rest cs = false := by
  induction cs generalizing rest with
  | nil => rfl
  | cons c tail ih =>
    have hrest := ih (rest - 1) (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    have hrest2 := ih rest (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
    have hsz : c.sz d < 2147483647 := hcs _ (by simp)
    have hne : sub32 each (c.sz d) ≠ 2147483647 := by
      unfold sub32 wrap32
      have hm : c.sz d % 4294967296 = c.sz d := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      by_cases hle : c.sz d ≤ each
      · have heq : each + 4294967296 - c.sz d = (each - c.sz d) + 4294967296 := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    have hbf : (sub32 each (c.sz d) == 2147483647) = false := beq_eq_false_iff_ne.mpr hne
    simp only [spreadOverflow]
    split <;> simp [hbf, hrest, hrest2]

theorem spreadPlan_some_flat (d : Dir) (size cross initial : Nat) (ids : List Nat)
    (hsize : size < 2147483647) (hinit : initial < 2147483647) :
    ∃ cs', spreadPlan d size (ids.map (axisPane d initial cross)) = some cs' ∧
      Cell.shapes cs' = ids.map Shape.pane := by
  let cs := ids.map (axisPane d initial cross)
  have hsh : Cell.shapes cs = ids.map Shape.pane := by
    induction ids with
    | nil => rfl
    | cons id rest ih =>
      cases d <;> simp [cs, axisPane, Cell.shapes, Cell.shape] at ih ⊢ <;> exact ih
  unfold spreadPlan
  dsimp only
  split
  · exact ⟨cs, rfl, hsh⟩
  · have hwrapSize : wrap32 size = size := Nat.mod_eq_of_lt (by omega)
    let count := wrap32 (liveCount cs)
    let available := wrap32 size - (count - 1)
    let each := available / count
    let rest := available % count
    have heach : each < 2147483647 := by
      have hle : each ≤ available := Nat.div_le_self available count
      have hav : available ≤ size := by dsimp only [available]; rw [hwrapSize]; omega
      omega
    have hcsLt : ∀ c ∈ cs, c.sz d < 2147483647 := by
      intro c hc
      obtain ⟨id, _, rfl⟩ := List.mem_map.mp hc
      simpa [axisPane_size] using hinit
    have hov : spreadOverflow d each rest cs = false :=
      spreadOverflow_false_of_lt d each rest cs heach hcsLt
    have hov' : spreadOverflow d ((wrap32 size - (wrap32 (liveCount cs) - 1)) / wrap32 (liveCount cs))
      ((wrap32 size - (wrap32 (liveCount cs) - 1)) % wrap32 (liveCount cs)) cs = false := hov
    dsimp only [cs] at hov'
    rw [hov']
    exact ⟨spreadSizes d each rest cs, rfl, (spreadSizes_shape d each rest cs).trans hsh⟩

theorem gridPanes_ids (w lw h : Nat) (ids : List Nat) :
    idsList (Preset.gridPanes w lw h ids) = ids := by
  match ids with
  | [] => rfl
  | [id] => simp [Preset.gridPanes, idsList, ids_pane]
  | id :: next :: rest =>
    simp [Preset.gridPanes, idsList, ids_pane, gridPanes_ids w lw h (next :: rest)]

theorem gridRow_ids (sx w h : Nat) (ids : List Nat) (hne : ids ≠ []) :
    (Preset.gridRow sx w h ids).paneIds = ids := by
  match ids with
  | [] => exact absurd rfl hne
  | [id] => exact ids_pane id sx h
  | id :: next :: rest =>
    simp only [Preset.gridRow, ids_node]
    exact gridPanes_ids w _ h (id :: next :: rest)

theorem gridRows_ids (sx w h lh cols rows : Nat) (ids : List Nat)
    (hcols : 1 ≤ cols) (hcover : ids.length ≤ rows * cols) :
    idsList (Preset.gridRows sx w h lh cols rows ids) = ids := by
  induction rows generalizing ids with
  | zero =>
    cases ids with
    | nil => rfl
    | cons _ _ => simp at hcover
  | succ r ih =>
    cases ids with
    | nil => rfl
    | cons id rest =>
      simp only [Preset.gridRows, idsList, List.flatMap_cons]
      have hne : (id :: rest).take cols ≠ [] := by
        cases cols with
        | zero => omega
        | succ c => simp
      have htake := gridRow_ids sx w
        (if ((id :: rest).drop cols).isEmpty ∨ r = 0 then lh else h)
        ((id :: rest).take cols) hne
      have hdropCov : ((id :: rest).drop cols).length ≤ r * cols := by
        simp only [List.length_drop, List.length_cons] at hcover ⊢
        have hmul : (r + 1) * cols = r * cols + cols := Nat.succ_mul r cols
        omega
      have hrest : (Preset.gridRows sx w h lh cols r ((id :: rest).drop cols)).flatMap Cell.paneIds =
          (id :: rest).drop cols := ih ((id :: rest).drop cols) hdropCov
      rw [htake, hrest, List.take_append_drop]

theorem tiledGrid_ids (root : Cell) (ids : List Nat) (options : Preset.Options)
    (hfit : Preset.GridFits root ids options) :
    (Preset.tiledGrid root ids options).paneIds = ids := by
  unfold Preset.GridFits at hfit
  unfold Preset.tiledGrid
  generalize Preset.shape ids options = dims at *
  obtain ⟨rows, cols⟩ := dims
  rw [ids_node]
  exact gridRows_ids root.sx _ _ _ cols rows ids hfit.1 hfit.2.2.2.1

def PresetShapeSpec (p : Preset) (ids : List Nat) (r : Cell) : Prop :=
  match p with
  | .evenHorizontal => r.shape = .node .lr (ids.map Shape.pane)
  | .evenVertical => r.shape = .node .tb (ids.map Shape.pane)
  | .mainHorizontal =>
    match ids with
    | id0 :: id1 :: id2 :: rest =>
      r.shape = .node .tb [.pane id0, .node .lr ((id1 :: id2 :: rest).map Shape.pane)]
    | _ => True
  | .mainVertical =>
    match ids with
    | id0 :: id1 :: id2 :: rest =>
      r.shape = .node .lr [.pane id0, .node .tb ((id1 :: id2 :: rest).map Shape.pane)]
    | _ => True
  | .mainHorizontalMirrored =>
    match ids with
    | id0 :: id1 :: id2 :: rest =>
      r.shape = .node .tb [.node .lr ((id1 :: id2 :: rest).map Shape.pane), .pane id0]
    | _ => True
  | .mainVerticalMirrored =>
    match ids with
    | id0 :: id1 :: id2 :: rest =>
      r.shape = .node .lr [.node .tb ((id1 :: id2 :: rest).map Shape.pane), .pane id0]
    | _ => True
  | .tiled => True

theorem PresetShapeSpec_of_shape {p : Preset} {ids : List Nat} {r1 r2 : Cell}
    (heq : r1.shape = r2.shape) (h : PresetShapeSpec p ids r2) : PresetShapeSpec p ids r1 := by
  cases p
  · simp only [PresetShapeSpec] at h ⊢; rw [heq]; exact h
  · simp only [PresetShapeSpec] at h ⊢; rw [heq]; exact h
  · simp only [PresetShapeSpec] at h ⊢
    cases ids with
    | nil => trivial
    | cons a r0 => cases r0 with | nil => trivial | cons b r1 => cases r1 with | nil => trivial | cons c t => rw [heq]; exact h
  · simp only [PresetShapeSpec] at h ⊢
    cases ids with
    | nil => trivial
    | cons a r0 => cases r0 with | nil => trivial | cons b r1 => cases r1 with | nil => trivial | cons c t => rw [heq]; exact h
  · simp only [PresetShapeSpec] at h ⊢
    cases ids with
    | nil => trivial
    | cons a r0 => cases r0 with | nil => trivial | cons b r1 => cases r1 with | nil => trivial | cons c t => rw [heq]; exact h
  · simp only [PresetShapeSpec] at h ⊢
    cases ids with
    | nil => trivial
    | cons a r0 => cases r0 with | nil => trivial | cons b r1 => cases r1 with | nil => trivial | cons c t => rw [heq]; exact h
  · trivial

theorem preset_main_some (d : Dir) (side : Preset.MainSide) (root : Cell)
    (id0 id1 id2 : Nat) (tail : List Nat) (options : Preset.Options)
    (hcross : root.sz d.flip < 2147483647) (hn : 2 * (id1 :: id2 :: tail).length < 2147483647) :
    ∃ cs', spreadPlan d.flip (max (Preset.minimumSpan (id1 :: id2 :: tail).length) (root.sz d.flip))
        ((id1 :: id2 :: tail).map (axisPane d.flip 1 (Preset.mainSizes d (root.sz d) options).2)) = some cs' ∧
      Cell.shapes cs' = (id1 :: id2 :: tail).map Shape.pane ∧
      Preset.main d side root id0 (id1 :: id2 :: tail) options =
        some (axisNode d (wrap32 ((Preset.mainSizes d (root.sz d) options).1 +
          (Preset.mainSizes d (root.sz d) options).2 + 1))
          (max (Preset.minimumSpan (id1 :: id2 :: tail).length) (root.sz d.flip))
          (Preset.mainChildren side
            (axisPane d (Preset.mainSizes d (root.sz d) options).1
              (max (Preset.minimumSpan (id1 :: id2 :: tail).length) (root.sz d.flip)) id0)
            (axisNode d.flip (max (Preset.minimumSpan (id1 :: id2 :: tail).length) (root.sz d.flip))
              (Preset.mainSizes d (root.sz d) options).2 cs'))) := by
  have hmin : Preset.minimumSpan (id1 :: id2 :: tail).length = 2 * (id1 :: id2 :: tail).length - 1 :=
    Preset.minimumSpan_eq _ (by simp) (by omega)
  have hcrossLt : max (Preset.minimumSpan (id1 :: id2 :: tail).length) (root.sz d.flip) < 2147483647 := by
    rw [hmin]; omega
  obtain ⟨cs', hplan, hsh⟩ := spreadPlan_some_flat d.flip
    (max (Preset.minimumSpan (id1 :: id2 :: tail).length) (root.sz d.flip))
    (Preset.mainSizes d (root.sz d) options).2 1 (id1 :: id2 :: tail) hcrossLt (by omega)
  refine ⟨cs', hplan, hsh, ?_⟩
  unfold Preset.main Preset.mainOther Preset.arrangeLeaves
  dsimp only
  rw [hplan]
  rfl

theorem cell_shape_main_first (d : Dir) (w h w1 h1 w2 h2 id0 : Nat) (cs : List Cell) :
    (Cell.node d w h [Cell.pane id0 w1 h1, Cell.node d.flip w2 h2 cs]).shape =
      Shape.node d [Shape.pane id0, Shape.node d.flip (Cell.shapes cs)] := by
  rw [Cell.shape, Cell.shapes, Cell.shape, Cell.shapes, Cell.shape, Cell.shapes]

theorem cell_shape_main_last (d : Dir) (w h w1 h1 w2 h2 id0 : Nat) (cs : List Cell) :
    (Cell.node d w h [Cell.node d.flip w1 h1 cs, Cell.pane id0 w2 h2]).shape =
      Shape.node d [Shape.node d.flip (Cell.shapes cs), Shape.pane id0] := by
  rw [Cell.shape, Cell.shapes, Cell.shape, Cell.shapes, Cell.shape, Cell.shapes]

theorem preset_some_and_shape (p : Preset) (root : Cell) (ids : List Nat) (options : Preset.Options)
    (hcount : 2 ≤ ids.length) (hfit : p.Fits root ids options)
    (hx : root.sx < 2147483647) (hy : root.sy < 2147483647) (hn : 2 * ids.length < 2147483647) :
    ∃ r, p.select root ids options = some r ∧
      r.paneIds.Perm ids ∧ PresetShapeSpec p ids r := by
  cases ids with
  | nil => simp at hcount
  | cons id0 rest0 =>
    cases rest0 with
    | nil => simp at hcount
    | cons id1 rest =>
      have hids_of_flat : ∀ (cs : List Cell) (xs : List Nat),
          Cell.shapes cs = xs.map Shape.pane → idsList cs = xs := by
        intro cs xs hsh
        induction cs generalizing xs with
        | nil => cases xs <;> simp [Cell.shapes] at hsh ⊢
        | cons c cs ih =>
          cases xs with
          | nil => simp [Cell.shapes] at hsh
          | cons x xs =>
            cases c with
            | node _ _ _ _ => simp [Cell.shapes, Cell.shape] at hsh
            | pane pid _ _ =>
              simp only [Cell.shapes, Cell.shape, List.map_cons, List.cons.injEq, Shape.pane.injEq] at hsh
              obtain ⟨rfl, hrest⟩ := hsh
              simp [idsList, List.flatMap_cons, ids_pane, ih xs hrest]
      cases p with
      | evenHorizontal =>
        have hmin : Preset.minimumSpan (id0 :: id1 :: rest).length = 2 * (id0 :: id1 :: rest).length - 1 :=
          Preset.minimumSpan_eq _ (by simp) (by omega)
        have hszLt : max (Preset.minimumSpan (id0 :: id1 :: rest).length) (root.sz .lr) < 2147483647 := by
          rw [hmin]; change max _ root.sx < 2147483647; omega
        obtain ⟨cs', hplan, hsh⟩ := spreadPlan_some_flat .lr
          (max (Preset.minimumSpan (id0 :: id1 :: rest).length) (root.sz .lr))
          (root.sz Dir.lr.flip) (root.sz .lr) (id0 :: id1 :: rest) hszLt hx
        refine ⟨axisNode .lr (max (Preset.minimumSpan (id0 :: id1 :: rest).length) (root.sz .lr)) (root.sz Dir.lr.flip) cs',
          ?_, ?_, ?_⟩
        · simp only [Preset.select, Preset.even, Preset.arrangeLeaves, hplan]; rfl
        · rw [axisNode, ids_node, hids_of_flat cs' (id0 :: id1 :: rest) hsh]
        · simp only [PresetShapeSpec, axisNode, Cell.shape, hsh]
      | evenVertical =>
        have hmin : Preset.minimumSpan (id0 :: id1 :: rest).length = 2 * (id0 :: id1 :: rest).length - 1 :=
          Preset.minimumSpan_eq _ (by simp) (by omega)
        have hszLt : max (Preset.minimumSpan (id0 :: id1 :: rest).length) (root.sz .tb) < 2147483647 := by
          rw [hmin]; change max _ root.sy < 2147483647; omega
        obtain ⟨cs', hplan, hsh⟩ := spreadPlan_some_flat .tb
          (max (Preset.minimumSpan (id0 :: id1 :: rest).length) (root.sz .tb))
          (root.sz Dir.tb.flip) (root.sz .tb) (id0 :: id1 :: rest) hszLt hy
        refine ⟨axisNode .tb (max (Preset.minimumSpan (id0 :: id1 :: rest).length) (root.sz .tb)) (root.sz Dir.tb.flip) cs',
          ?_, ?_, ?_⟩
        · simp only [Preset.select, Preset.even, Preset.arrangeLeaves, hplan]; rfl
        · rw [axisNode, ids_node, hids_of_flat cs' (id0 :: id1 :: rest) hsh]
        · simp only [PresetShapeSpec, axisNode, Cell.shape, hsh]
      | mainHorizontal =>
        cases rest with
        | nil =>
          refine ⟨axisNode .tb _ _ (Preset.mainChildren .first (axisPane .tb _ _ id0) (axisPane .tb _ _ id1)),
            rfl, ?_, trivial⟩
          simp [axisNode, Preset.mainChildren, axisPane, ids_node, idsList, ids_pane]
        | cons id2 tail =>
          have htailLen : 2 * (id1 :: id2 :: tail).length < 2147483647 := by
            simp only [List.length_cons] at hn ⊢; omega
          obtain ⟨cs', _, hsh, hmain⟩ := preset_main_some .tb .first root id0 id1 id2 tail options hx htailLen
          refine ⟨_, hmain, ?_, ?_⟩
          · have hf := hids_of_flat cs' (id1 :: id2 :: tail) hsh
            simp [axisNode, Preset.mainChildren, axisPane, ids_node, idsList, ids_pane, hf]
          · simp only [PresetShapeSpec, axisNode, Preset.mainChildren, axisPane]
            rw [cell_shape_main_first .tb, hsh]; rfl
      | mainVertical =>
        cases rest with
        | nil =>
          refine ⟨axisNode .lr _ _ (Preset.mainChildren .first (axisPane .lr _ _ id0) (axisPane .lr _ _ id1)),
            rfl, ?_, trivial⟩
          simp [axisNode, Preset.mainChildren, axisPane, ids_node, idsList, ids_pane]
        | cons id2 tail =>
          have htailLen : 2 * (id1 :: id2 :: tail).length < 2147483647 := by
            simp only [List.length_cons] at hn ⊢; omega
          obtain ⟨cs', _, hsh, hmain⟩ := preset_main_some .lr .first root id0 id1 id2 tail options hy htailLen
          refine ⟨_, hmain, ?_, ?_⟩
          · have hf := hids_of_flat cs' (id1 :: id2 :: tail) hsh
            simp [axisNode, Preset.mainChildren, axisPane, ids_node, idsList, ids_pane, hf]
          · simp only [PresetShapeSpec, axisNode, Preset.mainChildren, axisPane]
            rw [cell_shape_main_first .lr, hsh]; rfl
      | mainHorizontalMirrored =>
        cases rest with
        | nil =>
          refine ⟨axisNode .tb _ _ (Preset.mainChildren .last (axisPane .tb _ _ id0) (axisPane .tb _ _ id1)),
            rfl, ?_, trivial⟩
          simp only [axisNode, Preset.mainChildren, axisPane, ids_node, idsList, List.flatMap_cons,
            List.flatMap_nil, ids_pane, List.append_nil, List.cons_append, List.nil_append]
          exact List.Perm.swap id0 id1 []
        | cons id2 tail =>
          have htailLen : 2 * (id1 :: id2 :: tail).length < 2147483647 := by
            simp only [List.length_cons] at hn ⊢; omega
          obtain ⟨cs', _, hsh, hmain⟩ := preset_main_some .tb .last root id0 id1 id2 tail options hx htailLen
          refine ⟨_, hmain, ?_, ?_⟩
          · have hf := hids_of_flat cs' (id1 :: id2 :: tail) hsh
            simp only [axisNode, Preset.mainChildren, axisPane, ids_node, idsList, List.flatMap_cons,
              List.flatMap_nil, ids_pane, List.append_nil, hf]
            exact List.perm_append_singleton id0 (id1 :: id2 :: tail)
          · simp only [PresetShapeSpec, axisNode, Preset.mainChildren, axisPane]
            rw [cell_shape_main_last .tb, hsh]; rfl
      | mainVerticalMirrored =>
        cases rest with
        | nil =>
          refine ⟨axisNode .lr _ _ (Preset.mainChildren .last (axisPane .lr _ _ id0) (axisPane .lr _ _ id1)),
            rfl, ?_, trivial⟩
          simp only [axisNode, Preset.mainChildren, axisPane, ids_node, idsList, List.flatMap_cons,
            List.flatMap_nil, ids_pane, List.append_nil, List.cons_append, List.nil_append]
          exact List.Perm.swap id0 id1 []
        | cons id2 tail =>
          have htailLen : 2 * (id1 :: id2 :: tail).length < 2147483647 := by
            simp only [List.length_cons] at hn ⊢; omega
          obtain ⟨cs', _, hsh, hmain⟩ := preset_main_some .lr .last root id0 id1 id2 tail options hy htailLen
          refine ⟨_, hmain, ?_, ?_⟩
          · have hf := hids_of_flat cs' (id1 :: id2 :: tail) hsh
            simp only [axisNode, Preset.mainChildren, axisPane, ids_node, idsList, List.flatMap_cons,
              List.flatMap_nil, ids_pane, List.append_nil, hf]
            exact List.perm_append_singleton id0 (id1 :: id2 :: tail)
          · simp only [PresetShapeSpec, axisNode, Preset.mainChildren, axisPane]
            rw [cell_shape_main_last .lr, hsh]; rfl
      | tiled =>
        obtain ⟨_, _, hgfit⟩ := hfit
        have hcond : (Preset.shape (id0 :: id1 :: rest) options).2 - 1 ≤ root.sx ∧
            (Preset.shape (id0 :: id1 :: rest) options).1 - 1 ≤ root.sy := by
          unfold Preset.GridFits at hgfit
          cases hsh : Preset.shape (id0 :: id1 :: rest) options with
          | mk r c =>
            simp only [hsh] at hgfit ⊢
            omega
        refine ⟨Preset.tiledGrid root (id0 :: id1 :: rest) options, ?_,
          by rw [tiledGrid_ids root (id0 :: id1 :: rest) options hgfit], trivial⟩
        simp [Preset.select, hcond]

theorem fromCell_owned (x y : Nat) (c : Cell) :
    (Floating.Tree.fromCell x y c).owned = c.paneIds := by
  have aux : ∀ (c : Cell) (x y : Nat), (Floating.Tree.fromCell x y c).owned = c.paneIds := by
    intro c
    induction c using Cell.induct with
    | hp id sx sy => intro x y; simp [Floating.Tree.fromCell, Floating.Tree.owned, Floating.Tree.leaves, ids_pane]
    | hn d sx sy cs ih =>
      intro x y
      rw [ids_node]
      change (Floating.Tree.leavesList (Floating.Tree.fromCells d x y cs)).map Prod.fst = idsList cs
      have auxL : ∀ (ls : List Cell) (a b : Nat),
          (∀ k ∈ ls, ∀ u v, (Floating.Tree.fromCell u v k).owned = k.paneIds) →
          (Floating.Tree.leavesList (Floating.Tree.fromCells d a b ls)).map Prod.fst = idsList ls := by
        intro ls
        induction ls with
        | nil => intro _ _ _; rfl
        | cons k ks ihk =>
          intro a b hall
          simp only [Floating.Tree.fromCells, Floating.Tree.leavesList, List.map_append, idsList, List.flatMap_cons]
          have h1 : (Floating.Tree.fromCell a b k).leaves.map Prod.fst = k.paneIds := hall k (by simp) a b
          have h2 := ihk (stepX d a k) (stepY d b k) (fun z hz => hall z (List.mem_cons_of_mem _ hz))
          rw [h1, h2]
      exact auxL cs x y ih
  exact aux c x y

theorem fromCell_bounded (x y : Nat) (c : Cell) : (Floating.Tree.fromCell x y c).Bounded := by
  intro p hp hfl
  have aux : ∀ (c : Cell) (x y : Nat) (p : Nat × Rect × Bool),
      p ∈ (Floating.Tree.fromCell x y c).leaves → p.2.2 = false := by
    intro c
    induction c using Cell.induct with
    | hp id sx sy =>
      intro x y p hp
      simp only [Floating.Tree.fromCell, Floating.Tree.leaves, List.mem_singleton] at hp
      subst hp; rfl
    | hn d sx sy cs ih =>
      intro x y p hp
      have auxL : ∀ (ls : List Cell) (a b : Nat),
          (∀ k ∈ ls, ∀ u v q, q ∈ (Floating.Tree.fromCell u v k).leaves → q.2.2 = false) →
          p ∈ Floating.Tree.leavesList (Floating.Tree.fromCells d a b ls) → p.2.2 = false := by
        intro ls
        induction ls with
        | nil => intro _ _ _ h; cases h
        | cons k ks ihk =>
          intro a b hall h
          rcases List.mem_append.mp h with h1 | h2
          · exact hall k (by simp) a b p h1
          · exact ihk _ _ (fun z hz => hall z (List.mem_cons_of_mem _ hz)) h2
      exact auxL cs x y ih hp
  have hf := aux c x y p hp
  rw [hf] at hfl
  cases hfl

theorem floatsList_spec (paneIds : List Nat) (root : Floating.Tree) (bd : root.Bounded) :
    let floats := paneIds.filterMap fun id =>
      match root.lookup id with
      | some (r, true) => some (Floating.Tree.pane id r true)
      | _ => none
    Floating.Tree.tilesList floats = [] ∧
      floats.filter Floating.Tree.tiled = [] ∧
      (Floating.Tree.leavesList floats).map Prod.fst = paneIds.filter root.isFloat ∧
      (∀ p ∈ Floating.Tree.leavesList floats, p.2.2 = true → Floating.FloatSize p.2.1) ∧
      (∀ x ∈ floats, x.tiled = false) := by
  induction paneIds with
  | nil => exact ⟨rfl, rfl, rfl, (fun _ h _ => by cases h), (fun _ h => by cases h)⟩
  | cons id rest ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    simp only [List.filterMap_cons, List.filter_cons]
    cases hlu : root.lookup id with
    | none =>
      have hfl : root.isFloat id = false := by simp [Floating.Tree.isFloat, hlu]
      simp only [hfl, Bool.false_eq_true, ite_false]
      exact ⟨h1, h2, h3, h4, h5⟩
    | some pair =>
      obtain ⟨r, fl⟩ := pair
      cases fl with
      | false =>
        have hfl : root.isFloat id = false := by simp [Floating.Tree.isFloat, hlu]
        simp only [hfl, Bool.false_eq_true, ite_false]
        exact ⟨h1, h2, h3, h4, h5⟩
      | true =>
        have hfl : root.isFloat id = true := by simp [Floating.Tree.isFloat, hlu]
        have hsz : Floating.FloatSize r := Floating.Tree.lookup_bounded bd hlu
        simp only [hfl, ite_true, Floating.Tree.tilesList, Floating.Tree.tiles, Option.toList_none,
          List.nil_append, List.filter_cons, Floating.Tree.tiled, Option.isSome_none,
          Bool.false_eq_true, ite_false, Floating.Tree.leavesList, Floating.Tree.leaves,
          List.singleton_append, List.map_cons, List.mem_cons]
        refine ⟨h1, h2, congrArg (id :: ·) h3, ?_, ?_⟩
        · intro p hp hpfl
          rcases hp with rfl | hp
          · exact hsz
          · exact h4 p hp hpfl
        · intro x hx
          rcases hx with rfl | hx
          · rfl
          · exact h5 x hx

theorem appendLayoutFloats_spec (cell : Cell) (paneIds : List Nat) (root : Floating.Tree)
    (hwf : WF cell) (hcellIds : cell.paneIds.Perm (paneIds.filter (fun id => !root.isFloat id)))
    (bd : root.Bounded) (nd : paneIds.Nodup) :
    let floats := paneIds.filterMap fun id =>
      match root.lookup id with
      | some (r, true) => some (Floating.Tree.pane id r true)
      | _ => none
    let out := appendLayoutFloats (Floating.Tree.fromCell 0 0 cell) floats
    out.tiles = some cell ∧ out.geometryFits = true ∧ out.Bounded ∧
      out.owned.Perm paneIds ∧ out.owned.Nodup := by
  intro floats out
  obtain ⟨hfTiles, hfFilt, hfOwn, hfBd, hfNotTiled⟩ := floatsList_spec paneIds root bd
  change Floating.Tree.tilesList floats = [] at hfTiles
  change floats.filter Floating.Tree.tiled = [] at hfFilt
  change (Floating.Tree.leavesList floats).map Prod.fst = paneIds.filter root.isFloat at hfOwn
  change ∀ p ∈ Floating.Tree.leavesList floats, p.2.2 = true → Floating.FloatSize p.2.1 at hfBd
  change ∀ x ∈ floats, x.tiled = false at hfNotTiled
  have hfcTiles : (Floating.Tree.fromCell 0 0 cell).tiles = some cell := by
    rw [Floating.Tree.tiles_fromCell, LayoutV1.compat_wf hwf]
  have hfcFits : (Floating.Tree.fromCell 0 0 cell).geometryFits = true :=
    Floating.Tree.geometryFits_fromCell cell 0 0 hwf
  have hfcBd : (Floating.Tree.fromCell 0 0 cell).Bounded := fromCell_bounded 0 0 cell
  have hfcOwn : (Floating.Tree.fromCell 0 0 cell).owned.Perm (paneIds.filter (fun id => !root.isFloat id)) := by
    rw [fromCell_owned]; exact hcellIds
  have hsplitPerm : ((Floating.Tree.fromCell 0 0 cell).owned ++ paneIds.filter root.isFloat).Perm paneIds := by
    have h := perm_filter_partition (fun id => !root.isFloat id) paneIds
    have h' : (paneIds.filter (fun id => !root.isFloat id) ++ paneIds.filter root.isFloat).Perm paneIds := by
      simpa [Bool.not_not] using h
    exact (hfcOwn.append (List.Perm.refl _)).trans h'
  dsimp only [out, appendLayoutFloats]
  cases hempty : floats.isEmpty with
  | true =>
    simp only [ite_true]
    have hfnil : floats = [] := List.isEmpty_iff.mp hempty
    have hflNil : paneIds.filter root.isFloat = [] := by
      rw [← hfOwn, hfnil]; rfl
    have hownPerm : (Floating.Tree.fromCell 0 0 cell).owned.Perm paneIds := by
      simpa [hflNil] using hsplitPerm
    exact ⟨hfcTiles, hfcFits, hfcBd, hownPerm, hownPerm.nodup_iff.mpr nd⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have tilesList_append : ∀ xs ys, Floating.Tree.tilesList (xs ++ ys) =
        Floating.Tree.tilesList xs ++ Floating.Tree.tilesList ys := by
      intro xs ys
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [Floating.Tree.tilesList, ih, List.append_assoc]
    have leavesList_append : ∀ xs ys, Floating.Tree.leavesList (xs ++ ys) =
        Floating.Tree.leavesList xs ++ Floating.Tree.leavesList ys := by
      intro xs ys
      induction xs with
      | nil => rfl
      | cons x xs ih => simp [Floating.Tree.leavesList, ih, List.append_assoc]
    cases cell with
    | pane pid sx sy =>
      simp only [Floating.Tree.fromCell]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [Floating.Tree.tiles, Floating.Tree.tilesList, hfTiles]
      · simp only [Floating.Tree.geometryFits, List.filter_cons, Floating.Tree.tiled,
          Floating.Tree.tiles, Bool.false_eq_true, ite_false, Option.isSome_some, ite_true, hfFilt,
          List.isEmpty_cons, Bool.false_or, List.foldl_cons, List.foldl_nil, Floating.Tree.geometry,
          Floating.dimension, pick, Dir.flip, Bool.and_eq_true, beq_iff_eq]
        refine ⟨by omega, (Floating.childrenGeometryFits_iff _ _ _).mpr ?_⟩
        intro c hc hct
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact ⟨rfl, rfl⟩
        · rw [hfNotTiled c hmem] at hct; cases hct
      · intro p hp hfl
        simp only [Floating.Tree.leaves, Floating.Tree.leavesList, List.mem_append,
          List.mem_singleton] at hp
        rcases hp with rfl | hmem
        · cases hfl
        · exact hfBd p hmem hfl
      · have hown : (Floating.Tree.node .tb ⟨0, 0, sx, sy⟩ (Floating.Tree.pane pid ⟨0, 0, sx, sy⟩ false :: floats)).owned =
            (Floating.Tree.fromCell 0 0 (.pane pid sx sy)).owned ++ paneIds.filter root.isFloat := by
          simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.leavesList,
            Floating.Tree.fromCell, List.singleton_append, List.map_cons, List.map_nil, hfOwn]
        rw [hown]
        exact hsplitPerm
      · have hown : (Floating.Tree.node .tb ⟨0, 0, sx, sy⟩ (Floating.Tree.pane pid ⟨0, 0, sx, sy⟩ false :: floats)).owned =
            (Floating.Tree.fromCell 0 0 (.pane pid sx sy)).owned ++ paneIds.filter root.isFloat := by
          simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.leavesList,
            Floating.Tree.fromCell, List.singleton_append, List.map_cons, List.map_nil, hfOwn]
        rw [hown]
        exact hsplitPerm.nodup_iff.mpr nd
    | node d sx sy cs =>
      simp only [Floating.Tree.fromCell]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Floating.Tree.tiles, tilesList_append, hfTiles, List.append_nil]
        simpa [Floating.Tree.fromCell, Floating.Tree.tiles] using hfcTiles
      · simp only [Floating.Tree.geometryFits, List.filter_append, hfFilt, List.append_nil]
        simp only [Floating.Tree.fromCell, Floating.Tree.geometryFits] at hfcFits
        rcases Bool.or_eq_true_iff.mp hfcFits with hem | hok
        · exact Bool.or_eq_true_iff.mpr (.inl hem)
        · obtain ⟨hspan, hkids⟩ := Bool.and_eq_true_iff.mp hok
          have hkids' := (Floating.childrenGeometryFits_iff _ _ _).mp hkids
          refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨hspan,
            (Floating.childrenGeometryFits_iff _ _ _).mpr ?_⟩))
          intro c hc hct
          rcases List.mem_append.mp hc with h1 | h2
          · exact hkids' c h1 hct
          · rw [hfNotTiled c h2] at hct; cases hct
      · intro p hp hfl
        simp only [Floating.Tree.leaves, leavesList_append, List.mem_append] at hp
        rcases hp with h1 | h2
        · exact hfcBd p h1 hfl
        · exact hfBd p h2 hfl
      · have hown : (Floating.Tree.node d ⟨0, 0, sx, sy⟩ (Floating.Tree.fromCells d 0 0 cs ++ floats)).owned =
            (Floating.Tree.fromCell 0 0 (.node d sx sy cs)).owned ++ paneIds.filter root.isFloat := by
          simp only [Floating.Tree.owned, Floating.Tree.leaves, leavesList_append,
            Floating.Tree.fromCell, List.map_append, hfOwn]
        rw [hown]
        exact hsplitPerm
      · have hown : (Floating.Tree.node d ⟨0, 0, sx, sy⟩ (Floating.Tree.fromCells d 0 0 cs ++ floats)).owned =
            (Floating.Tree.fromCell 0 0 (.node d sx sy cs)).owned ++ paneIds.filter root.isFloat := by
          simp only [Floating.Tree.owned, Floating.Tree.leaves, leavesList_append,
            Floating.Tree.fromCell, List.map_append, hfOwn]
        rw [hown]
        exact hsplitPerm.nodup_iff.mpr nd

theorem fromCells_flat_leaves (d : Dir) (x y : Nat) (cs : List Cell) (xs : List Nat)
    (hsh : Cell.shapes cs = xs.map Shape.pane) :
    ∃ rs : List (Nat × Rect),
      Floating.Tree.fromCells d x y cs = rs.map (fun (id, r) => Floating.Tree.pane id r false) ∧
      rs.map Prod.fst = xs := by
  induction cs generalizing x y xs with
  | nil =>
    cases xs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons _ _ => simp [Cell.shapes] at hsh
  | cons c rest ih =>
    cases xs with
    | nil => simp [Cell.shapes] at hsh
    | cons a as =>
      cases c with
      | node _ _ _ _ => simp [Cell.shapes, Cell.shape] at hsh
      | pane pid w h =>
        simp only [Cell.shapes, Cell.shape, List.map_cons, List.cons.injEq, Shape.pane.injEq] at hsh
        obtain ⟨rfl, hrest⟩ := hsh
        obtain ⟨rs, hfc, hfst⟩ := ih (stepX d x (.pane pid w h)) (stepY d y (.pane pid w h)) as hrest
        exact ⟨(pid, ⟨x, y, w, h⟩) :: rs, by simp [Floating.Tree.fromCells, Floating.Tree.fromCell, hfc],
          by simp [hfst]⟩

theorem interleaveLayoutFloats_spec (paneIds : List Nat) (root : Floating.Tree)
    (rs : List (Nat × Rect)) (skip : Option Nat)
    (bd : root.Bounded) (nd : paneIds.Nodup)
    (hskip : ∀ s, skip = some s → root.isFloat s = false)
    (hrs : rs.map Prod.fst = (paneIds.filter (fun id => !root.isFloat id)).filter (fun id => some id != skip)) :
    let children := rs.map (fun (id, r) => Floating.Tree.pane id r false)
    let out := interleaveLayoutFloats paneIds root children skip
    Floating.Tree.tilesList out = Floating.Tree.tilesList children ∧
      out.filter Floating.Tree.tiled = children ∧
      (∀ c ∈ out, c.tiled = true → c ∈ children) ∧
      (Floating.Tree.leavesList out).map Prod.fst = paneIds.filter (fun id => some id != skip) ∧
      (∀ p ∈ Floating.Tree.leavesList out, p.2.2 = true → Floating.FloatSize p.2.1) := by
  intro children out
  have hfind : ∀ (ls : List (Nat × Rect)) (id : Nat) (r : Rect),
      (ls.map Prod.fst).Nodup → (id, r) ∈ ls →
      (ls.map (fun (k, g) => Floating.Tree.pane k g false)).find?
        (fun child => match child with | .pane pid _ false => pid == id | _ => false) =
        some (.pane id r false) := by
    intro ls id r hnd hmem
    induction ls with
    | nil => cases hmem
    | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.map_cons, List.find?_cons]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · simp
      · have hne : p.1 ≠ id := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨(id, r), hrest, rfl⟩)
        have hbf : (p.1 == id) = false := beq_eq_false_iff_ne.mpr hne
        simp [hbf, ih hnd.2 hrest]
  have hrsNd : (rs.map Prod.fst).Nodup := by
    rw [hrs]; exact (nd.filter _).filter _
  have haux : ∀ (ps : List Nat) (qs : List (Nat × Rect)),
      ps.Nodup →
      (∀ x ∈ qs, x.1 ∈ ps → (x.1, x.2) ∈ rs) →
      qs.map Prod.fst = (ps.filter (fun id => !root.isFloat id)).filter (fun id => some id != skip) →
      let ch := qs.map (fun (id, r) => Floating.Tree.pane id r false)
      let res := ps.filterMap fun id =>
        if some id == skip then none
        else match root.lookup id with
          | some (r, true) => some (.pane id r true)
          | _ => children.find? fun child =>
            match child with | .pane pid _ false => pid == id | _ => false
      Floating.Tree.tilesList res = Floating.Tree.tilesList ch ∧
        res.filter Floating.Tree.tiled = ch ∧
        (∀ c ∈ res, c.tiled = true → c ∈ ch) ∧
        (Floating.Tree.leavesList res).map Prod.fst = ps.filter (fun id => some id != skip) ∧
        (∀ p ∈ Floating.Tree.leavesList res, p.2.2 = true → Floating.FloatSize p.2.1) := by
    intro ps
    induction ps with
    | nil =>
      intro qs _ _ hq
      cases qs with
      | nil => exact ⟨rfl, rfl, (fun _ h _ => by cases h), rfl, (fun _ h _ => by cases h)⟩
      | cons _ _ => simp at hq
    | cons id rest ih =>
      intro qs hndPs hsub hq
      obtain ⟨hidNot, hndRest⟩ := List.nodup_cons.mp hndPs
      by_cases hs : (some id == skip) = true
      · have hne : (some id != skip) = false := by simp [bne, hs]
        have hq' : qs.map Prod.fst = (rest.filter (fun id => !root.isFloat id)).filter (fun id => some id != skip) := by
          cases hfl : root.isFloat id with
          | true =>
            simp only [List.filter_cons, hfl, Bool.not_true, Bool.false_eq_true, ite_false] at hq
            exact hq
          | false =>
            simp only [List.filter_cons, hfl, Bool.not_false, ite_true, hne, Bool.false_eq_true, ite_false] at hq
            exact hq
        obtain ⟨r1, r2, r3, r4, r5⟩ := ih qs hndRest
          (fun x hx hmem => hsub x hx (List.mem_cons_of_mem _ hmem)) hq'
        simp only [List.filterMap_cons, hs, ite_true, List.filter_cons, hne, Bool.false_eq_true, ite_false]
        exact ⟨r1, r2, r3, r4, r5⟩
      · have hne : (some id != skip) = true := by simp [bne, hs]
        have hbf : (some id == skip) = false := by
          cases h : (some id == skip) with
          | true => exact absurd h hs
          | false => rfl
        cases hlu : root.lookup id with
        | some pair =>
          obtain ⟨r, fl⟩ := pair
          cases fl with
          | true =>
            have hfl : root.isFloat id = true := by simp [Floating.Tree.isFloat, hlu]
            have hsz : Floating.FloatSize r := Floating.Tree.lookup_bounded bd hlu
            have hq' : qs.map Prod.fst = (rest.filter (fun id => !root.isFloat id)).filter (fun id => some id != skip) := by
              simp only [List.filter_cons, hfl, Bool.not_true, Bool.false_eq_true, ite_false] at hq
              exact hq
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih qs hndRest
              (fun x hx hmem => hsub x hx (List.mem_cons_of_mem _ hmem)) hq'
            simp only [List.filterMap_cons, hbf, Bool.false_eq_true, ite_false, hlu,
              Floating.Tree.tilesList, Floating.Tree.tiles, Option.toList_none, List.nil_append,
              List.filter_cons, Floating.Tree.tiled, Option.isSome_none, ite_false,
              Floating.Tree.leavesList, Floating.Tree.leaves, List.singleton_append, List.map_cons,
              hne, ite_true]
            refine ⟨r1, r2, ?_, congrArg (id :: ·) r4, ?_⟩
            · intro c hc hct
              rcases List.mem_cons.mp hc with rfl | hmem
              · simp [Floating.Tree.tiled, Floating.Tree.tiles] at hct
              · exact r3 c hmem hct
            · intro p hp hpfl
              rcases List.mem_cons.mp hp with rfl | hmem
              · exact hsz
              · exact r5 p hmem hpfl
          | false =>
            have hfl : root.isFloat id = false := by simp [Floating.Tree.isFloat, hlu]
            cases qs with
            | nil =>
              simp only [List.map_nil, List.filter_cons, hfl, Bool.not_false, ite_true, hne] at hq
              cases hq
            | cons q qs' =>
              simp only [List.map_cons, List.filter_cons, hfl, Bool.not_false, ite_true, hne,
                List.cons.injEq] at hq
              obtain ⟨hqFst, hqRest⟩ := hq
              have hqMem : (id, q.2) ∈ rs := by
                have := hsub q (by simp) (by rw [hqFst]; simp)
                simpa [hqFst] using this
              have hfound : children.find? (fun child =>
                  match child with | .pane pid _ false => pid == id | _ => false) = some (.pane id q.2 false) :=
                hfind rs id q.2 hrsNd hqMem
              obtain ⟨r1, r2, r3, r4, r5⟩ := ih qs' hndRest
                (fun x hx hmem => hsub x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hmem)) hqRest
              simp only [List.filterMap_cons, hbf, Bool.false_eq_true, ite_false, hlu, hfound,
                List.map_cons, hqFst, Floating.Tree.tilesList, Floating.Tree.tiles, List.filter_cons,
                Floating.Tree.tiled, Option.isSome_some, ite_true, Floating.Tree.leavesList,
                Floating.Tree.leaves, List.singleton_append, hne]
              refine ⟨by simp only [Option.toList_some, List.singleton_append, r1], congrArg (_ :: ·) r2, ?_, congrArg (id :: ·) r4, ?_⟩
              · intro c hc hct
                rcases List.mem_cons.mp hc with rfl | hmem
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (r3 c hmem hct)
              · intro p hp hpfl
                rcases List.mem_cons.mp hp with rfl | hmem
                · cases hpfl
                · exact r5 p hmem hpfl
        | none =>
          have hfl : root.isFloat id = false := by simp [Floating.Tree.isFloat, hlu]
          cases qs with
          | nil =>
            simp only [List.map_nil, List.filter_cons, hfl, Bool.not_false, ite_true, hne] at hq
            cases hq
          | cons q qs' =>
            simp only [List.map_cons, List.filter_cons, hfl, Bool.not_false, ite_true, hne,
              List.cons.injEq] at hq
            obtain ⟨hqFst, hqRest⟩ := hq
            have hqMem : (id, q.2) ∈ rs := by
              have := hsub q (by simp) (by rw [hqFst]; simp)
              simpa [hqFst] using this
            have hfound : children.find? (fun child =>
                match child with | .pane pid _ false => pid == id | _ => false) = some (.pane id q.2 false) :=
              hfind rs id q.2 hrsNd hqMem
            obtain ⟨r1, r2, r3, r4, r5⟩ := ih qs' hndRest
              (fun x hx hmem => hsub x (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hmem)) hqRest
            simp only [List.filterMap_cons, hbf, Bool.false_eq_true, ite_false, hlu, hfound,
              List.map_cons, hqFst, Floating.Tree.tilesList, Floating.Tree.tiles, List.filter_cons,
              Floating.Tree.tiled, Option.isSome_some, ite_true, Floating.Tree.leavesList,
              Floating.Tree.leaves, List.singleton_append, hne]
            refine ⟨by simp only [Option.toList_some, List.singleton_append, r1], congrArg (_ :: ·) r2, ?_, congrArg (id :: ·) r4, ?_⟩
            · intro c hc hct
              rcases List.mem_cons.mp hc with rfl | hmem
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (r3 c hmem hct)
            · intro p hp hpfl
              rcases List.mem_cons.mp hp with rfl | hmem
              · cases hpfl
              · exact r5 p hmem hpfl
  exact haux paneIds rs nd (fun x hx _ => hx) hrs

theorem find_first_tiled_eq (paneIds : List Nat) (p : Nat → Bool) {a : Nat} {as : List Nat}
    (hfilt : paneIds.filter p = a :: as) : paneIds.find? p = some a := by
  induction paneIds with
  | nil => simp at hfilt
  | cons x xs ih =>
    simp only [List.filter_cons] at hfilt
    simp only [List.find?_cons]
    cases hp : p x with
    | true =>
      simp only [hp, ite_true, List.cons.injEq] at hfilt
      simp [hfilt.1]
    | false =>
      simp only [hp, Bool.false_eq_true, ite_false] at hfilt
      exact ih hfilt

theorem cell_paneIds_pos (c : Cell) (hwf : WF c) : 1 ≤ c.paneIds.length := by
  induction c using Cell.induct with
  | hp _ _ _ => simp [ids_pane]
  | hn _ _ _ ks ihk =>
    cases ks with
    | nil => have := (wf_node_iff.mp hwf).1; simp at this
    | cons k ks =>
      have hk := ihk k (by simp) ((wf_node_iff.mp hwf).2.1 k (by simp)).1
      simp only [ids_node, idsList, List.flatMap_cons, List.length_append]
      omega

theorem cell_node_paneIds_ge_two {d : Dir} {sx sy : Nat} {cs : List Cell}
    (hwf : WF (.node d sx sy cs)) : 2 ≤ (Cell.node d sx sy cs).paneIds.length := by
  cases cs with
  | nil => have := (wf_node_iff.mp hwf).1; simp at this
  | cons c1 cs1 =>
    cases cs1 with
    | nil => have := (wf_node_iff.mp hwf).1; simp at this
    | cons c2 cs2 =>
      have h1 := cell_paneIds_pos c1 ((wf_node_iff.mp hwf).2.1 c1 (by simp)).1
      have h2 := cell_paneIds_pos c2 ((wf_node_iff.mp hwf).2.1 c2 (by simp)).1
      simp only [ids_node, idsList, List.flatMap_cons, List.length_append]
      omega

theorem filter_tiled_flat_panes (rs : List (Nat × Rect)) :
    (rs.map fun (id, r) => Floating.Tree.pane id r false).filter Floating.Tree.tiled =
      rs.map fun (id, r) => Floating.Tree.pane id r false := by
  induction rs with
  | nil => rfl
  | cons _ _ ih => simp [Floating.Tree.tiled, Floating.Tree.tiles, ih]

theorem placeLayoutFloats_spec (choice : Cmd) (paneIds : List Nat) (root : Floating.Tree)
    (cell : Cell) (hwf : WF cell)
    (hcellIds : cell.paneIds.Perm (paneIds.filter (fun id => !root.isFloat id)))
    (hshape : match choice with
      | .preset p => PresetShapeSpec p (paneIds.filter (fun id => !root.isFloat id)) cell
      | _ => True)
    (bd : root.Bounded) (nd : paneIds.Nodup) :
    let out := placeLayoutFloats choice paneIds root (Floating.Tree.fromCell 0 0 cell)
    out.tiles = some cell ∧ out.geometryFits = true ∧ out.Bounded ∧
      out.owned.Perm paneIds ∧ out.owned.Nodup := by
  have happ := appendLayoutFloats_spec cell paneIds root hwf hcellIds bd nd
  have hfcTiles : (Floating.Tree.fromCell 0 0 cell).tiles = some cell := by
    rw [Floating.Tree.tiles_fromCell, LayoutV1.compat_wf hwf]
  have hfcFits : (Floating.Tree.fromCell 0 0 cell).geometryFits = true :=
    Floating.Tree.geometryFits_fromCell cell 0 0 hwf
  have hfcBd : (Floating.Tree.fromCell 0 0 cell).Bounded := fromCell_bounded 0 0 cell
  have hcellLen : cell.paneIds.length = (paneIds.filter (fun id => !root.isFloat id)).length :=
    hcellIds.length_eq
  dsimp only [placeLayoutFloats]
  cases hempty : (paneIds.filterMap fun id =>
      match root.lookup id with
      | some (r, true) => some (Floating.Tree.pane id r true)
      | _ => none).isEmpty with
  | true =>
    simp only [ite_true]
    simpa [appendLayoutFloats, hempty] using happ
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have heven : ∀ (d : Dir) (sx sy : Nat) (cs : List Cell)
        (hcell : cell = .node d sx sy cs)
        (hsh : Cell.shapes cs = (paneIds.filter (fun id => !root.isFloat id)).map Shape.pane),
        let out := Floating.Tree.node d ⟨0, 0, sx, sy⟩
          (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d 0 0 cs) none)
        out.tiles = some cell ∧ out.geometryFits = true ∧ out.Bounded ∧
          out.owned.Perm paneIds ∧ out.owned.Nodup := by
      intro d sx sy cs hcell hsh
      subst hcell
      obtain ⟨rs, hfcEq, hrsFst⟩ := fromCells_flat_leaves d 0 0 cs _ hsh
      have hrs' : rs.map Prod.fst = (paneIds.filter (fun id => !root.isFloat id)).filter (fun id => some id != none) := by
        rw [hrsFst]; symm; exact List.filter_eq_self.mpr (fun _ _ => rfl)
      obtain ⟨h1, h2, h3, h4, h5⟩ := interleaveLayoutFloats_spec paneIds root rs none bd nd
        (fun _ h => by cases h) hrs'
      rw [← hfcEq] at h1 h2 h3 h4 h5
      have hfiltNone : paneIds.filter (fun id => some id != none) = paneIds :=
        List.filter_eq_self.mpr (fun _ _ => rfl)
      rw [hfiltNone] at h4
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Floating.Tree.fromCell, Floating.Tree.tiles] at hfcTiles
        simp only [Floating.Tree.tiles, h1]
        exact hfcTiles
      · simp only [Floating.Tree.geometryFits, h2]
        simp only [Floating.Tree.fromCell, Floating.Tree.geometryFits] at hfcFits
        have hflSame : (Floating.Tree.fromCells d 0 0 cs).filter Floating.Tree.tiled =
            Floating.Tree.fromCells d 0 0 cs := by
          rw [hfcEq]; exact filter_tiled_flat_panes rs
        rw [hflSame] at hfcFits
        rcases Bool.or_eq_true_iff.mp hfcFits with hem | hok
        · exact Bool.or_eq_true_iff.mpr (.inl hem)
        · obtain ⟨hspan, hkids⟩ := Bool.and_eq_true_iff.mp hok
          have hkids' := (Floating.childrenGeometryFits_iff _ _ _).mp hkids
          refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨hspan,
            (Floating.childrenGeometryFits_iff _ _ _).mpr ?_⟩))
          intro c hc hct
          exact hkids' c (h3 c hc hct) hct
      · intro p hp hfl; exact h5 p hp hfl
      · have hown : (Floating.Tree.node d ⟨0, 0, sx, sy⟩
            (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d 0 0 cs) none)).owned = paneIds := by
          exact h4
        rw [hown]
      · have hown : (Floating.Tree.node d ⟨0, 0, sx, sy⟩
            (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d 0 0 cs) none)).owned = paneIds := by
          exact h4
        rw [hown]; exact nd
    have hmainFirst : ∀ (d d2 : Dir) (sx sy sx2 sy2 w1 h1 id0 : Nat) (others : List Cell)
        (id1 id2 : Nat) (tail : List Nat)
        (hfilt : paneIds.filter (fun id => !root.isFloat id) = id0 :: id1 :: id2 :: tail)
        (hcell : cell = .node d sx sy [.pane id0 w1 h1, .node d2 sx2 sy2 others])
        (hsh : Cell.shapes others = (id1 :: id2 :: tail).map Shape.pane),
        let firstTiled := paneIds.find? (fun id => !root.isFloat id)
        let cmain := Floating.Tree.pane id0 ⟨0, 0, w1, h1⟩ false
        let x2 := stepX d 0 (.pane id0 w1 h1)
        let y2 := stepY d 0 (.pane id0 w1 h1)
        let out := Floating.Tree.node d ⟨0, 0, sx, sy⟩
          [cmain, Floating.Tree.node d2 ⟨x2, y2, sx2, sy2⟩
            (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d2 x2 y2 others) firstTiled)]
        out.tiles = some cell ∧ out.geometryFits = true ∧ out.Bounded ∧
          out.owned.Perm paneIds ∧ out.owned.Nodup := by
      intro d d2 sx sy sx2 sy2 w1 h1 id0 others id1 id2 tail hfilt hcell hsh
      subst hcell
      have hfirst : paneIds.find? (fun id => !root.isFloat id) = some id0 :=
        find_first_tiled_eq paneIds _ hfilt
      have hid0InFilt : id0 ∈ paneIds.filter (fun id => !root.isFloat id) := by rw [hfilt]; simp
      have hid0Mem : id0 ∈ paneIds := (List.mem_filter.mp hid0InFilt).1
      have hid0NotFl : root.isFloat id0 = false := by
        have := (List.mem_filter.mp hid0InFilt).2
        simpa using this
      have hndFilt : (id0 :: id1 :: id2 :: tail).Nodup := by
        rw [← hfilt]; exact nd.filter _
      have htailFilt : (paneIds.filter (fun id => !root.isFloat id)).filter (fun id => some id != some id0) =
          id1 :: id2 :: tail := by
        rw [hfilt, List.filter_cons]
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
        apply List.filter_eq_self.mpr
        intro x hx
        exact bne_iff_ne.mpr fun h => (List.nodup_cons.mp hndFilt).1 (Option.some.inj h ▸ hx)
      let x2 := stepX d 0 (.pane id0 w1 h1)
      let y2 := stepY d 0 (.pane id0 w1 h1)
      obtain ⟨rs, hfcEq, hrsFst⟩ := fromCells_flat_leaves d2 x2 y2 others _ hsh
      have hrs' : rs.map Prod.fst =
          (paneIds.filter (fun id => !root.isFloat id)).filter (fun id => some id != some id0) := by
        rw [hrsFst, htailFilt]
      obtain ⟨h1', h2', h3', h4', h5'⟩ := interleaveLayoutFloats_spec paneIds root rs (some id0) bd nd
        (fun s hs => by cases hs; exact hid0NotFl) hrs'
      rw [← hfcEq] at h1' h2' h3' h4' h5'
      have hflSame : (Floating.Tree.fromCells d2 x2 y2 others).filter Floating.Tree.tiled =
          Floating.Tree.fromCells d2 x2 y2 others := by
        rw [hfcEq]; exact filter_tiled_flat_panes rs
      have hsubTiles : (Floating.Tree.node d2 ⟨x2, y2, sx2, sy2⟩
          (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d2 x2 y2 others) (some id0))).tiles =
          (Floating.Tree.fromCell x2 y2 (.node d2 sx2 sy2 others)).tiles := by
        simp [Floating.Tree.fromCell, Floating.Tree.tiles, h1']
      have hsubFits : (Floating.Tree.node d2 ⟨x2, y2, sx2, sy2⟩
          (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d2 x2 y2 others) (some id0))).geometryFits = true := by
        have hwfSub : WF (.node d2 sx2 sy2 others) := ((wf_node_iff.mp hwf).2.1 _ (by simp)).1
        have hfcSub := Floating.Tree.geometryFits_fromCell (.node d2 sx2 sy2 others) x2 y2 hwfSub
        simp only [Floating.Tree.geometryFits, h2']
        simp only [Floating.Tree.fromCell, Floating.Tree.geometryFits, hflSame] at hfcSub
        rcases Bool.or_eq_true_iff.mp hfcSub with hem | hok
        · exact Bool.or_eq_true_iff.mpr (.inl hem)
        · obtain ⟨hspan, hkids⟩ := Bool.and_eq_true_iff.mp hok
          have hkids' := (Floating.childrenGeometryFits_iff _ _ _).mp hkids
          refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨hspan,
            (Floating.childrenGeometryFits_iff _ _ _).mpr ?_⟩))
          intro c hc hct
          exact hkids' c (h3' c hc hct) hct
      have hownPerm : (id0 :: paneIds.filter (fun id => some id != some id0)).Perm paneIds := by
        have heq : paneIds.filter (fun id => some id != some id0) = paneIds.erase id0 := by
          rw [List.Nodup.erase_eq_filter nd]
          congr 1
        rw [heq]
        exact (List.perm_cons_erase hid0Mem).symm
      dsimp only
      rw [hfirst]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Floating.Tree.fromCell, Floating.Tree.fromCells, Floating.Tree.tiles,
          Floating.Tree.tilesList] at hfcTiles
        simp only [Floating.Tree.tiles, Floating.Tree.tilesList, h1', x2, y2]
        exact hfcTiles
      · have hsubTiled : (Floating.Tree.node d2 ⟨x2, y2, sx2, sy2⟩
            (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d2 x2 y2 others) (some id0))).tiled = true := by
          have hwfSub : WF (.node d2 sx2 sy2 others) := ((wf_node_iff.mp hwf).2.1 _ (by simp)).1
          simp [Floating.Tree.tiled, hsubTiles, Floating.Tree.tiles_fromCell, LayoutV1.compat_wf hwfSub]
        have hfcSubTiled : (Floating.Tree.node d2 ⟨x2, y2, sx2, sy2⟩
            (Floating.Tree.fromCells d2 x2 y2 others)).tiled = true := by
          have hwfSub : WF (.node d2 sx2 sy2 others) := ((wf_node_iff.mp hwf).2.1 _ (by simp)).1
          change (Floating.Tree.fromCell x2 y2 (.node d2 sx2 sy2 others)).tiled = true
          simp [Floating.Tree.tiled, Floating.Tree.tiles_fromCell, LayoutV1.compat_wf hwfSub]
        have hpTiled : (Floating.Tree.pane id0 ⟨0, 0, w1, h1⟩ false).tiled = true := rfl
        have hfcSubTiled' : (Floating.Tree.node d2 ⟨stepX d 0 (.pane id0 w1 h1), stepY d 0 (.pane id0 w1 h1), sx2, sy2⟩
            (Floating.Tree.fromCells d2 (stepX d 0 (.pane id0 w1 h1)) (stepY d 0 (.pane id0 w1 h1)) others)).tiled = true :=
          hfcSubTiled
        have hsubTiled' : (Floating.Tree.node d2 ⟨stepX d 0 (.pane id0 w1 h1), stepY d 0 (.pane id0 w1 h1), sx2, sy2⟩
            (interleaveLayoutFloats paneIds root
              (Floating.Tree.fromCells d2 (stepX d 0 (.pane id0 w1 h1)) (stepY d 0 (.pane id0 w1 h1)) others)
              (some id0))).tiled = true :=
          hsubTiled
        simp only [Floating.Tree.fromCell, Floating.Tree.fromCells, Floating.Tree.geometryFits,
          List.filter_cons, List.filter_nil, hpTiled, hfcSubTiled', ite_true, List.isEmpty_cons,
          Bool.false_or, Bool.and_eq_true] at hfcFits
        obtain ⟨hspan, hkids⟩ := hfcFits
        have hkids' := (Floating.childrenGeometryFits_iff _ _ _).mp hkids
        simp only [Floating.Tree.geometryFits, List.filter_cons, List.filter_nil, hpTiled, hsubTiled',
          ite_true, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true]
        refine ⟨by simpa [Floating.Tree.geometry, x2, y2] using hspan,
          (Floating.childrenGeometryFits_iff _ _ _).mpr ?_⟩
        intro c hc hct
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact hkids' _ (by simp) hpTiled
        · exact ⟨(hkids' _ (by simp) hfcSubTiled').1, hsubFits⟩
      · intro p hp hfl
        simp only [Floating.Tree.leaves, Floating.Tree.leavesList, List.singleton_append,
          List.append_nil, List.mem_cons] at hp
        rcases hp with rfl | hmem
        · cases hfl
        · exact h5' p hmem hfl
      · have hown : (Floating.Tree.node d ⟨0, 0, sx, sy⟩
            [Floating.Tree.pane id0 ⟨0, 0, w1, h1⟩ false,
              Floating.Tree.node d2 ⟨x2, y2, sx2, sy2⟩
                (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d2 x2 y2 others) (some id0))]).owned =
            id0 :: paneIds.filter (fun id => some id != some id0) := by
          simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.leavesList,
            List.singleton_append, List.append_nil, List.map_cons, h4']
        rw [hown]; exact hownPerm
      · have hown : (Floating.Tree.node d ⟨0, 0, sx, sy⟩
            [Floating.Tree.pane id0 ⟨0, 0, w1, h1⟩ false,
              Floating.Tree.node d2 ⟨x2, y2, sx2, sy2⟩
                (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d2 x2 y2 others) (some id0))]).owned =
            id0 :: paneIds.filter (fun id => some id != some id0) := by
          simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.leavesList,
            List.singleton_append, List.append_nil, List.map_cons, h4']
        rw [hown]; exact hownPerm.nodup_iff.mpr nd
    have hmainLast : ∀ (d d1 : Dir) (sx sy sx1 sy1 w2 h2 id0 : Nat) (others : List Cell)
        (id1 id2 : Nat) (tail : List Nat)
        (hfilt : paneIds.filter (fun id => !root.isFloat id) = id0 :: id1 :: id2 :: tail)
        (hcell : cell = .node d sx sy [.node d1 sx1 sy1 others, .pane id0 w2 h2])
        (hsh : Cell.shapes others = (id1 :: id2 :: tail).map Shape.pane),
        let firstTiled := paneIds.find? (fun id => !root.isFloat id)
        let x2 := stepX d 0 (.node d1 sx1 sy1 others)
        let y2 := stepY d 0 (.node d1 sx1 sy1 others)
        let cmain := Floating.Tree.pane id0 ⟨x2, y2, w2, h2⟩ false
        let out := Floating.Tree.node d ⟨0, 0, sx, sy⟩
          [Floating.Tree.node d1 ⟨0, 0, sx1, sy1⟩
            (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d1 0 0 others) firstTiled), cmain]
        out.tiles = some cell ∧ out.geometryFits = true ∧ out.Bounded ∧
          out.owned.Perm paneIds ∧ out.owned.Nodup := by
      intro d d1 sx sy sx1 sy1 w2 h2 id0 others id1 id2 tail hfilt hcell hsh
      subst hcell
      have hfirst : paneIds.find? (fun id => !root.isFloat id) = some id0 :=
        find_first_tiled_eq paneIds _ hfilt
      have hid0InFilt : id0 ∈ paneIds.filter (fun id => !root.isFloat id) := by rw [hfilt]; simp
      have hid0Mem : id0 ∈ paneIds := (List.mem_filter.mp hid0InFilt).1
      have hid0NotFl : root.isFloat id0 = false := by
        have := (List.mem_filter.mp hid0InFilt).2
        simpa using this
      have hndFilt : (id0 :: id1 :: id2 :: tail).Nodup := by
        rw [← hfilt]; exact nd.filter _
      have htailFilt : (paneIds.filter (fun id => !root.isFloat id)).filter (fun id => some id != some id0) =
          id1 :: id2 :: tail := by
        rw [hfilt, List.filter_cons]
        simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
        apply List.filter_eq_self.mpr
        intro x hx
        exact bne_iff_ne.mpr fun h => (List.nodup_cons.mp hndFilt).1 (Option.some.inj h ▸ hx)
      let x2 := stepX d 0 (.node d1 sx1 sy1 others)
      let y2 := stepY d 0 (.node d1 sx1 sy1 others)
      obtain ⟨rs, hfcEq, hrsFst⟩ := fromCells_flat_leaves d1 0 0 others _ hsh
      have hrs' : rs.map Prod.fst =
          (paneIds.filter (fun id => !root.isFloat id)).filter (fun id => some id != some id0) := by
        rw [hrsFst, htailFilt]
      obtain ⟨h1', h2', h3', h4', h5'⟩ := interleaveLayoutFloats_spec paneIds root rs (some id0) bd nd
        (fun s hs => by cases hs; exact hid0NotFl) hrs'
      rw [← hfcEq] at h1' h2' h3' h4' h5'
      have hflSame : (Floating.Tree.fromCells d1 0 0 others).filter Floating.Tree.tiled =
          Floating.Tree.fromCells d1 0 0 others := by
        rw [hfcEq]; exact filter_tiled_flat_panes rs
      have hsubTiles : (Floating.Tree.node d1 ⟨0, 0, sx1, sy1⟩
          (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d1 0 0 others) (some id0))).tiles =
          (Floating.Tree.fromCell 0 0 (.node d1 sx1 sy1 others)).tiles := by
        simp [Floating.Tree.fromCell, Floating.Tree.tiles, h1']
      have hsubFits : (Floating.Tree.node d1 ⟨0, 0, sx1, sy1⟩
          (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d1 0 0 others) (some id0))).geometryFits = true := by
        have hwfSub : WF (.node d1 sx1 sy1 others) := ((wf_node_iff.mp hwf).2.1 _ (by simp)).1
        have hfcSub := Floating.Tree.geometryFits_fromCell (.node d1 sx1 sy1 others) 0 0 hwfSub
        simp only [Floating.Tree.geometryFits, h2']
        simp only [Floating.Tree.fromCell, Floating.Tree.geometryFits, hflSame] at hfcSub
        rcases Bool.or_eq_true_iff.mp hfcSub with hem | hok
        · exact Bool.or_eq_true_iff.mpr (.inl hem)
        · obtain ⟨hspan, hkids⟩ := Bool.and_eq_true_iff.mp hok
          have hkids' := (Floating.childrenGeometryFits_iff _ _ _).mp hkids
          refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨hspan,
            (Floating.childrenGeometryFits_iff _ _ _).mpr ?_⟩))
          intro c hc hct
          exact hkids' c (h3' c hc hct) hct
      have hownPerm : (paneIds.filter (fun id => some id != some id0) ++ [id0]).Perm paneIds := by
        have heq : paneIds.filter (fun id => some id != some id0) = paneIds.erase id0 := by
          rw [List.Nodup.erase_eq_filter nd]
          congr 1
        rw [heq]
        exact (List.perm_append_singleton id0 (paneIds.erase id0)).trans (List.perm_cons_erase hid0Mem).symm
      dsimp only
      rw [hfirst]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp only [Floating.Tree.fromCell, Floating.Tree.fromCells, Floating.Tree.tiles,
          Floating.Tree.tilesList] at hfcTiles
        simp only [Floating.Tree.tiles, Floating.Tree.tilesList, h1', x2, y2]
        exact hfcTiles
      · have hsubTiled : (Floating.Tree.node d1 ⟨0, 0, sx1, sy1⟩
            (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d1 0 0 others) (some id0))).tiled = true := by
          have hwfSub : WF (.node d1 sx1 sy1 others) := ((wf_node_iff.mp hwf).2.1 _ (by simp)).1
          simp [Floating.Tree.tiled, hsubTiles, Floating.Tree.tiles_fromCell, LayoutV1.compat_wf hwfSub]
        have hfcSubTiled : (Floating.Tree.node d1 ⟨0, 0, sx1, sy1⟩
            (Floating.Tree.fromCells d1 0 0 others)).tiled = true := by
          have hwfSub : WF (.node d1 sx1 sy1 others) := ((wf_node_iff.mp hwf).2.1 _ (by simp)).1
          change (Floating.Tree.fromCell 0 0 (.node d1 sx1 sy1 others)).tiled = true
          simp [Floating.Tree.tiled, Floating.Tree.tiles_fromCell, LayoutV1.compat_wf hwfSub]
        have hpTiled : (Floating.Tree.pane id0 ⟨x2, y2, w2, h2⟩ false).tiled = true := rfl
        simp only [Floating.Tree.fromCell, Floating.Tree.fromCells, Floating.Tree.geometryFits,
          List.filter_cons, List.filter_nil, hpTiled, hfcSubTiled, ite_true, List.isEmpty_cons,
          Bool.false_or, Bool.and_eq_true] at hfcFits
        obtain ⟨hspan, hkids⟩ := hfcFits
        have hkids' := (Floating.childrenGeometryFits_iff _ _ _).mp hkids
        simp only [Floating.Tree.geometryFits, List.filter_cons, List.filter_nil, hpTiled, hsubTiled,
          ite_true, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true]
        refine ⟨by simpa [Floating.Tree.geometry, x2, y2] using hspan,
          (Floating.childrenGeometryFits_iff _ _ _).mpr ?_⟩
        intro c hc hct
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨(hkids' _ (by simp) hfcSubTiled).1, hsubFits⟩
        · exact hkids' _ (by simp) hpTiled
      · intro p hp hfl
        simp only [Floating.Tree.leaves, Floating.Tree.leavesList, List.append_nil,
          List.mem_append, List.mem_singleton] at hp
        rcases hp with hmem | rfl
        · exact h5' p hmem hfl
        · cases hfl
      · have hown : (Floating.Tree.node d ⟨0, 0, sx, sy⟩
            [Floating.Tree.node d1 ⟨0, 0, sx1, sy1⟩
              (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d1 0 0 others) (some id0)),
             Floating.Tree.pane id0 ⟨x2, y2, w2, h2⟩ false]).owned =
            paneIds.filter (fun id => some id != some id0) ++ [id0] := by
          simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.leavesList,
            List.append_nil, List.map_append, List.map_cons, List.map_nil, h4']
        rw [hown]; exact hownPerm
      · have hown : (Floating.Tree.node d ⟨0, 0, sx, sy⟩
            [Floating.Tree.node d1 ⟨0, 0, sx1, sy1⟩
              (interleaveLayoutFloats paneIds root (Floating.Tree.fromCells d1 0 0 others) (some id0)),
             Floating.Tree.pane id0 ⟨x2, y2, w2, h2⟩ false]).owned =
            paneIds.filter (fun id => some id != some id0) ++ [id0] := by
          simp only [Floating.Tree.owned, Floating.Tree.leaves, Floating.Tree.leavesList,
            List.append_nil, List.map_append, List.map_cons, List.map_nil, h4']
        rw [hown]; exact hownPerm.nodup_iff.mpr nd
    cases choice with
    | preset p =>
      simp only [PresetShapeSpec] at hshape
      cases p with
      | evenHorizontal =>
        cases cell with
        | pane _ _ _ => simp [Cell.shape] at hshape
        | node d sx sy cs =>
          simp only [Cell.shape, Shape.node.injEq] at hshape
          obtain ⟨rfl, hcs⟩ := hshape
          exact heven .lr sx sy cs rfl hcs
      | evenVertical =>
        cases cell with
        | pane _ _ _ => simp [Cell.shape] at hshape
        | node d sx sy cs =>
          simp only [Cell.shape, Shape.node.injEq] at hshape
          obtain ⟨rfl, hcs⟩ := hshape
          exact heven .tb sx sy cs rfl hcs
      | mainHorizontal =>
        cases hfilt : paneIds.filter (fun id => !root.isFloat id) with
        | nil =>
          have hpos := cell_paneIds_pos cell hwf
          rw [hcellLen, hfilt] at hpos; simp at hpos
        | cons id0 r0 =>
          cases r0 with
          | nil =>
            cases cell with
            | pane _ _ _ => exact happ
            | node d sx sy cs =>
              have hge := cell_node_paneIds_ge_two hwf
              rw [hcellLen, hfilt] at hge; simp at hge
          | cons id1 r1 =>
            cases r1 with
            | nil =>
              cases cell with
              | pane _ _ _ => exact happ
              | node d sx sy cs =>
                cases cs with
                | nil => have := (wf_node_iff.mp hwf).1; simp at this
                | cons c1 cs1 =>
                  cases cs1 with
                  | nil => have := (wf_node_iff.mp hwf).1; simp at this
                  | cons c2 cs2 =>
                    cases cs2 with
                    | cons c3 cs3 =>
                      have h1 := cell_paneIds_pos c1 ((wf_node_iff.mp hwf).2.1 c1 (by simp)).1
                      have h2 := cell_paneIds_pos c2 ((wf_node_iff.mp hwf).2.1 c2 (by simp)).1
                      have h3 := cell_paneIds_pos c3 ((wf_node_iff.mp hwf).2.1 c3 (by simp)).1
                      have htot : 3 ≤ (Cell.node d sx sy (c1 :: c2 :: c3 :: cs3)).paneIds.length := by
                        rw [ids_node, idsList, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
                          List.length_append, List.length_append, List.length_append]
                        omega
                      rw [hcellLen, hfilt] at htot; simp at htot
                    | nil =>
                      cases c2 with
                      | pane _ _ _ => exact happ
                      | node d2 sx2 sy2 others =>
                        have h1 := cell_paneIds_pos c1 ((wf_node_iff.mp hwf).2.1 c1 (by simp)).1
                        have h2 := cell_node_paneIds_ge_two ((wf_node_iff.mp hwf).2.1 (.node d2 sx2 sy2 others) (by simp)).1
                        have htot : 3 ≤ (Cell.node d sx sy [c1, .node d2 sx2 sy2 others]).paneIds.length := by
                          rw [ids_node, idsList, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
                            List.append_nil, List.length_append]
                          omega
                        rw [hcellLen, hfilt] at htot; simp at htot
            | cons id2 tail =>
              rw [hfilt] at hshape
              cases cell with
              | pane _ _ _ => simp [Cell.shape] at hshape
              | node d sx sy cs =>
                cases cs with
                | nil => simp [Cell.shape, Cell.shapes] at hshape
                | cons c1 cs1 =>
                  cases cs1 with
                  | nil => simp [Cell.shape, Cell.shapes] at hshape
                  | cons c2 cs2 =>
                    cases cs2 with
                    | cons _ _ => simp [Cell.shape, Cell.shapes] at hshape
                    | nil =>
                      cases c1 with
                      | node _ _ _ _ => simp [Cell.shape, Cell.shapes] at hshape
                      | pane p0 w1 h1 =>
                        cases c2 with
                        | pane _ _ _ => simp [Cell.shape, Cell.shapes] at hshape
                        | node d2 sx2 sy2 others =>
                          simp only [Cell.shape, Cell.shapes, Shape.node.injEq, List.cons.injEq,
                            Shape.pane.injEq, and_true] at hshape
                          obtain ⟨rfl, rfl, rfl, hosh⟩ := hshape
                          exact hmainFirst .tb .lr sx sy sx2 sy2 w1 h1 p0 others id1 id2 tail hfilt rfl hosh
      | mainVertical =>
        cases hfilt : paneIds.filter (fun id => !root.isFloat id) with
        | nil =>
          have hpos := cell_paneIds_pos cell hwf
          rw [hcellLen, hfilt] at hpos; simp at hpos
        | cons id0 r0 =>
          cases r0 with
          | nil =>
            cases cell with
            | pane _ _ _ => exact happ
            | node d sx sy cs =>
              have hge := cell_node_paneIds_ge_two hwf
              rw [hcellLen, hfilt] at hge; simp at hge
          | cons id1 r1 =>
            cases r1 with
            | nil =>
              cases cell with
              | pane _ _ _ => exact happ
              | node d sx sy cs =>
                cases cs with
                | nil => have := (wf_node_iff.mp hwf).1; simp at this
                | cons c1 cs1 =>
                  cases cs1 with
                  | nil => have := (wf_node_iff.mp hwf).1; simp at this
                  | cons c2 cs2 =>
                    cases cs2 with
                    | cons c3 cs3 =>
                      have h1 := cell_paneIds_pos c1 ((wf_node_iff.mp hwf).2.1 c1 (by simp)).1
                      have h2 := cell_paneIds_pos c2 ((wf_node_iff.mp hwf).2.1 c2 (by simp)).1
                      have h3 := cell_paneIds_pos c3 ((wf_node_iff.mp hwf).2.1 c3 (by simp)).1
                      have htot : 3 ≤ (Cell.node d sx sy (c1 :: c2 :: c3 :: cs3)).paneIds.length := by
                        rw [ids_node, idsList, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
                          List.length_append, List.length_append, List.length_append]
                        omega
                      rw [hcellLen, hfilt] at htot; simp at htot
                    | nil =>
                      cases c2 with
                      | pane _ _ _ => exact happ
                      | node d2 sx2 sy2 others =>
                        have h1 := cell_paneIds_pos c1 ((wf_node_iff.mp hwf).2.1 c1 (by simp)).1
                        have h2 := cell_node_paneIds_ge_two ((wf_node_iff.mp hwf).2.1 (.node d2 sx2 sy2 others) (by simp)).1
                        have htot : 3 ≤ (Cell.node d sx sy [c1, .node d2 sx2 sy2 others]).paneIds.length := by
                          rw [ids_node, idsList, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
                            List.append_nil, List.length_append]
                          omega
                        rw [hcellLen, hfilt] at htot; simp at htot
            | cons id2 tail =>
              rw [hfilt] at hshape
              cases cell with
              | pane _ _ _ => simp [Cell.shape] at hshape
              | node d sx sy cs =>
                cases cs with
                | nil => simp [Cell.shape, Cell.shapes] at hshape
                | cons c1 cs1 =>
                  cases cs1 with
                  | nil => simp [Cell.shape, Cell.shapes] at hshape
                  | cons c2 cs2 =>
                    cases cs2 with
                    | cons _ _ => simp [Cell.shape, Cell.shapes] at hshape
                    | nil =>
                      cases c1 with
                      | node _ _ _ _ => simp [Cell.shape, Cell.shapes] at hshape
                      | pane p0 w1 h1 =>
                        cases c2 with
                        | pane _ _ _ => simp [Cell.shape, Cell.shapes] at hshape
                        | node d2 sx2 sy2 others =>
                          simp only [Cell.shape, Cell.shapes, Shape.node.injEq, List.cons.injEq,
                            Shape.pane.injEq, and_true] at hshape
                          obtain ⟨rfl, rfl, rfl, hosh⟩ := hshape
                          exact hmainFirst .lr .tb sx sy sx2 sy2 w1 h1 p0 others id1 id2 tail hfilt rfl hosh
      | mainHorizontalMirrored =>
        cases hfilt : paneIds.filter (fun id => !root.isFloat id) with
        | nil =>
          have hpos := cell_paneIds_pos cell hwf
          rw [hcellLen, hfilt] at hpos; simp at hpos
        | cons id0 r0 =>
          cases r0 with
          | nil =>
            cases cell with
            | pane _ _ _ => exact happ
            | node d sx sy cs =>
              have hge := cell_node_paneIds_ge_two hwf
              rw [hcellLen, hfilt] at hge; simp at hge
          | cons id1 r1 =>
            cases r1 with
            | nil =>
              cases cell with
              | pane _ _ _ => exact happ
              | node d sx sy cs =>
                cases cs with
                | nil => have := (wf_node_iff.mp hwf).1; simp at this
                | cons c1 cs1 =>
                  cases cs1 with
                  | nil => have := (wf_node_iff.mp hwf).1; simp at this
                  | cons c2 cs2 =>
                    cases cs2 with
                    | cons c3 cs3 =>
                      have h1 := cell_paneIds_pos c1 ((wf_node_iff.mp hwf).2.1 c1 (by simp)).1
                      have h2 := cell_paneIds_pos c2 ((wf_node_iff.mp hwf).2.1 c2 (by simp)).1
                      have h3 := cell_paneIds_pos c3 ((wf_node_iff.mp hwf).2.1 c3 (by simp)).1
                      have htot : 3 ≤ (Cell.node d sx sy (c1 :: c2 :: c3 :: cs3)).paneIds.length := by
                        rw [ids_node, idsList, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
                          List.length_append, List.length_append, List.length_append]
                        omega
                      rw [hcellLen, hfilt] at htot; simp at htot
                    | nil =>
                      cases c1 with
                      | pane _ _ _ => exact happ
                      | node d1 sx1 sy1 others =>
                        have h1 := cell_node_paneIds_ge_two ((wf_node_iff.mp hwf).2.1 (.node d1 sx1 sy1 others) (by simp)).1
                        have h2 := cell_paneIds_pos c2 ((wf_node_iff.mp hwf).2.1 c2 (by simp)).1
                        have htot : 3 ≤ (Cell.node d sx sy [.node d1 sx1 sy1 others, c2]).paneIds.length := by
                          rw [ids_node, idsList, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
                            List.append_nil, List.length_append]
                          omega
                        rw [hcellLen, hfilt] at htot; simp at htot
            | cons id2 tail =>
              rw [hfilt] at hshape
              cases cell with
              | pane _ _ _ => simp [Cell.shape] at hshape
              | node d sx sy cs =>
                cases cs with
                | nil => simp [Cell.shape, Cell.shapes] at hshape
                | cons c1 cs1 =>
                  cases cs1 with
                  | nil => simp [Cell.shape, Cell.shapes] at hshape
                  | cons c2 cs2 =>
                    cases cs2 with
                    | cons _ _ => simp [Cell.shape, Cell.shapes] at hshape
                    | nil =>
                      cases c1 with
                      | pane _ _ _ => simp [Cell.shape, Cell.shapes] at hshape
                      | node d1 sx1 sy1 others =>
                        cases c2 with
                        | node _ _ _ _ => simp [Cell.shape, Cell.shapes] at hshape
                        | pane p0 w2 h2 =>
                          simp only [Cell.shape, Cell.shapes, Shape.node.injEq, List.cons.injEq,
                            Shape.pane.injEq, and_true] at hshape
                          obtain ⟨rfl, ⟨rfl, hosh⟩, rfl⟩ := hshape
                          exact hmainLast .tb .lr sx sy sx1 sy1 w2 h2 p0 others id1 id2 tail hfilt rfl hosh
      | mainVerticalMirrored =>
        cases hfilt : paneIds.filter (fun id => !root.isFloat id) with
        | nil =>
          have hpos := cell_paneIds_pos cell hwf
          rw [hcellLen, hfilt] at hpos; simp at hpos
        | cons id0 r0 =>
          cases r0 with
          | nil =>
            cases cell with
            | pane _ _ _ => exact happ
            | node d sx sy cs =>
              have hge := cell_node_paneIds_ge_two hwf
              rw [hcellLen, hfilt] at hge; simp at hge
          | cons id1 r1 =>
            cases r1 with
            | nil =>
              cases cell with
              | pane _ _ _ => exact happ
              | node d sx sy cs =>
                cases cs with
                | nil => have := (wf_node_iff.mp hwf).1; simp at this
                | cons c1 cs1 =>
                  cases cs1 with
                  | nil => have := (wf_node_iff.mp hwf).1; simp at this
                  | cons c2 cs2 =>
                    cases cs2 with
                    | cons c3 cs3 =>
                      have h1 := cell_paneIds_pos c1 ((wf_node_iff.mp hwf).2.1 c1 (by simp)).1
                      have h2 := cell_paneIds_pos c2 ((wf_node_iff.mp hwf).2.1 c2 (by simp)).1
                      have h3 := cell_paneIds_pos c3 ((wf_node_iff.mp hwf).2.1 c3 (by simp)).1
                      have htot : 3 ≤ (Cell.node d sx sy (c1 :: c2 :: c3 :: cs3)).paneIds.length := by
                        rw [ids_node, idsList, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
                          List.length_append, List.length_append, List.length_append]
                        omega
                      rw [hcellLen, hfilt] at htot; simp at htot
                    | nil =>
                      cases c1 with
                      | pane _ _ _ => exact happ
                      | node d1 sx1 sy1 others =>
                        have h1 := cell_node_paneIds_ge_two ((wf_node_iff.mp hwf).2.1 (.node d1 sx1 sy1 others) (by simp)).1
                        have h2 := cell_paneIds_pos c2 ((wf_node_iff.mp hwf).2.1 c2 (by simp)).1
                        have htot : 3 ≤ (Cell.node d sx sy [.node d1 sx1 sy1 others, c2]).paneIds.length := by
                          rw [ids_node, idsList, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil,
                            List.append_nil, List.length_append]
                          omega
                        rw [hcellLen, hfilt] at htot; simp at htot
            | cons id2 tail =>
              rw [hfilt] at hshape
              cases cell with
              | pane _ _ _ => simp [Cell.shape] at hshape
              | node d sx sy cs =>
                cases cs with
                | nil => simp [Cell.shape, Cell.shapes] at hshape
                | cons c1 cs1 =>
                  cases cs1 with
                  | nil => simp [Cell.shape, Cell.shapes] at hshape
                  | cons c2 cs2 =>
                    cases cs2 with
                    | cons _ _ => simp [Cell.shape, Cell.shapes] at hshape
                    | nil =>
                      cases c1 with
                      | pane _ _ _ => simp [Cell.shape, Cell.shapes] at hshape
                      | node d1 sx1 sy1 others =>
                        cases c2 with
                        | node _ _ _ _ => simp [Cell.shape, Cell.shapes] at hshape
                        | pane p0 w2 h2 =>
                          simp only [Cell.shape, Cell.shapes, Shape.node.injEq, List.cons.injEq,
                            Shape.pane.injEq, and_true] at hshape
                          obtain ⟨rfl, ⟨rfl, hosh⟩, rfl⟩ := hshape
                          exact hmainLast .lr .tb sx sy sx1 sy1 w2 h2 p0 others id1 id2 tail hfilt rfl hosh
      | tiled => exact happ
    | split _ _ _ _ => exact happ
    | splitFull _ _ _ => exact happ
    | resize _ _ _ => exact happ
    | resizeTo _ _ _ => exact happ
    | kill _ => exact happ
    | window _ _ => exact happ
    | swap _ _ => exact happ
    | rotate _ => exact happ
    | spread _ => exact happ
    | selectLayout _ => exact happ

theorem mixedUnzoom_of_floatingOK {w : Window} {l : Floating.Layout}
    (hcompat : w.floating = some l ∨ (w.floating = none ∧ l.live = none))
    (fl : FloatingOK { w with floating := some l }) :
    let shell := mixedUnzoom w l
    let l' := shell.floating.getD l
    FloatingOK shell ∧ FloatingOK { shell with floating := some l' } ∧
      l'.root.paneClasses = l.root.paneClasses ∧
      l'.root.tiles = l.root.tiles ∧
      l'.root.geometryFits = l.root.geometryFits ∧
      l'.width = l.width ∧ l'.height = l.height := by
  intro shell l'
  cases hz : w.zoom with
  | none =>
    have hsh : shell = w := by simp [shell, mixedUnzoom, hz]
    rcases hcompat with hfl | ⟨hnone, _⟩
    · have hl' : l' = l := by simp [l', hsh, hfl]
      have hwfl : FloatingOK w := by
        have : { w with floating := some l } = w := by cases w; simp_all
        simpa [this] using fl
      refine ⟨by rw [hsh]; exact hwfl, by rw [hsh, hl']; exact fl,
        by rw [hl'], by rw [hl'], by rw [hl'], by rw [hl'], by rw [hl']⟩
    · have hl' : l' = l := by simp [l', hsh, hnone]
      have hwfl : FloatingOK w := by
        constructor <;> intro x hx <;> simp [hnone] at hx
      refine ⟨by rw [hsh]; exact hwfl, by rw [hsh, hl']; exact fl,
        by rw [hl'], by rw [hl'], by rw [hl'], by rw [hl'], by rw [hl']⟩
  | some cache =>
    let root' := match l.live with
      | none => l.root
      | some (_, live) => live.leaves.foldl (fun root (id, rect, floating) =>
          if floating = true then root.editFloat id (fun _ => rect) else root) l.root
    let id := mixedZoomTarget w
    let zOrder' := if l.root.isFloat id then
      if w.focus.active == id then id :: l.zOrder.erase id else l.insertRank id l.zOrder.length
      else l.zOrder
    have hsh : shell =
        { w with zoom := none, floating := some ({ l with
          root := root'
          live := none
          liveApplied := []
          zOrder := zOrder' }).fix } := by
      simp only [shell, mixedUnzoom, hz, Option.isSome_some, Bool.not_true, Bool.false_eq_true, ite_false]
      rfl
    have hl' : l' = ({ l with root := root', live := none, liveApplied := [], zOrder := zOrder' }).fix := by
      simp [l', hsh]
    have hrootProps : l'.root.paneClasses = l.root.paneClasses ∧
        l'.root.tiles = l.root.tiles ∧
        l'.root.geometryFits = l.root.geometryFits ∧
        l'.root.Bounded := by
      rw [hl']
      dsimp only [Floating.Layout.fix, root']
      cases hlv : l.live with
      | none => exact ⟨rfl, rfl, rfl, fl.geometry l rfl⟩
      | some pair =>
        obtain ⟨zt, live⟩ := pair
        have hlvBd : live.Bounded := (fl.liveGeometry l rfl live (by simp [hlv])).1
        obtain ⟨hc, hb⟩ := unzoomFloatLeaves_invariants l.root live.leaves hlvBd (fl.geometry l rfl)
        exact ⟨hc, unzoomFloatLeaves_tiles l.root live.leaves,
          unzoomFloatLeaves_geometryFits l.root live.leaves, hb⟩
    have hzPerm : l'.zOrder.Perm (w.panes.map Pane.id) := by
      rw [hl']
      dsimp only [Floating.Layout.fix, zOrder']
      split
      · rename_i hit
        have hmem : id ∈ l.zOrder :=
          (fl.stack l rfl).mem_iff.mpr ((fl.members l rfl).mem_iff.mp
            (by rw [← Floating.Tree.owned_eq_classes]; exact Floating.Tree.isFloat_mem_owned hit))
        split
        · exact (List.perm_cons_erase hmem).symm.trans (fl.stack l rfl)
        · exact (l.insertRank_perm _ _ hmem).trans (fl.stack l rfl)
      · exact fl.stack l rfl
    have hshFl : FloatingOK shell := by
      rw [hsh]
      constructor <;> intro stored eq <;> cases eq
      · rw [← hl']; rw [hrootProps.1]; exact fl.members l rfl
      · rw [← hl']; rw [hrootProps.1]; exact fl.unique l rfl
      · rw [← hl']; exact hzPerm
      · rw [← hl']; exact hrootProps.2.2.2
      · intro tree h; simp [Floating.Layout.fix] at h
      · intro c hc; rw [← hl', hrootProps.2.1] at hc; exact fl.tiled l rfl c hc
      · rw [← hl', hrootProps.2.2.1]; exact fl.fits l rfl
      · exact fl.dimensions l rfl
    have hshEq : { shell with floating := some l' } = shell := by
      rw [hsh, hl']
    refine ⟨hshFl, by rwa [hshEq], hrootProps.1, hrootProps.2.1, hrootProps.2.2.1, ?_, ?_⟩
    · rw [hl']; rfl
    · rw [hl']; rfl

end Tmuxspec.Server.Panes
