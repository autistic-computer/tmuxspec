import Tmuxspec.Layout.Preset
import Tmuxspec.Layout.SpreadWf
import Tmuxspec.Layout.Theorems

namespace Tmuxspec

open Cell

theorem sub32_eq_sub {a b : Nat} (hba : b ≤ a) (hb : b < 4294967296)
    (hab : a - b < 4294967296) : sub32 a b = a - b := by
  unfold sub32 wrap32
  rw [Nat.mod_eq_of_lt hb, show a + 4294967296 - b = (a - b) + 4294967296 by omega,
    Nat.add_mod]
  simp [Nat.mod_eq_of_lt hab]

namespace Preset

theorem minimumSpan_eq (count : Nat) (positive : 1 ≤ count)
    (bound : 2 * count - 1 < 4294967296) : minimumSpan count = 2 * count - 1 :=
  sub32_eq_sub (by omega) (by decide) bound

theorem liveCount_map (d : Dir) (size cross : Nat) (ids : List Nat) :
    liveCount (ids.map (axisPane d size cross)) = ids.length := by
  induction ids with
  | nil => rfl
  | cons id ids ih => simp [axisPane, ih]

theorem arrangeLeaves_wf (d : Dir) (size cross initial : Nat) (ids : List Nat)
    (hcount : 2 ≤ ids.length) (hfit : 2 * ids.length - 1 ≤ size)
    (hsize : size < 4294967296) (hcross : 1 ≤ cross) {r : Cell}
    (he : arrangeLeaves d size cross initial ids = some r) :
    WF r ∧ r.sz d = size ∧ r.sz d.flip = cross := by
  let initialCells := ids.map (axisPane d initial cross)
  change (spreadPlan d size initialCells).map (axisNode d size cross) = some r at he
  cases hplan : spreadPlan d size initialCells with
  | none => simp [hplan] at he
  | some cs' =>
    simp only [hplan, Option.map_some, Option.some.injEq] at he
    subst r
    refine ⟨spreadPlan_flat_wf _ _ _ _ _ ?_ ?_ ?_ hsize hcross ?_ hplan, by simp, by simp⟩
    · exact flat_axisPanes d initial cross ids
    · simpa [initialCells] using hcount
    · simpa [initialCells] using hfit
    · intro c hc
      change c ∈ ids.map (axisPane d initial cross) at hc
      obtain ⟨id, _, rfl⟩ := List.mem_map.mp hc
      simp

theorem even_wf (d : Dir) (root : Cell) (ids : List Nat) (hwf : WF root)
    (hcount : 2 ≤ ids.length) (hbound : 2 * ids.length - 1 < 4294967296)
    (hsize : root.sz d < 4294967296) {r : Cell} (he : even d root ids = some r) : WF r := by
  unfold even at he
  rw [minimumSpan_eq _ (by omega) hbound] at he
  exact (arrangeLeaves_wf _ _ _ _ _ hcount (by omega) (by omega) (wf_sz_pos _ hwf _) he).1

def MainPositive (d : Dir) (root : Cell) (options : Options) : Prop :=
  let sizes := mainSizes d (root.sz d) options
  1 ≤ sizes.1 ∧ 1 ≤ sizes.2

theorem mainSizes_bound (d : Dir) (size : Nat) (options : Options) (hsize : 1 ≤ size)
    (hbound : size < 4294967296) :
    (mainSizes d size options).1 + (mainSizes d size options).2 + 1 < 4294967296 := by
  have hsub : sub32 size 1 = size - 1 := sub32_eq_sub hsize (by decide) (by omega)
  cases d <;> simp only [mainSizes, hsub] <;> split <;> split <;> omega

theorem secondary_wf (d : Dir) (cross secondary : Nat) (others : List Nat)
    (hcount : 1 ≤ others.length) (hfit : 2 * others.length - 1 ≤ cross)
    (hbound : cross < 4294967296) (hc : 1 ≤ cross) (hs : 1 ≤ secondary) {r : Cell}
    (he : mainOther d cross secondary others = some r) :
    WF r ∧ r.sz d = secondary ∧ r.sz d.flip = cross := by
  cases others with
  | nil => simp at hcount
  | cons id rest =>
    cases rest with
    | nil =>
      simp only [mainOther, Option.some.injEq] at he
      subst r
      exact ⟨wf_axisPane _ _ _ _ hs hc, by simp, by simp⟩
    | cons other rest =>
      obtain ⟨hw, haxis, hcross⟩ :=
        arrangeLeaves_wf d.flip cross secondary 1 (id :: other :: rest) (by simp)
          hfit hbound hs he
      cases d <;> exact ⟨hw, hcross, haxis⟩

theorem main_wf (d : Dir) (side : MainSide) (root : Cell) (id : Nat) (others : List Nat)
    (options : Options)
    (hwf : WF root) (hcount : 1 ≤ others.length)
    (hbound : 2 * others.length - 1 < 4294967296)
    (haxis : root.sz d < 4294967296) (hcross : root.sz d.flip < 4294967296)
    (hpositive : MainPositive d root options)
    {r : Cell} (he : main d side root id others options = some r) : WF r := by
  let primary := (mainSizes d (root.sz d) options).1
  let secondary := (mainSizes d (root.sz d) options).2
  let cross := max (minimumSpan others.length) (root.sz d.flip)
  let secondaryCell := mainOther d cross secondary others
  change secondaryCell.map (fun minor => axisNode d (wrap32 (primary + secondary + 1))
    cross (mainChildren side (axisPane d primary cross id) minor)) = some r at he
  cases hminor : secondaryCell with
  | none => simp [hminor] at he
  | some minor =>
    have ⟨hp, hs⟩ : 1 ≤ primary ∧ 1 ≤ secondary := hpositive
    have hb : primary + secondary + 1 < 4294967296 :=
      mainSizes_bound d _ options (wf_sz_pos _ hwf _) haxis
    have hmin := minimumSpan_eq _ hcount hbound
    have hfit : 2 * others.length - 1 ≤ cross := by dsimp [cross]; omega
    have hcb : cross < 4294967296 := by dsimp [cross]; omega
    have hc : 1 ≤ cross := by have := wf_sz_pos _ hwf d.flip; dsimp [cross]; omega
    obtain ⟨hw, hm, hmc⟩ := secondary_wf d cross secondary others hcount hfit hcb hc hs hminor
    have hmajor := wf_axisPane d primary cross id hp hc
    simp only [hminor, Option.map_some, Option.some.injEq] at he
    subst r
    apply (wf_axisNode _ _ _ _).2
    rw [show wrap32 (primary + secondary + 1) = primary + secondary + 1 from Nat.mod_eq_of_lt hb]
    cases side <;> refine ⟨by simp [mainChildren], ?_, by simp [mainChildren, hm]; omega⟩ <;>
      simp [mainChildren, hmajor, hw, hmc]

theorem grid_extent (size count : Nat) (hn : 1 ≤ count)
    (hsubtract : count - 1 ≤ size) (hsize : size < 4294967296)
    (hmin : 2 * count - 1 < 4294967296) :
    let width := gridSize size count
    gridSpan width count = (width + 1) * count - 1 ∧
      (width + 1) * count - 1 ≤ max size (2 * count - 1) := by
  let available := size - (count - 1)
  have hav := sub32_eq_sub hsubtract (by omega) (by omega : size - (count - 1) < 4294967296)
  have hq := Nat.div_mul_le_self available count
  simp only [gridSize, hav]
  change gridSpan (max 1 (available / count)) count =
      (max 1 (available / count) + 1) * count - 1 ∧
      (max 1 (available / count) + 1) * count - 1 ≤ max size (2 * count - 1)
  have hused : (max 1 (available / count) + 1) * count - 1 ≤ max size (2 * count - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
    by_cases hq' : 1 ≤ available / count
    · rw [Nat.max_eq_right hq']
      have ha : available = size - (count - 1) := rfl
      omega
    · rw [Nat.max_eq_left (by omega : available / count ≤ 1), Nat.one_mul, ← Nat.two_mul]
      exact Nat.le_max_right _ _
  refine ⟨sub32_eq_sub ?_ (by decide) (by omega), hused⟩
  have := Nat.mul_le_mul_right count (show 1 ≤ max 1 (available / count) + 1 by omega)
  simp only [Nat.one_mul] at this
  omega

theorem gridPanes_spec (width lastWidth height : Nat) (ids : List Nat)
    (hids : 1 ≤ ids.length) (hw : 1 ≤ width) (hl : 1 ≤ lastWidth) (hh : 1 ≤ height) :
    let cs := gridPanes width lastWidth height ids
    cs.length = ids.length ∧ span .lr cs = (ids.length - 1) * (width + 1) + (lastWidth + 1) ∧
      ∀ c ∈ cs, WF c ∧ c.sy = height := by
  induction ids with
  | nil => simp at hids
  | cons id ids ih =>
    cases ids with
    | nil =>
      simp [gridPanes, sz, pick, sx, sy, wf_pane_iff, hl, hh]
    | cons next rest =>
      obtain ⟨hlen, hspan, hall⟩ := ih (by simp)
      refine ⟨by simp [gridPanes, hlen], ?_, ?_⟩
      · simp only [gridPanes, span_cons, hspan, List.length_cons, Nat.add_sub_cancel,
          Nat.succ_mul]
        change width + 1 + (rest.length * (width + 1) + (lastWidth + 1)) =
          rest.length * (width + 1) + (width + 1) + (lastWidth + 1)
        omega
      · intro c hc
        simp only [gridPanes, List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact ⟨WF.pane hw hh, rfl⟩
        · exact hall c hc

theorem gridRow_wf (sx width height : Nat) (ids : List Nat)
    (hids : 1 ≤ ids.length) (hw : 1 ≤ width) (hh : 1 ≤ height)
    (huse : (width + 1) * ids.length - 1 ≤ sx) (hx : 1 ≤ sx) (hbound : sx < 4294967296) :
    WF (gridRow sx width height ids) ∧ (gridRow sx width height ids).sx = sx ∧
      (gridRow sx width height ids).sy = height := by
  cases ids with
  | nil => simp at hids
  | cons id ids =>
    cases ids with
    | nil => exact ⟨WF.pane hx hh, rfl, rfl⟩
    | cons next rest =>
      let n := (id :: next :: rest).length
      let used := (width + 1) * n - 1
      change used ≤ sx at huse
      have hused : gridSpan width n = used := by
        have hub : used < 4294967296 := by omega
        apply sub32_eq_sub _ (by decide) hub
        have := Nat.mul_le_mul_right n (show 1 ≤ width + 1 by omega)
        simp only [Nat.one_mul] at this
        have hn : 2 ≤ n := by simp [n]
        omega
      have hmul : (width + 1) * n = (n - 1) * (width + 1) + (width + 1) := by
        have hn : n = (n - 1) + 1 := by simp [n]
        calc
          _ = (n - 1 + 1) * (width + 1) :=
            (Nat.mul_comm _ _).trans (congrArg (· * (width + 1)) hn)
          _ = _ := by rw [Nat.add_mul, Nat.one_mul]
      let lastWidth := width + (sx - used)
      have hl : 1 ≤ lastWidth := by dsimp [lastWidth]; omega
      have hlb : lastWidth < 4294967296 := by dsimp [lastWidth, used]; omega
      change WF (node .lr sx height
          (gridPanes width (wrap32 (width + (sx - gridSpan width n))) height (id :: next :: rest))) ∧
        sx = sx ∧ height = height
      rw [hused, show wrap32 (width + (sx - used)) = lastWidth from Nat.mod_eq_of_lt hlb]
      obtain ⟨hlen, hspan, hall⟩ := gridPanes_spec width lastWidth height
        (id :: next :: rest) (by simp) hw hl hh
      refine ⟨wf_node_iff.mpr ⟨by simp [hlen], hall, ?_⟩, rfl, rfl⟩
      change span .lr (gridPanes width lastWidth height (id :: next :: rest)) = sx + 1
      rw [hspan]
      change (n - 1) * (width + 1) + (lastWidth + 1) = sx + 1
      dsimp [lastWidth, used]
      omega

theorem gridRows_spec (sx width height lastHeight columns rows : Nat) (ids : List Nat)
    (hcol : 1 ≤ columns) (hrows : 1 ≤ rows)
    (hcover : ids.length ≤ rows * columns) (hlast : (rows - 1) * columns < ids.length)
    (hw : 1 ≤ width) (hh : 1 ≤ height) (hl : 1 ≤ lastHeight)
    (hfit : (width + 1) * columns - 1 ≤ sx) (hx : 1 ≤ sx) (hxb : sx < 4294967296) :
    let cs := gridRows sx width height lastHeight columns rows ids
    cs.length = rows ∧ span .tb cs = (rows - 1) * (height + 1) + (lastHeight + 1) ∧
      ∀ c ∈ cs, WF c ∧ c.sx = sx := by
  induction rows generalizing ids with
  | zero => omega
  | succ rows ih =>
    cases ids with
    | nil => simp at hlast
    | cons id ids =>
      let all := id :: ids
      let first := all.take columns
      let tail := all.drop columns
      change all.length ≤ (rows + 1) * columns at hcover
      change (rows + 1 - 1) * columns < all.length at hlast
      have hp : 1 ≤ first.length := by simp [first, all]; omega
      have hneed : (width + 1) * first.length - 1 ≤ sx := by
        have ht : first.length ≤ columns := by simp [first, Nat.min_le_left]
        have := Nat.mul_le_mul_left (width + 1) ht
        omega
      have hrec (hr : 1 ≤ rows) : tail.length ≤ rows * columns ∧
          (rows - 1) * columns < tail.length := by
        have hn : (rows + 1) * columns = rows * columns + columns := Nat.succ_mul ..
        have hm : rows * columns = (rows - 1) * columns + columns := by
          exact Eq.trans (congrArg (· * columns) (show rows = rows - 1 + 1 by omega))
            (Nat.succ_mul ..)
        simp only [Nat.succ_sub_one] at hlast
        simp only [tail, List.length_drop]
        omega
      cases rows with
      | zero =>
        obtain ⟨hr, hc, ha⟩ := gridRow_wf sx width lastHeight first hp hw hl hneed hx hxb
        change let cs := [gridRow sx width (if tail.isEmpty ∨ 0 = 0 then lastHeight else height) first]
          cs.length = 1 ∧ span .tb cs = (1 - 1) * (height + 1) + (lastHeight + 1) ∧
            ∀ c ∈ cs, WF c ∧ c.sx = sx
        simp [hr, hc, ha, sz, pick]
      | succ rows =>
        obtain ⟨htc, htl⟩ := hrec (by omega : 1 ≤ rows + 1)
        have htn : tail.isEmpty = false := by
          cases ht : tail.isEmpty with
          | false => rfl
          | true => have := List.isEmpty_iff_length_eq_zero.mp ht; omega
        obtain ⟨hlen, hspan, hall⟩ := ih tail (by omega) htc htl
        obtain ⟨hr, hc, ha⟩ := gridRow_wf sx width height first hp hw hh hneed hx hxb
        change let cs :=
            (gridRow sx width (if tail.isEmpty ∨ rows + 1 = 0 then lastHeight else height) first ::
              gridRows sx width height lastHeight columns (rows + 1) tail)
          cs.length = rows + 1 + 1 ∧
            span .tb cs = (rows + 1 + 1 - 1) * (height + 1) + (lastHeight + 1) ∧
            ∀ c ∈ cs, WF c ∧ c.sx = sx
        simp only [htn, Bool.false_eq_true, Nat.add_one_ne_zero, or_self, ite_false, List.length_cons,
          hlen, span_cons, sz, pick, ha, hspan, Nat.add_sub_cancel, Nat.succ_mul, List.mem_cons]
        refine ⟨True.intro, by omega, ?_⟩
        intro c hm
        rcases hm with rfl | hm
        · exact ⟨hr, hc⟩
        · exact hall c hm

def GridFits (root : Cell) (ids : List Nat) (options : Options) : Prop :=
  let (rows, columns) := shape ids options
  1 ≤ columns ∧ 2 ≤ rows ∧ (rows - 1) * columns < ids.length ∧
    ids.length ≤ rows * columns ∧ 2 * columns - 1 ≤ root.sx ∧ rows - 1 ≤ root.sy ∧
    2 * rows - 1 < 4294967296

theorem tiled_wf (root : Cell) (ids : List Nat) (options : Options)
    (hxb : root.sx < 4294967296) (hyb : root.sy < 4294967296)
    (hfit : GridFits root ids options) : WF (tiledGrid root ids options) := by
  unfold GridFits at hfit
  unfold tiledGrid
  generalize shape ids options = dims at *
  obtain ⟨rows, columns⟩ := dims
  obtain ⟨hc, hr, hlast, hcover, hx, hy, hyCount⟩ := hfit
  let width := gridSize root.sx columns
  let height := gridSize root.sy rows
  have hw : 1 ≤ width := Nat.le_max_left _ _
  have hh : 1 ≤ height := Nat.le_max_left _ _
  have ⟨hwidth, huseWidth⟩ := grid_extent root.sx columns hc (by omega) hxb (by omega)
  have ⟨hheight, huseHeight⟩ := grid_extent root.sy rows (by omega) hy hyb hyCount
  change gridSpan width columns = (width + 1) * columns - 1 at hwidth
  change (width + 1) * columns - 1 ≤ max root.sx (2 * columns - 1) at huseWidth
  change gridSpan height rows = (height + 1) * rows - 1 at hheight
  change (height + 1) * rows - 1 ≤ max root.sy (2 * rows - 1) at huseHeight
  rw [Nat.max_eq_left hx] at huseWidth
  have hm : gridSpan width columns ≤ root.sx := by omega
  have hhm : rows * (height + 1) = (rows - 1) * (height + 1) + (height + 1) := by
    calc
      _ = ((rows - 1) + 1) * (height + 1) :=
        congrArg (· * (height + 1)) (by omega)
      _ = _ := by rw [Nat.add_mul, Nat.one_mul]
  let lastHeight := height + (root.sy - gridSpan height rows)
  have hl : 1 ≤ lastHeight := by dsimp [lastHeight]; omega
  have hnonzero : 1 ≤ (height + 1) * rows := by
    have := Nat.mul_le_mul_right rows (show 1 ≤ height + 1 by omega)
    simp only [Nat.one_mul] at this
    omega
  rw [Nat.mul_comm (height + 1) rows] at hheight hnonzero
  have hheight_le : height ≤ gridSpan height rows := by omega
  have hspan_bound : gridSpan height rows < 4294967296 := by
    rw [hheight, Nat.mul_comm rows (height + 1)]
    omega
  have hhb : lastHeight < 4294967296 := by
    change height + (root.sy - gridSpan height rows) < 4294967296
    omega
  change WF (node .tb (max root.sx (gridSpan width columns)) (max root.sy (gridSpan height rows))
    (gridRows root.sx width height (wrap32 (height + (root.sy - gridSpan height rows))) columns rows ids))
  rw [Nat.max_eq_left hm,
    show wrap32 (height + (root.sy - gridSpan height rows)) = lastHeight from Nat.mod_eq_of_lt hhb]
  obtain ⟨hlen, hspan, hall⟩ := gridRows_spec root.sx width height lastHeight columns rows ids
    hc (by omega) hcover hlast hw hh hl huseWidth (by omega) hxb
  refine WF.node (by omega) (fun c hm => (hall c hm).1) (fun c hm => (hall c hm).2) ?_
  change span .tb (gridRows root.sx width height lastHeight columns rows ids) =
    max root.sy (gridSpan height rows) + 1
  rw [hspan]
  dsimp [lastHeight]
  omega

def Fits (preset : Preset) (root : Cell) (ids : List Nat) (options : Options := {}) : Prop :=
  match ids with
  | _ :: _ :: rest =>
    match preset with
    | .evenHorizontal => root.sx < 4294967296 ∧ 2 * ids.length - 1 < 4294967296
    | .evenVertical => root.sy < 4294967296 ∧ 2 * ids.length - 1 < 4294967296
    | .mainHorizontal | .mainHorizontalMirrored =>
      root.sx < 4294967296 ∧ root.sy < 4294967296 ∧
        2 * (rest.length + 1) - 1 < 4294967296 ∧ MainPositive .tb root options
    | .mainVertical | .mainVerticalMirrored =>
      root.sx < 4294967296 ∧ root.sy < 4294967296 ∧
        2 * (rest.length + 1) - 1 < 4294967296 ∧ MainPositive .lr root options
    | .tiled => root.sx < 4294967296 ∧ root.sy < 4294967296 ∧ GridFits root ids options
  | _ => True

theorem select_wf (preset : Preset) (root : Cell) (ids : List Nat) (hwf : WF root)
    (options : Options) (safe : Fits preset root ids options)
    {r : Cell} (he : select preset root ids options = some r) : WF r := by
  cases ids with
  | nil => simp [select] at he; exact he ▸ hwf
  | cons id ids =>
    cases ids with
    | nil => simp [select] at he; exact he ▸ hwf
    | cons other rest =>
      cases preset with
      | evenHorizontal => exact even_wf .lr root _ hwf (by simp) safe.2 safe.1 he
      | evenVertical => exact even_wf .tb root _ hwf (by simp) safe.2 safe.1 he
      | mainHorizontal =>
        obtain ⟨hx, hy, hcount, hpositive⟩ := safe
        exact main_wf .tb .first root id (other :: rest) options hwf (by simp) hcount hy hx hpositive he
      | mainHorizontalMirrored =>
        obtain ⟨hx, hy, hcount, hpositive⟩ := safe
        exact main_wf .tb .last root id (other :: rest) options hwf (by simp) hcount hy hx hpositive he
      | mainVertical =>
        obtain ⟨hx, hy, hcount, hpositive⟩ := safe
        exact main_wf .lr .first root id (other :: rest) options hwf (by simp) hcount hx hy hpositive he
      | mainVerticalMirrored =>
        obtain ⟨hx, hy, hcount, hpositive⟩ := safe
        exact main_wf .lr .last root id (other :: rest) options hwf (by simp) hcount hx hy hpositive he
      | tiled =>
        obtain ⟨hx, hy, hfit⟩ := safe
        simp only [select] at he
        split at he
        · cases he
          exact tiled_wf root (id :: other :: rest) options hx hy hfit
        · contradiction

end Preset

namespace Layout

theorem preset_step_wf (l : Layout) (p : Preset) (hwf : WF l.root)
    (safe : p.Fits l.root l.paneIds l.presetOptions) : WF (l.step (.preset p)).root := by
  simp only [step, exec]
  cases he : p.select l.root l.paneIds l.presetOptions with
  | some r =>
    exact refit_wf _ (p.select_wf l.root l.paneIds hwf l.presetOptions safe he)
  | none => exact refit_wf _ hwf

theorem evenHorizontal_wf (l : Layout) (hwf : WF l.root)
    (safe : Preset.evenHorizontal.Fits l.root l.paneIds l.presetOptions) :
    WF (l.step (.preset .evenHorizontal)).root :=
  preset_step_wf l _ hwf safe

theorem evenVertical_wf (l : Layout) (hwf : WF l.root)
    (safe : Preset.evenVertical.Fits l.root l.paneIds l.presetOptions) :
    WF (l.step (.preset .evenVertical)).root :=
  preset_step_wf l _ hwf safe

theorem mainHorizontal_wf (l : Layout) (hwf : WF l.root)
    (safe : Preset.mainHorizontal.Fits l.root l.paneIds l.presetOptions) :
    WF (l.step (.preset .mainHorizontal)).root :=
  preset_step_wf l _ hwf safe

theorem mainHorizontalMirrored_wf (l : Layout) (hwf : WF l.root)
    (safe : Preset.mainHorizontalMirrored.Fits l.root l.paneIds l.presetOptions) :
    WF (l.step (.preset .mainHorizontalMirrored)).root :=
  preset_step_wf l _ hwf safe

theorem mainVertical_wf (l : Layout) (hwf : WF l.root)
    (safe : Preset.mainVertical.Fits l.root l.paneIds l.presetOptions) :
    WF (l.step (.preset .mainVertical)).root :=
  preset_step_wf l _ hwf safe

theorem mainVerticalMirrored_wf (l : Layout) (hwf : WF l.root)
    (safe : Preset.mainVerticalMirrored.Fits l.root l.paneIds l.presetOptions) :
    WF (l.step (.preset .mainVerticalMirrored)).root :=
  preset_step_wf l _ hwf safe

theorem tiled_step_wf (l : Layout) (hwf : WF l.root)
    (safe : Preset.tiled.Fits l.root l.paneIds l.presetOptions) :
    WF (l.step (.preset .tiled)).root :=
  preset_step_wf l _ hwf safe

theorem spread_step_wf {extra : Nat} (l : Layout) (target : Nat) (hwf : WF l.root)
    (safe : SpreadSafe target l.root extra) : WF (l.step (.spread target) extra).root := by
  simp only [step, exec]
  cases he : spreadOut target l.root extra with
  | changed r => exact refit_wf _ (spreadOut_wf l.root safe hwf he).1
  | missing | unchanged | undefined => exact refit_wf _ hwf

theorem selectLayout_exec_wf {l after : Layout} {input : String}
    (safe : LayoutV1.tilingInputFor input l.paneIds.length = true)
    (done : l.exec (.selectLayout input) = .done after) : WF after.root := by
  simp only [exec] at done
  cases selected : LayoutV1.select input l.paneIds with
  | refused => simp [selected] at done
  | undefined => simp [selected] at done
  | done root =>
    simp only [selected, Outcome.done.injEq] at done
    subst after
    exact LayoutV1.select_wf_for safe selected

theorem selectLayout_exec_tiles {l after : Layout} {input : String}
    (done : l.exec (.selectLayout input) = .done after) : Tiles after.root := by
  simp only [exec] at done
  cases selected : LayoutV1.select input l.paneIds with
  | refused | undefined => simp [selected] at done
  | done root =>
    simp only [selected, Outcome.done.injEq] at done
    subst after
    exact LayoutV1.select_done_tiles selected

def StepSafe (l : Layout) (c : Cmd) (extra : Nat := 0) : Prop :=
  match c with
  | .preset p => p.Fits l.root l.paneIds l.presetOptions
  | .spread target => SpreadSafe target l.root extra
  | .selectLayout input => LayoutV1.tilingInputFor input l.paneIds.length = true
  | c => c.mayBreakTiling = false

def RunSafe (l : Layout) : List Cmd → Prop
  | [] => True
  | c :: cs => l.StepSafe c ∧ (l.step c).RunSafe cs

theorem step_wf_of_safe (l : Layout) (c : Cmd) (hwf : WF l.root) (safe : l.StepSafe c) :
    WF (l.step c).root := by
  cases c with
  | preset p => exact preset_step_wf l p hwf safe
  | spread target => exact spread_step_wf l target hwf safe
  | selectLayout input =>
    unfold step
    cases selected : l.exec (.selectLayout input) with
    | done l' => exact refit_wf _ (selectLayout_exec_wf safe selected)
    | noop | undefined => exact refit_wf _ hwf
  | split _ _ _ _ | splitFull _ _ _ | resize _ _ _ | resizeTo _ _ _ | kill _ | window _ _
  | swap _ _ | rotate _ =>
    exact step_wf l _ safe hwf

theorem run_wf_of_safe (l : Layout) (cs : List Cmd) (hwf : WF l.root) (safe : l.RunSafe cs) :
    WF (l.run cs).root := by
  induction cs generalizing l with
  | nil => exact hwf
  | cons c cs ih =>
    exact ih (l.step c) (step_wf_of_safe l c hwf safe.1) safe.2

end Layout

theorem panes_tile_window_with_presets (sx sy : Nat) (hx : 1 ≤ sx) (hy : 1 ≤ sy)
    (cs : List Cmd) (safe : (Layout.init sx sy).RunSafe cs) :
    Tiles ((Layout.init sx sy).run cs).root :=
  tiles_of_wf (Layout.run_wf_of_safe _ cs (Layout.init_wf hx hy) safe)

def narrowGrid (height splits : Nat) : Layout :=
  (Layout.init 1 height).run (List.replicate splits (.split 0 .tb false (some (.cells 1))))

theorem tiled_narrow_breaks_tiling :
    ¬WF ((narrowGrid 5 2).step (.preset .tiled)).root := by
  decide

theorem tiled_narrow_not_tiled :
    ¬Tiles ((narrowGrid 5 2).step (.preset .tiled)).root := by
  intro h
  exact (by decide : (0 : Nat) ≠ 1) (h.exact (1, 3))

theorem tiled_narrow_undefined :
    (match (narrowGrid 13 6).exec (.preset .tiled) with
     | .undefined => true
     | _ => false) = true := by
  decide

theorem spread_mixed_tiles :
    WF ((Layout.init 12 3).run
      [.split 0 .lr false (some (.cells 1)), .split 0 .lr false (some (.cells 1)),
        .split 2 .tb false none, .spread 0]).root := by
  decide

def squeezedSplit : Layout :=
  (Layout.init 12 5).run
    [.split 0 .lr false (some (.cells 7)), .split 1 .tb false none,
      .split 1 .lr false (some (.cells 1)), .split 1 .lr false (some (.cells 1)),
      .split 1 .lr false (some (.cells 1)), .spread 0]

theorem spread_squeeze_breaks_tiling : ¬WF squeezedSplit.root := by
  decide

theorem spread_squeeze_not_tiled : ¬Tiles squeezedSplit.root := by
  intro h
  exact (by decide : (1 : Nat) ≠ 0) (h.exact (13, 0))

theorem main_zero_breaks_tiling :
    ¬WF ({ Layout.init 3 5 with presetOptions := { mainHeight := some (.cells 0) } }.run
      [.split 0 .tb false none, .preset .mainHorizontal]).root := by
  decide

theorem main_zero_not_tiled :
    ¬Tiles ({ Layout.init 3 5 with presetOptions := { mainHeight := some (.cells 0) } }.run
      [.split 0 .tb false none, .preset .mainHorizontal]).root := by
  intro h
  have hheight := (h.nonempty ⟨0, 0, 3, 0⟩ (by decide)).2
  exact (by decide : ¬(1 ≤ 0)) hheight

end Tmuxspec

namespace Tmuxspec.Preset

open Cell

theorem spreadOverflow_small (d : Dir) (each rest initial cross : Nat) (ids : List Nat)
    (heach : each ≤ 20000) (hinitial : initial ≤ 20000) :
    spreadOverflow d each rest (ids.map (axisPane d initial cross)) = false := by
  have hsub : sub32 each initial ≠ 2147483647 := by
    by_cases h : initial ≤ each
    · rw [sub32_eq_sub h (by omega) (by omega)]
      omega
    · unfold sub32 wrap32
      rw [Nat.mod_eq_of_lt (by omega : initial < 4294967296),
        Nat.mod_eq_of_lt (by omega : each + 4294967296 - initial < 4294967296)]
      omega
  induction ids generalizing rest with
  | nil => rfl
  | cons id ids ih =>
    cases d <;> simp [axisPane, sz, sx, sy, pick, hsub, ih]

theorem arrangeLeaves_isSome (d : Dir) (size cross initial : Nat) (ids : List Nat)
    (hsize : size ≤ 20000) (hinitial : initial ≤ 20000) :
    (arrangeLeaves d size cross initial ids).isSome := by
  have hq : (wrap32 size - (wrap32 ids.length - 1)) / wrap32 ids.length ≤ 20000 :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.le_trans (Nat.sub_le _ _)
      (Nat.le_trans (Nat.mod_le size 4294967296) hsize))
  simp [arrangeLeaves, spreadPlan, liveCount_map, spreadOverflow_small _ _ _ _ _ _ hq hinitial,
    apply_ite]

theorem even_isSome (d : Dir) (root : Cell) (ids : List Nat)
    (hsize : root.sz d ≤ 10000) (hcount : 1 ≤ ids.length) (hmax : ids.length ≤ 10000) :
    (even d root ids).isSome := by
  unfold even
  apply arrangeLeaves_isSome
  · rw [minimumSpan_eq _ hcount (by omega)]
    omega
  · omega

theorem main_isSome (d : Dir) (side : MainSide) (root : Cell) (id : Nat) (others : List Nat)
    (options : Options) (hcross : root.sz d.flip ≤ 10000)
    (hcount : 1 ≤ others.length) (hmax : others.length ≤ 10000) :
    (main d side root id others options).isSome := by
  have hspan := minimumSpan_eq _ hcount (by omega)
  cases others with
  | nil => simp at hcount
  | cons other rest =>
    cases rest with
    | nil => rfl
    | cons next rest =>
      simp only [main, mainOther, Option.isSome_map]
      apply arrangeLeaves_isSome
      · rw [hspan]
        omega
      · decide

theorem select_isSome (preset : Preset) (root : Cell) (ids : List Nat) (options : Options)
    (_hwf : WF root) (hx : root.sx ≤ 10000) (hy : root.sy ≤ 10000)
    (hcount : 2 ≤ ids.length) (hmax : ids.length ≤ 10000)
    (safe : preset.Fits root ids options) : (preset.select root ids options).isSome := by
  cases ids with
  | nil => rfl
  | cons id ids =>
    cases ids with
    | nil => rfl
    | cons other rest =>
      have hothers : (other :: rest).length ≤ 10000 :=
        Nat.le_trans (by simp) hmax
      cases preset with
      | evenHorizontal => exact even_isSome .lr root _ hx (by omega) hmax
      | evenVertical => exact even_isSome .tb root _ hy (by omega) hmax
      | mainHorizontal =>
        exact main_isSome .tb .first root id _ options hx (by simp) hothers
      | mainHorizontalMirrored =>
        exact main_isSome .tb .last root id _ options hx (by simp) hothers
      | mainVertical =>
        exact main_isSome .lr .first root id _ options hy (by simp) hothers
      | mainVerticalMirrored =>
        exact main_isSome .lr .last root id _ options hy (by simp) hothers
      | tiled =>
        obtain ⟨_, _, hfit⟩ := safe
        unfold GridFits at hfit
        cases hshape : shape (id :: other :: rest) options with
        | mk rows columns =>
          rw [hshape] at hfit
          obtain ⟨_, _, _, _, hwidth, hheight, _⟩ := hfit
          have hguard : columns - 1 ≤ root.sx ∧ rows - 1 ≤ root.sy :=
            ⟨by omega, hheight⟩
          simp [select, hshape, hguard]

theorem grid_done (count cap fuel rows columns : Nat)
    (hcover : count ≤ wrap32 (rows * columns)) :
    grid count cap fuel rows columns = (rows, columns) := by
  cases fuel <;> simp [grid, hcover]

theorem grid_next_bounded (count cap rows columns : Nat)
    (hcapacity : count ≤ 4294901760 ∨
      (0 < cap ∧ cap ≤ 65535 ∧ count ≤ (4294967295 / cap) * cap))
    (hcolumns : columns ≤ rows) (hstate : rows = columns ∨ (0 < cap ∧ columns = cap))
    (hcap : 0 < cap → columns ≤ cap) (hcurrent : rows * columns < count) :
    (rows + 1) * columns < 4294967296 := by
  rcases hcapacity with hsmall | ⟨hcapPos, hcapMax, hmultiple⟩
  · have hc : columns ≤ 65535 := by
      by_cases h : 65536 ≤ columns
      · have := Nat.mul_le_mul (show 65536 ≤ rows by omega) h
        omega
      · omega
    rw [Nat.succ_mul]
    omega
  · by_cases heq : columns = cap
    · subst columns
      have hr : rows < 4294967295 / cap := by
        by_cases h : 4294967295 / cap ≤ rows
        · have := Nat.mul_le_mul_right cap h
          omega
        · omega
      have hnext := Nat.mul_le_mul_right cap (show rows + 1 ≤ 4294967295 / cap by omega)
      have hbound := Nat.div_mul_le_self 4294967295 cap
      omega
    · have hrows : rows ≤ 65535 := by
        rcases hstate with rfl | ⟨_, heq'⟩
        · exact Nat.le_trans (hcap hcapPos) hcapMax
        · contradiction
      have := Nat.mul_le_mul (show rows + 1 ≤ 65536 by omega)
        (show columns ≤ 65535 by omega)
      omega

theorem grid_spec_of_capacity (count cap fuel rows columns : Nat)
    (hcapacity : count ≤ 4294901760 ∨
      (0 < cap ∧ cap ≤ 65535 ∧ count ≤ (4294967295 / cap) * cap))
    (hfuel : count < rows + fuel)
    (hpositive : 1 ≤ columns) (hcolumns : columns ≤ rows)
    (hstate : rows = columns ∨ (0 < cap ∧ columns = cap))
    (hcap : 0 < cap → columns ≤ cap) (hprev : (rows - 1) * columns < count)
    (hbounded : rows * columns < 4294967296) :
    let dims := grid count cap fuel rows columns
    1 ≤ dims.2 ∧ (dims.1 - 1) * dims.2 < count ∧ count ≤ dims.1 * dims.2 := by
  induction fuel generalizing rows columns with
  | zero =>
    have := Nat.mul_le_mul_left (rows - 1) hpositive
    simp only [Nat.mul_one] at this
    omega
  | succ fuel ih =>
    dsimp only
    have hwrap : wrap32 (rows * columns) = rows * columns := Nat.mod_eq_of_lt hbounded
    by_cases hstop : count ≤ rows * columns
    · rw [grid_done _ _ _ _ _ (by rw [hwrap]; exact hstop)]
      exact ⟨hpositive, hprev, hstop⟩
    · have hnext := grid_next_bounded count cap rows columns hcapacity hcolumns hstate hcap
        (by omega)
      have hnextWrap : wrap32 ((rows + 1) * columns) = (rows + 1) * columns :=
        Nat.mod_eq_of_lt hnext
      simp only [grid, hwrap, ite_eq_right hstop, hnextWrap]
      by_cases hprobe : (rows + 1) * columns < count
      · by_cases hinc : cap = 0 ∨ columns < cap
        · rw [ite_eq_left ⟨hprobe, hinc⟩]
          have hsquare : rows = columns := by
            rcases hstate with h | ⟨_, h⟩
            · exact h
            · omega
          have hcolBound : columns + 1 ≤ 65535 := by
            rcases hcapacity with hsmall | ⟨_, hcapMax, _⟩
            · have hlt : columns < 65535 := by
                by_cases h : 65535 ≤ columns
                · have := Nat.mul_le_mul (show 65536 ≤ rows + 1 by omega) h
                  omega
                · omega
              omega
            · omega
          have hlast : rows * (columns + 1) < count := by
            rw [hsquare, Nat.mul_comm]
            simpa only [hsquare] using hprobe
          apply ih (rows + 1) (columns + 1) (by omega) (by omega) (by omega)
            (Or.inl (by omega)) (by omega) (by simpa using hlast)
          have := Nat.mul_le_mul (show rows + 1 ≤ 65535 by omega) hcolBound
          omega
        · simp only [hinc, and_false, ite_false]
          apply ih (rows + 1) columns (by omega) hpositive (by omega) (Or.inr ⟨by omega, by omega⟩)
            hcap (by simpa using (show rows * columns < count by omega)) hnext
      · simp only [hprobe, false_and, ite_false]
        rw [grid_done _ _ _ _ _ (by rw [hnextWrap]; omega)]
        exact ⟨hpositive, by simpa using (show rows * columns < count by omega), Nat.le_of_not_gt hprobe⟩

theorem grid_result (count cap fuel rows columns : Nat)
    (hcolumns : columns ≤ rows)
    (hstate : rows = columns ∨ (0 < cap ∧ columns = cap))
    (hcap : 0 < cap → columns ≤ cap) :
    let dims := grid count cap fuel rows columns
    dims.2 ≤ dims.1 ∧
      (dims.1 = dims.2 ∨ dims.1 = dims.2 + 1 ∨ (0 < cap ∧ dims.2 = cap)) ∧
      (0 < cap → dims.2 ≤ cap) ∧
      (count ≤ wrap32 (dims.1 * dims.2) ∨ dims.1 = rows + fuel) := by
  induction fuel generalizing rows columns with
  | zero =>
    simp only [grid, Nat.add_zero]
    exact ⟨hcolumns, hstate.imp id Or.inr, hcap, Or.inr (by simp)⟩
  | succ fuel ih =>
    dsimp only
    by_cases hstop : count ≤ wrap32 (rows * columns)
    · rw [grid_done _ _ _ _ _ hstop]
      exact ⟨hcolumns, hstate.imp id Or.inr, hcap, Or.inl hstop⟩
    · simp only [grid, ite_eq_right hstop]
      by_cases hprobe : wrap32 ((rows + 1) * columns) < count
      · by_cases hinc : cap = 0 ∨ columns < cap
        · rw [ite_eq_left ⟨hprobe, hinc⟩]
          have hsquare : rows = columns := by
            rcases hstate with h | ⟨_, h⟩
            · exact h
            · omega
          obtain ⟨horder, hshape, hcapped, hfinished⟩ :=
            ih (rows + 1) (columns + 1) (by omega) (Or.inl (by omega)) (by omega)
          exact ⟨horder, hshape, hcapped, hfinished.imp id (by omega)⟩
        · simp only [hinc, and_false, ite_false]
          obtain ⟨horder, hshape, hcapped, hfinished⟩ :=
            ih (rows + 1) columns (by omega) (Or.inr ⟨by omega, by omega⟩) hcap
          exact ⟨horder, hshape, hcapped, hfinished.imp id (by omega)⟩
      · have hnext : count ≤ wrap32 ((rows + 1) * columns) := by omega
        simp only [hprobe, false_and, ite_false, grid_done _ _ _ _ _ hnext]
        refine ⟨by omega, Or.inr ?_, hcap, Or.inl hnext⟩
        exact hstate.imp (by omega) id

theorem grid_capacity_of_spec (count cap rows columns : Nat)
    (hcount : count < 4294967296) (hpositive : 1 ≤ columns) (horder : columns ≤ rows)
    (hprev : (rows - 1) * columns < count) (hstop : count ≤ wrap32 (rows * columns))
    (hshape : rows = columns ∨ rows = columns + 1 ∨ (0 < cap ∧ columns = cap)) :
    count ≤ 4294901760 ∨
      (0 < cap ∧ cap ≤ 65535 ∧ count ≤ (4294967295 / cap) * cap) := by
  have hproduct : rows * columns = (rows - 1) * columns + columns :=
    (congrArg (· * columns) (show rows = rows - 1 + 1 by omega)).trans (Nat.succ_mul ..)
  have hcols : columns ≤ count := by
    have := Nat.mul_le_mul_left (rows - 1) hpositive
    simp only [Nat.mul_one] at this
    omega
  have hbounded : rows * columns < 4294967296 := by
    by_cases h : 4294967296 ≤ rows * columns
    · have hdifference : rows * columns - 4294967296 < count := by omega
      have hwrap : wrap32 (rows * columns) = rows * columns - 4294967296 :=
        (Nat.mod_eq_sub_mod h).trans (Nat.mod_eq_of_lt (Nat.lt_trans hdifference hcount))
      rw [hwrap] at hstop
      omega
    · omega
  have hcolBound : columns ≤ 65535 := by
    by_cases h : 65536 ≤ columns
    · have := Nat.mul_le_mul (show 65536 ≤ rows by omega) h
      omega
    · omega
  rw [show wrap32 (rows * columns) = rows * columns from Nat.mod_eq_of_lt hbounded] at hstop
  rcases hshape with h | h | ⟨hc, rfl⟩
  · exact Or.inl (Nat.le_trans hstop (Nat.mul_le_mul (show rows ≤ 65536 by omega) hcolBound))
  · exact Or.inl (Nat.le_trans hstop (Nat.mul_le_mul (show rows ≤ 65536 by omega) hcolBound))
  · have hr : rows ≤ 4294967295 / columns := (Nat.le_div_iff_mul_le hc).2 (by omega)
    exact Or.inr ⟨hc, hcolBound, Nat.le_trans hstop (Nat.mul_le_mul_right columns hr)⟩

theorem shape_spec_iff (ids : List Nat) (options : Options)
    (hcount : 2 ≤ ids.length) (hbound : ids.length < 4294967296) :
    (let (rows, columns) := shape ids options
     1 ≤ columns ∧ 2 ≤ rows ∧ (rows - 1) * columns < ids.length ∧
       ids.length ≤ rows * columns) ↔
    ids.length ≤ 4294901760 ∨ (0 < options.maxColumns ∧ options.maxColumns ≤ 65535 ∧
      ids.length ≤ (4294967295 / options.maxColumns) * options.maxColumns) := by
  let count := ids.length
  let cap := options.maxColumns
  have hshape : shape ids options = grid count cap count 1 1 :=
    congrArg (fun n => grid n cap count 1 1) (Nat.mod_eq_of_lt hbound)
  have hresult := grid_result count cap count 1 1 (by decide) (Or.inl rfl) (by omega)
  rw [hshape]
  generalize hdims : grid count cap count 1 1 = dims at hresult ⊢
  rcases dims with ⟨rows, columns⟩
  dsimp only at hresult ⊢
  constructor
  · rintro ⟨hpositive, _, hprev, _⟩
    obtain ⟨horder, hform, _, hstop | hout⟩ := hresult
    · exact grid_capacity_of_spec count cap rows columns hbound hpositive horder hprev hstop hform
    · have := Nat.mul_le_mul_left (rows - 1) hpositive
      simp only [Nat.mul_one] at this
      omega
  · intro hcapacity
    have hspec := grid_spec_of_capacity count cap count 1 1 hcapacity (by omega)
      (by decide) (by decide) (Or.inl rfl) (by omega) (by change 0 < count; omega) (by decide)
    rw [hdims] at hspec
    have hrows : 2 ≤ rows := by
      have horder := hresult.1
      have hcols := hspec.1
      have hcover := hspec.2.2
      by_cases hr : rows = 1
      · simp [hr, show columns = 1 by omega] at hcover
        omega
      · omega
    exact ⟨hspec.1, hrows, hspec.2⟩

theorem shape_spec (ids : List Nat) (options : Options)
    (hcount : 2 ≤ ids.length) (hbound : ids.length < 4294967296)
    (hcapacity : ids.length ≤ 4294901760 ∨ (0 < options.maxColumns ∧ options.maxColumns ≤ 65535 ∧
      ids.length ≤ (4294967295 / options.maxColumns) * options.maxColumns)) :
    let (rows, columns) := shape ids options
    1 ≤ columns ∧ 2 ≤ rows ∧ (rows - 1) * columns < ids.length ∧
      ids.length ≤ rows * columns :=
  (shape_spec_iff ids options hcount hbound).2 hcapacity

theorem shape_wrap_step :
    grid 4294967295 2 1 2147483648 2 = (2147483649, 2) := by
  decide

theorem shape_wrap_counterexample :
    ∃ ids : List Nat, ids.length = 4294967295 ∧
      ¬(let (rows, columns) := shape ids { maxColumns := 2 }
        1 ≤ columns ∧ 2 ≤ rows ∧ (rows - 1) * columns < ids.length ∧ ids.length ≤ rows * columns) := by
  have fails (ids : List Nat) (hcount : ids.length = 4294967295) :
      ¬(let (rows, columns) := shape ids { maxColumns := 2 }
        1 ≤ columns ∧ 2 ≤ rows ∧ (rows - 1) * columns < ids.length ∧ ids.length ≤ rows * columns) := by
    rw [shape_spec_iff (hcount := by omega) (hbound := by omega), hcount]
    decide
  have existsLength (count : Nat) : ∃ ids : List Nat, ids.length = count :=
    ⟨List.replicate count 0, List.length_replicate⟩
  obtain ⟨ids, hcount⟩ := existsLength 4294967295
  exact ⟨ids, hcount, fails ids hcount⟩

theorem gridFits_of_window (root : Cell) (ids : List Nat) (options : Options)
    (hcount : 2 ≤ ids.length) (hbound : ids.length < 4294967296)
    (hcapacity : ids.length ≤ 4294901760 ∨ (0 < options.maxColumns ∧ options.maxColumns ≤ 65535 ∧
      ids.length ≤ (4294967295 / options.maxColumns) * options.maxColumns))
    (hwidth : 2 * (shape ids options).2 - 1 ≤ root.sx)
    (hheight : (shape ids options).1 - 1 ≤ root.sy)
    (hrows : (shape ids options).1 ≤ 2147483648) : GridFits root ids options := by
  have hspec := shape_spec ids options hcount hbound hcapacity
  unfold GridFits
  cases hshape : shape ids options with
  | mk rows columns =>
    rw [hshape] at hspec hwidth hheight hrows
    exact ⟨hspec.1, hspec.2.1, hspec.2.2.1, hspec.2.2.2, hwidth, hheight, by omega⟩

theorem gridFits_of_bounded_window (root : Cell) (ids : List Nat) (options : Options)
    (hcount : 2 ≤ ids.length) (hbound : ids.length < 4294967296)
    (hcapacity : ids.length ≤ 4294901760 ∨ (0 < options.maxColumns ∧ options.maxColumns ≤ 65535 ∧
      ids.length ≤ (4294967295 / options.maxColumns) * options.maxColumns))
    (hy : root.sy < 2147483648)
    (hwidth : 2 * (shape ids options).2 - 1 ≤ root.sx)
    (hheight : (shape ids options).1 - 1 ≤ root.sy) : GridFits root ids options :=
  gridFits_of_window root ids options hcount hbound hcapacity hwidth hheight (by omega)

theorem gridFits_window_counterexample (ids : List Nat) (hcount : ids.length = 2147483649) :
    let root := pane 0 1 2147483648
    let options : Options := { maxColumns := 1 }
    let (rows, columns) := shape ids options
    2 * columns - 1 ≤ root.sx ∧ rows - 1 ≤ root.sy ∧ ¬GridFits root ids options := by
  let options : Options := { maxColumns := 1 }
  have hshape : shape ids options = grid ids.length 1 ids.length 1 1 :=
    congrArg (fun n => grid n 1 ids.length 1 1) (Nat.mod_eq_of_lt (by omega))
  have hspec := shape_spec ids options (by omega) (by omega) (Or.inl (by omega))
  have hresult := grid_result ids.length 1 ids.length 1 1 (by decide) (Or.inl rfl) (by omega)
  rw [← hshape] at hresult
  change let (rows, columns) := shape ids options
    2 * columns - 1 ≤ (pane 0 1 2147483648).sx ∧ rows - 1 ≤ (pane 0 1 2147483648).sy ∧
      ¬GridFits (pane 0 1 2147483648) ids options
  unfold GridFits
  generalize hdims : shape ids options = dims at hresult hspec ⊢
  rcases dims with ⟨rows, columns⟩
  have hcap := hresult.2.2.1 (by decide)
  obtain ⟨hcol, _, hprev, hcover⟩ := hspec
  have hone : columns = 1 := by omega
  subst columns
  simp only [Nat.mul_one] at hprev hcover
  have hrows : rows = 2147483649 := by omega
  subst rows
  rw [hcount]
  decide

end Tmuxspec.Preset
