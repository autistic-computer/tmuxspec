import Tmuxspec.Layout.Shape
import Tmuxspec.Layout.Theorems
import Tmuxspec.Layout.BorderWf
import Tmuxspec.Layout.MinWidthSizeThm
import Tmuxspec.Server.PanesFloatingThm

namespace Tmuxspec.Server.Sizes

open Tmuxspec (Cell Dir Layout Rect Shape WF Cmd BorderWF
  mapBorderHeight_compose mapBorderHeight_id mapBorderHeight_sub_add mapBorderHeight_shape
  mapBorderHeight_sx mapBorderHeight_sy mapBorderHeight_paneIds
  borderWF_false_iff borderWF_of_wf borderWF_sz_lr borderWF_sz_tb_false
  borderWF_map_sub wf_mapBorderHeight_add borderWF_resz_node borderWF_grow1
  borderWF_growPass borderWF_growLoop borderWF_grow borderWF_sz_pos_of_check
  borderWF_shrinkFirst borderWF_shrink1 borderWF_shrinkPass borderWF_shrinkLoop
  borderWF_shrink borderWF_fitAxis borderWF_resizeWindow)
open Tmuxspec.Cell (check checkSum checkMin grow grow1 growFirst growAll growEach
  shrink shrink1 shrinkFirst shrinkAll shrinkEach)

mutual
def shapeMin (t : Dir) : Shape → Nat
  | .pane _ => 1
  | .node d cs => if d = t then shapeMinSum t cs - 1 else shapeMinMax t cs
def shapeMinSum (t : Dir) : List Shape → Nat
  | [] => 0
  | s :: ss => shapeMin t s + 1 + shapeMinSum t ss
def shapeMinMax (t : Dir) : List Shape → Nat
  | [] => 0
  | s :: ss => max (shapeMin t s) (shapeMinMax t ss)
end

def minSize (t : Dir) (c : Cell) : Nat := shapeMin t c.shape

theorem minSize_eq_of_shape {c₁ c₂ : Cell} (t : Dir) (h : c₁.shape = c₂.shape) :
    minSize t c₁ = minSize t c₂ := by
  simp [minSize, h]

theorem shapeMin_pos (t : Dir) (c : Cell) : WF c → 1 ≤ minSize t c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro _
    simp [minSize, Cell.shape, shapeMin]
  | hn d sx sy cs ih =>
    intro h
    rw [Tmuxspec.wf_node_iff] at h
    obtain ⟨hlen, hfit, _⟩ := h
    cases cs with
    | nil => simp at hlen
    | cons a rest =>
      have ha := ih a (by simp) (hfit a (by simp)).1
      simp only [minSize, Cell.shape, shapeMin] at ha ⊢
      by_cases hdt : d = t
      · subst hdt
        simp only [↓reduceIte, Cell.shapes, shapeMinSum]
        omega
      · simp only [hdt, ↓reduceIte, Cell.shapes, shapeMinMax]
        omega

theorem span_eq_minSum_add_checkSum (t : Dir) (cs : List Cell)
    (ih : ∀ c ∈ cs, c.sz t = minSize t c + check 0 t c) :
    Tmuxspec.span t cs = shapeMinSum t (Cell.shapes cs) + checkSum 0 t cs := by
  induction cs with
  | nil => simp [Cell.shapes, shapeMinSum, checkSum]
  | cons c cs ihl =>
    have hc := ih c (by simp)
    have hr := ihl (fun x hx => ih x (by simp [hx]))
    simp only [Tmuxspec.span_cons, Cell.shapes, shapeMinSum, checkSum, minSize] at hc hr ⊢
    omega

theorem shapeMinSum_ge (t : Dir) (cs : List Cell) (h : cs ≠ []) :
    1 ≤ shapeMinSum t (Cell.shapes cs) := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => simp [Cell.shapes, shapeMinSum]; omega

theorem uniform_eq_minMax_add_checkMin (t : Dir) (X : Nat) (cs : List Cell)
    (hne : cs ≠ [])
    (ih : ∀ c ∈ cs, X = minSize t c + check 0 t c) :
    X = shapeMinMax t (Cell.shapes cs) + checkMin 0 t cs := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons a rest ihl =>
    have ha := ih a (by simp)
    cases rest with
    | nil =>
      simp only [Cell.shapes, shapeMinMax, Tmuxspec.checkMin_single, minSize] at ha ⊢
      omega
    | cons b bs =>
      have hr := ihl (by simp) (fun x hx => ih x (by simp [hx]))
      simp only [Cell.shapes, shapeMinMax, Tmuxspec.checkMin_cons, minSize] at ha hr ⊢
      omega

theorem sz_eq_minSize_add_check (t : Dir) (c : Cell) :
    WF c → c.sz t = minSize t c + check 0 t c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro h
    rw [Tmuxspec.wf_pane_iff] at h
    cases t <;> simp [minSize, Cell.shape, shapeMin, check, Cell.leafMin, Cell.sz, Cell.sx, Cell.sy, Tmuxspec.pick] <;> omega
  | hn d sx sy cs ih =>
    intro h
    rw [Tmuxspec.wf_node_iff] at h
    obtain ⟨hlen, hfit, hspan⟩ := h
    have hne : cs ≠ [] := by intro h0; simp [h0] at hlen
    by_cases hdt : d = t
    · subst hdt
      have hsum := span_eq_minSum_add_checkSum d cs (fun x hx => ih x hx (hfit x hx).1)
      have hge := shapeMinSum_ge d cs hne
      simp only [minSize, Cell.shape, shapeMin, check, ↓reduceIte, Cell.sz, Cell.sx, Cell.sy]
      omega
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      have hall : ∀ x ∈ cs, Tmuxspec.pick d.flip sx sy = minSize d.flip x + check 0 d.flip x := by
        intro x hx
        have hfx := hfit x hx
        rw [← hfx.2]
        exact ih x hx hfx.1
      have hmin := uniform_eq_minMax_add_checkMin d.flip (Tmuxspec.pick d.flip sx sy) cs hne hall
      simp only [minSize, Cell.shape, shapeMin, check, hdt, ↓reduceIte, Cell.sz, Cell.sx, Cell.sy]
      exact hmin

theorem minSize_le_sz {t : Dir} {c : Cell} (h : WF c) : minSize t c ≤ c.sz t := by
  have := sz_eq_minSize_add_check t c h
  omega

theorem minSize_le_sz_sameShape {t : Dir} {c c' : Cell} (h : WF c') (same : c'.shape = c.shape) :
    minSize t c ≤ c'.sz t := by
  rw [← minSize_eq_of_shape t same]
  exact minSize_le_sz h

theorem check_eq_zero_iff {t : Dir} {c : Cell} (h : WF c) :
    check 0 t c = 0 ↔ c.sz t = minSize t c := by
  have := sz_eq_minSize_add_check t c h
  omega

theorem sz_fitAxis_same {t : Dir} {size : Nat} {c : Cell} (h : WF c) :
    (Tmuxspec.fitAxis 0 t size c).sz t = max size (minSize t c) := by
  have heq := sz_eq_minSize_add_check t c h
  unfold Tmuxspec.fitAxis
  split <;> simp <;> omega

theorem sz_resizeWindow {sx sy : Nat} {c : Cell} (h : WF c) :
    (Tmuxspec.resizeWindow 0 sx sy c).sx = max sx (minSize .lr c) ∧
    (Tmuxspec.resizeWindow 0 sx sy c).sy = max sy (minSize .tb c) := by
  have h1 : WF (Tmuxspec.fitAxis 0 .lr sx c) := Tmuxspec.wf_fitAxis .lr sx c h
  have hshape : (Tmuxspec.fitAxis 0 .lr sx c).shape = c.shape := Cell.shape_fitAxis .lr sx c
  have hx : (Tmuxspec.resizeWindow 0 sx sy c).sz .lr = max sx (minSize .lr c) := by
    rw [Tmuxspec.resizeWindow]
    have hflip := Tmuxspec.sz_fitAxis_flip 0 .tb sy (Tmuxspec.fitAxis 0 .lr sx c)
    simp only [Dir.flip] at hflip
    rw [hflip, sz_fitAxis_same h]
  have hy : (Tmuxspec.resizeWindow 0 sx sy c).sz .tb = max sy (minSize .tb c) := by
    rw [Tmuxspec.resizeWindow, sz_fitAxis_same h1, minSize_eq_of_shape .tb hshape]
  exact ⟨hx, hy⟩

theorem resz_id (t : Dir) (c : Cell) : c.resz t (fun n => n) = c := by
  cases c <;> cases t <;> rfl

def floorWidth (extra : Nat) (c : Cell) : Nat :=
  c.sx - Cell.check extra .lr c

theorem floorWidth_zero {c : Cell} (h : WF c) : floorWidth 0 c = minSize .lr c := by
  have heq := sz_eq_minSize_add_check .lr c h
  simp only [floorWidth]
  simp only [Cell.sz, Tmuxspec.pick] at heq
  omega

theorem floorWidth_ge_minSize (extra : Nat) {c : Cell} (h : WF c) :
    minSize .lr c ≤ floorWidth extra c := by
  have h0 := floorWidth_zero h
  have hge := Tmuxspec.minWidth_ge_base extra c
  simp only [floorWidth] at h0 ⊢
  omega

theorem floorWidth_le_sx (extra : Nat) (c : Cell) : floorWidth extra c ≤ c.sx :=
  Nat.sub_le _ _

theorem floorWidth_eq_minSizeAt {extra : Nat} {c : Cell} (h : WF c)
    (hleaves : Tmuxspec.LeavesAtLeast (1 + extra) .lr c) :
    floorWidth extra c = Tmuxspec.minSizeAt extra .lr c := by
  have heq := Tmuxspec.sz_eq_minSizeAt_add_check extra .lr c h hleaves
  simp only [floorWidth]
  simp only [Cell.sz, Tmuxspec.pick] at heq
  omega

theorem floorWidth_mapBorderHeight (top : Bool) (f : Nat → Nat) (extra : Nat) (c : Cell) :
    floorWidth extra (c.mapBorderHeight top f) = floorWidth extra c := by
  simp only [floorWidth, mapBorderHeight_sx, Tmuxspec.check_mapBorderHeight_lr]

theorem sz_resizeWindow_floor {extra sx sy : Nat} {c : Cell} (h : WF c) :
    (Tmuxspec.resizeWindow extra sx sy c).sx = max sx (floorWidth extra c) ∧
    (Tmuxspec.resizeWindow extra sx sy c).sy = max sy (minSize .tb c) := by
  obtain ⟨hx, hy⟩ := Tmuxspec.sz_resizeWindow extra sx sy c
  have htb := sz_eq_minSize_add_check .tb c h
  simp only [Cell.sz, Tmuxspec.pick] at htb
  exact ⟨hx, by rw [hy]; omega⟩

theorem resizeBorderStep_window_none (l : Layout) {sx sy : Nat} (extra : Nat := 0)
    (bounds : Layout.WindowSizeInBounds sx sy) :
    Panes.resizeBorderStep none l (.window sx sy) extra =
      { l with root := Tmuxspec.resizeWindow extra sx sy l.root, manual := some (sx, sy) } := by
  simp [Panes.resizeBorderStep, Tmuxspec.step_window_of_bounds extra l bounds]

theorem resizeBorderStep_window_some (top : Bool) (l : Layout) {sx sy : Nat} (extra : Nat := 0)
    (_wf : WF l.root) (bounds : Layout.WindowSizeInBounds sx sy) :
    Panes.resizeBorderStep (some top) l (.window sx sy) extra =
      { l with
        root := (Tmuxspec.resizeWindow extra sx (max 1 (sy - 1))
          (l.root.mapBorderHeight top (· - 1))).mapBorderHeight top (· + 1)
        manual := some (sx, sy) } := by
  have adjBounds : Layout.WindowSizeInBounds sx (max 1 (sy - 1)) := by
    simp only [Layout.WindowSizeInBounds, Layout.windowMinimum, Layout.windowMaximum] at bounds ⊢
    obtain ⟨h1, h2, h3, h4⟩ := bounds
    exact ⟨h1, h2, by omega, by omega⟩
  simp only [Panes.resizeBorderStep, Panes.adjustBorder,
    Tmuxspec.step_window_of_bounds _ _ bounds, Tmuxspec.step_window_of_bounds _ _ adjBounds]

theorem boundedResize_bounds (size : Nat × Nat) :
    Layout.WindowSizeInBounds (max 1 (min 10000 size.1)) (max 1 (min 10000 size.2)) := by
  simp only [Layout.WindowSizeInBounds, Layout.windowMinimum, Layout.windowMaximum]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem resizeBorderStep_window_idempotent (border : Option Bool) (l : Layout) {sx sy : Nat}
    (extra : Nat := 0) (wf : WF l.root) (bounds : Layout.WindowSizeInBounds sx sy)
    (m : Option (Nat × Nat)) :
    let l₁ := { Panes.resizeBorderStep border l (.window sx sy) extra with manual := m }
    { Panes.resizeBorderStep border l₁ (.window sx sy) extra with manual := m } = l₁ := by
  cases border with
  | none =>
    simp [resizeBorderStep_window_none _ extra bounds, Tmuxspec.resizeWindow_idempotent]
  | some top =>
    have h1 := resizeBorderStep_window_some top l extra wf bounds
    have hwf1 : WF ((Tmuxspec.resizeWindow extra sx (max 1 (sy - 1))
        (l.root.mapBorderHeight top (· - 1))).mapBorderHeight top (· + 1)) := by
      simpa using wf_mapBorderHeight_add top true _
        (Tmuxspec.borderWF_resizeWindow (extra := extra) top sx (max 1 (sy - 1)) true _ (borderWF_map_sub top l.root wf))
    dsimp only
    rw [h1]
    rw [resizeBorderStep_window_some top _ extra hwf1 bounds]
    simp [mapBorderHeight_sub_add, Tmuxspec.resizeWindow_idempotent]

theorem resizeBorderStep_window_size_border (top : Bool) (l : Layout) {sx sy : Nat}
    (extra : Nat := 0) (wf : WF l.root) (wfSub : WF (l.root.mapBorderHeight top (· - 1)))
    (bounds : Layout.WindowSizeInBounds sx sy) :
    let l' := Panes.resizeBorderStep (some top) l (.window sx sy) extra
    l'.root.sx = max sx (floorWidth extra l.root) ∧
    l'.root.sy = max sy (minSize .tb l.root + 1) := by
  dsimp only
  rw [resizeBorderStep_window_some top l extra wf bounds]
  obtain ⟨hx, hy⟩ := sz_resizeWindow_floor (extra := extra) (sx := sx) (sy := max 1 (sy - 1)) wfSub
  have hmtb : minSize .tb (l.root.mapBorderHeight top (· - 1)) = minSize .tb l.root :=
    minSize_eq_of_shape .tb (mapBorderHeight_shape top (· - 1) l.root)
  have hmpos : 1 ≤ minSize .tb l.root := shapeMin_pos .tb l.root wf
  have hsy1 : 1 ≤ sy := bounds.2.2.1
  rw [mapBorderHeight_sx, mapBorderHeight_sy, hx, hy, floorWidth_mapBorderHeight, hmtb]
  exact ⟨rfl, by omega⟩


end Tmuxspec.Server.Sizes
