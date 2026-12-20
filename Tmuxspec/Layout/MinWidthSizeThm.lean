import Tmuxspec.Layout.BorderWf
import Tmuxspec.Layout.FitThm

namespace Tmuxspec

open Cell

theorem check_mapBorderHeight_lr (extra : Nat) (top : Bool) (f : Nat → Nat) (c : Cell) :
    check extra .lr (c.mapBorderHeight top f) = check extra .lr c := by
  induction c using Cell.induct with
  | hp id sx sy => rfl
  | hn d sx sy cs ih =>
    simp only [Cell.mapBorderHeight, check]
    clear sx sy
    cases d with
    | lr =>
      simp only [↓reduceIte]
      induction cs with
      | nil => rfl
      | cons a rest ihl =>
        simp only [Cell.mapBorderHeights, beq_self_eq_true, ↓reduceIte, checkSum]
        rw [ih a (by simp), ihl (fun x hx => ih x (by simp [hx]))]
    | tb =>
      simp only [reduceCtorEq, ↓reduceIte]
      induction cs with
      | nil => rfl
      | cons a rest ihl =>
        cases top with
        | true =>
          simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
            Bool.false_eq_true, ↓reduceIte]
          cases rest with
          | nil => rw [checkMin_single, checkMin_single, ih a (by simp)]
          | cons b bs => rw [checkMin_cons, checkMin_cons, ih a (by simp)]
        | false =>
          cases rest with
          | nil =>
            simp only [Cell.mapBorderHeights, show (Dir.tb == Dir.lr) = false from rfl,
              Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
            rw [checkMin_single, checkMin_single, ih a (by simp)]
          | cons b bs =>
            rw [mapBorderHeights_tb_false_cons_cons]
            have hne := mapBorderHeights_tb_false_ne_nil f b bs
            have hr := ihl (fun x hx => ih x (by simp [hx]))
            cases htail : Cell.mapBorderHeights false f .tb (b :: bs) with
            | nil => simp [htail] at hne
            | cons b' bs' =>
              rw [htail] at hr
              rw [checkMin_cons, checkMin_cons, hr]

theorem wf_resizeWindowBorder (border : Option Bool) (extra sx sy : Nat) (c : Cell) (h : WF c) :
    WF (resizeWindowBorder border extra sx sy c) := by
  cases border with
  | none => exact wf_resizeWindow (extra := extra) sx sy c h
  | some top =>
    exact wf_mapBorderHeight_add top true _
      (borderWF_resizeWindow (extra := extra) top sx (max 1 (sy - 1)) true _ (borderWF_map_sub top c h))

theorem wf_refitBorder (border : Option Bool) (extra : Nat) (l : Layout) (h : WF l.root) :
    WF (l.refitBorder border extra).root := by
  unfold Layout.refitBorder
  split
  · exact wf_resizeWindowBorder border extra _ _ l.root h
  · exact h

theorem wf_step_resize (extra : Nat) (l : Layout) (cmd : Cmd)
    (h : WF l.root) (kind : cmd.isResize = true) : WF (l.step cmd extra).root :=
  Layout.step_wf l cmd (by cases cmd <;> simp_all [Cmd.isResize, Cmd.mayBreakTiling]) h

theorem shape_resizeWindowBorder (border : Option Bool) (extra sx sy : Nat) (c : Cell) :
    (resizeWindowBorder border extra sx sy c).shape = c.shape := by
  cases border with
  | none => exact Cell.resizeWindow_shape (extra := extra) sx sy c
  | some top =>
    simp only [resizeWindowBorder, mapBorderHeight_shape, Cell.resizeWindow_shape]

theorem shape_refitBorder (border : Option Bool) (extra : Nat) (l : Layout) :
    (l.refitBorder border extra).root.shape = l.root.shape := by
  unfold Layout.refitBorder
  split
  · exact shape_resizeWindowBorder ..
  · rfl

theorem refit_paneOrder (extra : Nat) (l : Layout) : (l.refit extra).paneOrder = l.paneOrder := by
  unfold Layout.refit
  split <;> rfl

theorem refitBorder_paneOrder (border : Option Bool) (extra : Nat) (l : Layout) :
    (l.refitBorder border extra).paneOrder = l.paneOrder := by
  unfold Layout.refitBorder
  split <;> rfl

theorem ids_refitBorder (border : Option Bool) (extra : Nat) (l : Layout) :
    (l.refitBorder border extra).root.paneIds = l.root.paneIds :=
  LayoutIds.ids_of_shape (shape_refitBorder border extra l)

theorem refit_ids (extra : Nat) (l : Layout) : (l.refit extra).paneIds = l.paneIds := by
  change (l.refit extra).paneOrder.getD (l.refit extra).root.paneIds = l.paneOrder.getD l.root.paneIds
  rw [refit_paneOrder, LayoutIds.ids_refit]

theorem refitBorder_ids (border : Option Bool) (extra : Nat) (l : Layout) :
    (l.refitBorder border extra).paneIds = l.paneIds := by
  change (l.refitBorder border extra).paneOrder.getD (l.refitBorder border extra).root.paneIds =
    l.paneOrder.getD l.root.paneIds
  rw [refitBorder_paneOrder, ids_refitBorder]

theorem step_paneOrder_resize (extra : Nat) (l : Layout) (cmd : Cmd) (kind : cmd.isResize = true) :
    (l.step cmd extra).paneOrder = l.paneOrder := by
  cases cmd <;> simp [Cmd.isResize] at kind
  case resize target dir change =>
    cases h : resize extra target dir (.rel change) l.root <;>
      simp only [Layout.step, Layout.exec, h, refit_paneOrder]
  case resizeTo target dir size =>
    cases h : resize extra target dir (.abs (size.resolve (l.root.sz dir))) l.root <;>
      simp only [Layout.step, Layout.exec, h, refit_paneOrder]
  case window sx sy =>
    by_cases h : Layout.WindowSizeInBounds sx sy
    · simp only [Layout.step, Layout.exec, ite_eq_left h, refit_paneOrder]
    · simp only [Layout.step, Layout.exec, ite_eq_right h]

theorem step_window_of_bounds (extra : Nat) (l : Layout) {sx sy : Nat}
    (bounds : Layout.WindowSizeInBounds sx sy) :
    l.step (.window sx sy) extra = { l with root := resizeWindow extra sx sy l.root, manual := some (sx, sy) } := by
  simp only [Layout.step, Layout.exec, ite_eq_left bounds]
  rfl

theorem resizeWindowBorder_idempotent (border : Option Bool) (extra sx sy : Nat) (c : Cell) :
    resizeWindowBorder border extra sx sy (resizeWindowBorder border extra sx sy c) =
      resizeWindowBorder border extra sx sy c := by
  cases border with
  | none => exact resizeWindow_idempotent extra sx sy c
  | some top =>
    simp only [resizeWindowBorder, mapBorderHeight_sub_add, resizeWindow_idempotent]

theorem check_le_sz {extra : Nat} {t : Dir} {c : Cell} (hwf : WF c) :
    check extra t c ≤ c.sz t :=
  Nat.le_trans (check_le_check extra t c) (borderWF_check_le_sz ((borderWF_false_iff true c).mpr hwf))

theorem check_fitAxis_eq_zero_of_le {extra : Nat} {t : Dir} {size : Nat} {c : Cell}
    (hwf : WF c) (hle : size ≤ c.sz t - check extra t c) :
    check extra t (fitAxis extra t size c) = 0 := by
  have hleSz := check_le_sz (extra := extra) (t := t) hwf
  unfold fitAxis
  by_cases hgrow : c.sz t ≤ size
  · have hchk0 : check extra t c = 0 := by omega
    have heq : size - c.sz t = 0 := by omega
    simp only [hgrow, ↓reduceIte, heq, grow_zero, hchk0]
  · simp only [hgrow, ↓reduceIte]
    have hmin : min (c.sz t - size) (check extra t c) = check extra t c :=
      Nat.min_eq_right (by omega)
    rw [hmin]
    have h := check_shrink extra t (check extra t c) c (Nat.le_refl _)
    omega

theorem resizeWindow_check_zero {extra sx sy : Nat} {c : Cell} (hwf : WF c)
    (hx : sx ≤ c.sx - check extra .lr c) (hy : sy ≤ c.sy - check 0 .tb c) :
    check extra .lr (resizeWindow extra sx sy c) = 0 ∧
    check 0 .tb (resizeWindow extra sx sy c) = 0 := by
  unfold resizeWindow
  have hwf1 : WF (fitAxis extra .lr sx c) := wf_fitAxis (extra := extra) .lr sx c hwf
  have hcx : check extra .lr (fitAxis extra .lr sx c) = 0 :=
    check_fitAxis_eq_zero_of_le hwf hx
  have hcx' : check extra .lr (fitAxis extra .tb sy (fitAxis extra .lr sx c)) = 0 := by
    have := check_fitAxis_flip extra .tb sy (fitAxis extra .lr sx c)
    simpa [Dir.flip, hcx] using this
  have hcy : check 0 .tb (fitAxis extra .tb sy (fitAxis extra .lr sx c)) = 0 := by
    rw [← check_tb extra]
    apply check_fitAxis_eq_zero_of_le hwf1
    have hs := sz_fitAxis_flip extra .lr sx c
    have hc := check_fitAxis_flip extra .lr sx c
    simp only [Dir.flip] at hs hc
    rw [hs, hc, check_tb extra]
    exact hy
  exact ⟨hcx', hcy⟩

mutual
def shapeMinAt (extra : Nat) (t : Dir) : Shape → Nat
  | .pane _ => leafMin extra t
  | .node d cs => if d = t then shapeMinSumAt extra t cs - 1 else shapeMinMaxAt extra t cs
def shapeMinSumAt (extra : Nat) (t : Dir) : List Shape → Nat
  | [] => 0
  | s :: ss => shapeMinAt extra t s + 1 + shapeMinSumAt extra t ss
def shapeMinMaxAt (extra : Nat) (t : Dir) : List Shape → Nat
  | [] => 0
  | s :: ss => max (shapeMinAt extra t s) (shapeMinMaxAt extra t ss)
end

def minSizeAt (extra : Nat) (t : Dir) (c : Cell) : Nat := shapeMinAt extra t c.shape

def LeavesAtLeast (m : Nat) (t : Dir) : Cell → Prop
  | .pane _ sx sy => m ≤ pick t sx sy
  | .node _ _ _ cs => ∀ c ∈ cs, LeavesAtLeast m t c

theorem minSizeAt_eq_of_shape {c₁ c₂ : Cell} (extra : Nat) (t : Dir) (h : c₁.shape = c₂.shape) :
    minSizeAt extra t c₁ = minSizeAt extra t c₂ := by
  simp [minSizeAt, h]

theorem shapeMinSumAt_ge (extra : Nat) (t : Dir) (cs : List Cell) (h : cs ≠ []) :
    1 ≤ shapeMinSumAt extra t (Cell.shapes cs) := by
  cases cs with
  | nil => exact absurd rfl h
  | cons c cs => simp [Cell.shapes, shapeMinSumAt]; omega

theorem span_eq_minSumAt_add_checkSum (extra : Nat) (t : Dir) (cs : List Cell)
    (ih : ∀ c ∈ cs, c.sz t = minSizeAt extra t c + check extra t c) :
    span t cs = shapeMinSumAt extra t (Cell.shapes cs) + checkSum extra t cs := by
  induction cs with
  | nil => simp [Cell.shapes, shapeMinSumAt, checkSum]
  | cons c cs ihl =>
    have hc := ih c (by simp)
    have hr := ihl (fun x hx => ih x (by simp [hx]))
    simp only [span_cons, Cell.shapes, shapeMinSumAt, checkSum, minSizeAt] at hc hr ⊢
    omega

theorem uniform_eq_minMaxAt_add_checkMin (extra : Nat) (t : Dir) (X : Nat) (cs : List Cell)
    (hne : cs ≠ [])
    (ih : ∀ c ∈ cs, X = minSizeAt extra t c + check extra t c) :
    X = shapeMinMaxAt extra t (Cell.shapes cs) + checkMin extra t cs := by
  induction cs with
  | nil => exact absurd rfl hne
  | cons a rest ihl =>
    have ha := ih a (by simp)
    cases rest with
    | nil =>
      simp only [Cell.shapes, shapeMinMaxAt, checkMin_single, minSizeAt] at ha ⊢
      omega
    | cons b bs =>
      have hr := ihl (by simp) (fun x hx => ih x (by simp [hx]))
      simp only [Cell.shapes, shapeMinMaxAt, checkMin_cons, minSizeAt] at ha hr ⊢
      omega

theorem sz_eq_minSizeAt_add_check (extra : Nat) (t : Dir) (c : Cell) :
    WF c → LeavesAtLeast (leafMin extra t) t c →
    c.sz t = minSizeAt extra t c + check extra t c := by
  induction c using Cell.induct with
  | hp id sx sy =>
    intro _ hmin
    simp only [LeavesAtLeast] at hmin
    cases t <;> simp [minSizeAt, Cell.shape, shapeMinAt, check, leafMin, Cell.sz, Cell.sx, Cell.sy, pick] at hmin ⊢ <;> omega
  | hn d sx sy cs ih =>
    intro h hmin
    rw [wf_node_iff] at h
    obtain ⟨hlen, hfit, hspan⟩ := h
    have hne : cs ≠ [] := by intro h0; simp [h0] at hlen
    simp only [LeavesAtLeast] at hmin
    by_cases hdt : d = t
    · subst hdt
      have hsum := span_eq_minSumAt_add_checkSum extra d cs (fun x hx => ih x hx (hfit x hx).1 (hmin x hx))
      have hge := shapeMinSumAt_ge extra d cs hne
      simp only [minSizeAt, Cell.shape, shapeMinAt, check, ↓reduceIte, Cell.sz, Cell.sx, Cell.sy]
      omega
    · have ht := Dir.eq_flip_of_ne hdt
      subst ht
      have hall : ∀ x ∈ cs, pick d.flip sx sy = minSizeAt extra d.flip x + check extra d.flip x := by
        intro x hx
        have hfx := hfit x hx
        rw [← hfx.2]
        exact ih x hx hfx.1 (hmin x hx)
      have hminEq := uniform_eq_minMaxAt_add_checkMin extra d.flip (pick d.flip sx sy) cs hne hall
      simp only [minSizeAt, Cell.shape, shapeMinAt, check, hdt, ↓reduceIte, Cell.sz, Cell.sx, Cell.sy]
      exact hminEq

theorem minWidth_ge_base (extra : Nat) (c : Cell) :
    c.sx - check 0 .lr c ≤ c.sx - check extra .lr c := by
  have h := check_le_check extra .lr c
  omega

theorem sz_resizeWindow_of_leavesAtLeast {extra sx sy : Nat} {c : Cell}
    (h : WF c) (hleaves : LeavesAtLeast (1 + extra) .lr c) :
    (resizeWindow extra sx sy c).sx = max sx (minSizeAt extra .lr c) ∧
    (resizeWindow extra sx sy c).sy = max sy (c.sy - check 0 .tb c) := by
  obtain ⟨hx, hy⟩ := sz_resizeWindow extra sx sy c
  have heq := sz_eq_minSizeAt_add_check extra .lr c h hleaves
  have hsx : c.sz .lr = c.sx := by cases c <;> rfl
  rw [hsx] at heq
  exact ⟨by rw [hx]; omega, hy⟩

end Tmuxspec
