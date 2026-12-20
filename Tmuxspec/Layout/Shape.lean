import Tmuxspec.Layout.Run

namespace Tmuxspec

inductive Shape where
  | pane (id : Nat)
  | node (dir : Dir) (children : List Shape)
deriving Repr

namespace Cell

mutual
def shape : Cell → Shape
  | .pane id _ _ => .pane id
  | .node d _ _ cs => .node d (shapes cs)
def shapes : List Cell → List Shape
  | [] => []
  | c :: cs => c.shape :: shapes cs
end

variable {extra : Nat}

@[simp] private theorem shape_resz (t : Dir) (f : Nat → Nat) (c : Cell) :
    (c.resz t f).shape = c.shape := by
  cases t <;> cases c <;> rfl

mutual
theorem shape_grow1 (t : Dir) (c : Cell) : (grow1 t c).shape = c.shape := by
  cases c with
  | pane id sx sy => simp [grow1]
  | node d sx sy cs =>
    by_cases h : d = t
    · simp [grow1, h, shape, shapes_growFirst t cs]
    · simp [grow1, h, shape, shapes_growAll t cs]
theorem shapes_growFirst (t : Dir) (cs : List Cell) :
    shapes (growFirst t cs) = shapes cs := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [growFirst, shapes, shape_grow1 t c]
theorem shapes_growAll (t : Dir) (cs : List Cell) :
    shapes (growAll t cs) = shapes cs := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [growAll, shapes, shape_grow1 t c, shapes_growAll t cs]
end

mutual
theorem shape_shrink1 (t : Dir) (c : Cell) : (shrink1 extra t c).shape = c.shape := by
  cases c with
  | pane id sx sy => simp [shrink1]
  | node d sx sy cs =>
    by_cases h : d = t
    · simp [shrink1, h, shape, shapes_shrinkFirst t cs]
    · simp [shrink1, h, shape, shapes_shrinkAll t cs]
theorem shapes_shrinkFirst (t : Dir) (cs : List Cell) :
    shapes (shrinkFirst extra t cs) = shapes cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    by_cases h : 0 < check extra t c
    · simp [shrinkFirst, h, shapes, shape_shrink1 t c]
    · simp [shrinkFirst, h, shapes, shapes_shrinkFirst t cs]
theorem shapes_shrinkAll (t : Dir) (cs : List Cell) :
    shapes (shrinkAll extra t cs) = shapes cs := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [shrinkAll, shapes, shape_shrink1 t c, shapes_shrinkAll t cs]
end

theorem shapes_growPass (t : Dir) (k : Nat) (cs : List Cell) :
    shapes (growPass t k cs).2 = shapes cs := by
  induction cs generalizing k with
  | nil => cases k <;> rfl
  | cons c cs ih =>
    cases k with
    | zero => rfl
    | succ k => simp [growPass, shapes, shape_grow1, ih]

theorem shapes_shrinkPass (t : Dir) (k : Nat) (cs : List Cell) :
    shapes (shrinkPass extra t k cs).2 = shapes cs := by
  induction cs generalizing k with
  | nil => cases k <;> rfl
  | cons c cs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      by_cases h : 0 < check extra t c <;> simp [shrinkPass, h, shapes, shape_shrink1, ih]

theorem shapes_growLoop (t : Dir) (fuel k : Nat) (cs : List Cell) :
    shapes (growLoop t fuel k cs) = shapes cs := by
  induction fuel generalizing k cs with
  | zero => rfl
  | succ fuel ih =>
    simp only [growLoop]
    split <;> simp [ih, shapes_growPass]

theorem shapes_shrinkLoop (t : Dir) (fuel k : Nat) (cs : List Cell) :
    shapes (shrinkLoop extra t fuel k cs) = shapes cs := by
  induction fuel generalizing k cs with
  | zero => rfl
  | succ fuel ih =>
    simp only [shrinkLoop]
    split <;> simp [ih, shapes_shrinkPass]

mutual
theorem shape_grow (t : Dir) (k : Nat) (c : Cell) : (grow t k c).shape = c.shape := by
  cases c with
  | pane id sx sy => simp [grow]
  | node d sx sy cs =>
    by_cases h : d = t
    · simp [grow, h, shape, shapes_growLoop]
    · simp [grow, h, shape, shapes_growEach t k cs]
theorem shapes_growEach (t : Dir) (k : Nat) (cs : List Cell) :
    shapes (growEach t k cs) = shapes cs := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [growEach, shapes, shape_grow t k c, shapes_growEach t k cs]
end

mutual
theorem shape_shrink (t : Dir) (k : Nat) (c : Cell) :
    (shrink extra t k c).shape = c.shape := by
  cases c with
  | pane id sx sy => simp [shrink]
  | node d sx sy cs =>
    by_cases h : d = t
    · simp [shrink, h, shape, shapes_shrinkLoop]
    · simp [shrink, h, shape, shapes_shrinkEach t k cs]
theorem shapes_shrinkEach (t : Dir) (k : Nat) (cs : List Cell) :
    shapes (shrinkEach extra t k cs) = shapes cs := by
  cases cs with
  | nil => rfl
  | cons c cs => simp [shrinkEach, shapes, shape_shrink t k c, shapes_shrinkEach t k cs]
end

theorem shapes_modAt (f : Cell → Cell) (hf : ∀ c, (f c).shape = c.shape)
    (i : Nat) (cs : List Cell) : shapes (modAt f i cs) = shapes cs := by
  induction cs generalizing i with
  | nil => cases i <;> rfl
  | cons c cs ih => cases i <;> simp [modAt, shapes, hf, ih]

theorem shapes_transfer (t : Dir) (s i j : Nat) (cs : List Cell) :
    shapes (transfer extra t s i j cs) = shapes cs := by
  rw [transfer, shapes_modAt _ (shape_shrink t s), shapes_modAt _ (shape_grow t s)]

theorem shapes_resizeStep (t : Dir) (up : Bool) (i needed : Nat) (cs : List Cell) :
    shapes (resizeStep extra t up i needed cs).2 = shapes cs := by
  cases up
  · change shapes (shrinkStep extra t i needed cs).2 = shapes cs
    unfold shrinkStep
    cases hf : findDown extra t cs i with
    | none => rfl
    | some j =>
      dsimp only
      split
      · exact shapes_transfer _ _ _ _ _
      · rfl
  · simp only [resizeStep, ↓reduceIte, growStep]
    cases findRemove extra t i cs <;> simp [shapes_transfer]

theorem shapes_resizeLoop (t : Dir) (up : Bool) (i fuel needed : Nat) (cs : List Cell) :
    shapes (resizeLoop extra t up i fuel needed cs) = shapes cs := by
  induction fuel generalizing needed cs with
  | zero => rfl
  | succ fuel ih =>
    simp only [resizeLoop]
    split
    · rfl
    · split <;> simp [ih, shapes_resizeStep]

theorem shapes_resizeAt (t : Dir) (amount : Amount) (i : Nat) (cs : List Cell) :
    shapes (resizeAt extra t amount i cs) = shapes cs := by
  simp only [resizeAt]
  split
  · rfl
  · split <;> exact shapes_resizeLoop _ _ _ _ _ _

mutual
theorem resize_shape (target : Nat) (t : Dir) (amount : Amount) (c result : Cell)
    (h : resize extra target t amount c = .done result) : result.shape = c.shape := by
  cases c with
  | pane id sx sy => by_cases he : id = target <;> simp [resize, he] at h
  | node d sx sy cs =>
    simp only [resize] at h
    cases hr : resizeList extra target t amount cs with
    | missing => simp [hr] at h
    | pending i =>
      by_cases hd : d = t
      · simp [hr, hd] at h
        subst result
        simp [shape, hd, shapes_resizeAt]
      · simp [hr, hd] at h
    | done resultChildren =>
      simp [hr] at h
      subst result
      simp [shape, resizeList_shape target t amount cs resultChildren hr]
theorem resizeList_shape (target : Nat) (t : Dir) (amount : Amount)
    (cs result : List Cell) (h : resizeList extra target t amount cs = .done result) :
    shapes result = shapes cs := by
  cases cs with
  | nil => simp [resizeList] at h
  | cons c cs =>
    simp only [resizeList] at h
    cases hr : resize extra target t amount c with
    | pending => simp [hr] at h
    | done resultCell =>
      simp [hr] at h
      subst result
      simp [shapes, resize_shape target t amount c resultCell hr]
    | missing =>
      cases hl : resizeList extra target t amount cs with
      | missing => simp [hr, hl] at h
      | pending => simp [hr, hl] at h
      | done resultTail =>
        simp [hr, hl] at h
        subst result
        simp [shapes, resizeList_shape target t amount cs resultTail hl]
end

theorem shape_fitAxis (t : Dir) (size : Nat) (c : Cell) :
    (fitAxis extra t size c).shape = c.shape := by
  unfold fitAxis
  split <;> simp [shape_grow, shape_shrink]

theorem resizeWindow_shape (sx sy : Nat) (c : Cell) :
    (resizeWindow extra sx sy c).shape = c.shape := by
  simp [resizeWindow, shape_fitAxis]

end Cell

def Cmd.isResize : Cmd → Bool
  | .resize .. | .resizeTo .. | .window .. => true
  | _ => false

namespace Layout

variable {extra : Nat}

theorem refit_shape (l : Layout) : (l.refit extra).root.shape = l.root.shape := by
  unfold refit
  split
  · exact Cell.resizeWindow_shape _ _ _
  · rfl

theorem step_resize_shape (l : Layout) (cmd : Cmd) (h : cmd.isResize = true) :
    (l.step cmd extra).root.shape = l.root.shape := by
  cases cmd with
  | resize target t change =>
    simp only [step, exec]
    cases hr : resize extra target t (.rel change) l.root with
    | missing => exact refit_shape l
    | pending => exact refit_shape l
    | done result =>
      exact (refit_shape { l with root := result }).trans (Cell.resize_shape _ _ _ _ _ hr)
  | resizeTo target t size =>
    simp only [step, exec]
    cases hr : resize extra target t (.abs (size.resolve (l.root.sz t))) l.root with
    | missing => exact refit_shape l
    | pending => exact refit_shape l
    | done result =>
      exact (refit_shape { l with root := result }).trans (Cell.resize_shape _ _ _ _ _ hr)
  | window sx sy =>
    by_cases bounds : WindowSizeInBounds sx sy
    · simp only [step, exec, ite_eq_left bounds]
      exact refit_shape { l with manual := some (sx, sy) }
    · simp only [step, exec, ite_eq_right bounds]
  | _ => simp [Cmd.isResize] at h

end Layout

theorem resize_keeps_shape (cmds : List Cmd) (l : Layout)
    (h : ∀ cmd ∈ cmds, cmd.isResize = true) : (l.run cmds).root.shape = l.root.shape := by
  induction cmds generalizing l with
  | nil => rfl
  | cons cmd cmds ih =>
    exact (ih (l.step cmd) (fun c hc => h c (List.mem_cons_of_mem _ hc))).trans
      (l.step_resize_shape cmd (h cmd (by simp)))

end Tmuxspec
