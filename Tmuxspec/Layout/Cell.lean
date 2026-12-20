namespace Tmuxspec

inductive Dir where
  | lr
  | tb
deriving DecidableEq, Repr, Inhabited

namespace Dir

def flip : Dir → Dir
  | lr => tb
  | tb => lr

@[simp] theorem flip_ne (d : Dir) : d.flip ≠ d := by cases d <;> decide

@[simp] theorem ne_flip (d : Dir) : d ≠ d.flip := by cases d <;> decide

theorem eq_flip_of_ne {d t : Dir} (h : d ≠ t) : t = d.flip := by
  cases d <;> cases t <;> simp_all [flip]

end Dir

def pick (t : Dir) (a b : Nat) : Nat :=
  match t with
  | .lr => a
  | .tb => b

inductive Cell where
  | pane (id sx sy : Nat)
  | node (dir : Dir) (sx sy : Nat) (cells : List Cell)
deriving Repr, Inhabited

namespace Cell

theorem induct {P : Cell → Prop} (hp : ∀ id sx sy, P (pane id sx sy))
    (hn : ∀ d sx sy cs, (∀ c ∈ cs, P c) → P (node d sx sy cs)) (c : Cell) : P c :=
  Cell.rec (motive_1 := P) (motive_2 := fun cs => ∀ c ∈ cs, P c) hp
    (fun d sx sy cs ih => hn d sx sy cs ih) (by simp)
    (fun c cs ihc ihcs => by
      intro x hx
      cases hx with
      | head => exact ihc
      | tail _ h => exact ihcs x h) c

def sx : Cell → Nat
  | pane _ sx _ => sx
  | node _ sx _ _ => sx

def sy : Cell → Nat
  | pane _ _ sy => sy
  | node _ _ sy _ => sy

def sz (t : Dir) (c : Cell) : Nat := pick t c.sx c.sy

def resz (t : Dir) (f : Nat → Nat) : Cell → Cell
  | pane id sx sy =>
    match t with
    | .lr => pane id (f sx) sy
    | .tb => pane id sx (f sy)
  | node d sx sy cs =>
    match t with
    | .lr => node d (f sx) sy cs
    | .tb => node d sx (f sy) cs

def isPane (target : Nat) : Cell → Bool
  | pane id _ _ => id == target
  | node _ _ _ _ => false

@[simp] theorem sz_resz (t u : Dir) (f : Nat → Nat) (c : Cell) :
    (c.resz t f).sz u = if u = t then f (c.sz u) else c.sz u := by
  cases c <;> cases t <;> cases u <;> simp [resz, sz, sx, sy, pick]

end Cell

def span (d : Dir) : List Cell → Nat
  | [] => 0
  | c :: cs => c.sz d + 1 + span d cs

@[simp] theorem span_nil (d : Dir) : span d [] = 0 := rfl

@[simp] theorem span_cons (d : Dir) (c : Cell) (cs : List Cell) :
    span d (c :: cs) = c.sz d + 1 + span d cs := rfl

def modAt (f : Cell → Cell) : Nat → List Cell → List Cell
  | _, [] => []
  | 0, c :: cs => f c :: cs
  | i + 1, c :: cs => c :: modAt f i cs

@[simp] theorem length_modAt (f : Cell → Cell) (i : Nat) (cs : List Cell) :
    (modAt f i cs).length = cs.length := by
  induction cs generalizing i with
  | nil => cases i <;> rfl
  | cons c cs ih => cases i <;> simp [modAt, ih]

theorem getElem?_modAt_ne (f : Cell → Cell) {i j : Nat} (h : i ≠ j) (cs : List Cell) :
    (modAt f i cs)[j]? = cs[j]? := by
  induction cs generalizing i j with
  | nil => cases i <;> rfl
  | cons c cs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl h
      | succ j => simp [modAt]
    | succ i =>
      cases j with
      | zero => simp [modAt]
      | succ j => simp [modAt]; exact ih (by omega)

theorem forall_modAt {P : Cell → Prop} (f : Cell → Cell) {i : Nat} {cs : List Cell}
    (hall : ∀ c ∈ cs, P c) (hf : ∀ c, cs[i]? = some c → P (f c)) :
    ∀ c ∈ modAt f i cs, P c := by
  induction cs generalizing i with
  | nil => cases i <;> simp [modAt]
  | cons c cs ih =>
    cases i with
    | zero =>
      intro x hx
      simp [modAt] at hx
      rcases hx with rfl | hx
      · exact hf c (by simp)
      · exact hall x (by simp [hx])
    | succ i =>
      intro x hx
      simp [modAt] at hx
      rcases hx with rfl | hx
      · exact hall x (by simp)
      · exact ih (fun y hy => hall y (by simp [hy])) (fun y hy => hf y (by simpa using hy)) x hx

theorem span_modAt (d : Dir) (f : Cell → Cell) {i : Nat} {cs : List Cell} {c : Cell}
    (h : cs[i]? = some c) : span d (modAt f i cs) + c.sz d = span d cs + (f c).sz d := by
  induction cs generalizing i with
  | nil => simp at h
  | cons a cs ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      simp [modAt]
      omega
    | succ i =>
      simp at h
      have := ih h
      simp [modAt]
      omega

end Tmuxspec
