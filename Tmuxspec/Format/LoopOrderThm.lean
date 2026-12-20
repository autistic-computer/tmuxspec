import Tmuxspec.Server.Formats
import Tmuxspec.Format.LoopThm

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)
open Tmuxspec.Server (State Session Window Winlink Pane Client WellFormed windowById)
open Tmuxspec.Server.Formats (Context Scope given expandIn loopRows loopError
  mergeRows sortRows sortedRows compareSession sessionRows compareLink orderedLinks windowRows windowRow
  comparePane paneRows floatingPaneRank paneZTitleTie compareClient clientRows defaults)

def BytesLt (a b : Bytes) : Prop := List.Lex (· < ·) a b

def BytesLe (a b : Bytes) : Prop := BytesLt a b ∨ a = b

def OptBytesLt : Option Bytes → Option Bytes → Prop
  | none, some _ => True
  | some a, some b => BytesLt a b
  | _, _ => False

def OptBytesLe (a b : Option Bytes) : Prop := OptBytesLt a b ∨ a = b

def OptNatLt : Option Nat → Option Nat → Prop
  | none, some _ => True
  | some a, some b => a < b
  | _, _ => False

def OptNatLe (a b : Option Nat) : Prop := OptNatLt a b ∨ a = b

def RevIf (rev : Bool) (R : α → α → Prop) (a b : α) : Prop :=
  if rev then R b a else R a b

def SessionOrder (order : Order) (a b : Session) : Prop :=
  match order with
  | .index => a.id < b.id ∨ (a.id = b.id ∧ BytesLe a.name b.name)
  | .activity => b.activity < a.activity ∨ (a.activity = b.activity ∧ BytesLe a.name b.name)
  | .creation => a.created < b.created ∨ (a.created = b.created ∧ BytesLe a.name b.name)
  | .natural | .name | .zIndex => BytesLe a.name b.name

def SessionStrictOrder (order : Order) (a b : Session) : Prop :=
  match order with
  | .index => a.id < b.id
  | .activity => b.activity < a.activity ∨ (a.activity = b.activity ∧ BytesLt a.name b.name)
  | .creation => a.created < b.created ∨ (a.created = b.created ∧ BytesLt a.name b.name)
  | .natural | .name | .zIndex => BytesLt a.name b.name

def WindowOrder (st : State) (order : Order) (a b : Winlink) : Prop :=
  match order with
  | .natural | .index => a.index < b.index
  | .name | .zIndex => OptBytesLe ((windowById st a.window).map Window.name)
      ((windowById st b.window).map Window.name)
  | .activity => a.window = b.window
  | .creation => a.window ≤ b.window

def PaneIndexOf (w : Window) (p : Pane) : Option Nat :=
  (w.panes.map Pane.id).idxOf? p.id

def PaneOrder (w : Window) (order : Order) (a b : Pane) : Prop :=
  match order with
  | .creation => a.id < b.id ∨ (a.id = b.id ∧ BytesLe a.title b.title)
  | .activity => a.activePoint < b.activePoint ∨ (a.activePoint = b.activePoint ∧ BytesLe a.title b.title)
  | .index => OptNatLt (PaneIndexOf w a) (PaneIndexOf w b) ∨
      (PaneIndexOf w a = PaneIndexOf w b ∧ BytesLe a.title b.title)
  | .zIndex => floatingPaneRank w a.id < floatingPaneRank w b.id ∨
      (floatingPaneRank w a.id = floatingPaneRank w b.id ∧ BytesLe a.title b.title)
  | .natural | .name => BytesLe a.title b.title

def ClientOrder (order : Order) (a b : Client) : Prop :=
  match order with
  | .activity => b.activity < a.activity ∨ (a.activity = b.activity ∧ BytesLe a.name b.name)
  | .creation => a.created < b.created ∨ (a.created = b.created ∧ BytesLe a.name b.name)
  | .natural | .index | .name | .zIndex => BytesLe a.name b.name

def StableRel (before : α → α → Bool) (R : α → α → Prop) (a b : α) : Prop :=
  (before a b = true ∧ before b a = false) ∨ (before a b = true ∧ before b a = true ∧ R a b)

theorem uint8_compare_eq (a b : UInt8) : compare a b = .eq ↔ a = b := by
  change compareOfLessAndEq a b = .eq ↔ a = b
  unfold compareOfLessAndEq
  by_cases hlt : a < b
  · have hne : a ≠ b := by intro h; subst h; exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hlt)
    simp [hlt, hne]
  · by_cases heq : a = b <;> simp [hlt, heq]

theorem uint8_compare_lt (a b : UInt8) : compare a b = .lt ↔ a < b := by
  change compareOfLessAndEq a b = .lt ↔ a < b
  unfold compareOfLessAndEq
  by_cases hlt : a < b
  · simp [hlt]
  · by_cases heq : a = b <;> simp [hlt, heq]

theorem uint8_compare_gt (a b : UInt8) : compare a b = .gt ↔ b < a := by
  change compareOfLessAndEq a b = .gt ↔ b < a
  unfold compareOfLessAndEq
  by_cases hlt : a < b
  · have hnot : ¬(b < a) := by rw [UInt8.lt_iff_toNat_lt] at hlt ⊢; omega
    simp [hlt, hnot]
  · by_cases heq : a = b
    · subst heq; simp
    · have hgt : b < a := by
        rw [UInt8.lt_iff_toNat_lt] at hlt ⊢
        have hne : a.toNat ≠ b.toNat := fun h => heq (UInt8.toNat_inj.mp h)
        omega
      simp [hlt, heq, hgt]

theorem list_compare_cons (x y : UInt8) (xs ys : Bytes) :
    compare (x :: xs) (y :: ys) = (compare x y).then (compare xs ys) := by
  change List.compareLex compare (x :: xs) (y :: ys) = _
  unfold List.compareLex
  cases compare x y <;> rfl

theorem bytes_compare_eq (a b : Bytes) : compare a b = .eq ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [compare, List.compareLex]
  | cons x xs ih =>
    cases b with
    | nil => simp [compare, List.compareLex]
    | cons y ys =>
      rw [list_compare_cons]
      cases hc : compare x y with
      | lt =>
        have hlt := (uint8_compare_lt x y).mp hc
        have hne : x ≠ y := by intro h; subst h; exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hlt)
        simp [Ordering.then, hne]
      | gt =>
        have hgt := (uint8_compare_gt x y).mp hc
        have hne : x ≠ y := by intro h; subst h; exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hgt)
        simp [Ordering.then, hne]
      | eq =>
        have heq := (uint8_compare_eq x y).mp hc
        subst heq
        simp [Ordering.then, ih ys]

theorem bytes_compare_lt (a b : Bytes) : compare a b = .lt ↔ BytesLt a b := by
  induction a generalizing b with
  | nil => cases b <;> simp [compare, List.compareLex, BytesLt]
  | cons x xs ih =>
    cases b with
    | nil => simp [compare, List.compareLex, BytesLt]
    | cons y ys =>
      rw [list_compare_cons, BytesLt, List.cons_lex_cons_iff]
      cases hc : compare x y with
      | lt => simp [Ordering.then, (uint8_compare_lt x y).mp hc]
      | gt =>
        have hgt := (uint8_compare_gt x y).mp hc
        have hnotlt : ¬(x < y) := by rw [UInt8.lt_iff_toNat_lt] at hgt ⊢; omega
        have hne : x ≠ y := by intro h; subst h; exact Nat.lt_irrefl _ (UInt8.lt_iff_toNat_lt.mp hgt)
        simp [Ordering.then, hnotlt, hne]
      | eq =>
        have heq := (uint8_compare_eq x y).mp hc
        subst heq
        have hnotlt : ¬(x < x) := by rw [UInt8.lt_iff_toNat_lt]; omega
        simp [Ordering.then, hnotlt]
        exact ih ys

theorem bytes_compare_swap (a b : Bytes) : compare a b = (compare b a).swap := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      rw [list_compare_cons, list_compare_cons]
      cases hc : compare x y with
      | lt =>
        have hgt : compare y x = .gt := (uint8_compare_gt y x).mpr ((uint8_compare_lt x y).mp hc)
        simp [Ordering.then, hgt, Ordering.swap]
      | gt =>
        have hlt : compare y x = .lt := (uint8_compare_lt y x).mpr ((uint8_compare_gt x y).mp hc)
        simp [Ordering.then, hlt, Ordering.swap]
      | eq =>
        have heq := (uint8_compare_eq x y).mp hc
        subst heq
        have hsame : compare x x = .eq := (uint8_compare_eq x x).mpr rfl
        simpa [Ordering.then, hsame] using ih ys

theorem bytes_compare_gt (a b : Bytes) : compare a b = .gt ↔ BytesLt b a := by
  rw [bytes_compare_swap a b]
  cases h : compare b a <;> simp [Ordering.swap, ← bytes_compare_lt, h]

theorem bytes_compare_ne_gt (a b : Bytes) : compare a b ≠ .gt ↔ BytesLe a b := by
  cases h : compare a b with
  | lt => simp [BytesLe, (bytes_compare_lt a b).mp h]
  | eq => simp [BytesLe, (bytes_compare_eq a b).mp h]
  | gt =>
    simp only [ne_eq, not_true_eq_false, false_iff, BytesLe, not_or]
    constructor
    · intro hlt; rw [(bytes_compare_lt a b).mpr hlt] at h; exact Ordering.noConfusion h
    · intro heq; rw [(bytes_compare_eq a b).mpr heq] at h; exact Ordering.noConfusion h

theorem bytes_compare_ne_lt (a b : Bytes) : compare a b ≠ .lt ↔ BytesLe b a := by
  rw [bytes_compare_swap a b]
  cases h : compare b a with
  | lt => simp [Ordering.swap, BytesLe, (bytes_compare_lt b a).mp h]
  | eq => simp [Ordering.swap, BytesLe, (bytes_compare_eq b a).mp h]
  | gt =>
    simp only [Ordering.swap, ne_eq, not_true_eq_false, false_iff, BytesLe, not_or]
    constructor
    · intro hlt; rw [(bytes_compare_lt b a).mpr hlt] at h; exact Ordering.noConfusion h
    · intro heq; rw [(bytes_compare_eq b a).mpr heq] at h; exact Ordering.noConfusion h

theorem bytes_lt_trans {a b c : Bytes} (hab : BytesLt a b) (hbc : BytesLt b c) : BytesLt a c := by
  induction a generalizing b c with
  | nil =>
    cases b with
    | nil => cases hab
    | cons _ _ =>
      cases c with
      | nil => cases hbc
      | cons _ _ => exact List.Lex.nil
  | cons x xs ih =>
    cases b with
    | nil => cases hab
    | cons y ys =>
      cases c with
      | nil => cases hbc
      | cons z zs =>
        rw [BytesLt, List.cons_lex_cons_iff] at hab hbc ⊢
        rcases hab with hxy | ⟨rfl, hab'⟩
        · rcases hbc with hyz | ⟨rfl, _⟩
          · left; rw [UInt8.lt_iff_toNat_lt] at hxy hyz ⊢; omega
          · exact Or.inl hxy
        · rcases hbc with hyz | ⟨rfl, hbc'⟩
          · exact Or.inl hyz
          · exact Or.inr ⟨rfl, ih hab' hbc'⟩

theorem nat_compare_eq (a b : Nat) : compare a b = .eq ↔ a = b := by
  change compareOfLessAndEq a b = .eq ↔ a = b
  unfold compareOfLessAndEq
  by_cases hlt : a < b
  · simp [hlt, Nat.ne_of_lt hlt]
  · by_cases heq : a = b <;> simp [hlt, heq]

theorem nat_compare_lt (a b : Nat) : compare a b = .lt ↔ a < b := by
  change compareOfLessAndEq a b = .lt ↔ a < b
  unfold compareOfLessAndEq
  by_cases hlt : a < b
  · simp [hlt]
  · by_cases heq : a = b <;> simp [hlt, heq]

theorem nat_compare_gt (a b : Nat) : compare a b = .gt ↔ b < a := by
  change compareOfLessAndEq a b = .gt ↔ b < a
  unfold compareOfLessAndEq
  by_cases hlt : a < b
  · have : ¬(b < a) := by omega
    simp [hlt, this]
  · by_cases heq : a = b
    · subst heq; simp
    · have : b < a := by omega
      simp [hlt, heq, this]

theorem optBytes_compare_eq (a b : Option Bytes) : compare a b = .eq ↔ a = b := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some _ =>
      change Ordering.lt = Ordering.eq ↔ _
      simp
  | some x =>
    cases b with
    | none =>
      change Ordering.gt = Ordering.eq ↔ _
      simp
    | some y =>
      change compare x y = .eq ↔ some x = some y
      rw [bytes_compare_eq]
      simp

theorem optBytes_compare_lt (a b : Option Bytes) : compare a b = .lt ↔ OptBytesLt a b := by
  cases a with
  | none =>
    cases b with
    | none =>
      change Ordering.eq = Ordering.lt ↔ False
      simp
    | some _ =>
      change Ordering.lt = Ordering.lt ↔ True
      simp
  | some x =>
    cases b with
    | none =>
      change Ordering.gt = Ordering.lt ↔ False
      simp
    | some y =>
      change compare x y = .lt ↔ BytesLt x y
      exact bytes_compare_lt x y

theorem optBytes_compare_swap (a b : Option Bytes) : compare a b = (compare b a).swap := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y => exact bytes_compare_swap x y

theorem optBytes_compare_gt (a b : Option Bytes) : compare a b = .gt ↔ OptBytesLt b a := by
  rw [optBytes_compare_swap a b]
  cases h : compare b a <;> simp [Ordering.swap, ← optBytes_compare_lt, h]

theorem optBytes_compare_ne_gt (a b : Option Bytes) : compare a b ≠ .gt ↔ OptBytesLe a b := by
  cases h : compare a b with
  | lt => simp [OptBytesLe, (optBytes_compare_lt a b).mp h]
  | eq => simp [OptBytesLe, (optBytes_compare_eq a b).mp h]
  | gt =>
    simp only [ne_eq, not_true_eq_false, false_iff, OptBytesLe, not_or]
    constructor
    · intro hlt; rw [(optBytes_compare_lt a b).mpr hlt] at h; exact Ordering.noConfusion h
    · intro heq; rw [(optBytes_compare_eq a b).mpr heq] at h; exact Ordering.noConfusion h

theorem optBytes_compare_ne_lt (a b : Option Bytes) : compare a b ≠ .lt ↔ OptBytesLe b a := by
  rw [optBytes_compare_swap a b]
  cases h : compare b a with
  | lt => simp [Ordering.swap, OptBytesLe, (optBytes_compare_lt b a).mp h]
  | eq => simp [Ordering.swap, OptBytesLe, (optBytes_compare_eq b a).mp h]
  | gt =>
    simp only [Ordering.swap, ne_eq, not_true_eq_false, false_iff, OptBytesLe, not_or]
    constructor
    · intro hlt; rw [(optBytes_compare_lt b a).mpr hlt] at h; exact Ordering.noConfusion h
    · intro heq; rw [(optBytes_compare_eq b a).mpr heq] at h; exact Ordering.noConfusion h

theorem optNat_compare_eq (a b : Option Nat) : compare a b = .eq ↔ a = b := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | some _ =>
      change Ordering.lt = Ordering.eq ↔ _
      simp
  | some x =>
    cases b with
    | none =>
      change Ordering.gt = Ordering.eq ↔ _
      simp
    | some y =>
      change compare x y = .eq ↔ some x = some y
      rw [nat_compare_eq]
      simp

theorem optNat_compare_lt (a b : Option Nat) : compare a b = .lt ↔ OptNatLt a b := by
  cases a with
  | none =>
    cases b with
    | none =>
      change Ordering.eq = Ordering.lt ↔ False
      simp
    | some _ =>
      change Ordering.lt = Ordering.lt ↔ True
      simp
  | some x =>
    cases b with
    | none =>
      change Ordering.gt = Ordering.lt ↔ False
      simp
    | some y =>
      change compare x y = .lt ↔ x < y
      exact nat_compare_lt x y

theorem optNat_compare_swap (a b : Option Nat) : compare a b = (compare b a).swap := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      change compare x y = (compare y x).swap
      cases hc : compare x y with
      | lt => simp [(nat_compare_gt y x).mpr ((nat_compare_lt x y).mp hc), Ordering.swap]
      | gt => simp [(nat_compare_lt y x).mpr ((nat_compare_gt x y).mp hc), Ordering.swap]
      | eq =>
        have heq := (nat_compare_eq x y).mp hc
        subst heq
        simp [Ordering.swap]

theorem optNat_compare_gt (a b : Option Nat) : compare a b = .gt ↔ OptNatLt b a := by
  rw [optNat_compare_swap a b]
  cases h : compare b a <;> simp [Ordering.swap, ← optNat_compare_lt, h]

structure PreorderCmp (cmp : α → α → Ordering) : Prop where
  refl : ∀ a, cmp a a = .eq
  symm : ∀ a b, cmp a b = (cmp b a).swap
  trans : ∀ a b c, cmp a b ≠ .gt → cmp b c ≠ .gt → cmp a c ≠ .gt

theorem preorderCmp_eq : PreorderCmp (fun (_ _ : α) => Ordering.eq) where
  refl _ := rfl
  symm _ _ := rfl
  trans _ _ _ _ _ := by decide

theorem preorderCmp_nat : PreorderCmp (compare : Nat → Nat → Ordering) where
  refl a := (nat_compare_eq a a).mpr rfl
  symm a b := by
    cases hc : compare a b with
    | lt => simp [(nat_compare_gt b a).mpr ((nat_compare_lt a b).mp hc), Ordering.swap]
    | eq => simp [(nat_compare_eq b a).mpr ((nat_compare_eq a b).mp hc).symm, Ordering.swap]
    | gt => simp [(nat_compare_lt b a).mpr ((nat_compare_gt a b).mp hc), Ordering.swap]
  trans a b c hab hbc := by
    intro hgt
    have hac := (nat_compare_gt a c).mp hgt
    have h1 : a ≤ b := by
      cases h : compare a b with
      | lt => exact Nat.le_of_lt ((nat_compare_lt a b).mp h)
      | eq => exact Nat.le_of_eq ((nat_compare_eq a b).mp h)
      | gt => exact (hab h).elim
    have h2 : b ≤ c := by
      cases h : compare b c with
      | lt => exact Nat.le_of_lt ((nat_compare_lt b c).mp h)
      | eq => exact Nat.le_of_eq ((nat_compare_eq b c).mp h)
      | gt => exact (hbc h).elim
    omega

theorem preorderCmp_bytes : PreorderCmp (compare : Bytes → Bytes → Ordering) where
  refl a := (bytes_compare_eq a a).mpr rfl
  symm := bytes_compare_swap
  trans a b c hab hbc := by
    rw [bytes_compare_ne_gt] at hab hbc ⊢
    rcases hab with h1 | rfl
    · rcases hbc with h2 | rfl
      · exact Or.inl (bytes_lt_trans h1 h2)
      · exact Or.inl h1
    · exact hbc

theorem preorderCmp_optBytes : PreorderCmp (compare : Option Bytes → Option Bytes → Ordering) where
  refl a := (optBytes_compare_eq a a).mpr rfl
  symm := optBytes_compare_swap
  trans a b c hab hbc := by
    rw [optBytes_compare_ne_gt] at hab hbc ⊢
    rcases hab with h1 | rfl
    · rcases hbc with h2 | rfl
      · cases a with
        | none =>
          cases b with
          | none => exact False.elim h1
          | some _ =>
            cases c with
            | none => exact False.elim h2
            | some _ => exact Or.inl trivial
        | some x =>
          cases b with
          | none => exact False.elim h1
          | some y =>
            cases c with
            | none => exact False.elim h2
            | some z => exact Or.inl (bytes_lt_trans h1 h2)
      · exact Or.inl h1
    · exact hbc

theorem preorderCmp_optNat : PreorderCmp (compare : Option Nat → Option Nat → Ordering) where
  refl a := (optNat_compare_eq a a).mpr rfl
  symm := optNat_compare_swap
  trans a b c hab hbc := by
    intro hgt
    have hac := (optNat_compare_gt a c).mp hgt
    cases a with
    | none => cases c <;> exact False.elim hac
    | some x =>
      cases c with
      | none =>
        cases b with
        | none => exact hab rfl
        | some _ => exact hbc rfl
      | some z =>
        cases b with
        | none => exact hab rfl
        | some y =>
          have h1 : x ≤ y := by
            cases h : compare x y with
            | lt => exact Nat.le_of_lt ((nat_compare_lt x y).mp h)
            | eq => exact Nat.le_of_eq ((nat_compare_eq x y).mp h)
            | gt => exact (hab h).elim
          have h2 : y ≤ z := by
            cases h : compare y z with
            | lt => exact Nat.le_of_lt ((nat_compare_lt y z).mp h)
            | eq => exact Nat.le_of_eq ((nat_compare_eq y z).mp h)
            | gt => exact (hbc h).elim
          change z < x at hac
          omega

theorem preorderCmp_map {cmp : β → β → Ordering} (h : PreorderCmp cmp) (f : α → β) :
    PreorderCmp (fun a b => cmp (f a) (f b)) where
  refl a := h.refl (f a)
  symm a b := h.symm (f a) (f b)
  trans a b c := h.trans (f a) (f b) (f c)

theorem preorderCmp_flip {cmp : α → α → Ordering} (h : PreorderCmp cmp) :
    PreorderCmp (fun a b => cmp b a) where
  refl a := h.refl a
  symm a b := h.symm b a
  trans a b c hab hbc := h.trans c b a hbc hab

theorem preorderCmp_then {cmp1 cmp2 : α → α → Ordering}
    (h1 : PreorderCmp cmp1) (h2 : PreorderCmp cmp2) :
    PreorderCmp (fun a b => (cmp1 a b).then (cmp2 a b)) where
  refl a := by simp [h1.refl a, h2.refl a, Ordering.then]
  symm a b := by
    rw [h1.symm a b, h2.symm a b]
    cases cmp1 b a <;> cases cmp2 b a <;> rfl
  trans a b c hab hbc := by
    cases h1ab : cmp1 a b with
    | gt => simp [h1ab, Ordering.then] at hab
    | eq =>
      cases h1bc : cmp1 b c with
      | gt => simp [h1bc, Ordering.then] at hbc
      | eq =>
        have h1ac_le : cmp1 a c ≠ .gt := h1.trans a b c (by simp [h1ab]) (by simp [h1bc])
        have h1ca_le : cmp1 c a ≠ .gt := by
          have hba : cmp1 b a = .eq := by rw [h1.symm b a, h1ab]; rfl
          have hcb : cmp1 c b = .eq := by rw [h1.symm c b, h1bc]; rfl
          exact h1.trans c b a (by simp [hcb]) (by simp [hba])
        have h1ac : cmp1 a c = .eq := by
          cases h : cmp1 a c with
          | eq => rfl
          | gt => exact (h1ac_le h).elim
          | lt =>
            have : cmp1 c a = .gt := by rw [h1.symm c a, h]; rfl
            exact (h1ca_le this).elim
        simp only [h1ab, Ordering.then] at hab
        simp only [h1bc, Ordering.then] at hbc
        simp only [h1ac, Ordering.then]
        exact h2.trans a b c hab hbc
      | lt =>
        have h1ac_le : cmp1 a c ≠ .gt := h1.trans a b c (by simp [h1ab]) (by simp [h1bc])
        have h1ac_ne_eq : cmp1 a c ≠ .eq := by
          intro heq
          have hba : cmp1 b a = .eq := by rw [h1.symm b a, h1ab]; rfl
          have hca : cmp1 c a = .eq := by rw [h1.symm c a, heq]; rfl
          have hcb : cmp1 c b = .gt := by rw [h1.symm c b, h1bc]; rfl
          exact (h1.trans c a b (by rw [hca]; decide) (by rw [h1ab]; decide)) hcb
        have h1ac : cmp1 a c = .lt := by
          cases h : cmp1 a c with
          | lt => rfl
          | eq => exact (h1ac_ne_eq h).elim
          | gt => exact (h1ac_le h).elim
        simp [h1ac, Ordering.then]
    | lt =>
      cases h1bc : cmp1 b c with
      | gt => simp [h1bc, Ordering.then] at hbc
      | eq =>
        have h1ac_le : cmp1 a c ≠ .gt := h1.trans a b c (by simp [h1ab]) (by simp [h1bc])
        have h1ac_ne_eq : cmp1 a c ≠ .eq := by
          intro heq
          have hca : cmp1 c a = .eq := by rw [h1.symm c a, heq]; rfl
          have hba : cmp1 b a = .gt := by rw [h1.symm b a, h1ab]; rfl
          exact (h1.trans b c a (by simp [h1bc]) (by simp [hca])) hba
        have h1ac : cmp1 a c = .lt := by
          cases h : cmp1 a c with
          | lt => rfl
          | eq => exact (h1ac_ne_eq h).elim
          | gt => exact (h1ac_le h).elim
        simp [h1ac, Ordering.then]
      | lt =>
        have h1ac_le : cmp1 a c ≠ .gt := h1.trans a b c (by simp [h1ab]) (by simp [h1bc])
        have h1ac_ne_eq : cmp1 a c ≠ .eq := by
          intro heq
          have hca : cmp1 c a = .eq := by rw [h1.symm c a, heq]; rfl
          have hba : cmp1 b a = .gt := by rw [h1.symm b a, h1ab]; rfl
          exact (h1.trans b c a (by simp [h1bc]) (by simp [hca])) hba
        have h1ac : cmp1 a c = .lt := by
          cases h : cmp1 a c with
          | lt => rfl
          | eq => exact (h1ac_ne_eq h).elim
          | gt => exact (h1ac_le h).elim
        simp [h1ac, Ordering.then]

theorem before_total {cmp : α → α → Ordering} (h : PreorderCmp cmp) (rev : Bool) (a b : α) :
    (if rev then cmp a b != .lt else cmp a b != .gt) = true ∨
      (if rev then cmp b a != .lt else cmp b a != .gt) = true := by
  rw [h.symm b a]
  cases rev <;> cases cmp a b <;> simp [Ordering.swap]

theorem before_trans {cmp : α → α → Ordering} (h : PreorderCmp cmp) (rev : Bool) (a b c : α)
    (hab : (if rev then cmp a b != .lt else cmp a b != .gt) = true)
    (hbc : (if rev then cmp b c != .lt else cmp b c != .gt) = true) :
    (if rev then cmp a c != .lt else cmp a c != .gt) = true := by
  cases rev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hab hbc ⊢
    exact h.trans a b c hab hbc
  | true =>
    simp only [↓reduceIte, bne_iff_ne, ne_eq] at hab hbc ⊢
    intro hlt
    have hcb : cmp c b ≠ .gt := by
      intro hgt
      have : cmp b c = .lt := by rw [h.symm b c, hgt]; rfl
      exact hbc this
    have hba : cmp b a ≠ .gt := by
      intro hgt
      have : cmp a b = .lt := by rw [h.symm a b, hgt]; rfl
      exact hab this
    have hca : cmp c a = .gt := by rw [h.symm c a, hlt]; rfl
    exact h.trans c b a hcb hba hca

theorem mergeRows_nil_right (before : α → α → Bool) (fuel : Nat) (left : List α) :
    mergeRows before fuel left [] = left := by
  cases left <;> simp [mergeRows]

theorem sortRows_nil (before : α → α → Bool) (fuel : Nat) :
    sortRows before fuel [] = [] := by
  cases fuel <;> rfl

theorem sortRows_singleton (before : α → α → Bool) (fuel : Nat) (x : α) :
    sortRows before fuel [x] = [x] := by
  cases fuel <;> rfl

theorem mergeRows_perm (before : α → α → Bool) :
    ∀ fuel left right, (mergeRows before fuel left right).Perm (left ++ right)
  | _, [], right => by simp [mergeRows]
  | _, a :: left, [] => by simp [mergeRows]
  | 0, a :: left, b :: right => by simp [mergeRows]
  | fuel + 1, a :: left, b :: right => by
    unfold mergeRows
    split
    · exact (mergeRows_perm before fuel left (b :: right)).cons a
    · have ih := mergeRows_perm before fuel (a :: left) right
      have h1 : (b :: mergeRows before fuel (a :: left) right).Perm (b :: ((a :: left) ++ right)) :=
        ih.cons b
      have h2 : (b :: ((a :: left) ++ right)).Perm ((a :: left) ++ b :: right) :=
        List.perm_middle.symm
      exact h1.trans h2

theorem sortRows_perm (before : α → α → Bool) :
    ∀ fuel rows, (sortRows before fuel rows).Perm rows
  | fuel, [] => by rw [sortRows_nil]
  | fuel, [x] => by rw [sortRows_singleton]
  | 0, _ :: _ :: _ => List.Perm.refl _
  | fuel + 1, a :: b :: rest => by
    let rows := a :: b :: rest
    change (mergeRows before rows.length
      (sortRows before fuel (rows.splitAt ((rows.length + 1) / 2)).1)
      (sortRows before fuel (rows.splitAt ((rows.length + 1) / 2)).2)).Perm rows
    have hm := mergeRows_perm before rows.length
      (sortRows before fuel (rows.splitAt ((rows.length + 1) / 2)).1)
      (sortRows before fuel (rows.splitAt ((rows.length + 1) / 2)).2)
    have hl := sortRows_perm before fuel (rows.splitAt ((rows.length + 1) / 2)).1
    have hr := sortRows_perm before fuel (rows.splitAt ((rows.length + 1) / 2)).2
    have hsplit : (rows.splitAt ((rows.length + 1) / 2)).1 ++
        (rows.splitAt ((rows.length + 1) / 2)).2 = rows := by
      simp [List.splitAt_eq]
    exact hm.trans ((hl.append hr).trans (by rw [hsplit]))

theorem sortedRows_perm (sort : SortCriteria) (cmp : Order → α → α → Ordering) (rows : List α) :
    (sortedRows sort cmp rows).Perm rows := by
  unfold sortedRows
  split
  · split
    · exact List.reverse_perm rows
    · exact List.Perm.refl rows
  · exact sortRows_perm _ _ _

theorem mergeRows_mem {before : α → α → Bool} {fuel : Nat} {left right : List α} {x : α} :
    x ∈ mergeRows before fuel left right ↔ x ∈ left ∨ x ∈ right := by
  rw [(mergeRows_perm before fuel left right).mem_iff, List.mem_append]

theorem mergeRows_stable (before : α → α → Bool) (R : α → α → Prop)
    (total : ∀ a b, before a b = true ∨ before b a = true)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true) :
    ∀ fuel left right,
      left.length + right.length ≤ fuel →
      left.Pairwise (StableRel before R) →
      right.Pairwise (StableRel before R) →
      (∀ x ∈ left, ∀ y ∈ right, R x y) →
      (mergeRows before fuel left right).Pairwise (StableRel before R)
  | _, [], right, _, _, hright, _ => by simpa [mergeRows] using hright
  | fuel, left, [], _, hleft, _, _ => by rw [mergeRows_nil_right]; exact hleft
  | 0, _ :: _, _ :: _, hfuel, _, _, _ => by simp at hfuel
  | fuel + 1, a :: left, b :: right, hfuel, hleft, hright, hcross => by
    have hleft_head : ∀ x ∈ left, StableRel before R a x := (List.pairwise_cons.mp hleft).1
    have hleft_tail : left.Pairwise (StableRel before R) := (List.pairwise_cons.mp hleft).2
    have hright_head : ∀ y ∈ right, StableRel before R b y := (List.pairwise_cons.mp hright).1
    have hright_tail : right.Pairwise (StableRel before R) := (List.pairwise_cons.mp hright).2
    unfold mergeRows
    by_cases hab : before a b = true
    · simp only [hab, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, mergeRows_stable before R total trans fuel left (b :: right)
        (by simp at hfuel ⊢; omega) hleft_tail hright
        (fun x hx y hy => hcross x (List.mem_cons_of_mem a hx) y hy)⟩
      intro z hz
      rw [mergeRows_mem] at hz
      rcases hz with hz | hz
      · exact hleft_head z hz
      · have hbz : before b z = true := by
          rcases List.mem_cons.mp hz with rfl | hz'
          · cases total z z with | inl h => exact h | inr h => exact h
          · rcases hright_head z hz' with ⟨h, _⟩ | ⟨h, _, _⟩ <;> exact h
        have haz : before a z = true := trans a b z hab hbz
        cases hza : before z a with
        | false => exact Or.inl ⟨haz, hza⟩
        | true => exact Or.inr ⟨haz, hza, hcross a (List.mem_cons_self ..) z hz⟩
    · have hab_false : before a b = false := by cases h : before a b <;> simp_all
      have hba : before b a = true := by
        cases total a b with
        | inl h => exact (hab h).elim
        | inr h => exact h
      simp only [hab_false, Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
      refine ⟨?_, mergeRows_stable before R total trans fuel (a :: left) right
        (by simp at hfuel ⊢; omega) hleft hright_tail
        (fun x hx y hy => hcross x hx y (List.mem_cons_of_mem b hy))⟩
      intro z hz
      rw [mergeRows_mem] at hz
      rcases hz with hz | hz
      · have haz : before a z = true := by
          rcases List.mem_cons.mp hz with rfl | hz'
          · cases total z z with | inl h => exact h | inr h => exact h
          · rcases hleft_head z hz' with ⟨h, _⟩ | ⟨h, _, _⟩ <;> exact h
        have hbz : before b z = true := trans b a z hba haz
        have hzb : before z b = false := by
          cases h : before z b with
          | false => rfl
          | true =>
            have := trans a z b haz h
            rw [hab_false] at this
            exact Bool.noConfusion this
        exact Or.inl ⟨hbz, hzb⟩
      · exact hright_head z hz

theorem sortRows_stable (before : α → α → Bool) (R : α → α → Prop)
    (total : ∀ a b, before a b = true ∨ before b a = true)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true) :
    ∀ fuel rows, rows.length ≤ fuel → rows.Pairwise R →
      (sortRows before fuel rows).Pairwise (StableRel before R)
  | fuel, [], _, _ => by rw [sortRows_nil]; exact List.Pairwise.nil
  | fuel, [x], _, _ => by rw [sortRows_singleton]; exact List.pairwise_singleton _ _
  | 0, _ :: _ :: _, hfuel, _ => by simp at hfuel
  | fuel + 1, a :: b :: rest, hfuel, hp => by
    let rows := a :: b :: rest
    let mid := (rows.length + 1) / 2
    let left := (rows.splitAt mid).1
    let right := (rows.splitAt mid).2
    have hrows_le : rows.length ≤ fuel + 1 := hfuel
    have hrows_ge : 2 ≤ rows.length := by simp [rows]
    have hsplit : left ++ right = rows := by simp [left, right, List.splitAt_eq]
    have hlen : left.length + right.length = rows.length := by
      rw [← List.length_append, hsplit]
    have hleft_len : left.length ≤ fuel := by
      have h1 : left.length = min mid rows.length := by simp [left, List.splitAt_eq]
      dsimp only [mid] at h1
      omega
    have hright_len : right.length ≤ fuel := by
      have h1 : right.length = rows.length - mid := by simp [right, List.splitAt_eq]
      dsimp only [mid] at h1
      omega
    have hp_app : (left ++ right).Pairwise R := by rwa [hsplit]
    obtain ⟨hp_l, hp_r, hp_c⟩ := List.pairwise_append.mp hp_app
    have ih_l := sortRows_stable before R total trans fuel left hleft_len hp_l
    have ih_r := sortRows_stable before R total trans fuel right hright_len hp_r
    have hcross : ∀ x ∈ sortRows before fuel left, ∀ y ∈ sortRows before fuel right, R x y := by
      intro x hx y hy
      exact hp_c x ((sortRows_perm before fuel left).mem_iff.mp hx)
        y ((sortRows_perm before fuel right).mem_iff.mp hy)
    have hlen_sorted : (sortRows before fuel left).length + (sortRows before fuel right).length ≤
        rows.length := by
      rw [(sortRows_perm before fuel left).length_eq, (sortRows_perm before fuel right).length_eq]
      omega
    exact mergeRows_stable before R total trans rows.length _ _ hlen_sorted ih_l ih_r hcross

theorem sortRows_pairwise (before : α → α → Bool)
    (total : ∀ a b, before a b = true ∨ before b a = true)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (fuel : Nat) (rows : List α) (hfuel : rows.length ≤ fuel) :
    (sortRows before fuel rows).Pairwise (fun a b => before a b = true) := by
  have htriv : ∀ l : List α, l.Pairwise (fun _ _ => True) := by
    intro l
    induction l with
    | nil => exact List.Pairwise.nil
    | cons _ _ ih => exact List.Pairwise.cons (fun _ _ => trivial) ih
  exact (sortRows_stable before (fun _ _ => True) total trans fuel rows hfuel (htriv rows)).imp
    fun {_ _} h => by rcases h with ⟨h, _⟩ | ⟨h, _, _⟩ <;> exact h

theorem pairwise_strict_perm_eq {R : α → α → Prop}
    (asymm : ∀ a b, R a b → ¬R b a) :
    ∀ {l1 l2 : List α}, l1.Perm l2 → l1.Pairwise R → l2.Pairwise R → l1 = l2
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: l1, b :: l2, hp, h1, h2 => by
    have hab : a = b := by
      by_cases h : a = b
      · exact h
      · have ha_in : a ∈ b :: l2 := hp.mem_iff.mp (List.mem_cons_self ..)
        have hb_in : b ∈ a :: l1 := hp.symm.mem_iff.mp (List.mem_cons_self ..)
        have ha_l2 : a ∈ l2 := (List.mem_cons.mp ha_in).resolve_left h
        have hb_l1 : b ∈ l1 := (List.mem_cons.mp hb_in).resolve_left (Ne.symm h)
        exact (asymm a b ((List.pairwise_cons.mp h1).1 b hb_l1)
          ((List.pairwise_cons.mp h2).1 a ha_l2)).elim
    subst hab
    exact congrArg (a :: ·) (pairwise_strict_perm_eq asymm (hp.cons_inv)
      (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2)

theorem sortRows_of_strict (before : α → α → Bool)
    (total : ∀ a b, before a b = true ∨ before b a = true)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (fuel : Nat) (rows : List α) (hfuel : rows.length ≤ fuel)
    (strict : rows.Pairwise (fun a b => before a b = true ∧ before b a = false)) :
    sortRows before fuel rows = rows := by
  have hsorted := sortRows_pairwise before total trans fuel rows hfuel
  have hperm := sortRows_perm before fuel rows
  have hnodup : rows.Pairwise (· ≠ ·) :=
    strict.imp fun {a b} h heq => by subst heq; rw [h.1] at h; exact Bool.noConfusion h.2
  have hrel : ∀ {a b}, a ∈ rows → b ∈ rows → a ≠ b → before a b = true → before b a = false := by
    intro a b ha hb hne hab
    cases hba : before b a with
    | false => rfl
    | true =>
      have hor : (before a b = true ∧ before b a = false) ∨
          (before b a = true ∧ before a b = false) := by
        clear hab hba hsorted hperm hnodup hfuel
        induction rows with
        | nil => cases ha
        | cons x xs ih =>
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact (hne rfl).elim
            · exact Or.inl ((List.pairwise_cons.mp strict).1 b hb')
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact Or.inr ((List.pairwise_cons.mp strict).1 a ha')
            · exact ih (List.pairwise_cons.mp strict).2 ha' hb'
      rcases hor with ⟨_, hf⟩ | ⟨_, hf⟩
      · rw [hba] at hf; exact Bool.noConfusion hf
      · rw [hab] at hf; exact Bool.noConfusion hf
  have hsorted_ne : (sortRows before fuel rows).Pairwise (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.mp (hperm.nodup_iff.mpr (List.nodup_iff_pairwise_ne.mpr hnodup))
  have hsub : ∀ {l : List α}, (∀ x ∈ l, x ∈ rows) →
      l.Pairwise (fun a b => before a b = true) → l.Pairwise (· ≠ ·) →
      l.Pairwise (fun a b => before a b = true ∧ before b a = false) := by
    intro l hmem hle hne
    induction l with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      refine List.Pairwise.cons ?_ (ih (fun y hy => hmem y (List.mem_cons_of_mem x hy))
        (List.pairwise_cons.mp hle).2 (List.pairwise_cons.mp hne).2)
      intro y hy
      have hxy := (List.pairwise_cons.mp hle).1 y hy
      exact ⟨hxy, hrel (hmem x (List.mem_cons_self ..)) (hmem y (List.mem_cons_of_mem x hy))
        ((List.pairwise_cons.mp hne).1 y hy) hxy⟩
  have h1 := hsub (fun x hx => hperm.mem_iff.mp hx) hsorted hsorted_ne
  exact pairwise_strict_perm_eq (fun a b hab hba => by rw [hab.2] at hba; exact Bool.noConfusion hba.1)
    hperm h1 strict

theorem sortRows_reverse_of_strict (before : α → α → Bool)
    (total : ∀ a b, before a b = true ∨ before b a = true)
    (trans : ∀ a b c, before a b = true → before b c = true → before a c = true)
    (fuel : Nat) (rows : List α) (hfuel : rows.length ≤ fuel)
    (strict : rows.Pairwise (fun a b => before b a = true ∧ before a b = false)) :
    sortRows before fuel rows = rows.reverse := by
  have hrev_strict : rows.reverse.Pairwise (fun a b => before a b = true ∧ before b a = false) :=
    List.pairwise_reverse.mpr strict
  have hperm : (sortRows before fuel rows).Perm rows.reverse :=
    (sortRows_perm before fuel rows).trans (List.reverse_perm rows).symm
  have hsorted := sortRows_pairwise before total trans fuel rows hfuel
  have hnodup : rows.reverse.Pairwise (· ≠ ·) :=
    hrev_strict.imp fun {a b} h heq => by subst heq; rw [h.1] at h; exact Bool.noConfusion h.2
  have hrel : ∀ {a b}, a ∈ rows.reverse → b ∈ rows.reverse → a ≠ b →
      before a b = true → before b a = false := by
    intro a b ha hb hne hab
    cases hba : before b a with
    | false => rfl
    | true =>
      have hor : (before a b = true ∧ before b a = false) ∨
          (before b a = true ∧ before a b = false) := by
        clear hab hba hsorted hperm hnodup hfuel strict
        generalize rows.reverse = l at hrev_strict ha hb
        induction l with
        | nil => cases ha
        | cons x xs ih =>
          rcases List.mem_cons.mp ha with rfl | ha'
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact (hne rfl).elim
            · exact Or.inl ((List.pairwise_cons.mp hrev_strict).1 b hb')
          · rcases List.mem_cons.mp hb with rfl | hb'
            · exact Or.inr ((List.pairwise_cons.mp hrev_strict).1 a ha')
            · exact ih (List.pairwise_cons.mp hrev_strict).2 ha' hb'
      rcases hor with ⟨_, hf⟩ | ⟨_, hf⟩
      · rw [hba] at hf; exact Bool.noConfusion hf
      · rw [hab] at hf; exact Bool.noConfusion hf
  have hsorted_ne : (sortRows before fuel rows).Pairwise (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.mp (hperm.nodup_iff.mpr (List.nodup_iff_pairwise_ne.mpr hnodup))
  have hsub : ∀ {l : List α}, (∀ x ∈ l, x ∈ rows.reverse) →
      l.Pairwise (fun a b => before a b = true) → l.Pairwise (· ≠ ·) →
      l.Pairwise (fun a b => before a b = true ∧ before b a = false) := by
    intro l hmem hle hne
    induction l with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      refine List.Pairwise.cons ?_ (ih (fun y hy => hmem y (List.mem_cons_of_mem x hy))
        (List.pairwise_cons.mp hle).2 (List.pairwise_cons.mp hne).2)
      intro y hy
      have hxy := (List.pairwise_cons.mp hle).1 y hy
      exact ⟨hxy, hrel (hmem x (List.mem_cons_self ..)) (hmem y (List.mem_cons_of_mem x hy))
        ((List.pairwise_cons.mp hne).1 y hy) hxy⟩
  have h1 := hsub (fun x hx => hperm.mem_iff.mp hx) hsorted hsorted_ne
  exact pairwise_strict_perm_eq (fun a b hab hba => by rw [hab.2] at hba; exact Bool.noConfusion hba.1)
    hperm h1 hrev_strict

theorem loopSort_sessions (flags : Bytes) :
    loopSort 83 flags =
      ⟨if flags.contains 105 then .index
       else if flags.contains 110 then .name
       else if flags.contains 116 then .activity
       else .index, flags.contains 114⟩ := by
  rfl

theorem loopSort_windows (flags : Bytes) :
    loopSort 87 flags =
      ⟨if flags.contains 105 then .natural
       else if flags.contains 110 then .name
       else if flags.contains 116 then .activity
       else .natural, flags.contains 114⟩ := by
  rfl

theorem loopSort_panes (flags : Bytes) :
    loopSort 80 flags =
      ⟨if flags.contains 105 then .index
       else if flags.contains 122 then .zIndex
       else .creation, flags.contains 114⟩ := by
  rfl

theorem loopSort_clients (flags : Bytes) :
    loopSort 76 flags =
      ⟨if flags.contains 105 then .natural
       else if flags.contains 110 then .name
       else if flags.contains 116 then .activity
       else .natural, flags.contains 114⟩ := by
  rfl

theorem compareSession_preorder (order : Order) : PreorderCmp (compareSession order) := by
  unfold compareSession
  cases order with
  | index =>
    exact preorderCmp_then (preorderCmp_map preorderCmp_nat Session.id)
      (preorderCmp_map preorderCmp_bytes Session.name)
  | activity =>
    exact preorderCmp_then (preorderCmp_flip (preorderCmp_map preorderCmp_nat Session.activity))
      (preorderCmp_map preorderCmp_bytes Session.name)
  | creation =>
    exact preorderCmp_then (preorderCmp_map preorderCmp_nat Session.created)
      (preorderCmp_map preorderCmp_bytes Session.name)
  | natural | name | zIndex =>
    exact preorderCmp_then preorderCmp_eq (preorderCmp_map preorderCmp_bytes Session.name)

theorem compareSession_ne_gt (order : Order) (a b : Session) :
    compareSession order a b ≠ .gt ↔ SessionOrder order a b := by
  unfold compareSession SessionOrder
  cases order with
  | index =>
    cases h : compare a.id b.id with
    | lt => simp [Ordering.then, (nat_compare_lt a.id b.id).mp h]
    | eq =>
      have heq := (nat_compare_eq a.id b.id).mp h
      simp [Ordering.then, heq, bytes_compare_ne_gt]
    | gt =>
      have hgt := (nat_compare_gt a.id b.id).mp h
      simp [Ordering.then]
      omega
  | activity =>
    cases h : compare b.activity a.activity with
    | lt => simp [Ordering.then, (nat_compare_lt b.activity a.activity).mp h]
    | eq =>
      have heq := (nat_compare_eq b.activity a.activity).mp h
      simp [Ordering.then, heq.symm, bytes_compare_ne_gt]
    | gt =>
      have hgt := (nat_compare_gt b.activity a.activity).mp h
      simp [Ordering.then]
      omega
  | creation =>
    cases h : compare a.created b.created with
    | lt => simp [Ordering.then, (nat_compare_lt a.created b.created).mp h]
    | eq =>
      have heq := (nat_compare_eq a.created b.created).mp h
      simp [Ordering.then, heq, bytes_compare_ne_gt]
    | gt =>
      have hgt := (nat_compare_gt a.created b.created).mp h
      simp [Ordering.then]
      omega
  | natural | name | zIndex =>
    simpa [Ordering.then] using bytes_compare_ne_gt a.name b.name

theorem compareSession_ne_lt (order : Order) (a b : Session) :
    compareSession order a b ≠ .lt ↔ SessionOrder order b a := by
  rw [(compareSession_preorder order).symm a b]
  cases h : compareSession order b a with
  | lt => simp [Ordering.swap, (compareSession_ne_gt order b a).mp (by simp [h])]
  | eq => simp [Ordering.swap, (compareSession_ne_gt order b a).mp (by simp [h])]
  | gt =>
    have hnot : ¬SessionOrder order b a := fun hs => ((compareSession_ne_gt order b a).mpr hs) h
    simp [Ordering.swap, hnot]

theorem sessionRows_sessions (st : State) (scope : Scope) (sort : SortCriteria) :
    (sessionRows st scope sort).filterMap (·.scope.session) =
      sortedRows sort compareSession st.sessions := by
  unfold sessionRows
  generalize sortedRows sort compareSession st.sessions = rows
  induction rows with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.map_cons, List.filterMap_cons, defaults]
    exact congrArg (s :: ·) ih

theorem session_loop_order (ctx : Context) (st : State) (scope : Scope) (sort : SortCriteria)
    (notNatural : sort.order ≠ .natural) :
    let sessions := (loopRows ctx st scope .sessions sort).filterMap (·.scope.session)
    sessions.Perm st.sessions ∧ sessions.Pairwise (RevIf sort.reversed (SessionOrder sort.order)) := by
  simp only [loopRows, sessionRows_sessions]
  refine ⟨sortedRows_perm sort compareSession st.sessions, ?_⟩
  unfold sortedRows
  simp only [beq_iff_eq, notNatural, ↓reduceIte]
  have hpre := compareSession_preorder sort.order
  have hpw := sortRows_pairwise _ (before_total hpre sort.reversed) (before_trans hpre sort.reversed)
    st.sessions.length st.sessions (Nat.le_refl _)
  refine hpw.imp fun {a b} h => ?_
  cases hrev : sort.reversed with
  | false =>
    simp only [hrev, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at h
    exact (compareSession_ne_gt sort.order a b).mp h
  | true =>
    simp only [hrev, ↓reduceIte, bne_iff_ne, ne_eq] at h
    exact (compareSession_ne_lt sort.order a b).mp h

theorem session_loop_wf_order (ctx : Context) (st : State) (scope : Scope) (sort : SortCriteria)
    (wf : WellFormed st) :
    let sessions := (loopRows ctx st scope .sessions sort).filterMap (·.scope.session)
    sessions.Perm st.sessions ∧
      sessions.Pairwise (RevIf sort.reversed (SessionStrictOrder sort.order)) := by
  simp only [loopRows, sessionRows_sessions]
  refine ⟨sortedRows_perm sort compareSession st.sessions, ?_⟩
  have hname_strict : st.sessions.Pairwise (fun a b => BytesLt a.name b.name) := wf.sessionOrder
  by_cases hnat : sort.order = .natural
  · unfold sortedRows
    simp only [beq_iff_eq, hnat, ↓reduceIte]
    cases sort.reversed with
    | false => exact hname_strict
    | true => exact List.pairwise_reverse.mpr hname_strict
  · have hord := (session_loop_order ctx st scope sort hnat).2
    simp only [loopRows, sessionRows_sessions] at hord
    have hperm := sortedRows_perm sort compareSession st.sessions
    have hnodup_id : ((sortedRows sort compareSession st.sessions).map Session.id).Nodup :=
      (hperm.map Session.id).nodup_iff.mpr wf.sessionIds
    have hne_id : (sortedRows sort compareSession st.sessions).Pairwise (fun a b => a.id ≠ b.id) := by
      simpa [List.pairwise_map] using List.nodup_iff_pairwise_ne.mp hnodup_id
    have hnodup_name_orig : (st.sessions.map Session.name).Nodup := by
      rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
      exact hname_strict.imp fun {a b} h heq => by
        have h1 := (bytes_compare_lt a.name b.name).mpr h
        have h2 := (bytes_compare_eq a.name b.name).mpr heq
        rw [h1] at h2
        exact Ordering.noConfusion h2
    have hne_name : (sortedRows sort compareSession st.sessions).Pairwise (fun a b => a.name ≠ b.name) := by
      simpa [List.pairwise_map] using List.nodup_iff_pairwise_ne.mp
        ((hperm.map Session.name).nodup_iff.mpr hnodup_name_orig)
    have hcomb := List.Pairwise.and hord (List.Pairwise.and hne_id hne_name)
    refine hcomb.imp fun {a b} ⟨ho, hid, hnm⟩ => ?_
    cases hrev : sort.reversed <;> cases hordk : sort.order <;>
      simp only [RevIf, SessionOrder, SessionStrictOrder, BytesLe, hrev, hordk,
        Bool.false_eq_true, ↓reduceIte] at ho ⊢
    · exact (hnat hordk).elim
    · rcases ho with h | ⟨heq, _⟩
      · exact h
      · exact (hid heq).elim
    · rcases ho with hlt | heqn
      · exact hlt
      · exact (hnm heqn).elim
    · rcases ho with h | ⟨heq, hlt | heqn⟩
      · exact Or.inl h
      · exact Or.inr ⟨heq, hlt⟩
      · exact (hnm heqn).elim
    · rcases ho with h | ⟨heq, hlt | heqn⟩
      · exact Or.inl h
      · exact Or.inr ⟨heq, hlt⟩
      · exact (hnm heqn).elim
    · rcases ho with hlt | heqn
      · exact hlt
      · exact (hnm heqn).elim
    · exact (hnat hordk).elim
    · rcases ho with h | ⟨heq, _⟩
      · exact h
      · exact (hid heq.symm).elim
    · rcases ho with hlt | heqn
      · exact hlt
      · exact (hnm heqn.symm).elim
    · rcases ho with h | ⟨heq, hlt | heqn⟩
      · exact Or.inl h
      · exact Or.inr ⟨heq, hlt⟩
      · exact (hnm heqn.symm).elim
    · rcases ho with h | ⟨heq, hlt | heqn⟩
      · exact Or.inl h
      · exact Or.inr ⟨heq, hlt⟩
      · exact (hnm heqn.symm).elim
    · rcases ho with hlt | heqn
      · exact hlt
      · exact (hnm heqn.symm).elim

theorem session_loop_wf_name_exact (ctx : Context) (st : State) (scope : Scope) (rev : Bool)
    (wf : WellFormed st) :
    (loopRows ctx st scope .sessions ⟨.name, rev⟩).filterMap (·.scope.session) =
      if rev then st.sessions.reverse else st.sessions := by
  simp only [loopRows, sessionRows_sessions]
  unfold sortedRows
  have hpre := compareSession_preorder .name
  cases rev with
  | false =>
    change sortRows _ st.sessions.length st.sessions = st.sessions
    apply sortRows_of_strict _ (before_total hpre false) (before_trans hpre false) _ _ (Nat.le_refl _)
    refine wf.sessionOrder.imp fun {a b} hlt => ?_
    have h1 : compareSession .name a b = .lt := by
      simpa [compareSession, Ordering.then] using (bytes_compare_lt a.name b.name).mpr hlt
    have h2 : compareSession .name b a = .gt := by
      simpa [compareSession, Ordering.then] using (bytes_compare_gt b.name a.name).mpr hlt
    simp [h1, h2]
  | true =>
    change sortRows _ st.sessions.length st.sessions = st.sessions.reverse
    apply sortRows_reverse_of_strict _ (before_total hpre true) (before_trans hpre true) _ _ (Nat.le_refl _)
    refine wf.sessionOrder.imp fun {a b} hlt => ?_
    have h1 : compareSession .name a b = .lt := by
      simpa [compareSession, Ordering.then] using (bytes_compare_lt a.name b.name).mpr hlt
    have h2 : compareSession .name b a = .gt := by
      simpa [compareSession, Ordering.then] using (bytes_compare_gt b.name a.name).mpr hlt
    simp [h1, h2]

theorem windowRows_links (ctx : Context) (st : State) (scope : Scope) (s : Session)
    (sort : SortCriteria) (hses : scope.session = some s) :
    (windowRows ctx st scope sort).filterMap (fun r => r.scope.link.map Prod.snd) =
      orderedLinks st sort s.links := by
  unfold windowRows
  rw [hses]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  generalize orderedLinks st sort s.links = links
  induction links with
  | nil => rfl
  | cons l rest ih => simp [windowRow, defaults, Option.orElse, ih]

theorem eraseDups_length_le_one {l : List α} [BEq α] [LawfulBEq α]
    (h : l.eraseDups.length ≤ 1) : ∀ a ∈ l, ∀ b ∈ l, a = b := by
  intro a ha b hb
  have ha' : a ∈ l.eraseDups := List.mem_eraseDups.mpr ha
  have hb' : b ∈ l.eraseDups := List.mem_eraseDups.mpr hb
  cases hd : l.eraseDups with
  | nil => rw [hd] at ha'; cases ha'
  | cons x xs =>
    rw [hd] at h ha' hb'
    cases xs with
    | nil =>
      have h1 : a = x := by simpa using ha'
      have h2 : b = x := by simpa using hb'
      exact h1.trans h2.symm
    | cons _ _ => simp at h

theorem window_loop_order (ctx : Context) (st : State) (scope : Scope) (s : Session)
    (sort : SortCriteria) (wf : WellFormed st) (hmem : s ∈ st.sessions)
    (hses : scope.session = some s) (hok : loopError st scope .windows sort = none) :
    let links := (loopRows ctx st scope .windows sort).filterMap (fun r => r.scope.link.map Prod.snd)
    links.Perm s.links ∧ links.Pairwise (RevIf sort.reversed (WindowOrder st sort.order)) := by
  simp only [loopRows, windowRows_links ctx st scope s sort hses]
  have hlink_ord := (wf.sessionsValid s hmem).linkOrder
  obtain ⟨order, rev⟩ := sort
  let key := fun l : Winlink => (windowById st l.window).map Window.name
  let cmp : Order → Winlink → Winlink → Ordering := fun _ a b => compare (key a) (key b)
  unfold orderedLinks
  cases order with
  | index =>
    simp only [beq_self_eq_true, ↓reduceIte]
    cases rev with
    | false => exact ⟨List.Perm.refl _, hlink_ord⟩
    | true => exact ⟨List.reverse_perm _, List.pairwise_reverse.mpr hlink_ord⟩
  | natural =>
    change (sortedRows ⟨.natural, rev⟩ cmp s.links).Perm s.links ∧
      (sortedRows ⟨.natural, rev⟩ cmp s.links).Pairwise (RevIf rev (WindowOrder st .natural))
    unfold sortedRows
    simp only [beq_self_eq_true, ↓reduceIte]
    cases rev with
    | false => exact ⟨List.Perm.refl _, hlink_ord⟩
    | true => exact ⟨List.reverse_perm _, List.pairwise_reverse.mpr hlink_ord⟩
  | name =>
    change (sortedRows ⟨.name, rev⟩ cmp s.links).Perm s.links ∧
      (sortedRows ⟨.name, rev⟩ cmp s.links).Pairwise (RevIf rev (WindowOrder st .name))
    refine ⟨sortedRows_perm ⟨.name, rev⟩ cmp s.links, ?_⟩
    unfold sortedRows
    have hpre := preorderCmp_map preorderCmp_optBytes key
    have hpw := sortRows_pairwise _ (before_total hpre rev) (before_trans hpre rev)
      s.links.length s.links (Nat.le_refl _)
    change (sortRows _ s.links.length s.links).Pairwise _
    refine hpw.imp fun {a b} h => ?_
    cases rev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at h
      exact (optBytes_compare_ne_gt (key a) (key b)).mp h
    | true =>
      simp only [↓reduceIte, bne_iff_ne, ne_eq] at h
      exact (optBytes_compare_ne_lt (key a) (key b)).mp h
  | zIndex =>
    change (sortedRows ⟨.zIndex, rev⟩ cmp s.links).Perm s.links ∧
      (sortedRows ⟨.zIndex, rev⟩ cmp s.links).Pairwise (RevIf rev (WindowOrder st .zIndex))
    refine ⟨sortedRows_perm ⟨.zIndex, rev⟩ cmp s.links, ?_⟩
    unfold sortedRows
    have hpre := preorderCmp_map preorderCmp_optBytes key
    have hpw := sortRows_pairwise _ (before_total hpre rev) (before_trans hpre rev)
      s.links.length s.links (Nat.le_refl _)
    change (sortRows _ s.links.length s.links).Pairwise _
    refine hpw.imp fun {a b} h => ?_
    cases rev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at h
      exact (optBytes_compare_ne_gt (key a) (key b)).mp h
    | true =>
      simp only [↓reduceIte, bne_iff_ne, ne_eq] at h
      exact (optBytes_compare_ne_lt (key a) (key b)).mp h
  | activity =>
    have hle : (s.links.map Winlink.window).eraseDups.length ≤ 1 := by
      unfold loopError at hok
      simp only [hses, Option.any_some, beq_self_eq_true, Bool.true_and,
        decide_eq_true_eq] at hok
      split at hok
      · simp at hok
      · omega
    have hsame : ∀ a ∈ s.links, ∀ b ∈ s.links, a.window = b.window := by
      intro a ha b hb
      exact eraseDups_length_le_one hle a.window (List.mem_map.mpr ⟨a, ha, rfl⟩)
        b.window (List.mem_map.mpr ⟨b, hb, rfl⟩)
    change (sortedRows ⟨.activity, rev⟩ cmp s.links).Perm s.links ∧
      (sortedRows ⟨.activity, rev⟩ cmp s.links).Pairwise (RevIf rev (WindowOrder st .activity))
    have hperm := sortedRows_perm ⟨.activity, rev⟩ cmp s.links
    refine ⟨hperm, ?_⟩
    have hpw : ∀ {l : List Winlink}, (∀ x ∈ l, x ∈ s.links) →
        l.Pairwise (fun a b => RevIf rev (WindowOrder st .activity) a b) := by
      intro l hsub
      induction l with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        refine List.Pairwise.cons ?_ (ih fun y hy => hsub y (List.mem_cons_of_mem x hy))
        intro y hy
        have hxy := hsame x (hsub x (List.mem_cons_self ..)) y (hsub y (List.mem_cons_of_mem x hy))
        cases rev <;> simp [RevIf, WindowOrder, hxy]
    exact hpw fun x hx => hperm.mem_iff.mp hx
  | creation =>
    let byId : Order → Winlink → Winlink → Ordering := fun _ a b => compare a.window b.window
    change (sortedRows ⟨.creation, rev⟩ byId s.links).Perm s.links ∧
      (sortedRows ⟨.creation, rev⟩ byId s.links).Pairwise (RevIf rev (WindowOrder st .creation))
    refine ⟨sortedRows_perm _ _ _, ?_⟩
    unfold sortedRows
    have hpre := preorderCmp_map preorderCmp_nat Winlink.window
    have hpw := sortRows_pairwise _ (before_total hpre rev) (before_trans hpre rev)
      s.links.length s.links (Nat.le_refl _)
    change (sortRows _ s.links.length s.links).Pairwise _
    refine hpw.imp fun {a b} h => ?_
    cases rev with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, nat_compare_gt] at h
      exact Nat.le_of_not_gt h
    | true =>
      simp only [↓reduceIte, bne_iff_ne, ne_eq, nat_compare_lt] at h
      exact Nat.le_of_not_gt h

theorem window_loop_creation_clock_order (ctx : Context) (st : State) (scope : Scope) (s : Session)
    (rev : Bool) (wf : WellFormed st) (hmem : s ∈ st.sessions) (hses : scope.session = some s)
    (creationTime : Nat → Int)
    (strictCreationClock : ∀ {a b : Nat}, a < b → creationTime a < creationTime b) :
    let links := (loopRows ctx st scope .windows ⟨.creation, rev⟩).filterMap (fun r => r.scope.link.map Prod.snd)
    links.Perm s.links ∧
      links.Pairwise (RevIf rev (fun a b => creationTime a.window ≤ creationTime b.window)) := by
  obtain ⟨perm, ordered⟩ := window_loop_order ctx st scope s ⟨.creation, rev⟩ wf hmem hses rfl
  have clockLe {a b : Nat} (h : a ≤ b) : creationTime a ≤ creationTime b := by
    rcases Nat.lt_or_eq_of_le h with lt | rfl
    · exact Int.le_of_lt (strictCreationClock lt)
    · exact Int.le_refl _
  exact ⟨perm, ordered.imp (fun {a b} h => by cases rev <;> exact clockLe h)⟩

theorem window_loop_name_stable (ctx : Context) (st : State) (scope : Scope) (s : Session)
    (rev : Bool) (wf : WellFormed st) (hmem : s ∈ st.sessions) (hses : scope.session = some s) :
    let links := (loopRows ctx st scope .windows ⟨.name, rev⟩).filterMap (fun r => r.scope.link.map Prod.snd)
    links.Perm s.links ∧ links.Pairwise (fun a b =>
      let na := (windowById st a.window).map Window.name
      let nb := (windowById st b.window).map Window.name
      RevIf rev OptBytesLt na nb ∨ (na = nb ∧ a.index < b.index)) := by
  simp only [loopRows, windowRows_links ctx st scope s ⟨.name, rev⟩ hses]
  unfold orderedLinks sortedRows
  let key := fun l : Winlink => (windowById st l.window).map Window.name
  have hpre := preorderCmp_map preorderCmp_optBytes key
  have hstab := sortRows_stable _ (fun a b : Winlink => a.index < b.index)
    (before_total hpre rev) (before_trans hpre rev) s.links.length s.links (Nat.le_refl _)
    (wf.sessionsValid s hmem).linkOrder
  change (sortRows _ s.links.length s.links).Perm s.links ∧ _
  refine ⟨sortRows_perm _ _ _, hstab.imp fun {a b} h => ?_⟩
  cases rev with
  | false =>
    rcases h with ⟨hab, hba⟩ | ⟨hab, hba, hidx⟩
    · cases hc : compare (key a) (key b) with
      | lt => exact Or.inl ((optBytes_compare_lt (key a) (key b)).mp hc)
      | gt => simp [key, hc] at hab
      | eq =>
        have hswap : compare (key b) (key a) = .eq := by rw [optBytes_compare_swap, hc]; rfl
        simp [key, hswap] at hba
    · cases hc : compare (key a) (key b) with
      | eq => exact Or.inr ⟨(optBytes_compare_eq (key a) (key b)).mp hc, hidx⟩
      | gt => simp [key, hc] at hab
      | lt =>
        have hswap : compare (key b) (key a) = .gt := by rw [optBytes_compare_swap, hc]; rfl
        simp [key, hswap] at hba
  | true =>
    rcases h with ⟨hab, hba⟩ | ⟨hab, hba, hidx⟩
    · cases hc : compare (key a) (key b) with
      | gt => exact Or.inl ((optBytes_compare_gt (key a) (key b)).mp hc)
      | lt => simp [key, hc] at hab
      | eq =>
        have hswap : compare (key b) (key a) = .eq := by rw [optBytes_compare_swap, hc]; rfl
        simp [key, hswap] at hba
    · cases hc : compare (key a) (key b) with
      | eq => exact Or.inr ⟨(optBytes_compare_eq (key a) (key b)).mp hc, hidx⟩
      | lt => simp [key, hc] at hab
      | gt =>
        have hswap : compare (key b) (key a) = .lt := by rw [optBytes_compare_swap, hc]; rfl
        simp [key, hswap] at hba

theorem window_loop_activity_outside (st : State) (scope : Scope) (s : Session) (rev : Bool)
    (hses : scope.session = some s)
    (hmulti : 1 < (s.links.map Winlink.window).eraseDups.length) :
    loopError st scope .windows ⟨.activity, rev⟩ = some .observation := by
  simp [loopError, hses, hmulti]

theorem comparePane_preorder (w : Window) (order : Order) : PreorderCmp (comparePane w order) := by
  unfold comparePane
  cases order with
  | creation =>
    exact preorderCmp_then (preorderCmp_map preorderCmp_nat Pane.id)
      (preorderCmp_map preorderCmp_bytes Pane.title)
  | activity =>
    exact preorderCmp_then (preorderCmp_map preorderCmp_nat Pane.activePoint)
      (preorderCmp_map preorderCmp_bytes Pane.title)
  | index =>
    exact preorderCmp_then (preorderCmp_map preorderCmp_optNat (PaneIndexOf w))
      (preorderCmp_map preorderCmp_bytes Pane.title)
  | zIndex =>
    exact preorderCmp_then (preorderCmp_map preorderCmp_nat (fun p : Pane => floatingPaneRank w p.id))
      (preorderCmp_map preorderCmp_bytes Pane.title)
  | natural | name =>
    exact preorderCmp_then preorderCmp_eq (preorderCmp_map preorderCmp_bytes Pane.title)

theorem comparePane_ne_gt (w : Window) (order : Order) (a b : Pane) :
    comparePane w order a b ≠ .gt ↔ PaneOrder w order a b := by
  unfold comparePane PaneOrder
  cases order with
  | creation =>
    cases h : compare a.id b.id with
    | lt => simp [Ordering.then, (nat_compare_lt a.id b.id).mp h]
    | eq =>
      have heq := (nat_compare_eq a.id b.id).mp h
      simp [Ordering.then, heq, bytes_compare_ne_gt]
    | gt =>
      have hgt := (nat_compare_gt a.id b.id).mp h
      simp [Ordering.then]; omega
  | activity =>
    cases h : compare a.activePoint b.activePoint with
    | lt => simp [Ordering.then, (nat_compare_lt a.activePoint b.activePoint).mp h]
    | eq =>
      have heq := (nat_compare_eq a.activePoint b.activePoint).mp h
      simp [Ordering.then, heq, bytes_compare_ne_gt]
    | gt =>
      have hgt := (nat_compare_gt a.activePoint b.activePoint).mp h
      simp [Ordering.then]; omega
  | index =>
    change ((compare (PaneIndexOf w a) (PaneIndexOf w b)).then (compare a.title b.title)) ≠ .gt ↔ _
    cases h : compare (PaneIndexOf w a) (PaneIndexOf w b) with
    | lt => simp [Ordering.then, (optNat_compare_lt _ _).mp h]
    | eq =>
      have heq := (optNat_compare_eq _ _).mp h
      have hirrefl : ¬OptNatLt (PaneIndexOf w b) (PaneIndexOf w b) := by
        cases PaneIndexOf w b with
        | none => simp [OptNatLt]
        | some n => simp [OptNatLt]
      simp [Ordering.then, heq, hirrefl, bytes_compare_ne_gt]
    | gt =>
      simp only [Ordering.then, ne_eq, not_true_eq_false, false_iff, not_or]
      constructor
      · intro hlt; rw [(optNat_compare_lt _ _).mpr hlt] at h; exact Ordering.noConfusion h
      · intro ⟨heq, _⟩; rw [(optNat_compare_eq _ _).mpr heq] at h; exact Ordering.noConfusion h
  | zIndex =>
    cases h : compare (floatingPaneRank w a.id) (floatingPaneRank w b.id) with
    | lt => simp [Ordering.then, (nat_compare_lt _ _).mp h]
    | eq =>
      have heq := (nat_compare_eq _ _).mp h
      simp [Ordering.then, heq, bytes_compare_ne_gt]
    | gt =>
      have hgt := (nat_compare_gt _ _).mp h
      simp [Ordering.then]
      omega
  | natural | name =>
    simpa [Ordering.then] using bytes_compare_ne_gt a.title b.title

theorem comparePane_ne_lt (w : Window) (order : Order) (a b : Pane) :
    comparePane w order a b ≠ .lt ↔ PaneOrder w order b a := by
  rw [(comparePane_preorder w order).symm a b]
  cases h : comparePane w order b a with
  | lt => simp [Ordering.swap, (comparePane_ne_gt w order b a).mp (by simp [h])]
  | eq => simp [Ordering.swap, (comparePane_ne_gt w order b a).mp (by simp [h])]
  | gt =>
    have hnot : ¬PaneOrder w order b a := fun hs => ((comparePane_ne_gt w order b a).mpr hs) h
    simp [Ordering.swap, hnot]

theorem paneRows_panes (st : State) (scope : Scope) (w : Window) (sort : SortCriteria)
    (hwin : scope.window = some w) :
    (paneRows st scope sort).filterMap (fun r => r.scope.pane.map Prod.snd) =
      sortedRows sort (comparePane w) w.panes := by
  unfold paneRows
  rw [hwin]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  generalize sortedRows sort (comparePane w) w.panes = panes
  induction panes with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.filterMap_cons, defaults]
    exact congrArg (p :: ·) ih

theorem pane_loop_order (ctx : Context) (st : State) (scope : Scope) (w : Window)
    (sort : SortCriteria) (hwin : scope.window = some w) (notNatural : sort.order ≠ .natural) :
    let panes := (loopRows ctx st scope .panes sort).filterMap (fun r => r.scope.pane.map Prod.snd)
    panes.Perm w.panes ∧ panes.Pairwise (RevIf sort.reversed (PaneOrder w sort.order)) := by
  simp only [loopRows, paneRows_panes st scope w sort hwin]
  refine ⟨sortedRows_perm sort (comparePane w) w.panes, ?_⟩
  unfold sortedRows
  simp only [beq_iff_eq, notNatural, ↓reduceIte]
  have hpre := comparePane_preorder w sort.order
  have hpw := sortRows_pairwise _ (before_total hpre sort.reversed) (before_trans hpre sort.reversed)
    w.panes.length w.panes (Nat.le_refl _)
  refine hpw.imp fun {a b} h => ?_
  cases hrev : sort.reversed with
  | false =>
    simp only [hrev, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at h
    exact (comparePane_ne_gt w sort.order a b).mp h
  | true =>
    simp only [hrev, ↓reduceIte, bne_iff_ne, ne_eq] at h
    exact (comparePane_ne_lt w sort.order a b).mp h

theorem wf_window_paneIds_nodup {st : State} {w : Window}
    (wf : WellFormed st) (hmem : w ∈ st.windows) : (w.panes.map Pane.id).Nodup := by
  have hflat : ((Tmuxspec.Server.paneOwners st.windows).map Prod.fst) =
      st.windows.flatMap (fun w => w.panes.map Pane.id) := by
    unfold Tmuxspec.Server.paneOwners
    rw [List.map_flatMap]
    congr 1
    funext win
    simp [List.map_map, Function.comp_def]
  have hnd := wf.paneIds
  rw [hflat] at hnd
  have hsub : ∀ {ws : List Window}, w ∈ ws →
      (ws.flatMap (fun win => win.panes.map Pane.id)).Nodup → (w.panes.map Pane.id).Nodup := by
    intro ws hm h
    induction ws with
    | nil => cases hm
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.nodup_append] at h
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact h.1
      · exact ih hm' h.2.1
  exact hsub hmem hnd

theorem idxOf?_getElem_nodup {l : List α} [BEq α] [LawfulBEq α] (hnd : l.Nodup)
    (i : Nat) (hi : i < l.length) : l.idxOf? l[i] = some i := by
  induction l generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => simp [List.idxOf?_cons]
    | succ j =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      have hj : j < xs.length := by simpa using hi
      have hne : (x == xs[j]) = false := beq_false_of_ne (fun h => hx (h ▸ List.getElem_mem hj))
      simp [List.idxOf?_cons, hne, ih hxs j hj]

theorem pairwise_idxOf?_lt {l : List Pane} (hnd : (l.map Pane.id).Nodup) :
    l.Pairwise (fun a b => OptNatLt ((l.map Pane.id).idxOf? a.id) ((l.map Pane.id).idxOf? b.id)) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hlt
  have hi' : (l.map Pane.id).idxOf? l[i].id = some i := by
    have h := idxOf?_getElem_nodup hnd i (by simpa using hi)
    rw [List.getElem_map] at h
    exact h
  have hj' : (l.map Pane.id).idxOf? l[j].id = some j := by
    have h := idxOf?_getElem_nodup hnd j (by simpa using hj)
    rw [List.getElem_map] at h
    exact h
  rw [hi', hj']
  exact hlt

theorem pane_loop_wf_creation_strict (ctx : Context) (st : State) (scope : Scope) (w : Window)
    (rev : Bool) (wf : WellFormed st) (hmem : w ∈ st.windows) (hwin : scope.window = some w) :
    let panes := (loopRows ctx st scope .panes ⟨.creation, rev⟩).filterMap (fun r => r.scope.pane.map Prod.snd)
    panes.Perm w.panes ∧ panes.Pairwise (RevIf rev (fun a b => a.id < b.id)) := by
  dsimp only
  obtain ⟨hperm, hord⟩ := pane_loop_order ctx st scope w ⟨.creation, rev⟩ hwin (fun h => Order.noConfusion h)
  refine ⟨hperm, ?_⟩
  have hnd := wf_window_paneIds_nodup wf hmem
  have hne : ((loopRows ctx st scope .panes ⟨.creation, rev⟩).filterMap
      (fun r => r.scope.pane.map Prod.snd)).Pairwise (fun a b => a.id ≠ b.id) := by
    simpa [List.pairwise_map] using List.nodup_iff_pairwise_ne.mp
      ((hperm.map Pane.id).nodup_iff.mpr hnd)
  refine (List.Pairwise.and hord hne).imp fun {a b} ⟨ho, hneq⟩ => ?_
  cases rev <;> simp only [RevIf, PaneOrder, Bool.false_eq_true, ↓reduceIte] at ho ⊢
  · rcases ho with h | ⟨heq, _⟩
    · exact h
    · exact (hneq heq).elim
  · rcases ho with h | ⟨heq, _⟩
    · exact h
    · exact (hneq heq.symm).elim

theorem pane_loop_wf_index_exact (ctx : Context) (st : State) (scope : Scope) (w : Window)
    (rev : Bool) (wf : WellFormed st) (hmem : w ∈ st.windows) (hwin : scope.window = some w) :
    (loopRows ctx st scope .panes ⟨.index, rev⟩).filterMap (fun r => r.scope.pane.map Prod.snd) =
      (if rev then w.panes.reverse else w.panes) ∧
    (loopRows ctx st scope .panes ⟨.index, rev⟩).map (fun r => r.scope.pane.map (·.2.id)) =
      (if rev then w.layout.paneIds.reverse else w.layout.paneIds).map some := by
  have hpanes : (loopRows ctx st scope .panes ⟨.index, rev⟩).filterMap
      (fun r => r.scope.pane.map Prod.snd) = if rev then w.panes.reverse else w.panes := by
    simp only [loopRows, paneRows_panes st scope w ⟨.index, rev⟩ hwin]
    unfold sortedRows
    have hpre := comparePane_preorder w .index
    have hstrict := pairwise_idxOf?_lt (wf_window_paneIds_nodup wf hmem)
    cases rev with
    | false =>
      change sortRows _ w.panes.length w.panes = w.panes
      apply sortRows_of_strict _ (before_total hpre false) (before_trans hpre false) _ _ (Nat.le_refl _)
      refine hstrict.imp fun {a b} hlt => ?_
      have h1 : comparePane w .index a b = .lt := by
        have hlt' := (optNat_compare_lt _ _).mpr hlt
        simp [comparePane, hlt', Ordering.then]
      have h2 : comparePane w .index b a = .gt := by
        have hgt' := (optNat_compare_gt _ _).mpr hlt
        simp [comparePane, hgt', Ordering.then]
      simp [h1, h2]
    | true =>
      change sortRows _ w.panes.length w.panes = w.panes.reverse
      apply sortRows_reverse_of_strict _ (before_total hpre true) (before_trans hpre true) _ _ (Nat.le_refl _)
      refine hstrict.imp fun {a b} hlt => ?_
      have h1 : comparePane w .index a b = .lt := by
        have hlt' := (optNat_compare_lt _ _).mpr hlt
        simp [comparePane, hlt', Ordering.then]
      have h2 : comparePane w .index b a = .gt := by
        have hgt' := (optNat_compare_gt _ _).mpr hlt
        simp [comparePane, hgt', Ordering.then]
      simp [h1, h2]
  refine ⟨hpanes, ?_⟩
  have hmap : ∀ (l : List Pane),
      (l.map fun p =>
        ({ scope := defaults st scope.creator scope.client scope.session scope.link (some (w, p)) scope.commandNames
           current := p.id == w.focus.active } : LoopItem Scope)).map
        (fun r => r.scope.pane.map (·.2.id)) = (l.map Pane.id).map some := by
    intro l
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, defaults]
      exact congrArg (some p.id :: ·) ih
  change (paneRows st scope ⟨.index, rev⟩).map (fun r => r.scope.pane.map (·.2.id)) = _
  unfold paneRows
  rw [hwin]
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hmap]
  have hsorted_eq : sortedRows ⟨.index, rev⟩ (comparePane w) w.panes =
      if rev then w.panes.reverse else w.panes := by
    rw [← paneRows_panes st scope w ⟨.index, rev⟩ hwin]
    exact hpanes
  rw [hsorted_eq, ← (wf.windowsValid w hmem).paneOrder]
  cases rev <;> simp [List.map_reverse]

theorem pane_loop_z_outside (st : State) (scope : Scope) (w : Window) (rev : Bool)
    (hwin : scope.window = some w) :
    loopError st scope .panes ⟨.zIndex, rev⟩ = some .observation ↔
      ∃ a ∈ w.panes, a.title.isEmpty = true ∧ ∃ b ∈ w.panes,
        a.id ≠ b.id ∧ floatingPaneRank w a.id = floatingPaneRank w b.id := by
  simp [loopError, hwin, paneZTitleTie, List.any_map, Function.comp_def, List.any_eq_true]

theorem compareClient_preorder (order : Order) : PreorderCmp (compareClient order) := by
  unfold compareClient
  cases order with
  | activity =>
    exact preorderCmp_then (preorderCmp_flip (preorderCmp_map preorderCmp_nat Client.activity))
      (preorderCmp_map preorderCmp_bytes Client.name)
  | creation =>
    exact preorderCmp_then (preorderCmp_map preorderCmp_nat Client.created)
      (preorderCmp_map preorderCmp_bytes Client.name)
  | natural | index | name | zIndex =>
    exact preorderCmp_then preorderCmp_eq (preorderCmp_map preorderCmp_bytes Client.name)

theorem compareClient_ne_gt (order : Order) (a b : Client) :
    compareClient order a b ≠ .gt ↔ ClientOrder order a b := by
  unfold compareClient ClientOrder
  cases order with
  | activity =>
    cases h : compare b.activity a.activity with
    | lt => simp [Ordering.then, (nat_compare_lt b.activity a.activity).mp h]
    | eq =>
      have heq := (nat_compare_eq b.activity a.activity).mp h
      simp [Ordering.then, heq.symm, bytes_compare_ne_gt]
    | gt =>
      have hgt := (nat_compare_gt b.activity a.activity).mp h
      simp [Ordering.then]; omega
  | creation =>
    cases h : compare a.created b.created with
    | lt => simp [Ordering.then, (nat_compare_lt a.created b.created).mp h]
    | eq =>
      have heq := (nat_compare_eq a.created b.created).mp h
      simp [Ordering.then, heq, bytes_compare_ne_gt]
    | gt =>
      have hgt := (nat_compare_gt a.created b.created).mp h
      simp [Ordering.then]
      omega
  | natural | index | name | zIndex =>
    simpa [Ordering.then] using bytes_compare_ne_gt a.name b.name

theorem compareClient_ne_lt (order : Order) (a b : Client) :
    compareClient order a b ≠ .lt ↔ ClientOrder order b a := by
  rw [(compareClient_preorder order).symm a b]
  cases h : compareClient order b a with
  | lt => simp [Ordering.swap, (compareClient_ne_gt order b a).mp (by simp [h])]
  | eq => simp [Ordering.swap, (compareClient_ne_gt order b a).mp (by simp [h])]
  | gt =>
    have hnot : ¬ClientOrder order b a := fun hs => ((compareClient_ne_gt order b a).mpr hs) h
    simp [Ordering.swap, hnot]

theorem clientRows_clients (st : State) (scope : Scope) (sort : SortCriteria) :
    (clientRows st scope sort).filterMap (·.scope.client) =
      sortedRows sort compareClient (st.clients.filter (·.session.isSome)) := by
  unfold clientRows
  dsimp only
  generalize sortedRows sort compareClient (st.clients.filter (·.session.isSome)) = clients
  induction clients with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.map_cons, List.filterMap_cons, defaults]
    exact congrArg (c :: ·) ih

theorem client_loop_natural_order (ctx : Context) (st : State) (scope : Scope) (rev : Bool) :
    (loopRows ctx st scope .clients ⟨.natural, rev⟩).filterMap (·.scope.client) =
      let attached := st.clients.filter (·.session.isSome)
      if rev then attached.reverse else attached := by
  simp only [loopRows, clientRows_clients]
  rfl

theorem client_loop_order (ctx : Context) (st : State) (scope : Scope) (sort : SortCriteria)
    (notNatural : sort.order ≠ .natural) :
    let clients := (loopRows ctx st scope .clients sort).filterMap (·.scope.client)
    clients.Perm (st.clients.filter (·.session.isSome)) ∧
      clients.Pairwise (RevIf sort.reversed (ClientOrder sort.order)) := by
  simp only [loopRows, clientRows_clients]
  refine ⟨sortedRows_perm sort compareClient _, ?_⟩
  unfold sortedRows
  simp only [beq_iff_eq, notNatural, ↓reduceIte]
  have hpre := compareClient_preorder sort.order
  let attached := st.clients.filter (·.session.isSome)
  have hpw := sortRows_pairwise _ (before_total hpre sort.reversed) (before_trans hpre sort.reversed)
    attached.length attached (Nat.le_refl _)
  refine hpw.imp fun {a b} h => ?_
  cases hrev : sort.reversed with
  | false =>
    simp only [hrev, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at h
    exact (compareClient_ne_gt sort.order a b).mp h
  | true =>
    simp only [hrev, ↓reduceIte, bne_iff_ne, ne_eq] at h
    exact (compareClient_ne_lt sort.order a b).mp h

theorem client_loop_available (st : State) (scope : Scope) (sort : SortCriteria) :
    loopError st scope .clients sort = none := rfl

def PlainLoopFlags (flags : Bytes) : Prop :=
  ∀ b ∈ flags, (97 ≤ b ∧ b ≤ 122) ∨ (65 ≤ b ∧ b ≤ 90)

theorem plainLoopFlags_ne {b : UInt8} (hb : (97 ≤ b ∧ b ≤ 122) ∨ (65 ≤ b ∧ b ≤ 90))
    (c : UInt8) (hc : c < 65 ∨ (90 < c ∧ c < 97) ∨ 122 < c) : b ≠ c := by
  intro heq
  subst heq
  rw [UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt8.le_iff_toNat_le] at hb
  rw [UInt8.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt] at hc
  change (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) at hb
  change b.toNat < 65 ∨ (90 < b.toNat ∧ b.toNat < 97) ∨ 122 < b.toNat at hc
  omega

theorem seek_step_plain (ends : Bytes) (b : UInt8) (rest : Bytes)
    (hne35 : b ≠ 35) (hne125 : b ≠ 125) (hnot : ends.contains b = false) :
    seek ends 0 (b :: rest) = (seek ends 0 rest).map (· + 1) := by
  have hmem : b ∉ ends := by simpa using hnot
  cases rest with
  | nil =>
    rw [seek.eq_def]
    simp [hne125, hmem]
  | cons nxt tl =>
    rw [seek.eq_def]
    simp [hne35, hne125, hmem]

theorem seek_colon_plain (flags body : Bytes) (hplain : PlainLoopFlags flags) :
    seek [58, 59] 0 (flags ++ 58 :: body) = some flags.length := by
  induction flags with
  | nil => rfl
  | cons b rest ih =>
    have hb := hplain b (List.mem_cons_self ..)
    have hrest : PlainLoopFlags rest := fun c hc => hplain c (List.mem_cons_of_mem b hc)
    have hne35 : b ≠ 35 := plainLoopFlags_ne hb 35 (Or.inl (by decide))
    have hne58 : b ≠ 58 := plainLoopFlags_ne hb 58 (Or.inl (by decide))
    have hne59 : b ≠ 59 := plainLoopFlags_ne hb 59 (Or.inl (by decide))
    have hne125 : b ≠ 125 := plainLoopFlags_ne hb 125 (Or.inr (Or.inr (by decide)))
    have hnot : ([58, 59] : Bytes).contains b = false := by
      simp [hne58, hne59]
    rw [List.cons_append, seek_step_plain [58, 59] b (rest ++ 58 :: body) hne35 hne125 hnot, ih hrest]
    rfl

theorem unescape_step_plain (b : UInt8) (rest : Bytes) (hne35 : b ≠ 35) (hne125 : b ≠ 125) :
    unescape 0 (b :: rest) = b :: unescape 0 rest := by
  cases rest with
  | nil =>
    rw [unescape.eq_def]
    simp [hne125]
  | cons nxt tl =>
    rw [unescape.eq_def]
    simp [hne35, hne125]

theorem unescape_plain (flags : Bytes) (hplain : PlainLoopFlags flags) :
    unescape 0 flags = flags := by
  induction flags with
  | nil => rfl
  | cons b rest ih =>
    have hb := hplain b (List.mem_cons_self ..)
    have hrest : PlainLoopFlags rest := fun c hc => hplain c (List.mem_cons_of_mem b hc)
    have hne35 : b ≠ 35 := plainLoopFlags_ne hb 35 (Or.inl (by decide))
    have hne125 : b ≠ 125 := plainLoopFlags_ne hb 125 (Or.inr (Or.inr (by decide)))
    rw [unescape_step_plain b rest hne35 hne125, ih hrest]

theorem plainLoopFlags_nonzero (flags : Bytes) (hplain : PlainLoopFlags flags) : 0 ∉ flags := by
  intro hmem
  exact plainLoopFlags_ne (hplain 0 hmem) 0 (Or.inl (by decide)) rfl

theorem plainLoopFlags_noHash (flags : Bytes) (hplain : PlainLoopFlags flags) :
    flags.contains 35 = false := by
  cases h : flags.contains 35 with
  | false => rfl
  | true =>
    have hmem : (35 : UInt8) ∈ flags := by simpa using h
    exact (plainLoopFlags_ne (hplain 35 hmem) 35 (Or.inl (by decide)) rfl).elim

theorem parse_loop_flags (sources : Given σ) (scope : σ) (tok : UInt8) (flags body : Bytes)
    (htok : tok = 83 ∨ tok = 87 ∨ tok = 80 ∨ tok = 76) (hplain : PlainLoopFlags flags) :
    parseModifiers (expandAt sources 99 scope [] {} []) (tok :: (flags ++ 58 :: body)) =
      .ok (some ([⟨[tok], if flags.isEmpty then [] else [flags]⟩], body)) := by
  cases flags with
  | nil =>
    have hbare : [tok] ∈ bareModifiers := by rcases htok with rfl | rfl | rfl | rfl <;> decide
    simpa using parse_bare (expandAt sources 99 scope [] {} []) [tok] body hbare
  | cons f fs =>
    have hf := hplain f (List.mem_cons_self ..)
    have hneEnd : modifierEnd f = false := by
      have h58 := plainLoopFlags_ne hf 58 (Or.inl (by decide))
      have h59 := plainLoopFlags_ne hf 59 (Or.inl (by decide))
      simp [modifierEnd, h58, h59]
    have hnePunct : punctuation f = false := by
      have hf' : (97 ≤ f.toNat ∧ f.toNat ≤ 122) ∨ (65 ≤ f.toNat ∧ f.toNat ≤ 90) := by
        rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨UInt8.le_iff_toNat_le.mp h1, UInt8.le_iff_toNat_le.mp h2⟩
        · exact Or.inr ⟨UInt8.le_iff_toNat_le.mp h1, UInt8.le_iff_toNat_le.mp h2⟩
      unfold punctuation
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        UInt8.le_iff_toNat_le]
      have h1 : ¬33 ≤ f.toNat ∨ ¬f.toNat ≤ 47 := by omega
      have h2 : ¬58 ≤ f.toNat ∨ ¬f.toNat ≤ 64 := by omega
      have h3 : ¬91 ≤ f.toNat ∨ ¬f.toNat ≤ 96 := by omega
      have h4 : ¬123 ≤ f.toNat ∨ ¬f.toNat ≤ 126 := by omega
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hnotPair : (["||", "&&", "!!", "!=", "==", "<=", ">="].map bytes).contains [tok, f] = false := by
      have hpairs : ["||", "&&", "!!", "!=", "==", "<=", ">="].map bytes =
          [[124, 124], [38, 38], [33, 33], [33, 61], [61, 61], [60, 61], [62, 61]] := by
        decide +kernel
      rw [hpairs]
      rcases htok with rfl | rfl | rfl | rfl <;> simp
    have hseek := seek_colon_plain (f :: fs) body hplain
    have hstep : modifierPass tok ((f :: fs) ++ 58 :: body) =
        .step ⟨[tok], [f :: fs]⟩ (f :: fs).length := by
      have htake : ((f :: fs) ++ 58 :: body).take (f :: fs).length = f :: fs := by simp
      have harg : (bytes "ImCLNPSOVst=pReqWcA").contains tok = true := by
        rcases htok with rfl | rfl | rfl | rfl <;> decide +kernel
      have hhead : ((f :: fs) ++ 58 :: body).headD 0 = f := rfl
      have hmod : modifierStep tok ((f :: fs) ++ 58 :: body) =
          some (⟨[tok], [f :: fs]⟩, (f :: fs).length) := by
        unfold modifierStep
        simp only [hhead, hneEnd, hnePunct, hnotPair, harg,
          Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hseek, Option.map_some, htake]
      have hne59 : tok ≠ 59 := by rcases htok with rfl | rfl | rfl | rfl <;> decide
      have hne58 : tok ≠ 58 := by rcases htok with rfl | rfl | rfl | rfl <;> decide
      have hne63 : tok ≠ 63 := by rcases htok with rfl | rfl | rfl | rfl <;> decide
      simp only [modifierPass, modifierPrefix, beq_iff_eq, hne59, hne58, hne63, ↓reduceIte, hmod]
    have hdrop : ((f :: fs) ++ 58 :: body).drop (f :: fs).length = 58 :: body := by simp
    rw [parse_single_modifier _ tok _ body _ (f :: fs).length hstep hdrop]
    have hunesc := unescape_plain (f :: fs) hplain
    have hcstr : cString (f :: fs) = f :: fs := cString_nonzero _ (plainLoopFlags_nonzero _ hplain)
    have hnoHash : (f :: fs).contains 35 = false := plainLoopFlags_noHash _ hplain
    have heval : expandAt sources 99 scope [] {} [] (unescape 0 (f :: fs)) = .ok (f :: fs) := by
      rw [hunesc, expandAt_admitted _ _ _ _ _ _ _ (by rfl), hcstr]
      exact scan_plain _ _ _ _ hnoHash
    simp [heval, Except.map, Pure.pure, Except.pure, Bind.bind, Except.bind]

theorem loopSort_from_args (tok : UInt8) (flags : Bytes) :
    loopSort tok ((if flags.isEmpty then ([] : List Bytes) else [flags]).headD []) =
      loopSort tok flags := by
  cases flags <;> rfl

theorem collect_loop_sort (tok : UInt8) (flags : Bytes)
    (htok : tok = 83 ∨ tok = 87 ∨ tok = 80 ∨ tok = 76) :
    (collect {} ⟨[tok], if flags.isEmpty then [] else [flags]⟩).sort = loopSort tok flags := by
  cases flags with
  | nil => rcases htok with rfl | rfl | rfl | rfl <;> rfl
  | cons f fs => rcases htok with rfl | rfl | rfl | rfl <;> rfl

theorem expand_session_loop_order (ctx : Context) (st : State) (scope : Scope)
    (flags body : Bytes) (wf : WellFormed st) (hplain : PlainLoopFlags flags)
    (frame : Framed (83 :: (flags ++ 58 :: body))) :
    let sort := loopSort 83 flags
    let rows := loopRows ctx st scope .sessions sort
    expandIn ctx st scope (braces (83 :: (flags ++ 58 :: body))) =
      (renderRows (expandAt (given ctx st) 99) {} [] .sessions rows body).toOption ∧
      (rows.filterMap (·.scope.session)).Perm st.sessions ∧
      (rows.filterMap (·.scope.session)).Pairwise (RevIf sort.reversed (SessionStrictOrder sort.order)) := by
  have hparse := parse_loop_flags (given ctx st) scope 83 flags body (Or.inl rfl) hplain
  have hcollect := collect_loop_sort 83 flags (Or.inl rfl)
  have hexp : expandIn ctx st scope (braces (83 :: (flags ++ 58 :: body))) =
      (renderRows (expandAt (given ctx st) 99) {} [] .sessions
        (loopRows ctx st scope .sessions (loopSort 83 flags)) body).toOption := by
    unfold expandIn
    have hspec := loop_spec (given ctx st) scope {} .sessions (83 :: (flags ++ 58 :: body)) body
      (if flags.isEmpty then [] else [flags]) frame (by rfl) hparse trivial
      (by simp [LoopReady]) (by rfl)
    simp only [loopToken] at hspec
    rw [hcollect] at hspec
    exact congrArg Except.toOption hspec
  obtain ⟨hperm, hord⟩ := session_loop_wf_order ctx st scope (loopSort 83 flags) wf
  exact ⟨hexp, hperm, hord⟩

theorem expand_window_loop_order (ctx : Context) (st : State) (scope : Scope) (s : Session)
    (flags body : Bytes) (wf : WellFormed st) (hmem : s ∈ st.sessions)
    (hses : scope.session = some s) (hplain : PlainLoopFlags flags)
    (frame : Framed (87 :: (flags ++ 58 :: body)))
    (hok : loopError st scope .windows (loopSort 87 flags) = none) :
    let sort := loopSort 87 flags
    let rows := loopRows ctx st scope .windows sort
    expandIn ctx st scope (braces (87 :: (flags ++ 58 :: body))) =
      (renderRows (expandAt (given ctx st) 99) {} [] .windows rows body).toOption ∧
      (rows.filterMap (fun r => r.scope.link.map Prod.snd)).Perm s.links ∧
      (rows.filterMap (fun r => r.scope.link.map Prod.snd)).Pairwise
        (RevIf sort.reversed (WindowOrder st sort.order)) := by
  have hparse := parse_loop_flags (given ctx st) scope 87 flags body (Or.inr (Or.inl rfl)) hplain
  have hcollect := collect_loop_sort 87 flags (Or.inr (Or.inl rfl))
  have hexp : expandIn ctx st scope (braces (87 :: (flags ++ 58 :: body))) =
      (renderRows (expandAt (given ctx st) 99) {} [] .windows
        (loopRows ctx st scope .windows (loopSort 87 flags)) body).toOption := by
    unfold expandIn
    have hspec := loop_spec (given ctx st) scope {} .windows (87 :: (flags ++ 58 :: body)) body
      (if flags.isEmpty then [] else [flags]) frame (by rfl) hparse trivial
      (by simp [LoopReady, given, Tmuxspec.Server.Formats.Scope.hasObject, hses])
      (by simp only [given, loopToken]; rw [hcollect]; exact hok)
    simp only [loopToken] at hspec
    rw [hcollect] at hspec
    exact congrArg Except.toOption hspec
  obtain ⟨hperm, hord⟩ := window_loop_order ctx st scope s (loopSort 87 flags) wf hmem hses hok
  exact ⟨hexp, hperm, hord⟩

theorem expand_pane_loop_order (ctx : Context) (st : State) (scope : Scope) (w : Window)
    (flags body : Bytes) (hwin : scope.window = some w) (hplain : PlainLoopFlags flags)
    (frame : Framed (80 :: (flags ++ 58 :: body)))
    (hok : loopError st scope .panes (loopSort 80 flags) = none) :
    let sort := loopSort 80 flags
    let rows := loopRows ctx st scope .panes sort
    expandIn ctx st scope (braces (80 :: (flags ++ 58 :: body))) =
      (renderRows (expandAt (given ctx st) 99) {} [] .panes rows body).toOption ∧
      (rows.filterMap (fun r => r.scope.pane.map Prod.snd)).Perm w.panes ∧
      (rows.filterMap (fun r => r.scope.pane.map Prod.snd)).Pairwise
        (RevIf sort.reversed (PaneOrder w sort.order)) := by
  have hparse := parse_loop_flags (given ctx st) scope 80 flags body
    (Or.inr (Or.inr (Or.inl rfl))) hplain
  have hcollect := collect_loop_sort 80 flags (Or.inr (Or.inr (Or.inl rfl)))
  have hnotNat : (loopSort 80 flags).order ≠ .natural := by
    simp only [loopSort_panes]
    split <;> try decide
    split <;> decide
  have hexp : expandIn ctx st scope (braces (80 :: (flags ++ 58 :: body))) =
      (renderRows (expandAt (given ctx st) 99) {} [] .panes
        (loopRows ctx st scope .panes (loopSort 80 flags)) body).toOption := by
    unfold expandIn
    have hspec := loop_spec (given ctx st) scope {} .panes (80 :: (flags ++ 58 :: body)) body
      (if flags.isEmpty then [] else [flags]) frame (by rfl) hparse trivial
      (by simp [LoopReady, given, Tmuxspec.Server.Formats.Scope.hasObject, hwin])
      (by simp only [given, loopToken]; rw [hcollect]; exact hok)
    simp only [loopToken] at hspec
    rw [hcollect] at hspec
    exact congrArg Except.toOption hspec
  obtain ⟨hperm, hord⟩ := pane_loop_order ctx st scope w (loopSort 80 flags) hwin hnotNat
  exact ⟨hexp, hperm, hord⟩

theorem expand_client_loop_order (ctx : Context) (st : State) (scope : Scope)
    (flags body : Bytes) (hplain : PlainLoopFlags flags)
    (frame : Framed (76 :: (flags ++ 58 :: body))) :
    let sort := loopSort 76 flags
    let rows := loopRows ctx st scope .clients sort
    let clients := rows.filterMap (·.scope.client)
    let attached := st.clients.filter (·.session.isSome)
    expandIn ctx st scope (braces (76 :: (flags ++ 58 :: body))) =
      (renderRows (expandAt (given ctx st) 99) {} [] .clients rows body).toOption ∧
      clients.Perm attached ∧
      (if sort.order == .natural then clients = (if sort.reversed then attached.reverse else attached)
       else clients.Pairwise (RevIf sort.reversed (ClientOrder sort.order))) := by
  have hparse := parse_loop_flags (given ctx st) scope 76 flags body
    (Or.inr (Or.inr (Or.inr rfl))) hplain
  have hcollect := collect_loop_sort 76 flags (Or.inr (Or.inr (Or.inr rfl)))
  have hok : loopError st scope .clients (loopSort 76 flags) = none := by
    exact client_loop_available st scope _
  have hexp : expandIn ctx st scope (braces (76 :: (flags ++ 58 :: body))) =
      (renderRows (expandAt (given ctx st) 99) {} [] .clients
        (loopRows ctx st scope .clients (loopSort 76 flags)) body).toOption := by
    unfold expandIn
    have hspec := loop_spec (given ctx st) scope {} .clients (76 :: (flags ++ 58 :: body)) body
      (if flags.isEmpty then [] else [flags]) frame (by rfl) hparse trivial
      (by simp [LoopReady])
      (by simp only [given, loopToken]; rw [hcollect]; exact hok)
    simp only [loopToken] at hspec
    rw [hcollect] at hspec
    exact congrArg Except.toOption hspec
  by_cases hnat : (loopSort 76 flags).order = .natural
  · have heq := client_loop_natural_order ctx st scope (loopSort 76 flags).reversed
    have hsort : loopSort 76 flags = ⟨.natural, (loopSort 76 flags).reversed⟩ := by
      cases h : loopSort 76 flags; simp_all
    refine ⟨hexp, ?_, ?_⟩
    · rw [hsort, heq]
      cases (loopSort 76 flags).reversed
      · exact List.Perm.refl _
      · exact List.reverse_perm _
    · simp only [beq_iff_eq, hnat, ↓reduceIte]
      rw [hsort]
      exact heq
  · obtain ⟨hperm, hord⟩ := client_loop_order ctx st scope (loopSort 76 flags) hnat
    exact ⟨hexp, hperm, by simp only [beq_iff_eq, hnat, ↓reduceIte]; exact hord⟩

end Tmuxspec.Format
