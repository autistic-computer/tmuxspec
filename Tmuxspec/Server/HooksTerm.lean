import Tmuxspec.Server.QueueInvariant

namespace Tmuxspec.Server.Queue

open Parse (bytes)

inductive PathIn (hooks : List Bytes) (calls : Bytes → Bytes → Prop) : Bytes → Bytes → Prop where
  | step {a b : Bytes} : a ∈ hooks → b ∈ hooks → calls a b → PathIn hooks calls a b
  | trans {a b c : Bytes} : a ∈ hooks → calls a b → PathIn hooks calls b c → PathIn hooks calls a c

def NoHookCycle (hooks : List Bytes) (calls : Bytes → Bytes → Prop) : Prop :=
  ∀ h ∈ hooks, ¬ PathIn hooks calls h h

theorem pathIn_sub {s1 s2 : List Bytes} {calls : Bytes → Bytes → Prop}
    (sub : ∀ x ∈ s1, x ∈ s2) {a b : Bytes} (p : PathIn s1 calls a b) :
    PathIn s2 calls a b := by
  induction p with
  | step ha hb hab => exact PathIn.step (sub _ ha) (sub _ hb) hab
  | trans ha hab _ ih => exact PathIn.trans (sub _ ha) hab ih

theorem pathIn_append {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    {a b c : Bytes} (p1 : PathIn hooks calls a b) (p2 : PathIn hooks calls b c) :
    PathIn hooks calls a c := by
  induction p1 with
  | step ha _ hab => exact PathIn.trans ha hab p2
  | trans ha hab _ ih => exact PathIn.trans ha hab (ih p2)

theorem length_erase_lt [BEq α] [LawfulBEq α] {xs : List α} {x : α} (mem : x ∈ xs) :
    (xs.erase x).length < xs.length := by
  induction xs with
  | nil => simp at mem
  | cons y ys ih =>
    by_cases h : y = x
    · subst h; simp [List.erase_cons_head]
    · have hB : (y == x) = false := by simp [h]
      have hMem : x ∈ ys := (List.mem_cons.mp mem).resolve_left (fun eq => h eq.symm)
      simp only [List.erase_cons, hB, List.length_cons]
      exact Nat.succ_lt_succ (ih hMem)

theorem mem_erase_of_ne [BEq α] [LawfulBEq α] {xs : List α} {x y : α}
    (mem : y ∈ xs) (hne : y ≠ x) : y ∈ xs.erase x := by
  induction xs with
  | nil => simp at mem
  | cons a as ih =>
    by_cases ha : a = x
    · subst ha
      have hMem : y ∈ as := (List.mem_cons.mp mem).resolve_left hne
      simpa [List.erase_cons_head] using hMem
    · have hB : (a == x) = false := by simp [ha]
      simp only [List.erase_cons, hB]
      rcases List.mem_cons.mp mem with rfl | hMem
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem a (ih hMem)

theorem nodup_subset_length [BEq α] [LawfulBEq α] {xs ys : List α}
    (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    obtain ⟨hFresh, hRest⟩ := List.nodup_cons.mp nd
    have hxIn : x ∈ ys := sub x (List.mem_cons_self ..)
    have hSub' : ∀ z ∈ rest, z ∈ ys.erase x := by
      intro z hz
      exact mem_erase_of_ne (sub z (List.mem_cons_of_mem x hz)) (fun eq => hFresh (eq ▸ hz))
    have hLe := ih hRest hSub'
    have hLt := length_erase_lt hxIn
    simp only [List.length_cons]
    omega

theorem simple_chain_path {hooks : List Bytes} {calls : Bytes → Bytes → Prop}
    (xs : List Bytes) (last : Bytes)
    (inH : ∀ u ∈ xs, u ∈ hooks) (lastIn : last ∈ hooks)
    (edges : ∀ i (hi : i + 1 < (xs ++ [last]).length),
      calls ((xs ++ [last])[i]) ((xs ++ [last])[i + 1]))
    {u : Bytes} (hu : u ∈ xs) : PathIn hooks calls u last := by
  induction xs generalizing u with
  | nil => simp at hu
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hu
      subst hu
      have h0 : 0 + 1 < ([u] ++ [last]).length := by simp
      exact PathIn.step (inH u (List.mem_cons_self ..)) lastIn (edges 0 h0)
    | cons b bs =>
      have hEdge0 : calls a b := edges 0 (by simp)
      have hEdgesRest : ∀ i (hi : i + 1 < ((b :: bs) ++ [last]).length),
          calls (((b :: bs) ++ [last])[i]) (((b :: bs) ++ [last])[i + 1]) := by
        intro i hi
        have h := edges (i + 1) (by simpa using Nat.succ_lt_succ hi)
        simpa [List.cons_append] using h
      have hSubRest : ∀ x ∈ b :: bs, x ∈ hooks := fun x hx => inH x (List.mem_cons_of_mem a hx)
      rcases List.mem_cons.mp hu with rfl | hInRest
      · exact PathIn.trans (inH u (List.mem_cons_self ..)) hEdge0
          (ih hSubRest hEdgesRest (List.mem_cons_self ..))
      · exact ih hSubRest hEdgesRest hInRest

theorem sink_exists (hooks : List Bytes) (calls : Bytes → Bytes → Prop)
    (acyclic : NoHookCycle hooks calls) (ne : hooks ≠ []) :
    ∃ s ∈ hooks, ∀ b ∈ hooks, ¬ calls s b := by
  by_cases hSink : ∃ s ∈ hooks, ∀ b ∈ hooks, ¬ calls s b
  · exact hSink
  · exfalso
    have hNext : ∀ u ∈ hooks, ∃ v ∈ hooks, calls u v := by
      intro u hu
      by_cases hex : ∃ v ∈ hooks, calls u v
      · exact hex
      · exfalso
        exact hSink ⟨u, hu, fun v hv hEdge => hex ⟨v, hv, hEdge⟩⟩
    have build : ∀ n, ∃ (xs : List Bytes) (last : Bytes),
        (xs ++ [last]).length = n + 1 ∧ (xs ++ [last]).Nodup ∧
        (∀ u ∈ xs ++ [last], u ∈ hooks) ∧
        ∀ i (hi : i + 1 < (xs ++ [last]).length),
          calls ((xs ++ [last])[i]) ((xs ++ [last])[i + 1]) := by
      intro n
      induction n with
      | zero =>
        cases hooks with
        | nil => exact (ne rfl).elim
        | cons h0 _ =>
          exact ⟨[], h0, rfl, by simp, fun u hu => by simp at hu; subst hu; exact List.mem_cons_self ..,
            fun i hi => by simp at hi⟩
      | succ k ih =>
        obtain ⟨xs, last, hLen, hNd, hIn, hEdges⟩ := ih
        have hLastIn : last ∈ hooks := hIn last (by simp)
        obtain ⟨w, hwIn, hEdge⟩ := hNext last hLastIn
        have hwFresh : w ∉ xs ++ [last] := by
          intro hwMem
          rcases List.mem_append.mp hwMem with hInXs | hEqLast
          · have hPath := simple_chain_path xs last (fun u hu => hIn u (List.mem_append_left _ hu))
              hLastIn hEdges hInXs
            exact acyclic w hwIn (pathIn_append hPath (PathIn.step hLastIn hwIn hEdge))
          · simp only [List.mem_singleton] at hEqLast
            rw [hEqLast] at hEdge
            exact acyclic last hLastIn (PathIn.step hLastIn hLastIn hEdge)
        refine ⟨xs ++ [last], w, by simp only [List.length_append, List.length_singleton] at hLen ⊢; omega, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hNd, by simp, fun a ha b hb eq => ?_⟩
          simp only [List.mem_singleton] at hb
          subst hb; subst eq
          exact hwFresh ha
        · intro u hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact hIn u h1
          · simp only [List.mem_singleton] at h2; subst h2; exact hwIn
        · intro i hi
          have hi' : i + 1 < (xs ++ [last]).length + 1 := by simpa using hi
          by_cases hLastIdx : i + 1 < (xs ++ [last]).length
          · have h1 : ((xs ++ [last]) ++ [w])[i] = (xs ++ [last])[i] :=
              List.getElem_append_left (Nat.lt_trans (Nat.lt_succ_self i) hLastIdx)
            have h2 : ((xs ++ [last]) ++ [w])[i + 1] = (xs ++ [last])[i + 1] :=
              List.getElem_append_left hLastIdx
            rw [h1, h2]
            exact hEdges i hLastIdx
          · have hiEq : i = xs.length := by simp at hLastIdx hi'; omega
            have h1 : ((xs ++ [last]) ++ [w])[i] = last := by
              have hA : ((xs ++ [last]) ++ [w])[i] = (xs ++ [last])[i] :=
                List.getElem_append_left (by simp [hiEq])
              rw [hA]
              simp [hiEq]
            have h2 : ((xs ++ [last]) ++ [w])[i + 1] = w := by
              have hA : ((xs ++ [last]) ++ [w])[i + 1] = [w][(i + 1) - (xs ++ [last]).length]'(by simp [hiEq]) :=
                List.getElem_append_right (by simp [hiEq])
              rw [hA]
              simp [hiEq]
            rw [h1, h2]
            exact hEdge
    obtain ⟨xs, last, hLen, hNd, hIn, _⟩ := build hooks.length
    have hLe := nodup_subset_length hNd hIn
    omega

theorem acyclic_rank_aux (n : Nat) :
    ∀ (hooks : List Bytes) (calls : Bytes → Bytes → Prop),
      hooks.length ≤ n → NoHookCycle hooks calls →
      ∃ rank : Bytes → Nat,
        (∀ h ∈ hooks, rank h < hooks.length) ∧
        (∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a) := by
  induction n with
  | zero =>
    intro hooks calls hLen _
    have hNil : hooks = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hLen)
    subst hNil
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ k ih =>
    intro hooks calls hLen acyclic
    cases hEq : hooks with
    | nil => exact ⟨fun _ => 0, by simp, by simp⟩
    | cons _ _ =>
      rw [← hEq]
      obtain ⟨s, hsIn, hsSink⟩ := sink_exists hooks calls acyclic (by rw [hEq]; exact List.cons_ne_nil _ _)
      let rest := hooks.filter (· != s)
      have hRestSub : ∀ x ∈ rest, x ∈ hooks := fun x hx => (List.mem_filter.mp hx).1
      have hRestLen : rest.length < hooks.length := by
        have hAux : ∀ (xs : List Bytes), s ∈ xs → (xs.filter (· != s)).length < xs.length := by
          intro xs hm
          induction xs with
          | nil => simp at hm
          | cons y ys ihy =>
            rcases List.mem_cons.mp hm with rfl | hm'
            · simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
              exact Nat.lt_succ_of_le (List.length_filter_le (· != s) ys)
            · by_cases hy : y = s
              · rw [hy]
                simp only [List.filter_cons, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
                exact Nat.lt_succ_of_le (List.length_filter_le (· != s) ys)
              · have hyB : (y != s) = true := by simp [hy]
                simp only [List.filter_cons, hyB, ↓reduceIte, List.length_cons]
                exact Nat.succ_lt_succ (ihy hm')
        exact hAux hooks hsIn
      have hRestAcyclic : NoHookCycle rest calls := fun h hh p =>
        acyclic h (hRestSub h hh) (pathIn_sub hRestSub p)
      obtain ⟨r', hBound', hEdge'⟩ := ih rest calls (by omega) hRestAcyclic
      refine ⟨fun h => if h == s then 0 else r' h + 1, ?_, ?_⟩
      · intro h hh
        by_cases hEqS : h = s
        · subst hEqS; simp only [beq_self_eq_true, ↓reduceIte]; omega
        · have hB : (h == s) = false := by simp [hEqS]
          simp only [hB, Bool.false_eq_true, ↓reduceIte]
          have hInRest : h ∈ rest := List.mem_filter.mpr ⟨hh, by simp [hEqS]⟩
          have := hBound' h hInRest
          omega
      · intro a ha b hb hab
        have haNeS : a ≠ s := fun eq => hsSink b hb (eq ▸ hab)
        have haB : (a == s) = false := by simp [haNeS]
        have haRest : a ∈ rest := List.mem_filter.mpr ⟨ha, by simp [haNeS]⟩
        by_cases hbEqS : b = s
        · subst hbEqS
          simp only [beq_self_eq_true, ↓reduceIte, haB, Bool.false_eq_true]
          exact Nat.zero_lt_succ _
        · have hbB : (b == s) = false := by simp [hbEqS]
          have hbRest : b ∈ rest := List.mem_filter.mpr ⟨hb, by simp [hbEqS]⟩
          simp only [haB, hbB, Bool.false_eq_true, ↓reduceIte]
          exact Nat.succ_lt_succ (hEdge' a haRest b hbRest hab)

theorem acyclic_rank (hooks : List Bytes) (calls : Bytes → Bytes → Prop)
    (acyclic : NoHookCycle hooks calls) :
    ∃ rank : Bytes → Nat,
      (∀ h ∈ hooks, rank h < hooks.length) ∧
      (∀ a ∈ hooks, ∀ b ∈ hooks, calls a b → rank b < rank a) :=
  acyclic_rank_aux hooks.length hooks calls (Nat.le_refl _) acyclic

def Tuple : Nat → Type
  | 0 => Unit
  | k + 1 => Nat × Tuple k

def TupleLt : (k : Nat) → Tuple k → Tuple k → Prop
  | 0, _, _ => False
  | k + 1, (a, r), (b, s) => a < b ∨ (a = b ∧ TupleLt k r s)

theorem tupleLt_wf : (k : Nat) → WellFounded (TupleLt k)
  | 0 => ⟨fun u => Acc.intro u (fun _ h => h.elim)⟩
  | k + 1 => by
    have hK := tupleLt_wf k
    refine ⟨fun ⟨a, r⟩ => ?_⟩
    induction a using Nat.lt_wfRel.wf.induction generalizing r with
    | h a iha =>
      induction r using hK.induction with
      | h r ihr =>
        apply Acc.intro
        intro ⟨b, s⟩ hlt
        rcases hlt with h1 | ⟨rfl, h2⟩
        · exact iha b h1 s
        · exact ihr s h2

theorem perm_split_mem {α : Type} {xs : List α} {a : α} (h : a ∈ xs) :
    ∃ rest, xs.Perm (a :: rest) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | hIn
    · exact ⟨xs, List.Perm.refl _⟩
    · obtain ⟨rest, hP⟩ := ih hIn
      exact ⟨x :: rest, (List.Perm.cons x hP).trans (List.Perm.swap a x rest)⟩

def OneStepLt {α : Type} (r : α → α → Prop) (ys xs : List α) : Prop :=
  ∃ a rep rest, xs.Perm (a :: rest) ∧ ys.Perm (rep ++ rest) ∧ ∀ b ∈ rep, r b a

theorem oneStepLt_perm_left {α : Type} {r : α → α → Prop} {ys1 ys2 xs : List α}
    (hp : ys1.Perm ys2) (hlt : OneStepLt r ys2 xs) : OneStepLt r ys1 xs := by
  obtain ⟨a, rep, rest, h1, h2, h3⟩ := hlt
  exact ⟨a, rep, rest, h1, hp.trans h2, h3⟩

theorem oneStepLt_perm_right {α : Type} {r : α → α → Prop} {ys xs1 xs2 : List α}
    (hp : xs1.Perm xs2) (hlt : OneStepLt r ys xs1) : OneStepLt r ys xs2 := by
  obtain ⟨a, rep, rest, h1, h2, h3⟩ := hlt
  exact ⟨a, rep, rest, hp.symm.trans h1, h2, h3⟩

theorem acc_oneStepLt_perm {α : Type} {r : α → α → Prop} {xs ys : List α}
    (hp : xs.Perm ys) (hAcc : Acc (OneStepLt r) xs) : Acc (OneStepLt r) ys := by
  cases hAcc with
  | intro _ f =>
    exact Acc.intro ys (fun zs hlt => f zs (oneStepLt_perm_right hp.symm hlt))

theorem oneStepLt_wf {α : Type} {r : α → α → Prop} (wf : WellFounded r) :
    WellFounded (OneStepLt r) := by
  have acc_cons : ∀ {a : α}, Acc r a → ∀ {rest : List α}, Acc (OneStepLt r) rest →
      Acc (OneStepLt r) (a :: rest) := by
    intro a hAccA
    induction hAccA with
    | intro a _ iha =>
      intro rest hAccRest
      induction hAccRest with
      | intro rest hStepRest ihRest =>
        apply Acc.intro
        intro ys hlt
        obtain ⟨x, rep, tail, hXPerm, hYPerm, hRep⟩ := hlt
        by_cases hEq : x = a
        · subst hEq
          have hTailPerm : rest.Perm tail := hXPerm.cons_inv
          have hAccTail : Acc (OneStepLt r) tail := acc_oneStepLt_perm hTailPerm (Acc.intro rest hStepRest)
          have hApp : ∀ (l : List α), (∀ b ∈ l, r b x) → Acc (OneStepLt r) (l ++ tail) := by
            intro l
            induction l with
            | nil => intro _; exact hAccTail
            | cons b bs ihb =>
              intro hB
              exact iha b (hB b (List.mem_cons_self ..)) (ihb (fun c hc => hB c (List.mem_cons_of_mem b hc)))
          exact acc_oneStepLt_perm hYPerm.symm (hApp rep hRep)
        · have hAIn : a ∈ tail := by
            have hm : a ∈ x :: tail := hXPerm.mem_iff.mp (List.mem_cons_self ..)
            exact (List.mem_cons.mp hm).resolve_left (Ne.symm hEq)
          obtain ⟨tail', hTail'⟩ := perm_split_mem hAIn
          have hRestPerm : rest.Perm (x :: tail') :=
            ((hXPerm.trans (List.Perm.cons x hTail')).trans (List.Perm.swap a x tail')).cons_inv
          have hStepRest : OneStepLt r (rep ++ tail') rest :=
            ⟨x, rep, tail', hRestPerm, List.Perm.refl _, hRep⟩
          have hAccNew : Acc (OneStepLt r) (a :: (rep ++ tail')) := ihRest (rep ++ tail') hStepRest
          have hYNew : (a :: (rep ++ tail')).Perm ys :=
            ((List.perm_middle (l₁ := rep) (l₂ := tail') (a := a)).symm.trans
              (List.Perm.append_left rep hTail'.symm)).trans hYPerm.symm
          exact acc_oneStepLt_perm hYNew hAccNew
  refine ⟨fun xs => ?_⟩
  induction xs with
  | nil =>
    apply Acc.intro
    intro ys ⟨a, _, rest, hP, _, _⟩
    have := hP.length_eq
    simp at this
  | cons a rest ih => exact acc_cons (wf.apply a) ih

inductive MSetLt {α : Type} (r : α → α → Prop) : List α → List α → Prop where
  | single {ys xs : List α} : OneStepLt r ys xs → MSetLt r ys xs
  | trans {ys zs xs : List α} : MSetLt r ys zs → OneStepLt r zs xs → MSetLt r ys xs

theorem msetLt_trans {α : Type} {r : α → α → Prop} {xs ys zs : List α}
    (h1 : MSetLt r xs ys) (h2 : MSetLt r ys zs) : MSetLt r xs zs := by
  induction h2 with
  | single h => exact MSetLt.trans h1 h
  | trans _ h ih => exact MSetLt.trans ih h

theorem msetLt_perm_left {α : Type} {r : α → α → Prop} {ys1 ys2 xs : List α}
    (hp : ys1.Perm ys2) (h : MSetLt r ys2 xs) : MSetLt r ys1 xs := by
  induction h with
  | single h1 => exact MSetLt.single (oneStepLt_perm_left hp h1)
  | trans _ h2 ih => exact MSetLt.trans ih h2

theorem msetLt_perm_right {α : Type} {r : α → α → Prop} {ys xs1 xs2 : List α}
    (hp : xs1.Perm xs2) (h : MSetLt r ys xs1) : MSetLt r ys xs2 := by
  cases h with
  | single h1 => exact MSetLt.single (oneStepLt_perm_right hp h1)
  | trans h1 h2 => exact MSetLt.trans h1 (oneStepLt_perm_right hp h2)

theorem msetLt_wf {α : Type} {r : α → α → Prop} (wf : WellFounded r) :
    WellFounded (MSetLt r) := by
  have hOne := oneStepLt_wf wf
  have aux : ∀ xs, Acc (OneStepLt r) xs → ∀ ys, MSetLt r ys xs → Acc (MSetLt r) ys := by
    intro xs hAcc
    induction hAcc with
    | intro xs _ ih =>
      intro ys hLt
      cases hLt with
      | single h1 => exact Acc.intro ys (ih ys h1)
      | trans h1 h2 => exact ih _ h2 ys h1
  refine ⟨fun xs => Acc.intro xs (aux xs (hOne.apply xs))⟩

theorem msetLt_sublist_or_eq {α : Type} (r : α → α → Prop) {ys xs : List α}
    (hSub : ys.Sublist xs) : ys = xs ∨ MSetLt r ys xs := by
  induction hSub with
  | slnil => exact Or.inl rfl
  | cons a _ ih =>
    rename_i l1 l2 hS
    have hDrop : OneStepLt r l2 (a :: l2) :=
      ⟨a, [], l2, List.Perm.refl _, List.Perm.refl _, fun _ h => by cases h⟩
    rcases ih with rfl | hLt
    · exact Or.inr (MSetLt.single hDrop)
    · exact Or.inr (msetLt_trans hLt (MSetLt.single hDrop))
  | cons_cons a _ ih =>
    rename_i l1 l2 hS
    rcases ih with rfl | hLt
    · exact Or.inl rfl
    · right
      have hCons : ∀ {u v : List α}, MSetLt r u v → MSetLt r (a :: u) (a :: v) := by
        intro u v h
        induction h with
        | single h1 =>
          obtain ⟨x, rep, rest, hp1, hp2, hrep⟩ := h1
          exact MSetLt.single ⟨x, rep, a :: rest,
            (List.Perm.cons a hp1).trans (List.Perm.swap x a rest),
            (List.Perm.cons a hp2).trans (List.perm_middle (l₁ := rep) (l₂ := rest) (a := a)).symm, hrep⟩
        | trans _ h2 ihc =>
          obtain ⟨x, rep, rest, hp1, hp2, hrep⟩ := h2
          exact MSetLt.trans ihc ⟨x, rep, a :: rest,
            (List.Perm.cons a hp1).trans (List.Perm.swap x a rest),
            (List.Perm.cons a hp2).trans (List.perm_middle (l₁ := rep) (l₂ := rest) (a := a)).symm, hrep⟩
      exact hCons hLt

theorem msetLt_append_left {α : Type} {r : α → α → Prop} (zs : List α) {ys xs : List α}
    (h : MSetLt r ys xs) : MSetLt r (zs ++ ys) (zs ++ xs) := by
  induction h with
  | single h1 =>
    obtain ⟨a, rep, rest, hp1, hp2, hrep⟩ := h1
    exact MSetLt.single ⟨a, rep, zs ++ rest,
      (List.Perm.append_left zs hp1).trans (List.perm_middle (l₁ := zs) (l₂ := rest) (a := a)),
      (List.Perm.append_left zs hp2).trans (by
        have hSwap : (zs ++ (rep ++ rest)).Perm ((rep ++ zs) ++ rest) := by
          simpa only [List.append_assoc] using List.Perm.append_right rest (List.perm_append_comm (l₁ := zs) (l₂ := rep))
        simpa only [List.append_assoc] using hSwap),
      hrep⟩
  | trans _ h2 ih =>
    obtain ⟨a, rep, rest, hp1, hp2, hrep⟩ := h2
    exact MSetLt.trans ih ⟨a, rep, zs ++ rest,
      (List.Perm.append_left zs hp1).trans (List.perm_middle (l₁ := zs) (l₂ := rest) (a := a)),
      (List.Perm.append_left zs hp2).trans (by
        have hSwap : (zs ++ (rep ++ rest)).Perm ((rep ++ zs) ++ rest) := by
          simpa only [List.append_assoc] using List.Perm.append_right rest (List.perm_append_comm (l₁ := zs) (l₂ := rep))
        simpa only [List.append_assoc] using hSwap),
      hrep⟩

theorem msetLt_of_perm_sublist_replace {α : Type} {r : α → α → Prop}
    {xs ys rep rest keep : List α} {a : α}
    (hXs : xs.Perm (a :: rest)) (hSub : keep.Sublist rest)
    (hYs : ys.Perm (rep ++ keep)) (hRep : ∀ b ∈ rep, r b a) :
    MSetLt r ys xs := by
  have h1 : MSetLt r (rep ++ rest) xs :=
    MSetLt.single ⟨a, rep, rest, hXs, List.Perm.refl _, hRep⟩
  rcases msetLt_sublist_or_eq r hSub with rfl | hDrop
  · exact msetLt_perm_left hYs h1
  · exact msetLt_perm_left hYs (msetLt_trans (msetLt_append_left rep hDrop) h1)

theorem msetLt_of_drop {α : Type} {r : α → α → Prop} {xs ys rest : List α} {a : α}
    (hXs : xs.Perm (a :: rest)) (hYs : ys.Perm rest) : MSetLt r ys xs :=
  MSetLt.single ⟨a, [], rest, hXs, hYs, fun _ h => by cases h⟩

structure CtxBound (q : QueueData) : Prop where
  keys : ∀ e ∈ q.contexts, e.1 < q.nextId
  items : ∀ it ∈ q.allItems, it.context < q.nextId

theorem CtxBound.of_structSame {a b : QueueData} (cb : CtxBound a) (s : StructSame a b) : CtxBound b := by
  refine ⟨fun e he => ?_, fun it hit => ?_⟩
  · rw [s.contexts] at he; rw [s.nextId]; exact cb.keys e he
  · have hAI : b.allItems = a.allItems := by simp [QueueData.allItems, s.queues]
    rw [hAI] at hit; rw [s.nextId]; exact cb.items it hit

theorem get_contexts_lt_put (ctxs : List (Nat × Context)) (nid id : Nat) (ctx : Context)
    (hKeys : ∀ e ∈ ctxs, e.1 < nid) (hlt : id < nid) :
    get (put ctxs nid ctx) id = get ctxs id :=
  get_put_ne ctxs nid id ctx (Nat.ne_of_gt hlt)

theorem contextAt_freshContext_lt (q : QueueData) (cb : CtxBound q) (ctx : Context)
    (id : Nat) (hlt : id < q.nextId) :
    contextAt (freshContext q ctx).1 id = contextAt q id := by
  unfold contextAt freshContext
  dsimp only
  rw [get_put_ne q.contexts q.nextId id ctx (Nat.ne_of_gt hlt)]

theorem put_mem_or [BEq α] [LawfulBEq α] (xs : List (α × β)) (k : α) (v : β) (e : α × β)
    (he : e ∈ put xs k v) : e = (k, v) ∨ e ∈ xs := by
  induction xs with
  | nil => simp [put] at he; exact Or.inl he
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : a = k
    · subst h
      simp only [put, beq_self_eq_true, ↓reduceIte, List.mem_cons] at he
      rcases he with rfl | hm
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hm)
    · have hB : (a == k) = false := by simp [h]
      simp only [put, hB, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at he
      rcases he with rfl | hm
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hm with rfl | hOld
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ hOld)

theorem freshContext_ctxBound (q : QueueData) (cb : CtxBound q) (ctx : Context) :
    CtxBound (freshContext q ctx).1 := by
  refine ⟨fun e he => ?_, fun it hit => ?_⟩
  · rcases put_mem_or q.contexts q.nextId ctx e he with rfl | hOld
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (cb.keys e hOld)
  · exact Nat.lt_succ_of_lt (cb.items it hit)

theorem writeCurrent_ctxBound (q : QueueData) (cb : CtxBound q) (id : Nat) (cur : Option Find.FindState)
    (saved : Option Sessions.SavedTarget := none) (hlt : id < q.nextId) : CtxBound (writeCurrent q id cur saved) := by
  cases cur with
  | none => exact cb
  | some c =>
    refine ⟨fun e he => ?_, fun it hit => cb.items it hit⟩
    rcases put_mem_or q.contexts id _ e he with rfl | hOld
    · exact hlt
    · exact cb.keys e hOld

def cmdNameStr (cmd : Command) : String :=
  String.fromUTF8! ⟨cmd.name.toArray⟩

mutual
def valBlockDepth : Parse.Value → Nat
  | .text _ => 0
  | .block cmds => 1 + cmdListBlockDepth cmds

def cmdBlockDepthParse : Parse.Cmd → Nat
  | .mk _ _ _ _ args => valListBlockDepth args

def cmdListBlockDepth : List Parse.Cmd → Nat
  | [] => 0
  | c :: cs => max (cmdBlockDepthParse c) (cmdListBlockDepth cs)

def valListBlockDepth : List Parse.Value → Nat
  | [] => 0
  | v :: vs => max (valBlockDepth v) (valListBlockDepth vs)
end

def cmdBlockDepth (cmd : Command) : Nat :=
  valListBlockDepth cmd.args

theorem valBlockDepth_le_valList {v : Parse.Value} {vs : List Parse.Value} (h : v ∈ vs) :
    valBlockDepth v ≤ valListBlockDepth vs := by
  induction vs with
  | nil => cases h
  | cons x xs ih =>
    simp only [valListBlockDepth]
    rcases List.mem_cons.mp h with rfl | hIn
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hIn) (Nat.le_max_right _ _)

theorem cmdBlockDepthParse_le_list {c : Parse.Cmd} {cs : List Parse.Cmd} (h : c ∈ cs) :
    cmdBlockDepthParse c ≤ cmdListBlockDepth cs := by
  induction cs with
  | nil => cases h
  | cons x xs ih =>
    simp only [cmdListBlockDepth]
    rcases List.mem_cons.mp h with rfl | hIn
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hIn) (Nat.le_max_right _ _)

theorem cmdBlockDepth_commandOf_lt (file : Option Bytes) (verbose : Bool)
    {cmds : List Parse.Cmd} {c : Parse.Cmd} (h : c ∈ cmds) :
    cmdBlockDepth (commandOf file verbose c) < valBlockDepth (.block cmds) := by
  cases c with
  | mk idx line grp fl args =>
    change valListBlockDepth args < 1 + cmdListBlockDepth cmds
    have hLe := cmdBlockDepthParse_le_list h
    change valListBlockDepth args ≤ cmdListBlockDepth cmds at hLe
    omega

mutual
def ValCmdsOk (P : Command → Prop) (file : Option Bytes) (verbose : Bool) : Parse.Value → Prop
  | .text _ => True
  | .block cmds => CmdListOk P file verbose cmds

def CmdOkParse (P : Command → Prop) (file : Option Bytes) (verbose : Bool) : Parse.Cmd → Prop
  | c@(.mk _ _ _ _ args) => P (commandOf file verbose c) ∧ ValListOk P file verbose args

def CmdListOk (P : Command → Prop) (file : Option Bytes) (verbose : Bool) : List Parse.Cmd → Prop
  | [] => True
  | c :: cs => CmdOkParse P file verbose c ∧ CmdListOk P file verbose cs

def ValListOk (P : Command → Prop) (file : Option Bytes) (verbose : Bool) : List Parse.Value → Prop
  | [] => True
  | v :: vs => ValCmdsOk P file verbose v ∧ ValListOk P file verbose vs
end

theorem valListOk_mem {P : Command → Prop} {file : Option Bytes} {verbose : Bool}
    {vs : List Parse.Value} (h : ValListOk P file verbose vs) {v : Parse.Value} (hv : v ∈ vs) :
    ValCmdsOk P file verbose v := by
  induction vs with
  | nil => cases hv
  | cons x xs ih =>
    rcases List.mem_cons.mp hv with rfl | hIn
    · exact h.1
    · exact ih h.2 hIn

theorem cmdListOk_mem {P : Command → Prop} {file : Option Bytes} {verbose : Bool}
    {cs : List Parse.Cmd} (h : CmdListOk P file verbose cs) {c : Parse.Cmd} (hc : c ∈ cs) :
    P (commandOf file verbose c) ∧ ValListOk P file verbose (commandOf file verbose c).args := by
  induction cs with
  | nil => cases hc
  | cons x xs ih =>
    rcases List.mem_cons.mp hc with rfl | hIn
    · cases c with
      | mk idx line grp fl args => exact h.1
    · exact ih h.2 hIn

def BlockSafe (literalCaller : Bool) (cmd : Command) : Prop :=
  (cmdNameStr cmd = "if-shell" →
    cmd.has 'b' = false ∧
    ∃ cond yes rest, cmd.args = cond :: yes :: rest ∧
      (∃ cmds, yes = .block cmds) ∧
      (∀ no, rest.head? = some no → ∃ cmds, no = .block cmds)) ∧
  (cmdNameStr cmd = "run-shell" →
    (∀ delay, cmd.flag 'd' = some delay → delayCheck delay ≠ none) ∧
    (cmd.has 'C' = true → cmd.has 'b' = false ∧ ∃ cmds, cmd.args.head? = some (.block cmds))) ∧
  ((cmdNameStr cmd = "confirm-before" ∨ cmdNameStr cmd = "command-prompt") →
    literalCaller = true)

def CmdInGraphFlat (p : Params) (hooks : List Bytes) (calls : Bytes → Bytes → Prop)
    (c : Context) (cmd : Command) : Prop :=
  BlockSafe p.literalCaller cmd ∧
  (∀ (st : State) (q : QueueData) (prep : Prepared) (evName : Bytes),
    cmdNameStr cmd = "set-hook" →
    cmd.has 'E' = false → cmd.has 'B' = false → cmd.has 'R' = true →
    prep.command = cmd →
    expand p st q prep (valueText (cmd.args.headD (.text []))) = .ok evName →
    (hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st prep.target)) evName).isSome = true →
    evName ∈ hooks ∧ ∀ a, get c.formats (bytes "hook") = some a → a ∈ hooks → calls a evName)

def CmdInGraph (p : Params) (hooks : List Bytes) (calls : Bytes → Bytes → Prop)
    (c : Context) (cmd : Command) : Prop :=
  CmdInGraphFlat p hooks calls c cmd ∧
  ValListOk (CmdInGraphFlat p hooks calls c) cmd.file false cmd.args

def BuiltinEventName (name : Bytes) : Prop :=
  Options.isUser name = true ∨
    (∃ e : Events.Event, (match e with | .afterCommand .. | .commandError .. => False | _ => True) ∧
      name = Events.eventName e) ∨
    name = bytes "client-attached" ∨ name = bytes "client-closed"

def PendingHooksOk (StateOk : State → Prop) (q : QueueData) : Prop :=
  ∀ ev ∈ q.pendingHooks.getD [], BuiltinEventName ev.name ∧ ∀ s, ev.snapshot = some s → StateOk s

def HookBodiesOk (StateOk : State → Prop) (p : Params) (hooks : List Bytes)
    (calls : Bytes → Bytes → Prop) : Prop :=
  ∀ st, StateOk st →
    ∀ target name owner entry,
      hookOption st target name = some (owner, entry) →
      ∀ idx text,
        ((.index idx, .command text) ∈ Options.options_array_items entry ∨
          (idx, text) ∈ hookEntryValues entry) →
        ∀ cmds,
          (p.hookCommands st owner name idx text = some cmds ∨
            ∃ (inv : Invocation) (t : Find.FindState) (fl : Parse.ParseFlags) (d d' : QueueData) (v : List Bytes),
              fl.oneGroup = true ∧
              parseInto p { p.parseContext st inv t with flags := fl } d false text = (d', .ok cmds, v)) →
          ∀ ctx c, get ctx.formats (bytes "hook") = some name → c ∈ cmds → CmdInGraph p hooks calls ctx c

def SourceBodiesOk (StateOk : State → Prop) (p : Params) (hooks : List Bytes)
    (calls : Bytes → Bytes → Prop) (tree : SourceTree) : Prop :=
  ∀ text, ((∃ path, (path, .ok text) ∈ tree.files) ∨ p.file (bytes "-") = some text) →
    ∀ st, StateOk st →
      ∀ pctx d d' verbose cmds v,
        (∃ inv target, pctx.aliases = (p.parseContext st inv target).aliases) →
        pctx.flags.oneGroup = false →
        parseInto p pctx d verbose text = (d', .ok cmds, v) →
        ∀ ctx c, get ctx.formats (bytes "hook") = none → c ∈ cmds → CmdInGraph p hooks calls ctx c

def HooksWellTyped (StateOk : State → Prop) (p : Params) (hooks : List Bytes) : Prop :=
  ∀ st, StateOk st →
    ∀ (target : Find.FindState) (name : Bytes) (owner : Options.Node) (entry : Options.Entry),
      hookOption st target name = some (owner, entry) →
      (∀ pair ∈ Options.options_array_items entry,
        ∃ idx text, pair = (.index idx, .command text) ∧
          ((p.hookCommands st owner name idx text).isSome = true ∨
            ∀ (inv : Invocation) (t : Find.FindState) (d : QueueData),
              (parseInto p { p.parseContext st inv t with
                flags := { oneGroup := true, noAlias := true, parseOnly := true } } d false text).2.1.isOk = true)) ∧
      ((name ∈ hooks ∨ BuiltinEventName name) →
        ∀ pair ∈ hookEntryValues entry,
          Options.isUser name = true ∨
            (p.hookCommands st owner name pair.1 pair.2).isSome = true ∨
            ∀ (inv : Invocation) (t : Find.FindState) (d : QueueData),
              (parseInto p { p.parseContext st inv t with
                flags := { oneGroup := true, noAlias := true, parseOnly := true } } d false pair.2).2.1.isOk = true)

structure TermInputs (StateOk : State → Prop) (p : Params) (tree : SourceTree) (hooks : List Bytes)
    (calls : Bytes → Bytes → Prop) : Prop where
  acyclic : NoHookCycle hooks calls
  sourceTreeEq : p.sourceTree = some tree
  treeGlobTotal : tree.classify.isSome = true ∨
    (tree.directories.all (·.all (· < 128)) && tree.files.all (fun f => f.1.all (· < 128))) = true
  stdinAvailable : (get tree.files (bytes "-")).isSome = true ∨ (p.file (bytes "-")).isSome = true
  safe : QueueSafe p
  delegateTotal : ∀ st, StateOk st → ∀ q prep inv,
    PendingHooksOk StateOk q →
    ∃ step data,
      delegated p st q prep inv = some (step, data) ∧
      (step.status = .ok ∨ step.status = .error) ∧
      step.state.clients.length ≤ st.clients.length ∧
      data.capture = q.capture ∧
      StateOk step.state ∧
      PendingHooksOk StateOk data ∧ splitWaitPane st prep step = none
  lifecycleStateOk : p.literalCaller = true → ∀ st, StateOk st → ∀ q prep inv step data,
    PendingHooksOk StateOk q → delegated p st q prep inv = some (step, data) →
    data.pendingHooks = none →
    ∀ inv0, ∀ cmd ∈ prep.command.parsed.toList,
      ∀ occ ∈ (Events.lifecycleEvents p.given st inv0 cmd step).getD [], StateOk occ.1
  chooseJobTotal : ∀ ids, ids ≠ [] → ∃ id ∈ ids, p.chooseJob ids = some id
  resolveTotal : ∀ st, StateOk st → ∀ ctx text kind flags,
    Find.resolve p.given.find (toFind p.given st) ctx text kind flags ≠ .fatal
  expandTotal : ∀ st q inv target locals text,
    (p.expand p.given st q inv target locals text).isSome = true
  cwdTotal : ∀ st client, (p.cwd st client).isSome = true
  shellTotal : ∀ cmd, (p.shellSignal cmd).isSome ≠ (p.shell cmd).isSome
  eventFilterTotal : ∀ f, p.eventFilter = some f →
    ∀ st q c locals tmpl, (f st q c locals tmpl).isSome = true
  hooksWellTyped : HooksWellTyped StateOk p hooks
  hookBodies : HookBodiesOk StateOk p hooks calls
  sourceBodies : SourceBodiesOk StateOk p hooks calls tree
  waitNoAfterHook : ∀ name,
    String.fromUTF8! ⟨name.toArray⟩ ∈ ["if-shell", "run-shell", "source-file", "wait-for"] →
    (p.metadata name).afterHook = false

def NoClientlessParseError (q : QueueData) : Prop :=
  ∀ it ∈ q.allItems, ∀ msg, it.body = .callback (.parseError msg false) →
    q.capture = true ∨ it.client.isSome = true

def JobOk (p : Params) (hooks : List Bytes) (calls : Bytes → Bytes → Prop)
    (q : QueueData) (j : Job) : Prop :=
  (∀ v, j.work = .commands (some v) →
    j.background = false ∧
    (∃ cmds, v = .block cmds) ∧
    ValCmdsOk (CmdInGraphFlat p hooks calls (contextAt q j.prepared.parent.context))
      j.prepared.command.file false v) ∧
  (∀ batch, j.work = .source batch →
    j.background = false ∧
    ∀ it ∈ q.allItems, it.id = batch.tail →
      (contextAt q it.context).noHooks = (contextAt q j.prepared.parent.context).noHooks ∧
      (contextAt q it.context).globalHook = (contextAt q j.prepared.parent.context).globalHook)

inductive ElemKey where
  | cont
  | callback
  | shellJob
  | active (globalTier remDepth subtier hookRank blockDepth kind : Nat)

def elemTuple : ElemKey → Tuple 7
  | .cont => (0, (0, (0, (0, (0, (0, (0, ())))))))
  | .callback => (1, (0, (0, (0, (0, (0, (0, ())))))))
  | .shellJob => (2, (0, (0, (0, (0, (0, (0, ())))))))
  | .active g d s h b k => (3, (g, (d, (s, (h, (b, (k, ())))))))

def ElemLt (a b : ElemKey) : Prop :=
  TupleLt 7 (elemTuple a) (elemTuple b)

theorem elemLt_wf : WellFounded ElemLt :=
  InvImage.wf elemTuple (tupleLt_wf 7)

def isSourceCompleteCb (it : Item) : Bool :=
  match it.body with
  | .callback (.sourceComplete _) => true
  | _ => false

def sourceCbsBehind (suf : List Item) : Nat :=
  suf.countP isSourceCompleteCb

def sourceJobsCovering (jobs : List Job) (ids : List Nat) : Nat :=
  jobs.countP (fun j => match j.work with | .source batch => ids.contains batch.tail | _ => false)

def itemDepth (jobs : List Job) (x : Item) (suf : List Item) : Nat :=
  sourceCbsBehind suf + sourceJobsCovering jobs ((x :: suf).map Item.id)

def suffixAfterItem (qs : List (Option Nat × List Item)) (targetId : Nat) : List Item :=
  match qs.find? (fun e => e.2.any (·.id == targetId)) with
  | none => []
  | some (_, list) => (list.dropWhile (·.id != targetId)).drop 1

def sourceJobDepth (q : QueueData) (batch : SourceBatch) : Nat :=
  sourceCbsBehind (suffixAfterItem q.queues batch.tail)

def globalTierOf (c : Context) : Nat :=
  if c.noHooks && c.globalHook then 0 else 1

def jobElem (M : Nat) (ctxRank : Context → Nat) (q : QueueData) (j : Job) : ElemKey :=
  match j.work with
  | .shell _ _ => .shellJob
  | .commands none => .shellJob
  | .commands (some v) =>
    if j.background then .shellJob
    else
      let ctx := contextAt q j.prepared.parent.context
      let d := sourceCbsBehind (suffixAfterItem q.queues j.prepared.parent.id)
      .active (globalTierOf ctx) (M - d) 1 (ctxRank ctx) (valBlockDepth v) 0
  | .source batch =>
    let ctx := contextAt q j.prepared.parent.context
    let d := sourceJobDepth q batch
    .active (globalTierOf ctx) (M - d) 0 batch.files.length 0 0

def queueListElems (M : Nat) (ctxRank : Context → Nat) (q : QueueData) : List Item → List ElemKey
  | [] => []
  | x :: suf =>
    let rest := queueListElems M ctxRank q suf
    match x.phase with
    | .waiting => rest
    | .continued => .cont :: rest
    | .fresh =>
      match x.body with
      | .callback _ => .callback :: rest
      | .command cmd =>
        let ctx := contextAt q x.context
        let d := itemDepth q.jobs x suf
        .active (globalTierOf ctx) (M - d) 1 (ctxRank ctx) (cmdBlockDepth cmd) 1 :: rest

def queueElems (M : Nat) (ctxRank : Context → Nat) (q : QueueData) : List ElemKey :=
  q.queues.flatMap (fun e => queueListElems M ctxRank q e.2) ++
    q.jobs.map (jobElem M ctxRank q)

def ScanInv (q : QState) (scan : Scan) : Prop :=
  scan.progressed = false →
    ∃ pre, (startScan q.state).keys = pre ++ scan.keys ∧
      ∀ k ∈ pre, (items q.queue k).head?.all (·.phase == .waiting) = true

theorem advance_error_ne_exhausted (p : Params) (q : QState) (act : Action) (scan : Scan)
    (r : Result) (h : advance p q act scan = .error r) : r ≠ .exhausted := by
  cases act with
  | stop =>
    simp only [advance, Except.error.injEq] at h
    subst h
    unfold stopped
    split <;> simp
  | outside _ =>
    simp only [advance, Except.error.injEq] at h
    subst h; simp
  | rescan => simp [advance] at h
  | complete job =>
    simp only [advance] at h
    cases hC : completeJob p q.state q.queue job with
    | ok _ => simp [hC] at h
    | error _ => simp only [hC, Except.error.injEq] at h; subst h; simp
  | fire key item rest =>
    simp only [advance] at h
    cases hF : fireItem p q.state q.queue key item with
    | ok _ => simp [hF] at h
    | error _ => simp only [hF, Except.error.injEq] at h; subst h; simp

def DrainPairLt (a b : List ElemKey × Nat) : Prop :=
  MSetLt ElemLt a.1 b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem drainPairLt_wf : WellFounded DrainPairLt := by
  have hM := msetLt_wf elemLt_wf
  refine ⟨fun ⟨xs, n⟩ => ?_⟩
  induction xs using hM.induction generalizing n with
  | h xs ihx =>
    induction n using Nat.lt_wfRel.wf.induction with
    | h n ihn =>
      apply Acc.intro
      intro ⟨ys, m⟩ hlt
      rcases hlt with h1 | ⟨rfl, h2⟩
      · exact ihx ys h1 m
      · exact ihn m h2

def StartupBudgetLt {α : Type} (rest : α → α → Prop) : (Nat × Nat × α) → (Nat × Nat × α) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) rest)

theorem startupBudgetLt_wf {α : Type} {rest : α → α → Prop} (wf : WellFounded rest) :
    WellFounded (StartupBudgetLt rest) :=
  (Prod.lex (inferInstance : WellFoundedRelation Nat)
    (Prod.lex (inferInstance : WellFoundedRelation Nat) ⟨rest, wf⟩)).wf

theorem drain_terminates_of_rank {Rank : Type} {lt : Rank → Rank → Prop} (wf : WellFounded lt)
    (p : Params) (measure : QState → Scan → Rank) (Inv : QState → Scan → Prop) (Post : QState → Prop)
    (hNoOutside : ∀ s sc, Inv s sc → ∀ reason, advance p s (action p s.queue sc) sc ≠ .error (.outside reason))
    (hStop : ∀ s sc, Inv s sc → action p s.queue sc = .stop →
      Post s ∧ s.queue.jobs = [] ∧
      ∀ k ∈ (startScan s.state).keys, (items s.queue k).head?.all (·.phase == .waiting) = true)
    (hStep : ∀ s sc next sc', Inv s sc →
      advance p s (action p s.queue sc) sc = .ok (next, sc') →
      Inv next sc' ∧
      lt (measure next sc') (measure s sc))
    (q : QState) (scan : Scan) (hInv : Inv q scan) :
    ∃ f final,
      (drain p f q scan = .done final ∨ drain p f q scan = .blocked final) ∧
      Post final ∧
      final.queue.jobs = [] ∧
      (∀ k ∈ (startScan final.state).keys,
        (items final.queue k).head?.all (·.phase == .waiting) = true) ∧
      (drain p f q scan = .done final → ∀ e ∈ final.queue.queues, e.2 = []) ∧
      (drain p f q scan = .blocked final → ∃ e ∈ final.queue.queues, e.2 ≠ []) := by
  have hAux : ∀ (pair : Rank), ∀ s sc,
      measure s sc = pair → Inv s sc →
      ∃ f final,
        (drain p f s sc = .done final ∨ drain p f s sc = .blocked final) ∧
        Post final ∧
        final.queue.jobs = [] ∧
        (∀ k ∈ (startScan final.state).keys,
          (items final.queue k).head?.all (·.phase == .waiting) = true) ∧
        (drain p f s sc = .done final → ∀ e ∈ final.queue.queues, e.2 = []) ∧
        (drain p f s sc = .blocked final → ∃ e ∈ final.queue.queues, e.2 ≠ []) := by
    intro pair
    induction pair using wf.induction with
    | h pair ih =>
      intro s sc hPair hI
      cases hAdv : advance p s (action p s.queue sc) sc with
      | error r =>
        have hNotEx := advance_error_ne_exhausted p s _ sc r hAdv
        have hActStop : action p s.queue sc = .stop ∧ r = stopped s := by
          cases hAct : action p s.queue sc with
          | stop =>
            rw [hAct] at hAdv
            simp only [advance, Except.error.injEq] at hAdv
            exact ⟨rfl, hAdv.symm⟩
          | outside reason =>
            rw [hAct] at hAdv
            simp only [advance, Except.error.injEq] at hAdv
            subst hAdv
            exact (hNoOutside s sc hI reason (by rw [hAct]; rfl)).elim
          | rescan => rw [hAct] at hAdv; simp [advance] at hAdv
          | complete job =>
            rw [hAct] at hAdv
            unfold advance at hAdv
            cases hC : completeJob p s.state s.queue job with
            | ok _ => simp [hC] at hAdv
            | error reason =>
              simp only [hC, Except.error.injEq] at hAdv
              subst hAdv
              exact (hNoOutside s sc hI reason (by rw [hAct]; simp [advance, hC])).elim
          | fire key item rest =>
            rw [hAct] at hAdv
            unfold advance at hAdv
            cases hF : fireItem p s.state s.queue key item with
            | ok _ => simp [hF] at hAdv
            | error reason =>
              simp only [hF, Except.error.injEq] at hAdv
              subst hAdv
              exact (hNoOutside s sc hI reason (by rw [hAct]; simp [advance, hF])).elim
        obtain ⟨hPost, hJobs, hIdle⟩ := hStop s sc hI hActStop.1
        refine ⟨1, s, ?_, hPost, hJobs, hIdle, ?_, ?_⟩
        · simp only [drain, hAdv, hActStop.2, stopped]
          split
          · exact Or.inr rfl
          · exact Or.inl rfl
        · intro hDone
          simp only [drain, hAdv, hActStop.2, stopped] at hDone
          split at hDone
          · cases hDone
          · rename_i hAnyF
            intro e hE
            by_cases hEmpty : e.2 = []
            · exact hEmpty
            · exfalso
              have hNe : (!e.2.isEmpty) = true := by cases hL : e.2 <;> simp_all
              exact hAnyF (List.any_eq_true.mpr ⟨e, hE, hNe⟩)
        · intro hBlk
          simp only [drain, hAdv, hActStop.2, stopped] at hBlk
          split at hBlk
          · rename_i hAnyT
            obtain ⟨e, hE, hNe⟩ := List.any_eq_true.mp hAnyT
            exact ⟨e, hE, by cases hL : e.2 <;> simp_all⟩
          · cases hBlk
      | ok res =>
        obtain ⟨next, sc'⟩ := res
        obtain ⟨hI', hLt⟩ := hStep s sc next sc' hI hAdv
        rw [hPair] at hLt
        obtain ⟨f', final, hRes, hPost, hJobs, hIdle, hDone, hBlk⟩ :=
          ih _ hLt next sc' rfl hI'
        refine ⟨f' + 1, final, ?_, hPost, hJobs, hIdle, ?_, ?_⟩
        · simpa only [drain, hAdv] using hRes
        · intro hD; simp only [drain, hAdv] at hD; exact hDone hD
        · intro hB; simp only [drain, hAdv] at hB; exact hBlk hB
  exact hAux _ q scan rfl hInv

theorem drain_terminates_of_mset (p : Params) (M : Nat) (ctxRank : Context → Nat)
    (Inv : QState → Scan → Prop)
    (hNoOutside : ∀ s sc, Inv s sc → ∀ reason, advance p s (action p s.queue sc) sc ≠ .error (.outside reason))
    (hStop : ∀ s sc, Inv s sc → action p s.queue sc = .stop →
      s.queue.WellFormed ∧ s.queue.cfgFinished = true ∧ s.queue.jobs = [] ∧
      ∀ k ∈ (startScan s.state).keys, (items s.queue k).head?.all (·.phase == .waiting) = true)
    (hStep : ∀ s sc next sc', Inv s sc →
      advance p s (action p s.queue sc) sc = .ok (next, sc') →
      Inv next sc' ∧
      DrainPairLt (queueElems M ctxRank next.queue, if sc'.progressed then 1 else 0)
        (queueElems M ctxRank s.queue, if sc.progressed then 1 else 0))
    (q : QState) (scan : Scan) (hInv : Inv q scan) :
    ∃ f final,
      (drain p f q scan = .done final ∨ drain p f q scan = .blocked final) ∧
      final.queue.WellFormed ∧
      final.queue.cfgFinished = true ∧
      final.queue.jobs = [] ∧
      (∀ k ∈ (startScan final.state).keys,
        (items final.queue k).head?.all (·.phase == .waiting) = true) ∧
      (drain p f q scan = .done final → ∀ e ∈ final.queue.queues, e.2 = []) ∧
      (drain p f q scan = .blocked final → ∃ e ∈ final.queue.queues, e.2 ≠ []) := by
  obtain ⟨fuel, final, result, ⟨wellFormed, phase⟩, rest⟩ :=
    drain_terminates_of_rank drainPairLt_wf p
      (fun s sc => (queueElems M ctxRank s.queue, if sc.progressed then 1 else 0))
      Inv (fun s => s.queue.WellFormed ∧ s.queue.cfgFinished = true)
      hNoOutside
      (fun s sc inv stop => by
        obtain ⟨valid, phase, rest⟩ := hStop s sc inv stop
        exact ⟨⟨valid, phase⟩, rest⟩)
      hStep q scan hInv
  exact ⟨fuel, final, result, wellFormed, phase, rest⟩

end Tmuxspec.Server.Queue
