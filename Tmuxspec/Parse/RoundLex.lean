import Tmuxspec.Parse.LexThm
import Tmuxspec.Parse.Trace
import Tmuxspec.Parse.GrammarThm
import Tmuxspec.Parse.Parser

namespace Tmuxspec.Parse

open Lex

private def rawByte (b : UInt8) : Bool :=
  32 ≤ b && b != 92 && b != 255

private def VisBounds (input output : Bytes) : Prop :=
  input.length ≤ output.length ∧ (output.length = input.length → input.all rawByte = true) ∧
    0 ∉ output

private theorem VisBounds.append {xs ys ps qs : Bytes}
    (left : VisBounds xs ps) (right : VisBounds ys qs) : VisBounds (xs ++ ys) (ps ++ qs) := by
  obtain ⟨hl, el, pl⟩ := left
  obtain ⟨hr, er, pr⟩ := right
  simp only [VisBounds, List.length_append, List.all_append, Bool.and_eq_true, List.mem_append,
    not_or]
  exact ⟨by omega, fun h => ⟨el (by omega), er (by omega)⟩, pl, pr⟩

private theorem VisBounds.literal {xs : Bytes} (h : xs.all rawByte = true) : VisBounds xs xs :=
  ⟨Nat.le_refl _, fun _ => h, fun mem => by
    have zero := List.all_eq_true.mp h 0 mem
    contradiction⟩

private theorem visByte_bounds (q : Quote) (b : UInt8) (next : Option UInt8) :
    VisBounds [b] (visByte q b next) := by
  by_cases dollar : (q == .double && b == Args.ascii '$' &&
      next.any (fun c => Args.isAlpha c || c == Args.ascii '_' || c == Args.ascii '{')) = true
  · have hb : b = Args.ascii '$' := by
      have matched := dollar
      simp only [Bool.and_eq_true, beq_iff_eq] at matched
      exact matched.1.2
    simpa only [visByte, ite_eq_left dollar] using
      (show VisBounds [b] [Args.ascii '\\', b] from ⟨by simp, fun h => by simp at h,
        by rw [hb]; decide +kernel⟩)
  · have same : visByte q b next = visByte q b none := by simp [visByte, dollar]
    rw [same]
    have bounds : ∀ i : Fin UInt8.size,
        VisBounds [UInt8.ofFin i] (visByte q (UInt8.ofFin i) none) := by
      unfold VisBounds
      cases q <;> decide +kernel
    exact bounds b.toFin

private theorem rawByte_high (b : UInt8) (lo : 128 ≤ b) (hi : b ≤ 244) : rawByte b = true :=
  (show ∀ i : Fin UInt8.size, 128 ≤ UInt8.ofFin i → UInt8.ofFin i ≤ 244 →
    rawByte (UInt8.ofFin i) = true from by decide +kernel) b.toFin lo hi

private theorem rawByte_continuation (b : UInt8)
    (h : (decide ((128 : UInt8) ≤ b) && decide (b ≤ 191)) = true) : rawByte b = true := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact rawByte_high b h.1 (UInt8.le_trans h.2 (by decide))

private theorem rawByte_two (a b : UInt8) (h : utf8Two a b = true) :
    [a, b].all rawByte = true := by
  simp only [utf8Two, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨lo, hi, hb⟩ := h
  simp [rawByte_high a (UInt8.le_trans (by decide) lo) (UInt8.le_trans hi (by decide)),
    rawByte_continuation b hb]

private theorem rawByte_three (a b c : UInt8) (h : utf8Three a b c = true) :
    [a, b, c].all rawByte = true := by
  simp only [utf8Three, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨lo, hi, hb, hc, _⟩ := h
  simp [rawByte_high a (UInt8.le_trans (by decide) lo) (UInt8.le_trans hi (by decide)),
    rawByte_continuation b hb, rawByte_continuation c hc]

private theorem rawByte_four (a b c d : UInt8) (h : utf8Four a b c d = true) :
    [a, b, c, d].all rawByte = true := by
  simp only [utf8Four, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨lo, hi, hb, hc, hd, _⟩ := h
  simp [rawByte_high a (UInt8.le_trans (by decide) lo) hi, rawByte_continuation b hb,
    rawByte_continuation c hc, rawByte_continuation d hd]

private theorem vis_bounds (q : Quote) (v : Bytes) : VisBounds v (vis q v) := by
  induction v using vis.induct q with
  | case1 => exact VisBounds.literal rfl
  | case2 a _ => exact visByte_bounds q a none
  | case3 a b tail h _ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_left h]
    exact (VisBounds.literal (rawByte_two a b h)).append ih
  | case4 a b h ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h]
    exact (visByte_bounds q a (some b)).append ih

  | case5 a b h₂ c tail h₃ _ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h₂, ite_eq_left h₃]
    exact (VisBounds.literal (rawByte_three a b c h₃)).append ih
  | case6 a b h₂ c h₃ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h₂, ite_eq_right h₃]
    exact (visByte_bounds q a (some b)).append ih
  | case7 a b h₂ c h₃ d tail h₄ _ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h₂, ite_eq_right h₃, ite_eq_left h₄]
    exact (VisBounds.literal (rawByte_four a b c d h₄)).append ih
  | case8 a b h₂ c h₃ d tail h₄ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄]
    exact (visByte_bounds q a (some b)).append ih

theorem escape_noNul (v : Bytes) : 0 ∉ escape v := by
  cases v with
  | nil => decide +kernel
  | cons b rest =>
    rw [escape]
    split
    · rename_i single
      have nonzero : b ≠ 0 := by
        intro zero
        subst b
        cases rest with
        | nil =>
          have impossible : (([] : Bytes).isEmpty && (0 : UInt8) != Args.ascii ' ' &&
              (quoteStyle [0] != .bare || (0 : UInt8) == Args.ascii '~')) = false := by
            decide +kernel
          rw [impossible] at single
          contradiction
        | cons => simp at single
      have slash : (0 : UInt8) ≠ Args.ascii '\\' := by decide
      simp [slash, Ne.symm nonzero]
    · have safe := (vis_bounds (quoteStyle (b :: rest)) (b :: rest)).2.2
      have tildeSafe : 0 ∉ (if (vis (quoteStyle (b :: rest)) (b :: rest)).head? ==
          some (Args.ascii '~') then Args.ascii '\\' :: vis (quoteStyle (b :: rest)) (b :: rest)
          else vis (quoteStyle (b :: rest)) (b :: rest)) := by
        split <;> simp [safe, Args.ascii]
      split
      · simp [safe, Args.ascii]
      · simpa [Args.ascii] using tildeSafe
      · exact tildeSafe

private def BareSpelling (v : Bytes) : Prop :=
  v ≠ [] ∧ quoteStyle v = .bare ∧ vis .bare v = v ∧ v.head? ≠ some 126

def Bare (v : Bytes) : Prop := BareSpelling v ∧ isAssignment v = false

instance (v : Bytes) : Decidable (Bare v) := by
  unfold Bare BareSpelling
  infer_instance

private theorem bareSpelling_iff (v : Bytes) : BareSpelling v ↔ escape v = v := by
  constructor
  · rintro ⟨ne, style, literal, tilde⟩
    cases v with
    | nil => contradiction
    | cons b tail =>
      have first : b ≠ Args.ascii '~' := by
        change b ≠ 126
        simpa using tilde
      simp [escape, style, literal, first]
  · intro same
    cases v with
    | nil => exact ((show escape [] ≠ [] from by decide +kernel) same).elim
    | cons b tail =>
      have bound := (vis_bounds (quoteStyle (b :: tail)) (b :: tail)).1
      simp only [List.length_cons] at bound
      rw [escape] at same
      split at same
      · rename_i short
        simp only [Bool.and_eq_true] at short
        have empty : tail = [] := by simpa using short.1.1
        have len := congrArg List.length same
        simp [empty] at len
      · cases style : quoteStyle (b :: tail) with
        | bare =>
          rw [style] at bound same
          change (if (vis .bare (b :: tail)).head? == some (Args.ascii '~') then
            Args.ascii '\\' :: vis .bare (b :: tail) else vis .bare (b :: tail)) = b :: tail at same
          split at same
          · have len := congrArg List.length same
            simp only [List.length_cons] at len
            omega
          · rename_i leading
            refine ⟨by simp, style, same, ?_⟩
            intro h
            apply leading
            rw [same, h]
            rfl
        | single =>
          rw [style] at bound same
          have len := congrArg List.length same
          simp only [List.length_cons, List.length_append] at len
          omega
        | double =>
          rw [style] at bound same
          have len := congrArg List.length same
          simp only [List.length_cons, List.length_append] at len
          split at len <;> (try simp only [List.length_cons] at len) <;> omega

theorem escape_bare {v : Bytes} (h : Bare v) : escape v = v :=
  (bareSpelling_iff v).mp h.1

private def BareByte (b : UInt8) : Prop :=
  rawByte b = true ∧ b ∉ bytes " #';${}%" ∧ b ≠ Args.ascii '"'

private theorem bare_byte {v : Bytes} (h : BareSpelling v) (b : UInt8) (member : b ∈ v) : BareByte b := by
  obtain ⟨_, style, literal, _⟩ := h
  have raw := (vis_bounds .bare v).2.1 (congrArg List.length literal)
  have ⟨noDouble, noSingle⟩ : v.any (bytes " #';${}%").contains = false ∧
      v.contains (Args.ascii '"') = false := by
    unfold quoteStyle at style
    split at style
    · contradiction
    · split at style
      · contradiction
      · simp_all
  exact ⟨List.all_eq_true.mp raw b member,
    fun hm => List.any_eq_false.mp noDouble b member (by simpa using hm),
    fun eq => by subst b; exact (by simpa using noSingle : Args.ascii '"' ∉ v) member⟩

private theorem bare_byte_guards {b : UInt8} (h : BareByte b) :
    wordEnd b = false ∧ b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 92 ∧ b ≠ 36 ∧ b ≠ 39 ∧ b ≠ 34 ∧ b ≠ 255 := by
  exact (show ∀ i : Fin UInt8.size, BareByte (UInt8.ofFin i) →
    let b := UInt8.ofFin i
    wordEnd b = false ∧ b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 92 ∧ b ≠ 36 ∧ b ≠ 39 ∧ b ≠ 34 ∧ b ≠ 255
    from by unfold BareByte; decide +kernel) b.toFin h

private theorem bare_dispatch_guards {b : UInt8} (h : BareByte b) :
    space b = false ∧ b ≠ 255 ∧ b ≠ 92 ∧ b ≠ 35 ∧ b ≠ 13 ∧
      b ≠ 10 ∧ b ≠ 59 ∧ b ≠ 123 ∧ b ≠ 125 ∧ b ≠ 37 := by
  exact (show ∀ i : Fin UInt8.size, BareByte (UInt8.ofFin i) →
    let b := UInt8.ofFin i
    space b = false ∧ b ≠ 255 ∧ b ≠ 92 ∧ b ≠ 35 ∧ b ≠ 13 ∧
      b ≠ 10 ∧ b ≠ 59 ∧ b ≠ 123 ∧ b ≠ 125 ∧ b ≠ 37
    from by unfold BareByte; decide +kernel) b.toFin h

private theorem bare_noNul {v : Bytes} (h : BareSpelling v) : 0 ∉ v :=
  fun m => (show ¬ BareByte 0 from by unfold BareByte; decide) (bare_byte h 0 m)

private theorem bare_noNewline {v : Bytes} (h : BareSpelling v) : 10 ∉ v :=
  fun m => (show ¬ BareByte 10 from by unfold BareByte; decide) (bare_byte h 10 m)

private theorem plain_print_guards (b : UInt8) (h : Plain b = true) :
    b ∉ bytes " #';${}%" ∧ b ≠ Args.ascii '"' ∧
    b ≠ Args.ascii '\\' ∧ b ≠ Args.ascii '~' ∧
    Args.ascii ' ' ≤ b ∧ b ≤ Args.ascii '~' := by
  have guards : ∀ i : Fin UInt8.size, Plain (UInt8.ofFin i) = true →
      let x := UInt8.ofFin i
      x ∉ bytes " #';${}%" ∧ x ≠ Args.ascii '"' ∧
      x ≠ Args.ascii '\\' ∧ x ≠ Args.ascii '~' ∧
      Args.ascii ' ' ≤ x ∧ x ≤ Args.ascii '~' := by
    decide +kernel
  exact guards b.toFin h

private theorem quoteStyle_plain (w : Bytes) (h : w.all Plain = true) :
    quoteStyle w = .bare := by
  have noDouble : w.any (bytes " #';${}%").contains = false := by
    rw [List.any_eq_false]
    intro b hb
    simp [(plain_print_guards b (List.all_eq_true.mp h b hb)).1]
  have noSingle : Args.ascii '"' ∉ w := by
    intro hb
    exact (plain_print_guards _ (List.all_eq_true.mp h _ hb)).2.1 rfl
  simp [quoteStyle, noDouble, noSingle]

private theorem vis_plain (w : Bytes) (h : w.all Plain = true) : vis .bare w = w := by
  induction w with
  | nil => rfl
  | cons b tail ih =>
    have ⟨hb, ht⟩ : Plain b = true ∧ tail.all Plain = true := by simpa using h
    obtain ⟨_, _, hslash, _, hlo, hhi⟩ := plain_print_guards b hb
    have bound : b.toNat ≤ 126 := UInt8.le_iff_toNat_le.mp hhi
    have hc2 : ¬ (194 : UInt8) ≤ b := by
      rw [UInt8.le_iff_toNat_le]
      change ¬194 ≤ b.toNat
      omega
    have he0 : ¬ (224 : UInt8) ≤ b := by
      rw [UInt8.le_iff_toNat_le]
      change ¬224 ≤ b.toNat
      omega
    have hf0 : ¬ (240 : UInt8) ≤ b := by
      rw [UInt8.le_iff_toNat_le]
      change ¬240 ≤ b.toNat
      omega
    have step : ∀ next, visByte .bare b next = [b] := by
      intro next
      simp [visByte, hslash, hlo, hhi]
    have rest := ih ht
    cases tail with
    | nil => rw [vis]; exact step none
    | cons c tail =>
      cases tail with
      | nil => rw [vis]; simp [utf8Two, hc2, step, rest]
      | cons d tail =>
        cases tail <;> rw [vis] <;> simp [utf8Two, utf8Three, utf8Four, hc2, he0, hf0, step, rest]

private theorem plain_unassigned (w : Bytes) (h : w.all Plain = true) :
    isAssignment w = false := by
  have notEq : 61 ∉ w := fun hm => (show Plain 61 ≠ true from by decide) (List.all_eq_true.mp h _ hm)
  cases w with
  | nil => rfl
  | cons b tail =>
    have hd : (tail.dropWhile (fun c => isVar c false)).head? ≠ some 61 := by
      intro head
      exact notEq (List.mem_cons_of_mem _ (List.IsSuffix.subset (List.dropWhile_suffix ..) (List.mem_of_head? head)))
    simp [isAssignment, hd]

theorem bare_of_plain (v : Bytes) (nonempty : v ≠ []) (plain : v.all Plain = true) : Bare v := by
  refine ⟨⟨nonempty, quoteStyle_plain v plain, vis_plain v plain, ?_⟩, plain_unassigned v plain⟩
  cases v with
  | nil => contradiction
  | cons b tail =>
    have hb := List.all_eq_true.mp plain b (by simp)
    change (b :: tail).head? ≠ some (Args.ascii '~')
    simpa using (plain_print_guards b hb).2.2.2.1

theorem escape_plain (v : Bytes) (nonempty : v ≠ []) (plain : v.all Plain = true) :
    escape v = v :=
  escape_bare (bare_of_plain v nonempty plain)

private def singletonForm : Bytes → Prop
  | [b] => b = 34 ∨ b = 35 ∨ b = 36 ∨ b = 37 ∨ b = 39 ∨ b = 59 ∨
      b = 123 ∨ b = 125 ∨ b = 126
  | _ => False

private instance (v : Bytes) : Decidable (singletonForm v) := by
  cases v with
  | nil => exact isFalse id
  | cons b tail =>
    cases tail with
    | nil => unfold singletonForm; infer_instance
    | cons => exact isFalse id

private def dollarTail : Bytes → Prop
  | [] => False
  | b :: _ => b ≠ 255 ∧ b ≠ 123 ∧ isVar b true = false

private instance (tail : Bytes) : Decidable (dollarTail tail) := by
  cases tail <;> unfold dollarTail <;> infer_instance

private def doubleLiteral (first : Bool) (b : UInt8) (tail : Bytes) : Prop :=
  b ≠ 10 ∧ b ≠ 255 ∧ (first = true → b ≠ 126) ∧ (b = 36 → dollarTail tail)

private instance (first : Bool) (b : UInt8) (tail : Bytes) :
    Decidable (doubleLiteral first b tail) := by
  unfold doubleLiteral
  infer_instance

private def doublePair (b : UInt8) : Option UInt8 :=
  match b with
  | 34 | 36 | 92 | 126 => some b
  | 97 => some 7
  | 98 => some 8
  | 101 => some 27
  | 102 => some 12
  | 115 => some 32
  | 118 => some 11
  | 114 => some 13
  | 116 => some 9
  | _ => none

private def octalValue (a b c : UInt8) : UInt8 :=
  UInt8.ofNat (8 * (8 * (a.toNat - 48) + (b.toNat - 48)) + (c.toNat - 48))

private def doubleBody : Bool → Bytes → Option Bytes
  | _, [] => none
  | first, b :: tail =>
    if b = 34 then
      if tail.isEmpty then some [] else none
    else if b = 92 then
      match tail with
      | [] => none
      | c :: rest =>
        if 48 ≤ c ∧ c ≤ 51 then
          match rest with
          | a :: b :: tail =>
            if (48 ≤ a ∧ a ≤ 55) ∧ (48 ≤ b ∧ b ≤ 55) then
              (doubleBody false tail).map (octalValue c a b :: ·)
            else none
          | _ => none
        else (doublePair c).bind fun d => (doubleBody false rest).map (d :: ·)
    else if doubleLiteral first b tail then (doubleBody false tail).map (b :: ·)
    else none

private def doubleForm : Bytes → Option Bytes
  | 34 :: body => doubleBody true body
  | _ => none

def Simple (v : Bytes) : Prop :=
  0 ∉ v ∧ 10 ∉ v ∧ isAssignment v = false ∧
    (Bare v ∨
      (39 ∉ v ∧ 255 ∉ v ∧ escape v = 39 :: (v ++ [39])) ∨
      singletonForm v ∨ doubleForm (escape v) = some v)

instance (v : Bytes) : Decidable (Simple v) := by
  unfold Simple
  infer_instance

theorem simple_of_bare {v : Bytes} (h : Bare v) : Simple v :=
  ⟨bare_noNul h.1, bare_noNewline h.1, h.2, Or.inl h⟩

theorem simple_plain (v : Bytes) (nonempty : v ≠ []) (plain : v.all Plain = true) :
    Simple v :=
  simple_of_bare (bare_of_plain v nonempty plain)

theorem simple_empty : Simple [] := by decide +kernel

theorem simple_single_unchanged (v : Bytes) (nul : 0 ∉ v) (nl : 10 ∉ v) (ff : 255 ∉ v)
    (assignment : isAssignment v = false) (printed : escape v = 39 :: (v ++ [39])) :
    Simple v := by
  refine ⟨nul, nl, assignment, Or.inr (Or.inl ⟨?_, ff, printed⟩)⟩
  intro inside
  cases v with
  | nil => contradiction
  | cons b tail =>
    have special : (b :: tail).any (bytes " #';${}%").contains = true :=
      List.any_eq_true.mpr ⟨39, inside, by decide +kernel⟩
    have style : quoteStyle (b :: tail) = .double := by simp [quoteStyle, special]
    rw [escape, style] at printed
    split at printed
    · have h : (92 : UInt8) = 39 := (List.cons.inj printed).1
      contradiction
    · have h : (34 : UInt8) = 39 := (List.cons.inj printed).1
      contradiction

def roundState (input : Bytes) (n : Nat) (past : Bytes) : LexState :=
  { LexState.start input n with past }

private theorem lex_classified (ctx : Ctx) (env : Env) (b : UInt8) (tail rest past consumed v : Bytes)
    (n : Nat) (ready : space b = false ∧ b ≠ 255 ∧ b ≠ 92 ∧ b ≠ 35 ∧ b ≠ 13 ∧
      b ≠ 10 ∧ b ≠ 59 ∧ b ≠ 123 ∧ b ≠ 125 ∧ b ≠ 37)
    (scan : scanWord ctx env (tail.length + 2) (some b) .bare none [] (cursor tail n (b :: past)) =
      (some v, cursor rest n consumed))
    (nul : 0 ∉ v) :
    lexNext ctx env (roundState (b :: tail) n past) = (classifyWord v, roundState rest n consumed) := by
  obtain ⟨hs, hff, hbs, hh, hcr, hlf, hsemi, hl, hr, hp⟩ := ready
  change finishDispatch false
    (dispatch ctx env false ((b :: tail).length + 1) (cursor (b :: tail) n past)) = _
  rw [List.length_cons, dispatch, read_literal _ _ _ _ hbs hff]
  simp only [hs, Bool.false_eq_true, ite_false, hh, dispatchByte, cr, hcr, hlf, hsemi, hl, hr, hp]
  change finishDispatch false
    (.emit (scanResult classifyWord (scanWord ctx env (tail.length + 2) (some b) .bare none []
      (cursor tail n (b :: past)))).1,
      (scanWord ctx env (tail.length + 2) (some b) .bare none [] (cursor tail n (b :: past))).2) = _
  rw [scan]
  simp [finishDispatch, scanResult, cString_eq _ nul, cursor, roundState,
    LexState.start]

private theorem lex_scanned (ctx : Ctx) (env : Env) (b : UInt8) (tail rest past consumed v : Bytes)
    (n : Nat) (ready : space b = false ∧ b ≠ 255 ∧ b ≠ 92 ∧ b ≠ 35 ∧ b ≠ 13 ∧
      b ≠ 10 ∧ b ≠ 59 ∧ b ≠ 123 ∧ b ≠ 125 ∧ b ≠ 37)
    (scan : scanWord ctx env (tail.length + 2) (some b) .bare none [] (cursor tail n (b :: past)) =
      (some v, cursor rest n consumed))
    (nul : 0 ∉ v) (assignment : isAssignment v = false) :
    lexNext ctx env (roundState (b :: tail) n past) = (.word v, roundState rest n consumed) := by
  simpa [classifyWord, assignment] using
    lex_classified ctx env b tail rest past consumed v n ready scan nul

private theorem scan_bare_byte (ctx : Ctx) (env : Env) (fuel : Nat) (b : UInt8)
    (last : Option Lex.Quote) (rev : Bytes) (s : LexCursor) (hb : BareByte b)
    (tilde : b = 126 → last = some .bare) :
    scanWord ctx env (fuel + 1) (some b) .bare last rev s =
      scanWord ctx env fuel (read s).1 .bare (some .bare) (b :: rev) (read s).2 := by
  obtain ⟨he, hcr, hnl, hbs, hvar, hsq, hdq, _⟩ := bare_byte_guards hb
  have ht : ¬ (b = 126 ∧ ¬ last = some Lex.Quote.bare) := fun h => h.2 (tilde h.1)
  simp [scanWord, he, hcr, hnl, hbs, ht, hvar, quote, hsq, hdq]

private theorem scan_bare_suffix (ctx : Ctx) (env : Env) (b : UInt8) (w rest : Bytes)
    (n fuel : Nat) (last : Option Lex.Quote) (rev past : Bytes) (hb : BareByte b)
    (tilde : b = 126 → last = some .bare)
    (hw : ∀ c ∈ w, BareByte c) (hd : QuoteBoundary rest) (enough : w.length + 2 ≤ fuel) :
    scanWord ctx env fuel (some b) .bare last rev (cursor (w ++ rest) n past) =
      (some (rev.reverse ++ b :: w), cursor rest n (w.reverse ++ past)) := by
  induction w generalizing b fuel last rev past with
  | nil =>
    rcases fuel with _ | _ | fuel
    · omega
    · simp at enough
    · rw [scan_bare_byte ctx env _ _ _ _ _ hb tilde]
      simpa using finish_quoted_boundary ctx env (cursor rest n past) fuel (some .bare)
        (b :: rev) hd rfl
  | cons c tail ih =>
    rcases fuel with _ | fuel
    · omega
    · have hc := hw c (by simp)
      obtain ⟨_, _, _, hcbs, _, _, _, hcff⟩ := bare_byte_guards hc
      have step := ih c fuel (some .bare) (b :: rev) (c :: past) hc (fun _ => rfl)
        (fun x hx => hw x (List.mem_cons_of_mem _ hx))
        (by simp only [List.length_cons] at enough; omega)
      rw [scan_bare_byte ctx env _ _ _ _ _ hb tilde]
      simpa [read_literal _ _ _ _ hcbs hcff, List.append_assoc] using step

private theorem lex_bareSpelling_suffix (ctx : Ctx) (env : Env) (v rest past : Bytes)
    (n : Nat) (bare : BareSpelling v) (boundary : QuoteBoundary rest) :
    lexNext ctx env (roundState (v ++ rest) n past) =
      (classifyWord v, roundState rest n (v.reverse ++ past)) := by
  cases v with
  | nil => exact (bare.1 rfl).elim
  | cons b w =>
    have hb := bare_byte bare b (by simp)
    refine lex_classified ctx env b (w ++ rest) rest past _ _ n
      (bare_dispatch_guards hb) ?_ (bare_noNul bare)
    have leading : b ≠ 126 := by simpa using bare.2.2.2
    simpa [List.append_assoc] using
      scan_bare_suffix ctx env b w rest n ((w ++ rest).length + 2) none [] (b :: past)
        hb (fun h => (leading h).elim) (fun c hc => bare_byte bare c (List.mem_cons_of_mem _ hc))
        boundary (by simp)

theorem lex_bare_suffix (ctx : Ctx) (env : Env) (v rest past : Bytes)
    (n : Nat) (bare : Bare v) (boundary : QuoteBoundary rest) :
    lexNext ctx env (roundState (v ++ rest) n past) =
      (.word v, roundState rest n (v.reverse ++ past)) := by
  simpa [classifyWord, bare.2] using lex_bareSpelling_suffix ctx env v rest past n bare.1 boundary

theorem bare_iff_unchanged_word (ctx : Ctx) (env : Env) (v : Bytes) (n : Nat) :
    Bare v ↔ escape v = v ∧ (lexNext ctx env (LexState.start v n)).1 = .word v := by
  constructor
  · intro bare
    refine ⟨escape_bare bare, ?_⟩
    simpa [roundState, LexState.start] using
      congrArg Prod.fst (lex_bare_suffix ctx env v [] [] n bare trivial)
  · rintro ⟨unchanged, readWord⟩
    have bare := (bareSpelling_iff v).mpr unchanged
    have classified : (lexNext ctx env (LexState.start v n)).1 = classifyWord v := by
      simpa [roundState, LexState.start] using
        congrArg Prod.fst (lex_bareSpelling_suffix ctx env v [] [] n bare trivial)
    refine ⟨bare, ?_⟩
    have token := classified.symm.trans readWord
    unfold classifyWord at token
    split at token
    · contradiction
    · simpa using ‹¬isAssignment v = true›

private theorem singleBody_noSpecial (w : Bytes) (nq : 39 ∉ w) (nl : 10 ∉ w)
    (nff : 255 ∉ w) (odd : Bool) : singleBody odd w := by
  induction w generalizing odd with
  | nil => trivial
  | cons b tail ih =>
    simp only [List.mem_cons, not_or] at nq nl nff
    simp [singleBody, Ne.symm nq.1, Ne.symm nl.1, Ne.symm nff.1, ih nq.2 nl.2 nff.2]

private theorem lex_single_suffix (ctx : Ctx) (env : Env) (w rest past : Bytes) (n : Nat)
    (safe : SingleSafe w) (hd : QuoteBoundary rest) (nul : 0 ∉ w) (nl : 10 ∉ w)
    (assignment : isAssignment w = false) :
    lexNext ctx env (roundState (39 :: (w ++ 39 :: rest)) n past) =
      (.word w, roundState rest n ((39 :: (w ++ [39])).reverse ++ past)) := by
  apply lex_scanned ctx env 39 (w ++ 39 :: rest) rest past _ w n (by decide) _ nul assignment
  let next := cursor (w ++ 39 :: rest) n (39 :: past)
  let out := scanWord ctx env ((w ++ 39 :: rest).length + 1) (read next).1 .single none [] (read next).2
  change out = _
  have h : SingleResult next w [] rest out :=
    scanSingle ctx env next w rest [] none _ false hd rfl safe (by simp [SingleReady, next, cursor])
      (by simp)
  obtain ⟨htext, hu, he, hr, hl, hdg⟩ := h
  have hp : out.2.past = (39 :: (w ++ [39])).reverse ++ past := by
    have hh : out.2.past.reverse ++ rest =
        (past.reverse ++ (39 :: (w ++ [39]))) ++ rest := by
      simpa [rawView, next, cursor, hu, List.append_assoc] using hr
    simpa using congrArg List.reverse (List.append_cancel_right hh)
  have hc : out.2 = cursor rest n ((39 :: (w ++ [39])).reverse ++ past) := by
    have hn : w.count 10 = 0 := List.count_eq_zero_of_not_mem nl
    cases hz : out.2
    simp_all [cursor, next]
  exact Prod.ext (by simpa using htext) hc

private theorem lex_singleton_suffix (ctx : Ctx) (env : Env) (b : UInt8) (rest past : Bytes)
    (n : Nat) (form : singletonForm [b]) (boundary : QuoteBoundary rest)
    (nul : 0 ∉ [b]) (assignment : isAssignment [b] = false) :
    lexNext ctx env (roundState (escape [b] ++ rest) n past) =
      (.word [b], roundState rest n (b :: 92 :: past)) := by
  change b = 34 ∨ b = 35 ∨ b = 36 ∨ b = 37 ∨ b = 39 ∨ b = 59 ∨
    b = 123 ∨ b = 125 ∨ b = 126 at form
  have hp : escape [b] = [92, b] := by
    rcases form with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have hr : read (cursor (92 :: b :: rest) n past) = (some 92, cursor (b :: rest) n (92 :: past)) := by
    rcases form with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have he : Lex.escape (cursor (b :: rest) n (92 :: past)) =
      (some [b], cursor rest n (b :: 92 :: past)) := by
    rcases form with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hp]
  change finishDispatch false
    (dispatch ctx env false ((92 :: b :: rest).length + 1) (cursor (92 :: b :: rest) n past)) = _
  rw [List.length_cons, dispatch, hr]
  let fuel := rest.length + 1
  let next := cursor (b :: rest) n (92 :: past)
  let done := cursor rest n (b :: 92 :: past)
  let out := scanWord ctx env (fuel + 2) (some 92) .bare none [] next
  change finishDispatch false (.emit (scanResult classifyWord out).1, out.2) = _
  have scan : out = (some [b], done) := by
    show scanWord ctx env (fuel + 2) (some 92) .bare none [] next = _
    rw [scanWord]
    change (match Lex.escape next with
      | (none, s) => (none, s)
      | (some bs, s) =>
        scanWord ctx env (fuel + 1) (read s).1 .bare (some .bare) (bs.reverse ++ []) (read s).2) = _
    rw [he]
    exact finish_quoted_boundary ctx env done fuel (some .bare) [b] boundary rfl
  simp [scan, finishDispatch, scanResult, cString_eq _ nul, classifyWord, assignment, done,
    roundState, cursor, LexState.start]

private theorem doublePair_safe {b d : UInt8} (h : doublePair b = some d) :
    b ≠ 10 ∧ b ≠ 255 := by
  simp only [doublePair] at h
  split at h <;> first | contradiction | decide

private theorem doublePair_escape {b d : UInt8} {s next : LexCursor}
    (pair : doublePair b = some d) (readByte : read s = (some b, next)) :
    Lex.escape s = (some [d], next) := by
  unfold Lex.escape
  rw [readByte]
  simp only [doublePair] at pair
  split at pair <;> (first | contradiction | simp_all only [Option.some.injEq]; subst d; rfl)

private theorem octalDigit_safe {b : UInt8} (h : 48 ≤ b ∧ b ≤ 55) :
    b ≠ 10 ∧ b ≠ 255 := by
  obtain ⟨lo, hi⟩ := h
  exact ⟨by rintro rfl; contradiction, by rintro rfl; contradiction⟩

private theorem octalFirst_safe {b : UInt8} (h : 48 ≤ b ∧ b ≤ 51) :
    b ≠ 10 ∧ b ≠ 255 :=
  octalDigit_safe ⟨h.1, UInt8.le_trans h.2 (by decide)⟩

private theorem doubleBytes_cons {b : UInt8} {tail : Bytes}
    (byte : b ≠ 10 ∧ b ≠ 255) (safe : 10 ∉ tail ∧ 255 ∉ tail ∧ tail.getLast? = some 34) :
    10 ∉ b :: tail ∧ 255 ∉ b :: tail ∧ (b :: tail).getLast? = some 34 := by
  obtain ⟨nl, ff, last⟩ := safe
  exact ⟨by simp [Ne.symm byte.1, nl], by simp [Ne.symm byte.2, ff],
    by simp [List.getLast?_cons, last]⟩

private theorem double_octal_escape {a b c : UInt8} {s0 s1 s2 s3 : LexCursor}
    (hc : 48 ≤ c ∧ c ≤ 51) (ha : 48 ≤ a ∧ a ≤ 55) (hb : 48 ≤ b ∧ b ≤ 55)
    (r0 : read s0 = (some c, s1)) (r1 : read s1 = (some a, s2))
    (r2 : read s2 = (some b, s3)) :
    Lex.escape s0 = (some [octalValue c a b], s3) := by
  simp [Lex.escape, r0, r1, r2, hc.1, hc.2, ha.1, ha.2, hb.1, hb.2, octal, octalValue]

private theorem doubleBody_safe (body : Bytes) (first : Bool) (v : Bytes)
    (decoded : doubleBody first body = some v) :
    10 ∉ body ∧ 255 ∉ body ∧ body.getLast? = some 34 := by
  induction first, body using doubleBody.induct generalizing v with
  | case1 => contradiction
  | case2 first tail empty =>
    have nil : tail = [] := by simpa using empty
    subst tail
    have hv : v = [] := (Option.some.inj decoded).symm
    subst v
    decide
  | case3 _ _ empty =>
    unfold doubleBody at decoded
    simp [empty] at decoded
  | case4 =>
    change none = some v at decoded
    contradiction
  | case5 first c range a b tail digits _ ih =>
    have parsed : ∃ vs, doubleBody false tail = some vs ∧ octalValue c a b :: vs = v := by
      unfold doubleBody at decoded
      simpa [range, digits, Option.map_eq_some_iff] using decoded
    obtain ⟨vs, hvs, _⟩ := parsed
    exact doubleBytes_cons (by decide) (doubleBytes_cons (octalFirst_safe range)
      (doubleBytes_cons (octalDigit_safe digits.1) (doubleBytes_cons (octalDigit_safe digits.2)
        (ih vs hvs))))
  | case6 first c range a b tail digits _ =>
    unfold doubleBody at decoded
    simp [range, digits] at decoded
  | case7 first c rest range short _ =>
    unfold doubleBody at decoded
    cases rest with
    | nil => simp [range] at decoded
    | cons b rest =>
      cases rest with
      | nil => simp [range] at decoded
      | cons a tail => exact (short b a tail rfl).elim
  | case8 first c tail range _ ih =>
    have ⟨d, hd, ht⟩ : ∃ d, doublePair c = some d ∧
        ∃ vs, doubleBody false tail = some vs ∧ d :: vs = v := by
      unfold doubleBody at decoded
      simpa [range, Option.bind_eq_some_iff, Option.map_eq_some_iff] using decoded
    obtain ⟨vs, hvs, _⟩ := ht
    obtain ⟨hnl, hff⟩ := doublePair_safe hd
    obtain ⟨tnl, tff, tend⟩ := ih vs hvs
    exact ⟨by simp [Ne.symm hnl, tnl], by simp [Ne.symm hff, tff],
      by simp [List.getLast?_cons, tend]⟩
  | case9 first b tail hq hs hl ih =>
    have ⟨vs, hvs, _⟩ : ∃ vs, doubleBody false tail = some vs ∧ b :: vs = v := by
      unfold doubleBody at decoded
      simpa [hq, hs, hl, Option.map_eq_some_iff] using decoded
    obtain ⟨tnl, tff, tend⟩ := ih vs hvs
    exact ⟨by simp [Ne.symm hl.1, tnl], by simp [Ne.symm hl.2.1, tff],
      by simp [List.getLast?_cons, tend]⟩
  | case10 first b tail hq hs hl =>
    unfold doubleBody at decoded
    simp [hq, hs, hl] at decoded

private theorem double_literalRun (body rest : Bytes) (escapes : Nat)
    (nl : 10 ∉ body) (ff : 255 ∉ body) (ending : body.getLast? = some 34) :
    LiteralRun escapes (body ++ rest) := by
  induction body generalizing escapes with
  | nil => contradiction
  | cons b tail ih =>
    by_cases hs : b = 92
    · subst b
      cases tail with
      | nil => contradiction
      | cons c tail =>
        exact (literalRun_slash _ _).2
          (ih _ (fun h => nl (List.mem_cons_of_mem _ h)) (fun h => ff (List.mem_cons_of_mem _ h)) ending)
    · have hnl : b ≠ 10 := fun h => nl (List.mem_cons.mpr (Or.inl h.symm))
      have hff : b ≠ 255 := fun h => ff (List.mem_cons.mpr (Or.inl h.symm))
      exact (literalRun_byte _ _ _ hs).2 ⟨by simp [hnl], hff⟩

private theorem read_double_data (s : LexCursor) (b : UInt8) (body rest : Bytes)
    (view : literalView s = (b :: body) ++ rest)
    (safe : 10 ∉ b :: body ∧ 255 ∉ b :: body ∧ (b :: body).getLast? = some 34) :
    (read s).1 = some b ∧ literalView (read s).2 = body ++ rest ∧
      rawView (read s).2 = rawView s ∧ (read s).2.currentLine = s.currentLine ∧
      (read s).2.firstError = s.firstError := by
  apply read_chunk _ _ _ view
  intro zero
  have h := double_literalRun (b :: body) rest 0 safe.1 safe.2.1 safe.2.2
  rw [← view] at h
  simpa [literalView, zero] using h

private theorem literal_head_cursor (s : LexCursor) {b : UInt8} {tail : Bytes}
    (view : literalView s = b :: tail) (literal : b ≠ 92) :
    s.escapes = 0 ∧ s.unread = b :: tail := by
  cases h : s.escapes with
  | zero => exact ⟨rfl, by simpa [literalView, h] using view⟩
  | succ e =>
    have eq : 92 = b := (List.cons.inj (by
      simpa [literalView, h, List.replicate_succ] using view)).1
    exact (literal eq.symm).elim

private theorem rawRun_past_slash (s : LexCursor) (input : Bytes)
    (count : 0 < s.escapes) (past : s.past.head? = some 92)
    (safe : LiteralRun s.escapes input) :
    (rawRun s input).2.past.head? = some 92 := by
  induction input generalizing s with
  | nil => simpa [rawRun, Nat.ne_of_gt count] using past
  | cons b rest ih =>
    by_cases slash : b = 92
    · subst b
      exact ih { s with past := 92 :: s.past, escapes := s.escapes + 1 } (by simp) rfl
        ((literalRun_slash _ _).mp safe)
    · obtain ⟨nl, ff⟩ := (literalRun_byte _ _ _ slash).mp safe
      simpa [rawRun, ff, slash, nl, Nat.ne_of_gt count] using past

private theorem pushback_slash (s : LexCursor) (body rest : Bytes)
    (zero : s.escapes = 0) (view : literalView s = 92 :: (body ++ rest))
    (safe : 10 ∉ 92 :: body ∧ 255 ∉ 92 :: body ∧ (92 :: body).getLast? = some 34) :
    let after := (read s).2
    let back := unget (some 92) after
    literalView back = literalView s ∧ rawView back = rawView s ∧
      back.currentLine = s.currentLine ∧ back.firstError = s.firstError := by
  obtain ⟨_, hv, hr, hl, he⟩ := read_double_data s 92 body rest view safe
  have unread : s.unread = 92 :: (body ++ rest) := by simpa [literalView, zero] using view
  have hs := double_literalRun (92 :: body) rest 0 safe.1 safe.2.1 safe.2.2
  have hp : (read s).2.past.head? = some 92 := by
    let start := { s with past := 92 :: s.past, escapes := s.escapes + 1 }
    have hsafe : LiteralRun start.escapes (body ++ rest) := by
      simpa [start, zero] using (literalRun_slash 0 (body ++ rest)).mp hs
    have h := rawRun_past_slash start (body ++ rest) (by simp [start]) rfl hsafe
    simpa [Lex.read, unread, zero, rawRun, start] using h
  cases h : (read s).2 with
  | mk input n past escapes err =>
    rw [h] at hv hr hl he hp
    cases past with
    | nil => contradiction
    | cons b past =>
      have eq : b = 92 := Option.some.inj hp
      subst b
      have whole : List.replicate escapes 92 ++ 92 :: input =
          92 :: (List.replicate escapes 92 ++ input) := by
        rw [← List.singleton_append (l := input), ← List.append_assoc, ← List.replicate_succ',
          List.replicate_succ, List.cons_append]
      refine ⟨?_, ?_, hl, he⟩
      · rw [view]
        simpa only [unget, literalView, whole, List.cons.injEq, true_and] using hv
      · simpa [unget, rawView, List.append_assoc] using hr

private theorem double_dollar (env : Env) (s : LexCursor) (body rest : Bytes)
    (zero : s.escapes = 0) (view : literalView s = body ++ rest) (safe : dollarTail body)
    (bytesSafe : 10 ∉ body ∧ 255 ∉ body ∧ body.getLast? = some 34) :
    ∃ next, expandVar env s = (some [36], next) ∧ literalView next = body ++ rest ∧
      rawView next = rawView s ∧ next.currentLine = s.currentLine ∧ next.firstError = s.firstError := by
  cases body with
  | nil => exact False.elim safe
  | cons b tail =>
    obtain ⟨hf, hb, hv⟩ := safe
    by_cases hs : b = 92
    · subst b
      obtain ⟨ch, _, _, _, _⟩ := read_double_data s 92 tail rest view bytesSafe
      have hr : read s = (some 92, (read s).2) := Prod.ext ch rfl
      have ⟨hview, hraw, hline, herr⟩ := pushback_slash s tail rest zero view bytesSafe
      refine ⟨_, ?_, hview.trans view, hraw, hline, herr⟩
      rw [expandVar, hr]
      rfl
    · have hu := (literal_head_cursor s view hs).2
      refine ⟨s, ?_, view, rfl, rfl, rfl⟩
      cases s with
      | mk unread n past escapes err =>
        change escapes = 0 at zero
        change unread = b :: (tail ++ rest) at hu
        subst escapes
        subst unread
        simp [expandVar, Lex.read, rawRun, hs, hf, hb, hv, unget]

private def DoubleResult (s : LexCursor) (v rev rest : Bytes) (out : Expansion) : Prop :=
  out.1 = some (rev.reverse ++ v) ∧ out.2.unread = rest ∧ out.2.escapes = 0 ∧
    rawView out.2 = rawView s ∧ out.2.currentLine = s.currentLine ∧ out.2.firstError = s.firstError

private theorem scan_double_slash (ctx : Ctx) (env : Env) (fuel : Nat)
    (first : Bool) (rev : Bytes) (s next : LexCursor) (d : UInt8) (slash : (read s).1 = some 92)
    (decoded : Lex.escape (read s).2 = (some [d], next)) :
    scanWord ctx env (fuel + 1) (read s).1 .double (if first then none else some .double)
      rev (read s).2 =
    scanWord ctx env fuel (read next).1 .double (some .double) (d :: rev) (read next).2 := by
  rw [slash, scanWord]
  change (match Lex.escape (read s).2 with
    | (none, cursor) => (none, cursor)
    | (some bs, cursor) => scanWord ctx env fuel (read cursor).1 .double (some .double)
        (bs.reverse ++ rev) (read cursor).2) = _
  rw [decoded]
  rfl

private theorem scan_double (ctx : Ctx) (env : Env) (body : Bytes) (first : Bool)
    (v rest rev : Bytes) (s : LexCursor) (fuel : Nat)
    (decoded : doubleBody first body = some v) (view : literalView s = body ++ rest)
    (endWord : QuoteBoundary rest) (enough : body.length + 1 ≤ fuel) :
    DoubleResult s v rev rest
      (scanWord ctx env fuel (read s).1 .double (if first then none else some .double)
        rev (read s).2) := by
  induction first, body using doubleBody.induct generalizing v rev s fuel with
  | case1 => contradiction
  | case2 first tail empty =>
    have nil : tail = [] := by simpa using empty
    subst tail
    have hv : v = [] := (Option.some.inj decoded).symm
    subst v
    obtain ⟨ch, hv, hr, hl, he⟩ := read_double_data s 34 [] rest view (by decide)
    obtain ⟨hu, hz⟩ := cursor_of_view (read s).2 rest endWord hv
    have boundary : QuoteBoundary (read s).2.unread := hu ▸ endWord
    rcases fuel with _ | _ | fuel
    · simp at enough
    · simp at enough
    · rw [ch, scanWord]
      change DoubleResult s [] rev rest
        (scanWord ctx env (fuel + 1) (read (read s).2).1 .bare
          (if first then none else some .double) rev (read (read s).2).2)
      rw [finish_quoted_boundary ctx env (read s).2 fuel _ rev boundary hz]
      exact ⟨by simp, hu, hz, hr, hl, he⟩
  | case3 _ _ empty =>
    unfold doubleBody at decoded
    simp [empty] at decoded
  | case4 =>
    change none = some v at decoded
    contradiction
  | case5 first c range a b tail digits _ ih =>
    have parsed : ∃ vs, doubleBody false tail = some vs ∧ octalValue c a b :: vs = v := by
      unfold doubleBody at decoded
      simpa [range, digits, Option.map_eq_some_iff] using decoded
    obtain ⟨vs, hvs, eq⟩ := parsed
    subst v
    rcases fuel with _ | fuel
    · omega
    · have ds := doubleBody_safe tail false vs hvs
      have bd := doubleBytes_cons (octalDigit_safe digits.2) ds
      have ad := doubleBytes_cons (octalDigit_safe digits.1) bd
      have cd := doubleBytes_cons (octalFirst_safe range) ad
      obtain ⟨slash, hv, hr, hl, he⟩ := read_double_data s 92 _ rest view
        (doubleBytes_cons (by decide) cd)
      let s0 := (read s).2
      obtain ⟨ch0, hv0, hr0, hl0, he0⟩ := read_double_data s0 c _ rest hv cd
      let s1 := (read s0).2
      obtain ⟨ch1, hv1, hr1, hl1, he1⟩ := read_double_data s1 a _ rest hv0 ad
      let s2 := (read s1).2
      obtain ⟨ch2, hv2, hr2, hl2, he2⟩ := read_double_data s2 b _ rest hv1 bd
      let next := (read s2).2
      have esc := double_octal_escape range digits.1 digits.2 (Prod.ext ch0 rfl)
        (Prod.ext ch1 rfl) (Prod.ext ch2 rfl)
      rw [scan_double_slash ctx env fuel first rev s next _ slash esc]
      have hEnough : tail.length + 1 ≤ fuel := by
        simp only [List.length_cons] at enough
        omega
      obtain ⟨hout, hu, hz, hraw, hline, herr⟩ :=
        ih vs (octalValue c a b :: rev) next fuel hvs hv2 hEnough
      exact ⟨by simpa [List.append_assoc] using hout, hu, hz,
        hraw.trans (hr2.trans (hr1.trans (hr0.trans hr))),
        hline.trans (hl2.trans (hl1.trans (hl0.trans hl))),
        herr.trans (he2.trans (he1.trans (he0.trans he)))⟩
  | case6 first c range a b tail digits _ =>
    unfold doubleBody at decoded
    simp [range, digits] at decoded
  | case7 first c rest range short _ =>
    unfold doubleBody at decoded
    cases rest with
    | nil => simp [range] at decoded
    | cons b rest =>
      cases rest with
      | nil => simp [range] at decoded
      | cons a tail => exact (short b a tail rfl).elim
  | case8 first c tail range _ ih =>
    have safe := doubleBody_safe _ _ _ decoded
    have parsed : ∃ d, doublePair c = some d ∧
        ∃ vs, doubleBody false tail = some vs ∧ d :: vs = v := by
      unfold doubleBody at decoded
      simpa [range, Option.bind_eq_some_iff, Option.map_eq_some_iff] using decoded
    obtain ⟨d, hd, vs, hvs, eq⟩ := parsed
    subst v
    rcases fuel with _ | fuel
    · omega
    · obtain ⟨ch, hv, hr, hl, he⟩ := read_double_data s 92 (c :: tail) rest view safe
      have safeTail : 10 ∉ c :: tail ∧ 255 ∉ c :: tail ∧ (c :: tail).getLast? = some 34 :=
        ⟨fun h => safe.1 (List.mem_cons_of_mem _ h), fun h => safe.2.1 (List.mem_cons_of_mem _ h),
          safe.2.2⟩
      obtain ⟨ch', hv', hr', hl', he'⟩ := read_double_data (read s).2 c tail rest hv safeTail
      have esc := doublePair_escape hd (Prod.ext ch' rfl)
      have hEnough : tail.length + 1 ≤ fuel := by
        simp only [List.length_cons] at enough
        omega
      have hi := ih vs (d :: rev) (read (read s).2).2 fuel hvs hv' hEnough
      rw [scan_double_slash ctx env fuel first rev s _ d ch esc]
      obtain ⟨hout, hu, hz, hraw, hline, herr⟩ := hi
      exact ⟨by simpa [List.append_assoc] using hout, hu, hz, hraw.trans (hr'.trans hr),
        hline.trans (hl'.trans hl), herr.trans (he'.trans he)⟩
  | case9 first b tail hq hs hlit ih =>
    have safe := doubleBody_safe _ _ _ decoded
    have parsed : ∃ vs, doubleBody false tail = some vs ∧ b :: vs = v := by
      unfold doubleBody at decoded
      simpa [hq, hs, hlit, Option.map_eq_some_iff] using decoded
    obtain ⟨vs, hvs, eq⟩ := parsed
    subst v
    rcases fuel with _ | fuel
    · omega
    · obtain ⟨ch, hv, hr, hl, he⟩ := read_double_data s b tail rest view safe
      have hEnough : tail.length + 1 ≤ fuel := by simpa using enough
      obtain ⟨hnl, hff, ht, hd⟩ := hlit
      have tilde : ¬(b = 126 ∧ first = true) := fun h => ht h.2 h.1
      by_cases dollar : b = 36
      · have ⟨zeroBefore, raw⟩ := literal_head_cursor s view hs
        have zero : (read s).2.escapes = 0 := by
          unfold Lex.read
          simp [zeroBefore, raw, rawRun, hff, hs]
        have ⟨next, expand, hv', hr', hl', he'⟩ :=
          double_dollar env (read s).2 tail rest zero hv (hd dollar) (doubleBody_safe _ _ _ hvs)
        subst b
        rw [ch, scanWord]
        simp [expand]
        obtain ⟨hout, hu, hz, hraw, hline, herr⟩ := ih vs (36 :: rev) next fuel hvs hv' hEnough
        exact ⟨by simpa [List.append_assoc] using hout, hu, hz, hraw.trans (hr'.trans hr),
          hline.trans (hl'.trans hl), herr.trans (he'.trans he)⟩
      · rw [ch, scanWord]
        simp [hnl, hs, tilde, dollar, quote, hq]
        obtain ⟨hout, hu, hz, hraw, hline, herr⟩ :=
          ih vs (b :: rev) (read s).2 fuel hvs hv hEnough
        exact ⟨by simpa [List.append_assoc] using hout, hu, hz, hraw.trans hr, hline.trans hl,
          herr.trans he⟩
  | case10 first b tail hq hs hl =>
    unfold doubleBody at decoded
    simp [hq, hs, hl] at decoded

private theorem lex_double_suffix (ctx : Ctx) (env : Env) (body v rest past : Bytes) (n : Nat)
    (decoded : doubleBody true body = some v) (boundary : QuoteBoundary rest)
    (nul : 0 ∉ v) (assignment : isAssignment v = false) :
    lexNext ctx env (roundState ((34 :: body) ++ rest) n past) =
      (.word v, roundState rest n ((34 :: body).reverse ++ past)) := by
  apply lex_scanned ctx env 34 (body ++ rest) rest past _ _ n (by decide) _ nul assignment
  let next := cursor (body ++ rest) n (34 :: past)
  let out := scanWord ctx env ((body ++ rest).length + 1) (read next).1 .double none [] (read next).2
  change out = _
  have h := scan_double ctx env body true v rest [] next ((body ++ rest).length + 1)
    decoded rfl boundary (by simp)
  change DoubleResult next v [] rest out at h
  obtain ⟨hv, hu, hz, hr, hl, he⟩ := h
  have hp : out.2.past = (34 :: body).reverse ++ past := by
    have hh : out.2.past.reverse ++ rest = (past.reverse ++ (34 :: body)) ++ rest := by
      simpa [rawView, next, cursor, hu, List.append_assoc] using hr
    simpa using congrArg List.reverse (List.append_cancel_right hh)
  have hc : out.2 = cursor rest n ((34 :: body).reverse ++ past) := by
    cases eq : out.2
    simp_all [cursor, next]
  exact Prod.ext (by simpa using hv) hc

private theorem doubleForm_sound {p v : Bytes} (h : doubleForm p = some v) :
    ∃ body, p = 34 :: body ∧ doubleBody true body = some v := by
  unfold doubleForm at h
  split at h
  · exact ⟨_, rfl, h⟩
  · contradiction

theorem lex_escape_suffix (ctx : Ctx) (env : Env) (v rest past : Bytes) (n : Nat)
    (simple : Simple v) (boundary : QuoteBoundary rest) :
    ∃ consumed, lexNext ctx env (roundState (escape v ++ rest) n past) =
      (.word v, roundState rest n consumed) := by
  obtain ⟨nul, nl, assignment, shape⟩ := simple
  rcases shape with bare | ⟨quote, ff, printed⟩ | one | double
  · rw [escape_bare bare]
    exact ⟨_, lex_bare_suffix ctx env v rest past n bare boundary⟩
  · rw [printed]
    have safe : SingleSafe v := singleBody_noSpecial _ quote nl ff false
    exact ⟨_, by
      simpa [List.append_assoc] using lex_single_suffix ctx env v rest past n safe boundary nul nl assignment⟩
  · cases v with
    | nil => contradiction
    | cons b tail =>
      cases tail with
      | nil => exact ⟨_, lex_singleton_suffix ctx env b rest past n one boundary nul assignment⟩
      | cons => contradiction
  · obtain ⟨body, printed, decoded⟩ := doubleForm_sound double
    rw [printed]
    exact ⟨_, lex_double_suffix ctx env body v rest past n decoded boundary nul assignment⟩

example : Simple (bytes "a*b") ∧ (bytes "a*b").all Plain = false := by decide +kernel
example : Simple (bytes "café") ∧ (bytes "café").all Plain = false := by decide +kernel
example : Simple (bytes "x~y") ∧ (bytes "x~y").all Plain = false := by decide +kernel
example : Simple (bytes "a!b") := by decide +kernel
example : Bare (bytes "a-b=c") := by decide +kernel

example : ¬ Simple (bytes "NAME=x") ∧
    (lexAll {} Env.empty (escape (bytes "NAME=x")) 1).1 =
      [.equals (bytes "NAME=x"), .newline, .eof] := by decide +kernel

example : ¬ Simple [97, 0, 98] ∧
    (lexAll {} Env.empty (escape [97, 0, 98]) 1).1 = [.word [97], .newline, .eof] := by decide +kernel

example : ¬ Simple (bytes "a\"\tb") ∧
    (lexAll {} Env.empty (escape (bytes "a\"\tb")) 1).1 =
      [.word (bytes "a\"\\tb"), .newline, .eof] := by decide +kernel

example : ¬ Simple (bytes "a\nb") ∧
    (lexAll {} Env.empty (escape (bytes "a\nb")) 1).1 =
      [.word (bytes "a\nb"), .newline, .eof] := by decide +kernel

example : ¬ Simple (bytes "~home") ∧
    (lexAll {} Env.empty (escape (bytes "~home")) 1).1 =
      [.word (bytes "~home"), .newline, .eof] := by decide +kernel

example : ¬ Simple (bytes "a\\b") ∧
    (lexAll {} Env.empty (escape (bytes "a\\b")) 1).1 =
      [.word (bytes "a\\b"), .newline, .eof] := by decide +kernel

example : ¬ Simple [255] ∧
    (lexAll {} Env.empty (escape [255]) 1).1 = [.word [255], .newline, .eof] := by decide +kernel

theorem simple_converse_counterexample :
    ∃ v : Bytes, 0 ∉ v ∧ 10 ∉ v ∧ ¬ Simple v ∧
      lexNext {} Env.empty (LexState.start (escape v) 1) =
        (.word v, roundState [] 1 (escape v).reverse) :=
  ⟨bytes "a\tb", by decide +kernel⟩

private theorem escape_nonempty_of_simple (v : Bytes) (h : Simple v) : escape v ≠ [] := by
  intro empty
  obtain ⟨done, step⟩ := lex_escape_suffix {} Env.empty v [] [] 0 h trivial
  rw [empty] at step
  have tokens := congrArg Prod.fst step
  change Token.newline = Token.word v at tokens
  contradiction

def printedCommand (ws : List Bytes) : Bytes :=
  (bytes " ").intercalate (ws.map escape)

def printedInput (wss : List (List Bytes)) : Bytes :=
  (bytes " ; ").intercalate (wss.map printedCommand)

private theorem printedCommand_cons (v : Bytes) (ws : List Bytes) (h : ws ≠ []) :
    printedCommand (v :: ws) = escape v ++ 32 :: printedCommand ws := by
  cases ws with
  | nil => contradiction
  | cons =>
    simp only [printedCommand, List.map_cons, List.intercalate_cons_cons,
      show bytes " " = [32] by decide +kernel, List.append_assoc, List.cons_append, List.nil_append]

theorem printedInput_cons (ws : List Bytes) (wss : List (List Bytes)) (h : wss ≠ []) :
    printedInput (ws :: wss) = printedCommand ws ++ 32 :: 59 :: 32 :: printedInput wss := by
  cases wss with
  | nil => contradiction
  | cons =>
    simp only [printedInput, List.map_cons, List.intercalate_cons_cons,
      show bytes " ; " = [32, 59, 32] by decide +kernel, List.append_assoc, List.cons_append,
      List.nil_append]

private theorem printedCommand_noNul (ws : List Bytes) : 0 ∉ printedCommand ws := by
  induction ws with
  | nil => simp [printedCommand]
  | cons w ws ih =>
    cases ws with
    | nil => simpa [printedCommand] using escape_noNul w
    | cons => rw [printedCommand_cons _ _ (by simp)]; simp [escape_noNul, ih]

theorem printedInput_noNul (wss : List (List Bytes)) : 0 ∉ printedInput wss := by
  induction wss with
  | nil => simp [printedInput]
  | cons ws wss ih =>
    cases wss with
    | nil => simpa [printedInput] using printedCommand_noNul ws
    | cons => rw [printedInput_cons _ _ (by simp)]; simp [printedCommand_noNul, ih]

theorem trace_eof (ctx : Ctx) (env : Env) (n : Nat) (past : Bytes) :
    LexTrace ctx env n (roundState [] n past) [.newline, .eof] :=
  .step rfl (show lexNext ctx env (roundState [] n past) =
      (.newline, { roundState [] n past with eof := true }) from rfl)
    (.step rfl rfl (.done _ rfl))

private theorem lex_space (ctx : Ctx) (env : Env) (n : Nat) (input past : Bytes) :
    lexNext ctx env (roundState (32 :: input) n past) =
      lexNext ctx env (roundState input n (32 :: past)) := rfl

theorem trace_space {ctx : Ctx} {env : Env} {n : Nat} {input past : Bytes} {ts : List Token}
    (trace : LexTrace ctx env n (roundState input n (32 :: past)) ts) :
    LexTrace ctx env n (roundState (32 :: input) n past) ts := by
  cases trace with
  | done => exact .done _ rfl
  | step _ next rest => exact .step rfl ((lex_space ctx env n input past).trans next) rest

theorem lineTrace_space {finished : LexState → Prop} {ctx : Ctx} {env : Env} {n : Nat}
    {input past : Bytes} {ts : List Token} (nonempty : ts ≠ [])
    (trace : LineTrace ctx env n finished (roundState input n (32 :: past)) ts) :
    LineTrace ctx env n finished (roundState (32 :: input) n past) ts := by
  cases trace with
  | done => exact (nonempty rfl).elim
  | step _ next rest => exact .step rfl ((lex_space ctx env n input past).trans next) rest

theorem lineTrace_separator {finished : LexState → Prop}
    {ctx : Ctx} {env : Env} {n : Nat} {input past : Bytes} {tokens : List Token}
    (trace : LineTrace ctx env n finished (roundState (32 :: input) n (59 :: 32 :: past)) tokens) :
    LineTrace ctx env n finished
      (roundState (32 :: 59 :: 32 :: input) n past) (.semicolon :: tokens) :=
  .step rfl rfl trace

theorem trace_separator {ctx : Ctx} {env : Env} {n : Nat} {input past : Bytes}
    {tokens : List Token}
    (trace : LexTrace ctx env n (roundState (32 :: input) n (59 :: 32 :: past)) tokens) :
    LexTrace ctx env n (roundState (32 :: 59 :: 32 :: input) n past) (.semicolon :: tokens) :=
  .step rfl rfl trace

private theorem trace_words (ctx : Ctx) (env : Env) (n : Nat) (ws : List Bytes) (rest : Bytes)
    (tokens : List Token) (simple : ∀ w ∈ ws, Simple w) (boundary : QuoteBoundary rest)
    (after : ∀ past, LexTrace ctx env n (roundState rest n past) tokens) (past : Bytes) :
    LexTrace ctx env n (roundState (printedCommand ws ++ rest) n past) (ws.map Token.word ++ tokens) := by
  induction ws generalizing past with
  | nil => exact after past
  | cons w ws ih =>
    have sw := simple w (by simp)
    have tailSimple : ∀ v ∈ ws, Simple v := fun v h => simple v (List.mem_cons_of_mem _ h)
    cases ws with
    | nil =>
      obtain ⟨done, step⟩ := lex_escape_suffix ctx env w rest past n sw boundary
      simpa [printedCommand] using LexTrace.step (line := n) rfl step (after done)
    | cons v ws =>
      have ne : v :: ws ≠ [] := by simp
      rw [printedCommand_cons _ _ ne, List.append_assoc]
      obtain ⟨done, step⟩ := lex_escape_suffix ctx env w
        (32 :: (printedCommand (v :: ws) ++ rest)) past n sw (by rfl)
      exact .step rfl step (trace_space (ih tailSimple (32 :: done)))

private theorem trace_input (ctx : Ctx) (env : Env) (n : Nat) (wss : List (List Bytes))
    (simple : ∀ ws ∈ wss, ∀ w ∈ ws, Simple w) (past : Bytes) :
    LexTrace ctx env n (roundState (printedInput wss) n past)
      (flatTokens wss ++ [.newline, .eof]) := by
  induction wss generalizing past with
  | nil => exact trace_eof ctx env n past
  | cons ws wss ih =>
    have head := simple ws (by simp)
    have tail : ∀ vs ∈ wss, ∀ w ∈ vs, Simple w := fun vs h => simple vs (List.mem_cons_of_mem _ h)
    cases wss with
    | nil =>
      simpa [printedInput, flatTokens] using
        trace_words ctx env n ws [] [.newline, .eof] head trivial (trace_eof ctx env n) past
    | cons vs wss =>
      have ne : vs :: wss ≠ [] := by simp
      rw [printedInput_cons _ _ ne, flatTokens]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append]
      exact trace_words ctx env n ws (32 :: 59 :: 32 :: printedInput (vs :: wss))
        (.semicolon :: (flatTokens (vs :: wss) ++ [.newline, .eof])) head (by rfl)
        (fun done => trace_separator (trace_space (ih tail _))) past

theorem lexTrace_printed (ctx : Ctx) (env : Env) (n : Nat) (wss : List (List Bytes))
    (simple : ∀ ws ∈ wss, ∀ w ∈ ws, Simple w) :
    LexTrace ctx env n (LexState.start (printedInput wss) n) (flatTokens wss ++ [.newline, .eof]) :=
  trace_input ctx env n wss simple []

private theorem printedCommand_length (ws : List Bytes) (simple : ∀ w ∈ ws, Simple w) :
    ws.length ≤ (printedCommand ws).length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw : 1 ≤ (escape w).length := by
      have hn := escape_nonempty_of_simple w (simple w (by simp))
      simpa [Nat.succ_le_iff, List.length_pos_iff] using hn
    cases ws with
    | nil => simpa [printedCommand] using hw
    | cons v ws =>
      rw [printedCommand_cons _ _ (by simp)]
      simp only [List.length_append, List.length_cons]
      have ht := ih (fun u h => simple u (List.mem_cons_of_mem _ h))
      simp only [List.length_cons] at ht
      omega

private theorem printedInput_length (wss : List (List Bytes))
    (simple : ∀ ws ∈ wss, ∀ w ∈ ws, Simple w) :
    (flatTokens wss).length ≤ (printedInput wss).length := by
  induction wss with
  | nil => simp [flatTokens, printedInput]
  | cons ws wss ih =>
    have hw := printedCommand_length ws (simple ws (by simp))
    cases wss with
    | nil => simpa [flatTokens, printedInput] using hw
    | cons vs wss =>
      have ht := ih (fun us h => simple us (List.mem_cons_of_mem _ h))
      rw [printedInput_cons _ _ (by simp), flatTokens]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_append,
        List.length_cons, List.length_map]
      omega

theorem printed_budget (wss : List (List Bytes)) (simple : ∀ ws ∈ wss, ∀ w ∈ ws, Simple w) :
    (flatTokens wss).length + 2 ≤ tokenBudget (printedInput wss) := by
  have h := printedInput_length wss simple
  unfold tokenBudget
  omega

end Tmuxspec.Parse
