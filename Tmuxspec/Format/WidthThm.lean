import Tmuxspec.Format.Operators
import Tmuxspec.Format.TotalRichSupport
import Tmuxspec.Format.WidthTable

namespace Tmuxspec.Format

variable {σ : Type}

def SingleCellText (text : Bytes) : Prop :=
  ∀ byte ∈ text, asciiPrintable byte = true ∧ byte ≠ 35

theorem singleCell_cons {byte : UInt8} {tail : Bytes} (cells : SingleCellText (byte :: tail)) :
    asciiPrintable byte = true ∧ byte ≠ 35 ∧ SingleCellText tail := by
  exact ⟨(cells _ (by simp)).1, (cells _ (by simp)).2,
    fun b hb => cells b (List.mem_cons_of_mem _ hb)⟩

theorem printable_ascii {byte : UInt8} (printable : asciiPrintable byte = true) : byte < 128 := by
  simp [asciiPrintable] at printable
  rw [UInt8.lt_iff_toNat_lt]
  have h := UInt8.lt_iff_toNat_lt.mp printable.2
  change byte.toNat < 127 at h
  change byte.toNat < 128
  omega

theorem utf8First_raw (byte : UInt8) (tail : Bytes) :
    (utf8First byte tail).1.raw ++ tail.drop (utf8First byte tail).2 = byte :: tail := by
  unfold utf8First
  split
  · simp
  · split <;> simp

theorem decode_total (text : Bytes) : (decode text).flatMap Utf8Unit.raw = text := by
  rw [decode.eq_def]
  cases text with
  | nil => rfl
  | cons byte tail =>
    simp only [List.flatMap_cons]
    rw [decode_total (tail.drop (utf8First byte tail).2), utf8First_raw]
termination_by text.length
decreasing_by simp <;> omega

theorem decode_ascii (text : Bytes) (ascii : ∀ byte ∈ text, byte < 128) :
    decode text = text.map (fun byte => ⟨[byte], some byte.toNat⟩) ∧
      ∀ byte ∈ text, ∀ widths, pointWidth widths byte.toNat = .ok 1 := by
  constructor
  · induction text with
    | nil => rw [decode.eq_def]; rfl
    | cons byte tail ih =>
      rw [decode.eq_def]
      simp [utf8First, ascii byte (by simp), ih (fun b hb => ascii b (by simp [hb]))]
  · intro byte mem widths
    exact if_pos (UInt8.lt_iff_toNat_lt.mp (ascii byte mem))

theorem unitsWidth_cons (widths : Widths) (unit : Utf8Unit) (rest : List Utf8Unit) :
    unitsWidth widths (unit :: rest) = (do
      let n ← unitWidth widths unit
      let m ← unitsWidth widths rest
      return n + m) := by
  unfold unitsWidth
  rw [List.mapM_cons]
  cases unitWidth widths unit <;> cases rest.mapM (unitWidth widths) <;> rfl

theorem unitsWidth_append (widths : Widths) (left right : List Utf8Unit) :
    unitsWidth widths (left ++ right) = (do
      let a ← unitsWidth widths left
      let b ← unitsWidth widths right
      return a + b) := by
  unfold unitsWidth
  rw [List.mapM_append]
  cases left.mapM (unitWidth widths) <;> cases right.mapM (unitWidth widths) <;>
    simp [Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure, List.sum_append]

theorem width_append (widths : Widths) (left right : Bytes)
    (independent : decode (left ++ right) = decode left ++ decode right) :
    unitsWidth widths (decode (left ++ right)) = (do
      let a ← unitsWidth widths (decode left)
      let b ← unitsWidth widths (decode right)
      return a + b) := by
  rw [independent, unitsWidth_append]

example : decode ([194] ++ [169]) ≠ decode [194] ++ decode [169] ∧
    unitsWidth (fun _ => some 1) (decode ([194] ++ [169])) = .ok 1 ∧
    unitsWidth (fun _ => some 1) (decode [194] ++ decode [169]) = .ok 0 := by decide +kernel

theorem utf8Point_append_spaces (byte : UInt8) (tail : Bytes) (n : Nat) :
    utf8Point byte (tail ++ List.replicate n 32) = utf8Point byte tail := by
  by_cases enough : utf8Size byte - 1 ≤ tail.length
  · simp [utf8Point, List.take_append_of_le_length enough]
  · have short : tail.length < utf8Size byte - 1 := by omega
    have taken : tail.take (utf8Size byte - 1) = tail := List.take_of_length_le (by omega)
    by_cases empty : n = 0
    · simp [empty]
    · have positive : 0 < min (utf8Size byte - 1 - tail.length) n := by omega
      have missing : (tail ++ List.replicate (min (utf8Size byte - 1 - tail.length) n) 32).all
          continuation = false := by
        cases h : (tail ++ List.replicate (min (utf8Size byte - 1 - tail.length) n) 32).all continuation
        · rfl
        · have mem : (32 : UInt8) ∈
              tail ++ List.replicate (min (utf8Size byte - 1 - tail.length) n) 32 := by simp; omega
          exact False.elim (by simpa [continuation] using List.all_eq_true.mp h _ mem)
      have lengthNe : tail.length ≠ utf8Size byte - 1 := by omega
      simp [utf8Point, List.take_append, taken, missing, lengthNe]

theorem utf8First_consumed (byte : UInt8) (tail : Bytes) : (utf8First byte tail).2 ≤ tail.length := by
  unfold utf8First
  split
  · simp
  · rename_i nAscii
    split
    · rename_i point h
      have enough : utf8Size byte - 1 ≤ tail.length := by
        by_cases bound : utf8Size byte - 1 ≤ tail.length
        · exact bound
        · have lengthNe : tail.length ≠ utf8Size byte - 1 := by omega
          simp [utf8Point, List.take_of_length_le (show tail.length ≤ utf8Size byte - 1 by omega),
            lengthNe] at h
      exact enough
    · exact Nat.zero_le _

theorem decode_append_spaces (text : Bytes) (n : Nat) :
    decode (text ++ List.replicate n 32) = decode text ++ decode (List.replicate n 32) := by
  cases text with
  | nil => simp only [List.nil_append]; rw [decode.eq_def ([] : Bytes)]; rfl
  | cons byte tail =>
    have first : utf8First byte (tail ++ List.replicate n 32) = utf8First byte tail := by
      unfold utf8First
      rw [utf8Point_append_spaces]
      split
      · rfl
      · split
        · have bound := utf8First_consumed byte tail
          simp only [utf8First, *, if_false] at bound
          dsimp only
          rw [List.take_append_of_le_length bound]
        · rfl
    rw [List.cons_append, decode.eq_def (byte :: _), decode.eq_def (byte :: tail)]
    simp only [first, List.cons_append]
    rw [List.drop_append_of_le_length (utf8First_consumed byte tail)]
    rw [decode_append_spaces (tail.drop (utf8First byte tail).2) n]
termination_by text.length
decreasing_by simp <;> omega

theorem decode_spaces_append (text : Bytes) (n : Nat) :
    decode (List.replicate n 32 ++ text) = decode (List.replicate n 32) ++ decode text := by
  induction n with
  | zero => simp only [List.replicate_zero, List.nil_append]; rw [decode.eq_def ([] : Bytes)]; rfl
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append]
    rw [decode.eq_def (32 :: _), decode.eq_def (32 :: List.replicate n 32)]
    simp [utf8First, ih]

theorem width_spaces (widths : Widths) (n : Nat) :
    unitsWidth widths (decode (List.replicate n 32)) = .ok n := by
  induction n with
  | zero => rw [List.replicate_zero, decode.eq_def]; rfl
  | succ n ih =>
    rw [List.replicate_succ, decode.eq_def, unitsWidth_cons]
    simp [utf8First, unitWidth, ih, Bind.bind, Except.bind, Pure.pure, Except.pure, Nat.add_comm]

theorem pad_width (widths : Widths) (text : Bytes) (limit : Int) (width : Nat)
    (known : unitsWidth widths (decode text) = .ok width)
    (fits : width < 4294967296) (limitFits : limit.natAbs < 4294967296) :
    (pad limit text widths >>= cstrWidth widths) = .ok (max limit.natAbs width) := by
  have sum : width + (limit.natAbs - width) = max limit.natAbs width := by omega
  have maxFits : max limit.natAbs width < 4294967296 := by omega
  have right := width_append widths text _ (decode_append_spaces text (limit.natAbs - width))
  have left := width_append widths _ text (decode_spaces_append text (limit.natAbs - width))
  by_cases zero : limit = 0
  · simp [pad, cstrWidth, zero, known, Nat.mod_eq_of_lt fits,
      Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]
  · by_cases positive : 0 < limit
    · simp [pad, cstrWidth, zero, positive, known, right, width_spaces, sum, Nat.mod_eq_of_lt fits,
        Nat.mod_eq_of_lt maxFits, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]
    · simp [pad, cstrWidth, zero, positive, known, left, width_spaces, Nat.mod_eq_of_lt fits,
        Nat.mod_eq_of_lt maxFits, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure,
        Nat.add_comm (limit.natAbs - width), sum]

theorem width_ascii_printable (widths : Widths) (text : Bytes)
    (printable : ∀ byte ∈ text, asciiPrintable byte = true) :
    unitsWidth widths (decode text) = .ok text.length := by
  induction text with
  | nil => rw [decode.eq_def]; rfl
  | cons byte tail ih =>
    have good := printable byte (by simp)
    have range : 32 ≤ byte.toNat ∧ byte.toNat < 127 := by
      simp [asciiPrintable, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at good
      exact good
    have small : byte.toNat < 128 := by omega
    rw [decode.eq_def]
    simp [utf8First, printable_ascii good, unitsWidth_cons, unitWidth, range, small,
      ih (fun b hb => printable b (by simp [hb])),
      Bind.bind, Except.bind, Pure.pure, Except.pure, Nat.add_comm]

theorem printable_not_high {byte : UInt8} (printable : asciiPrintable byte = true) :
    ¬128 ≤ byte := by
  have a := printable_ascii printable
  simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at *
  omega

theorem trimPrefix_singleCell (text : Bytes) (n : Nat) (cells : SingleCellText text) (widths : Widths) :
    trimPrefix n text widths = .ok (text.take n) := by
  induction text generalizing n with
  | nil => rw [trimPrefix.eq_def]; cases n <;> rfl
  | cons byte tail ih =>
    obtain ⟨good, hash, rest⟩ := singleCell_cons cells
    cases n with
    | zero => rw [trimPrefix.eq_def]; rfl
    | succ n =>
      rw [trimPrefix.eq_def]
      have one : min (n + 1) 1 = 1 := by omega
      simp [drawPiece, DrawPiece.render, good, hash, printable_not_high good, one,
        ih n rest, bind, Except.bind, pure, Except.pure]

theorem trimSuffix_singleCell (text : Bytes) (n : Nat) (cells : SingleCellText text) (widths : Widths) :
    trimSuffix n text widths = .ok (text.drop n) := by
  induction text generalizing n with
  | nil => rw [trimSuffix.eq_def]; simp
  | cons byte tail ih =>
    obtain ⟨good, hash, rest⟩ := singleCell_cons cells
    cases n <;> rw [trimSuffix.eq_def] <;>
      simp [drawPiece, DrawPiece.render, good, hash, printable_not_high good, ih, rest,
        bind, Except.bind, pure, Except.pure, List.drop_succ_cons]

theorem displayWidth_singleCell (text : Bytes) (acc : Nat) (cells : SingleCellText text)
    (fits : acc + text.length < 4294967296) (widths : Widths) :
    displayWidth text acc widths = .ok (acc + text.length) := by
  induction text generalizing acc with
  | nil => rw [displayWidth.eq_def]; simp
  | cons byte tail ih =>
    obtain ⟨good, hash, rest⟩ := singleCell_cons cells
    have sum : acc + 1 + tail.length = acc + (byte :: tail).length := by simp; omega
    have modulus : (acc + 1) % 4294967296 = acc + 1 := by
      apply Nat.mod_eq_of_lt
      omega
    rw [displayWidth.eq_def]
    simp [printable_not_high good, drawPiece, hash, good, modulus, ih _ rest (sum ▸ fits), sum]

theorem trim_singleCell (text marker : Bytes) (limit : Int) (cells : SingleCellText text)
    (fits : text.length < 4294967296) (widths : Widths) :
    trim limit marker text widths = .ok
      (if limit = 0 ∨ text.length ≤ limit.natAbs then text
       else if limit > 0 then text.take limit.natAbs ++ marker
       else marker ++ text.drop (text.length - limit.natAbs)) := by
  have width := displayWidth_singleCell text 0 cells (by simpa using fits) widths
  simp only [Nat.zero_add] at width
  by_cases zero : limit = 0
  · subst limit; rfl
  have beqZero : (limit == 0) = false := by simpa using zero
  by_cases positive : 0 < limit
  · have eq : limit.toNat = limit.natAbs := by omega
    simp only [trim, beqZero, Bool.false_eq_true, ite_false, positive, ite_true, eq,
      trimPrefix_singleCell _ _ cells widths, bind, Except.bind, pure, Except.pure, zero, false_or,
      beq_iff_eq]
    by_cases short : text.length ≤ limit.natAbs
    · simp [short, List.take_of_length_le short]
    · have changed : text.take limit.natAbs ≠ text := by
        intro h
        have lengths := congrArg List.length h
        simp [List.length_take] at lengths
        omega
      simp [changed, short]
  · simp only [trim, beqZero, Bool.false_eq_true, ite_false, positive, width, bind, Except.bind,
      pure, Except.pure, zero, false_or]
    by_cases short : text.length ≤ limit.natAbs
    · simp [short]
    · have changed : text.drop (text.length - limit.natAbs) ≠ text := by
        intro h
        have lengths := congrArg List.length h
        simp at lengths
        omega
      simp [short, trimSuffix_singleCell _ _ cells widths, changed, bind, Except.bind, pure, Except.pure]

theorem countPrintable_all (text : Bytes) (printable : ∀ byte ∈ text, asciiPrintable byte = true) :
    text.countP asciiPrintable = text.length := by
  induction text with
  | nil => rfl
  | cons byte tail ih =>
    have good := printable byte (by simp)
    have rest : ∀ b ∈ tail, asciiPrintable b = true :=
      fun b hb => printable b (List.mem_cons_of_mem _ hb)
    simp [List.countP_cons, good, ih rest]

theorem pad_printable (text : Bytes) (limit : Int) (printable : ∀ byte ∈ text, asciiPrintable byte = true)
    (fits : text.length < 4294967296) (widths : Widths) :
    pad limit text widths = .ok
      (if limit > 0 then text ++ List.replicate (limit.natAbs - text.length) 32
       else List.replicate (limit.natAbs - text.length) 32 ++ text) := by
  by_cases zero : limit = 0
  · subst limit; simp [pad, Pure.pure, Except.pure]
  · simp [pad, zero, cstrWidth, width_ascii_printable widths text printable, Nat.mod_eq_of_lt fits,
      Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

theorem pad_printable_length (text : Bytes) (limit : Int)
    (printable : ∀ byte ∈ text, asciiPrintable byte = true)
    (fits : text.length < 4294967296) (widths : Widths) :
    (pad limit text widths).map List.length = .ok (max limit.natAbs text.length) := by
  rw [pad_printable text limit printable fits widths]
  simp only [Except.map]
  split <;> simp <;> omega

def TrimUnit (unit : Utf8Unit) : Prop :=
  ∃ point, unit.point = some point ∧ (128 ≤ point ∨ (32 ≤ point ∧ point < 127 ∧ point ≠ 35))

def TrimText (text : Bytes) : Prop :=
  ∀ unit ∈ decode text, TrimUnit unit

theorem trim_step (widths : Widths) (byte : UInt8) (tail : Bytes) (cells : Nat)
    (plain : TrimUnit (utf8First byte tail).1)
    (known : unitWidth widths (utf8First byte tail).1 = .ok cells) :
    (∀ n, trimPrefix (n + 1) (byte :: tail) widths = (do
      let rest ← trimPrefix (n + 1 - cells) (tail.drop (utf8First byte tail).2) widths
      return (if cells ≤ n + 1 then (utf8First byte tail).1.raw else []) ++ rest)) ∧
    (∀ n, trimSuffix n (byte :: tail) widths = (do
      let rest ← trimSuffix (n - cells) (tail.drop (utf8First byte tail).2) widths
      return (if n = 0 then (utf8First byte tail).1.raw else []) ++ rest)) := by
  obtain ⟨point, hit, range⟩ := plain
  by_cases high : 128 ≤ byte
  · constructor
    · intro n
      rw [trimPrefix.eq_def]
      simp [high, hit, known, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · intro n
      rw [trimSuffix.eq_def]
      simp [high, hit, known, Bind.bind, Except.bind, Pure.pure, Except.pure]
  · have ascii : byte < 128 := by
      simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at high ⊢
      omega
    have small : byte.toNat < 128 := UInt8.lt_iff_toNat_lt.mp ascii
    simp [utf8First, ascii] at hit
    subst point
    have printable : 32 ≤ byte.toNat ∧ byte.toNat < 127 ∧ byte.toNat ≠ 35 :=
      range.resolve_left (by omega)
    have good : asciiPrintable byte = true := by
      simpa [asciiPrintable, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] using (And.intro printable.1 printable.2.1)
    have hash : byte ≠ 35 := fun eq => printable.2.2 (by simp [eq])
    have eq : cells = 1 := by simpa [utf8First, ascii, unitWidth, small, printable.1, printable.2.1] using known.symm
    subst cells
    constructor
    · intro n
      rw [trimPrefix.eq_def]
      have one : min (n + 1) 1 = 1 := by omega
      simp [high, utf8First, ascii, drawPiece, DrawPiece.render, good, hash, one]
    · intro n
      cases n <;> rw [trimSuffix.eq_def] <;>
        simp [high, utf8First, ascii, drawPiece, DrawPiece.render, good, hash]

theorem trimPrefix_units (widths : Widths) (text : Bytes) (n total : Nat)
    (plain : TrimText text) (known : unitsWidth widths (decode text) = .ok total) :
    ∃ k measured, trimPrefix n text widths = .ok (((decode text).take k).flatMap Utf8Unit.raw) ∧
      unitsWidth widths ((decode text).take k) = .ok measured ∧ measured ≤ n := by
  cases n with
  | zero =>
    refine ⟨0, 0, ?_, rfl, Nat.le_refl _⟩
    rw [trimPrefix.eq_def]
    rfl
  | succ n =>
    cases text with
    | nil =>
      refine ⟨0, 0, ?_, rfl, Nat.zero_le _⟩
      rw [trimPrefix.eq_def]
      rfl
    | cons byte tail =>
      let first := (utf8First byte tail).1
      let suffix := tail.drop (utf8First byte tail).2
      have decoded : decode (byte :: tail) = first :: decode suffix := by
        rw [decode.eq_def]
      rw [decoded, unitsWidth_cons] at known
      have firstPlain : TrimUnit first := plain _ (by simp [decoded])
      have tailPlain : TrimText suffix := fun unit mem => plain unit (by simp [decoded, mem])
      cases hw : unitWidth widths first with
      | error _ => simp [hw, Bind.bind, Except.bind] at known
      | ok cells =>
        cases hs : unitsWidth widths (decode suffix) with
        | error _ => simp [hw, hs, Bind.bind, Except.bind] at known
        | ok rest =>
          rw [(trim_step widths byte tail cells firstPlain hw).1]
          change (∃ k measured,
            (do
              let out ← trimPrefix (n + 1 - cells) suffix widths
              pure ((if cells ≤ n + 1 then first.raw else []) ++ out)) = .ok
                ((List.take k (decode (byte :: tail))).flatMap Utf8Unit.raw) ∧
            unitsWidth widths ((decode (byte :: tail)).take k) = .ok measured ∧ measured ≤ n + 1)
          by_cases fit : cells ≤ n + 1
          · obtain ⟨k, measured, htrim, hwidth, bound⟩ :=
              trimPrefix_units widths suffix (n + 1 - cells) rest tailPlain hs
            refine ⟨k + 1, cells + measured, ?_, ?_, by omega⟩
            · simp [decoded, fit, htrim, Bind.bind, Except.bind, Pure.pure, Except.pure]
            · simp [decoded, unitsWidth_cons, hw, hwidth, Bind.bind, Except.bind, Pure.pure, Except.pure]
          · have zero : n + 1 - cells = 0 := by omega
            refine ⟨0, 0, ?_, rfl, Nat.zero_le _⟩
            simp [fit, zero, trimPrefix.eq_def 0, Bind.bind, Except.bind, Pure.pure, Except.pure]
termination_by text.length
decreasing_by subst_vars; simp <;> omega

theorem trimSuffix_units (widths : Widths) (text : Bytes) (skip total : Nat)
    (plain : TrimText text) (known : unitsWidth widths (decode text) = .ok total) :
    ∃ k measured, trimSuffix skip text widths = .ok (((decode text).drop k).flatMap Utf8Unit.raw) ∧
      unitsWidth widths ((decode text).drop k) = .ok measured ∧ measured ≤ total - skip ∧
      (skip = 0 → k = 0) := by
  cases text with
  | nil =>
    refine ⟨0, 0, ?_, ?_, Nat.zero_le _, fun _ => rfl⟩
    · rw [trimSuffix.eq_def, decode.eq_def ([] : Bytes)]
      rfl
    · rw [decode.eq_def ([] : Bytes)]
      rfl
  | cons byte tail =>
    let first := (utf8First byte tail).1
    let suffix := tail.drop (utf8First byte tail).2
    have decoded : decode (byte :: tail) = first :: decode suffix := by
      rw [decode.eq_def]
    rw [decoded, unitsWidth_cons] at known
    have firstPlain : TrimUnit first := plain _ (by simp [decoded])
    have tailPlain : TrimText suffix := fun unit mem => plain unit (by simp [decoded, mem])
    cases hw : unitWidth widths first with
    | error _ => simp [hw, Bind.bind, Except.bind] at known
    | ok cells =>
      cases hs : unitsWidth widths (decode suffix) with
      | error _ => simp [hw, hs, Bind.bind, Except.bind] at known
      | ok rest =>
        have sum : total = cells + rest := by
          simpa [hw, hs, Bind.bind, Except.bind, Pure.pure, Except.pure, eq_comm] using known
        rw [(trim_step widths byte tail cells firstPlain hw).2]
        obtain ⟨k, measured, htrim, hwidth, bound, atZero⟩ :=
          trimSuffix_units widths suffix (skip - cells) rest tailPlain hs
        by_cases zero : skip = 0
        · have eq : k = 0 := atZero (by simp [zero])
          subst k
          refine ⟨0, cells + measured, ?_, ?_, by omega, fun _ => rfl⟩
          · simp only [zero, Nat.zero_sub, List.drop_zero] at htrim
            rw [decoded]
            simp only [zero, Nat.zero_sub, List.drop_zero, List.flatMap_cons, ite_true]
            rw [htrim]
            rfl
          · simp only [List.drop_zero] at hwidth
            rw [decoded, List.drop_zero, unitsWidth_cons, hw, hwidth]
            rfl
        · refine ⟨k + 1, measured, ?_, ?_, by omega, fun h => (zero h).elim⟩
          · rw [decoded, List.drop_succ_cons, htrim]
            simp [zero, Bind.bind, Except.bind, Pure.pure, Except.pure]
          · simpa [decoded] using hwidth
termination_by text.length
decreasing_by subst_vars; simp <;> omega

theorem displayWidth_trimText (widths : Widths) (text : Bytes) (acc total : Nat)
    (plain : TrimText text) (known : unitsWidth widths (decode text) = .ok total)
    (fits : acc + total < 4294967296) :
    displayWidth text acc widths = .ok (acc + total) := by
  cases text with
  | nil =>
    rw [decode.eq_def ([] : Bytes)] at known
    have zero : total = 0 := (Except.ok.inj known).symm
    rw [displayWidth.eq_def]
    simp [zero]
  | cons byte tail =>
    let first := (utf8First byte tail).1
    let suffix := tail.drop (utf8First byte tail).2
    have decoded : decode (byte :: tail) = first :: decode suffix := by
      rw [decode.eq_def]
    obtain ⟨point, hit, range⟩ := plain first (by simp [decoded])
    have tailPlain : TrimText suffix := fun unit mem => plain unit (by simp [decoded, mem])
    rw [decoded, unitsWidth_cons] at known
    have same : unitWidth widths first = pointWidth widths point := by
      rcases range with high | printable
      · have high : ¬ point < 128 := by omega
        simp [unitWidth, hit, high]
      · have low : point < 128 := by omega
        simp [unitWidth, pointWidth, hit, low, printable.1, printable.2.1]
    rw [same] at known
    cases hw : pointWidth widths point with
    | error _ => simp [hw, Bind.bind, Except.bind] at known
    | ok cells =>
      cases hs : unitsWidth widths (decode suffix) with
      | error _ => simp [hw, hs, Bind.bind, Except.bind] at known
      | ok rest =>
        have sum : total = cells + rest := by
          simpa [hw, hs, Bind.bind, Except.bind, Pure.pure, Except.pure, eq_comm] using known
        have more := displayWidth_trimText widths suffix (acc + cells) rest tailPlain hs (by omega)
        have modulus : (acc + cells) % 4294967296 = acc + cells :=
          Nat.mod_eq_of_lt (by omega)
        by_cases high : 128 ≤ byte
        · have ascii : ¬ byte < 128 := by
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at high ⊢
            omega
          cases hp : utf8Point byte tail with
          | none => simp [first, utf8First, ascii, hp] at hit
          | some decodedPoint =>
            have pointEq : decodedPoint = point := by simpa [first, utf8First, ascii, hp] using hit
            have tailEq : suffix = tail.drop (utf8Size byte - 1) := by simp [suffix, utf8First, ascii, hp]
            rw [displayWidth.eq_def]
            simp [high, hp, pointEq, hw, modulus, ← tailEq, more, sum, Nat.add_assoc,
              Bind.bind, Except.bind]
        · have ascii : byte < 128 := by
            simp only [UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] at high ⊢
            omega
          have small : byte.toNat < 128 := UInt8.lt_iff_toNat_lt.mp ascii
          have eq : byte.toNat = point := by simpa [first, utf8First, ascii] using hit
          subst point
          have printable := range.resolve_left (show ¬ 128 ≤ byte.toNat by omega)
          have good : asciiPrintable byte = true := by
            simpa [asciiPrintable, UInt8.le_iff_toNat_le, UInt8.lt_iff_toNat_lt] using
              (And.intro printable.1 printable.2.1)
          have hash : byte ≠ 35 := fun eq => printable.2.2 (by simp [eq])
          have one : cells = 1 := by simpa [pointWidth, small] using hw.symm
          have tailEq : suffix = tail := by simp [suffix, utf8First, ascii]
          subst cells
          rw [displayWidth.eq_def]
          simp [high, drawPiece, good, hash, modulus, ← tailEq, more, sum, Nat.add_assoc]
termination_by text.length
decreasing_by subst_vars; simp <;> omega

theorem trim_width (widths : Widths) (text : Bytes) (limit : Int) (total : Nat)
    (plain : TrimText text) (known : unitsWidth widths (decode text) = .ok total)
    (fits : total < 4294967296) (enabled : limit ≠ 0) :
    ∃ k measured, let retained := if limit > 0 then (decode text).take k else (decode text).drop k
      trim limit [] text widths = .ok (retained.flatMap Utf8Unit.raw) ∧
      unitsWidth widths retained = .ok measured ∧ measured ≤ limit.natAbs := by
  have tested : (limit == 0) = false := by simpa using enabled
  by_cases positive : 0 < limit
  · have toNat : limit.toNat = limit.natAbs := by omega
    obtain ⟨k, measured, htrim, hwidth, bound⟩ :=
      trimPrefix_units widths text limit.natAbs total plain known
    refine ⟨k, measured, ?_⟩
    simp [positive, trim, tested, toNat, htrim, hwidth, bound,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  · have width : displayWidth text 0 widths = .ok total := by
      simpa using displayWidth_trimText widths text 0 total plain known (by simpa using fits)
    by_cases short : total ≤ limit.natAbs
    · refine ⟨0, total, ?_⟩
      simp [positive, trim, tested, width, short, known, decode_total,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    · obtain ⟨k, measured, htrim, hwidth, bound, _⟩ :=
        trimSuffix_units widths text (total - limit.natAbs) total plain known
      have bound : measured ≤ limit.natAbs := by omega
      refine ⟨k, measured, ?_⟩
      simp [positive, trim, tested, width, short, htrim, hwidth, bound,
        Bind.bind, Except.bind, Pure.pure, Except.pure]

example : displayWidth [1, 127] = .ok 0 := by decide +kernel

example : (trim (-1) [] [226, 65, 66, 67, 68] >>= fun out => displayWidth out) = .ok 3 :=
  by decide +kernel

example : (pad 9 (Tmuxspec.Parse.bytes "é#[fg=red]界") (fun point =>
    if point = 0x754c then some 2 else some 1) >>= fun out =>
      displayWidth out 0 (fun point => if point = 0x754c then some 2 else some 1)) =
    .ok 3 := by decide +kernel

theorem expand_trim_lookup_result (sources : Given σ) (scope : σ) (flags : Flags)
    (key name value amount marker : Bytes) (limit : Int)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[61], [amount, marker]⟩], name)))
    (valid : number amount (-10000) 10000 = some limit)
    (plain : plainName name = true) (found : sources.lookup scope .ordinary [] name = .text value) :
    expandWithoutScratch sources scope flags (braces key) = trim limit marker (cString value) sources.width := by
  have hq : name.head? ≠ some 63 := by simp_all [plainName, Bool.and_eq_true]
  have ht : containsTemplate name = false := by simp_all [plainName, Bool.and_eq_true]
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time,
    replace_single _ _ _ _ _ _ _ _ _ parsed]
  cases result : trim limit marker (cString value) sources.width <;>
    simp [baseValue, ordinaryBase, collect, Settings.has, hq, ht, lookupValue, found, valueText,
      bind, Except.bind, pure, Except.pure, Except.map, postprocess, rescanFlags, valid, result, pad]

theorem trim_marker (widths : Widths) (limit : Int) (value marker kept : Bytes)
    (out : trim limit [] value widths = .ok kept) :
    trim limit marker value widths = .ok (if kept == value then kept
      else if limit > 0 then kept ++ marker else marker ++ kept) := by
  by_cases zero : limit = 0
  · simp [trim, zero, Pure.pure, Except.pure] at out
    subst kept
    simp [trim, zero, Pure.pure, Except.pure]
  · have tested : (limit == 0) = false := by simpa using zero
    by_cases positive : 0 < limit
    · cases step : trimPrefix limit.toNat value widths with
      | error reason => simp [trim, tested, positive, step, Bind.bind, Except.bind] at out
      | ok result =>
        have sameOutput : result = kept := by
          simpa [trim, tested, positive, step, Bind.bind, Except.bind, Pure.pure, Except.pure] using out
        subst result
        by_cases same : kept = value <;>
          simp [trim, tested, positive, step, same, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · cases step : displayWidth value 0 widths with
      | error reason => simp [trim, tested, positive, step, Bind.bind, Except.bind] at out
      | ok n =>
        by_cases small : n ≤ limit.natAbs
        · have sameOutput : value = kept := by
            simpa [trim, tested, positive, step, small, Bind.bind, Except.bind, Pure.pure, Except.pure] using out
          subst kept
          simp [trim, tested, positive, step, small, Bind.bind, Except.bind, Pure.pure, Except.pure]
        · cases next : trimSuffix (n - limit.natAbs) value widths with
          | error reason => simp [trim, tested, positive, step, small, next, Bind.bind, Except.bind] at out
          | ok result =>
            have sameOutput : result = kept := by
              simpa [trim, tested, positive, step, small, next, Bind.bind,
                Except.bind, Pure.pure, Except.pure] using out
            subst result
            by_cases same : kept = value <;>
              simp [trim, tested, positive, step, small, next, same, Bind.bind,
                Except.bind, Pure.pure, Except.pure]

theorem expand_trim_lookup (sources : Given σ) (scope : σ) (flags : Flags)
    (key name value amount marker : Bytes) (limit : Int) (total : Nat)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[61], [amount, marker]⟩], name)))
    (valid : number amount (-10000) 10000 = some limit)
    (plain : plainName name = true) (found : sources.lookup scope .ordinary [] name = .text value)
    (units : TrimText (cString value))
    (known : unitsWidth sources.width (decode (cString value)) = .ok total)
    (fits : total < 4294967296) (enabled : limit ≠ 0) :
    ∃ k measured,
      let retained := if limit > 0 then (decode (cString value)).take k else (decode (cString value)).drop k
      let kept := retained.flatMap Utf8Unit.raw
      expand sources scope flags (braces key) = .ok (if kept == cString value then kept
        else if limit > 0 then kept ++ marker else marker ++ kept) ∧
      unitsWidth sources.width retained = .ok measured ∧ measured ≤ limit.natAbs := by
  obtain ⟨k, measured, out, width, bound⟩ :=
    trim_width sources.width (cString value) limit total units known fits enabled
  refine ⟨k, measured, ?_, width, bound⟩
  apply expand_of_core_ok
  rw [expand_trim_lookup_result sources scope flags key name value amount marker limit frame time parsed valid plain found]
  exact trim_marker _ _ _ _ _ out

theorem expand_pad_lookup_result (sources : Given σ) (scope : σ) (flags : Flags)
    (key name value amount : Bytes) (limit : Int)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[112], [amount]⟩], name)))
    (valid : number amount (-10000) 10000 = some limit)
    (plain : plainName name = true) (found : sources.lookup scope .ordinary [] name = .text value) :
    expandWithoutScratch sources scope flags (braces key) = pad limit (cString value) sources.width := by
  have hq : name.head? ≠ some 63 := by simp_all [plainName, Bool.and_eq_true]
  have ht : containsTemplate name = false := by simp_all [plainName, Bool.and_eq_true]
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time,
    replace_single _ _ _ _ _ _ _ _ _ parsed]
  cases result : pad limit (cString value) sources.width <;>
    simp [baseValue, ordinaryBase, collect, Settings.has, hq, ht, lookupValue, found, valueText,
      bind, Except.bind, pure, Except.pure, Except.map, postprocess, rescanFlags, valid, result, trim]

theorem expand_pad_lookup (sources : Given σ) (scope : σ) (flags : Flags)
    (key name value amount : Bytes) (limit : Int) (total : Nat)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[112], [amount]⟩], name)))
    (valid : number amount (-10000) 10000 = some limit)
    (plain : plainName name = true) (found : sources.lookup scope .ordinary [] name = .text value)
    (known : unitsWidth sources.width (decode (cString value)) = .ok total)
    (fits : total < 4294967296) (limitFits : limit.natAbs < 4294967296) :
    let spaces := List.replicate (limit.natAbs - total) 32
    expand sources scope flags (braces key) = .ok (if limit > 0 then cString value ++ spaces
      else spaces ++ cString value) ∧
    (expand sources scope flags (braces key) >>= cstrWidth sources.width) = .ok (max limit.natAbs total) := by
  let text := cString value
  let output := if limit > 0 then text ++ List.replicate (limit.natAbs - total) 32
    else List.replicate (limit.natAbs - total) 32 ++ text
  have padded : pad limit text sources.width = .ok output := by
    by_cases zero : limit = 0
    · simp [pad, zero, output, Pure.pure, Except.pure]
    · have tested : (limit == 0) = false := by simpa using zero
      simp [pad, tested, cstrWidth, known, Except.map, Nat.mod_eq_of_lt fits, output, text,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
  have full : expand sources scope flags (braces key) = .ok output := by
    apply expand_of_core_ok
    rw [expand_pad_lookup_result sources scope flags key name value amount limit frame time parsed valid plain found]
    exact padded
  refine ⟨full, ?_⟩
  rw [full, ← padded]
  exact pad_width _ _ _ _ known fits limitFits

theorem expand_trim_lookup_ascii (sources : Given σ) (scope : σ) (flags : Flags)
    (key name value amount marker : Bytes) (limit : Int)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[61], [amount, marker]⟩], name)))
    (valid : number amount (-10000) 10000 = some limit)
    (plain : plainName name = true) (found : sources.lookup scope .ordinary [] name = .text value)
    (cells : SingleCellText (cString value)) (fits : (cString value).length < 4294967296) :
    expand sources scope flags (braces key) = .ok
      (if limit = 0 ∨ (cString value).length ≤ limit.natAbs then cString value
       else if limit > 0 then (cString value).take limit.natAbs ++ marker
       else marker ++ (cString value).drop ((cString value).length - limit.natAbs)) := by
  apply expand_of_core_ok
  rw [expand_trim_lookup_result sources scope flags key name value amount marker limit frame time parsed valid plain found]
  exact trim_singleCell _ _ _ cells fits sources.width

theorem expand_pad_lookup_ascii (sources : Given σ) (scope : σ) (flags : Flags)
    (key name value amount : Bytes) (limit : Int)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[112], [amount]⟩], name)))
    (valid : number amount (-10000) 10000 = some limit)
    (plain : plainName name = true) (found : sources.lookup scope .ordinary [] name = .text value)
    (printable : ∀ byte ∈ cString value, asciiPrintable byte = true)
    (fits : (cString value).length < 4294967296) :
    expand sources scope flags (braces key) = .ok
      (if limit > 0 then cString value ++ List.replicate (limit.natAbs - (cString value).length) 32
       else List.replicate (limit.natAbs - (cString value).length) 32 ++ cString value) := by
  apply expand_of_core_ok
  rw [expand_pad_lookup_result sources scope flags key name value amount limit frame time parsed valid plain found]
  exact pad_printable _ _ printable fits sources.width

theorem referenceWidths_valid : ValidWidths referenceWidths := by
  intro point
  refine ⟨referenceWidth point, rfl, ?_⟩
  unfold referenceWidth
  split
  · split <;> decide
  · decide

theorem unitsWidth_total_bound {widths : Widths} (available : ValidWidths widths)
    (units : List Utf8Unit) : ∃ width, unitsWidth widths units = .ok width ∧ width ≤ 2 * units.length := by
  induction units with
  | nil => exact ⟨0, rfl, by decide⟩
  | cons unit rest ih =>
    obtain ⟨cells, hw, hc⟩ := unitWidth_total_le available unit
    obtain ⟨width, hr, bound⟩ := ih
    refine ⟨cells + width, ?_, ?_⟩
    · simp [unitsWidth_cons, hw, hr, Bind.bind, Except.bind, Pure.pure, Except.pure]
    · simp only [List.length_cons]
      omega

theorem expand_trim_lookup_available (sources : Given σ) (scope : σ) (flags : Flags)
    (key name value amount marker : Bytes) (limit : Int)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[61], [amount, marker]⟩], name)))
    (valid : number amount (-10000) 10000 = some limit)
    (plain : plainName name = true) (found : sources.lookup scope .ordinary [] name = .text value)
    (units : TrimText (cString value)) (available : ValidWidths sources.width)
    (fits : 2 * (decode (cString value)).length < 4294967296) (enabled : limit ≠ 0) :
    ∃ k measured,
      let retained := if limit > 0 then (decode (cString value)).take k else (decode (cString value)).drop k
      let kept := retained.flatMap Utf8Unit.raw
      expand sources scope flags (braces key) = .ok (if kept == cString value then kept
        else if limit > 0 then kept ++ marker else marker ++ kept) ∧
      unitsWidth sources.width retained = .ok measured ∧ measured ≤ limit.natAbs := by
  obtain ⟨width, known, bound⟩ := unitsWidth_total_bound available (decode (cString value))
  exact expand_trim_lookup sources scope flags key name value amount marker limit width frame time
    parsed valid plain found units known (by omega) enabled

theorem expand_pad_lookup_available (sources : Given σ) (scope : σ) (flags : Flags)
    (key name value amount : Bytes) (limit : Int)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[112], [amount]⟩], name)))
    (valid : number amount (-10000) 10000 = some limit)
    (plain : plainName name = true) (found : sources.lookup scope .ordinary [] name = .text value)
    (available : ValidWidths sources.width)
    (fits : 2 * (decode (cString value)).length < 4294967296) (limitFits : limit.natAbs < 4294967296) :
    ∃ width, unitsWidth sources.width (decode (cString value)) = .ok width ∧
      let spaces := List.replicate (limit.natAbs - width) 32
      expand sources scope flags (braces key) = .ok (if limit > 0 then cString value ++ spaces
        else spaces ++ cString value) ∧
      (expand sources scope flags (braces key) >>= cstrWidth sources.width) = .ok (max limit.natAbs width) := by
  obtain ⟨width, known, bound⟩ := unitsWidth_total_bound available (decode (cString value))
  exact ⟨width, known, expand_pad_lookup sources scope flags key name value amount limit width frame time
    parsed valid plain found known (by omega) limitFits⟩

def Utf8Multibyte (lead : UInt8) (bytes : Bytes) (point : Nat) : Prop :=
  ∃ size leadBase minimum,
    ((size = 2 ∧ leadBase = 192 ∧ minimum = 128 ∧ 194 ≤ lead.toNat ∧ lead.toNat ≤ 223) ∨
     (size = 3 ∧ leadBase = 224 ∧ minimum = 2048 ∧ 224 ≤ lead.toNat ∧ lead.toNat ≤ 239) ∨
     (size = 4 ∧ leadBase = 240 ∧ minimum = 65536 ∧ 240 ≤ lead.toNat ∧ lead.toNat ≤ 244)) ∧
    bytes.length = size - 1 ∧ bytes.all continuation = true ∧
    point = bytes.foldl (fun n b => n * 64 + b.toNat - 128) (lead.toNat - leadBase) ∧
    minimum ≤ point ∧ point ≤ 0x10ffff ∧ (point < 0xd800 ∨ 0xdfff < point)

theorem decode_multibyte (lead : UInt8) (encoded suffix : Bytes) (point : Nat)
    (valid : Utf8Multibyte lead encoded point) :
    utf8First lead (encoded ++ suffix) = (⟨lead :: encoded, some point⟩, encoded.length) ∧
    decode (lead :: encoded ++ suffix) = ⟨lead :: encoded, some point⟩ :: decode suffix := by
  obtain ⟨size, leadBase, minimum, shape, len, continuations, value, lower, _, surrogate⟩ := valid
  have layout : utf8Size lead = size ∧ lead.toNat % 2 ^ (7 - size) = lead.toNat - leadBase ∧
      (if size = 2 then 128 else if size = 3 then 2048 else 65536) = minimum ∧ ¬ lead < 128 := by
    rcases shape with h | h | h <;>
      obtain ⟨rfl, rfl, rfl, lo, hi⟩ := h <;>
      simp only [utf8Size, UInt8.lt_iff_toNat_lt, UInt8.toNat_ofNat] <;>
      split <;> (try split) <;> (try split) <;> simp_all <;> omega
  obtain ⟨sizeEq, payloadEq, minEq, notAscii⟩ := layout
  have positive : size ≠ 0 := by rcases shape with h | h | h <;> simp [h.1]
  have take : (encoded ++ suffix).take (size - 1) = encoded := by simp [← len]
  have result : utf8Point lead (encoded ++ suffix) = some point := by
    simp [utf8Point, sizeEq, positive, take, len, continuations, payloadEq, ← value, minEq,
      Nat.not_lt_of_ge lower, show ¬(0xd800 ≤ point ∧ point ≤ 0xdfff) by omega]
  have first : utf8First lead (encoded ++ suffix) = (⟨lead :: encoded, some point⟩, encoded.length) := by
    simp [utf8First, notAscii, result, sizeEq, take, len]
  refine ⟨first, ?_⟩
  rw [decode.eq_def]
  simp [first]

theorem trim_all_inputs (widths : Widths) (limit : Int) (marker input : Bytes) :
    trim limit marker input widths =
      if limit = 0 then .ok input else
        (if limit > 0 then trimPrefix limit.toNat input widths else do
          let width ← displayWidth input 0 widths
          if width ≤ limit.natAbs then return input
          trimSuffix (width - limit.natAbs) input widths).map fun retained =>
            if retained = input then retained
            else if limit > 0 then retained ++ marker else marker ++ retained := by
  by_cases disabled : limit = 0
  · simp [trim, disabled, Pure.pure, Except.pure]
  · by_cases positive : 0 < limit
    · cases output : trimPrefix limit.toNat input widths <;>
        simp [trim, disabled, positive, output, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure] <;>
          split <;> rfl
    · cases measured : displayWidth input 0 widths with
      | error reason =>
        simp [trim, disabled, positive, measured, Bind.bind, Except.bind, Except.map]
      | ok width =>
        by_cases short : width ≤ limit.natAbs
        · simp [trim, disabled, positive, measured, short, Bind.bind, Except.bind, Except.map,
            Pure.pure, Except.pure]
        · cases output : trimSuffix (width - limit.natAbs) input widths <;>
            simp [trim, disabled, positive, measured, short, output, Bind.bind, Except.bind,
              Except.map, Pure.pure, Except.pure] <;>
            split <;> rfl

example : trim 0 [] [97, 98] = .ok [97, 98] := by decide +kernel

example : trim 1 [69, 78, 68] [97, 98] = .ok [97, 69, 78, 68] := by decide +kernel

example : trim 2 [] [97, 1, 98] = .ok [97, 98] ∧
    trim 2 [] [97, 128, 98] = .ok [97, 98] ∧ trim 1 [] [35, 35, 35, 97] = .ok [35, 35] :=
  by decide +kernel

end Tmuxspec.Format
