import Tmuxspec.Format.Binary64Thm

namespace Tmuxspec.Format.Binary64

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def digitByte (value : Char) : UInt8 := value.val.toUInt8

def digitBytes (value : Nat) : Bytes := (Nat.toDigits 10 value).map digitByte

def decimalValue (input : Bytes) : Nat :=
  input.foldl (fun n b => n * 10 + digitValue b) 0

def DecimalBytes (input : Bytes) : Prop := ∀ b ∈ input, decimalDigit b = true

theorem digitByte_toNat {c : Char} (digit : c.isDigit) : (digitByte c).toNat = c.toNat := by
  have bound := (Char.isDigit_iff_toNat.mp digit).2
  change c.toNat ≤ 57 at bound
  rw [digitByte, UInt32.toNat_toUInt8]
  exact Nat.mod_eq_of_lt (by change c.toNat < 256; omega)

theorem digitByte_decimal {c : Char} (digit : c.isDigit) : decimalDigit (digitByte c) = true := by
  have bound := Char.isDigit_iff_toNat.mp digit
  simpa [decimalDigit, UInt8.le_iff_toNat_le, digitByte_toNat digit] using bound

theorem digitBytes_decimal (value : Nat) : DecimalBytes (digitBytes value) := by
  intro b member
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp member
  exact digitByte_decimal (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc)

theorem digitBytes_nonempty (value : Nat) : digitBytes value ≠ [] := by
  simpa [digitBytes] using (Nat.toDigits_ne_nil : Nat.toDigits 10 value ≠ [])

theorem ascii_digit_encoding (chars : List Char) (digits : ∀ c ∈ chars, c.isDigit) :
    chars.utf8Encode.data.toList = chars.map digitByte := by
  induction chars with
  | nil => rfl
  | cons c tail ih =>
    have bound := (Char.isDigit_iff_toNat.mp (digits c (by simp))).2
    change c.toNat ≤ 57 at bound
    have size : c.utf8Size = 1 := by
      have small : c.val ≤ 127 := by
        rw [UInt32.le_iff_toNat_le]
        change c.toNat ≤ 127
        omega
      simp [Char.utf8Size, small]
    rw [List.utf8Encode_cons, ByteArray.toList_data_append, List.utf8Encode_singleton,
      String.utf8EncodeChar_eq_singleton size, ih (fun c hc => digits c (by simp [hc]))]
    simp [digitByte]

theorem decimal_digitBytes (value : Nat) : decimal (Int.ofNat value) = digitBytes value := by
  change (Tmuxspec.Parse.bytes value.repr) = _
  rw [Nat.repr_eq_ofList_toDigits]
  simp only [Tmuxspec.Parse.bytes, String.toUTF8_eq_toByteArray,
    String.toByteArray_ofList, digitBytes]
  apply ascii_digit_encoding
  intro c hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem digit_fold (chars : List Char) (init : Nat) (digits : ∀ c ∈ chars, c.isDigit) :
    (chars.map digitByte).foldl (fun n b => n * 10 + digitValue b) init =
      Nat.ofDigitChars 10 chars init := by
  induction chars generalizing init with
  | nil => rfl
  | cons c tail ih =>
    have good := digits c (by simp)
    have le : digitByte c ≤ 57 := by
      rw [UInt8.le_iff_toNat_le, digitByte_toNat good]
      exact (Char.isDigit_iff_toNat.mp good).2
    have value : digitValue (digitByte c) = c.toNat - 48 := by
      simp [digitValue, le, digitByte_toNat good]
    rw [List.map_cons, List.foldl_cons, value, Nat.ofDigitChars_cons, Nat.mul_comm init]
    exact ih _ (fun c hc => digits c (by simp [hc]))

theorem decimalValue_digitBytes (value : Nat) : decimalValue (digitBytes value) = value := by
  rw [decimalValue, digitBytes, digit_fold]
  · simp
  · intro c hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem takeDecimalBytes (input : Bytes) (digits : DecimalBytes input) :
    input.takeWhile decimalDigit = input := by
  simpa using (List.takeWhile_append_of_pos (l₁ := input) (l₂ := []) (fun b hb => digits b hb))

theorem read_fixed_decimal (sign : Bool) (whole fraction : Bytes)
    (wholeDigits : DecimalBytes whole) (fractionDigits : DecimalBytes fraction)
    (nonempty : whole ≠ []) :
    readLiteral sign 10 decimalDigit 101 (whole ++ 46 :: fraction) =
      some (⟨sign, decimalValue whole * 10 ^ fraction.length + decimalValue fraction, 10,
        -Int.ofNat fraction.length⟩, []) := by
  have lead : (whole ++ 46 :: fraction).takeWhile decimalDigit = whole := by
    rw [List.takeWhile_append_of_pos (fun b hb => wholeDigits b hb)]
    simp [decimalDigit]
  have length : whole.length ≠ 0 := by simpa using nonempty
  simp [readLiteral, readDigits, lead, takeDecimalBytes fraction fractionDigits,
    readExponent, decimalValue, length, Option.bind]

theorem decimal_byte_range {b : UInt8} (good : decimalDigit b = true) :
    48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  simpa [decimalDigit, UInt8.le_iff_toNat_le] using good

theorem decimal_field_range (whole fraction : Bytes)
    (wholeDigits : DecimalBytes whole) (fractionDigits : DecimalBytes fraction) :
    ∀ b ∈ whole ++ 46 :: fraction, 46 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  intro b h
  rcases List.mem_append.mp h with h | h
  · have := decimal_byte_range (wholeDigits b h)
    omega
  · rcases List.mem_cons.mp h with rfl | h
    · decide
    · have := decimal_byte_range (fractionDigits b h)
      omega

theorem parse_fixed_decimal (sign : Bool) (whole fraction : Bytes)
    (wholeDigits : DecimalBytes whole) (fractionDigits : DecimalBytes fraction)
    (nonempty : whole ≠ []) :
    parse ((if sign then [45] else []) ++ (whole ++ 46 :: fraction)) =
      some (roundLiteral ⟨sign,
        decimalValue whole * 10 ^ fraction.length + decimalValue fraction, 10, -Int.ofNat fraction.length⟩) := by
  let body := whole ++ 46 :: fraction
  have bodyRange := decimal_field_range whole fraction wholeDigits fractionDigits
  have readBody := read_fixed_decimal sign whole fraction wholeDigits fractionDigits nonempty
  let text : Bytes := (if sign then [45] else []) ++ body
  have nonzero : ∀ b ∈ text, b != 0 := by
    intro b mem
    have range : 45 ≤ b.toNat := by
      rcases List.mem_append.mp mem with h | h
      · cases sign <;> simp_all
      · have := (bodyRange b h).1
        omega
    by_cases eq : b = 0
    · simp [eq] at range
    · simp [eq]
  have string : cString text = text := by
    simpa [cString] using
      (List.takeWhile_append_of_pos (p := fun b : UInt8 => b != 0) (l₂ := []) nonzero)
  have lower : body.map Tmuxspec.Options.Colour.asciiLower = body := by
    calc
      _ = body.map id := by
        apply List.map_congr_left
        intro b hb
        have large : ¬ (65 : UInt8) ≤ b := by
          rw [UInt8.le_iff_toNat_le]
          change ¬ 65 ≤ b.toNat
          have := (bodyRange b hb).2
          omega
        simp [Tmuxspec.Options.Colour.asciiLower, large]
      _ = _ := List.map_id _
  have signedRead : readSign (text.dropWhile spaces) = (sign, body) := by
    cases whole with
    | nil => contradiction
    | cons first tail =>
      have bounds := decimal_byte_range (wholeDigits first (by simp))
      have notBlank : first ≠ 32 := by
        intro h
        simp [h] at bounds
      have notControl : ¬ first ≤ 13 := by
        rw [UInt8.le_iff_toNat_le]
        change ¬ first.toNat ≤ 13
        omega
      have noSpace : spaces first = false := by simp [spaces, notBlank, notControl]
      have minusSpace : spaces 45 = false := by decide
      have noPlus : first ≠ 43 := by
        intro h
        simp [h] at bounds
      have noMinus : first ≠ 45 := by
        intro h
        simp [h] at bounds
      cases sign <;> simp [text, body, List.dropWhile_cons, readSign, noSpace, minusSpace, noPlus, noMinus]
  have beyond {n : Nat} {marker : Bytes} {b : UInt8} (member : b ∈ marker) (high : 57 < b.toNat) :
      body.take n ≠ marker := by
    intro eq
    rw [← eq] at member
    have := (bodyRange b (List.mem_of_mem_take member)).2
    omega
  have hex : body.take 2 ≠ [48, 120] := beyond (b := 120) (by simp) (by decide)
  have inf : body.take 3 ≠ [105, 110, 102] := beyond (b := 105) (by simp) (by decide)
  have nan : body.take 3 ≠ [110, 97, 110] := beyond (b := 110) (by simp) (by decide)
  change parse text = _
  simp [parse, strtod, string, signedRead, lower, hex, inf, nan,
    show readLiteral sign 10 decimalDigit 101 body = _ from readBody, Option.orElse]

theorem decimalValue_left_zeros (value pad : Nat) :
    decimalValue (List.replicate pad 48 ++ digitBytes value) = value := by
  have zeros : (List.replicate pad (48 : UInt8)).foldl (fun n b => n * 10 + digitValue b) 0 = 0 := by
    induction pad with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, digitValue] using ih
  unfold decimalValue
  rw [List.foldl_append, zeros]
  exact decimalValue_digitBytes value

theorem fixedMagnitude_fields (precision rounded : Nat) (positive : 0 < precision) :
    ∃ whole fraction, fixedMagnitude precision rounded = whole ++ 46 :: fraction ∧
      DecimalBytes whole ∧ DecimalBytes fraction ∧ whole ≠ [] ∧ fraction.length = precision ∧
      decimalValue whole * 10 ^ precision + decimalValue fraction = rounded := by
  let scale := 10 ^ precision
  let leading := digitBytes (rounded / scale)
  let trailing := digitBytes (rounded % scale)
  let padding := precision - trailing.length
  let fraction := List.replicate padding 48 ++ trailing
  have scalePositive : 0 < scale := Nat.pow_pos (by decide)
  have length : trailing.length ≤ precision := by
    simp only [trailing, digitBytes, List.length_map]
    exact (Nat.length_toDigits_le_iff (by decide) positive).mpr (Nat.mod_lt _ scalePositive)
  have exactLength : fraction.length = precision := by
    simp [fraction, padding]
    omega
  have everyDigit : DecimalBytes fraction := by
    intro b hp
    rcases List.mem_append.mp hp with pad | rest
    · rw [List.eq_of_mem_replicate pad]
      decide
    · exact digitBytes_decimal _ b rest
  have leadingValue : decimalValue leading = rounded / scale := decimalValue_digitBytes _
  have fractionValue : decimalValue fraction = rounded % scale := decimalValue_left_zeros _ _
  have total : decimalValue leading * 10 ^ fraction.length + decimalValue fraction = rounded := by
    rw [leadingValue, fractionValue, exactLength]
    rw [Nat.add_comm]
    exact Nat.mod_add_div' _ _
  have format : fixedMagnitude precision rounded = leading ++ 46 :: fraction := by
    simp only [fixedMagnitude, beq_iff_eq, Nat.ne_of_gt positive, ite_false, decimalPad,
      decimal_digitBytes, leading, scale, fraction, padding, trailing, List.append_assoc]
    rfl
  exact ⟨leading, fraction, format, digitBytes_decimal _, everyDigit, digitBytes_nonempty _,
    exactLength, by simpa only [exactLength] using total⟩

theorem parse_fixedMagnitude (sign : Bool) (precision rounded : Nat) (positive : 0 < precision) :
    parse ((if sign then [45] else []) ++ fixedMagnitude precision rounded) =
      some (roundLiteral ⟨sign, rounded, 10, -Int.ofNat precision⟩) := by
  obtain ⟨whole, frac, format, wd, fd, nonempty, len, value⟩ :=
    fixedMagnitude_fields precision rounded positive
  rw [format, parse_fixed_decimal sign whole frac wd fd nonempty, len, value]

theorem print_finite_bytes (sign : Bool) (shift significand precision : Nat) :
    print precision (.finite sign shift significand) =
      (if sign then [45] else []) ++
        fixedMagnitude precision (roundEven ((significand <<< shift) * 10 ^ precision) denominator) :=
  rfl

theorem print_exact (sign : Bool) (shift significand precision : Nat) :
    ∃ whole fraction, DecimalBytes whole ∧ DecimalBytes fraction ∧
      whole ≠ [] ∧ fraction.length = precision ∧
      print precision (.finite sign shift significand) =
        (if sign then [45] else []) ++ whole ++ (if precision = 0 then [] else 46 :: fraction) ∧
      let scaled := (significand <<< shift) * 10 ^ precision
      let printed := decimalValue whole * 10 ^ precision + decimalValue fraction
      (∀ candidate, distance scaled (denominator * printed) ≤ distance scaled (denominator * candidate)) ∧
      (denominator = 2 * (scaled % denominator) → printed % 2 = 0) := by
  let scaled := (significand <<< shift) * 10 ^ precision
  let rounded := roundEven scaled denominator
  have fields : ∃ whole fraction, DecimalBytes whole ∧ DecimalBytes fraction ∧ whole ≠ [] ∧
      fraction.length = precision ∧
      fixedMagnitude precision rounded = whole ++ (if precision = 0 then [] else 46 :: fraction) ∧
      decimalValue whole * 10 ^ precision + decimalValue fraction = rounded := by
    by_cases empty : precision = 0
    · subst precision
      refine ⟨digitBytes rounded, [], digitBytes_decimal _, by simp [DecimalBytes], digitBytes_nonempty _,
        rfl, ?_, ?_⟩
      · simp [fixedMagnitude]
        exact decimal_digitBytes _
      · rw [decimalValue_digitBytes]
        simp [decimalValue]
    · obtain ⟨w, f, format, wd, fd, nonempty, len, val⟩ :=
        fixedMagnitude_fields precision rounded (Nat.pos_of_ne_zero empty)
      exact ⟨w, f, wd, fd, nonempty, len, by simp [format, empty], val⟩
  obtain ⟨w, f, wd, fd, nonempty, len, bytesEq, val⟩ := fields
  refine ⟨w, f, wd, fd, nonempty, len, ?_, ?_⟩
  · change (if sign then [45] else []) ++ fixedMagnitude precision rounded = _
    rw [bytesEq, List.append_assoc]
  · change (∀ candidate, distance scaled (denominator * _) ≤ distance scaled (denominator * candidate)) ∧ _
    simp only [val]
    exact ⟨fun c => round_grid_nearest _ _ c (Nat.two_pow_pos _), round_ties_even _ _⟩

theorem round_underflow (sign : Bool) (num den : Nat) (small : 2 * (num <<< 1074) < den) :
    round sign num den = zero sign := by
  let scaled := num <<< 1074
  have below : scaled < den := by omega
  have noShift : quantizationShift num den = 0 := by
    change (scaled / den).log2 - 52 = 0
    simp [Nat.div_eq_of_lt below]
  have rounded : roundEven scaled den = 0 := by
    simp [roundEven, Nat.div_eq_of_lt below, Nat.mod_eq_of_lt below,
      show ¬ den < 2 * scaled by omega, show den ≠ 2 * scaled by omega]
  change roundEven (num <<< 1074) den = 0 at rounded
  by_cases zeroNum : num = 0
  · simp [round, zeroNum]
  · simp [round, zeroNum, noShift, rounded, zero]

theorem round_overflow (sign : Bool) (num den : Nat) (positive : 0 < den)
    (large : den * 2 ^ 2098 ≤ num <<< 1074) :
    round sign num den = .infinity sign := by
  let scaled := num <<< 1074
  have bound : 2 ^ 2098 ≤ scaled / den :=
    (Nat.le_div_iff_mul_le positive).mpr (by simpa [Nat.mul_comm] using large)
  have largeInteger : scaled / den ≠ 0 := fun h => by
    rw [h] at bound
    exact Nat.not_le_of_gt (Nat.two_pow_pos 2098) bound
  have high : 2045 < quantizationShift num den := by
    have floor := (Nat.le_log2 largeInteger).mpr bound
    change 2045 < (scaled / den).log2 - 52
    omega
  have zeroNum : num ≠ 0 := by
    intro h
    subst num
    exact largeInteger (by simp [scaled])
  simp [round, high, zeroNum]

theorem roundLiteral_exact (sign : Bool) (magnitude radix : Nat) (exponent : Int) (base : 2 ≤ radix) :
    roundLiteral ⟨sign, magnitude, radix, exponent⟩ =
      if exponent < 0 then round sign magnitude (radix ^ exponent.natAbs)
      else round sign (magnitude * radix ^ exponent.toNat) 1 := by
  by_cases noNumber : magnitude = 0
  · simp [roundLiteral, noNumber, round]
  · have positive := Nat.pos_of_ne_zero noNumber
    by_cases high : exponent > 1024
    · have nonnegative : ¬exponent < 0 := by omega
      have exp : 1024 ≤ exponent.toNat := by omega
      simp only [roundLiteral, beq_iff_eq, noNumber, if_false, if_pos high, if_neg nonnegative]
      symm
      apply round_overflow sign _ 1 (by decide)
      simp only [Nat.one_mul, Nat.shiftLeft_eq]
      calc
        2 ^ 2098 = 2 ^ 1024 * 2 ^ 1074 := (Nat.pow_add 2 1024 1074)
        _ ≤ 2 ^ exponent.toNat * 2 ^ 1074 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two exp)
        _ ≤ radix ^ exponent.toNat * 2 ^ 1074 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left base _)
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ positive)
    · by_cases low : exponent < -((magnitude.log2 : Int) + 1076)
      · have negative : exponent < 0 := by omega
        have exp : magnitude.log2 + 1076 ≤ exponent.natAbs := by omega
        change (if magnitude == 0 then zero sign
          else if exponent > 1024 then .infinity sign
          else if exponent < -((magnitude.log2 : Int) + 1076) then zero sign
          else if exponent < 0 then round sign magnitude (radix ^ exponent.natAbs)
          else round sign (magnitude * radix ^ exponent.toNat) 1) = _
        simp only [beq_iff_eq, noNumber, if_false, if_neg high, if_pos low, if_pos negative]
        symm
        apply round_underflow
        rw [Nat.shiftLeft_eq]
        calc
          2 * (magnitude * 2 ^ 1074) = magnitude * 2 ^ 1075 := by
            rw [Nat.pow_succ 2 1074]
            ac_rfl
          _ < 2 ^ (magnitude.log2 + 1) * 2 ^ 1075 :=
            (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).mpr Nat.lt_log2_self
          _ = 2 ^ (magnitude.log2 + 1076) := by rw [← Nat.pow_add]
          _ ≤ 2 ^ exponent.natAbs := Nat.pow_le_pow_right Nat.zero_lt_two exp
          _ ≤ _ := Nat.pow_le_pow_left base _
      · unfold roundLiteral
        simp only [beq_iff_eq, noNumber, if_false]
        rw [if_neg high]
        exact if_neg low

def literalRatio (literal : Literal) : Binary64 :=
  if literal.exponent < 0 then
    round literal.negative literal.magnitude (literal.radix ^ literal.exponent.natAbs)
  else round literal.negative (literal.magnitude * literal.radix ^ literal.exponent.toNat) 1

theorem readLiteral_radix (sign : Bool) (base : Nat) (digit : UInt8 → Bool) (marker : UInt8)
    (input rest : Bytes) (lit : Literal)
    (read : readLiteral sign base digit marker input = some (lit, rest)) :
    2 ≤ lit.radix := by
  cases whole : readDigits input base digit with
  | mk w lengths =>
    obtain ⟨wlen, tail⟩ := lengths
    cases fraction : (if tail.head? == some 46 then readDigits tail.tail base digit else (0, 0, tail)) with
    | mk f lengths =>
      obtain ⟨flen, rest'⟩ := lengths
      cases exponent : readExponent marker rest' with
      | mk exp remaining =>
        have fractionEq : (if tail.head? = some 46 then readDigits tail.tail base digit else (0, 0, tail)) =
            (f, flen, rest') := by simpa only [beq_iff_eq] using fraction
        unfold readLiteral at read
        simp only [whole, beq_iff_eq, fractionEq, exponent] at read
        by_cases noNumber : wlen = 0 ∧ flen = 0
        · simp [noNumber, failure, Option.bind] at read
        · by_cases hex : base = 16
          · simp [noNumber, hex, Option.bind, Pure.pure, Option.some.injEq] at read
            rw [← read.1]
            exact Nat.le_refl 2
          · simp [noNumber, hex, Option.bind, Pure.pure, Option.some.injEq] at read
            rw [← read.1]
            exact (by decide : 2 ≤ 10)

theorem strtod_cases (input : Bytes) :
    let original := cString input
    let (sign, raw) := readSign (original.dropWhile spaces)
    let lower := raw.map Tmuxspec.Options.Colour.asciiLower
    let hexadecimal := if lower.take 2 = [48, 120] then
        readLiteral sign 16 hexDigit 112 (lower.drop 2) else none
    let count := fun used => original.length - (raw.drop used).length
    let convert := fun (lit, tail) => (literalRatio lit, count (lower.length - tail.length))
    ((strtod input).1, original.length - (strtod input).2.length) =
      if lower.take 3 = [105, 110, 102] then
        (.infinity sign, count (if lower.take 8 = [105,110,102,105,110,105,116,121] then 8 else 3))
      else if lower.take 3 = [110, 97, 110] then
        let (payload, tail) := nanSuffix (lower.drop 3)
        (.nan sign payload, count (lower.length - tail.length))
      else match hexadecimal with
      | some parsed => convert parsed
      | none => match readLiteral sign 10 decimalDigit 101 lower with
        | some parsed => convert parsed
        | none => (zero, 0) := by
  cases signedInput : readSign ((cString input).dropWhile spaces) with
  | mk sign raw =>
    let lower := raw.map Tmuxspec.Options.Colour.asciiLower
    by_cases inf : lower.take 3 = [105, 110, 102]
    · simp [strtod, signedInput, inf, lower, show bytes "infinity" =
        [105,110,102,105,110,105,116,121] by decide +kernel]
    · by_cases nan : lower.take 3 = [110, 97, 110]
      · cases suffix : nanSuffix (lower.drop 3)
        simp [strtod, signedInput, inf, nan, lower, suffix]
      · let hex := if lower.take 2 = [48, 120] then
          readLiteral sign 16 hexDigit 112 (lower.drop 2) else none
        cases hexadecimal : hex with
        | none =>
          dsimp only [hex, lower] at hexadecimal
          cases dec : readLiteral sign 10 decimalDigit 101 lower with
          | none => simp [strtod, signedInput, inf, nan, lower, hexadecimal, dec]
          | some parsed =>
            obtain ⟨lit, tail⟩ := parsed
            have radix := readLiteral_radix _ _ _ _ _ _ _ dec
            cases lit
            simp [strtod, signedInput, inf, nan, lower, hexadecimal, dec,
              literalRatio, roundLiteral_exact _ _ _ _ radix]
        | some parsed =>
          obtain ⟨lit, tail⟩ := parsed
          have read : readLiteral sign 16 hexDigit 112 (lower.drop 2) = some (lit, tail) := by
            unfold hex at hexadecimal
            split at hexadecimal <;> simp_all
          have radix := readLiteral_radix _ _ _ _ _ _ _ read
          dsimp only [hex, lower] at hexadecimal
          cases lit
          simp [strtod, signedInput, inf, nan, lower, hexadecimal,
            literalRatio, roundLiteral_exact _ _ _ _ radix]

theorem strtod_rest (input : Bytes) :
    (cString input).drop ((cString input).length - (strtod input).2.length) = (strtod input).2 := by
  have signSuffix (raw : Bytes) : (readSign raw).2 <:+ raw := by
    unfold readSign
    split
    · cases raw <;> simp
    · split
      · cases raw <;> simp
      · simp
  have leftover : (strtod input).2 <:+ cString input := by
    cases signedInput : readSign ((cString input).dropWhile spaces) with
    | mk sign raw =>
      have suffix : raw <:+ cString input := by
        have signedSuffix := signSuffix ((cString input).dropWhile spaces)
        rw [signedInput] at signedSuffix
        exact signedSuffix.trans (List.dropWhile_suffix _)
      simp only [strtod, signedInput]
      split
      · simp
      · exact (List.drop_suffix _ _).trans suffix
  have joined := List.suffix_iff_eq_append.mp leftover
  let consumed := (cString input).length - (strtod input).2.length
  have prefixLen : ((cString input).take consumed).length = consumed :=
    List.length_take_of_le (Nat.sub_le _ _)
  calc
    _ = (((cString input).take consumed) ++ (strtod input).2).drop consumed :=
      congrArg (List.drop consumed) joined.symm
    _ = _ := by simpa only [prefixLen] using
      (List.drop_left (l₁ := (cString input).take consumed) (l₂ := (strtod input).2))

theorem strtod_decimal_exact (input tail : Bytes) (sign : Bool) (magnitude : Nat) (exponent : Int)
    (decimal : readLiteral (readSign ((cString input).dropWhile spaces)).1 10 decimalDigit 101
      ((readSign ((cString input).dropWhile spaces)).2.map Tmuxspec.Options.Colour.asciiLower) =
      some (⟨sign, magnitude, 10, exponent⟩, tail))
    (ordinary : let raw := ((readSign ((cString input).dropWhile spaces)).2.map
        Tmuxspec.Options.Colour.asciiLower)
      raw.take 2 ≠ [48, 120] ∧ raw.take 3 ≠ [105, 110, 102] ∧ raw.take 3 ≠ [110, 97, 110]) :
    (strtod input).1 =
      if exponent < 0 then round sign magnitude (10 ^ exponent.natAbs)
      else round sign (magnitude * 10 ^ exponent.toNat) 1 := by
  rw [strtod_correct input tail _ decimal ordinary, roundLiteral_exact sign magnitude 10 _ (by decide)]

theorem round_finite_canonical (sign : Bool) (num den : Nat) (positive : 0 < den)
    (noOverflow : round sign num den ≠ .infinity sign) :
    ∃ shift mant, round sign num den = .finite sign shift mant ∧
      shift ≤ 2045 ∧ mant < 2 ^ 53 ∧ (shift = 0 ∨ 2 ^ 52 ≤ mant) := by
  by_cases noNumber : num = 0
  · exact ⟨0, 0, by simp [round, noNumber, zero], by decide, by decide, Or.inl rfl⟩
  · let shift := quantizationShift num den
    let mant := roundEven (num <<< 1074) (den <<< shift)
    have packed : round sign num den = if 2045 < shift then .infinity sign
      else if mant = 2 ^ 53 then
        if shift = 2045 then .infinity sign else .finite sign (shift + 1) (2 ^ 52)
      else .finite sign shift mant := by
        simp only [round, beq_iff_eq, noNumber, ite_false]
        rfl
    have shiftRange : shift ≤ 2045 := by
      by_cases outside : 2045 < shift
      · exact (noOverflow (packed.trans (if_pos outside))).elim
      · exact Nat.le_of_not_gt outside
    rw [if_neg (Nat.not_lt_of_ge shiftRange)] at packed
    by_cases carry : mant = 2 ^ 53
    · rw [if_pos carry] at packed
      have top : shift ≠ 2045 := fun h => noOverflow (packed.trans (if_pos h))
      rw [if_neg top] at packed
      exact ⟨_, _, packed, by omega, by decide, Or.inr (Nat.le_refl _)⟩
    · rw [if_neg carry] at packed
      have upper : mant ≤ 2 ^ 53 := roundEven_mantissa_le num den positive
      have lower : shift = 0 ∨ 2 ^ 52 ≤ mant := by
        by_cases zeroShift : shift = 0
        · exact Or.inl zeroShift
        · exact Or.inr (roundEven_mantissa_min num den positive (Nat.pos_of_ne_zero zeroShift))
      exact ⟨_, _, packed, shiftRange, Nat.lt_of_le_of_ne upper carry, lower⟩

theorem scaled_near_unique (x den a b : Nat) (close : 2 * distance x (den * a) < den)
    (nearest : distance x (den * b) ≤ distance x (den * a)) : a = b := by
  rcases Nat.lt_trichotomy a b with below | equal | above
  · have gap : den * a + den ≤ den * b := by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left den (show a + 1 ≤ b from below)
    unfold distance at *
    omega
  · exact equal
  · have gap : den * b + den ≤ den * a := by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left den (show b + 1 ≤ a from above)
    unfold distance at *
    omega

theorem finite_coefficient_below_overflow (shift mant : Nat) (expRange : shift ≤ 2045)
    (mantRange : mant < 2 ^ 53) :
    mant <<< shift < overflowCoefficient := by
  have power : 2 ^ shift ≤ (2 : Nat)^2045 := Nat.pow_le_pow_right (by decide) expRange
  have cutoff : mant * 2 ^ 2045 < overflowCoefficient := by
    unfold overflowCoefficient
    calc
      _ = (2 * mant) * 2 ^ 2044 := by rw [Nat.pow_succ 2 2044]; ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
  rw [Nat.shiftLeft_eq]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ power) cutoff

theorem printed_ratio_roundtrip_324 (sign : Bool) (shift mant precision : Nat)
    (enough : 324 ≤ precision) (expRange : shift ≤ 2045) (mantRange : mant < 2 ^ 53)
    (canonical : shift = 0 ∨ 2 ^ 52 ≤ mant) :
    round sign (roundEven ((mant <<< shift) * 10 ^ precision) denominator) (10 ^ precision) =
      .finite sign shift mant := by
  let d := (10 : Nat)^precision
  let coeff := mant <<< shift
  let a := roundEven (coeff * d) denominator
  let x := a <<< 1074
  have positive : 0 < d := Nat.pow_pos (by decide)
  have denomPositive : 0 < denominator := Nat.two_pow_pos _
  have small : denominator < d := Nat.lt_of_lt_of_le (by decide +kernel : denominator < 10 ^ 324)
    (Nat.pow_le_pow_right (by decide) enough)
  have half := roundEven_half_error (coeff * d) denominator denomPositive
  have conv : distance (coeff * d) (denominator * a) = distance x (d * coeff) := by
    simp only [x, Nat.shiftLeft_eq, denominator]
    unfold distance
    rw [Nat.mul_comm coeff d, Nat.mul_comm (2 ^ 1074) a]
    omega
  rw [conv] at half
  have close : 2 * distance x (d * coeff) < d := Nat.lt_of_le_of_lt half small
  have noOverflow : round sign a d ≠ .infinity sign := by
    intro overflow
    have atEdge := (round_overflow_iff sign a d positive).mp overflow
    change d * overflowCoefficient ≤ x at atEdge
    have coeffBound := finite_coefficient_below_overflow shift mant expRange mantRange
    have far : d * coeff + d ≤ d * overflowCoefficient := by
      simpa only [Nat.mul_succ] using Nat.mul_le_mul_left d coeffBound
    unfold distance at close
    omega
  obtain ⟨es, ma, result, esRange, maRange, normalized⟩ :=
    round_finite_canonical sign a d positive noOverflow
  have nearest := round_nearest sign a d es ma shift mant positive result mantRange
  have coeffEq : coeff = ma <<< es := scaled_near_unique _ _ _ _ close nearest
  have exactCoeff : coeff <<< 1074 = denominator * coeff := by
    rw [Nat.shiftLeft_eq coeff 1074]
    exact Nat.mul_comm _ _
  have original : round sign coeff denominator = .finite sign shift mant :=
    round_represented sign _ _ _ _ denomPositive expRange mantRange canonical exactCoeff
  have same : round sign coeff denominator = .finite sign es ma :=
    round_represented sign _ _ _ _ denomPositive esRange maRange normalized (by
      rw [← coeffEq]
      exact exactCoeff)
  exact result.trans (same.symm.trans original)

theorem print_parse (sign : Bool) (shift mantissa precision : Nat)
    (enough : 324 ≤ precision) (expRange : shift ≤ 2045) (mantRange : mantissa < 2 ^ 53)
    (canonical : shift = 0 ∨ 2 ^ 52 ≤ mantissa) :
    parse (print precision (.finite sign shift mantissa)) = some (.finite sign shift mantissa) := by
  let coefficient := mantissa <<< shift
  let n := roundEven (coefficient * 10 ^ precision) denominator
  change parse ((if sign then [45] else []) ++ fixedMagnitude precision n) = _
  rw [parse_fixedMagnitude sign precision n (by omega)]
  rw [roundLiteral_exact sign n 10 _ (by decide)]
  have negative : -(precision : Int) < 0 := by omega
  change some (if -(precision : Int) < 0 then _ else _) = _
  simp only [if_pos negative, Int.natAbs_neg, Int.natAbs_natCast]
  exact congrArg some (printed_ratio_roundtrip_324 sign shift mantissa precision enough expRange mantRange canonical)

theorem print_parse_minimum (sign : Bool) (precision : Nat) (tooSmall : precision < 324) :
    parse (print precision (.finite sign 0 1)) = some (zero sign) := by
  by_cases empty : precision = 0
  · subst precision
    cases sign <;> decide +kernel
  · let d := (10 : Nat) ^ precision
    have limit : precision ≤ 323 := by omega
    have power : d ≤ (10 : Nat)^323 := Nat.pow_le_pow_right (by decide) limit
    have half : 2 * d ≤ denominator :=
      Nat.le_trans (Nat.mul_le_mul_left 2 power) (by decide +kernel : 2 * 10 ^ 323 ≤ denominator)
    have positive : 0 < d := Nat.pow_pos (by decide)
    have less : d < denominator := Nat.lt_of_lt_of_le (by omega : d < 2 * d) half
    have rounded : roundEven d denominator = 0 := by
      simp [roundEven, Nat.div_eq_of_lt less, Nat.mod_eq_of_lt less, Nat.not_lt_of_ge half]
    rw [print_finite_bytes, Nat.shiftLeft_zero, Nat.one_mul, show 10 ^ precision = d from rfl, rounded,
      parse_fixedMagnitude sign precision 0 (Nat.pos_of_ne_zero empty)]
    simp only [roundLiteral, beq_self_eq_true, ite_true]

theorem print_parse_normalize (sign : Bool) (shift mantissa precision : Nat)
    (enough : 324 ≤ precision) (expRange : shift ≤ 2045) (mantRange : mantissa < 2 ^ 53) :
    parse (print precision (.finite sign shift mantissa)) = some (normalize sign shift mantissa) := by
  obtain ⟨e, m, normalized, validExp, validMant, canonical⟩ :=
    normalize_representable sign shift mantissa expRange mantRange
  have coef := normalize_exact sign shift mantissa
  rw [normalized] at coef
  have eq : m <<< e = mantissa <<< shift := by
    have same := Option.some.inj coef
    cases sign <;> simp only [signed, Bool.false_eq_true, ite_false, ite_true, Int.neg_inj] at same <;>
      exact Int.ofNat_inj.mp same
  have printed : print precision (.finite sign shift mantissa) = print precision (.finite sign e m) := by
    change (if sign then [45] else []) ++
      fixedMagnitude precision (roundEven ((mantissa <<< shift) * 10 ^ precision) denominator) =
      (if sign then [45] else []) ++ fixedMagnitude precision
        (roundEven ((m <<< e) * 10 ^ precision) denominator)
    rw [eq]
  rw [printed, normalized]
  exact print_parse sign e m precision enough validExp validMant canonical

theorem print_parse_signed_zero (sign : Bool) (precision : Nat) :
    parse (print precision (zero sign)) = some (zero sign) := by
  by_cases none : precision = 0
  · subst precision
    exact print_parse_zero sign
  · have rounding : roundEven 0 denominator = 0 := by
      have positive : 0 < denominator := Nat.two_pow_pos _
      simp [roundEven, Nat.ne_of_gt positive]
    rw [zero, print_finite_bytes, Nat.zero_shiftLeft, Nat.zero_mul, rounding,
      parse_fixedMagnitude sign precision 0 (Nat.pos_of_ne_zero none)]
    simp only [roundLiteral, beq_self_eq_true, ite_true, zero]

end Tmuxspec.Format.Binary64
