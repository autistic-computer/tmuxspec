import Tmuxspec.Format.Binary64

namespace Tmuxspec.Format.Binary64

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def distance (a b : Nat) : Nat := (a - b) + (b - a)

theorem round_grid_nearest (num den candidate : Nat) (positive : 0 < den) :
    distance num (den * roundEven num den) ≤ distance num (den * candidate) := by
  let quotient := num / den
  let remainder := num % den
  have range : remainder < den := Nat.mod_lt _ positive
  have total : remainder + den * quotient = num := Nat.mod_add_div _ _
  have next : den * (quotient + 1) = den * quotient + den := by simp [Nat.mul_add]
  change distance num (den * (if den < 2 * remainder ∨
    (den = 2 * remainder ∧ quotient % 2 = 1) then quotient + 1 else quotient)) ≤ _
  by_cases up : den < 2 * remainder ∨ (den = 2 * remainder ∧ quotient % 2 = 1)
  · have half : den ≤ 2 * remainder := by rcases up with h | h <;> omega
    rw [if_pos up, next]
    by_cases below : candidate ≤ quotient
    · have cmp := Nat.mul_le_mul_left den below
      unfold distance
      omega
    · have cmp := Nat.mul_le_mul_left den (show quotient + 1 ≤ candidate by omega)
      rw [next] at cmp
      unfold distance
      omega
  · have half : 2 * remainder ≤ den := by
      by_cases h : den < 2 * remainder
      · exact (up (Or.inl h)).elim
      · omega
    rw [if_neg up]
    by_cases below : candidate ≤ quotient
    · have cmp := Nat.mul_le_mul_left den below
      unfold distance
      omega
    · have cmp := Nat.mul_le_mul_left den (show quotient + 1 ≤ candidate by omega)
      rw [next] at cmp
      unfold distance
      omega

theorem packed_coefficient (negative : Bool) (q mant e m : Nat)
    (packed : (if 2045 < q then Binary64.infinity negative
      else if mant = 2 ^ 53 then
        if q = 2045 then .infinity negative else .finite negative (q + 1) (2 ^ 52)
      else .finite negative q mant) = .finite negative e m) :
    m <<< e = mant <<< q := by
  by_cases high : 2045 < q
  · rw [if_pos high] at packed
    exact Binary64.noConfusion packed
  · rw [if_neg high] at packed
    by_cases carry : mant = 2 ^ 53
    · rw [if_pos carry] at packed
      by_cases top : q = 2045
      · rw [if_pos top] at packed
        exact Binary64.noConfusion packed
      · rw [if_neg top] at packed
        have fields : q + 1 = e ∧ (2 ^ 52 : Nat) = m := by
          simpa only [Binary64.finite.injEq, true_and] using packed
        obtain ⟨rfl, rfl⟩ := fields
        rw [carry, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.pow_succ 2 q]
        calc
          2 ^ 52 * (2 ^ q * 2) = (2 ^ 52 * 2) * 2 ^ q := by ac_rfl
          _ = _ := rfl
    · rw [if_neg carry] at packed
      have fields : q = e ∧ mant = m := by
        simpa only [Binary64.finite.injEq, true_and] using packed
      obtain ⟨rfl, rfl⟩ := fields
      rfl

theorem round_coefficient (negative : Bool) (num den e m : Nat)
    (finite : round negative num den = .finite negative e m) :
    let q := quantizationShift num den
    m <<< e = roundEven (num <<< 1074) (den <<< q) <<< q := by
  dsimp only
  by_cases zeroNum : num = 0
  · subst num
    simp [round, zero] at finite
    obtain ⟨rfl, rfl⟩ := finite
    simp [quantizationShift, roundEven]
  · apply packed_coefficient negative
    simp only [round, beq_iff_eq, zeroNum, ite_false] at finite
    exact finite

theorem quantization_lower (num den : Nat) (positive : 0 < den)
    (nonzero : 0 < quantizationShift num den) :
    den * ((2 ^ 52 : Nat) <<< quantizationShift num den) ≤ num <<< 1074 := by
  rw [Nat.shiftLeft_eq]
  let scaled := num <<< 1074
  let integer := scaled / den
  have log : integer.log2 = 52 + quantizationShift num den := by
    change 0 < integer.log2 - 52 at nonzero
    change integer.log2 = 52 + (integer.log2 - 52)
    omega
  have integerPos : integer ≠ 0 := by
    intro zero
    rw [zero, Nat.log2_zero] at log
    omega
  have lower := Nat.log2_self_le integerPos
  rw [log, Nat.pow_add] at lower
  simpa [Nat.mul_comm den] using (Nat.le_div_iff_mul_le positive).mp lower

theorem round_nearest (negative : Bool) (num den e m candidateShift candidate : Nat)
    (positive : 0 < den) (finite : round negative num den = .finite negative e m)
    (mantissa : candidate < 2 ^ 53) :
    distance (num <<< 1074) (den * (m <<< e)) ≤
      distance (num <<< 1074) (den * (candidate <<< candidateShift)) := by
  let q := quantizationShift num den
  let x := num <<< 1074
  have grid (n : Nat) : distance x (den * (m <<< e)) ≤ distance x (den * (n <<< q)) := by
    rw [round_coefficient negative num den e m finite]
    change distance x (den * (roundEven x (den <<< q) <<< q)) ≤ _
    simpa only [Nat.shiftLeft_eq, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      round_grid_nearest x (den <<< q) n
        (by rw [Nat.shiftLeft_eq]; exact Nat.mul_pos positive (Nat.two_pow_pos _))
  by_cases above : q ≤ candidateShift
  · have rewriteShift : candidate <<< candidateShift = (candidate <<< (candidateShift - q)) <<< q := by
      have sum : candidateShift - q + q = candidateShift := by omega
      simp only [Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add, sum]
    rw [rewriteShift]
    exact grid _
  · have nonzero : 0 < quantizationShift num den := by change 0 < q; omega
    have boundary : den * ((2 ^ 52 : Nat) <<< q) ≤ x :=
      quantization_lower num den positive nonzero
    have power : 2 ^ (candidateShift + 1) ≤ 2 ^ q :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have small : candidate <<< candidateShift ≤ (2 ^ 52 : Nat) <<< q := by
      simp only [Nat.shiftLeft_eq]
      calc
        candidate * 2 ^ candidateShift ≤ 2 ^ 53 * 2 ^ candidateShift :=
          Nat.mul_le_mul_right _ (Nat.le_of_lt mantissa)
        _ = 2 ^ 52 * 2 ^ (candidateShift + 1) := by
          rw [show (53 : Nat) = 52 + 1 from rfl, Nat.pow_add, Nat.pow_add]
          ac_rfl
        _ ≤ 2 ^ 52 * 2 ^ q := Nat.mul_le_mul_left _ power
    apply Nat.le_trans (grid (2 ^ 52))
    have order := Nat.mul_le_mul_left den small
    change distance x (den * ((2 ^ 52 : Nat) <<< q)) ≤
      distance x (den * (candidate <<< candidateShift))
    unfold distance
    omega

theorem roundEven_ge (num den k : Nat) (positive : 0 < den) (target : 0 < k) :
    k ≤ roundEven num den ↔
      2 * (den * k) < 2 * num + den ∨
        (2 * (den * k) = 2 * num + den ∧ k % 2 = 0) := by
  let q := num / den
  let r := num % den
  have total : r + den * q = num := Nat.mod_add_div _ _
  have remainder : r < den := Nat.mod_lt _ positive
  change k ≤ (if den < 2 * r ∨ (den = 2 * r ∧ q % 2 = 1) then q + 1 else q) ↔ _
  by_cases enough : k ≤ q
  · have order := Nat.mul_le_mul_left den enough
    split <;> omega
  · by_cases next : k = q + 1
    · have product : den * k = den * q + den := by rw [next, Nat.mul_succ]
      split <;> omega
    · have order : den * q + den + den ≤ den * k := by
        simpa only [Nat.mul_add, Nat.mul_one] using
          Nat.mul_le_mul_left den (show q + 1 + 1 ≤ k by omega)
      split <;> omega

theorem roundEven_half_error (num den : Nat) (positive : 0 < den) :
    2 * distance num (den * roundEven num den) ≤ den := by
  let q := num / den
  let r := num % den
  have total : r + den * q = num := Nat.mod_add_div _ _
  have remainder : r < den := Nat.mod_lt _ positive
  change 2 * distance num (den * (if den < 2 * r ∨
    (den = 2 * r ∧ q % 2 = 1) then q + 1 else q)) ≤ den
  split
  · rw [Nat.mul_succ]
    unfold distance
    omega
  · unfold distance
    omega

theorem quantization_band (num den n : Nat) (positive : 0 < den) (nonzero : 0 < n) :
    n ≤ quantizationShift num den ↔ den * 2 ^ (52 + n) ≤ num <<< 1074 := by
  let x := num <<< 1074
  let q := x / den
  have division : den * 2 ^ (52 + n) ≤ x ↔ 2 ^ (52 + n) ≤ q := by
    simpa [q, Nat.mul_comm] using
      (Nat.le_div_iff_mul_le positive (x := 2 ^ (52 + n)) (y := x)).symm
  rw [division]
  change n ≤ q.log2 - 52 ↔ _
  by_cases empty : q = 0
  · simp [empty, Nat.not_le_of_gt nonzero, Nat.ne_of_gt (Nat.two_pow_pos _)]
  · rw [← Nat.le_log2 empty]
    omega

theorem quantization_upper (num den : Nat) (positive : 0 < den) :
    num <<< 1074 < (den <<< quantizationShift num den) * 2 ^ 53 := by
  let x := num <<< 1074
  let n := x / den
  let q := quantizationShift num den
  have exp : n.log2 + 1 ≤ q + 53 := by
    change n.log2 + 1 ≤ n.log2 - 52 + 53
    omega
  have places : n < 2 ^ (q + 53) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right Nat.zero_lt_two exp)
  have unfolded : x < 2 ^ (q + 53) * den := (Nat.div_lt_iff_lt_mul positive).mp places
  rw [Nat.pow_add] at unfolded
  change x < (den <<< q) * 2 ^ 53
  rw [Nat.shiftLeft_eq den q]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using unfolded

theorem roundEven_mantissa_le (num den : Nat) (positive : 0 < den) :
    roundEven (num <<< 1074) (den <<< quantizationShift num den) ≤ 2 ^ 53 := by
  have bound := quantization_upper num den positive
  have cell : 0 < den <<< quantizationShift num den := by
    rw [Nat.shiftLeft_eq]
    exact Nat.mul_pos positive (Nat.two_pow_pos _)
  let q := (num <<< 1074) / (den <<< quantizationShift num den)
  have small : q < 2 ^ 53 := (Nat.div_lt_iff_lt_mul cell).mpr (by simpa [Nat.mul_comm] using bound)
  simp only [roundEven]
  split
  · change q + 1 ≤ 2 ^ 53; omega
  · exact Nat.le_of_lt small

def overflowCoefficient : Nat := (2 ^ 54 - 1) * 2 ^ 2044

theorem overflowCoefficient_bounds :
    2 ^ 2097 ≤ overflowCoefficient ∧ overflowCoefficient < 2 ^ 2098 := by
  have a : (2 : Nat) ^ 2097 = 2 ^ 53 * 2 ^ 2044 := by rw [← Nat.pow_add]
  have b : (2 : Nat) ^ 2098 = 2 ^ 54 * 2 ^ 2044 := by rw [← Nat.pow_add]
  rw [overflowCoefficient, a, b]
  exact ⟨Nat.mul_le_mul_right _ (by decide), Nat.mul_lt_mul_of_pos_right (by decide)
    (Nat.two_pow_pos _)⟩

theorem round_overflow_iff (sign : Bool) (num den : Nat) (positive : 0 < den) :
    round sign num den = .infinity sign ↔ den * overflowCoefficient ≤ num <<< 1074 := by
  let q := quantizationShift num den
  let scaled := num <<< 1074
  let top := (2 : Nat)^53
  have lowBand := quantization_band num den 2045 positive (by decide)
  have highBand := quantization_band num den 2046 positive (by decide)
  change (2045 ≤ q ↔ den * 2 ^ 2097 ≤ scaled) at lowBand
  change (2046 ≤ q ↔ den * 2 ^ 2098 ≤ scaled) at highBand
  have bounds := overflowCoefficient_bounds
  by_cases noNumber : num = 0
  · have nonzero := Nat.mul_pos positive (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) bounds.1)
    simpa [round, zero, noNumber, Nat.ne_of_gt nonzero] using (show ¬den * overflowCoefficient ≤ 0 by omega)
  · by_cases high : 2045 < q
    · have large := highBand.mp high
      have enough := Nat.le_trans (Nat.mul_le_mul_left den (Nat.le_of_lt bounds.2)) large
      change den * overflowCoefficient ≤ num <<< 1074 at enough
      simp [round, noNumber, show 2045 < quantizationShift num den from high, enough]
    · by_cases last : q = 2045
      · have qLast : quantizationShift num den = 2045 := last
        have mant := roundEven_mantissa_le num den positive
        simp only [qLast] at mant
        let step := den <<< 2045
        have stepPos : 0 < step := by
          change 0 < den <<< 2045
          rw [Nat.shiftLeft_eq]
          exact Nat.mul_pos positive (Nat.two_pow_pos _)
        have edge := roundEven_ge scaled step top stepPos (by decide)
        have even : top % 2 = 0 := by decide
        have threshold : 2 * (step * top) = 2 * (den * overflowCoefficient) + step := by
          have stepEq : step = (den * 2 ^ 2044) * 2 := by
            simp only [step, Nat.shiftLeft_eq, Nat.mul_assoc]
            rw [← Nat.pow_succ]
          have topEq : 2 * top = 2 ^ 54 := by decide
          have mulEq : den * overflowCoefficient = (den * 2 ^ 2044) * (2 ^ 54 - 1) := by
            unfold overflowCoefficient
            ac_rfl
          let c := den * 2 ^ 2044
          calc
            _ = c * (2 * (2 * top)) := by rw [stepEq]; dsimp only [c]; ac_rfl
            _ = c * (2 * (2 ^ 54 - 1) + 2) := by
              rw [topEq, show 2 * ((2 : Nat)^54 - 1) + 2 = 2 * 2 ^ 54 by decide]
            _ = _ := by rw [stepEq, mulEq, Nat.mul_add]; dsimp only [c]; ac_rfl
        have ge : top ≤ roundEven scaled step ↔ den * overflowCoefficient ≤ scaled := by
          rw [edge, threshold]
          omega
        have eq : roundEven scaled step = top ↔ den * overflowCoefficient ≤ scaled := by
          change roundEven scaled step ≤ top at mant
          omega
        change roundEven (num <<< 1074) (den <<< 2045) = 2 ^ 53 ↔ _ at eq
        simp [round, noNumber, qLast, eq, scaled]
      · have small : ¬den * overflowCoefficient ≤ scaled := by
          intro large
          have lower := lowBand.mpr (Nat.le_trans (Nat.mul_le_mul_left den bounds.1) large)
          omega
        have shift : ¬ 2045 < quantizationShift num den := high
        have other : quantizationShift num den ≠ 2045 := last
        change ¬den * overflowCoefficient ≤ num <<< 1074 at small
        simp only [round, beq_iff_eq, noNumber, shift, other, ite_false]
        split <;> simp [small]

theorem roundEven_mantissa_min (num den : Nat) (positive : 0 < den)
    (shifted : 0 < quantizationShift num den) :
    2 ^ 52 ≤ roundEven (num <<< 1074) (den <<< quantizationShift num den) := by
  let step := den <<< quantizationShift num den
  have lower : 2 ^ 52 * step ≤ num <<< 1074 := by
    simpa only [step, Nat.shiftLeft_eq, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      using quantization_lower num den positive shifted
  have stepPos : 0 < step := by
    simp only [step, Nat.shiftLeft_eq]
    exact Nat.mul_pos positive (Nat.two_pow_pos _)
  have grid := (Nat.le_div_iff_mul_le stepPos).mpr lower
  simp only [roundEven]
  split
  · exact Nat.le_trans grid (Nat.le_succ _)
  · exact grid

theorem round_underflow_iff (sign : Bool) (num den : Nat) (positive : 0 < den) :
    round sign num den = zero sign ↔ 2 * (num <<< 1074) ≤ den := by
  let scaled := num <<< 1074
  by_cases none : num = 0
  · simp [round, none]
  · by_cases small : 2 * scaled ≤ den
    · have below : scaled < den := by omega
      have shift : quantizationShift num den = 0 := by
        change (scaled / den).log2 - 52 = 0
        simp [Nat.div_eq_of_lt below]
      have floor : roundEven (num <<< 1074) den = 0 := by
        change roundEven scaled den = 0
        simp [roundEven, Nat.div_eq_of_lt below, Nat.mod_eq_of_lt below,
          show ¬ den < 2 * scaled by omega]
      change 2 * (num <<< 1074) ≤ den at small
      simp [round, none, zero, shift, floor, small]
    · have fail : round sign num den ≠ zero sign := by
        intro equality
        have coeff := round_coefficient sign num den 0 0 equality
        have mant : roundEven scaled (den <<< quantizationShift num den) = 0 := by
          have shifted : 0 = roundEven scaled (den <<< quantizationShift num den) *
              2 ^ quantizationShift num den := by
            change (0 : Nat) <<< 0 = roundEven scaled (den <<< quantizationShift num den) <<<
              quantizationShift num den at coeff
            rw [Nat.shiftLeft_eq (roundEven scaled _) (quantizationShift num den)] at coeff
            exact coeff
          exact (Nat.mul_eq_zero.mp shifted.symm).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos _))
        have shift : quantizationShift num den = 0 := by
          by_cases nonzero : 0 < quantizationShift num den
          · have lower := roundEven_mantissa_min num den positive nonzero
            change 2 ^ 52 ≤ roundEven scaled (den <<< quantizationShift num den) at lower
            rw [mant] at lower
            exact (Nat.not_le_of_lt (Nat.two_pow_pos _) lower).elim
          · exact Nat.eq_zero_of_not_pos nonzero
        have grid := roundEven_ge scaled den 1 positive (by decide)
        have enough : 2 * (den * 1) < 2 * scaled + den := by omega
        have nonzero : 1 ≤ roundEven scaled den := grid.mpr (Or.inl enough)
        simp [shift] at mant
        simp [mant] at nonzero
      change ¬2 * (num <<< 1074) ≤ den at small
      simp [fail, small]

theorem round_sign (sign : Bool) (num den : Nat) :
    (round sign num den).negative = sign := by
  simp only [round]
  split
  · rfl
  · split
    · rfl
    · split
      · split <;> rfl
      · rfl

theorem round_bottom_tie (sign : Bool) (num den : Nat) (positive : 0 < den)
    (tie : 2 * (num <<< 1074) = den) : round sign num den = zero sign :=
  (round_underflow_iff sign num den positive).mpr (Nat.le_of_eq tie)

theorem round_top_tie (sign : Bool) (num den : Nat) (positive : 0 < den)
    (tie : num <<< 1074 = den * overflowCoefficient) : round sign num den = .infinity sign :=
  (round_overflow_iff sign num den positive).mpr (Nat.le_of_eq tie.symm)

def signedDistance (left right : Bool) (x y : Nat) : Nat :=
  if left == right then distance x y else x + y

theorem round_nearest_signed (sign other : Bool) (num den e m candidateShift candidate : Nat)
    (positive : 0 < den) (finite : round sign num den = .finite sign e m)
    (mantissa : candidate < 2 ^ 53) :
    signedDistance sign sign (num <<< 1074) (den * (m <<< e)) ≤
      signedDistance sign other (num <<< 1074) (den * (candidate <<< candidateShift)) := by
  by_cases same : sign = other
  · subst other
    simpa [signedDistance] using round_nearest sign num den e m candidateShift candidate positive finite mantissa
  · have zero := round_nearest sign num den e m 0 0 positive finite (by decide)
    simp [signedDistance, same]
    simp [distance] at zero
    unfold distance
    omega

theorem round_ties_even (num den : Nat) (tie : den = 2 * (num % den)) :
    roundEven num den % 2 = 0 := by
  unfold roundEven
  by_cases odd : num / den % 2 = 1
  · rw [if_pos (Or.inr ⟨tie, odd⟩)]
    omega
  · have down : ¬ (den < 2 * (num % den) ∨ (den = 2 * (num % den) ∧ num / den % 2 = 1)) := by
      intro up
      rcases up with up | up
      · omega
      · exact odd up.2
    rw [if_neg down]
    omega

theorem packed_significand (negative : Bool) (q mant e m : Nat)
    (packed : (if 2045 < q then Binary64.infinity negative
      else if mant = 2 ^ 53 then
        if q = 2045 then .infinity negative else .finite negative (q + 1) (2 ^ 52)
      else .finite negative q mant) = .finite negative e m) :
    m = mant ∨ m = 2 ^ 52 := by
  by_cases high : 2045 < q
  · rw [if_pos high] at packed
    exact Binary64.noConfusion packed
  · rw [if_neg high] at packed
    by_cases carry : mant = 2 ^ 53
    · rw [if_pos carry] at packed
      by_cases top : q = 2045
      · rw [if_pos top] at packed
        exact Binary64.noConfusion packed
      · rw [if_neg top] at packed
        have fields : q + 1 = e ∧ (2 ^ 52 : Nat) = m := by
          simpa only [Binary64.finite.injEq, true_and] using packed
        exact Or.inr fields.2.symm
    · rw [if_neg carry] at packed
      have fields : q = e ∧ mant = m := by
        simpa only [Binary64.finite.injEq, true_and] using packed
      exact Or.inl fields.2.symm

theorem round_finite_ties_even (negative : Bool) (num den e m : Nat)
    (finite : round negative num den = .finite negative e m)
    (tie : let divisor := den <<< quantizationShift num den
      divisor = 2 * ((num <<< 1074) % divisor)) :
    m % 2 = 0 := by
  by_cases zeroNum : num = 0
  · simp [round, zero, zeroNum] at finite
    simp [← finite.2]
  · let q := quantizationShift num den
    let mant := roundEven (num <<< 1074) (den <<< q)
    have shape : m = mant ∨ m = 2 ^ 52 := by
      apply packed_significand negative q
      simpa only [round, beq_iff_eq, zeroNum, ite_false] using finite
    rcases shape with eq | eq
    · rw [eq]
      exact round_ties_even _ _ tie
    · rw [eq]

theorem add_correct (sa sb : Bool) (ea eb a b : Nat) :
    add (.finite sa ea a) (.finite sb eb b) =
      roundInt (signed sa (a <<< ea) + signed sb (b <<< eb)) denominator (sa && sb) := rfl

theorem sub_correct (sa sb : Bool) (ea eb a b : Nat) :
    sub (.finite sa ea a) (.finite sb eb b) =
      roundInt (signed sa (a <<< ea) - signed sb (b <<< eb)) denominator (sa && !sb) := by
  cases sa <;> cases sb <;> simp [sub, neg, add, addFinite, signed, Int.sub_eq_add_neg]

theorem mul_correct (sa sb : Bool) (ea eb a b : Nat) :
    mul (.finite sa ea a) (.finite sb eb b) =
      round (sa != sb) ((a <<< ea) * (b <<< eb)) (denominator * denominator) := by
  simp [mul, negative, Nat.shiftLeft_eq, Nat.pow_add,
    Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

theorem div_correct (sa sb : Bool) (ea eb a b : Nat) (nonzero : b ≠ 0) :
    div (.finite sa ea a) (.finite sb eb b) = round (sa != sb) (a <<< ea) (b <<< eb) := by
  simp [div, negative, nonzero]

theorem nan_arithmetic_left (sign : Bool) (payload : Nat) (right : Binary64) :
    add (.nan sign payload) right = .nan sign payload ∧
    sub (.nan sign payload) right = .nan sign payload ∧
    mul (.nan sign payload) right = .nan sign payload ∧
    div (.nan sign payload) right = .nan sign payload := by
  cases right <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem nan_arithmetic_right (sign : Bool) (payload : Nat) (left : Binary64)
    (ordinary : ∀ s p, left ≠ .nan s p) :
    add left (.nan sign payload) = .nan sign payload ∧
    sub left (.nan sign payload) = .nan sign payload ∧
    mul left (.nan sign payload) = .nan sign payload ∧
    div left (.nan sign payload) = .nan sign payload ∧
    fmod left (.nan sign payload) = .nan sign payload := by
  cases left with
  | finite => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | infinity => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | nan s p => exact (ordinary s p rfl).elim

theorem fmod_nan_left (sign : Bool) (payload : Nat) (right : Binary64)
    (ordinary : ∀ s p, right ≠ .nan s p) :
    fmod (.nan sign payload) right = .nan sign payload := by
  cases right with
  | finite => rfl
  | infinity => rfl
  | nan s p => exact (ordinary s p rfl).elim

theorem fmod_two_nan (sa sb : Bool) (a b : Nat) :
    fmod (.nan sa a) (.nan sb b) =
      (match compareOfLessAndEq a b with
       | .gt => .nan sa a
       | .lt => .nan sb b
       | .eq => .nan (sa && sb) a) := by
  by_cases h₁ : a < b
  · have h₂ : ¬b < a := by omega
    simp [fmod, compareOfLessAndEq, h₁, h₂]
  · by_cases h₂ : b < a
    · have different : a ≠ b := by omega
      simp [fmod, compareOfLessAndEq, h₁, h₂, different]
    · have equal : a = b := by omega
      subst b
      simp [fmod, compareOfLessAndEq]

theorem add_opposite_infinities (sign : Bool) :
    add (.infinity sign) (.infinity (!sign)) = .nan true := by cases sign <;> rfl

theorem sub_same_infinities (sign : Bool) :
    sub (.infinity sign) (.infinity sign) = .nan true := by cases sign <;> rfl

theorem mul_zero_infinity (sa sb : Bool) :
    mul (zero sa) (.infinity sb) = .nan true ∧
    mul (.infinity sa) (zero sb) = .nan true := ⟨rfl, rfl⟩

theorem infinity_arithmetic_finite (sa sb : Bool) (e m : Nat) (nonzero : m ≠ 0) :
    add (.infinity sa) (.finite sb e m) = .infinity sa ∧
    sub (.finite sa e m) (.infinity sb) = .infinity (!sb) ∧
    mul (.finite sa e m) (.infinity sb) = .infinity (sa != sb) ∧
    div (.infinity sa) (.finite sb e m) = .infinity (sa != sb) ∧
    div (.finite sa e m) (.infinity sb) = zero (sa != sb) := by
  simp [add, sub, mul, div, neg, negative, isZero, nonzero]

theorem div_finite_zero (sa sb : Bool) (e m : Nat) (nonzero : m ≠ 0) :
    div (.finite sa e m) (zero sb) = .infinity (sa != sb) := by
  simp [div, zero, negative, nonzero]

theorem div_zero_zero (sa sb : Bool) :
    div (zero sa) (zero sb) = .nan true := rfl

theorem div_infinity_infinity (sa sb : Bool) :
    div (.infinity sa) (.infinity sb) = .nan true := rfl

theorem zero_result_signs (sa sb : Bool) (e m : Nat) (nonzero : m ≠ 0) :
    add (zero sa) (zero sb) = zero (sa && sb) ∧
    sub (zero sa) (zero sb) = zero (sa && !sb) ∧
    mul (zero sa) (.finite sb e m) = zero (sa != sb) ∧
    div (zero sa) (.finite sb e m) = zero (sa != sb) := by
  cases sa <;> cases sb <;>
    simp [zero, add, sub, mul, div, neg, addFinite, roundInt, round, signed, negative, nonzero]

theorem add_exact_cancellation (sign : Bool) (e m : Nat) :
    add (.finite sign e m) (.finite (!sign) e m) = zero false := by
  let n := Int.ofNat (m <<< e)
  have right : n + -n = 0 := by omega
  have left : -n + n = 0 := by omega
  cases sign
  · change roundInt (n + -n) denominator false = zero false
    rw [right]
    rfl
  · change roundInt (-n + n) denominator false = zero false
    rw [left]
    rfl

theorem sub_finite_self (sign : Bool) (e m : Nat) :
    sub (.finite sign e m) (.finite sign e m) = zero false := by
  simpa [sub, neg] using add_exact_cancellation sign e m

theorem fmod_infinity_left (sign : Bool) (right : Binary64)
    (ordinary : ∀ s p, right ≠ .nan s p) :
    fmod (.infinity sign) right = .nan true := by
  cases right with
  | finite => rfl
  | infinity => rfl
  | nan s p => exact (ordinary s p rfl).elim

theorem fmod_infinity_right (sa sb : Bool) (e m : Nat) :
    fmod (.finite sa e m) (.infinity sb) = .finite sa e m := rfl

theorem fmod_zero_right (sa sb : Bool) (e m : Nat) :
    fmod (.finite sa e m) (zero sb) = .nan true := rfl

theorem fmod_zero_left (sa sb : Bool) (e m : Nat) (nonzero : m ≠ 0) :
    fmod (zero sa) (.finite sb e m) = zero sa := by
  simp [fmod, zero, nonzero, fmodFinite, normalize]

theorem print_infinity (sign : Bool) (precision : Nat) :
    print precision (.infinity sign) = if sign then [45, 105, 110, 102] else [105, 110, 102] := by
  have word : Tmuxspec.Parse.bytes "inf" = [105, 110, 102] := by decide +kernel
  cases sign <;> simp [print, negative, word]

theorem print_nan (sign : Bool) (payload precision : Nat) :
    print precision (.nan sign payload) = if sign then [45, 110, 97, 110] else [110, 97, 110] := by
  have word : Tmuxspec.Parse.bytes "nan" = [110, 97, 110] := by decide +kernel
  cases sign <;> simp [print, negative, word]

theorem print_parse_infinity (sign : Bool) (precision : Nat) :
    parse (print precision (.infinity sign)) = some (.infinity sign) := by
  rw [print_infinity]
  cases sign <;> decide +kernel

theorem print_parse_nan (sign : Bool) (payload precision : Nat) :
    parse (print precision (.nan sign payload)) = some (.nan sign 0) := by
  rw [print_nan]
  cases sign <;> decide +kernel

theorem normalize_exact (sign : Bool) (shift mantissa : Nat) :
    (normalize sign shift mantissa).coefficient = some (signed sign (mantissa <<< shift)) := by
  by_cases zeroMant : mantissa = 0
  · simp [normalize, zeroMant, zero, coefficient]
  · let padding := min shift (52 - mantissa.log2)
    have sum : padding + (shift - padding) = shift := by
      have bound : padding ≤ shift := Nat.min_le_left _ _
      omega
    simp only [normalize, zeroMant, beq_iff_eq, ite_false, coefficient, Nat.shiftLeft_eq]
    change some (signed sign ((mantissa * 2 ^ padding) * 2 ^ (shift - padding))) =
      some (signed sign (mantissa * 2 ^ shift))
    rw [Nat.mul_assoc, ← Nat.pow_add, sum]

theorem signed_tmod (sa sb : Bool) (a b : Nat) :
    (signed sa a).tmod (signed sb b) = signed sa (a % b) := by
  cases sa <;> cases sb <;> simp [signed, Int.neg_tmod, Int.tmod_neg, Int.tmod_eq_emod_of_nonneg]

theorem shifted_mod (ea eb a b : Nat) :
    (a <<< ea) % (b <<< eb) =
      ((a <<< (ea - min ea eb)) % (b <<< (eb - min ea eb))) <<< min ea eb := by
  let common := min ea eb
  have eaEq : ea = common + (ea - common) :=
    (Nat.add_sub_of_le (Nat.min_le_left _ _)).symm
  have ebEq : eb = common + (eb - common) :=
    (Nat.add_sub_of_le (Nat.min_le_right _ _)).symm
  have factor (n e : Nat) (sum : e = common + (e - common)) :
      n * 2 ^ e = 2 ^ common * (n * 2 ^ (e - common)) := calc
    _ = n * (2 ^ common * 2 ^ (e - common)) := by rw [← Nat.pow_add, ← sum]
    _ = _ := by ac_rfl
  simp only [Nat.shiftLeft_eq]
  rw [factor a ea eaEq, factor b eb ebEq, Nat.mul_mod_mul_left, Nat.mul_comm]

theorem fmod_exact (sa sb : Bool) (ea eb a b : Nat) (nonzero : b ≠ 0) :
    let x := signed sa (a <<< ea)
    let y := signed sb (b <<< eb)
    (fmod (.finite sa ea a) (.finite sb eb b)).coefficient = some (x - x.tdiv y * y) := by
  simp only [fmod, nonzero, beq_iff_eq, ite_false, fmodFinite, normalize_exact]
  rw [← shifted_mod, ← signed_tmod sa sb, Int.tmod_def, Int.mul_comm]

theorem strtod_correct (input tail : Bytes) (literal : Literal)
    (decimal : readLiteral (readSign ((cString input).dropWhile spaces)).1 10 decimalDigit 101
      ((readSign ((cString input).dropWhile spaces)).2.map Tmuxspec.Options.Colour.asciiLower) =
      some (literal, tail))
    (ordinary : let raw := ((readSign ((cString input).dropWhile spaces)).2.map
        Tmuxspec.Options.Colour.asciiLower)
      raw.take 2 ≠ [48, 120] ∧ raw.take 3 ≠ [105, 110, 102] ∧ raw.take 3 ≠ [110, 97, 110]) :
    (strtod input).1 = roundLiteral literal := by
  rcases ordinary with ⟨hex, inf, nan⟩
  cases signedInput : readSign ((cString input).dropWhile spaces)
  simp [signedInput] at decimal hex inf nan
  simp [strtod, signedInput, decimal, hex, inf, nan, Option.orElse]

theorem literal_exact_ratio (sign : Bool) (magnitude : Nat) (exponent : Int)
    (high : exponent ≤ 1024) (low : -(Int.ofNat magnitude.log2 + 1076) ≤ exponent) :
    roundLiteral ⟨sign, magnitude, 10, exponent⟩ =
      if exponent < 0 then round sign magnitude (10 ^ exponent.natAbs)
      else round sign (magnitude * 10 ^ exponent.toNat) 1 := by
  by_cases zeroMant : magnitude = 0
  · simp [roundLiteral, zeroMant, round]
  · unfold roundLiteral
    simp only [beq_iff_eq, zeroMant, ite_false]
    rw [if_neg (show ¬ exponent > 1024 by omega)]
    rw [if_neg (show ¬ exponent < -(Int.ofNat magnitude.log2 + 1076) by omega)]

theorem print_rounded_coefficient (sign : Bool) (shift significand precision : Nat) :
    let num := (significand <<< shift) * 10 ^ precision
    let rounded := roundEven num denominator
    print precision (.finite sign shift significand) =
      (if sign then [45] else []) ++ fixedMagnitude precision rounded ∧
      (∀ candidate, distance num (denominator * rounded) ≤ distance num (denominator * candidate)) ∧
      (denominator = 2 * (num % denominator) → rounded % 2 = 0) := by
  dsimp only
  exact ⟨rfl, fun candidate => round_grid_nearest _ _ candidate (Nat.pow_pos (by decide)),
    round_ties_even _ _⟩

theorem print_scaled_exact (coefficient precision : Nat) (enough : 1074 ≤ precision) :
    denominator * roundEven (coefficient * 10 ^ precision) denominator = coefficient * 10 ^ precision := by
  have scale : 10 ^ precision = denominator * (5 ^ 1074 * 10 ^ (precision - 1074)) := by
    have splitPrecision : precision = 1074 + (precision - 1074) := by omega
    calc
      _ = 10 ^ (1074 + (precision - 1074)) := congrArg (fun p : Nat => (10 : Nat) ^ p) splitPrecision
      _ = 10 ^ 1074 * 10 ^ (precision - 1074) := by rw [Nat.pow_add]
      _ = _ := by
        have factor : 10 ^ 1074 = denominator * 5 ^ 1074 :=
          Nat.mul_pow 2 5 1074
        rw [factor, Nat.mul_assoc]
  have exactScale : coefficient * 10 ^ precision =
      denominator * (coefficient * (5 ^ 1074 * 10 ^ (precision - 1074))) := by
    rw [scale, ← Nat.mul_assoc coefficient denominator, Nat.mul_comm coefficient denominator,
      Nat.mul_assoc denominator coefficient]
  have positive : 0 < denominator := Nat.pow_pos (by decide)
  rw [exactScale]
  simp [roundEven, Nat.mul_div_cancel_left _ positive, Nat.ne_of_gt positive]

theorem roundEven_exact (den quotient : Nat) (positive : 0 < den) :
    roundEven (den * quotient) den = quotient := by
  simp [roundEven, Nat.mul_div_cancel_left _ positive, Nat.ne_of_gt positive]

theorem log2_shift (shift mantissa : Nat) (nonzero : mantissa ≠ 0) :
    (mantissa <<< shift).log2 = mantissa.log2 + shift := by
  rw [Nat.shiftLeft_eq]
  apply (Nat.log2_eq_iff (Nat.mul_ne_zero nonzero (Nat.ne_of_gt (Nat.two_pow_pos _)))).mpr
  constructor
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le nonzero)
  · rw [show mantissa.log2 + shift + 1 = mantissa.log2 + 1 + shift by omega, Nat.pow_add]
    exact (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).mpr Nat.lt_log2_self

theorem round_represented (sign : Bool) (num den shift mantissa : Nat)
    (positive : 0 < den) (expRange : shift ≤ 2045) (mantRange : mantissa < 2 ^ 53)
    (canonical : shift = 0 ∨ 2 ^ 52 ≤ mantissa)
    (exactValue : num <<< 1074 = den * (mantissa <<< shift)) :
    round sign num den = .finite sign shift mantissa := by
  by_cases zeroMant : mantissa = 0
  · have zeroShift : shift = 0 := by
      rcases canonical with eq | lower
      · exact eq
      · simp [zeroMant] at lower
    have zeroProduct : num * 2 ^ 1074 = 0 := by
      simpa [zeroMant, Nat.shiftLeft_eq] using exactValue
    have zeroNum : num = 0 :=
      (Nat.mul_eq_zero.mp zeroProduct).resolve_right (Nat.ne_of_gt (Nat.two_pow_pos _))
    simp [round, zero, zeroNum, zeroShift, zeroMant]
  · have zeroNum : num ≠ 0 := by
      intro h
      have nonzero := Nat.mul_ne_zero (Nat.ne_of_gt positive)
        (Nat.mul_ne_zero zeroMant (Nat.ne_of_gt (Nat.two_pow_pos shift)))
      exact nonzero (by simpa [h, Nat.shiftLeft_eq] using exactValue.symm)
    have logRange : mantissa.log2 < 53 := (Nat.log2_lt zeroMant).mpr mantRange
    have chosen : quantizationShift num den = shift := by
      unfold quantizationShift
      rw [exactValue, Nat.mul_div_cancel_left _ positive, log2_shift _ _ zeroMant]
      rcases canonical with eq | lower
      · omega
      · have logMin := (Nat.le_log2 zeroMant).mpr lower
        omega
    have numerator : num <<< 1074 = (den <<< shift) * mantissa := by
      rw [exactValue]
      simp only [Nat.shiftLeft_eq, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    have rounding : roundEven (num <<< 1074) (den <<< shift) = mantissa := by
      rw [numerator]
      apply roundEven_exact
      rw [Nat.shiftLeft_eq]
      exact Nat.mul_pos positive (Nat.two_pow_pos _)
    simp [round, zeroNum, chosen, show ¬ 2045 < shift by omega, rounding, Nat.ne_of_lt mantRange]

theorem printed_ratio_roundtrip (sign : Bool) (shift mantissa precision : Nat)
    (enough : 1074 ≤ precision) (expRange : shift ≤ 2045) (mantRange : mantissa < 2 ^ 53)
    (canonical : shift = 0 ∨ 2 ^ 52 ≤ mantissa) :
    round sign (roundEven ((mantissa <<< shift) * 10 ^ precision) denominator) (10 ^ precision) =
      .finite sign shift mantissa := by
  apply round_represented sign _ _ shift mantissa (Nat.pow_pos (by decide)) expRange mantRange canonical
  rw [Nat.shiftLeft_eq]
  change roundEven ((mantissa <<< shift) * 10 ^ precision) denominator * denominator =
    10 ^ precision * (mantissa <<< shift)
  rw [Nat.mul_comm (roundEven _ _) denominator, Nat.mul_comm (10 ^ precision)]
  exact print_scaled_exact _ _ enough

theorem fmod_common_mantissa (ea eb a b : Nat) (hb : 0 < b)
    (left : a < 2 ^ 53) (right : b < 2 ^ 53) :
    (a <<< (ea - min ea eb)) % (b <<< (eb - min ea eb)) < 2 ^ 53 := by
  by_cases order : ea ≤ eb
  · rw [Nat.min_eq_left order, Nat.sub_self, Nat.shiftLeft_zero]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) left
  · have smaller : eb ≤ ea := by omega
    rw [Nat.min_eq_right smaller, Nat.sub_self, Nat.shiftLeft_zero]
    exact Nat.lt_trans (Nat.mod_lt _ hb) right

theorem normalize_representable (sign : Bool) (shift mantissa : Nat) (exponent : shift ≤ 2045)
    (mantRange : mantissa < 2 ^ 53) :
    ∃ e m, normalize sign shift mantissa = .finite sign e m ∧ e ≤ 2045 ∧
      m < 2 ^ 53 ∧ (e = 0 ∨ 2 ^ 52 ≤ m) := by
  by_cases empty : mantissa = 0
  · exact ⟨0, 0, by simp [normalize, empty, zero], by decide, by decide, Or.inl rfl⟩
  · let width := mantissa.log2
    let offset := min shift (52 - width)
    let scaled := mantissa <<< offset
    have widthBound : width < 53 := (Nat.log2_lt empty).mpr mantRange
    have offsetBound : offset ≤ shift := Nat.min_le_left _ _
    have total : width + offset ≤ 52 := by
      have h : offset ≤ 52 - width := Nat.min_le_right _ _
      omega
    refine ⟨shift - offset, scaled, by simp [normalize, empty, offset, width, scaled],
      by omega, ?_, ?_⟩
    · rw [show scaled = mantissa * 2 ^ offset from Nat.shiftLeft_eq _ _]
      calc
        _ < 2 ^ (width + 1) * 2 ^ offset := (Nat.mul_lt_mul_right (Nat.two_pow_pos _)).mpr Nat.lt_log2_self
        _ = 2 ^ (width + 1 + offset) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ 53 := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    · by_cases short : shift ≤ 52 - width
      · left
        simp [offset, Nat.min_eq_left short]
      · right
        have full : width + offset = 52 := by
          have eq : offset = 52 - width := Nat.min_eq_right (by omega)
          omega
        rw [← full, Nat.pow_add, show scaled = mantissa * 2 ^ offset from Nat.shiftLeft_eq _ _]
        exact Nat.mul_le_mul_right _ (Nat.log2_self_le empty)

theorem fmod_representable (sa sb : Bool) (ea eb a b : Nat)
    (expRange : ea ≤ 2045) (nonzero : 0 < b) (left : a < 2 ^ 53) (right : b < 2 ^ 53) :
    ∃ shift mantissa,
      fmod (.finite sa ea a) (.finite sb eb b) = .finite sa shift mantissa ∧
      shift ≤ 2045 ∧ mantissa < 2 ^ 53 ∧ (shift = 0 ∨ 2 ^ 52 ≤ mantissa) := by
  let common := min ea eb
  have exp : common ≤ 2045 := Nat.le_trans (Nat.min_le_left _ _) expRange
  simpa [fmod, fmodFinite, common, Nat.ne_of_gt nonzero] using
    normalize_representable sa common ((a <<< (ea - common)) % (b <<< (eb - common))) exp
      (fmod_common_mantissa ea eb a b nonzero left right)

theorem print_parse_zero (sign : Bool) : parse (print 0 (zero sign)) = some (zero sign) := by
  cases sign <;> decide +kernel

end Tmuxspec.Format.Binary64
