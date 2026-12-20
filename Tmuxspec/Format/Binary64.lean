import Tmuxspec.Format.Scalar

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

inductive Binary64 where
  | finite (negative : Bool) (shift significand : Nat)
  | infinity (negative : Bool)
  | nan (negative : Bool) (payload : Nat := 0)
deriving DecidableEq, Repr

namespace Binary64

def negative : Binary64 → Bool
  | .finite sign _ _ | .infinity sign | .nan sign _ => sign

def zero (negative : Bool := false) : Binary64 := .finite negative 0 0

def isZero : Binary64 → Bool
  | .finite _ _ significand => significand == 0
  | _ => false

def signed (negative : Bool) (n : Nat) : Int :=
  if negative then -(Int.ofNat n) else Int.ofNat n

def denominator : Nat := 2 ^ 1074

def coefficient : Binary64 → Option Int
  | .finite sign shift significand => some (signed sign (significand <<< shift))
  | _ => none

def roundEven (num den : Nat) : Nat :=
  let quotient := num / den
  let remainder := num % den
  if den < 2 * remainder ∨ (den = 2 * remainder ∧ quotient % 2 = 1) then quotient + 1
  else quotient

def quantizationShift (num den : Nat) : Nat :=
  ((num <<< 1074) / den).log2 - 52

def round (negative : Bool) (num den : Nat) : Binary64 :=
  if num == 0 then zero negative
  else
    let shift := quantizationShift num den
    if shift > 2045 then .infinity negative
    else
      let mantissa := roundEven (num <<< 1074) (den <<< shift)
      if mantissa == 2 ^ 53 then
        if shift == 2045 then .infinity negative else .finite negative (shift + 1) (2 ^ 52)
      else .finite negative shift mantissa

def roundInt (num : Int) (den : Nat) (negativeZero : Bool := false) : Binary64 :=
  round (num < 0 || (num == 0 && negativeZero)) num.natAbs den

def fromInt (value : Int) : Binary64 := roundInt value 1

def neg : Binary64 → Binary64
  | .finite sign shift significand => .finite (!sign) shift significand
  | .infinity sign => .infinity (!sign)
  | .nan sign payload => .nan (!sign) payload

def abs (value : Binary64) : Binary64 :=
  if value.negative then value.neg else value

def addFinite (a b : Int) (negativeZero : Bool) : Binary64 :=
  roundInt (a + b) denominator negativeZero

def add (left right : Binary64) : Binary64 :=
  match left, right with
  | .nan sign payload, _ | _, .nan sign payload => .nan sign payload
  | .infinity a, .infinity b => if a == b then .infinity a else .nan true
  | .infinity sign, _ | _, .infinity sign => .infinity sign
  | .finite sa ea a, .finite sb eb b =>
    addFinite (signed sa (a <<< ea)) (signed sb (b <<< eb)) (sa && sb)

def sub (left right : Binary64) : Binary64 :=
  match left, right with
  | .nan sign payload, _ | _, .nan sign payload => .nan sign payload
  | _, _ => add left right.neg

def mul (left right : Binary64) : Binary64 :=
  let sign := left.negative != right.negative
  match left, right with
  | .nan neg payload, _ | _, .nan neg payload => .nan neg payload
  | .finite _ ea a, .finite _ eb b =>
    round sign ((a * b) <<< (ea + eb)) (denominator * denominator)
  | .infinity _, _ | _, .infinity _ =>
    if left.isZero || right.isZero then .nan true else .infinity sign

def div (left right : Binary64) : Binary64 :=
  let sign := left.negative != right.negative
  match left, right with
  | .nan neg payload, _ | _, .nan neg payload => .nan neg payload
  | .infinity _, .infinity _ => .nan true
  | .infinity _, _ => .infinity sign
  | _, .infinity _ => zero sign
  | .finite _ ea a, .finite _ eb b =>
    if b == 0 then
      if a == 0 then .nan true else .infinity sign
    else round sign (a <<< ea) (b <<< eb)

def normalize (sign : Bool) (shift mantissa : Nat) : Binary64 :=
  if mantissa == 0 then zero sign
  else
    let padding := min shift (52 - mantissa.log2)
    .finite sign (shift - padding) (mantissa <<< padding)

def fmodFinite (sign : Bool) (ea a eb b : Nat) : Binary64 :=
  let common := min ea eb
  normalize sign common ((a <<< (ea - common)) % (b <<< (eb - common)))

def fmod (left right : Binary64) : Binary64 :=
  match left, right with
  | .nan sa a, .nan sb b =>
    if a > b then .nan sa a else if b > a then .nan sb b else .nan (sa && sb) a
  | .nan neg payload, _ | _, .nan neg payload => .nan neg payload
  | .infinity _, _ => .nan true
  | .finite sign ea a, .infinity _ => .finite sign ea a
  | .finite sign ea a, .finite _ eb b =>
    if b == 0 then .nan true else fmodFinite sign ea a eb b

def compare (left right : Binary64) : Option Ordering :=
  match left, right with
  | .nan .., _ | _, .nan .. => none
  | .infinity a, .infinity b => some (Ord.compare b a)
  | .infinity sign, _ => some (if sign then .lt else .gt)
  | _, .infinity sign => some (if sign then .gt else .lt)
  | .finite sa ea a, .finite sb eb b => some (Ord.compare (signed sa (a <<< ea)) (signed sb (b <<< eb)))

def toLongLong (value : Binary64) : Int :=
  let minimum : Int := -9223372036854775808
  match value.coefficient with
  | none => minimum
  | some coefficient =>
    let n := coefficient.tdiv (Int.ofNat denominator)
    if minimum ≤ n && n < 9223372036854775808 then n else minimum

def integral (value : Binary64) : Binary64 :=
  fromInt value.toLongLong

def decimalDigit (byte : UInt8) : Bool := 48 ≤ byte && byte ≤ 57

def hexDigit (byte : UInt8) : Bool :=
  decimalDigit byte || (97 ≤ byte && byte ≤ 102)

def digitValue (byte : UInt8) : Nat :=
  if byte ≤ 57 then byte.toNat - 48 else byte.toNat - 87

def spaces (byte : UInt8) : Bool := byte == 32 || (9 ≤ byte && byte ≤ 13)

def readSign (input : Bytes) : Bool × Bytes :=
  if input.head? == some 45 then (true, input.tail)
  else if input.head? == some 43 then (false, input.tail)
  else (false, input)

def readDigits (input : Bytes) (base : Nat) (digit : UInt8 → Bool) : Nat × Nat × Bytes :=
  let digits := input.takeWhile digit
  (digits.foldl (fun n b => n * base + digitValue b) 0, digits.length, input.drop digits.length)

def readExponent (marker : UInt8) (input : Bytes) : Int × Bytes :=
  if input.head? != some marker then (0, input)
  else
    let (sign, raw) := readSign input.tail
    let (n, len, rest) := readDigits raw 10 decimalDigit
    if len == 0 then (0, input) else (signed sign n, rest)

structure Literal where
  negative : Bool
  magnitude : Nat
  radix : Nat
  exponent : Int
deriving Repr

def readLiteral (negative : Bool) (base : Nat) (digit : UInt8 → Bool)
    (marker : UInt8) (input : Bytes) : Option (Literal × Bytes) := do
  let (whole, wholeLength, tail) := readDigits input base digit
  let (fraction, fractionalLength, tail) :=
    if tail.head? == some 46 then readDigits tail.tail base digit else (0, 0, tail)
  if wholeLength + fractionalLength == 0 then failure
  let (exponent, rest) := readExponent marker tail
  let magnitude := whole * base ^ fractionalLength + fraction
  if base == 16 then
    return (⟨negative, magnitude, 2, exponent - 4 * Int.ofNat fractionalLength⟩, rest)
  return (⟨negative, magnitude, 10, exponent - Int.ofNat fractionalLength⟩, rest)

def roundLiteral (literal : Literal) : Binary64 :=
  let ⟨sign, magnitude, radix, exponent⟩ := literal
  if magnitude == 0 then zero sign
  else if exponent > 1024 then .infinity sign
  else if exponent < -(Int.ofNat magnitude.log2 + 1076) then zero sign
  else if exponent < 0 then round sign magnitude (radix ^ exponent.natAbs)
  else round sign (magnitude * radix ^ exponent.toNat) 1

def nanPayload (text : Bytes) : Nat :=
  let (base, text, digit) :=
    if text.take 2 == [48, 120] then (16, text.drop 2, hexDigit)
    else if text.head? == some 48 then (8, text, fun b => 48 ≤ b && b ≤ 55)
    else (10, text, decimalDigit)
  let (n, _, tail) := readDigits text base digit
  if tail.isEmpty then min n (2 ^ 64 - 1) % (2 ^ 51) else 0

def nanSuffix (input : Bytes) : Nat × Bytes :=
  if input.head? != some 40 then (0, input)
  else
    let payload := input.tail.takeWhile (fun b => decimalDigit b || (97 ≤ b && b ≤ 122) || b == 95)
    let tail := input.tail.drop payload.length
    if tail.head? == some 41 then (nanPayload payload, tail.tail) else (0, input)

def strtod (input : Bytes) : Binary64 × Bytes :=
  let raw := (cString input).dropWhile spaces
  let (sign, raw) := readSign raw
  let lower := raw.map Tmuxspec.Options.Colour.asciiLower
  let parsed : Option (Binary64 × Nat) :=
    if lower.take 3 == [105, 110, 102] then
      some (.infinity sign, if lower.take 8 == bytes "infinity" then 8 else 3)
    else if lower.take 3 == [110, 97, 110] then
      let (payload, tail) := nanSuffix (lower.drop 3)
      some (.nan sign payload, lower.length - tail.length)
    else
      let convert := fun (literal, tail) => (roundLiteral literal, lower.length - tail.length)
      let hexadecimal :=
        if lower.take 2 == [48, 120] then readLiteral sign 16 hexDigit 112 (lower.drop 2) else none
      ((hexadecimal.orElse fun _ => readLiteral sign 10 decimalDigit 101 lower).map convert)
  match parsed with
  | none => (zero, cString input)
  | some (number, consumed) => (number, raw.drop consumed)

def parse (input : Bytes) : Option Binary64 :=
  let (value, rest) := strtod input
  if rest.isEmpty then some value else none

def fixedMagnitude (precision rounded : Nat) : Bytes :=
  let scale := 10 ^ precision
  let integer := decimal (Int.ofNat (rounded / scale))
  if precision == 0 then integer
  else integer ++ [46] ++ decimalPad precision 48 (Int.ofNat (rounded % scale))

def print (precision : Nat) (value : Binary64) : Bytes :=
  let sign := if value.negative then [45] else []
  sign ++ match value with
  | .infinity _ => bytes "inf"
  | .nan .. => bytes "nan"
  | .finite _ shift significand =>
    fixedMagnitude precision (roundEven ((significand <<< shift) * 10 ^ precision) denominator)

end Binary64
end Tmuxspec.Format
