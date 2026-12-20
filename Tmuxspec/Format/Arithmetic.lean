import Tmuxspec.Format.Binary64

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

inductive ArithmeticOp where
  | add | subtract | multiply | divide | remainder
  | eq | ne | lt | le | gt | ge
deriving DecidableEq

def arithmeticOp (input : Bytes) : Option ArithmeticOp :=
  match input with
  | [43] => some .add
  | [45] => some .subtract
  | [42] => some .multiply
  | [47] => some .divide
  | [37] | [109] => some .remainder
  | [61, 61] => some .eq
  | [33, 61] => some .ne
  | [60] => some .lt
  | [60, 61] => some .le
  | [62] => some .gt
  | [62, 61] => some .ge
  | _ => none

def binaryArithmetic (op : ArithmeticOp) (a b : Binary64) : Binary64 :=
  let truth := fun bit => Binary64.fromInt (if bit then 1 else 0)
  let ordering := a.compare b
  let epsilon := Binary64.round false 1 1000000000
  match op with
  | .add => a.add b
  | .subtract => a.sub b
  | .multiply => a.mul b
  | .divide => a.div b
  | .remainder => a.fmod b
  | .eq => truth ((a.sub b).abs.compare epsilon == some .lt)
  | .ne => truth ((a.sub b).abs.compare epsilon == some .gt)
  | .lt => truth (ordering == some .lt)
  | .le => truth (ordering == some .lt || ordering == some .eq)
  | .gt => truth (ordering == some .gt)
  | .ge => truth (ordering == some .gt || ordering == some .eq)

def expressionValue (floating : Bool) (precision : Nat) (op : ArithmeticOp)
    (a b : Binary64) : Bytes :=
  let value := if floating then binaryArithmetic op a b
    else (binaryArithmetic op a.integral b.integral).integral
  value.print precision

def arithmetic (eval : Bytes → Result) (modifier : Modifier) (body : Bytes) : Result := do
  let some op := arithmeticOp (modifier.args.headD []) | return []
  let floating := (modifier.args[1]?.getD []).contains 102
  let some precision := (match modifier.args[2]? with
    | some input => number input (-100) 100
    | none => some (if floating then 2 else 0)) | return []
  let some (left, right) := choose body | return []
  let left ← eval left
  let right ← eval right
  let some a := Binary64.parse left | return []
  let some b := Binary64.parse right | return []
  return expressionValue floating (if precision < 0 then 6 else precision.toNat) op a b

end Tmuxspec.Format
