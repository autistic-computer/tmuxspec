import Tmuxspec.Format.Types

namespace Tmuxspec.Format.Regex

open Tmuxspec.Find (CharacterTable)
open Tmuxspec.Find.FnmatchImpl (Symbol)

def readUnit (input : Bytes) : Option (Nat × Nat) := do
  let lead ← input.head?
  let first := lead.toNat
  if first < 128 then return (first, 1)
  let (size, mask, lower) ←
    if first < 194 then none
    else if first < 224 then some (2, 31, 0x80)
    else if first < 240 then some (3, 15, 0x800)
    else if first < 248 then some (4, 7, 0x10000)
    else if first < 252 then some (5, 3, 0x200000)
    else if first < 254 then some (6, 1, 0x4000000)
    else none
  let tail := input.tail.take (size - 1)
  let point := tail.foldl (fun n b => n * 64 + (b.toNat - 128)) (first &&& mask)
  if tail.length == size - 1 && tail.all (fun b => 128 ≤ b && b < 192) && lower ≤ point then
    return (point, size)
  else none

def surrogate (n : Nat) : Bool := 0xd800 ≤ n && n ≤ 0xdfff

def tokens (input : Bytes) : List Symbol :=
  match input with
  | [] => []
  | lead :: tail =>
    match readUnit input with
    | some (n, size) =>
      if size > 1 && !surrogate n then
        .multibyte n ((input.take size).map UInt8.toNat) :: tokens (tail.drop (size - 1))
      else .byte lead.toNat :: tokens tail
    | none => .byte lead.toNat :: tokens tail
termination_by input.length
decreasing_by all_goals simp <;> omega

inductive BracketAtom where
  | undecodable
  | literal (point : Nat)
  | range (lo hi : Nat)
  | named (name : String)
deriving Inhabited

inductive Assertion where
  | first | last | bufFirst | bufLast | boundary | interior | wordStart | wordEnd
deriving Inhabited, BEq

inductive Expr where
  | never
  | empty
  | literal (symbol : Symbol)
  | dot
  | bracket (negated : Bool) (atoms : List BracketAtom)
  | space (negated : Bool)
  | word (negated : Bool)
  | assertion (test : Assertion)
  | reference (id : Nat)
  | capture (id : Nat) (body : Expr)
  | sequence (first rest : Expr)
  | alternate (first second : Expr)
  | repeat (body : Expr) (minimum : Nat) (maximum : Option Nat) (interval : Bool)
deriving Inhabited

def point (table : CharacterTable) (fold : Bool) (n : Nat) : Nat :=
  if fold then Tmuxspec.Find.foldUpper table n else n

def bracketSymbol : List Symbol → Option (Symbol × List Symbol)
  | .byte 91 :: .byte marker :: rest =>
    if marker == 46 || marker == 61 then do
      let ([c@(.byte _)], rest) ← Tmuxspec.Find.takeBracketWord marker rest | none
      return (c, rest)
    else some (.byte 91, .byte marker :: rest)
  | c :: rest => some (c, rest)
  | [] => none

def rangeSymbol (input : List Symbol) : Option (Symbol × List Symbol) :=
  match input with
  | .byte 91 :: .byte 58 :: _ | .byte 91 :: .byte 61 :: _ => none
  | _ => bracketSymbol input

def parseBracket (table : CharacterTable) (fold : Bool) :
    Nat → Bool → List Symbol → Option (List BracketAtom × List Symbol)
  | 0, _, _ => none
  | fuel + 1, first, input =>
    let more := fun atom rest => (parseBracket table fold fuel false rest).map
      (fun (atoms, tail) => (atom :: atoms, tail))
    if !first && input.head? == some (.byte 45) && input.tail.head? != some (.byte 93) then none
    else match input with
    | .byte 93 :: tail => if first then
        match tail with
        | .byte 45 :: (bound@(_ :: _)) =>
          if bound.head? == some (.byte 93) then more (.literal 93) tail
          else do
            let (.byte hi, rest) ← rangeSymbol bound | none
            let hi := point table fold hi
            if hi < 93 then none else more (.range 93 hi) rest
        | _ => more (.literal 93) tail
      else some ([], tail)
    | .byte 91 :: .byte 58 :: rest => do
      let (name, tail) ← Tmuxspec.Find.takeBracketWord 58 rest
      let cls := Tmuxspec.Find.symbolsText name
      if cls == "combining" || !Tmuxspec.Find.characterClasses.contains cls then none
      else more (.named (if fold && (cls == "lower" || cls == "upper") then "alpha" else cls)) tail
    | _ => do
      let (symbol, rest) ← bracketSymbol input
      let lo := point table fold symbol.value
      let single := match symbol with
        | .byte n => if n ≥ 128 then BracketAtom.undecodable else .literal lo
        | .multibyte .. => .literal lo
      match rest with
      | .byte 45 :: (bound@(_ :: _)) =>
        if bound.head? == some (.byte 93) then more single rest
        else do
          let _ ← rangeSymbol input
          let .byte _ := symbol | none
          let (.byte hi, tail) ← rangeSymbol bound | none
          let hi := point table fold hi
          if lo > hi then none else more (.range lo hi) tail
      | _ => more single rest

def isDigit : Symbol → Bool
  | .byte c => 48 ≤ c && c ≤ 57
  | _ => false

def digits (xs : List Symbol) : Nat × List Symbol :=
  let digitRun := xs.takeWhile isDigit
  (digitRun.foldl (fun n c => n * 10 + c.value - 48) 0, xs.drop digitRun.length)

def intervalBounds (xs : List Symbol) : Option (Nat × Option Nat × List Symbol) := do
  let (lo, rest) := digits xs
  if lo > 32767 then none else
    match rest with
    | .byte 125 :: tail =>
      if xs.head?.any isDigit then some (lo, some lo, tail) else none
    | .byte 44 :: .byte 125 :: tail => some (lo, none, tail)
    | .byte 44 :: bound =>
      match digits bound with
      | (hi, .byte 125 :: tail) =>
        if bound.head?.any isDigit && lo ≤ hi && hi ≤ 32767 then some (lo, some hi, tail)
        else none
      | _ => none
    | _ => none

def Expr.quantifiable : Expr → Bool
  | .assertion _ => false
  | _ => true

def quantifiers : Nat → Expr → List Symbol → Option (Expr × List Symbol)
  | 0, _, _ => none
  | fuel + 1, body, input =>
    let next := fun a b interval rest =>
      if body.quantifiable then
        quantifiers fuel (if b == some 0 then .empty else .repeat body a b interval) rest
      else none
    match input with
    | .byte 42 :: rest => next 0 none false rest
    | .byte 43 :: rest => next 1 none false rest
    | .byte 63 :: rest => next 0 (some 1) false rest
    | .byte 123 :: rest => do
      let (a, b, tail) ← intervalBounds rest
      next a b true tail
    | _ => some (body, input)

def escape (closed : List Nat) (c : Symbol) : Option Expr :=
  match c with
  | .byte 119 => some (.word false)
  | .byte 87 => some (.word true)
  | .byte 115 => some (.space false)
  | .byte 83 => some (.space true)
  | .byte 98 => some (.assertion .boundary)
  | .byte 66 => some (.assertion .interior)
  | .byte 60 => some (.assertion .wordStart)
  | .byte 62 => some (.assertion .wordEnd)
  | .byte 96 => some (.assertion .bufFirst)
  | .byte 39 => some (.assertion .bufLast)
  | .byte d =>
    if 49 ≤ d && d ≤ 57 then
      if closed.contains (d - 48) then some (.reference (d - 48)) else none
    else some (.literal c)
  | _ => some (.literal c)

def sequence : List Expr → Expr
  | [] => .empty
  | [x] => x
  | x :: xs => .sequence x (sequence xs)

def alternate (left right : Expr) : Expr :=
  match left, right with
  | .empty, _ => .alternate right .empty
  | _, _ => .alternate left right

def joinBranch : Option Expr → Expr → Expr
  | none, current => current
  | some left, current => alternate left current

def parse (table : CharacterTable) (fold : Bool) : Nat → Bool → Nat → List Nat → List Nat →
    Option Expr → List Nat → List Expr → List Symbol → Option (Expr × Nat × List Nat × List Symbol)
  | 0, _, _, _, _, _, _, _, _ => none
  | fuel + 1, grouped, fresh, inherited, branchClosed, prior, closed, reversed, input =>
    match input with
    | [] => if grouped then none
        else some (joinBranch prior (sequence reversed.reverse), fresh, branchClosed ++ closed, [])
    | .byte 124 :: tail =>
      parse table fold fuel grouped fresh inherited (branchClosed ++ closed)
        (some (joinBranch prior (sequence reversed.reverse))) inherited [] tail
    | .byte 41 :: tail =>
      if grouped then some (joinBranch prior (sequence reversed.reverse), fresh, branchClosed ++ closed, tail)
      else
        let finish := fun a => do
          let (body, after) ← quantifiers (tail.length + 1) a tail
          parse table fold fuel grouped fresh inherited branchClosed prior closed (body :: reversed) after
        finish (.literal (.byte 41))
    | c :: rest => do
      let (a, fresh, closed, rest) ← match c with
        | .byte 40 => do
          let (body, after, inner, tail) ← parse table fold fuel true (fresh + 1) closed [] none closed [] rest
          some (.capture fresh body, after, fresh :: inner, tail)
        | .byte 91 => do
          let neg := rest.head? == some (.byte 94)
          let (atoms, tail) ← parseBracket table fold (rest.length + 1) true
            (if neg then rest.tail else rest)
          some (.bracket neg atoms, fresh, closed, tail)
        | .byte 92 => do
          let escaped ← rest.head?
          let a ← escape closed escaped
          some (a, fresh, closed, rest.tail)
        | .byte 46 => some (.dot, fresh, closed, rest)
        | .byte 94 => some (.assertion .first, fresh, closed, rest)
        | .byte 36 => some (.assertion .last, fresh, closed, rest)
        | .byte 42 | .byte 43 | .byte 63 | .byte 123 => none
        | _ => some (.literal c, fresh, closed, rest)
      let (a, rest) ← quantifiers (rest.length + 1) a rest
      parse table fold fuel grouped fresh inherited branchClosed prior closed (a :: reversed) rest

def compile (table : CharacterTable) (fold : Bool) (pattern : Bytes) : Option Expr :=
  (parse table fold (pattern.length + 1) false 1 [] [] none [] [] (tokens pattern)).map (·.1)

end Tmuxspec.Format.Regex
