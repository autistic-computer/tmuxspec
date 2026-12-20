import Tmuxspec.Find.Types

namespace Tmuxspec.Find

inductive PrimClass where
  | alpha | lower | upper | punct | combining
deriving DecidableEq, Repr

namespace FnmatchImpl

inductive Symbol where
  | byte (value : Nat)
  | multibyte (value : Nat) (encoding : List Nat)
deriving DecidableEq

def Symbol.value : Symbol → Nat
  | .byte n | .multibyte n _ => n

def Symbol.bytes : Symbol → List Nat
  | .byte n => [n]
  | .multibyte _ bs => bs

private def between (lo hi n : Nat) : Bool :=
  decide (lo ≤ n ∧ n ≤ hi)

private def multibyteShape (lead : Nat) : Option (Nat × Nat × Nat) :=
  if between 0xc2 0xdf lead then some (1, 0xc0, 0x80)
  else if between 0xe0 0xef lead then some (2, 0xe0, 0x800)
  else if between 0xf0 0xf7 lead then some (3, 0xf0, 0x10000)
  else if between 0xf8 0xfb lead then some (4, 0xf8, 0x200000)
  else if between 0xfc 0xfd lead then some (5, 0xfc, 0x4000000)
  else none

def decode : List Nat → Option (List Symbol)
  | [] => some []
  | lead :: rest =>
    if lead < 0x80 then
      (decode rest).map (Symbol.byte lead :: ·)
    else
      match multibyteShape lead with
      | none => none
      | some (count, base, minimum) =>
        let suffix := rest.take count
        let value := suffix.foldl (fun n byte => n * 64 + (byte - 0x80)) (lead - base)
        if suffix.length == count && suffix.all (between 0x80 0xbf) &&
            decide (minimum ≤ value) && !between 0xd800 0xdfff value then
          (decode (rest.drop count)).map (Symbol.multibyte value (lead :: suffix) :: ·)
        else none
termination_by bs => bs.length
decreasing_by
  · simp
  · simp only [List.length_cons, List.length_drop]
    omega

private inductive CharClass where
  | alnum | alpha | blank | cntrl | digit | graph
  | lower | print | punct | space | upper | xdigit | combining

private def lookupClass (name : List Nat) : Option CharClass :=
  match String.ofList (name.map Char.ofNat) with
  | "alnum" => some .alnum
  | "alpha" => some .alpha
  | "blank" => some .blank
  | "cntrl" => some .cntrl
  | "digit" => some .digit
  | "graph" => some .graph
  | "lower" => some .lower
  | "print" => some .print
  | "punct" => some .punct
  | "space" => some .space
  | "upper" => some .upper
  | "xdigit" => some .xdigit
  | "combining" => some .combining
  | _ => none

private def inClass (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (cls : CharClass) (n : Nat) : Bool :=
  if n ≥ 0x80 && (!wide || n > 0x10ffff) then false
  else
    let primitive := fun cls ascii => if n < 0x80 then ascii else nonAscii cls n
    let lower := between 0x61 0x7a n
    let upper := between 0x41 0x5a n
    let digit := between 0x30 0x39 n
    let alpha := primitive .alpha (lower || upper)
    let alnum := alpha || digit
    let punct := primitive .punct (between 0x21 0x7e n && !(lower || upper || digit))
    let graph := alnum || punct
    let separator := between 0x2028 0x2029 n
    let blank := n == 0x09 || n == 0x20 || n == 0x1680 ||
      between 0x2000 0x2006 n || between 0x2008 0x200a n ||
      n == 0x205f || n == 0x3000
    match cls with
    | .alnum => alnum
    | .alpha => alpha
    | .blank => blank
    | .cntrl => n ≤ 0x1f || between 0x7f 0x9f n || separator
    | .digit => digit
    | .graph => graph
    | .lower => primitive .lower lower
    | .print => graph || (blank && n != 0x09)
    | .punct => punct
    | .space => blank || between 0x0a 0x0d n || separator
    | .upper => primitive .upper upper
    | .xdigit => digit || between 0x41 0x46 n || between 0x61 0x66 n
    | .combining => primitive .combining false

private structure Remainder (input : List Symbol) where
  symbols : List Symbol
  length_le : symbols.length ≤ input.length

private def Remainder.here (xs : List Symbol) : Remainder xs :=
  ⟨xs, Nat.le_refl _⟩

private def Remainder.lift {xs ys : List Symbol} (r : Remainder xs)
    (h : xs.length ≤ ys.length) : Remainder ys :=
  ⟨r.symbols, Nat.le_trans r.length_le h⟩

private def Remainder.cons {xs : List Symbol} {x : Symbol} (r : Remainder xs) :
    Remainder (x :: xs) :=
  r.lift (by simp)

private inductive ClassScan (input : List Symbol) where
  | closed (name : List Nat) (rest : Remainder input)
  | fallback
  | overflow

private def scanClass (left : Nat) (input : List Symbol) : ClassScan input :=
  if left = 0 then .overflow
  else
    match input with
    | .byte 0x3a :: .byte 0x5d :: rest => .closed [] ⟨rest, by simp; omega⟩
    | .byte c :: rest =>
      if between 0x61 0x79 c then
        match scanClass (left - 1) rest with
        | .closed name after => .closed (c :: name) after.cons
        | .fallback => .fallback
        | .overflow => .overflow
      else .fallback
    | _ => .fallback
termination_by input.length
decreasing_by simp

private def scanEquivalence : (input : List Symbol) →
    Option (Symbol × Remainder input)
  | c :: .byte 0x3d :: .byte 0x5d :: rest => some (c, ⟨rest, by simp <;> omega⟩)
  | _ => none

private def scanCollating : (input : List Symbol) →
    Option (List Symbol × Remainder input)
  | .byte 0x2e :: .byte 0x5d :: rest => some ([], ⟨rest, by simp <;> omega⟩)
  | c :: rest => (scanCollating rest).map fun (body, after) => (c :: body, after.cons)
  | [] => none

private inductive BracketEnd (input : List Symbol) where
  | closed (hit : Bool) (rest : Remainder input)
  | unterminated
  | malformed

private def BracketEnd.lift {xs ys : List Symbol} (r : BracketEnd xs)
    (h : xs.length ≤ ys.length) : BracketEnd ys :=
  match r with
  | .closed hit rest => .closed hit (rest.lift h)
  | .unterminated => .unterminated
  | .malformed => .malformed

private def skipMatched (input : List Symbol) : BracketEnd input :=
  match input with
  | [] => .unterminated
  | .byte 0x5d :: rest => .closed true ⟨rest, by simp <;> omega⟩
  | .byte 0x5c :: _ :: rest => (skipMatched rest).lift (by simp <;> omega)
  | [.byte 0x5c] => .malformed
  | .byte 0x5b :: .byte 0x3a :: body =>
    match scanClass 2047 body with
    | .closed _ rest => (skipMatched rest.symbols).lift (by
        have := rest.length_le
        simp
        omega)
    | .fallback => (skipMatched (.byte 0x3a :: body)).lift (by simp)
    | .overflow => .malformed
  | .byte 0x5b :: .byte 0x3d :: body =>
    match scanEquivalence body with
    | some (_, rest) => (skipMatched rest.symbols).lift (by
        have := rest.length_le
        simp
        omega)
    | none => .malformed
  | .byte 0x5b :: .byte 0x2e :: body =>
    match scanCollating body with
    | some (_, rest) => (skipMatched rest.symbols).lift (by
        have := rest.length_le
        simp
        omega)
    | none => .malformed
  | _ :: rest => (skipMatched rest).lift (by simp <;> omega)
termination_by input.length
decreasing_by
  all_goals
    try have := Remainder.length_le (input := body) (by assumption)
    simp <;> omega

private def scanRangeEnd : (input : List Symbol) → Option (Symbol × Remainder input)
  | .byte 0x5b :: .byte 0x2e :: body =>
    match scanCollating body with
    | some ([c], rest) => some (c, rest.cons.cons)
    | _ => none
  | .byte 0x5c :: c :: rest => some (c, ⟨rest, by simp <;> omega⟩)
  | [.byte 0x5c] => none
  | c :: rest => some (c, ⟨rest, by simp <;> omega⟩)
  | [] => none

private def inRange (wide : Bool) (lo hi c : Nat) : Bool :=
  if wide && hi ≥ 0x100 then lo == c
  else between lo hi c

private def rangeStart (wide collating : Bool) (c target : Symbol) (rest : List Symbol) :
    Option (Bool × Remainder rest) :=
  match rest with
  | .byte 0x2d :: .byte 0x5d :: tail =>
    some (!collating && decide (c = target), .here (.byte 0x2d :: .byte 0x5d :: tail))
  | .byte 0x2d :: bound =>
    if bound.isEmpty && decide (c = target) then
      some (true, .here (.byte 0x2d :: bound))
    else if wide && target.value ≥ 0x100 then
      some (false, ⟨bound.drop 1, by simp; omega⟩)
    else
      (scanRangeEnd bound).map fun (endpoint, after) =>
        (inRange wide c.value endpoint.value target.value, after.cons)
  | suffix => some (decide (c = target), .here suffix)

private def parseAtom (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (c target : Symbol) (rest : List Symbol) : Option (Bool × Remainder rest) :=
  match c, rest with
  | .byte 0x5c, next :: tail =>
    (rangeStart wide false next target tail).map fun (hit, after) => (hit, after.cons)
  | .byte 0x5c, [] => none
  | .byte 0x5b, .byte 0x3a :: body =>
    match scanClass 2048 body with
    | .closed name after =>
      (lookupClass name).map fun cls => (inClass wide nonAscii cls target.value, after.cons)
    | .fallback => rangeStart wide false c target (.byte 0x3a :: body)
    | .overflow => none
  | .byte 0x5b, .byte 0x3d :: body =>
    match scanEquivalence body with
    | some (x, after) => some (decide (x = target), after.cons)
    | none => rangeStart wide false c target (.byte 0x3d :: body)
  | .byte 0x5b, .byte 0x2e :: body =>
    match scanCollating body with
    | some ([x], afterSymbol) =>
      (rangeStart wide true x target afterSymbol.symbols).map fun (hit, after) =>
        (hit, (after.lift afterSymbol.length_le).cons)
    | _ => none
  | token, suffix => rangeStart wide false token target suffix

private def bracketBody (wide : Bool) (nonAscii : PrimClass → Nat → Bool) (target : Symbol)
    (first : Bool) (input : List Symbol) : BracketEnd input :=
  match input with
  | [] => .unterminated
  | c :: rest =>
    if !first && decide (c = .byte 0x5d) then .closed false ⟨rest, by simp <;> omega⟩
    else
      match parseAtom wide nonAscii c target rest with
      | none => .malformed
      | some (hit, after) =>
        let endResult := if hit then skipMatched after.symbols
          else bracketBody wide nonAscii target false after.symbols
        endResult.lift (by have := after.length_le; simp; omega)
termination_by input.length
decreasing_by have := after.length_le; simp; omega

private def bracketStep (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (target : Symbol) (input : List Symbol) : Option (Remainder input) :=
  let finish := fun (input : List Symbol) neg (result : BracketEnd input) =>
    match result with
    | .closed hit after => if hit != neg then some after else none
    | .unterminated => if target = Symbol.byte 0x5b then some (.here input) else none
    | .malformed => none
  match input with
  | .byte 0x21 :: rest | .byte 0x5e :: rest =>
    finish _ true ((bracketBody wide nonAscii target true rest).lift (by simp))
  | suffix => finish suffix false (bracketBody wide nonAscii target true suffix)

private def step (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (c : Symbol) (rest : List Symbol) (target : Symbol) : Option (Remainder rest) :=
  if c = .byte 0x3f then some (.here rest)
  else if c = .byte 0x5c then
    match rest with
    | [] => none
    | next :: tail => if next = target then some ⟨tail, by simp⟩ else none
  else if c = .byte 0x5b then bracketStep wide nonAscii target rest
  else if c = target then some (.here rest) else none

private def matchSegment (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (pattern name : List Symbol) : Option (Remainder pattern × List Symbol) :=
  match pattern with
  | [] => if name.isEmpty then some (.here [], []) else none
  | .byte 0x2a :: tail => some (.here (.byte 0x2a :: tail), name)
  | c :: rest =>
    match name with
    | [] => none
    | target :: tail =>
      match step wide nonAscii c rest target with
      | none => none
      | some next =>
        (matchSegment wide nonAscii next.symbols tail).map fun (after, remaining) =>
          ((after.lift next.length_le).cons, remaining)
termination_by pattern.length
decreasing_by have := next.length_le; simp; omega

private def collapseStars : (pattern : List Symbol) → List Symbol →
    Option (Remainder pattern × List Symbol)
  | pattern, name =>
    match pattern with
    | .byte 0x2a :: rest =>
      (collapseStars rest name).map fun (after, tail) => (after.cons, tail)
    | .byte 0x3f :: rest =>
      match name with
      | [] => none
      | _ :: tail => (collapseStars rest tail).map fun (after, remain) => (after.cons, remain)
    | suffix => some (.here suffix, name)

private def findFirstSegment (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (pattern : List Symbol) : List Symbol → Option (Remainder pattern × List Symbol)
  | [] => none
  | c :: rest =>
    match matchSegment wide nonAscii pattern (c :: rest) with
    | some hit => some hit
    | none => findFirstSegment wide nonAscii pattern rest

def matchCore (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (pattern name : List Symbol) : Bool :=
  match pattern with
  | [] => name.isEmpty
  | c :: rest =>
    if c = .byte 0x2a then
      match collapseStars rest name with
      | none => false
      | some (next, remaining) =>
        if next.symbols.isEmpty then true
        else
          match findFirstSegment wide nonAscii next.symbols remaining with
          | none => false
          | some (after, tail) => matchCore wide nonAscii after.symbols tail
    else
      match name with
      | [] => false
      | target :: tail =>
        match step wide nonAscii c rest target with
        | none => false
        | some next => matchCore wide nonAscii next.symbols tail
termination_by pattern.length
decreasing_by
  · have := next.length_le
    have := after.length_le
    simp
    omega
  · have := next.length_le
    simp
    omega

def LiteralSymbol (c : Symbol) : Prop :=
  c ≠ .byte 0x2a ∧ c ≠ .byte 0x3f ∧ c ≠ .byte 0x5b ∧ c ≠ .byte 0x5c

theorem matchCore_nil (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (name : List Symbol) : matchCore wide nonAscii [] name = name.isEmpty := by
  rw [matchCore.eq_def]

theorem matchCore_literal_nil (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (c : Symbol) (rest : List Symbol) (hc : LiteralSymbol c) :
    matchCore wide nonAscii (c :: rest) [] = false := by
  rw [matchCore.eq_def]
  simp [hc.1]

theorem matchCore_literal_cons (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (c target : Symbol) (rest tail : List Symbol) (hc : LiteralSymbol c) :
    matchCore wide nonAscii (c :: rest) (target :: tail) =
      (if c = target then matchCore wide nonAscii rest tail else false) := by
  rw [matchCore.eq_def]
  obtain ⟨noStar, noQuestion, noBracket, noEscape⟩ := hc
  by_cases h : c = target
  · subst target
    simp [noStar, noQuestion, noBracket, noEscape, step, Remainder.here]
  · simp [noStar, noQuestion, noBracket, noEscape, step, h]

theorem matchCore_star (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (name : List Symbol) : matchCore wide nonAscii [.byte 0x2a] name = true := by
  rw [matchCore.eq_def]
  simp [collapseStars, Remainder.here]

theorem matchCore_question (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (name : List Symbol) :
    matchCore wide nonAscii [.byte 0x3f] name = true ↔ name.length = 1 := by
  rw [matchCore.eq_def]
  cases name with
  | nil => simp
  | cons c rest =>
    simp [step, Remainder.here, matchCore_nil]

theorem matchCore_escape (wide : Bool) (nonAscii : PrimClass → Nat → Bool)
    (c : Symbol) (name : List Symbol) :
    matchCore wide nonAscii [.byte 0x5c, c] name = true ↔ name = [c] := by
  rw [matchCore.eq_def]
  cases name with
  | nil => simp
  | cons target rest =>
    by_cases h : c = target
    · subst target
      simp [step, matchCore_nil]
    · simp [step, h, Ne.symm h]

def wideMatch (nonAscii : PrimClass → Nat → Bool) (pattern name : List Nat) : Bool :=
  match decode pattern, decode name with
  | some p, some n => matchCore true nonAscii p n
  | _, _ => false

end FnmatchImpl

def fnmatchWith (nonAscii : PrimClass → Nat → Bool) (pattern name : Bytes) : Bool :=
  let p := pattern.map UInt8.toNat
  let n := name.map UInt8.toNat
  FnmatchImpl.wideMatch nonAscii p n ||
    FnmatchImpl.matchCore false nonAscii (p.map .byte) (n.map .byte)

def fnmatch (pattern name : Bytes) : Bool := fnmatchWith (fun _ _ => false) pattern name

end Tmuxspec.Find
