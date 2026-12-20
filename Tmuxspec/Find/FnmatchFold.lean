import Tmuxspec.Find.Fnmatch

namespace Tmuxspec.Find

open FnmatchImpl (Symbol)

instance : BEq Symbol := ⟨fun a b => decide (a = b)⟩

structure CharacterInfo where
  lower : Nat
  upper : Nat
  classes : Nat
deriving Inhabited

abbrev CharacterTable := Nat → Option CharacterInfo

def characterClasses : List String :=
  ["alnum", "alpha", "blank", "cntrl", "digit", "graph", "lower", "print",
    "punct", "space", "upper", "xdigit", "combining"]

def asciiLower (n : Nat) : Nat := if 65 ≤ n && n ≤ 90 then n + 32 else n

def asciiUpper (n : Nat) : Nat := if 97 ≤ n && n ≤ 122 then n - 32 else n

def asciiClass (cls : String) (n : Nat) : Bool :=
  let lower := 97 ≤ n && n ≤ 122
  let upper := 65 ≤ n && n ≤ 90
  let digit := 48 ≤ n && n ≤ 57
  let alpha := upper || lower
  let alnum := alpha || digit
  let graph := 33 ≤ n && n ≤ 126
  match cls with
  | "alnum" => alnum
  | "alpha" => alpha
  | "blank" => n == 9 || n == 32
  | "cntrl" => n < 32 || n == 127
  | "digit" => digit
  | "graph" => graph
  | "lower" => lower
  | "print" => graph || n == 32
  | "punct" => graph && !alnum
  | "space" => (9 ≤ n && n ≤ 13) || n == 32
  | "upper" => upper
  | "xdigit" => digit || (65 ≤ n && n ≤ 70) || (97 ≤ n && n ≤ 102)
  | _ => false

def charClass (table : CharacterTable) (cls : String) (point : Nat) : Bool :=
  if point < 128 then asciiClass cls point
  else match table point, characterClasses.idxOf? cls with
  | some info, some bit => info.classes.testBit bit
  | _, _ => false

def foldLower (table : CharacterTable) (n : Nat) : Nat :=
  if n < 128 then asciiLower n else (table n).map (·.lower) |>.getD n

def foldUpper (table : CharacterTable) (n : Nat) : Nat :=
  if n < 128 then asciiUpper n else (table n).map (·.upper) |>.getD n

def classPredicate (table : CharacterTable) (cls : PrimClass) (n : Nat) : Bool :=
  charClass table (match cls with
    | .alpha => "alpha"
    | .lower => "lower"
    | .upper => "upper"
    | .punct => "punct"
    | .combining => "combining") n

def symbolsText (symbols : List Symbol) : String :=
  String.ofList (symbols.map (fun symbol => Char.ofNat symbol.value))

def takeBracketWord (mark : Nat) : List Symbol → Option (List Symbol × List Symbol)
  | .byte m :: .byte 93 :: rest => if m == mark then some ([], rest) else
      (takeBracketWord mark (.byte 93 :: rest)).map fun (name, tail) => (.byte m :: name, tail)
  | c :: rest => (takeBracketWord mark rest).map fun (name, tail) => (c :: name, tail)
  | [] => none

def bracketEndpoint : List Symbol → Option (Symbol × List Symbol)
  | .byte 91 :: .byte 46 :: rest => do
    let ([c], tail) ← takeBracketWord 46 rest | none
    return (c, tail)
  | .byte 92 :: c :: rest => some (c, rest)
  | [.byte 92] => none
  | c :: rest => some (c, rest)
  | [] => none

inductive FoldedBracket where
  | closed (hit : Bool) (rest : List Symbol)
  | unclosed
  | invalid

def afterBracketHit : Nat → List Symbol → FoldedBracket
  | 0, _ | _, [] => .unclosed
  | fuel + 1, input =>
    match input with
    | .byte 93 :: rest => .closed true rest
    | .byte 92 :: _ :: rest => afterBracketHit fuel rest
    | [.byte 92] => .invalid
    | .byte 91 :: .byte 58 :: rest =>
      match takeBracketWord 58 rest with
      | some (_, after) => afterBracketHit fuel after
      | none => afterBracketHit fuel (.byte 58 :: rest)
    | .byte 91 :: .byte 61 :: rest =>
      match rest with
      | _ :: .byte 61 :: .byte 93 :: after => afterBracketHit fuel after
      | _ => .invalid
    | .byte 91 :: .byte 46 :: rest =>
      match takeBracketWord 46 rest with
      | some (_, after) => afterBracketHit fuel after
      | none => .invalid
    | _ :: rest => afterBracketHit fuel rest
    | [] => .unclosed

def foldBracket (table : CharacterTable) (wide : Bool) (target : Symbol) :
    Nat → Bool → List Symbol → FoldedBracket
  | 0, _, _ => .unclosed
  | fuel + 1, first, input =>
    let folded := fun (c : Symbol) => foldLower (if wide then table else fun _ => none) c.value
    let more := fun hit rest =>
      if hit then afterBracketHit fuel rest else foldBracket table wide target fuel false rest
    let range := fun c collating rest =>
      let equal := if collating then c == target else folded c == folded target
      match rest with
      | .byte 45 :: .byte 93 :: _ => more (equal && !collating) rest
      | .byte 45 :: (bound@(_ :: _)) =>
        match bracketEndpoint bound with
        | none => .invalid
        | some (endpoint, after) =>
          let lo := folded c
          let hi := folded endpoint
          let test := folded target
          more (if wide && hi ≥ 256 then lo == test && test < 256
            else lo ≤ test && test ≤ hi) after
      | _ => more equal rest
    match input with
    | [] => .unclosed
    | .byte 93 :: rest => if first then range (.byte 93) false rest else .closed false rest
    | .byte 92 :: c :: rest => range c false rest
    | [.byte 92] => .invalid
    | .byte 91 :: .byte 58 :: rest =>
      match takeBracketWord 58 rest with
      | none => range (.byte 91) false (.byte 58 :: rest)
      | some (name, after) =>
        let cls := symbolsText name
        if characterClasses.contains cls then
          more ((wide || target.value < 128) && charClass table cls target.value) after
        else .invalid
    | .byte 91 :: .byte 61 :: rest =>
      match rest with
      | c :: .byte 61 :: .byte 93 :: after => more (c == target) after
      | _ => range (.byte 91) false (.byte 61 :: rest)
    | .byte 91 :: .byte 46 :: rest =>
      match takeBracketWord 46 rest with
      | some ([c], after) => range c true after
      | _ => .invalid
    | c :: rest => range c false rest

def foldedMatchCore (table : CharacterTable) (wide : Bool) :
    Nat → List Symbol → List Symbol → Bool
  | 0, _, _ => false
  | fuel + 1, pattern, name =>
    let folded := fun (c : Symbol) => foldLower (if wide then table else fun _ => none) c.value
    let recurse := foldedMatchCore table wide fuel
    match pattern, name with
    | [], _ => name.isEmpty
    | .byte 42 :: rest, _ => recurse rest name || (!name.isEmpty && recurse pattern name.tail)
    | _, [] => false
    | .byte 63 :: rest, _ :: tail => recurse rest tail
    | .byte 92 :: c :: rest, target :: tail => folded c == folded target && recurse rest tail
    | [.byte 92], _ => false
    | .byte 91 :: rest, target :: tail =>
      let neg := rest.head?.any (fun c => c == .byte 33 || c == .byte 94)
      match foldBracket table wide (target) (rest.length + 1) true (if neg then rest.tail else rest) with
      | .closed hit after => hit != neg && recurse after tail
      | .unclosed => target == .byte 91 && recurse rest tail
      | .invalid => false
    | c :: rest, target :: tail => folded c == folded target && recurse rest tail

def lowerSymbol (table : CharacterTable) (symbol : Symbol) : Symbol :=
  let n := foldLower table symbol.value
  if n < 128 then .byte n else .multibyte n []

def fnmatchFold (table : CharacterTable) (pattern text : Bytes) : Bool :=
  if !pattern.contains 91 && pattern.all (· < 128) && text.all (· < 128) then
    fnmatch (pattern.map (fun b => (asciiLower b.toNat).toUInt8))
      (text.map (fun b => (asciiLower b.toNat).toUInt8))
  else
    let p := pattern.map UInt8.toNat
    let t := text.map UInt8.toNat
    let steps := p.length + t.length + 1
    let noBracket := !pattern.contains 91
    let byteMatch := fun _ : Unit =>
      if noBracket then FnmatchImpl.matchCore false (fun _ _ => false)
        (p.map (Symbol.byte ∘ asciiLower)) (t.map (Symbol.byte ∘ asciiLower))
      else foldedMatchCore table false steps (p.map .byte) (t.map .byte)
    match FnmatchImpl.decode p, FnmatchImpl.decode t with
    | some p, some t =>
      let wideMatch := if noBracket then FnmatchImpl.matchCore true (fun _ _ => false)
        (p.map (lowerSymbol table)) (t.map (lowerSymbol table))
      else foldedMatchCore table true steps p t
      wideMatch || byteMatch ()
    | _, _ => byteMatch ()

theorem fnmatch_fold_ascii (table : CharacterTable) (pattern text : Bytes)
    (hp : pattern.all (· < 128) = true) (ht : text.all (· < 128) = true)
    (noBracket : pattern.contains 91 = false) :
    fnmatchFold table pattern text =
      fnmatch (pattern.map (fun b => (asciiLower b.toNat).toUInt8))
        (text.map (fun b => (asciiLower b.toNat).toUInt8)) := by
  simp only [fnmatchFold, noBracket, hp, ht, Bool.not_false, Bool.true_and, ite_true]

example : fnmatchFold (fun _ => none) [91,91,58,117,112,112,101,114,58,93,93] [65] = true ∧
    fnmatch [91,91,58,117,112,112,101,114,58,93,93] [97] = false := by decide +kernel

end Tmuxspec.Find
