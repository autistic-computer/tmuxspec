import Tmuxspec.Layout.Geometry
import Tmuxspec.Layout.Ops

namespace Tmuxspec

namespace Cell

mutual
def layoutCompat : Cell → Option Cell
  | .pane id sx sy => some (.pane id sx sy)
  | .node d sx sy cs =>
    match layoutCompatList cs with
    | [] => none
    | [c] => some c
    | cs => some (.node d sx sy cs)
def layoutCompatList : List Cell → List Cell
  | [] => []
  | c :: cs => (layoutCompat c).toList ++ layoutCompatList cs
end

mutual
def mapIds (f : Nat → Nat) : Cell → Cell
  | .pane id sx sy => .pane (f id) sx sy
  | .node d sx sy cs => .node d sx sy (mapIdsList f cs)
def mapIdsList (f : Nat → Nat) : List Cell → List Cell
  | [] => []
  | c :: cs => mapIds f c :: mapIdsList f cs
end

end Cell

namespace LayoutV1

def maximum : Nat := 10000

def maxDepth : Nat := 1000

def checksum (body : List Char) : UInt16 :=
  body.foldl (fun sum ch => (sum >>> 1 ||| sum <<< 15) + ch.toNat.toUInt16) 0

def checksumChars (body : List Char) : List Char :=
  let sum := (checksum body).toNat
  [Nat.digitChar (sum / 4096), Nat.digitChar (sum / 256 % 16),
    Nat.digitChar (sum / 16 % 16), Nat.digitChar (sum % 16)]

def frame (body : List Char) : List Char := checksumChars body ++ ',' :: body

def printChars (c : Cell) : List Char :=
  frame (match c.layoutCompat with | some root => root.dumpChars 0 0 | none => [])

def print (c : Cell) : String := String.ofList (printChars c)

def isCWhitespace (ch : Char) : Bool :=
  ch == ' ' || (9 ≤ ch.toNat && ch.toNat ≤ 13)

def hexDigit (ch : Char) : Option Nat :=
  let lower := ch.toLower
  if ch.isDigit then some (ch.toNat - '0'.toNat)
  else if 'a' ≤ lower && lower ≤ 'f' then some (lower.toNat - 'a'.toNat + 10)
  else none

def scanHex (input : List Char) : Option UInt16 := do
  let (negative, digits) :=
    match input with
    | '-' :: rest => (true, rest)
    | '+' :: rest => (false, rest)
    | _ => (false, input)
  let digits := match digits with
    | '0' :: 'x' :: rest | '0' :: 'X' :: rest => rest
    | _ => digits
  let value ← digits.foldlM (fun n ch => (hexDigit ch).map (n * 16 + ·)) 0
  return (if negative then 0 - value.toUInt16 else value.toUInt16)

def frameBody : List Char → Option (List Char)
  | a :: b :: c :: d :: ',' :: body =>
    let header := [a, b, c, d]
    if header = checksumChars body || scanHex header == some (checksum body) then some body
    else none
  | _ => none

def readNumber (long : Bool) (input : List Char) : Option (Nat × List Char) :=
  let digits := input.takeWhile Char.isDigit
  if digits.isEmpty || (!long && digits.length > 5) then none
  else some (Nat.ofDigitChars 10 (digits.take 5) 0, input.dropWhile Char.isDigit)

def readField (separator : Char) (input : List Char) : Option (Nat × List Char) := do
  let (n, rest) ← readNumber false input
  match rest with
  | ch :: tail => if ch == separator then some (n, tail) else none
  | [] => none

def skipPaneId : List Char → List Char
  | ',' :: afterComma =>
    let afterDigits := afterComma.dropWhile Char.isDigit
    if afterDigits.head? == some 'x' then ',' :: afterComma else afterDigits
  | rest => rest

def readHeader (input : List Char) : Option (Nat × Nat × List Char) := do
  let (sx, rest) ← readField 'x' input
  let (sy, rest) ← readField ',' rest
  let (x, rest) ← readField ',' rest
  let (y, rest) ← readNumber true rest
  if 1 ≤ sx ∧ sx ≤ maximum ∧ 1 ≤ sy ∧ sy ≤ maximum ∧ x ≤ maximum ∧ y ≤ maximum then
    some (sx, sy, skipPaneId rest)
  else none

def readChildren (readCell : List Char → Option (Cell × List Char)) (close : Char) :
    Nat → List Char → Option (List Cell × List Char)
  | 0, _ => none
  | budget + 1, input => do
    let (cell, rest) ← readCell input
    match rest with
    | ',' :: tail =>
      let (cells, tail) ← readChildren readCell close budget tail
      some (cell :: cells, tail)
    | ch :: tail => if ch == close then some ([cell], tail) else none
    | [] => none

def readCell : Nat → List Char → Option (Cell × List Char)
  | 0, _ => none
  | depth + 1, input => do
    let (sx, sy, rest) ← readHeader input
    match rest with
    | '{' :: tail =>
      let (cells, tail) ← readChildren (readCell depth) '}' tail.length tail
      some (.node .lr sx sy cells, tail)
    | '[' :: tail =>
      let (cells, tail) ← readChildren (readCell depth) ']' tail.length tail
      some (.node .tb sx sy cells, tail)
    | [] | ',' :: _ | '}' :: _ | ']' :: _ => some (.pane 0 sx sy, rest)
    | _ => none

def construct (input : List Char) : Option Cell := do
  let body ← frameBody (input.dropWhile isCWhitespace)
  let (cell, rest) ← readCell (maxDepth + 1) body
  if rest.isEmpty then some cell else none

mutual
def paneCount : Cell → Nat
  | .pane _ _ _ => 1
  | .node _ _ _ cs => paneCountList cs
def paneCountList : List Cell → Nat
  | [] => 0
  | c :: cs => paneCount c + paneCountList cs
end

mutual
def removeEmpty : Cell → Option Cell
  | .pane id sx sy => some (.pane id sx sy)
  | .node d sx sy cs =>
    match removeEmptyList cs with
    | [] => none
    | cs => some (.node d sx sy cs)
def removeEmptyList : List Cell → List Cell
  | [] => []
  | c :: cs => (removeEmpty c).toList ++ removeEmptyList cs
end

def lastCross (d : Dir) (cs : List Cell) : Nat :=
  match cs.getLast? with
  | some c => c.sz d.flip + 1
  | none => 0

def repairRoot : Cell → Cell
  | .pane id sx sy => .pane id sx sy
  | .node d sx sy cs =>
    let along := span d cs
    let cross := lastCross d cs
    if along != 0 && cross != 0 && (pick d sx sy != along || pick d.flip sx sy != cross) then
      .node d (pick d (along - 1) (cross - 1)) (pick d (cross - 1) (along - 1)) cs
    else .node d sx sy cs

mutual
def layoutCheck : Cell → Bool
  | .pane _ _ _ => true
  | .node d sx sy cs =>
    (span d cs == 0 || span d cs - 1 == pick d sx sy) &&
      layoutCheckList d (pick d.flip sx sy) cs
def layoutCheckList (d : Dir) (cross : Nat) : List Cell → Bool
  | [] => true
  | c :: cs => c.sz d.flip == cross && layoutCheck c && layoutCheckList d cross cs
end

def validate (c : Cell) : Option Cell := do
  let c ← removeEmpty c
  let c := repairRoot c
  if layoutCheck c then some c else none

def parseChars (input : List Char) : Option Cell := construct input >>= validate

def parse (input : String) : Option Cell := parseChars input.toList

end LayoutV1
end Tmuxspec
