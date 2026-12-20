import Tmuxspec.Format.Syntax

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

def asciiPrintable (byte : UInt8) : Bool := 32 ≤ byte && byte < 127

def asciiOnly (input : Bytes) : Bool := input.all (· < 128)

abbrev Widths := Nat → Option Nat

structure Utf8Unit where
  raw : Bytes
  point : Option Nat
deriving DecidableEq, Repr

def utf8Size (first : UInt8) : Nat :=
  let n := first.toNat
  if 0xc2 ≤ n && n ≤ 0xdf then 2
  else if 0xe0 ≤ n && n ≤ 0xef then 3
  else if 0xf0 ≤ n && n ≤ 0xf4 then 4
  else 0

def continuation (byte : UInt8) : Bool :=
  0x80 ≤ byte.toNat && byte.toNat ≤ 0xbf

def utf8Point (first : UInt8) (tail : Bytes) : Option Nat :=
  let size := utf8Size first
  let rest := tail.take (size - 1)
  if size == 0 || rest.length != size - 1 || !rest.all continuation then none
  else
    let point := rest.foldl (fun n byte => n * 64 + byte.toNat - 0x80)
      (first.toNat % (2 ^ (7 - size)))
    let minimum := if size == 2 then 0x80 else if size == 3 then 0x800 else 0x10000
    if point < minimum || (0xd800 ≤ point && point ≤ 0xdfff) then none else some point

def utf8First (first : UInt8) (tail : Bytes) : Utf8Unit × Nat :=
  if first < 128 then (⟨[first], some first.toNat⟩, 0)
  else
    match utf8Point first tail with
    | some point =>
      let extra := utf8Size first - 1
      (⟨first :: tail.take extra, some point⟩, extra)
    | none => (⟨[first], none⟩, 0)

def decode : Bytes → List Utf8Unit
  | [] => []
  | first :: tail =>
    let (unit, extra) := utf8First first tail
    unit :: decode (tail.drop extra)
termination_by input => input.length
decreasing_by all_goals simp <;> omega

def forcedWidePoints : List Nat := [
  0x261D, 0x26F9, 0x270A, 0x270B, 0x270C, 0x270D, 0x1F385, 0x1F3C2,
  0x1F3C3, 0x1F3C4, 0x1F3C7, 0x1F3CA, 0x1F3CB, 0x1F3CC, 0x1F3FB, 0x1F3FC,
  0x1F3FD, 0x1F3FE, 0x1F3FF, 0x1F442, 0x1F443, 0x1F446, 0x1F447, 0x1F448,
  0x1F449, 0x1F44A, 0x1F44B, 0x1F44C, 0x1F44D, 0x1F44E, 0x1F44F, 0x1F450,
  0x1F466, 0x1F467, 0x1F468, 0x1F469, 0x1F46B, 0x1F46C, 0x1F46D, 0x1F46E,
  0x1F470, 0x1F471, 0x1F472, 0x1F473, 0x1F474, 0x1F475, 0x1F476, 0x1F477,
  0x1F478, 0x1F47C, 0x1F481, 0x1F482, 0x1F483, 0x1F485, 0x1F486, 0x1F487,
  0x1F48F, 0x1F491, 0x1F4AA, 0x1F574, 0x1F575, 0x1F57A, 0x1F590, 0x1F595,
  0x1F596, 0x1F645, 0x1F646, 0x1F647, 0x1F64B, 0x1F64C, 0x1F64D, 0x1F64E,
  0x1F64F, 0x1F6A3, 0x1F6B4, 0x1F6B5, 0x1F6B6, 0x1F6C0, 0x1F6CC, 0x1F90C,
  0x1F90F, 0x1F918, 0x1F919, 0x1F91A, 0x1F91B, 0x1F91C, 0x1F91D, 0x1F91E,
  0x1F91F, 0x1F926, 0x1F930, 0x1F931, 0x1F932, 0x1F933, 0x1F934, 0x1F935,
  0x1F936, 0x1F937, 0x1F938, 0x1F939, 0x1F93D, 0x1F93E, 0x1F977, 0x1F9B5,
  0x1F9B6, 0x1F9B8, 0x1F9B9, 0x1F9BB, 0x1F9CD, 0x1F9CE, 0x1F9CF, 0x1F9D1,
  0x1F9D2, 0x1F9D3, 0x1F9D4, 0x1F9D5, 0x1F9D6, 0x1F9D7, 0x1F9D8, 0x1F9D9,
  0x1F9DA, 0x1F9DB, 0x1F9DC, 0x1F9DD, 0x1FAC3, 0x1FAC4, 0x1FAC5, 0x1FAF0,
  0x1FAF1, 0x1FAF2, 0x1FAF3, 0x1FAF4, 0x1FAF5, 0x1FAF6, 0x1FAF7, 0x1FAF8]

def pointWidth (widths : Widths) (point : Nat) : Except Reason Nat :=
  if point < 128 then .ok 1
  else if 0x80 ≤ point && point ≤ 0x9f then .ok 0
  else if 0x1f1e6 ≤ point && point ≤ 0x1f1ff then .ok 1
  else if forcedWidePoints.contains point then .ok 2
  else (widths point).elim (.error .nonAsciiWidth) .ok

def unitWidth (widths : Widths) (unit : Utf8Unit) : Except Reason Nat :=
  match unit.point with
  | none => .ok 0
  | some point =>
    if point < 128 then .ok (if 32 ≤ point && point < 127 then 1 else 0)
    else pointWidth widths point

def unitsWidth (widths : Widths) (units : List Utf8Unit) : Except Reason Nat :=
  (units.mapM (unitWidth widths)).map List.sum

def cstrWidth (widths : Widths) (input : Bytes) : Except Reason Nat :=
  (unitsWidth widths (decode input)).map (· % 4294967296)

structure DrawPiece where
  cells : Nat
  hashes : Nat := 0
  style : Option Bytes := none
  stop : Bool := false
  extra : Nat := 0

def drawPiece (first : UInt8) (tail : Bytes) : DrawPiece :=
  if first != 35 then { cells := if asciiPrintable first then 1 else 0 }
  else
    let count := (tail.takeWhile (· == 35)).length + 1
    match tail.drop (count - 1) with
    | 91 :: style =>
      if count % 2 == 0 then
        { cells := count / 2, hashes := count, extra := count - 1 }
      else
        match seek [93] 0 style with
        | none => { cells := count / 2, hashes := count, stop := true }
        | some pos =>
          { cells := count / 2, hashes := count, style := some (style.take pos)
            extra := count + pos + 1 }
    | _ => { cells := (count + 1) / 2, hashes := count, extra := count - 1 }

def displayWidth (input : Bytes) (width : Nat := 0)
    (widths : Widths := fun _ => none) : Except Reason Nat :=
  match input with
  | [] => .ok width
  | first :: tail =>
    if first ≥ 128 then do
      let cells ← match utf8Point first tail with
        | some point => pointWidth widths point
        | none => .ok 0
      displayWidth (tail.drop (utf8Size first - 1)) ((width + cells) % 4294967296) widths
    else
      let piece := drawPiece first tail
      if piece.stop then .ok 0
      else displayWidth (tail.drop piece.extra) ((width + piece.cells) % 4294967296) widths
termination_by input.length
decreasing_by all_goals simp <;> omega

def DrawPiece.render (piece : DrawPiece) (first : UInt8) (keep : Nat) : Bytes :=
  let content :=
    if keep == 0 then []
    else if piece.hashes == 0 then [first]
    else List.replicate (if piece.hashes == 1 then 1 else 2 * keep) 35
  content ++ (piece.style.map fun style => [35, 91] ++ style ++ [93]).getD []

def trimPrefix (remaining : Nat) (input : Bytes) (widths : Widths := fun _ => none) : Result :=
  match remaining, input with
  | 0, _ | _, [] => .ok []
  | remaining + 1, first :: tail =>
    if first ≥ 128 then do
      let (unit, extra) := utf8First first tail
      let cells ← unitWidth widths unit
      let emitted := if unit.point.isSome && cells ≤ remaining + 1 then unit.raw else []
      return emitted ++ (← trimPrefix (remaining + 1 - cells) (tail.drop extra) widths)
    else do
      let piece := drawPiece first tail
      let emitted := piece.render first (min (remaining + 1) piece.cells)
      if piece.stop then return emitted
      return emitted ++ (← trimPrefix (remaining + 1 - piece.cells) (tail.drop piece.extra) widths)
termination_by input.length
decreasing_by all_goals simp <;> omega

def trimSuffix (skipCells : Nat) (input : Bytes) (widths : Widths := fun _ => none) : Result :=
  match input with
  | [] => .ok []
  | first :: tail =>
    if first ≥ 128 then do
      let (unit, extra) := utf8First first tail
      let cells ← unitWidth widths unit
      let emitted := if unit.point.isSome && skipCells == 0 then unit.raw else []
      return emitted ++ (← trimSuffix (skipCells - cells) (tail.drop extra) widths)
    else do
      let piece := drawPiece first tail
      let emitted := piece.render first (piece.cells - skipCells)
      if piece.stop then return emitted
      return emitted ++ (← trimSuffix (skipCells - piece.cells) (tail.drop piece.extra) widths)
termination_by input.length
decreasing_by all_goals simp <;> omega

def trim (limit : Int) (marker input : Bytes) (widths : Widths := fun _ => none) : Result := do
  if limit == 0 then return input
  let result ←
    if limit > 0 then trimPrefix limit.toNat input widths
    else do
      let width ← displayWidth input 0 widths
      if width ≤ limit.natAbs then return input
      trimSuffix (width - limit.natAbs) input widths
  if result == input then return result
  if limit > 0 then return result ++ marker
  return marker ++ result

def pad (limit : Int) (input : Bytes) (widths : Widths := fun _ => none) : Result := do
  if limit == 0 then return input
  let width ← cstrWidth widths input
  let spaces := List.replicate (limit.natAbs - width) 32
  return if limit > 0 then input ++ spaces else spaces ++ input

end Tmuxspec.Format
