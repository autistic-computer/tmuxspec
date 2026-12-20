import Tmuxspec.Format.Scalar

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)
open Tmuxspec.Options (colourFromString colourNames)
open Tmuxspec.Options.Colour (asciiLower)

def wordsAt (delimiters : Bytes) (input : Bytes) : List Bytes :=
  (input.splitOnP delimiters.contains).filter (! ·.isEmpty)

def named (names : List String) (input : Bytes) : Bool := (names.map bytes).contains input

def validAttributes (token : Bytes) : Bool :=
  let separators := bytes " ,|"
  let attrs := ["acs", "bright", "bold", "dim", "underscore", "blink", "reverse", "hidden",
    "italics", "strikethrough", "double-underscore", "curly-underscore", "dotted-underscore",
    "dashed-underscore", "overline"]
  !token.isEmpty && !separators.contains (token.headD 0) &&
    !separators.contains (token.getLastD 0) &&
    (named ["default", "none"] token || (wordsAt separators token).all (named attrs))

def validRange (token : Bytes) : Bool :=
  let kind := token.takeWhile (· != 124)
  let suffix := token.drop kind.length
  let arg := suffix.tail
  if !suffix.isEmpty && arg.isEmpty then false
  else if named ["left", "right"] kind then suffix.isEmpty
  else if kind == bytes "control" then (number arg 0 9).isSome
  else if kind == bytes "pane" then arg.head? == some 37 && (number arg.tail 0 4294967295).isSome
  else if kind == bytes "window" then (number arg 0 4294967295).isSome
  else if kind == bytes "session" then arg.head? == some 36 && (number arg.tail 0 4294967295).isSome
  else if kind == bytes "user" then !arg.isEmpty
  else true

def styleToken (previous : Alignment) (raw : Bytes) : Option Alignment := do
  if raw.length > 255 then none else
  let token := raw.map asciiLower
  let field := token.takeWhile (· != 61)
  let suffix := token.drop field.length
  let arg := suffix.tail
  if suffix.isEmpty then
    if token == bytes "noalign" then some .left
    else if named ["default", "ignore", "noignore", "push-default", "pop-default",
        "set-default", "nolist", "norange", "none"] token then some previous
    else if token.take 2 == bytes "no" && token.length > 2 then
      if named ["link", "attr"] (raw.drop 2) || validAttributes (token.drop 2) then some previous
      else none
    else if validAttributes token then some previous else none
  else if field == bytes "align" then
    if arg == bytes "left" then some .left
    else if arg == bytes "centre" then some .centre
    else if arg == bytes "right" then some .right
    else if arg == bytes "absolute-centre" then some .absoluteCentre
    else none
  else if field == bytes "link" then some previous
  else if field == bytes "list" then
    if named ["on", "focus", "left-marker", "right-marker"] arg then some previous else none
  else if arg.isEmpty then none
  else if field == bytes "range" then
    if validRange arg then some previous else none
  else if named ["fg", "bg", "us", "fill"] field then
    if (colourFromString colourNames arg).isSome then some previous else none
  else if named ["dim", "width", "pad"] field then
    let percent := arg.getLastD 0 == 37 && field != bytes "pad"
    let amount := if percent then arg.take (arg.length - 1) else arg
    if (number amount 0 (if percent || field == bytes "dim" then 100 else 4294967295)).isSome then
      some previous
    else none
  else none

def alignStyle (previous : Alignment) (input : Bytes) : Alignment :=
  ((wordsAt [32, 44, 10] input).foldlM styleToken previous).getD previous

structure Glyph where
  raw : Bytes
  cells : Nat
  align : Alignment

def fuzzyGlyphs (align : Alignment) (input : Bytes) (widths : Widths) :
    Except Reason (List Glyph) :=
  match input with
  | [] => .ok []
  | first :: tail => do
    if first ≥ 128 then
      let (unit, extra) := utf8First first tail
      let cells ← unitWidth widths unit
      let rest ← fuzzyGlyphs align (tail.drop extra) widths
      return if unit.point.isSome then ⟨unit.raw, cells, align⟩ :: rest else rest
    let piece := drawPiece first tail
    let shown :=
      if piece.hashes != 0 then List.replicate piece.cells (⟨[35], 1, align⟩ : Glyph)
      else if piece.cells == 1 then [⟨[first], 1, align⟩] else []
    if piece.stop then return shown
    let next := (piece.style.map (alignStyle align)).getD align
    return shown ++ (← fuzzyGlyphs next (tail.drop piece.extra) widths)
termination_by input.length
decreasing_by all_goals simp <;> omega

structure FuzzyHit where
  score : Int
  positions : List Nat

def preferHit (best : Option FuzzyHit) (hit : FuzzyHit) : Option FuzzyHit :=
  if best.any (fun old => old.score ≥ hit.score) then best else some hit

def startBonus (text : Array Bytes) (position : Nat) : Int :=
  if position == 0 then 12
  else
    (if (bytes " -_/.:").any (fun b => text[position - 1]? == some [b]) then 8 else 0) -
      Int.ofNat (min position 10)

def subsequence (needle : List Bytes) (text : List (Bytes × Nat)) : Option (List Nat) :=
  match text, needle with
  | _, [] => some []
  | [], _ :: _ => none
  | (byte, position) :: tail, next :: rest =>
    if byte == next then (subsequence rest tail).map (position :: ·)
    else subsequence needle tail

def fuzzySubsequence (needle : List Bytes) (text : Array Bytes) : Option FuzzyHit := do
  let textWithIndex := text.toList.zipIdx
  let forward ← subsequence needle textWithIndex
  let last ← forward.getLast?
  let backward ← subsequence needle.reverse (textWithIndex.take (last + 1)).reverse
  let first ← backward.getLast?
  let positions := backward.reverse
  let consecutive := (positions.zip positions.tail).foldl (fun total (a, b) =>
    total + (if b == a + 1 then 6
      else if (bytes " -_/.:").any (fun byte => text[b - 1]? == some [byte]) then 8 else 0)) (0 : Int)
  return ⟨startBonus text first + consecutive - Int.ofNat (last + 1 - first - positions.length),
    positions⟩

def fuzzyExact (startsAtZero suffix : Bool) (needle : List Bytes) (text : Array Bytes) : Option FuzzyHit :=
  if needle.length > text.size then none
  else
    let last := text.size - needle.length
    let offsets :=
      if startsAtZero then if suffix && last != 0 then [] else [0]
      else if suffix then [last] else List.range (last + 1)
    let data := text.toList
    offsets.foldl (fun best position =>
      if (data.drop position).take needle.length == needle then
        let score := 1000 + 6 * Int.ofNat needle.length + (if startsAtZero then 200 else 0) +
          (if suffix then 100 else 0) + startBonus text position -
          (if startsAtZero || suffix then 0 else Int.ofNat (last - position))
        preferHit best ⟨score, (List.range needle.length).map (· + position)⟩
      else best) none

def fuzzyTerm (text : Array Bytes) (token : List Bytes) : Option FuzzyHit := do
  let inverse := token.head? == some [33]
  let token := if inverse then token.tail else token
  let startsAtZero := token.head? == some [94]
  let quoted := token.head? == some [39]
  let token := if startsAtZero || quoted then token.tail else token
  let suffix := token.getLast? == some [36]
  let needle := if suffix then token.take (token.length - 1) else token
  if needle.isEmpty then none else
  let hit :=
    if startsAtZero || quoted || suffix || inverse then fuzzyExact startsAtZero suffix needle text
    else fuzzySubsequence needle text
  if inverse then
    if hit.isNone then some ⟨0, []⟩ else none
  else hit

def fuzzyGroup (text : Array Bytes) (group : List (List Bytes)) : Option FuzzyHit :=
  match group with
  | [] => none
  | terms => terms.foldlM (fun total token => do
    let hit ← fuzzyTerm text token
    return ⟨total.score + hit.score, hit.positions ++ total.positions⟩) ⟨0, []⟩

def fuzzyPositions (width : Nat) (glyphs : List Glyph) (hit : FuzzyHit) : Bytes := Id.run do
  let count := fun alignment => glyphs.foldl (fun total glyph =>
    if glyph.align == alignment then total + glyph.cells else total) 0
  let left := count .left
  let centre := count .centre
  let right := count .right
  let absolute := min width (count .absoluteCentre)
  let excess := left + centre + right - width
  let keptCentre := centre - excess
  let keptRight := right - (excess - centre)
  let keptLeft := left - (excess - centre - right)
  let centreDest := keptLeft + (width - keptRight - keptLeft) / 2 - keptCentre / 2
  let columns := fun a => match a with
    | Alignment.left => (0, 0, keptLeft)
    | Alignment.centre => (centre / 2 - keptCentre / 2, centreDest, keptCentre)
    | Alignment.right => (right - keptRight, width - keptRight, keptRight)
    | Alignment.absoluteCentre => (0, (width - absolute) / 2, absolute)
  let mut offsets : List (Alignment × Nat) := []
  let mut matched : List Nat := []
  for (glyph, index) in glyphs.zipIdx do
    let align := glyph.align
    let offset := (offsets.lookup align).getD 0
    offsets := (align, offset + glyph.cells) :: offsets.filter (fun (other, _) => other != align)
    let (src, dest, visible) := columns align
    if hit.positions.contains index && src ≤ offset && offset < src + visible then
      matched := (List.range glyph.cells).map (fun i => dest + offset - src + i) ++ matched
  return List.intercalate [44] ((List.range width).filter matched.contains |>.map fun n => decimal (Int.ofNat n))

def fuzzy (positions : Bool) (pattern text : Bytes) (widths : Widths) : Result := do
  let width ← displayWidth text 0 widths
  if pattern.all (fun b => b == 32 || b == 124) then
    return if positions then [] else boolean true
  let glyphs ← fuzzyGlyphs .left text widths
  let fold := !pattern.any (fun b => 65 ≤ b && b ≤ 90)
  let normalize := if fold then asciiLower else id
  let data := (glyphs.map (fun glyph => glyph.raw.map normalize)).toArray
  let best := (wordsAt [124] (pattern.map normalize)).foldl (fun best group =>
    let terms := (wordsAt [32] group).map (fun term => (decode term).map Utf8Unit.raw)
    (fuzzyGroup data terms).elim best (preferHit best)) none
  if positions then return (best.map (fuzzyPositions (max 1 width) glyphs)).getD []
  return boolean best.isSome

end Tmuxspec.Format
