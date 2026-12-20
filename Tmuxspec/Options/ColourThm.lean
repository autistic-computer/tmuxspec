import Tmuxspec.Options.Style

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

theorem colour_hex (names : List (Bytes × Nat)) (digits : Bytes) (values : List Nat)
    (six : digits.length = 6) (hex : digits.mapM Colour.hexDigit = some values) :
    colourFromString names (35 :: digits) = some (Colour.rgbValue values) := by
  simp [colourFromString, Colour.readBuiltin, six, hex]

private theorem stripPrefix_append {lower start suffix : Bytes}
    (folded : start.map Colour.asciiLower = lower) :
    Colour.stripPrefix lower (start ++ suffix) = some suffix := by
  have length : lower.length = start.length := by simp [← folded]
  simp [Colour.stripPrefix, length, folded]

private theorem indexSuffix_append {start suffix : Bytes}
    (folded : start.map Colour.asciiLower = bytes "colour" ∨
      start.map Colour.asciiLower = bytes "color") :
    Colour.indexSuffix (start ++ suffix) = some suffix := by
  rcases folded with uk | us
  · simp [Colour.indexSuffix, stripPrefix_append uk]
  · have len : start.length = 5 := by
      rw [← List.length_map (f := Colour.asciiLower), us]
      decide +kernel
    have five : ((start ++ suffix).take 5).map Colour.asciiLower = bytes "color" := by
      rw [← len]
      simpa using us
    have different : ((start ++ suffix).take 6).map Colour.asciiLower ≠ bytes "colour" := by
      intro uk
      have firstFive := congrArg (List.take 5) uk
      rw [← List.map_take, List.take_take] at firstFive
      change ((start ++ suffix).take 5).map Colour.asciiLower = _ at firstFive
      rw [five] at firstFive
      exact (by decide +kernel : bytes "color" ≠ (bytes "colour").take 5) firstFive
    have long : Colour.stripPrefix (bytes "colour") (start ++ suffix) = none := by
      unfold Colour.stripPrefix
      rw [show (bytes "colour").length = 6 by decide +kernel]
      simp only [beq_iff_eq, different, ↓reduceIte]
    simp [Colour.indexSuffix, long, stripPrefix_append us]

theorem colour_prefix_commits (names : List (Bytes × Nat)) (start suffix : Bytes)
    (folded : start.map Colour.asciiLower = bytes "colour" ∨
      start.map Colour.asciiLower = bytes "color")
    (bad : (strtonum suffix 0 255).toOption = none) :
    colourFromString names (start ++ suffix) = none := by
  have foldedHead : (start.map Colour.asciiLower).head? = some 99 := by
    rcases folded with uk | us
    · rw [uk]
      decide +kernel
    · rw [us]
      decide +kernel
  have head : (start ++ suffix).head? ≠ some 35 := by
    cases start with
    | nil => cases foldedHead
    | cons byte rest =>
      intro hash
      have first : byte = 35 := by simpa using hash
      subst byte
      exact (by decide +kernel : some (Colour.asciiLower 35) ≠ some 99) foldedHead
  have notHex : ((start ++ suffix).head? == some 35) = false :=
    beq_eq_false_iff_ne.mpr head
  unfold colourFromString Colour.readBuiltin
  simp only [notHex, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    indexSuffix_append folded, bad, Option.map_none, Option.getD_some]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem plainCases : ∀ i : Fin 18,
    let c : Int := if i.val < 10 then Int.ofNat i.val else Int.ofNat (i.val + 80)
    Colour.readBuiltin (colourToString c) = some (some c) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem indexedCases : ∀ i : Fin 256,
    let c := Colour.indexedFlag + Int.ofNat i.val
    Colour.readBuiltin (colourToString c) = some (some c) := by
  decide +kernel

private theorem themeCases : ∀ i : Fin 10,
    let c := Colour.themeFlag + Int.ofNat i.val
    Colour.readBuiltin (colourToString c) = some (some c) := by
  decide +kernel

private theorem hexDigitCases : ∀ i : Fin 16,
    Colour.hexDigit (Colour.printHexDigit i.val) = some i.val := by
  decide +kernel

private theorem readPrintedDigits (digits : List Nat) (valid : ∀ d ∈ digits, d < 16) :
    (digits.map Colour.printHexDigit).mapM Colour.hexDigit = some digits := by
  induction digits with
  | nil => rfl
  | cons d rest ih =>
      have first := hexDigitCases ⟨d, valid d (by simp)⟩
      have other := ih (fun n member => valid n (by simp [member]))
      simp [List.mapM_cons, first, other]

private theorem rgbRoundTrip (names : List (Bytes × Nat)) (value : Nat)
    (bound : value < 0x1000000) :
    let c := Colour.rgbFlag + (value : Int)
    colourFromString names (colourToString c) = some c := by
  dsimp only
  let c := Colour.rgbFlag + (value : Int)
  have present : c ≠ -1 := by simp [c, Colour.rgbFlag]; omega
  have theme : Colour.hasFlag c Colour.themeFlag = false := by
    change decide ((0x04000000 : Int) ≤ (0x02000000 + (value : Int)) % 0x08000000) = false
    simp only [decide_eq_false_iff_not]
    omega
  have rgb : Colour.hasFlag c Colour.rgbFlag = true := by
    change decide ((0x02000000 : Int) ≤ (0x02000000 + (value : Int)) % 0x04000000) = true
    simp only [decide_eq_true_eq]
    omega
  have low : (c % 0x1000000).toNat = value := by
    change ((0x02000000 + (value : Int)) % 0x1000000).toNat = value
    omega
  have digitBounds : ∀ d ∈ Colour.rgbDigits value, d < 16 := by
    simp [Colour.rgbDigits]
    omega
  have recombine : Colour.rgbValue (Colour.rgbDigits value) = c := by
    simp only [Colour.rgbValue, Colour.rgbDigits, List.foldl_cons, List.foldl_nil,
      Nat.zero_mul, Nat.zero_add, c]
    congr 2
    omega
  change colourFromString names (colourToString c) = some c
  rw [colourToString]
  simp only [beq_iff_eq, ite_eq_right present, theme, Bool.false_eq_true, ↓reduceIte, rgb, low]
  rw [colour_hex names _ _ (by simp [Colour.rgbDigits])
    (readPrintedDigits _ digitBounds), recombine]

private theorem roundTripOfRead (names : List (Bytes × Nat)) {c : Int}
    (parsed : Colour.readBuiltin (colourToString c) = some (some c)) :
    colourFromString names (colourToString c) = some c := by
  simp [colourFromString, parsed]

theorem colour_print_parse (names : List (Bytes × Nat)) (c : Int)
    (canonical :
      (0 ≤ c ∧ c ≤ 9) ∨ (90 ≤ c ∧ c ≤ 97) ∨
      (Colour.indexedFlag ≤ c ∧ c < Colour.indexedFlag + 256) ∨
      (Colour.rgbFlag ≤ c ∧ c < Colour.rgbFlag + 0x1000000) ∨
      (Colour.themeFlag ≤ c ∧ c < Colour.themeFlag + 10)) :
    colourFromString names (colourToString c) = some c := by
  rcases canonical with plain | bright | indexed | rgb | theme
  · let i : Fin 18 := ⟨c.toNat, by omega⟩
    have convert : (if i.val < 10 then Int.ofNat i.val else Int.ofNat (i.val + 80)) = c := by
      dsimp [i]
      split <;> omega
    apply roundTripOfRead names
    simpa only [convert] using plainCases i
  · let i : Fin 18 := ⟨(c - 80).toNat, by omega⟩
    have convert : (if i.val < 10 then Int.ofNat i.val else Int.ofNat (i.val + 80)) = c := by
      dsimp [i]
      split <;> omega
    apply roundTripOfRead names
    simpa only [convert] using plainCases i
  · let i : Fin 256 := ⟨(c - Colour.indexedFlag).toNat, by omega⟩
    have convert : Colour.indexedFlag + Int.ofNat i.val = c := by dsimp [i]; omega
    apply roundTripOfRead names
    simpa only [convert] using indexedCases i
  · let value := (c - Colour.rgbFlag).toNat
    have convert : Colour.rgbFlag + (value : Int) = c := by dsimp [value]; omega
    have bound : value < 0x1000000 := by dsimp [value]; omega
    simpa [convert] using rgbRoundTrip names value bound
  · let i : Fin 10 := ⟨(c - Colour.themeFlag).toNat, by omega⟩
    have convert : Colour.themeFlag + Int.ofNat i.val = c := by dsimp [i]; omega
    apply roundTripOfRead names
    simpa only [convert] using themeCases i

theorem styleValid_empty (names : List (Bytes × Nat)) : styleValid names [] = true := rfl

private theorem sequenceValid_join (sep : UInt8 → Bool) (valid : Bytes → Bool)
    (pending left right : Bytes) (comma : sep 44 = true) :
    Style.sequenceValid sep valid pending (left ++ 44 :: right) =
      (Style.sequenceValid sep valid pending left && Style.sequenceValid sep valid [] right) := by
  induction left generalizing pending with
  | nil => simp [Style.sequenceValid, comma]
  | cons byte rest ih =>
      cases h : sep byte <;>
        simp [Style.sequenceValid, h, ih, Bool.and_assoc]

theorem styleValid_append (names : List (Bytes × Nat)) (left right : Bytes) :
    styleValid names (left ++ 44 :: right) =
      (styleValid names left && styleValid names right) :=
  sequenceValid_join _ _ _ left right (by decide)

set_option maxRecDepth 4096

private def names : List (Bytes × Nat) :=
  [(bytes "AliceBlue", 0xf0f8ff), (bytes "AntiqueWhite", 0xfaebd7),
   (bytes "LightSkyBlue", 0x87cefa), (bytes "light sky blue", 0x87cefa),
   (bytes "x11 grey", 0xbebebe)]

example : colourFromString names (bytes "red") = some 1 := by decide +kernel
example : colourFromString names (bytes "BLUE") = some 4 := by decide +kernel
example : colourFromString names (bytes "color+08") = some 0x01000008 := by decide +kernel
example : colourFromString names (bytes "#AA00BB") = some 0x02aa00bb := by decide +kernel
example : colourFromString names (bytes "AliceBlue") = some 0x02f0f8ff := by decide +kernel
example : colourFromString names (bytes "LIGHT SKY BLUE") = some 0x0287cefa := by decide +kernel
example : colourFromString names (bytes "x11 grey") = some 0x02bebebe := by decide +kernel
example : colourFromString names (bytes "grey") = some 0x02bebebe := by decide +kernel
example : colourFromString names (bytes "gray100") = some 0x02ffffff := by decide +kernel
example : colourFromString names (bytes "grey50") = some 0x027f7f7f := by decide +kernel
example : colourFromString names (bytes "gray101") = none := by decide +kernel
example : colourFromString names (bytes "bogus") = none := by decide +kernel
example : colourFromString names (bytes "8") = none := by decide +kernel
example : colourFromString names (bytes "9") = none := by decide +kernel
example : colourFromString names (bytes "terminal") = some 9 := by decide +kernel
example : colourFromString names (bytes "themeblue") = some 0x04000007 := by decide +kernel
example : colourFromString names (bytes "97") = some 97 := by decide +kernel
example : colourFromString names (bytes "COLOUR256") = none := by decide +kernel
example : colourFromString names (bytes "#AA00BG") = none := by decide +kernel
example : colourToString 0x02aa00bb = bytes "#aa00bb" := by decide +kernel
example : colourToString 0x01000008 = bytes "colour8" := by decide +kernel
example : colourToString 0x0400000a = bytes "invalid" := by decide +kernel
example : colourToString (-1) = bytes "none" := by decide +kernel
example : colourValid names (bytes "none") = false := by decide +kernel
example : colourValid names [] = true := by decide +kernel
example : styleValid names (bytes "no-such-attribute") = false := by decide +kernel
example : styleValid names (bytes "fg=red,bold") = true := by decide +kernel
example : styleValid names (bytes "range=unknown|stuff") = true := by decide +kernel
example : styleValid names (bytes "range=unknown|") = false := by decide +kernel
example : styleValid names (bytes "range=|stuff") = true := by decide +kernel
example : styleValid names (bytes "range=left|1") = false := by decide +kernel
example : styleValid names (bytes "range=pane|%4294967295") = true := by decide +kernel
example : styleValid names (bytes "range=window|4294967296") = false := by decide +kernel
example : styleValid names (bytes "range=session|$+08") = true := by decide +kernel
example : styleValid names (bytes "dim=101%") = false := by decide +kernel
example : styleValid names (bytes "width=100%,pad=4294967295") = true := by decide +kernel
example : styleValid names (bytes "width=%") = false := by decide +kernel
example : styleValid names (bytes "fg=,bg=red") = false := by decide +kernel
example : styleValid names (bytes "xg=red") = false := by decide +kernel
example : styleValid names (bytes " ,\nfill=AliceBlue,US=#AA00BB ,, ") = true := by decide +kernel
example : styleValid names (bytes "fg=colour\t+08") = true := by decide +kernel
example : styleValid names (bytes "bold\titalics") = false := by decide +kernel
example : styleValid names (bytes "bold||italics,nodim|reverse") = true := by decide +kernel
example : styleValid names (bytes "bold|none") = false := by decide +kernel
example : styleValid names (bytes "bold|") = false := by decide +kernel
example : styleValid names (bytes "NOattr,NOlink,link=") = true := by decide +kernel
example : styleValid names (bytes "noATTR") = false := by decide +kernel
example : styleValid names (bytes "list=right-marker,align=absolute-centre") = true := by decide +kernel
example : styleValid names (bytes "list=off") = false := by decide +kernel
example : styleValid names (bytes "link=" ++ List.replicate 250 97) = true := by decide +kernel
example : styleValid names (bytes "link=" ++ List.replicate 251 97) = false := by decide +kernel
example : styleValid names (bytes "garbage#{") = false := by decide +kernel
example : (strtonum (bytes " +08") 0 255).toOption = some 8 := by decide +kernel
example : (match strtonum (bytes "-1") 0 255 with
  | .error .tooSmall => true
  | _ => false) = true := by decide +kernel
example : (match strtonum (bytes "999999999999999999999") 0 255 with
  | .error .tooLarge => true
  | _ => false) = true := by decide +kernel
example : (match strtonum (bytes "999999999999999999999 ") 0 255 with
  | .error .invalid => true
  | _ => false) = true := by decide +kernel

example : colourToString 0x06000000 = bytes "themeblack" ∧
    colourFromString names (colourToString 0x06000000) = some 0x04000000 := by decide +kernel

end Tmuxspec.Options
