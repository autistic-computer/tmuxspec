import Tmuxspec.Options.Types

namespace Tmuxspec.Options

inductive NumError where
  | invalid
  | tooSmall
  | tooLarge
deriving DecidableEq, Repr

namespace Colour

def asciiLower (byte : UInt8) : UInt8 :=
  if 65 ≤ byte && byte ≤ 90 then byte + 32 else byte

def stripPrefix (start text : Bytes) : Option Bytes :=
  if (text.take start.length).map asciiLower == start then
    some (text.drop start.length)
  else
    none

private def isSpace (byte : UInt8) : Bool :=
  byte == 32 || (9 ≤ byte && byte ≤ 13)

private def decimalDigits (acc : Nat) : Bytes → Option Nat
  | [] => some acc
  | byte :: rest =>
    if 48 ≤ byte && byte ≤ 57 then
      decimalDigits (acc * 10 + (byte.toNat - 48)) rest
    else
      none

private def decimalMagnitude : Bytes → Option Int
  | [] => none
  | byte :: rest => (decimalDigits 0 (byte :: rest)).map Int.ofNat

def readDecimal (text : Bytes) : Option Int :=
  match text.dropWhile isSpace with
  | 45 :: rest => (decimalMagnitude rest).map Neg.neg
  | 43 :: rest => decimalMagnitude rest
  | digits => decimalMagnitude digits

end Colour

def strtonum (text : Bytes) (low high : Int) : Except NumError Int :=
  if low > high then .error .invalid
  else
    match Colour.readDecimal text with
    | none => .error .invalid
    | some value =>
      if value < -9223372036854775808 || value < low then .error .tooSmall
      else if value > 9223372036854775807 || value > high then .error .tooLarge
      else .ok value

namespace Colour

open Tmuxspec.Parse (bytes)

def indexedFlag : Int := 0x01000000
def rgbFlag : Int := 0x02000000
def themeFlag : Int := 0x04000000

def hexDigit (byte : UInt8) : Option Nat :=
  let byte := asciiLower byte
  if 48 ≤ byte && byte ≤ 57 then some (byte.toNat - 48)
  else if 97 ≤ byte && byte ≤ 102 then some (byte.toNat - 87)
  else none

def rgbValue (digits : List Nat) : Int :=
  rgbFlag + (digits.foldl (fun acc digit => acc * 16 + digit) 0 : Nat)

def indexSuffix (text : Bytes) : Option Bytes :=
  (stripPrefix (bytes "colour") text).orElse (fun _ => stripPrefix (bytes "color") text)

private def themeNames : List Bytes :=
  ["themeblack", "themewhite", "themelightgrey", "themedarkgrey", "themegreen",
   "themeyellow", "themered", "themeblue", "themecyan", "thememagenta"].map bytes

private def plainNames : List (Bytes × Int) :=
  [("black", 0), ("red", 1), ("green", 2), ("yellow", 3), ("blue", 4),
   ("magenta", 5), ("cyan", 6), ("white", 7), ("default", 8), ("terminal", 9),
   ("brightblack", 90), ("brightred", 91), ("brightgreen", 92),
   ("brightyellow", 93), ("brightblue", 94), ("brightmagenta", 95),
   ("brightcyan", 96), ("brightwhite", 97)].map (fun (name, n) => (bytes name, n))

private def basicValue (text : Bytes) : Option Int :=
  let lower := text.map asciiLower
  let theme := themeNames.zipIdx.findSome? fun (name, n) =>
    if lower == name then some (themeFlag + Int.ofNat n) else none
  theme.orElse fun _ => plainNames.findSome? fun (name, n) =>
    if lower == name || (n != 8 && n != 9 && text == bytes (toString n)) then
      some n
    else
      none

def readBuiltin (text : Bytes) : Option (Option Int) :=
  if text.head? == some 35 && text.length == 7 then
    some ((text.tail.mapM hexDigit).map rgbValue)
  else
    match indexSuffix text with
    | some suffix => some (((strtonum suffix 0 255).toOption).map (indexedFlag + ·))
    | none => (basicValue text).map some

private def grayChannels : Array Nat := #[
  0, 3, 5, 8, 10, 13, 15, 18, 20, 23, 26, 28, 31, 33, 36, 38, 41, 43, 46, 48,
  51, 54, 56, 59, 61, 64, 66, 69, 71, 74, 77, 79, 82, 84, 87, 89, 92, 94, 97, 99,
  102, 105, 107, 110, 112, 115, 117, 120, 122, 125, 127, 130, 133, 135, 138, 140, 143, 145, 148, 150,
  153, 156, 158, 161, 163, 166, 168, 171, 173, 176, 179, 181, 184, 186, 189, 191, 194, 196, 199, 201,
  204, 207, 209, 212, 214, 217, 219, 222, 224, 227, 229, 232, 235, 237, 240, 242, 245, 247, 250, 252,
  255]

private def byName (names : List (Bytes × Nat)) (text : Bytes) : Option Int :=
  match (stripPrefix (bytes "grey") text).orElse (fun _ => stripPrefix (bytes "gray") text) with
  | some [] => some (rgbFlag + 0xbebebe)
  | some suffix => do
    let n ← (strtonum suffix 0 100).toOption
    let channel ← grayChannels[n.toNat]?
    return rgbFlag + Int.ofNat (channel * 0x010101)
  | none =>
    let lower := text.map asciiLower
    names.findSome? fun (name, rgb) =>
      if lower == List.map asciiLower name then some (rgbFlag + Int.ofNat rgb) else none

def hasFlag (colour flag : Int) : Bool :=
  decide (flag ≤ colour % (2 * flag))

def printHexDigit (digit : Nat) : UInt8 :=
  UInt8.ofNat (if digit < 10 then 48 + digit else 87 + digit)

def rgbDigits (value : Nat) : List Nat :=
  [value / 0x100000, value / 0x10000 % 16, value / 0x1000 % 16,
   value / 0x100 % 16, value / 0x10 % 16, value % 16]

end Colour

open Tmuxspec.Parse (bytes)

def colourFromString (names : List (Bytes × Nat)) (text : Bytes) : Option Int :=
  (Colour.readBuiltin text).getD (Colour.byName names text)

def colourToString (colour : Int) : Bytes :=
  if colour == -1 then bytes "none"
  else if Colour.hasFlag colour Colour.themeFlag then
    Colour.themeNames[(colour % 256).toNat]?.getD (bytes "invalid")
  else if Colour.hasFlag colour Colour.rgbFlag then
    35 :: (Colour.rgbDigits (colour % 0x1000000).toNat).map Colour.printHexDigit
  else if Colour.hasFlag colour Colour.indexedFlag then
    bytes "colour" ++ bytes (toString (colour % 256).toNat)
  else
    (Colour.plainNames.findSome? fun (name, n) =>
      if colour == n then some name else none).getD (bytes "invalid")

def colourValid (names : List (Bytes × Nat)) (text : Bytes) : Bool :=
  text.isEmpty || (colourFromString names text).isSome

end Tmuxspec.Options
