import Tmuxspec.Format.WidthTable
import Tmuxspec.Options.Types
import Tmuxspec.Parse.Print

namespace Tmuxspec.Options

inductive KeyParse where
  | key (code : Nat)
  | unknown
  | outside
deriving DecidableEq, Repr

inductive KeyPrint where
  | text (value : Bytes)
  | outside
deriving DecidableEq, Repr

namespace KeyCode

def metaBit : Nat := 0x00100000000000
def ctrl : Nat := 0x00200000000000
def shift : Nat := 0x00400000000000
def literal : Nat := 0x01000000000000
def cursor : Nat := 0x04000000000000
def impliedMeta : Nat := 0x08000000000000
def maskType : Nat := 0x0000ff00000000
def maskKey : Nat := 0x0000ffffffffff
def maskModifiers : Nat := 0x00ff0000000000
def modulus : Nat := 0x10000000000000000

def user : Nat := 0x100000000
def nuser : Nat := 1000
def none : Nat := 0x200000000
def unknown : Nat := none + 1
def focusIn : Nat := none + 2
def focusOut : Nat := none + 3
def any : Nat := none + 4
def pasteStart : Nat := none + 5
def pasteEnd : Nat := none + 6
def bspace : Nat := none + 7
def f1 : Nat := none + 8
def ic : Nat := none + 20
def up : Nat := none + 27
def down : Nat := none + 28
def reportDarkTheme : Nat := none + 47
def reportLightTheme : Nat := none + 48
def mouse : Nat := none + 49
def dragging : Nat := none + 50
def mouseMovePane : Nat := 0x300000000
def mouseMoveStatus : Nat := mouseMovePane + 1
def mouseMoveStatusLeft : Nat := mouseMovePane + 2
def mouseMoveStatusRight : Nat := mouseMovePane + 3
def mouseMoveBorder : Nat := mouseMovePane + 5

def withoutImpliedMeta (code : Nat) : Nat :=
  code &&& (modulus - 1 - impliedMeta)

end KeyCode

namespace KeyConversion

open Tmuxspec.Parse (bytes)

def asciiLower (byte : UInt8) : UInt8 :=
  if 65 ≤ byte.toNat ∧ byte.toNat ≤ 90 then byte + 32 else byte

def equalFold (left right : Bytes) : Bool :=
  left.map asciiLower == right.map asciiLower

private def scanSpace (byte : UInt8) : Bool :=
  byte == 32 || decide (9 ≤ byte.toNat ∧ byte.toNat ≤ 13)

private def scanDigit (base : Nat) (byte : UInt8) : Option Nat :=
  let n := (asciiLower byte).toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if base == 16 && decide (97 ≤ n ∧ n ≤ 102) then some (n - 87)
  else none

private def scanDigits (base : Nat) : Bytes → Option Nat → Option Nat
  | [], value => value
  | byte :: rest, value =>
    match scanDigit base byte with
    | none => value
    | some digit =>
      scanDigits base rest (some (min KeyCode.modulus (value.getD 0 * base + digit)))

private def scanUnsigned (base : Nat) (input : Bytes) : Option Nat :=
  let (negative, digits) :=
    match input.dropWhile scanSpace with
    | 45 :: rest => (true, rest)
    | 43 :: rest => (false, rest)
    | rest => (false, rest)
  let magnitude :=
    match digits with
    | 48 :: marker :: rest =>
      if base == 16 && asciiLower marker == 120 then scanDigits base rest (some 0)
      else scanDigits base digits none
    | _ => scanDigits base digits none
  magnitude.map fun n =>
    let uintModulus := 0x100000000
    if n == KeyCode.modulus then uintModulus - 1
    else if negative then (uintModulus - n % uintModulus) % uintModulus
    else n % uintModulus

def utf8Codepoint (text : Bytes) : Option Nat := do
  let decoded ← String.fromUTF8? ⟨text.toArray⟩
  match decoded.toList with
  | [ch] => some ch.toNat
  | _ => none

def isUnicodeKey (base : Nat) : Bool :=
  127 < base && base &&& KeyCode.maskType == 0

def unicodeKeyBytes (base : Nat) : Option Bytes :=
  let size := base / 0x1000000 % 32
  if size ≤ 3 then
    some ((List.range size).map fun i => UInt8.ofNat (base / (256 ^ i)))
  else none

def packUtf8Key (text : Bytes) (width : Nat) : Nat :=
  let payload := text.foldr (fun byte rest => byte.toNat + 256 * rest) 0
  (width + 1) * 0x20000000 + text.length * 0x1000000 + payload

private def parseHex (rest : Bytes) : KeyParse :=
  match scanUnsigned 16 rest with
  | none => .unknown
  | some code =>
    if code < 32 then .key code
    else if 0x140000 ≤ code ∨ (0xd800 ≤ code ∧ code ≤ 0xdfff) then .unknown
    else if 0x10000 ≤ code then .outside
    else
      let text := bytes (String.singleton (Char.ofNat code))
      .key (packUtf8Key text (if code ≤ 127 then 1 else Format.referenceWidth code))

private def findCode (names : List (Bytes × Nat)) (text : Bytes) : Nat :=
  match names.find? (fun row => equalFold text row.1) with
  | some row => row.2 % KeyCode.modulus
  | none =>
    match text with
    | 85 :: 115 :: 101 :: 114 :: rest =>
      match scanUnsigned 10 rest with
      | some n => if n ≤ KeyCode.nuser then KeyCode.user + n else KeyCode.unknown
      | none => KeyCode.unknown
    | _ => KeyCode.unknown

private def utf8Lead (byte : UInt8) : Bool :=
  decide ((0xc2 ≤ byte.toNat ∧ byte.toNat ≤ 0xdf) ∨
    (0xe0 ≤ byte.toNat ∧ byte.toNat ≤ 0xef) ∨
    (0xf0 ≤ byte.toNat ∧ byte.toNat ≤ 0xf4))

def parseKeyBody (names : List (Bytes × Nat)) (modifiers : Nat) : Bytes → KeyParse
  | [] => .unknown
  | byte :: rest =>
    if rest = [] ∧ byte.toNat ≤ 127 then
      if byte.toNat < 32 then .unknown else .key (byte.toNat ||| modifiers)
    else if utf8Lead byte then
      match rest with
      | [b, c, d] => if Parse.utf8Four byte b c d then .outside else .unknown
      | [_] | [_, _] =>
        match utf8Codepoint (byte :: rest) with
        | none => .unknown
        | some code => .key (packUtf8Key (byte :: rest) (Format.referenceWidth code) ||| modifiers)
      | _ => .unknown
    else
      let code := findCode names (byte :: rest)
      if code == KeyCode.unknown then .unknown
      else
        let base := if modifiers &&& KeyCode.metaBit == 0 then
          KeyCode.withoutImpliedMeta code
        else code
        let modified := base ||| modifiers
        if modified == KeyCode.unknown then .unknown else .key modified

def parseModified (names : List (Bytes × Nat)) : Bytes → Nat → KeyParse
  | byte :: next :: rest, modifiers =>
    if next == 45 then
      match asciiLower byte with
      | 99 => parseModified names rest (modifiers ||| KeyCode.ctrl)
      | 109 => parseModified names rest (modifiers ||| KeyCode.metaBit)
      | 115 => parseModified names rest (modifiers ||| KeyCode.shift)
      | _ => .unknown
    else parseKeyBody names modifiers (byte :: next :: rest)
  | text, modifiers => parseKeyBody names modifiers text

private def specialNames : List (Nat × Bytes) :=
  [(KeyCode.none, bytes "None"),
   (KeyCode.unknown, bytes "Unknown"),
   (KeyCode.any, bytes "Any"),
   (KeyCode.focusIn, bytes "FocusIn"),
   (KeyCode.focusOut, bytes "FocusOut"),
   (KeyCode.pasteStart, bytes "PasteStart"),
   (KeyCode.pasteEnd, bytes "PasteEnd"),
   (KeyCode.reportDarkTheme, bytes "ReportDarkTheme"),
   (KeyCode.reportLightTheme, bytes "ReportLightTheme"),
   (KeyCode.mouse, bytes "Mouse"),
   (KeyCode.dragging, bytes "Dragging"),
   (KeyCode.mouseMovePane, bytes "MouseMovePane"),
   (KeyCode.mouseMoveStatus, bytes "MouseMoveStatus"),
   (KeyCode.mouseMoveStatusLeft, bytes "MouseMoveStatusLeft"),
   (KeyCode.mouseMoveStatusRight, bytes "MouseMoveStatusRight"),
   (KeyCode.mouseMoveBorder, bytes "MouseMoveBorder")]

private def digits (base n : Nat) : Bytes :=
  (Nat.toDigits base n).map (fun ch => UInt8.ofNat ch.toNat)

def printModifiers (code : Nat) : Bytes :=
  (if code &&& KeyCode.ctrl != 0 then bytes "C-" else []) ++
  (if code &&& KeyCode.metaBit != 0 then bytes "M-" else []) ++
  (if code &&& KeyCode.shift != 0 then bytes "S-" else [])

def reservedName (base : Nat) : Option Bytes :=
  match specialNames.find? (fun row => base == row.1) with
  | some row => some row.2
  | none =>
    if base &&& KeyCode.maskType == KeyCode.user then
      some ((bytes "User" ++ digits 10 (base - KeyCode.user)).take 7)
    else none

def firstName (names : List (Bytes × Nat)) (base : Nat) : Option Bytes :=
  (names.find? (fun row => base == row.2 &&& KeyCode.maskKey)).map Prod.fst

end KeyConversion

open Tmuxspec.Parse (bytes)
open KeyConversion

def keyFromString (names : List (Bytes × Nat)) : Bytes → KeyParse
  | [] => .unknown
  | [byte] => parseKeyBody names 0 [byte]
  | first :: second :: rest =>
    let text := first :: second :: rest
    if equalFold text (bytes "None") then .key KeyCode.none
    else if equalFold text (bytes "Any") then .key KeyCode.any
    else if first == 48 && second == 120 then parseHex rest
    else if first == 94 then
      if rest.isEmpty then .key ((asciiLower second).toNat ||| KeyCode.ctrl)
      else parseModified names (second :: rest) KeyCode.ctrl
    else parseModified names text 0

def keyToString (names : List (Bytes × Nat)) (code : Nat) : KeyPrint :=
  let saved := code % KeyCode.modulus
  if saved &&& KeyCode.literal != 0 then
    let byte := UInt8.ofNat (saved &&& 0xff)
    .text (if byte == 0 then [] else [byte])
  else
    let modifierText := printModifiers saved
    let base := saved &&& KeyCode.maskKey
    match (reservedName base).orElse (fun _ => firstName names base) with
    | some name => .text ((modifierText ++ name).take 63)
    | none =>
      if isUnicodeKey base then
        match unicodeKeyBytes base with
        | some text => .text (modifierText ++ text.takeWhile (· != 0))
        | none => .outside
      else if 255 < base then .text (bytes "Invalid#" ++ digits 16 saved)
      else if 32 < base ∧ base ≤ 126 then .text (modifierText ++ [UInt8.ofNat base])
      else if base == 127 then .text (modifierText ++ bytes "C-?")
      else .outside

end Tmuxspec.Options
