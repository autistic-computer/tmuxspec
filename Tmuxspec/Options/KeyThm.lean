import Tmuxspec.Options.Key

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)
open KeyConversion

theorem key_ascii (names : List (Bytes × Nat)) (b : UInt8)
    (lo : 0x20 ≤ b.toNat) (hi : b.toNat ≤ 0x7e) :
    keyFromString names [b] = .key b.toNat := by
  simp [keyFromString, parseKeyBody, show b.toNat ≤ 127 by omega, Nat.not_lt.mpr lo]

private def CtrlPrintFacts (n : Nat) : Prop :=
  let code := (KeyCode.ctrl ||| n) % KeyCode.modulus
  code &&& KeyCode.literal = 0 ∧
    printModifiers code = [67, 45] ∧
    code &&& KeyCode.maskKey = n ∧
    reservedName n = none

private instance (n : Nat) : Decidable (CtrlPrintFacts n) := by
  unfold CtrlPrintFacts
  infer_instance

private theorem ctrlPrintFacts (n : Nat) (lo : 97 ≤ n) (hi : n ≤ 122) :
    CtrlPrintFacts n := by
  have allLetters : ∀ i : Fin 26, CtrlPrintFacts (97 + i.val) := by decide +kernel
  have facts := allLetters ⟨n - 97, by omega⟩
  change CtrlPrintFacts (97 + (n - 97)) at facts
  rwa [show 97 + (n - 97) = n by omega] at facts

theorem key_ctrl_letter (names : List (Bytes × Nat)) (b : UInt8)
    (lo : 97 ≤ b.toNat) (hi : b.toNat ≤ 122) :
    keyFromString names [67, 45, b] = .key (KeyCode.ctrl ||| b.toNat) ∧
    (keyToString names (KeyCode.ctrl ||| b.toNat) = .text [67, 45, b] ↔
      firstName names b.toNat = none ∨ firstName names b.toNat = some [b]) := by
  constructor
  · have foldedNone : (bytes "None").map asciiLower = [110, 111, 110, 101] := by decide +kernel
    have foldedAny : (bytes "Any").map asciiLower = [97, 110, 121] := by decide +kernel
    simp [keyFromString, equalFold, foldedNone, foldedAny, asciiLower, parseModified, parseKeyBody,
      show b.toNat ≤ 127 by omega, show ¬ b.toNat < 32 by omega, Nat.or_comm]
  · obtain ⟨literal, modifierText, base, reserved⟩ := ctrlPrintFacts b.toNat lo hi
    cases first : firstName names b.toNat with
    | none =>
      simp [keyToString, isUnicodeKey, literal, modifierText, base, reserved, first,
        show ¬ 127 < b.toNat by omega, show ¬ 255 < b.toNat by omega,
        show 32 < b.toNat ∧ b.toNat ≤ 126 by omega]
    | some label =>
      have cropped : label.take 61 = [b] ↔ label = [b] := by
        cases label with
        | nil => simp
        | cons head tail => cases tail <;> simp
      simp [keyToString, literal, modifierText, base, reserved, first, cropped]

private def namedKeys : List (Bytes × Nat) :=
  [(bytes "F1", KeyCode.f1 ||| KeyCode.impliedMeta),
   (bytes "IC", KeyCode.ic ||| KeyCode.impliedMeta),
   (bytes "Insert", KeyCode.ic ||| KeyCode.impliedMeta),
   (bytes "Space", 32),
   (bytes "BSpace", KeyCode.bspace),
   (bytes "Tab", 9),
   (bytes "Enter", 13),
   (bytes "Escape", 27),
   (bytes "Up", KeyCode.up ||| KeyCode.cursor ||| KeyCode.impliedMeta),
   (bytes "Down", KeyCode.down ||| KeyCode.cursor ||| KeyCode.impliedMeta)]

theorem key_print_parse_named (row : Bytes × Nat) (h : row ∈ namedKeys) :
    let first := firstName namedKeys (row.2 &&& KeyCode.maskKey)
    let name := first.getD []
    first = some name ∧
    keyToString namedKeys row.2 = .text name ∧
    keyToString namedKeys (KeyCode.withoutImpliedMeta row.2) = .text name ∧
    keyFromString namedKeys name = .key (KeyCode.withoutImpliedMeta row.2) := by
  simp only [namedKeys, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

example :
    keyFromString namedKeys (bytes "Insert") = .key KeyCode.ic ∧
    keyToString namedKeys KeyCode.ic = .text (bytes "IC") := by decide +kernel

example :
    keyToString namedKeys (KeyCode.f1 ||| KeyCode.impliedMeta) = .text (bytes "F1") ∧
    keyFromString namedKeys (bytes "F1") = .key KeyCode.f1 ∧
    KeyCode.f1 ≠ (KeyCode.f1 ||| KeyCode.impliedMeta) := by decide +kernel

example :
    keyToString [(bytes "Alias", 97)] (KeyCode.ctrl ||| 97) = .text (bytes "C-Alias") :=
  by decide +kernel

theorem key_print_not_inverse :
    keyToString namedKeys 127 = .text (bytes "C-?") ∧
    keyFromString namedKeys (bytes "C-?") = .key (KeyCode.ctrl ||| 63) ∧
    (KeyCode.ctrl ||| 63) ≠ 127 := by decide +kernel

private def allModifiers : Nat :=
  KeyCode.ctrl ||| KeyCode.metaBit ||| KeyCode.shift

example : keyFromString [] (bytes "C-M-S-x") = .key (allModifiers ||| 120) := by decide +kernel
example : keyFromString [] (bytes "C-s-m-x") = .key (allModifiers ||| 120) := by decide +kernel
example : keyFromString [] (bytes "m-C-S-x") = .key (allModifiers ||| 120) := by decide +kernel
example : keyFromString [] (bytes "M-s-c-x") = .key (allModifiers ||| 120) := by decide +kernel
example : keyFromString [] (bytes "s-c-M-x") = .key (allModifiers ||| 120) := by decide +kernel
example : keyFromString [] (bytes "S-M-c-x") = .key (allModifiers ||| 120) := by decide +kernel
example : keyFromString [] (bytes "c-C-X") = .key (KeyCode.ctrl ||| 88) := by decide +kernel
example : keyFromString [] (bytes "C--") = .key (KeyCode.ctrl ||| 45) := by decide +kernel
example : keyFromString [] (bytes "^x") = .key (KeyCode.ctrl ||| 120) := by decide +kernel
example : keyFromString [] (bytes "^X") = .key (KeyCode.ctrl ||| 120) := by decide +kernel
example : keyFromString [] (bytes "^M-x") = .key (KeyCode.ctrl ||| KeyCode.metaBit ||| 120) :=
  by decide +kernel
example : keyFromString [] (bytes "^") = .key 94 := by decide +kernel
example : keyFromString [] (bytes "nOnE") = .key KeyCode.none := by decide +kernel
example : keyFromString [] (bytes "aNY") = .key KeyCode.any := by decide +kernel
example : keyFromString [] (bytes "C-None") = .unknown := by decide +kernel
example : keyFromString [] (bytes "X-a") = .unknown := by decide +kernel
example : keyFromString [] (bytes "M-") = .unknown := by decide +kernel
example : keyFromString [] [] = .unknown := by decide +kernel
example : keyFromString namedKeys [9] = .unknown := by decide +kernel
example : keyFromString namedKeys (bytes "tAb") = .key 9 := by decide +kernel
example : keyFromString namedKeys (bytes "M-F1") =
    .key (KeyCode.metaBit ||| KeyCode.f1 ||| KeyCode.impliedMeta) := by decide +kernel
example : keyFromString namedKeys (bytes "Up") = .key (KeyCode.up ||| KeyCode.cursor) :=
  by decide +kernel
example : keyFromString [] (bytes "0x") = .unknown := by decide +kernel
example : keyFromString [] (bytes "0X1f") = .unknown := by decide +kernel
example : keyFromString [] (bytes "0x \t+0X1frest") = .key 31 := by decide +kernel
example : keyFromString [] (bytes "0x-0x") = .key 0 := by decide +kernel
example : keyFromString [] (bytes "0x+z") = .unknown := by decide +kernel
example : keyFromString [] (bytes "0x--1") = .unknown := by decide +kernel
example : keyFromString [] (bytes "0x-100000001") = .unknown := by decide +kernel
example : keyFromString [] (bytes "0x-ffffffff") = .key 1 := by decide +kernel
example : keyFromString [] (bytes "0x10000000a") = .key 10 := by decide +kernel
example : keyFromString [] (bytes "0x1000000000000000a") = .unknown := by decide +kernel
example : keyFromString [] (bytes "0x7f") = .key 0x4100007f := by decide +kernel
example : keyFromString [] (bytes "0xd800") = .unknown := by decide +kernel
example : keyFromString [] (bytes "0x110000") = .outside := by decide +kernel
example : keyFromString [] (bytes "0x140000") = .unknown := by decide +kernel
example : keyFromString [] (bytes "C-0x1f") = .unknown := by decide +kernel
example : keyFromString [] (bytes "User0") = .key KeyCode.user := by decide +kernel
example : keyFromString [] (bytes "User \t+1000rest") = .key (KeyCode.user + 1000) := by decide +kernel
example : keyFromString [] (bytes "User1001") = .unknown := by decide +kernel
example : keyFromString [] (bytes "user1") = .unknown := by decide +kernel
example : keyFromString [] (bytes "User+ 1") = .unknown := by decide +kernel
example : keyFromString [] (bytes "User0x10") = .key KeyCode.user := by decide +kernel
example : keyFromString [] (bytes "User4294967297") = .key (KeyCode.user + 1) := by decide +kernel
example : keyFromString [] (bytes "User-4294967295") = .key (KeyCode.user + 1) := by decide +kernel
example : keyFromString [] (bytes "User18446744073709551616") = .unknown := by decide +kernel
example : keyFromString [] (bytes "🚀") = .outside := by decide +kernel
example : keyFromString [] [0xc2] = .unknown := by decide +kernel
example : keyFromString [] [0x80] = .unknown := by decide +kernel
example : keyFromString [] [94, 0xc2] = .key (KeyCode.ctrl ||| 0xc2) := by decide +kernel

example : keyToString [] (allModifiers ||| 120) = .text (bytes "C-M-S-x") := by decide +kernel
example : keyToString [] (KeyCode.user + 1000) = .text (bytes "User100") := by decide +kernel
example : keyToString [] (KeyCode.user + 1001) = .text (bytes "User100") := by decide +kernel
example : keyToString [] (KeyCode.ctrl ||| KeyCode.literal) = .text [] := by decide +kernel
example : keyToString [] (KeyCode.ctrl ||| KeyCode.literal ||| 128) = .text [128] := by decide +kernel
example : keyToString [] (KeyCode.ctrl ||| KeyCode.mouseMoveBorder) =
    .text (bytes "C-MouseMoveBorder") := by decide +kernel
example : keyToString [] (KeyCode.ctrl ||| 0x2000000ab) =
    .text (bytes "Invalid#2002000000ab") := by decide +kernel
example : keyToString [] 128 = .text [] := by decide +kernel
example : keyToString [] 32 = .outside := by decide +kernel

example : keyFromString [] (bytes "C-b") = .key (KeyCode.ctrl ||| 98) ∧
    keyToString [] (KeyCode.ctrl ||| 98) = .text (bytes "C-b") := by decide +kernel
example : keyFromString [] (bytes "None") = .key KeyCode.none ∧
    keyToString [] KeyCode.none = .text (bytes "None") := by decide +kernel
example : keyFromString [] (bytes "C-?") = .key (KeyCode.ctrl ||| 63) ∧
    keyToString [] 127 = .text (bytes "C-?") := by decide +kernel

theorem key_print_parse_unicode_examples :
    keyFromString [] (bytes "é") = .key 0x4200a9c3 ∧
    keyFromString [] (bytes "0xe9") = .key 0x4200a9c3 ∧
    keyToString [] 0x4200a9c3 = .text (bytes "é") ∧
    keyFromString [] [0xcc, 0x81] = .key 0x220081cc ∧
    keyToString [] 0x220081cc = .text [0xcc, 0x81] ∧
    keyFromString [] (bytes "M-中") = .key (KeyCode.metaBit ||| 0x63adb8e4) ∧
    keyToString [] (KeyCode.metaBit ||| 0x63adb8e4) = .text (bytes "M-中") := by decide +kernel

theorem unicodeKeyBytes_pack_three (a b c : UInt8) (width : Nat) :
    unicodeKeyBytes (packUtf8Key [a, b, c] width) = some [a, b, c] := by
  let packed := packUtf8Key [a, b, c] width
  have packedEq : packed =
      (width + 1) * 536870912 + 50331648 + (a.toNat + 256 * (b.toNat + 256 * c.toNat)) := by
    simp [packed, packUtf8Key]
  have aBound := a.toNat_lt
  have bBound := b.toNat_lt
  have cBound := c.toNat_lt
  have sizeField : packed / 16777216 = (width + 1) * 32 + 3 := by omega
  have size : packed / 16777216 % 32 = 3 := by rw [sizeField]; omega
  have low : packed % 256 = a.toNat := by omega
  have mid : packed / 256 % 256 = b.toNat := by omega
  have high : packed / 65536 % 256 = c.toNat := by omega
  change unicodeKeyBytes packed = _
  unfold unicodeKeyBytes
  rw [size]
  have aEq : UInt8.ofNat packed = a := UInt8.toNat_inj.mp (by simpa using low)
  have bEq : UInt8.ofNat (packed / 256) = b := UInt8.toNat_inj.mp (by simpa using mid)
  have cEq : UInt8.ofNat (packed / 65536) = c := UInt8.toNat_inj.mp (by simpa using high)
  have indices : List.range 3 = [0, 1, 2] := by decide
  have square : (256 : Nat) ^ 2 = 65536 := by decide
  simp [indices, square, aEq, bEq, cEq]

theorem key_hex_ascii_print_not_inverse :
    keyFromString [] (bytes "0x41") = .key 0x41000041 ∧
    keyToString [] 0x41000041 = .text (bytes "A") ∧
    keyFromString [] (bytes "A") = .key 65 := by decide +kernel

end Tmuxspec.Options
