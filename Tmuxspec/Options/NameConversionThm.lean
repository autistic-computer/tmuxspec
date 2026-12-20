import Lean.Elab.Command
import Tmuxspec.Options.TableThm
import Tmuxspec.Options.ColourThm
import Tmuxspec.Options.KeyThm
import Tmuxspec.Options.NameConversionThm.ControlKeys
import Tmuxspec.Options.NameConversionThm.ColourLabels
import Tmuxspec.Options.NameConversionThm.ColourBucketsEarly
import Tmuxspec.Options.NameConversionThm.ColourBucketsLate
import Tmuxspec.Options.NameConversionThm.ColourBuiltinsEarly
import Tmuxspec.Options.NameConversionThm.ColourBuiltinsLate

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

open Lean Elab Command in
local elab "colour_name_helper" : command => do
  let decl := mkPrivateNameCore `Tmuxspec.Options.Colour `Tmuxspec.Options.Colour.byName
  modifyEnv fun env => addAlias env `Tmuxspec.Options.Colour.byName decl

colour_name_helper

theorem nodup_from_colour_buckets (names : List Bytes)
    (buckets : ∀ name ∈ names, (names.filter (fun label => label.head? == name.head?)).Nodup) :
    names.Nodup := by
  induction names with
  | nil => simp
  | cons head tail ih =>
    apply List.nodup_cons.mpr
    constructor
    · intro later
      have check := buckets head List.mem_cons_self
      simp only [List.filter_cons, beq_self_eq_true, if_true, List.nodup_cons] at check
      exact check.1 (List.mem_filter.mpr ⟨later, by simp⟩)
    · apply ih
      intro label member
      have check := buckets label (List.mem_cons_of_mem _ member)
      cases same : head.head? == label.head? with
      | false => simpa only [List.filter_cons, same, Bool.false_eq_true, if_false] using check
      | true =>
        have h : (head :: tail.filter (fun x => x.head? == label.head?)).Nodup := by
          simpa only [List.filter_cons, same, if_true] using check
        exact (List.nodup_cons.mp h).2

set_option maxHeartbeats 0 in
theorem colour_buckets_distinct : ∀ i : Fin 26,
    (foldedColourLabels.filter (fun name => name.head? == some (UInt8.ofNat (97 + i.val)))).Nodup := by
  intro i
  by_cases early : i.val < 13
  · exact colour_buckets_a_m ⟨i.val, early⟩
  · let last : Fin 13 := ⟨i.val - 13, by omega⟩
    have same : 110 + last.val = 97 + i.val := by dsimp [last]; omega
    simpa only [same] using colour_buckets_n_z last

set_option maxHeartbeats 0 in
theorem colour_folded_names_distinct : foldedColourLabels.Nodup := by
  apply nodup_from_colour_buckets
  intro label member
  have hasHead := List.all_eq_true.mp colour_labels_lower_heads label member
  cases h : label.head? with
  | none => simp [h] at hasHead
  | some first =>
    have bounds : 97 ≤ first.toNat ∧ first.toNat ≤ 122 := by simpa [h] using hasHead
    let i : Fin 26 := ⟨first.toNat - 97, by omega⟩
    have num : 97 + i.val = first.toNat := by dsimp [i]; omega
    simpa only [num, UInt8.ofNat_toNat] using colour_buckets_distinct i

theorem colourName_find {rows : List (Bytes × Nat)} {name : Bytes} {rgb : Nat}
    (distinct : (rows.map (fun p => p.1.map Colour.asciiLower)).Nodup)
    (member : (name, rgb) ∈ rows) :
    (rows.findSome? fun p => if name.map Colour.asciiLower == p.1.map Colour.asciiLower
      then some (Colour.rgbFlag + Int.ofNat p.2) else none) = some (Colour.rgbFlag + Int.ofNat rgb) := by
  induction rows with
  | nil => cases member
  | cons hd tl ih =>
    rcases List.mem_cons.mp member with same | inTail
    · subst hd
      simp
    · have fresh := (List.nodup_cons.mp distinct).1
      have ne : name.map Colour.asciiLower ≠ hd.1.map Colour.asciiLower := fun eq => by
        apply fresh
        exact List.mem_map.mpr ⟨(name, rgb), inTail, eq⟩
      have miss : (name.map Colour.asciiLower == hd.1.map Colour.asciiLower) = false := by simpa using ne
      rw [List.findSome?_cons, miss]
      exact ih (List.nodup_cons.mp distinct).2 inTail

set_option maxHeartbeats 0 in
theorem colourNames_readBuiltin (name : Bytes) (rgb : Nat) (member : (name, rgb) ∈ colourNames) :
    Colour.readBuiltin name = ((colourNameShadows.find? (·.1 == name)).map (some ∘ Prod.snd)) ∧
      Colour.stripPrefix (bytes "grey") name = none ∧ Colour.stripPrefix (bytes "gray") name = none := by
  have checked : colourNames.all colourBuiltinAgreement = true := by
    rw [← List.take_append_drop 330 colourNames, List.all_append,
      colour_read_builtin_take, colour_read_builtin_drop, Bool.true_and]
  simpa [colourBuiltinAgreement, Bool.and_eq_true, and_assoc] using
    List.all_eq_true.mp checked (name, rgb) member

theorem colourNames_parse (name : Bytes) (rgb : Nat) (member : (name, rgb) ∈ colourNames) :
    colourFromString colourNames name = some (catalogColourValue name rgb) := by
  obtain ⟨builtin, grey, gray⟩ := colourNames_readBuiltin name rgb member
  have byName := colourName_find colour_folded_names_distinct member
  unfold colourFromString catalogColourValue
  rw [builtin]
  cases shadow : colourNameShadows.find? (·.1 == name) with
  | some pair => rfl
  | none =>
    change Colour.byName colourNames name = some (Colour.rgbFlag + Int.ofNat rgb)
    unfold Colour.byName
    simp only [grey, gray, Option.orElse_none]
    exact byName

theorem colourNames_shadow_counterexample :
    (bytes "red", 0xff0000) ∈ colourNames ∧
    colourFromString colourNames (bytes "red") = some 1 ∧
    colourFromString colourNames (bytes "red") ≠ some (Colour.rgbFlag + 0xff0000) := by
  decide +kernel

theorem colourNames_print_rgb (rgb : Nat) (bound : rgb < 0x1000000) :
    colourToString (Colour.rgbFlag + Int.ofNat rgb) =
      35 :: (Colour.rgbDigits rgb).map Colour.printHexDigit := by
  let c := Colour.rgbFlag + (rgb : Int)
  have present : c ≠ -1 := by simp [c, Colour.rgbFlag]; omega
  have theme : Colour.hasFlag c Colour.themeFlag = false := by
    change decide ((0x04000000 : Int) ≤ (0x02000000 + (rgb : Int)) % 0x08000000) = false
    simp only [decide_eq_false_iff_not]
    omega
  have hasRGB : Colour.hasFlag c Colour.rgbFlag = true := by
    change decide ((0x02000000 : Int) ≤ (0x02000000 + (rgb : Int)) % 0x04000000) = true
    simp only [decide_eq_true_eq]
    omega
  have low : (c % 0x1000000).toNat = rgb := by
    change ((0x02000000 + (rgb : Int)) % 0x1000000).toNat = rgb
    omega
  change colourToString c = _
  rw [colourToString]
  simp only [beq_iff_eq, ite_eq_right present, theme, Bool.false_eq_true, ↓reduceIte, hasRGB, low]

theorem colourNames_print (name : Bytes) (rgb : Nat) (member : (name, rgb) ∈ colourNames) :
    colourToString (catalogColourValue name rgb) =
      if (colourNameShadows.find? (·.1 == name)).isSome then name
      else 35 :: (Colour.rgbDigits rgb).map Colour.printHexDigit := by
  have bounded : colourNames.all (fun p => decide (p.2 < 0x1000000)) = true := by decide +kernel
  have bound : rgb < 0x1000000 := of_decide_eq_true (List.all_eq_true.mp bounded (name, rgb) member)
  cases found : colourNameShadows.find? (·.1 == name) with
  | none => simpa [catalogColourValue, found] using colourNames_print_rgb rgb bound
  | some pair =>
    have mem := List.mem_of_find?_eq_some found
    have hit : pair.1 = name := by simpa using List.find?_some found
    have checked : colourNameShadows.all (fun p => colourToString p.2 == p.1) = true := by decide +kernel
    simpa [catalogColourValue, found, hit] using List.all_eq_true.mp checked pair mem

theorem colourNames_shared_rgb (first second : Bytes) (rgb : Nat)
    (firstMember : (first, rgb) ∈ colourNames) (secondMember : (second, rgb) ∈ colourNames)
    (firstUnshadowed : (colourNameShadows.find? (·.1 == first)) = none)
    (secondUnshadowed : (colourNameShadows.find? (·.1 == second)) = none) :
    colourFromString colourNames first = colourFromString colourNames second ∧
      colourToString (catalogColourValue first rgb) =
        35 :: (Colour.rgbDigits rgb).map Colour.printHexDigit := by
  refine ⟨?_, ?_⟩
  · rw [colourNames_parse first rgb firstMember, colourNames_parse second rgb secondMember]
    simp [catalogColourValue, firstUnshadowed, secondUnshadowed]
  · simpa [firstUnshadowed] using colourNames_print first rgb firstMember

end Tmuxspec.Options
