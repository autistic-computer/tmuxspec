import Tmuxspec.Options.TreeThm
import Tmuxspec.Options.TableThm

namespace Tmuxspec.Options

open Tmuxspec.Parse (bytes)

local instance {ε α : Type} [DecidableEq ε] [DecidableEq α] : DecidableEq (Except ε α)
  | .error a, .error b => decidable_of_iff (a = b) (by simp)
  | .ok a, .ok b => decidable_of_iff (a = b) (by simp)
  | .error _, .ok _ | .ok _, .error _ => isFalse (by intro h; cases h)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem bracket_split (delimiter : UInt8) (front suffix : Bytes)
    (clean : delimiter ∉ front) :
    ((front ++ delimiter :: suffix).takeWhile (· != delimiter)) = front ∧
    ((front ++ delimiter :: suffix).dropWhile (· != delimiter)) = delimiter :: suffix := by
  induction front with
  | nil => simp [List.takeWhile, List.dropWhile]
  | cons b rest ih =>
    have ne : b ≠ delimiter := fun eq => clean (eq ▸ List.mem_cons_self)
    have clear : delimiter ∉ rest := fun mem => clean (List.mem_cons_of_mem _ mem)
    obtain ⟨take, drop⟩ := ih clear
    simp [List.takeWhile, List.dropWhile, ne, take, drop]

theorem match_bracket (cat : Catalog) (name key : Bytes)
    (nonempty : name ≠ []) (base : (91 : UInt8) ∉ name) (inside : (93 : UInt8) ∉ key) :
    options_match cat (name ++ [91] ++ key ++ [93]) =
      match options_array_correct_key key with
      | none => .error .invalid
      | some k => (options_match cat name).map (fun matched => (matched.1, some k)) := by
  obtain ⟨takeName, dropName⟩ := bracket_split 91 name (key ++ [93]) base
  obtain ⟨takeKey, dropKey⟩ := bracket_split 93 key [] inside
  have raw : name ++ [91] ++ key ++ [93] = name ++ 91 :: (key ++ [93]) := by
    simp [List.append_assoc]
  have nonemptyRaw : (name ++ 91 :: (key ++ [93])).isEmpty = false := by simp
  have cleanHalves (xs : Bytes) (clean : (91 : UInt8) ∉ xs) :
      xs.takeWhile (· != 91) = xs ∧ xs.dropWhile (· != 91) = [] := by
    induction xs with
    | nil => simp
    | cons b rest ih =>
      have ne : b ≠ 91 := fun eq => clean (eq ▸ List.mem_cons_self)
      have clear : (91 : UInt8) ∉ rest := fun mem => clean (List.mem_cons_of_mem _ mem)
      obtain ⟨take, drop⟩ := ih clear
      have keep : (b != (91 : UInt8)) = true := by simpa using ne
      simp only [List.takeWhile, List.dropWhile, keep, if_true, take, drop, and_self]
  have halves := cleanHalves name base
  have nonemptyName : name.isEmpty = false := by simpa using nonempty
  rw [raw]
  simp only [options_match, options_parse, nonemptyRaw, nonemptyName, Bool.false_eq_true,
    if_false, takeName, dropName, takeKey, dropKey, bne_self_eq_false,
    bind, Option.bind, Except.bind, pure, Except.pure]
  rw [halves.1, halves.2]
  cases k : options_array_correct_key key <;> cases user : isUser name <;>
    cases matched : matchRows (options_map_name cat name) cat.rows.toList <;>
      simp [user, matched, Except.map] <;> rfl

theorem bracket_key_with_closer :
    options_array_correct_key [97, 93] = some (.text [97, 93]) ∧
    options_match catalog (bytes "user-keys[a]]") = .error .invalid := by decide +kernel

theorem bracket_empty_base_counterexample :
    let row : Row := { (default : Row) with name := bytes "only" }
    let sample : Catalog := ⟨#[row], []⟩
    options_match sample [] = .error .invalid ∧
      options_match sample (bytes "[0]") = .ok (bytes "only", some (.index 0)) := by decide +kernel

theorem filter_for_match_head (name : Bytes) (first : UInt8) (rows : List Row)
    (head : name.head? = some first) :
    prefixRows name (rows.filter (fun r => r.name.head? == some first)) = prefixRows name rows := by
  unfold prefixRows
  rw [List.filter_filter]
  apply List.filter_congr
  intro row _
  by_cases pref : name <+: row.name
  · have same : row.name.head? = some first := by
      obtain ⟨rest, eq⟩ := pref
      rw [← eq]
      cases name with
      | nil => simp at head
      | cons b tail => simpa only [List.cons_append, List.head?_cons] using head
    simp [pref, same]
  · simp [pref]

theorem table_find_distinct (rows : List Row) (row : Row) (member : row ∈ rows)
    (distinct : (rows.map Row.name).Nodup) :
    rows.find? (fun r => r.name == row.name) = some row := by
  induction rows with
  | nil => cases member
  | cons hd tl ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · simp
    · have ne : hd.name ≠ row.name := fun eq =>
        (List.nodup_cons.mp distinct).1 (List.mem_map.mpr ⟨row, tail, eq.symm⟩)
      simp [ne, ih tail (List.nodup_cons.mp distinct).2]

def matchBucket (first : UInt8) : List Row :=
  catalog.rows.toList.filter (fun r => r.name.head? == some first)

def checkBucket (first : UInt8) : Bool :=
  (matchBucket first).all (fun r => decide (matchRows r.name (matchBucket first) = .ok r.name))

set_option maxHeartbeats 0 in
theorem catalog_bucket_matches : ∀ i : Fin 26, checkBucket (UInt8.ofNat (97 + i.val)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem catalog_parsed_name (row : Row) (member : row ∈ catalog.rows.toList) :
    options_parse row.name = some (row.name, none) ∧ isUser row.name = false ∧
    options_map_name catalog row.name = row.name ∧
    ∃ first : UInt8, row.name.head? = some first ∧ 97 ≤ first.toNat ∧ first.toNat ≤ 122 := by
  have checked : catalog.rows.toList.all (fun r =>
    decide (options_parse r.name = some (r.name, none) ∧ isUser r.name = false ∧
      options_map_name catalog r.name = r.name) &&
      (r.name.head?.any (fun b => decide (97 ≤ b.toNat ∧ b.toNat ≤ 122)))) = true := by decide +kernel
  have hit := List.all_eq_true.mp checked row member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hit
  refine ⟨hit.1.1, hit.1.2.1, hit.1.2.2, ?_⟩
  cases h : row.name.head? with
  | none => simp [h] at hit
  | some first => exact ⟨first, rfl, by simpa [h] using hit.2⟩

theorem catalog_matches_row (row : Row) (member : row ∈ catalog.rows.toList) :
    options_match catalog row.name = .ok (row.name, none) ∧
    options_search catalog row.name = some row := by
  obtain ⟨parsed, builtin, mapped, first, head, lo, hi⟩ := catalog_parsed_name row member
  let index : Fin 26 := ⟨first.toNat - 97, by omega⟩
  have num : 97 + index.val = first.toNat := by dsimp [index]; omega
  have checked : checkBucket first = true := by
    simpa [num] using catalog_bucket_matches index
  have inBucket : row ∈ matchBucket first := List.mem_filter.mpr ⟨member, by simp [head]⟩
  have inGroup : matchRows row.name (matchBucket first) = .ok row.name :=
    of_decide_eq_true (List.all_eq_true.mp checked row inBucket)
  have matched : matchRows row.name catalog.rows.toList = .ok row.name := by
    unfold matchBucket at inGroup
    unfold matchRows at inGroup ⊢
    rw [filter_for_match_head _ _ _ head] at inGroup
    exact inGroup
  refine ⟨?_, table_find_distinct _ _ member catalogNamesDistinct⟩
  simp [options_match, parsed, builtin, mapped, matched, bind, Except.bind, pure, Except.pure]

theorem catalog_matches_rename (old canonical : Bytes)
    (member : (old, canonical) ∈ catalog.renames) :
    options_match catalog old = .ok (canonical, none) ∧
    ∃ row ∈ catalog.rows.toList, row.name = canonical ∧ options_search catalog canonical = some row := by
  have checked : catalog.renames.all (fun p =>
      decide (options_match catalog p.1 = .ok (p.2, none)) &&
        catalog.rows.toList.any (fun row => row.name == p.2)) = true := by decide +kernel
  have h := List.all_eq_true.mp checked (old, canonical) member
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
  obtain ⟨matched, row, mem, name⟩ := h
  exact ⟨matched, row, mem, name, name ▸ (catalog_matches_row row mem).2⟩

end Tmuxspec.Options
