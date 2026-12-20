import Tmuxspec.Format.RegexTotalThm
import Tmuxspec.Format.Binary64Roundtrip
import Tmuxspec.Format.StrftimeThm
import Tmuxspec.Format.TotalThm

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

theorem length_takeWhile_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.takeWhile p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold List.takeWhile
    split
    · simp only [List.length_cons]
      have ih := length_takeWhile_le p xs
      omega
    · simp

theorem length_dropWhile_le {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.dropWhile p).length ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
    unfold List.dropWhile
    split
    · have ih := length_dropWhile_le p xs
      simp only [List.length_cons]
      omega
    · exact Nat.le_refl _

theorem contains_eq_false_iff_not_mem {α : Type} [BEq α] [LawfulBEq α] {xs : List α} {a : α} :
    xs.contains a = false ↔ a ∉ xs := by
  constructor
  · intro h hm
    have ht : xs.contains a = true := List.contains_iff_mem.mpr hm
    rw [ht] at h
    exact Bool.noConfusion h
  · intro hnm
    cases hc : xs.contains a with
    | false => rfl
    | true => exact (hnm (List.contains_iff_mem.mp hc)).elim

theorem takeWhile_append_drop_len {α : Type} (p : α → Bool) :
    ∀ xs : List α, xs.takeWhile p ++ xs.drop (xs.takeWhile p).length = xs
  | [] => rfl
  | x :: xs => by
    unfold List.takeWhile
    split
    · simp only [List.length_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (x :: ·) (takeWhile_append_drop_len p xs)
    · rfl

theorem mem_takeWhile_prop {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, x ∈ xs.takeWhile p → p x = true
  | [], _, h => nomatch h
  | y :: ys, x, h => by
    unfold List.takeWhile at h
    split at h
    · rename_i hy
      rcases List.mem_cons.mp h with rfl | htl
      · exact hy
      · exact mem_takeWhile_prop p htl
    · cases h

theorem drop_takeWhile_head_not {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, (xs.drop (xs.takeWhile p).length).head? = some x → p x = false
  | [], _, h => by simp at h
  | y :: ys, x, h => by
    unfold List.takeWhile at h
    cases hy : p y with
    | true =>
      simp only [hy, List.length_cons, List.drop_succ_cons] at h
      exact drop_takeWhile_head_not p h
    | false =>
      simp only [hy, List.length_nil, List.drop_zero,
        List.head?_cons, Option.some.injEq] at h
      subst h
      exact hy

theorem takeWhile_append_of_lt {α : Type} (p : α → Bool) :
    ∀ (xs ys : List α), (xs.takeWhile p).length < xs.length →
      (xs ++ ys).takeWhile p = xs.takeWhile p
  | [], _, h => by simp at h
  | x :: xs, ys, h => by
    cases hx : p x with
    | false => simp [List.takeWhile, hx]
    | true =>
      simp only [List.cons_append, List.takeWhile, hx, List.length_cons] at h ⊢
      exact congrArg (x :: ·) (takeWhile_append_of_lt p xs ys (by omega))

theorem flatten_replicate_length {α : Type} :
    ∀ (n : Nat) (xs : List α), (List.replicate n xs).flatten.length = n * xs.length
  | 0, _ => by simp
  | n + 1, xs => by
    rw [List.replicate_succ, List.flatten_cons, List.length_append, flatten_replicate_length n xs,
      Nat.succ_mul]
    omega

theorem toDigitsCore_length_le :
    ∀ (fuel k n : Nat) (ds : List Char), 1 ≤ k → n < 10 ^ k →
      (Nat.toDigitsCore 10 fuel n ds).length ≤ k + ds.length
  | 0, k, _, ds, _, _ => by
    simp only [Nat.toDigitsCore]
    omega
  | fuel + 1, k, n, ds, hk, hlt => by
    unfold Nat.toDigitsCore
    dsimp only
    split
    · simp only [List.length_cons]
      omega
    · rename_i hne
      have hk2 : 2 ≤ k := by
        by_cases h1 : k = 1
        · subst h1
          have : n / 10 = 0 := by simp at hlt; omega
          exact (hne this).elim
        · omega
      have hdiv : n / 10 < 10 ^ (k - 1) := by
        have hpow : 10 ^ k = 10 * 10 ^ (k - 1) := by
          conv => lhs; rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hlt
        exact Nat.div_lt_of_lt_mul hlt
      have ih := toDigitsCore_length_le fuel (k - 1) (n / 10) (Nat.digitChar (n % 10) :: ds) (by omega) hdiv
      simp only [List.length_cons] at ih
      omega

theorem digitBytes_length_le_pow {k n : Nat} (hk : 1 ≤ k) (hlt : n < 10 ^ k) :
    (Binary64.digitBytes n).length ≤ k := by
  unfold Binary64.digitBytes Nat.toDigits
  simp only [List.length_map]
  simpa using toDigitsCore_length_le (n + 1) k n [] hk hlt

theorem decimal_nat_length_le_pow {k n : Nat} (hk : 1 ≤ k) (hlt : n < 10 ^ k) :
    (decimal (Int.ofNat n)).length ≤ k := by
  rw [Binary64.decimal_digitBytes]
  exact digitBytes_length_le_pow hk hlt

theorem lt_ten_pow_succ : ∀ n : Nat, n < 10 ^ (n + 1)
  | 0 => by decide
  | n + 1 => by
    have ih := lt_ten_pow_succ n
    rw [Nat.pow_succ]
    omega

theorem decimal_nat_length_le (n : Nat) : (decimal (Int.ofNat n)).length ≤ n + 1 :=
  decimal_nat_length_le_pow (by omega) (lt_ten_pow_succ n)

theorem decimal_negSucc_eq (n : Nat) :
    decimal (Int.negSucc n) = 45 :: Binary64.digitBytes (n + 1) := by
  change Tmuxspec.Parse.bytes ("-" ++ (n + 1).repr) = _
  rw [Nat.repr_eq_ofList_toDigits]
  simp only [Tmuxspec.Parse.bytes, String.toUTF8_eq_toByteArray,
    String.toByteArray_append, ByteArray.toList_data_append, String.toByteArray_ofList,
    Binary64.digitBytes]
  have hdash : ("-".toByteArray).data.toList = [45] := by decide +kernel
  rw [hdash, List.cons_append, List.nil_append]
  congr 1
  apply Binary64.ascii_digit_encoding
  intro c hc
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc

theorem decimal_int_length_le_pow {k : Nat} {v : Int} (hk : 1 ≤ k) (hlt : v.natAbs < 10 ^ k) :
    (decimal v).length ≤ k + 1 := by
  cases v with
  | ofNat n =>
    have hlt' : n < 10 ^ k := by simpa using hlt
    have h := decimal_nat_length_le_pow hk hlt'
    omega
  | negSucc n =>
    have hlt' : n + 1 < 10 ^ k := by simpa [Int.natAbs_negSucc] using hlt
    rw [decimal_negSucc_eq]
    simp only [List.length_cons]
    have h := digitBytes_length_le_pow hk hlt'
    omega

theorem decimal_u32_length_le {n : Nat} (h : n < 4294967296) :
    (decimal (Int.ofNat n)).length ≤ 10 :=
  decimal_nat_length_le_pow (by decide) (Nat.lt_trans h (by decide))

theorem decimalPad_length (amount : Nat) (fill : UInt8) (v : Int) :
    (decimalPad amount fill v).length = max amount (decimal v).length := by
  unfold decimalPad
  simp only [List.length_append, List.length_replicate]
  omega

theorem cString_length_le (s : Bytes) : (cString s).length ≤ s.length := by
  unfold cString
  exact length_takeWhile_le _ _

theorem cString_no_zero (s : Bytes) : (cString s).contains 0 = false := by
  unfold cString
  induction s with
  | nil => rfl
  | cons b tl ih =>
    unfold List.takeWhile
    by_cases h0 : b = 0
    · subst h0; rfl
    · have hne : (b != 0) = true := by simp [h0]
      simp only [hne, List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨Ne.symm h0, ih⟩

theorem cString_of_no_zero {s : Bytes} (h : s.contains 0 = false) : cString s = s := by
  unfold cString
  induction s with
  | nil => rfl
  | cons b tl ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : (b != 0) = true := by simp [Ne.symm h.1]
    simp only [List.takeWhile, hne, ih h.2]

theorem unescape_length_le : ∀ (depth : Int) (s : Bytes), (unescape depth s).length ≤ s.length
  | _, [] => Nat.le_refl 0
  | _, [b] => by
    rw [unescape.eq_def]
    simp [unescape]
  | depth, b :: next :: rest => by
    by_cases h35 : b = 35
    · subst h35
      rw [unescape.eq_def]
      dsimp only
      by_cases hc : ((if next == 123 then depth + 1 else depth) == 0 && hashEscape next) = true
      · simp only [hc, ↓reduceIte, List.length_cons]
        have ih := unescape_length_le (if next == 123 then depth + 1 else depth) rest
        omega
      · have hcf : ((if next == 123 then depth + 1 else depth) == 0 && hashEscape next) = false := by
          cases h : ((if next == 123 then depth + 1 else depth) == 0 && hashEscape next) <;> simp_all
        simp only [hcf, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have ih := unescape_length_le (if next == 123 then depth + 1 else depth) (next :: rest)
        simp only [List.length_cons] at ih
        omega
    · have hstep : unescape depth (b :: next :: rest) =
          b :: unescape (if b == 125 then depth - 1 else depth) (next :: rest) := by
        rw [unescape.eq_def]
        simp [h35]
      rw [hstep]
      have ih := unescape_length_le (if b == 125 then depth - 1 else depth) (next :: rest)
      simp only [List.length_cons] at ih ⊢
      omega

theorem unescape_of_no_hash : ∀ (depth : Int) (s : Bytes), s.contains 35 = false → unescape depth s = s
  | _, [], _ => rfl
  | _, [b], _ => by
    rw [unescape.eq_def]
    simp [unescape]
  | depth, b :: next :: rest, h => by
    rw [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : b ≠ 35 := Ne.symm h.1
    have hstep : unescape depth (b :: next :: rest) =
        b :: unescape (if b == 125 then depth - 1 else depth) (next :: rest) := by
      rw [unescape.eq_def]
      simp [hne]
    rw [hstep, unescape_of_no_hash _ (next :: rest) h.2]

theorem basename_length_le (s : Bytes) : (basename s).length ≤ max 1 s.length := by
  unfold basename
  split
  · simp; omega
  · dsimp only
    split
    · simp; omega
    · simp only [List.length_reverse]
      have h1 := length_takeWhile_le (· != 47) (s.reverse.dropWhile (· == 47))
      have h2 := length_dropWhile_le (· == 47) s.reverse
      simp only [List.length_reverse] at h2
      omega

theorem dirname_length_le (s : Bytes) : (dirname s).length ≤ max 2 s.length := by
  unfold dirname
  dsimp only
  split
  · split
    · omega
    · split <;> simp <;> omega
  · split
    · rename_i heq
      have heq' : (s.reverse.dropWhile (· == 47)).dropWhile (· != 47) = [47, 47] := by
        simpa using heq
      rw [heq']
      simp; omega
    · split
      · simp; omega
      · simp only [List.length_reverse]
        have h1 := length_dropWhile_le (· == 47) ((s.reverse.dropWhile (· == 47)).dropWhile (· != 47))
        have h2 := length_dropWhile_le (· != 47) (s.reverse.dropWhile (· == 47))
        have h3 := length_dropWhile_le (· == 47) s.reverse
        simp only [List.length_reverse] at h3
        omega

theorem flatMap_length_le {α β : Type} (f : α → List β) (k : Nat)
    (hf : ∀ a, (f a).length ≤ k) : ∀ xs : List α, (xs.flatMap f).length ≤ k * xs.length
  | [] => by simp
  | x :: xs => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
    have hx := hf x
    have ih := flatMap_length_le f k hf xs
    omega

theorem quoteShell_length_le (s : Bytes) : (quoteShell s).length ≤ 2 * s.length := by
  unfold quoteShell
  exact flatMap_length_le _ 2 (fun b => by split <;> simp) s

theorem quoteSingle_length_le (s : Bytes) : (quoteSingle s).length ≤ 4 * s.length + 2 := by
  unfold quoteSingle
  simp only [List.length_append, List.length_cons, List.length_nil]
  have h := flatMap_length_le (fun byte : UInt8 => if byte == 39 then [39, 92, 39, 39] else [byte]) 4
    (fun b => by split <;> simp) s
  omega

theorem quoteStyle_length_le (s : Bytes) : (quoteStyle s).length ≤ 2 * s.length := by
  unfold quoteStyle
  exact flatMap_length_le _ 2 (fun b => by split <;> simp) s

theorem visByte_length_le (q : Tmuxspec.Parse.Quote) (b : UInt8) (next : Option UInt8) :
    (Tmuxspec.Parse.visByte q b next).length ≤ 4 := by
  unfold Tmuxspec.Parse.visByte
  split
  · simp
  · split
    · split <;> simp
    · by_cases hsp : (b.toNat == 7 || b.toNat == 8 || b.toNat == 9 || b.toNat == 10 ||
          b.toNat == 11 || b.toNat == 12 || b.toNat == 13) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at hsp
        rcases hsp with ((((((h | h) | h) | h) | h) | h) | h) <;> rw [h] <;> decide +kernel
      · have hspf : (b.toNat == 7 || b.toNat == 8 || b.toNat == 9 || b.toNat == 10 ||
            b.toNat == 11 || b.toNat == 12 || b.toNat == 13) = false := by
          cases hc : (b.toNat == 7 || b.toNat == 8 || b.toNat == 9 || b.toNat == 10 ||
            b.toNat == 11 || b.toNat == 12 || b.toNat == 13) <;> simp_all
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hspf
        simp [hspf]

theorem vis_length_le (q : Tmuxspec.Parse.Quote) : ∀ s : Bytes, (Tmuxspec.Parse.vis q s).length ≤ 4 * s.length
  | [] => by simp [Tmuxspec.Parse.vis]
  | [a] => by
    simp only [Tmuxspec.Parse.vis, List.length_cons, List.length_nil]
    have h := visByte_length_le q a none
    omega
  | a :: b :: [] => by
    unfold Tmuxspec.Parse.vis
    dsimp only
    split
    · simp only [List.length_cons, Tmuxspec.Parse.vis, List.length_nil]; omega
    · simp only [List.length_append, List.length_cons, List.length_nil, List.head?_cons]
      have h1 := visByte_length_le q a (some b)
      have h2 := vis_length_le q [b]
      simp only [List.length_cons, List.length_nil] at h2
      omega
  | a :: b :: c :: [] => by
    unfold Tmuxspec.Parse.vis
    dsimp only
    split
    · have ih := vis_length_le q [c]
      simp only [List.length_cons, List.length_nil] at ih ⊢
      omega
    · split
      · simp only [List.length_cons, Tmuxspec.Parse.vis, List.length_nil]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil, List.head?_cons]
        have h1 := visByte_length_le q a (some b)
        have h2 := vis_length_le q [b, c]
        simp only [List.length_cons, List.length_nil] at h2
        omega
  | a :: b :: c :: d :: tl => by
    unfold Tmuxspec.Parse.vis
    dsimp only
    split
    · have ih := vis_length_le q (c :: d :: tl)
      simp only [List.length_cons] at ih ⊢
      omega
    · split
      · have ih := vis_length_le q (d :: tl)
        simp only [List.length_cons] at ih ⊢
        omega
      · split
        · have ih := vis_length_le q tl
          simp only [List.length_cons] at ih ⊢
          omega
        · simp only [List.length_append, List.length_cons, List.head?_cons]
          have h1 := visByte_length_le q a (some b)
          have h2 := vis_length_le q (b :: c :: d :: tl)
          simp only [List.length_cons] at h2
          omega

theorem parse_escape_length_le (s : Bytes) : (Tmuxspec.Parse.escape s).length ≤ 4 * s.length + 3 := by
  unfold Tmuxspec.Parse.escape
  cases s with
  | nil => decide +kernel
  | cons first rest =>
    dsimp only
    split
    · simp
    · have hv := vis_length_le (Tmuxspec.Parse.quoteStyle (first :: rest)) (first :: rest)
      simp only [List.length_cons] at hv ⊢
      cases hq : Tmuxspec.Parse.quoteStyle (first :: rest) with
      | bare =>
        rw [hq] at hv
        dsimp only
        split
        · simp only [List.length_cons]; omega
        · omega
      | single =>
        rw [hq] at hv
        simp only [List.length_cons, List.length_append, List.length_nil]
        omega
      | double =>
        rw [hq] at hv
        dsimp only
        by_cases htl : ((Tmuxspec.Parse.vis .double (first :: rest)).head? == some (Tmuxspec.Parse.Args.ascii '~')) = true
        · simp only [htl, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]
          omega
        · have htlf : ((Tmuxspec.Parse.vis .double (first :: rest)).head? == some (Tmuxspec.Parse.Args.ascii '~')) = false := by
            cases h : ((Tmuxspec.Parse.vis .double (first :: rest)).head? == some (Tmuxspec.Parse.Args.ascii '~')) <;> simp_all
          simp only [htlf, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_append, List.length_nil]
          omega

theorem repeatText_length_le (piece count : Bytes) : (repeatText piece count).length ≤ 65536 := by
  unfold repeatText
  cases number count 1 10000 with
  | none => simp
  | some n =>
    dsimp only
    split
    · simp
    · rename_i hle
      rw [flatten_replicate_length]
      omega

theorem splitOn_elem_length_le {α : Type} [BEq α] (sep : α) :
    ∀ (xs : List α) (part : List α), part ∈ xs.splitOn sep → part.length ≤ xs.length := by
  intro xs part hmem
  have hgo : ∀ (p : α → Bool) (ys acc : List α),
      ((List.splitOnPPrepend p ys acc).map List.length).sum ≤ ys.length + acc.length := by
    intro p ys
    induction ys with
    | nil =>
      intro acc
      simp [List.splitOnPPrepend]
    | cons y yt ih =>
      intro acc
      unfold List.splitOnPPrepend
      split
      · have h := ih []
        simp only [List.map_cons, List.sum_cons, List.length_reverse, List.length_nil,
          List.length_cons] at h ⊢
        omega
      · have h := ih (y :: acc)
        simp only [List.length_cons] at h ⊢
        omega
  have hsum : ((xs.splitOn sep).map List.length).sum ≤ xs.length := by
    unfold List.splitOn List.splitOnP
    cases xs with
    | nil => simp
    | cons x xt =>
      have h := hgo (· == sep) (x :: xt) []
      simp only [List.length_nil] at h
      omega
  have hle : part.length ≤ ((xs.splitOn sep).map List.length).sum := by
    have hmem' : part.length ∈ (xs.splitOn sep).map List.length := List.mem_map_of_mem hmem
    have hsub : ∀ (ns : List Nat) (a : Nat), a ∈ ns → a ≤ ns.sum := by
      intro ns a ha
      induction ns with
      | nil => cases ha
      | cons m ms ih =>
        simp only [List.mem_cons] at ha
        simp only [List.sum_cons]
        rcases ha with rfl | ht
        · omega
        · have := ih ht; omega
    exact hsub _ _ hmem'
  exact Nat.le_trans hle hsum

theorem cycle_length_le (sources : Given σ) (flags : Flags) (step : Nat) (body : Bytes) :
    (cycle sources flags step body).length ≤ body.length := by
  unfold cycle
  split
  · simp
  · dsimp only
    cases hget : (body.splitOn 44)[((sources.originMs % 18446744073709551616) / (step * 100) % (body.splitOn 44).length)]? with
    | none => simp
    | some part =>
      simp only [Option.getD_some]
      have hmem : part ∈ body.splitOn 44 := by
        have := List.getElem?_eq_some_iff.mp hget
        obtain ⟨hlt, heq⟩ := this
        rw [← heq]
        exact List.getElem_mem hlt
      exact splitOn_elem_length_le 44 body part hmem

theorem themeColourToString_length_le :
    ∀ i < 256, (Tmuxspec.Options.colourToString (Tmuxspec.Options.Colour.themeFlag + Int.ofNat i)).length ≤ 14 := by
  have hall : (List.range 256).all (fun i =>
      (Tmuxspec.Options.colourToString (Tmuxspec.Options.Colour.themeFlag + Int.ofNat i)).length ≤ 14) = true := by
    decide +kernel
  intro i hi
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

theorem rgbColourToString_length_le (v : Int)
    (hrgb : Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.rgbFlag = true) :
    (Tmuxspec.Options.colourToString v).length ≤ 14 := by
  by_cases hm1 : v = -1
  · subst hm1; decide +kernel
  · have hm1f : (v == -1) = false := beq_false_of_ne hm1
    by_cases hth : Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.themeFlag = true
    · have hmod_ge : 0 ≤ v % 256 := Int.emod_nonneg v (by decide)
      have hmod_lt : v % 256 < 256 := Int.emod_lt_of_pos v (by decide)
      have hi_lt : (v % 256).toNat < 256 := by omega
      have hsame : Tmuxspec.Options.colourToString v =
          Tmuxspec.Options.colourToString (Tmuxspec.Options.Colour.themeFlag + Int.ofNat (v % 256).toNat) := by
        have hne' : (Tmuxspec.Options.Colour.themeFlag + Int.ofNat (v % 256).toNat == -1) = false := by
          unfold Tmuxspec.Options.Colour.themeFlag; simp; omega
        have hth' : Tmuxspec.Options.Colour.hasFlag (Tmuxspec.Options.Colour.themeFlag + Int.ofNat (v % 256).toNat)
            Tmuxspec.Options.Colour.themeFlag = true := by
          unfold Tmuxspec.Options.Colour.hasFlag Tmuxspec.Options.Colour.themeFlag
          simp only [decide_eq_true_eq]
          have hlo : (0 : Int) ≤ Int.ofNat (v % 256).toNat := Int.natCast_nonneg _
          have hhi : Int.ofNat (v % 256).toNat < 256 := Int.ofNat_lt.mpr hi_lt
          omega
        have hmod' : ((Tmuxspec.Options.Colour.themeFlag + Int.ofNat (v % 256).toNat) % 256).toNat = (v % 256).toNat := by
          unfold Tmuxspec.Options.Colour.themeFlag
          have hlo : (0 : Int) ≤ Int.ofNat (v % 256).toNat := Int.natCast_nonneg _
          have hhi : Int.ofNat (v % 256).toNat < 256 := Int.ofNat_lt.mpr hi_lt
          have hrem : (67108864 + Int.ofNat (v % 256).toNat) % 256 = Int.ofNat (v % 256).toNat := by omega
          rw [hrem]
          rfl
        unfold Tmuxspec.Options.colourToString
        simp only [hm1f, hne', Bool.false_eq_true, ↓reduceIte, hth, hth', hmod']
      rw [hsame]
      exact themeColourToString_length_le _ hi_lt
    · have hthf : Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.themeFlag = false := by
        cases h : Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.themeFlag <;> simp_all
      unfold Tmuxspec.Options.colourToString
      simp only [hm1f, hthf, Bool.false_eq_true, ↓reduceIte, hrgb, List.length_cons, List.length_map]
      simp [Tmuxspec.Options.Colour.rgbDigits]

theorem paletteRgb_lt (i : Nat) (hi : i < 256) : paletteRgb i < 0x1000000 := by
  have hall : (List.range 256).all (fun n => paletteRgb n < 0x1000000) = true := by
    decide +kernel
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi))

theorem forceRgb_length_le (c : Int) : (forceRgb c).length ≤ 14 := by
  unfold forceRgb
  by_cases h1 : Tmuxspec.Options.Colour.hasFlag c Tmuxspec.Options.Colour.rgbFlag = true
  · simp only [h1, ↓reduceIte, Option.map_some, Option.getD_some, List.length_tail]
    have := rgbColourToString_length_le c h1
    omega
  · have h1f : Tmuxspec.Options.Colour.hasFlag c Tmuxspec.Options.Colour.rgbFlag = false := by
      cases h : Tmuxspec.Options.Colour.hasFlag c Tmuxspec.Options.Colour.rgbFlag <;> simp_all
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    have hmk : ∀ i < 256, (Tmuxspec.Options.colourToString
        (Tmuxspec.Options.Colour.rgbFlag + Int.ofNat (paletteRgb i))).tail.length ≤ 14 := by
      intro i hi
      have hplt := paletteRgb_lt i hi
      have hrf : Tmuxspec.Options.Colour.hasFlag
          (Tmuxspec.Options.Colour.rgbFlag + Int.ofNat (paletteRgb i))
          Tmuxspec.Options.Colour.rgbFlag = true := by
        unfold Tmuxspec.Options.Colour.hasFlag Tmuxspec.Options.Colour.rgbFlag
        simp only [decide_eq_true_eq]
        have hlo : (0 : Int) ≤ Int.ofNat (paletteRgb i) := Int.natCast_nonneg _
        have hhi : Int.ofNat (paletteRgb i) < 0x1000000 := Int.ofNat_lt.mpr hplt
        omega
      have := rgbColourToString_length_le _ hrf
      simp only [List.length_tail]; omega
    split
    · simp only [Option.map_some, Option.getD_some]
      exact hmk _ (by omega)
    · split
      · rename_i hr
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        simp only [Option.map_some, Option.getD_some]
        exact hmk _ (by omega)
      · split
        · rename_i hr
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          simp only [Option.map_some, Option.getD_some]
          exact hmk _ (by omega)
        · simp

theorem intercalate_length_le (sep : Bytes) (k : Nat) :
    ∀ xs : List Bytes, (∀ x ∈ xs, x.length ≤ k) →
      (List.intercalate sep xs).length ≤ xs.length * (k + sep.length)
  | [], _ => by simp [List.intercalate]
  | [x], hx => by
    simp only [List.intercalate, List.intersperse, List.flatten_singleton, List.length_cons,
      List.length_nil]
    have h1 := hx x (by simp)
    omega
  | x :: y :: rest, hx => by
    have hstep : List.intercalate sep (x :: y :: rest) = x ++ sep ++ List.intercalate sep (y :: rest) := by
      simp [List.intercalate, List.intersperse, List.append_assoc]
    rw [hstep]
    have h1 := hx x (by simp)
    have ih := intercalate_length_le sep k (y :: rest) (fun a ha => hx a (by simp [ha]))
    simp only [List.length_append, List.length_cons] at ih ⊢
    rw [Nat.add_mul, Nat.one_mul]
    omega

theorem toSgr_length_le (theme : Nat → Option Int) (bg : Bool) (input : Bytes) :
    (toSgr theme bg input).length ≤ 32 := by
  unfold toSgr
  dsimp only [Id.run, Pure.pure]
  split
  · decide
  · cases hcf : Tmuxspec.Options.colourFromString Tmuxspec.Options.colourNames input with
    | none => simp
    | some val =>
      let v : Int := if Tmuxspec.Options.Colour.hasFlag val Tmuxspec.Options.Colour.themeFlag then
          (theme (val % 256).toNat).getD (#[0, 7, 7, 0, 2, 3, 1, 4, 6, 5][(val % 256).toNat]?.getD 8)
        else val
      let off : Int := if bg then 40 else 30
      have hoff : off = 40 ∨ off = 30 := by dsimp only [off]; cases bg <;> simp
      let ps : List Int := if v == 8 || v == 9 then [off + 9]
        else if Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.rgbFlag then
          [off + 8, 2, v / 65536 % 256, v / 256 % 256, v % 256]
        else if Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.indexedFlag then [off + 8, 5, v % 256]
        else if 0 ≤ v && v ≤ 7 then [off + v]
        else if 90 ≤ v && v ≤ 97 then [off + v - 30]
        else []
      have hparams : ∀ p ∈ ps, (decimal p).length ≤ 4 := by
        intro p hp
        dsimp only [ps] at hp
        split at hp
        · simp at hp; subst hp
          exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
        · split at hp
          · simp at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl
            · exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
            · exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
            · exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
            · exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
            · exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
          · split at hp
            · simp at hp
              rcases hp with rfl | rfl | rfl
              · exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
              · exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
              · exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
            · split at hp
              · rename_i hrange
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
                simp at hp; subst hp
                exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
              · split at hp
                · rename_i hrange
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
                  simp at hp; subst hp
                  exact decimal_int_length_le_pow (by decide : 1 ≤ 3) (by omega)
                · cases hp
      have hplen : ps.length ≤ 5 := by
        dsimp only [ps]
        split
        · simp
        · split
          · simp
          · split
            · simp
            · split
              · simp
              · split <;> simp
      change (if ps.isEmpty then [] else [27, 91] ++ List.intercalate [59] (ps.map decimal) ++ [109]).length ≤ 32
      split
      · simp
      · simp only [List.length_append, List.length_cons, List.length_nil]
        have hi := intercalate_length_le [59] 4 (ps.map decimal) (fun x hx => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          exact hparams p hp)
        simp only [List.length_map, List.length_cons, List.length_nil] at hi
        omega

def ValidWidths (widths : Widths) : Prop :=
  ∀ cp, ∃ w, widths cp = some w ∧ w ≤ 2

theorem pointWidth_total_le {widths : Widths} (hw : ValidWidths widths) (cp : Nat) :
    ∃ w, pointWidth widths cp = .ok w ∧ w ≤ 2 := by
  unfold pointWidth
  split
  · exact ⟨1, rfl, by omega⟩
  · split
    · exact ⟨0, rfl, by omega⟩
    · split
      · exact ⟨1, rfl, by omega⟩
      · split
        · exact ⟨2, rfl, by omega⟩
        · obtain ⟨w, hsome, hle⟩ := hw cp
          exact ⟨w, by simp [hsome], hle⟩

theorem unitWidth_total_le {widths : Widths} (hw : ValidWidths widths) (u : Utf8Unit) :
    ∃ w, unitWidth widths u = .ok w ∧ w ≤ 2 := by
  cases u with
  | mk raw pt =>
    unfold unitWidth
    cases pt with
    | none => exact ⟨0, rfl, by omega⟩
    | some cp =>
      dsimp only
      split
      · exact ⟨if 32 ≤ cp && cp < 127 then 1 else 0, rfl, by split <;> omega⟩
      · exact pointWidth_total_le hw cp

theorem unitsWidth_total {widths : Widths} (hw : ValidWidths widths) :
    ∀ units : List Utf8Unit, ∃ w, unitsWidth widths units = .ok w
  | [] => ⟨0, rfl⟩
  | u :: us => by
    obtain ⟨w1, hw1, _⟩ := unitWidth_total_le hw u
    obtain ⟨w2, hw2⟩ := unitsWidth_total hw us
    unfold unitsWidth at hw2 ⊢
    cases hm : us.mapM (unitWidth widths) with
    | error e => simp [hm, Except.map] at hw2
    | ok ws =>
      simp only [hm, Except.map] at hw2
      refine ⟨w1 + ws.sum, ?_⟩
      simp [hw1, hm, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]

theorem cstrWidth_total {widths : Widths} (hw : ValidWidths widths) (s : Bytes) :
    ∃ w, cstrWidth widths s = .ok w ∧ w < 4294967296 := by
  obtain ⟨w, h⟩ := unitsWidth_total hw (decode s)
  exact ⟨w % 4294967296, by simp [cstrWidth, h, Except.map], Nat.mod_lt _ (by decide)⟩

theorem drawPiece_cells_le (first : UInt8) (tail : Bytes) :
    let p := drawPiece first tail
    (p.stop = true → p.cells ≤ tail.length + 1) ∧
    (p.stop = false → p.cells ≤ p.extra + 1) := by
  unfold drawPiece
  by_cases h35 : first = 35
  · subst h35
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hcnt : (tail.takeWhile (· == 35)).length + 1 ≤ tail.length + 1 := by
      have := length_takeWhile_le (· == 35) tail
      omega
    cases hd : tail.drop ((tail.takeWhile (· == 35)).length + 1 - 1) with
    | nil =>
      dsimp only
      constructor
      · intro h; cases h
      · intro _; omega
    | cons b st =>
      by_cases h91 : b = 91
      · subst h91
        by_cases hev : (((tail.takeWhile (· == 35)).length + 1) % 2 == 0) = true
        · simp only [hev, ↓reduceIte]
          constructor
          · intro h; cases h
          · intro _; omega
        · have hevf : (((tail.takeWhile (· == 35)).length + 1) % 2 == 0) = false := by
            cases h : (((tail.takeWhile (· == 35)).length + 1) % 2 == 0) <;> simp_all
          simp only [hevf, Bool.false_eq_true, ↓reduceIte]
          cases seek [93] 0 st with
          | none =>
            dsimp only
            constructor
            · intro _; omega
            · intro h; cases h
          | some pos =>
            dsimp only
            constructor
            · intro h; cases h
            · intro _; omega
      · have hne_cons : ∀ style, b :: st ≠ 91 :: style := fun _ h => h91 (List.cons.inj h).1
        split
        · rename_i style heq; exact absurd heq (hne_cons style)
        · dsimp only
          constructor
          · intro h; cases h
          · intro _; omega
  · have hne : (first != 35) = true := by simp [h35]
    simp only [hne, ↓reduceIte]
    constructor
    · intro h; cases h
    · intro _; split <;> omega

theorem drawPiece_render_length_le (first : UInt8) (tail : Bytes) (keep : Nat)
    (hkeep : keep ≤ (drawPiece first tail).cells) :
    let p := drawPiece first tail
    (p.stop = true → (p.render first keep).length ≤ 2 * (tail.length + 1)) ∧
    (p.stop = false → (p.render first keep).length ≤ 2 * (p.extra + 1)) := by
  unfold drawPiece at hkeep ⊢
  by_cases h35 : first = 35
  · subst h35
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hkeep ⊢
    have hcnt : (tail.takeWhile (· == 35)).length + 1 ≤ tail.length + 1 := by
      have := length_takeWhile_le (· == 35) tail
      omega
    cases hd : tail.drop ((tail.takeWhile (· == 35)).length + 1 - 1) with
    | nil =>
      simp only [hd] at hkeep ⊢
      dsimp only [DrawPiece.render] at hkeep ⊢
      constructor
      · intro h; cases h
      · intro _
        simp only [List.length_append, Option.map_none, Option.getD_none, List.length_nil]
        split
        · simp
        · split
          · simp only [List.length_cons, List.length_nil]; omega
          · simp only [List.length_replicate]
            split <;> omega
    | cons b st =>
      simp only [hd] at hkeep ⊢
      by_cases h91 : b = 91
      · subst h91
        by_cases hev : (((tail.takeWhile (· == 35)).length + 1) % 2 == 0) = true
        · simp only [hev, ↓reduceIte] at hkeep ⊢
          dsimp only [DrawPiece.render] at hkeep ⊢
          constructor
          · intro h; cases h
          · intro _
            simp only [List.length_append, Option.map_none, Option.getD_none, List.length_nil]
            split
            · simp
            · split
              · simp only [List.length_cons, List.length_nil]; omega
              · simp only [List.length_replicate]
                split <;> omega
        · have hevf : (((tail.takeWhile (· == 35)).length + 1) % 2 == 0) = false := by
            cases h : (((tail.takeWhile (· == 35)).length + 1) % 2 == 0) <;> simp_all
          simp only [hevf, Bool.false_eq_true, ↓reduceIte] at hkeep ⊢
          cases hsk : seek [93] 0 st with
          | none =>
            simp only [hsk] at hkeep ⊢
            dsimp only [DrawPiece.render] at hkeep ⊢
            constructor
            · intro _
              simp only [List.length_append, Option.map_none, Option.getD_none, List.length_nil]
              split
              · simp
              · split
                · simp only [List.length_cons, List.length_nil]; omega
                · simp only [List.length_replicate]
                  split <;> omega
            · intro h; cases h
          | some pos =>
            simp only [hsk] at hkeep ⊢
            dsimp only [DrawPiece.render] at hkeep ⊢
            constructor
            · intro h; cases h
            · intro _
              simp only [List.length_append, Option.map_some, Option.getD_some,
                List.length_cons, List.length_nil]
              have htake : (st.take pos).length ≤ pos := by simp only [List.length_take]; exact Nat.min_le_left _ _
              split
              · simp only [List.length_nil]; omega
              · split
                · simp only [List.length_cons, List.length_nil]; omega
                · simp only [List.length_replicate]
                  split <;> omega
      · have hne_cons : ∀ style, b :: st ≠ 91 :: style := fun _ h => h91 (List.cons.inj h).1
        have hkeep' : keep ≤ ((tail.takeWhile (· == 35)).length + 1 + 1) / 2 := by
          split at hkeep
          · rename_i style heq; exact absurd heq (hne_cons style)
          · exact hkeep
        split
        · rename_i style heq; exact absurd heq (hne_cons style)
        · simp only [DrawPiece.render]
          constructor
          · intro h; cases h
          · intro _
            simp only [List.length_append, Option.map_none, Option.getD_none, List.length_nil,
              Nat.add_zero]
            split
            · simp
            · split
              · simp; omega
              · simp only [List.length_replicate]
                split <;> omega
  · have hne : (first != 35) = true := by simp [h35]
    simp only [hne, ↓reduceIte] at hkeep ⊢
    dsimp only [DrawPiece.render] at hkeep ⊢
    constructor
    · intro h; cases h
    · intro _
      simp only [List.length_append, Option.map_none, Option.getD_none, List.length_nil]
      split
      · simp
      · simp

theorem utf8First_raw_length_le (first : UInt8) (tail : Bytes) :
    (utf8First first tail).1.raw.length ≤ (utf8First first tail).2 + 1 := by
  unfold utf8First
  split
  · simp
  · cases utf8Point first tail with
    | none => simp
    | some _ =>
      simp only [List.length_cons, List.length_take]
      omega

theorem seek_lt_length (ends : Bytes) :
    ∀ (d : Int) (xs : Bytes) (p : Nat), seek ends d xs = some p → p < xs.length
  | _, [], _, h => by cases h
  | d, [x], p, h => by
    have hstep : seek ends d [x] =
        if (if x == 125 then d - 1 else d) == 0 && ends.contains x then some 0 else none := by
      rw [seek.eq_def]
      simp [seek]
    rw [hstep] at h
    by_cases hhit : ((if x == 125 then d - 1 else d) == 0 && ends.contains x) = true
    · simp only [hhit, ↓reduceIte, Option.some.injEq] at h
      subst h; simp
    · have hhitf : ((if x == 125 then d - 1 else d) == 0 && ends.contains x) = false := by
        cases hc : ((if x == 125 then d - 1 else d) == 0 && ends.contains x) <;> simp_all
      simp only [hhitf, Bool.false_eq_true, ↓reduceIte] at h
      cases h
  | d, x :: y :: rest, p, h => by
    by_cases h35 : x = 35
    · subst h35
      rw [seek.eq_def] at h
      dsimp only at h
      by_cases hesc : hashEscape y = true
      · simp only [hesc, ↓reduceIte] at h
        cases h2 : seek ends (if y == 123 then d + 1 else d) rest with
        | none => simp only [h2, Option.map_none] at h; cases h
        | some q =>
          simp only [h2, Option.map_some, Option.some.injEq] at h
          subst h
          have hq := seek_lt_length ends _ rest q h2
          simp only [List.length_cons]; omega
      · have hescf : hashEscape y = false := by cases hc : hashEscape y <;> simp_all
        simp only [hescf, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hhit : (d == 0 && ends.contains 35) = true
        · simp only [hhit, ↓reduceIte, Option.some.injEq] at h
          subst h; simp
        · have hhitf : (d == 0 && ends.contains 35) = false := by cases hc : (d == 0 && ends.contains 35) <;> simp_all
          simp only [hhitf, Bool.false_eq_true, ↓reduceIte] at h
          cases h2 : seek ends d (y :: rest) with
          | none => simp only [h2, Option.map_none] at h; cases h
          | some q =>
            simp only [h2, Option.map_some, Option.some.injEq] at h
            subst h
            have hq := seek_lt_length ends d (y :: rest) q h2
            simp only [List.length_cons] at hq ⊢; omega
    · have hstep : seek ends d (x :: y :: rest) =
          if (if x == 125 then d - 1 else d) == 0 && ends.contains x then some 0
          else (seek ends (if x == 125 then d - 1 else d) (y :: rest)).map (· + 1) := by
        rw [seek.eq_def]
        simp [h35]
      rw [hstep] at h
      by_cases hhit : ((if x == 125 then d - 1 else d) == 0 && ends.contains x) = true
      · simp only [hhit, ↓reduceIte, Option.some.injEq] at h
        subst h; simp
      · have hhitf : ((if x == 125 then d - 1 else d) == 0 && ends.contains x) = false := by
          cases hc : ((if x == 125 then d - 1 else d) == 0 && ends.contains x) <;> simp_all
        simp only [hhitf, Bool.false_eq_true, ↓reduceIte] at h
        cases h2 : seek ends (if x == 125 then d - 1 else d) (y :: rest) with
        | none => simp only [h2, Option.map_none] at h; cases h
        | some q =>
          simp only [h2, Option.map_some, Option.some.injEq] at h
          subst h
          have hq := seek_lt_length ends _ (y :: rest) q h2
          simp only [List.length_cons] at hq ⊢; omega

theorem drawPiece_extra_le (first : UInt8) (tail : Bytes)
    (hst : (drawPiece first tail).stop = false) :
    (drawPiece first tail).extra ≤ tail.length := by
  unfold drawPiece at hst ⊢
  by_cases h35 : first = 35
  · subst h35
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    have hcnt : (tail.takeWhile (· == 35)).length ≤ tail.length :=
      length_takeWhile_le (· == 35) tail
    cases hd : tail.drop ((tail.takeWhile (· == 35)).length + 1 - 1) with
    | nil => dsimp only; omega
    | cons b st =>
      simp only [hd] at hst ⊢
      by_cases h91 : b = 91
      · subst h91
        by_cases hev : (((tail.takeWhile (· == 35)).length + 1) % 2 == 0) = true
        · simp only [hev, ↓reduceIte]; omega
        · have hevf : (((tail.takeWhile (· == 35)).length + 1) % 2 == 0) = false := by
            cases h : (((tail.takeWhile (· == 35)).length + 1) % 2 == 0) <;> simp_all
          simp only [hevf, Bool.false_eq_true, ↓reduceIte] at hst ⊢
          cases hsk : seek [93] 0 st with
          | none => simp [hsk] at hst
          | some pos =>
            have hp_lt := seek_lt_length [93] 0 st pos hsk
            have hdrop_len : (tail.drop ((tail.takeWhile (· == 35)).length)).length = st.length + 1 := by
              have : (tail.drop ((tail.takeWhile (· == 35)).length + 1 - 1)).length = (91 :: st).length :=
                congrArg List.length hd
              simpa using this
            simp only [List.length_drop] at hdrop_len
            dsimp only
            omega
      · simp [h91]; omega
  · have hne : (first != 35) = true := by simp [h35]
    simp only [hne, ↓reduceIte]
    exact Nat.zero_le _

theorem displayWidth_total_le {widths : Widths} (hw : ValidWidths widths) :
    ∀ (input : Bytes) (init : Nat),
      ∃ w, displayWidth input init widths = .ok w ∧
        w ≤ init + 2 * input.length ∧ w < max (init + 1) 4294967296
  | [], init => ⟨init, by rw [displayWidth.eq_def], by omega, by omega⟩
  | first :: tail, init => by
    rw [displayWidth.eq_def]
    by_cases hhi : first ≥ 128
    · simp only [hhi, ↓reduceIte]
      cases hu : utf8Point first tail with
      | none =>
        obtain ⟨w, hrec, hlen, hlt⟩ :=
          displayWidth_total_le hw (tail.drop (utf8Size first - 1)) ((init + 0) % 4294967296)
        refine ⟨w, by simp only [Bind.bind, Except.bind]; exact hrec, ?_, ?_⟩
        · have hmod : (init + 0) % 4294967296 ≤ init := by simpa using Nat.mod_le init 4294967296
          simp only [List.length_drop, List.length_cons] at hlen ⊢
          omega
        · have hmod : (init + 0) % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
          omega
      | some p =>
        obtain ⟨c, hc, hcle⟩ := pointWidth_total_le hw p
        obtain ⟨w, hrec, hlen, hlt⟩ :=
          displayWidth_total_le hw (tail.drop (utf8Size first - 1)) ((init + c) % 4294967296)
        refine ⟨w, by simp only [hc, Bind.bind, Except.bind]; exact hrec, ?_, ?_⟩
        · have hmod : (init + c) % 4294967296 ≤ init + c := Nat.mod_le _ _
          simp only [List.length_drop, List.length_cons] at hlen ⊢
          omega
        · have hmod : (init + c) % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
          omega
    · simp only [hhi, ↓reduceIte]
      have hpc := drawPiece_cells_le first tail
      cases hst : (drawPiece first tail).stop with
      | true =>
        simp only [↓reduceIte]
        exact ⟨0, rfl, Nat.zero_le _, by omega⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcle := hpc.2 hst
        have hdrop := drawPiece_extra_le first tail hst
        obtain ⟨w, hrec, hlen, hlt⟩ :=
          displayWidth_total_le hw (tail.drop (drawPiece first tail).extra)
            ((init + (drawPiece first tail).cells) % 4294967296)
        refine ⟨w, hrec, ?_, ?_⟩
        · have hmod : (init + (drawPiece first tail).cells) % 4294967296 ≤
              init + (drawPiece first tail).cells := Nat.mod_le _ _
          simp only [List.length_drop, List.length_cons] at hlen ⊢
          omega
        · have hmod : (init + (drawPiece first tail).cells) % 4294967296 < 4294967296 :=
            Nat.mod_lt _ (by decide)
          omega
termination_by input _ => input.length
decreasing_by all_goals simp <;> omega

theorem trimPrefix_total_bound {widths : Widths} (hw : ValidWidths widths) :
    ∀ (rem : Nat) (input : Bytes),
      ∃ out, trimPrefix rem input widths = .ok out ∧ out.length ≤ 2 * input.length
  | 0, _ => ⟨[], by rw [trimPrefix.eq_def], Nat.zero_le _⟩
  | _ + 1, [] => ⟨[], by rw [trimPrefix.eq_def], Nat.zero_le _⟩
  | rem + 1, first :: tail => by
    rw [trimPrefix.eq_def]
    by_cases hhi : first ≥ 128
    · simp only [hhi, ↓reduceIte]
      obtain ⟨cells, hcw, _⟩ := unitWidth_total_le hw (utf8First first tail).1
      obtain ⟨rest, hrec, hlen⟩ := trimPrefix_total_bound hw (rem + 1 - cells) (tail.drop (utf8First first tail).2)
      refine ⟨_, by simp only [hcw, hrec, Bind.bind, Except.bind, Pure.pure, Except.pure]; rfl, ?_⟩
      have hraw := utf8First_raw_length_le first tail
      have hraw_tail : (utf8First first tail).1.raw.length ≤ tail.length + 1 := by
        unfold utf8First
        split
        · simp
        · cases utf8Point first tail with
          | none => simp
          | some _ =>
            simp only [List.length_cons, List.length_take]
            omega
      simp only [List.length_append, List.length_drop, List.length_cons] at hlen ⊢
      split
      · omega
      · simp only [List.length_nil]; omega
    · simp only [hhi, ↓reduceIte]
      have hren := drawPiece_render_length_le first tail (min (rem + 1) (drawPiece first tail).cells)
        (Nat.min_le_right _ _)
      cases hst : (drawPiece first tail).stop with
      | true =>
        simp only [↓reduceIte, Pure.pure, Except.pure]
        refine ⟨_, rfl, ?_⟩
        simp only [List.length_cons]
        exact hren.1 hst
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rest, hrec, hlen⟩ := trimPrefix_total_bound hw
          (rem + 1 - (drawPiece first tail).cells) (tail.drop (drawPiece first tail).extra)
        refine ⟨_, by simp only [hrec, Bind.bind, Except.bind, Pure.pure, Except.pure]; rfl, ?_⟩
        have h1 := hren.2 hst
        have hdrop := drawPiece_extra_le first tail hst
        simp only [List.length_append, List.length_drop, List.length_cons] at hlen ⊢
        omega
termination_by _ input => input.length
decreasing_by all_goals simp <;> omega

theorem trimSuffix_total_bound {widths : Widths} (hw : ValidWidths widths) :
    ∀ (skip : Nat) (input : Bytes),
      ∃ out, trimSuffix skip input widths = .ok out ∧ out.length ≤ 2 * input.length
  | _, [] => ⟨[], by rw [trimSuffix.eq_def], Nat.zero_le _⟩
  | skip, first :: tail => by
    rw [trimSuffix.eq_def]
    by_cases hhi : first ≥ 128
    · simp only [hhi, ↓reduceIte]
      obtain ⟨cells, hcw, _⟩ := unitWidth_total_le hw (utf8First first tail).1
      obtain ⟨rest, hrec, hlen⟩ := trimSuffix_total_bound hw (skip - cells) (tail.drop (utf8First first tail).2)
      refine ⟨_, by simp only [hcw, hrec, Bind.bind, Except.bind, Pure.pure, Except.pure]; rfl, ?_⟩
      have hraw := utf8First_raw_length_le first tail
      have hraw_tail : (utf8First first tail).1.raw.length ≤ tail.length + 1 := by
        unfold utf8First
        split
        · simp
        · cases utf8Point first tail with
          | none => simp
          | some _ => simp only [List.length_cons, List.length_take]; omega
      simp only [List.length_append, List.length_drop, List.length_cons] at hlen ⊢
      split
      · omega
      · simp only [List.length_nil]; omega
    · simp only [hhi, ↓reduceIte]
      have hren := drawPiece_render_length_le first tail ((drawPiece first tail).cells - skip)
        (Nat.sub_le _ _)
      cases hst : (drawPiece first tail).stop with
      | true =>
        simp only [↓reduceIte, Pure.pure, Except.pure]
        refine ⟨_, rfl, ?_⟩
        simp only [List.length_cons]
        exact hren.1 hst
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rest, hrec, hlen⟩ := trimSuffix_total_bound hw
          (skip - (drawPiece first tail).cells) (tail.drop (drawPiece first tail).extra)
        refine ⟨_, by simp only [hrec, Bind.bind, Except.bind, Pure.pure, Except.pure]; rfl, ?_⟩
        have h1 := hren.2 hst
        have hdrop := drawPiece_extra_le first tail hst
        simp only [List.length_append, List.length_drop, List.length_cons] at hlen ⊢
        omega
termination_by _ input => input.length
decreasing_by all_goals simp <;> omega

theorem trim_total_bound {widths : Widths} (hw : ValidWidths widths)
    (limit : Int) (marker input : Bytes) :
    ∃ out, trim limit marker input widths = .ok out ∧
      out.length ≤ 2 * input.length + marker.length := by
  unfold trim
  by_cases hz : (limit == 0) = true
  · simp only [hz, ↓reduceIte, Pure.pure, Except.pure]
    exact ⟨input, rfl, by omega⟩
  · have hzf : (limit == 0) = false := by cases h : (limit == 0) <;> simp_all
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    by_cases hpos : limit > 0
    · simp only [hpos, ↓reduceIte]
      obtain ⟨res, hres, hlen⟩ := trimPrefix_total_bound hw limit.toNat input
      simp only [hres, Bind.bind, Except.bind]
      by_cases heq : (res == input) = true
      · simp only [heq, ↓reduceIte, Pure.pure, Except.pure]
        exact ⟨res, rfl, by omega⟩
      · have heqf : (res == input) = false := by cases h : (res == input) <;> simp_all
        simp only [heqf, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
        exact ⟨res ++ marker, rfl, by simp only [List.length_append]; omega⟩
    · simp only [hpos, ↓reduceIte]
      obtain ⟨w, hw_eq, _, _⟩ := displayWidth_total_le hw input 0
      simp only [hw_eq, Bind.bind, Except.bind]
      by_cases hfit : w ≤ limit.natAbs
      · simp only [hfit, ↓reduceIte, Pure.pure, Except.pure]
        exact ⟨input, rfl, by omega⟩
      · simp only [hfit, ↓reduceIte]
        obtain ⟨res, hres, hlen⟩ := trimSuffix_total_bound hw (w - limit.natAbs) input
        simp only [hres]
        by_cases heq : (res == input) = true
        · simp only [heq, ↓reduceIte, Pure.pure, Except.pure]
          exact ⟨res, rfl, by omega⟩
        · have heqf : (res == input) = false := by cases h : (res == input) <;> simp_all
          simp only [heqf, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure]
          exact ⟨marker ++ res, rfl, by simp only [List.length_append]; omega⟩

theorem pad_total_bound {widths : Widths} (hw : ValidWidths widths)
    (limit : Int) (input : Bytes) :
    ∃ out, pad limit input widths = .ok out ∧ out.length ≤ input.length + limit.natAbs := by
  unfold pad
  by_cases hz : (limit == 0) = true
  · simp only [hz, ↓reduceIte, Pure.pure, Except.pure]
    exact ⟨input, rfl, by omega⟩
  · have hzf : (limit == 0) = false := by cases h : (limit == 0) <;> simp_all
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨w, hcw, _⟩ := cstrWidth_total hw input
    simp only [hcw, Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    split <;> simp only [List.length_append, List.length_replicate] <;> omega

theorem fuzzyGlyphs_total {widths : Widths} (hw : ValidWidths widths) :
    ∀ (align : Alignment) (input : Bytes), ∃ gs, fuzzyGlyphs align input widths = .ok gs
  | _, [] => ⟨[], by rw [fuzzyGlyphs.eq_def]⟩
  | align, first :: tail => by
    rw [fuzzyGlyphs.eq_def]
    by_cases hhi : first ≥ 128
    · simp only [hhi, ↓reduceIte]
      obtain ⟨cells, hcw, _⟩ := unitWidth_total_le hw (utf8First first tail).1
      obtain ⟨rest, hrec⟩ := fuzzyGlyphs_total hw align (tail.drop (utf8First first tail).2)
      exact ⟨_, by simp only [hcw, hrec, Bind.bind, Except.bind, Pure.pure, Except.pure]; rfl⟩
    · simp only [hhi, ↓reduceIte]
      cases hst : (drawPiece first tail).stop with
      | true => exact ⟨_, by simp only [↓reduceIte, Pure.pure, Except.pure]; rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rest, hrec⟩ := fuzzyGlyphs_total hw
          (((drawPiece first tail).style.map (alignStyle align)).getD align)
          (tail.drop (drawPiece first tail).extra)
        exact ⟨_, by simp only [hrec, Bind.bind, Except.bind, Pure.pure, Except.pure]; rfl⟩
termination_by _ input => input.length
decreasing_by all_goals simp <;> omega

theorem fuzzyPositions_length_le (width : Nat) (glyphs : List Glyph) (hit : FuzzyHit)
    (hlt : width < 4294967296) :
    (fuzzyPositions width glyphs hit).length ≤ 11 * width := by
  unfold fuzzyPositions
  dsimp only [Id.run]
  have hstep : ∀ (matched : List Nat),
      (List.intercalate [44] (((List.range width).filter matched.contains).map fun n => decimal (Int.ofNat n))).length ≤
        11 * width := by
    intro matched
    have hi := intercalate_length_le [44] 10
      (((List.range width).filter matched.contains).map fun n => decimal (Int.ofNat n))
      (fun x hx => by
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
        have hn_lt : n < width := List.mem_range.mp (List.mem_filter.mp hn).1
        exact decimal_u32_length_le (Nat.lt_trans hn_lt hlt))
    have hfl : ((List.range width).filter matched.contains).length ≤ width := by
      simpa [List.length_range] using List.length_filter_le matched.contains (List.range width)
    simp only [List.length_map, List.length_cons, List.length_nil] at hi
    omega
  exact hstep _

theorem fuzzy_total_bound {widths : Widths} (hw : ValidWidths widths)
    (positions : Bool) (pattern text : Bytes) :
    ∃ out, fuzzy positions pattern text widths = .ok out ∧
      out.length ≤ if positions then 11 * max 1 (2 * text.length) else 1 := by
  unfold fuzzy
  obtain ⟨w, hdw, hw_le, hw_u32⟩ := displayWidth_total_le hw text 0
  simp only [Nat.zero_add] at hw_le hw_u32
  simp only [hdw, Bind.bind, Except.bind]
  by_cases hall : pattern.all (fun b => b == 32 || b == 124) = true
  · simp only [hall, ↓reduceIte, Pure.pure, Except.pure]
    refine ⟨_, rfl, ?_⟩
    cases positions <;> simp [boolean]
  · have hallf : pattern.all (fun b => b == 32 || b == 124) = false := by
      cases h : pattern.all (fun b => b == 32 || b == 124) <;> simp_all
    simp only [hallf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨gs, hgs⟩ := fuzzyGlyphs_total hw .left text
    simp only [hgs, Pure.pure, Except.pure]
    cases positions with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      have hbl : ∀ b : Bool, (boolean b).length ≤ 1 := fun b => by cases b <;> decide
      exact hbl _
    | true =>
      simp only [↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      cases hbest : (wordsAt [124] (pattern.map (if !pattern.any (fun b => 65 ≤ b && b ≤ 90) then
          Tmuxspec.Options.Colour.asciiLower else id))).foldl (fun best group =>
        let terms := (wordsAt [32] group).map (fun term => (decode term).map Utf8Unit.raw)
        (fuzzyGroup (gs.map (fun glyph => glyph.raw.map (if !pattern.any (fun b => 65 ≤ b && b ≤ 90) then
          Tmuxspec.Options.Colour.asciiLower else id))).toArray terms).elim best (preferHit best)) none with
      | none => simp
      | some hit =>
        simp only [Option.map_some, Option.getD_some]
        have hpos_len := fuzzyPositions_length_le (max 1 w) gs hit (by omega)
        have hm : max 1 w ≤ max 1 (2 * text.length) := by omega
        omega

theorem globMatch_total {sources : Given σ} (hc : Regex.CompleteCharacters sources.characters)
    (fold : Bool) (pattern text : Bytes) :
    ∃ out, globMatch sources fold pattern text = .ok out ∧ out.length ≤ 1 := by
  unfold globMatch
  cases sources.glob fold pattern text with
  | some b => exact ⟨boolean b, rfl, by unfold boolean; split <;> simp⟩
  | none =>
    dsimp only
    have hp := Regex.hasCharacterInfo_complete hc pattern
    have ht := Regex.hasCharacterInfo_complete hc text
    cases fold with
    | true =>
      simp only [hp, ht, Bool.and_self, ↓reduceIte]
      exact ⟨_, rfl, by unfold boolean; split <;> simp⟩
    | false =>
      simp only [ht, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, by unfold boolean; split <;> simp⟩

theorem signedTimeDifference_range (now sec : Int) :
    -9223372036854775808 ≤ signedTimeDifference now sec ∧
      signedTimeDifference now sec < 9223372036854775808 := by
  unfold signedTimeDifference
  omega

theorem relativeTime_length_le (age : Int) : (relativeTime age).length ≤ 26 := by
  unfold relativeTime
  dsimp only
  have hu : ∀ (x : Int) (suf : UInt8), (if x % 4294967296 == 0 then [] else decimal (x % 4294967296) ++ [suf]).length ≤ 12 := by
    intro x suf
    split
    · simp
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have h : (x % 4294967296).natAbs < 10 ^ 10 := by omega
      have hd := decimal_int_length_le_pow (by decide : 1 ≤ 10) h
      omega
  have h1 := hu (age.tdiv 86400) 100
  have h2 := hu ((age.tmod 86400).tdiv 3600) 104
  have h3 := hu ((age.tmod 3600).tdiv 60) 109
  have h4 := hu (age.tmod 60) 115
  split
  · simp only [List.length_append]; omega
  · split
    · simp only [List.length_append]; omega
    · split
      · simp only [List.length_append]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil]
        have h : (age.tmod 60 % 4294967296).natAbs < 10 ^ 10 := by omega
        have hd := decimal_int_length_le_pow (by decide : 1 ≤ 10) h
        omega

theorem calendar_monthName_length_le (c : Calendar) : c.monthName.length ≤ 3 := by
  simp only [Calendar.monthName]
  cases h : (#["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][c.month - 1]?) with
  | none =>
    simp only [Option.getD_none]
    decide +kernel
  | some s =>
    simp only [Option.getD_some]
    have hmem : s ∈ ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"] := by
      obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp h
      rw [← heq]
      exact Array.getElem_mem_toList hlt
    have hall : (["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].all
        fun w => (bytes w).length ≤ 3) = true := by decide +kernel
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall s hmem)

theorem calendar_weekdayName_length_le (c : Calendar) : c.weekdayName.length ≤ 3 := by
  simp only [Calendar.weekdayName]
  cases h : (#["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"][c.weekday]?) with
  | none =>
    simp only [Option.getD_none]
    decide +kernel
  | some s =>
    simp only [Option.getD_some]
    have hmem : s ∈ ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"] := by
      obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp h
      rw [← heq]
      exact Array.getElem_mem_toList hlt
    have hall : (["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"].all
        fun w => (bytes w).length ≤ 3) = true := by decide +kernel
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall s hmem)

theorem calendar_fields_range (t : Int) :
    0 ≤ (calendar t).hour ∧ (calendar t).hour < 24 ∧
    0 ≤ (calendar t).minute ∧ (calendar t).minute < 60 ∧
    0 ≤ (calendar t).second ∧ (calendar t).second < 60 ∧
    (calendar t).day ≤ 32 := by
  unfold calendar
  dsimp only
  omega

theorem prettyTime_length_le (now sec : Int) : (prettyTime now sec).length ≤ 16 := by
  unfold prettyTime
  dsimp only
  have hmn := calendar_monthName_length_le (calendar sec)
  have hwd := calendar_weekdayName_length_le (calendar sec)
  have hfr := calendar_fields_range sec
  have hhr : (decimal (calendar sec).hour).length ≤ 3 :=
    decimal_int_length_le_pow (by decide : 1 ≤ 2) (by omega)
  have hmi : (decimal (calendar sec).minute).length ≤ 3 :=
    decimal_int_length_le_pow (by decide : 1 ≤ 2) (by omega)
  have hdy : (decimal ↑(calendar sec).day).length ≤ 2 :=
    decimal_nat_length_le_pow (by decide : 1 ≤ 2) (by omega)
  have hyr : (decimal ((calendar sec).year % 100)).length ≤ 3 :=
    decimal_int_length_le_pow (by decide : 1 ≤ 2) (by omega)
  split
  · simp
  · split
    · simp only [List.length_append, List.length_cons, List.length_nil, decimalPad_length]; omega
    · split
      · simp only [List.length_append, decimalPad_length]; omega
      · split
        · simp only [List.length_append, decimalPad_length]; omega
        · simp only [List.length_append, decimalPad_length]; omega

theorem ctime_length_le (sec : Int) {out : Bytes} (h : ctime sec = some out) :
    out.length ≤ 32 := by
  unfold ctime at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hok
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hok
    injection h with hout
    subst hout
    have hmn := calendar_monthName_length_le (calendar sec)
    have hwd := calendar_weekdayName_length_le (calendar sec)
    have hfr := calendar_fields_range sec
    have hhr : (decimal (calendar sec).hour).length ≤ 3 :=
      decimal_int_length_le_pow (by decide : 1 ≤ 2) (by omega)
    have hmi : (decimal (calendar sec).minute).length ≤ 3 :=
      decimal_int_length_le_pow (by decide : 1 ≤ 2) (by omega)
    have hsc : (decimal (calendar sec).second).length ≤ 3 :=
      decimal_int_length_le_pow (by decide : 1 ≤ 2) (by omega)
    have hdy : (decimal ↑(calendar sec).day).length ≤ 2 :=
      decimal_nat_length_le_pow (by decide : 1 ≤ 2) (by omega)
    have hyr : (decimal (calendar sec).year).length ≤ 5 :=
      decimal_int_length_le_pow (by decide : 1 ≤ 4) (by omega)
    simp only [List.length_append, List.length_cons, List.length_nil, decimalPad_length]
    omega

theorem lookupTime_total_bound (now : Int) (set : Settings) (value : Value) (zone : TimeZone)
    (fits : TimeRenderFits set value zone) :
    ∃ out, lookupTime now set value (some zone) = .ok out ∧
      ∀ b, out = some b → b.length ≤ 511 := by
  rw [lookupTime_cases]
  cases valueTime : timeValue value with
  | none => exact ⟨none, rfl, fun _ h => nomatch h⟩
  | some epoch =>
    dsimp only
    split
    · refine ⟨_, rfl, fun b hb => ?_⟩
      split at hb
      · cases hb
      · injection hb with hEq; subst hEq
        exact Nat.le_trans (relativeTime_length_le _) (by omega)
    · rename_i relative
      split
      · refine ⟨_, rfl, fun b hb => ?_⟩
        injection hb with hEq; subst hEq
        have hr := signedTimeDifference_range now epoch
        have hna : (signedTimeDifference now epoch).natAbs < 10 ^ 20 := by omega
        have hd := decimal_int_length_le_pow (by decide : 1 ≤ 20) hna
        omega
      · rename_i difference
        split
        · refine ⟨_, rfl, fun b hb => ?_⟩
          injection hb with hEq; subst hEq
          exact Nat.le_trans (prettyTime_length_le _ _) (by omega)
        · rename_i pretty
          cases custom : set.customTime with
          | none =>
            refine ⟨_, rfl, fun b hb => Nat.le_trans (ctime_length_le _ hb) (by omega)⟩
          | some fmt =>
            dsimp only
            split
            · rename_i valid
              have complete := (strftime_complete_iff zone epoch 511 fmt).2
                (fits (by simpa using relative) (by simpa using difference)
                  (by simpa using pretty) epoch fmt valueTime custom valid)
              simp only [complete, ↓reduceIte]
              refine ⟨_, rfl, fun b hb => ?_⟩
              injection hb with hEq; subst hEq
              exact renderTime_bounded 511 _
            · exact ⟨none, rfl, fun _ h => nomatch h⟩

def lookupTransformBound (set : Settings) (n : Nat) : Nat :=
  let n := if set.has .basename then max 1 n else n
  let n := if set.has .dirname then max 2 n else n
  let n := if set.has .quoteShell then 2 * n else n
  let n := if set.has .quoteSingle then 4 * n + 2 else n
  let n := if set.has .quoteStyle then 2 * n else n
  if set.has .quoteArgument then 4 * n + 3 else n

theorem lookupTransformBound_mono (set : Settings) {a b : Nat} (h : a ≤ b) :
    lookupTransformBound set a ≤ lookupTransformBound set b := by
  unfold lookupTransformBound
  dsimp only
  cases set.has .basename <;> cases set.has .dirname <;> cases set.has .quoteShell <;>
    cases set.has .quoteSingle <;> cases set.has .quoteStyle <;> cases set.has .quoteArgument <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem lookupTransformBound_le_linear (set : Settings) (n : Nat) :
    lookupTransformBound set n ≤ 64 * n + 147 := by
  unfold lookupTransformBound
  dsimp only
  cases set.has .basename <;> cases set.has .dirname <;> cases set.has .quoteShell <;>
    cases set.has .quoteSingle <;> cases set.has .quoteStyle <;> cases set.has .quoteArgument <;>
    simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem lookupValue_text_bound (set : Settings) (text : Bytes) (n : Nat) (h : text.length ≤ n) :
    (let text := if set.has .basename then basename text else text
     let text := if set.has .dirname then dirname text else text
     let text := if set.has .quoteShell then quoteShell text else text
     let text := if set.has .quoteSingle then quoteSingle text else text
     let text := if set.has .quoteStyle then quoteStyle text else text
     if set.has .quoteArgument then Tmuxspec.Parse.escape text else text).length ≤
      lookupTransformBound set n := by
  unfold lookupTransformBound
  dsimp only
  have h1 : (if set.has .basename then basename text else text).length ≤
      (if set.has .basename then max 1 n else n) := by
    split
    · have := basename_length_le text; omega
    · exact h
  generalize (if set.has .basename then basename text else text) = t1 at h1 ⊢
  generalize (if set.has .basename then max 1 n else n) = n1 at h1 ⊢
  have h2 : (if set.has .dirname then dirname t1 else t1).length ≤
      (if set.has .dirname then max 2 n1 else n1) := by
    split
    · have := dirname_length_le t1; omega
    · exact h1
  generalize (if set.has .dirname then dirname t1 else t1) = t2 at h2 ⊢
  generalize (if set.has .dirname then max 2 n1 else n1) = n2 at h2 ⊢
  have h3 : (if set.has .quoteShell then quoteShell t2 else t2).length ≤
      (if set.has .quoteShell then 2 * n2 else n2) := by
    split
    · have := quoteShell_length_le t2; omega
    · exact h2
  generalize (if set.has .quoteShell then quoteShell t2 else t2) = t3 at h3 ⊢
  generalize (if set.has .quoteShell then 2 * n2 else n2) = n3 at h3 ⊢
  have h4 : (if set.has .quoteSingle then quoteSingle t3 else t3).length ≤
      (if set.has .quoteSingle then 4 * n3 + 2 else n3) := by
    split
    · have := quoteSingle_length_le t3; omega
    · exact h3
  generalize (if set.has .quoteSingle then quoteSingle t3 else t3) = t4 at h4 ⊢
  generalize (if set.has .quoteSingle then 4 * n3 + 2 else n3) = n4 at h4 ⊢
  have h5 : (if set.has .quoteStyle then quoteStyle t4 else t4).length ≤
      (if set.has .quoteStyle then 2 * n4 else n4) := by
    split
    · have := quoteStyle_length_le t4; omega
    · exact h4
  generalize (if set.has .quoteStyle then quoteStyle t4 else t4) = t5 at h5 ⊢
  generalize (if set.has .quoteStyle then 2 * n4 else n4) = n5 at h5 ⊢
  split
  · have := parse_escape_length_le t5; omega
  · exact h5

def Binary64.Valid : Binary64 → Prop
  | .finite _ shift mant => shift ≤ 2045 ∧ mant < 2 ^ 53
  | .infinity _ | .nan _ _ => True

theorem Binary64.round_valid (sign : Bool) (num den : Nat) (hden : 0 < den) :
    (Binary64.round sign num den).Valid := by
  by_cases hinf : Binary64.round sign num den = .infinity sign
  · rw [hinf]; trivial
  · obtain ⟨shift, mant, heq, hs, hm, _⟩ := Binary64.round_finite_canonical sign num den hden hinf
    rw [heq]
    exact ⟨hs, hm⟩

theorem Binary64.roundInt_valid (num : Int) (den : Nat) (nz : Bool) (hden : 0 < den) :
    (Binary64.roundInt num den nz).Valid :=
  Binary64.round_valid _ _ _ hden

theorem Binary64.fromInt_valid (v : Int) : (Binary64.fromInt v).Valid :=
  Binary64.roundInt_valid v 1 false (by decide)

theorem Binary64.neg_valid {v : Binary64} (hv : v.Valid) : v.neg.Valid := by
  cases v <;> exact hv

theorem Binary64.add_valid {a b : Binary64} : (a.add b).Valid := by
  unfold Binary64.add
  cases a with
  | nan _ _ => trivial
  | infinity sa =>
    cases b with
    | nan _ _ => trivial
    | infinity sb =>
      dsimp only
      by_cases heq : (sa == sb) = true
      · simp only [heq, ↓reduceIte]; trivial
      · simp only [heq]; trivial
    | finite _ _ _ => trivial
  | finite sa ea ma =>
    cases b with
    | nan _ _ | infinity _ => trivial
    | finite sb eb mb =>
      exact Binary64.roundInt_valid _ Binary64.denominator _ (Nat.two_pow_pos 1074)

theorem Binary64.sub_valid {a b : Binary64} : (a.sub b).Valid := by
  unfold Binary64.sub
  cases a <;> cases b <;> first | trivial | exact Binary64.add_valid

theorem Binary64.mul_valid {a b : Binary64} : (a.mul b).Valid := by
  cases a with
  | nan _ _ => trivial
  | infinity _ =>
    cases b with
    | nan _ _ => trivial
    | infinity _ | finite _ _ _ => unfold Binary64.mul; dsimp only; split <;> trivial
  | finite sa ea ma =>
    cases b with
    | nan _ _ => trivial
    | infinity _ => unfold Binary64.mul; dsimp only; split <;> trivial
    | finite sb eb mb =>
      exact Binary64.round_valid _ _ (Binary64.denominator * Binary64.denominator)
        (Nat.mul_pos (Nat.two_pow_pos 1074) (Nat.two_pow_pos 1074))

theorem Binary64.div_valid {a b : Binary64} : (a.div b).Valid := by
  cases a with
  | nan _ _ => trivial
  | infinity _ => cases b <;> trivial
  | finite sa ea ma =>
    cases b with
    | nan _ _ => trivial
    | infinity _ => exact ⟨by decide, by decide⟩
    | finite sb eb mb =>
      unfold Binary64.div
      dsimp only
      by_cases hb0 : mb = 0
      · simp only [hb0, beq_self_eq_true, ↓reduceIte]; split <;> trivial
      · have hne : (mb == 0) = false := beq_false_of_ne hb0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        have hpos : 0 < mb <<< eb := by
          rw [Nat.shiftLeft_eq]
          exact Nat.mul_pos (Nat.pos_of_ne_zero hb0) (Nat.two_pow_pos eb)
        exact Binary64.round_valid _ _ _ hpos

theorem Binary64.normalize_valid (sign : Bool) (shift mant : Nat)
    (hs : shift ≤ 2045) (hm : mant < 2 ^ 53) :
    (Binary64.normalize sign shift mant).Valid := by
  unfold Binary64.normalize
  by_cases h0 : mant = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    exact ⟨by decide, by decide⟩
  · have hne : (mant == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Binary64.Valid]
    refine ⟨by omega, ?_⟩
    have hlog : mant < 2 ^ (mant.log2 + 1) := Nat.lt_log2_self
    have hlog_le : mant.log2 ≤ 52 := by
      by_cases h : mant.log2 ≤ 52
      · exact h
      · have hge := Nat.log2_self_le h0
        have hpow : 2 ^ 53 ≤ 2 ^ mant.log2 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    rw [Nat.shiftLeft_eq]
    have hmul : mant * 2 ^ min shift (52 - mant.log2) <
        2 ^ (mant.log2 + 1) * 2 ^ min shift (52 - mant.log2) :=
      Nat.mul_lt_mul_of_pos_right hlog (Nat.two_pow_pos _)
    rw [← Nat.pow_add] at hmul
    have hexp : mant.log2 + 1 + min shift (52 - mant.log2) ≤ 53 := by omega
    exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) hexp)

theorem Binary64.fmod_valid {a b : Binary64} (ha : a.Valid) (hb : b.Valid) :
    (a.fmod b).Valid := by
  cases a with
  | nan sa pa =>
    cases b with
    | nan sb pb =>
      unfold Binary64.fmod
      dsimp only
      by_cases h1 : pa > pb
      · simp only [h1, ↓reduceIte]; trivial
      · simp only [h1, ↓reduceIte]
        by_cases h2 : pb > pa
        · simp only [h2, ↓reduceIte]; trivial
        · simp only [h2, ↓reduceIte]; trivial
    | _ => trivial
  | infinity _ => cases b <;> trivial
  | finite sa ea ma =>
    cases b with
    | nan _ _ => trivial
    | infinity _ => exact ha
    | finite sb eb mb =>
      unfold Binary64.fmod
      by_cases hb0 : mb = 0
      · simp only [hb0, beq_self_eq_true, ↓reduceIte]; trivial
      · have hne : (mb == 0) = false := beq_false_of_ne hb0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        unfold Binary64.fmodFinite
        dsimp only
        have hrem : (ma <<< (ea - min ea eb)) % (mb <<< (eb - min ea eb)) < 2 ^ 53 := by
          by_cases hle : ea ≤ eb
          · have hmin : min ea eb = ea := Nat.min_eq_left hle
            rw [hmin, Nat.sub_self, Nat.shiftLeft_zero]
            exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ha.2
          · have hmin : min ea eb = eb := Nat.min_eq_right (by omega)
            rw [hmin, Nat.sub_self, Nat.shiftLeft_zero]
            exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hb0)) hb.2
        have ha1 : ea ≤ 2045 := ha.1
        exact Binary64.normalize_valid sa (min ea eb) _ (by omega) hrem

theorem Binary64.integral_valid (v : Binary64) : v.integral.Valid :=
  Binary64.fromInt_valid _

theorem Binary64.roundLiteral_valid (lit : Binary64.Literal) (hrad : 0 < lit.radix) :
    (Binary64.roundLiteral lit).Valid := by
  cases lit with
  | mk sign magnitude radix exponent =>
    unfold Binary64.roundLiteral
    dsimp only at hrad ⊢
    by_cases hm0 : (magnitude == 0) = true
    · simp only [hm0, ↓reduceIte]; exact ⟨by decide, by decide⟩
    · simp only [hm0]
      by_cases hexp1 : exponent > 1024
      · simp only [hexp1, ↓reduceIte]; trivial
      · simp only [hexp1, ↓reduceIte]
        by_cases hexp2 : exponent < -(Int.ofNat magnitude.log2 + 1076)
        · simp only [hexp2, ↓reduceIte]; exact ⟨by decide, by decide⟩
        · simp only [hexp2, ↓reduceIte]
          by_cases hexp3 : exponent < 0
          · simp only [hexp3, ↓reduceIte]
            exact Binary64.round_valid _ _ _ (Nat.pow_pos hrad)
          · simp only [hexp3, ↓reduceIte]
            exact Binary64.round_valid _ _ 1 (by decide)

theorem Binary64.strtod_valid (input : Bytes) : (Binary64.strtod input).1.Valid := by
  simp only [Binary64.strtod]
  generalize (Binary64.readSign ((cString input).dropWhile Binary64.spaces)) = pair
  obtain ⟨sign, raw⟩ := pair
  dsimp only
  generalize (raw.map Tmuxspec.Options.Colour.asciiLower) = lower
  by_cases hinf : (lower.take 3 == [105, 110, 102]) = true
  · simp only [hinf, ↓reduceIte]; trivial
  · have hinff : (lower.take 3 == [105, 110, 102]) = false := by cases hc : (lower.take 3 == [105, 110, 102]) <;> simp_all
    simp only [hinff, Bool.false_eq_true, ↓reduceIte]
    by_cases hnan : (lower.take 3 == [110, 97, 110]) = true
    · simp only [hnan, ↓reduceIte]; trivial
    · have hnanf : (lower.take 3 == [110, 97, 110]) = false := by cases hc : (lower.take 3 == [110, 97, 110]) <;> simp_all
      simp only [hnanf, Bool.false_eq_true, ↓reduceIte]
      cases h1 : (if (lower.take 2 == [48, 120]) = true then
            Binary64.readLiteral sign 16 Binary64.hexDigit 112 (lower.drop 2)
          else none) with
      | some p =>
        simp only [Option.orElse_some, Option.map_some]
        have hrad : 2 ≤ p.1.radix := by
          split at h1
          · exact Binary64.readLiteral_radix _ _ _ _ _ _ _ h1
          · cases h1
        exact Binary64.roundLiteral_valid p.1 (by omega)
      | none =>
        simp only [Option.orElse_none]
        cases h2 : Binary64.readLiteral sign 10 Binary64.decimalDigit 101 lower with
        | none => exact ⟨by decide, by decide⟩
        | some p =>
          simp only [Option.map_some]
          have hrad := Binary64.readLiteral_radix _ _ _ _ _ _ _ h2
          exact Binary64.roundLiteral_valid p.1 (by omega)

theorem Binary64.parse_valid {input : Bytes} {v : Binary64} (h : Binary64.parse input = some v) :
    v.Valid := by
  unfold Binary64.parse at h
  dsimp only at h
  split at h
  · injection h with hv
    subst hv
    exact Binary64.strtod_valid input
  · cases h

theorem binaryArithmetic_valid (op : ArithmeticOp) {a b : Binary64} (ha : a.Valid) (hb : b.Valid) :
    (binaryArithmetic op a b).Valid := by
  unfold binaryArithmetic
  cases op with
  | add => exact Binary64.add_valid
  | subtract => exact Binary64.sub_valid
  | multiply => exact Binary64.mul_valid
  | divide => exact Binary64.div_valid
  | remainder => exact Binary64.fmod_valid ha hb
  | eq | ne | lt | le | gt | ge => exact Binary64.fromInt_valid _

theorem two_pow_1024_lt_ten_pow_342 : 2 ^ 1024 + 1 < 10 ^ 342 := by
  have h1 : 2 ^ 1024 < 2 ^ 1026 := Nat.pow_lt_pow_right (by decide) (by decide)
  have h2 : 2 ^ 1026 = (2 ^ 3) ^ 342 := by rw [← Nat.pow_mul]
  have h3 : (2 ^ 3) ^ 342 < 10 ^ 342 := Nat.pow_lt_pow_left (by decide) (by decide)
  omega

theorem Binary64.print_length_le {v : Binary64} (hv : v.Valid) {precision : Nat}
    (hp : precision ≤ 100) :
    (v.print precision).length ≤ 444 := by
  unfold Binary64.print
  cases v with
  | infinity sign =>
    have hinf : (bytes "inf").length = 3 := by decide +kernel
    cases sign <;> simp only [Binary64.negative, ↓reduceIte, Bool.false_eq_true, List.length_append,
      List.length_cons, List.length_nil] <;> omega
  | nan sign payload =>
    have hnan : (bytes "nan").length = 3 := by decide +kernel
    cases sign <;> simp only [Binary64.negative, ↓reduceIte, Bool.false_eq_true, List.length_append,
      List.length_cons, List.length_nil] <;> omega
  | finite sign shift mant =>
    obtain ⟨hsh, hma⟩ := hv
    have hcoeff : mant <<< shift < 2 ^ 2098 := by
      rw [Nat.shiftLeft_eq]
      have hpow : 2 ^ shift ≤ 2 ^ 2045 := Nat.pow_le_pow_right (by decide) hsh
      have h1 : mant * 2 ^ shift < 2 ^ 53 * 2 ^ 2045 :=
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left mant hpow)
          (Nat.mul_lt_mul_of_pos_right hma (Nat.two_pow_pos 2045))
      rw [← Nat.pow_add] at h1
      exact h1
    have hround_le : Binary64.roundEven ((mant <<< shift) * 10 ^ precision) Binary64.denominator ≤
        ((mant <<< shift) * 10 ^ precision) / Binary64.denominator + 1 := by
      unfold Binary64.roundEven
      dsimp only
      split <;> omega
    have hdiv_le : Binary64.roundEven ((mant <<< shift) * 10 ^ precision) Binary64.denominator / 10 ^ precision ≤
        2 ^ 1024 + 1 := by
      have hpos : 0 < 10 ^ precision := Nat.pow_pos (by decide)
      have hq1 : ((mant <<< shift) * 10 ^ precision) / Binary64.denominator / 10 ^ precision =
          (mant <<< shift) * 10 ^ precision / (Binary64.denominator * 10 ^ precision) :=
        Nat.div_div_eq_div_mul _ _ _
      have hq2 : (mant <<< shift) * 10 ^ precision / (Binary64.denominator * 10 ^ precision) =
          (mant <<< shift) / Binary64.denominator := by
        rw [Nat.mul_comm Binary64.denominator, Nat.mul_comm (mant <<< shift)]
        exact Nat.mul_div_mul_left _ _ hpos
      have hlt_q : (mant <<< shift) / Binary64.denominator < 2 ^ 1024 := by
        apply Nat.div_lt_of_lt_mul
        unfold Binary64.denominator
        rw [← Nat.pow_add]
        exact hcoeff
      have hstep : (((mant <<< shift) * 10 ^ precision) / Binary64.denominator + 1) / 10 ^ precision ≤
          ((mant <<< shift) * 10 ^ precision) / Binary64.denominator / 10 ^ precision + 1 := by
        have h1 : 1 ≤ 10 ^ precision := Nat.one_le_pow precision 10 (by decide)
        have h2 := Nat.div_le_div_right (c := 10 ^ precision)
          (show ((mant <<< shift) * 10 ^ precision) / Binary64.denominator + 1 ≤
            ((mant <<< shift) * 10 ^ precision) / Binary64.denominator + 10 ^ precision by omega)
        rw [Nat.add_div_right _ hpos] at h2
        exact h2
      have h3 := Nat.div_le_div_right (c := 10 ^ precision) hround_le
      omega
    have hint_len : (decimal (Int.ofNat (Binary64.roundEven ((mant <<< shift) * 10 ^ precision)
        Binary64.denominator / 10 ^ precision))).length ≤ 342 :=
      decimal_nat_length_le_pow (by decide : 1 ≤ 342) (Nat.lt_of_le_of_lt hdiv_le two_pow_1024_lt_ten_pow_342)
    have hfixed : (Binary64.fixedMagnitude precision
        (Binary64.roundEven ((mant <<< shift) * 10 ^ precision) Binary64.denominator)).length ≤ 443 := by
      unfold Binary64.fixedMagnitude
      dsimp only
      by_cases hp0 : precision = 0
      · subst hp0
        simp only [beq_self_eq_true, ↓reduceIte]
        omega
      · have hp_f : (precision == 0) = false := beq_false_of_ne hp0
        simp only [hp_f, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
          List.length_nil, decimalPad_length]
        have hrem_len : (decimal (Int.ofNat (Binary64.roundEven ((mant <<< shift) * 10 ^ precision)
            Binary64.denominator % 10 ^ precision))).length ≤ precision :=
          decimal_nat_length_le_pow (by omega) (Nat.mod_lt _ (Nat.pow_pos (by decide)))
        omega
    cases sign <;> simp only [Binary64.negative, ↓reduceIte, Bool.false_eq_true, List.length_append,
      List.length_cons, List.length_nil] <;> omega

theorem expressionValue_length_le (floating : Bool) {precision : Nat} (hp : precision ≤ 100)
    (op : ArithmeticOp) {a b : Binary64} (ha : a.Valid) (hb : b.Valid) :
    (expressionValue floating precision op a b).length ≤ 444 := by
  unfold expressionValue
  dsimp only
  split
  · exact Binary64.print_length_le (binaryArithmetic_valid op ha hb) hp
  · exact Binary64.print_length_le (Binary64.integral_valid _) hp

theorem arithmetic_total_bound (eval : Bytes → Result) (modifier : Modifier) (body : Bytes)
    (heval : ∀ l r, choose body = some (l, r) → (∃ lv, eval l = .ok lv) ∧ (∃ rv, eval r = .ok rv)) :
    ∃ out, arithmetic eval modifier body = .ok out ∧ out.length ≤ 444 := by
  unfold arithmetic
  dsimp only
  cases hop : arithmeticOp (modifier.args.headD []) with
  | none => exact ⟨[], rfl, Nat.zero_le _⟩
  | some op =>
    have hbody : ∀ prec : Int, (if prec < 0 then 6 else prec.toNat) ≤ 100 →
        ∃ out, (match choose body with
          | some (left, right) => do
            let left ← eval left
            let right ← eval right
            match Binary64.parse left with
            | some a =>
              match Binary64.parse right with
              | some b =>
                pure (expressionValue ((modifier.args[1]?.getD []).contains 102)
                  (if prec < 0 then 6 else prec.toNat) op a b)
              | _ => pure []
            | _ => pure []
          | _ => pure []) = .ok out ∧ out.length ≤ 444 := by
      intro prec hprec_le
      cases hch : choose body with
      | none => exact ⟨[], rfl, Nat.zero_le _⟩
      | some pair =>
        obtain ⟨l, r⟩ := pair
        obtain ⟨⟨lv, hlv⟩, ⟨rv, hrv⟩⟩ := heval l r hch
        simp only [hlv, hrv, Bind.bind, Except.bind]
        cases ha : Binary64.parse lv with
        | none => exact ⟨[], rfl, Nat.zero_le _⟩
        | some a =>
          cases hb : Binary64.parse rv with
          | none => exact ⟨[], rfl, Nat.zero_le _⟩
          | some b =>
            exact ⟨_, rfl, expressionValue_length_le _ hprec_le op
              (Binary64.parse_valid ha) (Binary64.parse_valid hb)⟩
    cases harg : modifier.args[2]? with
    | none =>
      dsimp only
      exact hbody (if (modifier.args[1]?.getD []).contains 102 then 2 else 0) (by split <;> decide)
    | some input =>
      dsimp only
      cases hnum : number input (-100) 100 with
      | none => exact ⟨[], rfl, Nat.zero_le _⟩
      | some prec =>
        dsimp only
        have hprec_le : (if prec < 0 then 6 else prec.toNat) ≤ 100 := by
          unfold number Tmuxspec.Options.strtonum at hnum
          split at hnum
          · simp [Except.toOption] at hnum
          · cases hrd : Tmuxspec.Options.Colour.readDecimal input with
            | none => simp [hrd, Except.toOption] at hnum
            | some v =>
              simp only [hrd] at hnum
              split at hnum
              · simp [Except.toOption] at hnum
              · split at hnum
                · simp [Except.toOption] at hnum
                · simp only [Except.toOption] at hnum
                  injection hnum with hEq; subst hEq
                  rename_i h1 h2
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1 h2
                  split <;> omega
        exact hbody prec hprec_le

theorem number_in_range {input : Bytes} {lo hi v : Int} (h : number input lo hi = some v) :
    lo ≤ v ∧ v ≤ hi := by
  unfold number Tmuxspec.Options.strtonum at h
  split at h
  · simp [Except.toOption] at h
  · cases hrd : Tmuxspec.Options.Colour.readDecimal input with
    | none => simp [hrd, Except.toOption] at h
    | some x =>
      simp only [hrd] at h
      split at h
      · simp [Except.toOption] at h
      · split at h
        · simp [Except.toOption] at h
        · simp only [Except.toOption] at h
          injection h with hEq; subst hEq
          rename_i h1 h2
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h1 h2
          omega

theorem collect_padding_bound_one (set : Settings) (m : Modifier)
    (h : set.padding.natAbs ≤ 10000) : (collect set m).padding.natAbs ≤ 10000 := by
  unfold collect
  dsimp only
  split
  all_goals try exact h
  all_goals try (split <;> exact h)
  · split
    · exact h
    · cases hn : number (m.args.headD []) (-10000) 10000 with
      | none => simp
      | some v =>
        have hr := number_in_range hn
        simp only [Option.getD_some]
        omega
  · unfold collectTime
    dsimp only
    split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · split <;> exact h
  · unfold collectQuote
    cases m.args with
    | nil => exact h
    | cons _ _ =>
      dsimp only
      split
      · exact h
      · split
        · exact h
        · split <;> exact h
  · split
    · exact h
    · split <;> exact h

theorem collect_padding_bound :
    ∀ (mods : List Modifier) (set : Settings), set.padding.natAbs ≤ 10000 →
      (mods.foldl collect set).padding.natAbs ≤ 10000
  | [], _, h => h
  | m :: ms, set, h => collect_padding_bound ms (collect set m) (collect_padding_bound_one set m h)

theorem scan_hashFree (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags) :
    ∀ (input : Bytes) (bound : Option Nat),
      input.contains 35 = false → scan replacer flags input bound = .ok input
  | [], _, _ => by rw [scan.eq_def]
  | b :: tl, bound, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : (b == 35) = false := beq_false_of_ne (Ne.symm h.1)
    rw [scan.eq_def]
    simp only [scanStep, hne, Bool.false_eq_true, ↓reduceIte, List.drop_zero,
      scan_hashFree replacer flags tl bound h.2, Except.map, List.cons_append, List.nil_append]

theorem scan_append_hashFree (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags) :
    ∀ (p q : Bytes) (bound : Option Nat), p.contains 35 = false →
      scan replacer flags (p ++ q) bound = (scan replacer flags q bound).map (p ++ ·)
  | [], q, bound, _ => by
    simp only [List.nil_append]
    cases scan replacer flags q bound <;> rfl
  | b :: tl, q, bound, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    have hne : (b == 35) = false := beq_false_of_ne (Ne.symm h.1)
    rw [List.cons_append, scan.eq_def]
    simp only [scanStep, hne, Bool.false_eq_true, ↓reduceIte, List.drop_zero,
      scan_append_hashFree replacer flags tl q bound h.2]
    cases scan replacer flags q bound <;> simp [Except.map]

theorem scan_quoteStyle_total_bound (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags) :
    ∀ (s : Bytes) (bound : Option Nat),
      ∃ out, scan replacer flags (quoteStyle s) bound = .ok out ∧ out.length ≤ (quoteStyle s).length
  | [], _ => ⟨[], by rw [quoteStyle, List.flatMap_nil, scan.eq_def], Nat.le_refl 0⟩
  | b :: rest, bound => by
    by_cases h35 : b = 35
    · subst h35
      let k := (rest.takeWhile (· == 35)).length + 1
      let tail := rest.drop (k - 1)
      have hdecomp : 35 :: rest = List.replicate k 35 ++ tail := by
        have h1 : rest = rest.takeWhile (· == 35) ++ rest.drop (rest.takeWhile (· == 35)).length :=
          (takeWhile_append_drop_len (· == 35) rest).symm
        have htw : rest.takeWhile (· == 35) = List.replicate (rest.takeWhile (· == 35)).length 35 := by
          apply List.eq_replicate_iff.mpr
          refine ⟨by simp, fun x hx => ?_⟩
          have := mem_takeWhile_prop (· == 35) hx
          simpa using this
        dsimp only [k, tail]
        simp only [Nat.add_sub_cancel]
        rw [List.replicate_succ, List.cons_append, ← htw, ← h1]
      have htail_head : tail.head? ≠ some 35 := by
        dsimp only [k, tail]
        simp only [Nat.add_sub_cancel]
        intro h35'
        have := drop_takeWhile_head_not (· == 35) h35'
        simp at this
      have hqs_rep : quoteStyle (List.replicate k 35) = List.replicate (2 * k) 35 := by
        unfold quoteStyle
        clear hdecomp htail_head
        induction k with
        | zero => rfl
        | succ m ih =>
          rw [List.replicate_succ, List.flatMap_cons]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [ih, show 2 * (m + 1) = (2 * m + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
          rfl
      have hqs : quoteStyle (35 :: rest) = List.replicate (2 * k) 35 ++ quoteStyle tail := by
        conv => lhs; rw [hdecomp]
        unfold quoteStyle
        rw [List.flatMap_append]
        exact congrArg (· ++ quoteStyle tail) hqs_rep
      have hqtail_head : (quoteStyle tail).head? ≠ some 35 := by
        cases htc : tail with
        | nil => simp [quoteStyle]
        | cons t1 ts =>
          have ht1 : t1 ≠ 35 := by rw [htc] at htail_head; simpa using htail_head
          simp [quoteStyle, ht1]
      have htw2 : (List.replicate (2 * k - 1) 35 ++ quoteStyle tail).takeWhile (· == 35) =
          List.replicate (2 * k - 1) 35 := by
        rw [List.takeWhile_append_of_pos (fun x hx => by simp [List.eq_of_mem_replicate hx])]
        cases hqt : quoteStyle tail with
        | nil => simp
        | cons x xs =>
          rw [hqt] at hqtail_head
          have hx : (x == 35) = false := beq_false_of_ne (by simpa using hqtail_head)
          simp [List.takeWhile, hx]
      have h2k : 2 * k = (2 * k - 1) + 1 := by dsimp only [k]; omega
      have h2k2 : 2 * k - 1 = (2 * k - 2) + 1 := by dsimp only [k]; omega
      have hrep_split : List.replicate (2 * k) (35 : UInt8) ++ quoteStyle tail =
          35 :: (List.replicate (2 * k - 1) 35 ++ quoteStyle tail) := by
        rw [← List.cons_append, ← List.replicate_succ, ← h2k]
      rw [hqs, hrep_split]
      rw [scan.eq_def]
      dsimp only
      have hfirst : List.replicate (2 * k - 1) (35 : UInt8) ++ quoteStyle tail =
          35 :: (List.replicate (2 * k - 2) 35 ++ quoteStyle tail) := by
        rw [← List.cons_append, ← List.replicate_succ, ← h2k2]
      have hstep_ok : scanStep flags bound 35 (List.replicate (2 * k - 1) 35 ++ quoteStyle tail) =
          .ok (hashes (List.replicate (2 * k - 1) 35 ++ quoteStyle tail) bound) := by
        rw [hfirst]
        rfl
      rw [hstep_ok]
      have hdrop_eq : (List.replicate (2 * k - 1) (35 : UInt8) ++ quoteStyle tail).drop (2 * k - 1) =
          quoteStyle tail := by simp
      have hcnt_eq : ((List.replicate (2 * k - 1) (35 : UInt8) ++ quoteStyle tail).takeWhile (· == 35)).length + 1 =
          2 * k := by rw [htw2, List.length_replicate]; dsimp only [k]; omega
      have htail_lt : tail.length < (35 :: rest).length := by
        dsimp only [k, tail]
        simp only [Nat.add_sub_cancel, List.length_drop, List.length_cons]
        omega
      cases hqt_case : tail with
      | nil =>
        rw [hqt_case] at hcnt_eq hdrop_eq
        have hqt_nil : quoteStyle [] = [] := rfl
        have hhashes : hashes (List.replicate (2 * k - 1) 35 ++ quoteStyle []) bound =
            .stop (List.replicate k 35) := by
          unfold hashes
          dsimp only
          rw [hcnt_eq, hdrop_eq, hqt_nil]
          simp [show 2 * k / 2 = k by omega]
        rw [hhashes]
        refine ⟨List.replicate k 35, rfl, ?_⟩
        simp only [List.length_cons, List.length_append, List.length_replicate]
        omega
      | cons t1 ts =>
        rw [hqt_case] at hcnt_eq hdrop_eq htail_head htail_lt
        have ht1 : t1 ≠ 35 := by simpa using htail_head
        have hqt_cons : quoteStyle (t1 :: ts) = t1 :: quoteStyle ts := by
          unfold quoteStyle; simp [ht1]
        by_cases h91 : t1 = 91
        · subst h91
          have hhashes : hashes (List.replicate (2 * k - 1) 35 ++ quoteStyle (91 :: ts)) bound =
              .next (List.replicate (2 * k) 35 ++ [91]) (2 * k)
                ((seek [93] 0 (35 :: (List.replicate (2 * k - 1) 35 ++ quoteStyle (91 :: ts)))).map
                  ((List.replicate (2 * k - 1) 35 ++ quoteStyle (91 :: ts)).length + 1 - ·)) := by
            unfold hashes
            dsimp only
            rw [hcnt_eq, hdrop_eq, hqt_cons]
            rfl
          rw [hhashes]
          dsimp only
          have hdrop2 : (List.replicate (2 * k - 1) (35 : UInt8) ++ quoteStyle (91 :: ts)).drop (2 * k) =
              quoteStyle ts := by
            rw [hqt_cons, List.drop_append, List.length_replicate,
              show 2 * k - (2 * k - 1) = 1 by dsimp only [k]; omega,
              List.drop_eq_nil_of_le (by simp), List.nil_append]
            rfl
          rw [hdrop2]
          have hts_lt : ts.length < (35 :: rest).length := by
            simp only [List.length_cons] at htail_lt ⊢; omega
          obtain ⟨out, hout, hlen⟩ := scan_quoteStyle_total_bound replacer flags ts
            ((seek [93] 0 (35 :: (List.replicate (2 * k - 1) 35 ++ quoteStyle (91 :: ts)))).map
              ((List.replicate (2 * k - 1) 35 ++ quoteStyle (91 :: ts)).length + 1 - ·))
          refine ⟨List.replicate (2 * k) 35 ++ [91] ++ out, by rw [hout]; rfl, ?_⟩
          rw [hqt_cons]
          simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
          dsimp only [k]
          omega
        · have hhashes : hashes (List.replicate (2 * k - 1) 35 ++ quoteStyle (t1 :: ts)) bound =
              .next (List.replicate k 35) (2 * k - 1) bound := by
            unfold hashes
            dsimp only
            rw [hcnt_eq, hdrop_eq, hqt_cons]
            simp [h91, show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega]
          rw [hhashes]
          dsimp only
          rw [hdrop_eq]
          obtain ⟨out, hout, hlen⟩ := scan_quoteStyle_total_bound replacer flags (t1 :: ts) bound
          refine ⟨List.replicate k 35 ++ out, by simp [hout, Except.map], ?_⟩
          simp only [List.length_cons, List.length_append, List.length_replicate]
          dsimp only [k]
          omega
    · have hne : (b == 35) = false := beq_false_of_ne h35
      have hqs : quoteStyle (b :: rest) = b :: quoteStyle rest := by
        unfold quoteStyle; simp [h35]
      rw [hqs, scan.eq_def]
      simp only [scanStep, hne, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
      obtain ⟨out, hout, hlen⟩ := scan_quoteStyle_total_bound replacer flags rest bound
      refine ⟨b :: out, by simp [hout, Except.map], ?_⟩
      simp only [List.length_cons]
      omega
termination_by s _ => s.length
decreasing_by
  all_goals
    (try have := congrArg List.length hqt_case)
    simp only [List.length_cons] at *
    omega

theorem digitBytes_no_hash (n : Nat) : (Binary64.digitBytes n).contains 35 = false := by
  rw [contains_eq_false_iff_not_mem]
  intro hmem
  have hd := Binary64.digitBytes_decimal n 35 hmem
  simp [Binary64.decimalDigit] at hd

theorem decimal_no_hash (v : Int) : (decimal v).contains 35 = false := by
  cases v with
  | ofNat n => rw [Binary64.decimal_digitBytes]; exact digitBytes_no_hash n
  | negSucc n =>
    rw [decimal_negSucc_eq]
    have hd := digitBytes_no_hash (n + 1)
    rw [contains_eq_false_iff_not_mem] at hd ⊢
    intro hmem
    rcases List.mem_cons.mp hmem with h1 | h2
    · exact absurd h1 (by decide)
    · exact hd h2

theorem decimalPad_no_hash (amount : Nat) (fill : UInt8) (hf : fill ≠ 35) (v : Int) :
    (decimalPad amount fill v).contains 35 = false := by
  unfold decimalPad
  rw [contains_eq_false_iff_not_mem]
  intro hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · exact hf (List.eq_of_mem_replicate h1).symm
  · exact (contains_eq_false_iff_not_mem.mp (decimal_no_hash v)) h2

theorem map_case_no_hash (f : UInt8 → UInt8) (hf : ∀ b, b ≠ 35 → f b ≠ 35)
    (s : Bytes) (hs : s.contains 35 = false) : (s.map f).contains 35 = false := by
  rw [contains_eq_false_iff_not_mem] at hs ⊢
  intro hmem
  obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
  exact hf b (fun heq => hs (heq ▸ hb)) hfb

theorem asciiLower_ne_35 (b : UInt8) (h : b ≠ 35) : Tmuxspec.Options.Colour.asciiLower b ≠ 35 := by
  unfold Tmuxspec.Options.Colour.asciiLower
  split
  · rename_i hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hr
    intro heq
    have hnat : (b + 32).toNat = 35 := congrArg UInt8.toNat heq
    rw [UInt8.toNat_add] at hnat
    have hb1 : 65 ≤ b.toNat := hr.1
    have hb2 : b.toNat ≤ 90 := hr.2
    have h32 : (32 : UInt8).toNat = 32 := rfl
    rw [h32] at hnat
    omega
  · exact h

theorem asciiUpper_ne_35 (b : UInt8) (h : b ≠ 35) : asciiUpper b ≠ 35 := by
  unfold asciiUpper
  split
  · rename_i hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, UInt8.le_iff_toNat_le] at hr
    intro heq
    have hnat : (b - 32).toNat = 35 := congrArg UInt8.toNat heq
    have hb1 : 97 ≤ b.toNat := hr.1
    have hb2 : b.toNat ≤ 122 := hr.2
    have hle : (32 : UInt8) ≤ b := UInt8.le_iff_toNat_le.mpr (by change 32 ≤ b.toNat; omega)
    rw [UInt8.toNat_sub_of_le b 32 hle] at hnat
    have h32 : (32 : UInt8).toNat = 32 := rfl
    rw [h32] at hnat
    omega
  · exact h

def ChunkHashFree (c : TimeChunk) : Prop :=
  c.text.contains 35 = false ∧ c.fill ≠ 35 ∧ c.leading.contains 35 = false

theorem chunk_render_no_hash {c : TimeChunk} (h : ChunkHashFree c) :
    c.render.contains 35 = false := by
  unfold TimeChunk.render
  rw [contains_eq_false_iff_not_mem]
  intro hmem
  rcases List.mem_append.mp hmem with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · exact (contains_eq_false_iff_not_mem.mp h.2.2) h1
    · exact h.2.1 (List.eq_of_mem_replicate h2).symm
  · exact (contains_eq_false_iff_not_mem.mp h.1) h3

theorem timeText_hashFree (spec : TimeSpec) (text : Bytes) (lo hi : Bool)
    (ht : text.contains 35 = false) : ChunkHashFree (timeText spec text lo hi) := by
  unfold timeText ChunkHashFree
  refine ⟨?_, ?_, rfl⟩
  · split
    · exact map_case_no_hash _ asciiLower_ne_35 text ht
    · split
      · exact map_case_no_hash _ asciiUpper_ne_35 text ht
      · exact ht
  · split
    · dsimp only; by_cases h : (spec.padding == 48) = true <;> simp [h]
    · split <;> (dsimp only; by_cases h : (spec.padding == 48) = true <;> simp [h])

theorem timeNumber_hashFree (spec : TimeSpec) (digits : Nat) (val : Int) (sp : Bool) :
    ∀ c ∈ timeNumber spec digits val sp, ChunkHashFree c := by
  unfold timeNumber
  dsimp only
  split
  · intro c hc; simp at hc; subst hc
    exact timeText_hashFree _ _ false false (decimal_no_hash val)
  · split
    · intro c hc; simp at hc
      rcases hc with rfl | rfl
      · exact ⟨rfl, by simp, rfl⟩
      · exact timeText_hashFree _ _ false false (decimal_no_hash val)
    · intro c hc; simp at hc; subst hc
      refine ⟨?_, by simp, ?_⟩
      · rw [contains_eq_false_iff_not_mem]
        intro hm
        exact (contains_eq_false_iff_not_mem.mp (decimal_no_hash val)) (List.mem_of_mem_drop hm)
      · split <;> simp

theorem append_no_hash {a b : Bytes} (ha : a.contains 35 = false) (hb : b.contains 35 = false) :
    (a ++ b).contains 35 = false := by
  rw [contains_eq_false_iff_not_mem] at ha hb ⊢
  intro hm
  rcases List.mem_append.mp hm with h1 | h2
  · exact ha h1
  · exact hb h2

theorem calendar_names_no_hash (d : Calendar) :
    d.weekdayName.contains 35 = false ∧ d.monthName.contains 35 = false ∧
    (timeFullWeekday d).contains 35 = false ∧ (timeFullMonth d).contains 35 = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Calendar.weekdayName]
    cases h : #["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"][d.weekday]? with
    | none => simp only [Option.getD_none]; decide +kernel
    | some s =>
      simp only [Option.getD_some]
      have hm : s ∈ ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"] := by
        obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp h; rw [← heq]; exact Array.getElem_mem_toList hlt
      have hall : (["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"].all fun w => !(bytes w).contains 35) = true := by
        decide +kernel
      simpa using List.all_eq_true.mp hall s hm
  · simp only [Calendar.monthName]
    cases h : #["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"][d.month - 1]? with
    | none => simp only [Option.getD_none]; decide +kernel
    | some s =>
      simp only [Option.getD_some]
      have hm : s ∈ ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"] := by
        obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp h; rw [← heq]; exact Array.getElem_mem_toList hlt
      have hall : (["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"].all
          fun w => !(bytes w).contains 35) = true := by decide +kernel
      simpa using List.all_eq_true.mp hall s hm
  · simp only [timeFullWeekday]
    cases h : #["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"][d.weekday]? with
    | none => simp only [Option.getD_none]; decide +kernel
    | some s =>
      simp only [Option.getD_some]
      have hm : s ∈ ["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"] := by
        obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp h; rw [← heq]; exact Array.getElem_mem_toList hlt
      have hall : (["Sunday", "Monday", "Tuesday", "Wednesday", "Thursday", "Friday", "Saturday"].all
          fun w => !(bytes w).contains 35) = true := by decide +kernel
      simpa using List.all_eq_true.mp hall s hm
  · simp only [timeFullMonth]
    cases h : #["January", "February", "March", "April", "May", "June", "July", "August",
        "September", "October", "November", "December"][d.month - 1]? with
    | none => simp only [Option.getD_none]; decide +kernel
    | some s =>
      simp only [Option.getD_some]
      have hm : s ∈ ["January", "February", "March", "April", "May", "June", "July", "August",
          "September", "October", "November", "December"] := by
        obtain ⟨hlt, heq⟩ := Array.getElem?_eq_some_iff.mp h; rw [← heq]; exact Array.getElem_mem_toList hlt
      have hall : (["January", "February", "March", "April", "May", "June", "July", "August",
          "September", "October", "November", "December"].all fun w => !(bytes w).contains 35) = true := by
        decide +kernel
      simpa using List.all_eq_true.mp hall s hm

theorem timeConversion_hashFree (zone : TimeZone) (epoch : Int) (d : Calendar)
    (spec : TimeSpec) (raw : Bytes) (code : UInt8)
    (hz : (cString zone.abbreviation).contains 35 = false) (hraw : raw.contains 35 = false) :
    ∀ c ∈ timeConversion zone epoch d spec raw code, ChunkHashFree c := by
  have ⟨hwd, hmn, hfwd, hfmn⟩ := calendar_names_no_hash d
  have htwo : ∀ v, (decimalPad 2 48 v).contains 35 = false := fun v => decimalPad_no_hash 2 48 (by decide) v
  have hsp : ∀ v, (decimalPad 2 32 v).contains 35 = false := fun v => decimalPad_no_hash 2 32 (by decide) v
  have htime : (decimalPad 2 48 d.hour ++ [58] ++ decimalPad 2 48 d.minute).contains 35 = false :=
    append_no_hash (append_no_hash (htwo _) rfl) (htwo _)
  have hclock : (decimalPad 2 48 d.hour ++ [58] ++ decimalPad 2 48 d.minute ++ [58] ++ decimalPad 2 48 d.second).contains 35 = false :=
    append_no_hash (append_no_hash htime rfl) (htwo _)
  have hdate : (decimalPad 2 48 d.month ++ [47] ++ decimalPad 2 48 d.day ++ [47] ++ decimalPad 2 48 (d.year % 100)).contains 35 = false :=
    append_no_hash (append_no_hash (append_no_hash (append_no_hash (htwo _) rfl) (htwo _)) rfl) (htwo _)
  have hampm : (if d.hour < 12 then bytes "AM" else bytes "PM").contains 35 = false := by
    split <;> decide +kernel
  have hinv : ∀ c ∈ [timeText spec raw], ChunkHashFree c := fun c hc => by
    simp at hc; subst hc; exact timeText_hashFree _ _ false false hraw
  have htxt : ∀ t, t.contains 35 = false → ∀ c ∈ [timeText spec t], ChunkHashFree c := fun t ht c hc => by
    simp at hc; subst hc; exact timeText_hashFree _ _ false false ht
  have hwords : ∀ t, t.contains 35 = false → ∀ c ∈ [timeText spec t false spec.swapCase], ChunkHashFree c := fun t ht c hc => by
    simp at hc; subst hc; exact timeText_hashFree _ _ false _ ht
  have hnoMod : ∀ t, t.contains 35 = false → ∀ c ∈ (if spec.modifier == 0 then [timeText spec t] else [timeText spec raw]), ChunkHashFree c := by
    intro t ht; split; exact htxt t ht; exact hinv
  have hnoAlt : ∀ t, t.contains 35 = false → ∀ c ∈ (if spec.modifier != 79 then [timeText spec t] else [timeText spec raw]), ChunkHashFree c := by
    intro t ht; split; exact htxt t ht; exact hinv
  have hnoEra : ∀ dg v, ∀ c ∈ (if spec.modifier != 69 then timeNumber spec dg v else [timeText spec raw]), ChunkHashFree c := by
    intro dg v; split; exact timeNumber_hashFree _ _ _ false; exact hinv
  unfold timeConversion
  dsimp only
  split
  · exact htxt [37] rfl
  · split; exact hwords _ hwd; exact hinv
  · split; exact hwords _ hfwd; exact hinv
  · split; exact hwords _ hmn; exact hinv
  · split; exact hwords _ hmn; exact hinv
  · split; exact hwords _ hfmn; exact hinv
  · apply hnoAlt
    simp only [List.intercalate, List.intersperse, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact append_no_hash hwd (append_no_hash rfl (append_no_hash hmn (append_no_hash rfl
      (append_no_hash (hsp _) (append_no_hash rfl (append_no_hash hclock (append_no_hash rfl (decimal_no_hash _))))))))
  · exact timeNumber_hashFree _ _ _ false
  · exact hnoAlt _ hdate
  · exact hnoMod _ hdate
  · exact hnoEra _ _
  · split; exact hinv; exact timeNumber_hashFree _ _ _ true
  · apply hnoMod
    exact append_no_hash (append_no_hash (append_no_hash (append_no_hash (decimal_no_hash _) rfl) (htwo _)) rfl) (htwo _)
  · exact hnoEra _ _
  · exact hnoEra _ _
  · split; exact hinv; exact timeNumber_hashFree _ _ _ true
  · split; exact hinv; exact timeNumber_hashFree _ _ _ true
  · exact hnoEra _ _
  · exact hnoEra _ _
  · exact hnoEra _ _
  · exact htxt [10] rfl
  · intro c hc; simp at hc; subst hc; exact timeText_hashFree _ _ _ false hampm
  · intro c hc; simp at hc; subst hc; exact timeText_hashFree _ _ _ false hampm
  · exact htxt _ htime
  · apply htxt
    have hdrop : ((decimalPad 2 48 d.hour ++ [58] ++ decimalPad 2 48 d.minute ++ [58] ++ decimalPad 2 48 d.second).drop 2).contains 35 = false := by
      rw [contains_eq_false_iff_not_mem]
      intro hm
      exact (contains_eq_false_iff_not_mem.mp hclock) (List.mem_of_mem_drop hm)
    exact append_no_hash (append_no_hash (append_no_hash (htwo _) hdrop) rfl) hampm
  · exact hnoEra _ _
  · exact htxt _ (decimal_no_hash epoch)
  · exact hnoAlt _ hclock
  · exact htxt _ hclock
  · exact htxt [9] rfl
  · exact timeNumber_hashFree _ _ _ false
  · exact hnoEra _ _
  · exact hnoEra _ _
  · exact hnoEra _ _
  · exact hnoEra _ _
  · exact hnoEra _ _
  · exact hnoEra _ _
  · split; exact hinv; exact timeNumber_hashFree _ _ _ false
  · exact timeNumber_hashFree _ _ _ false
  · intro c hc; simp at hc; subst hc; exact timeText_hashFree _ _ _ false hz
  · intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | ht
    · exact timeText_hashFree _ _ false false (by split <;> simp)
    · exact timeNumber_hashFree _ _ _ false c ht
  · exact hinv

theorem strftimeChunks_hashFree (zone : TimeZone) (epoch : Int) (d : Calendar)
    (hz : (cString zone.abbreviation).contains 35 = false) :
    ∀ input : Bytes, input.contains 35 = false →
      ∀ c ∈ strftimeChunks zone epoch d input, ChunkHashFree c
  | [], _, _, hc => by simp [strftimeChunks] at hc
  | b :: rest, h, c, hc => by
    rw [strftimeChunks.eq_def] at hc
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    by_cases h37 : b = 37
    · subst h37
      dsimp only at hc
      rcases List.mem_append.mp hc with h1 | h2
      · apply timeConversion_hashFree zone epoch d _ _ _ hz _ c h1
        rw [contains_eq_false_iff_not_mem]
        intro hm
        simp only [List.mem_cons] at hm
        rcases hm with heq | htk
        · exact absurd heq (by decide)
        · exact (contains_eq_false_iff_not_mem.mp h.2) (List.mem_of_mem_take htk)
      · refine strftimeChunks_hashFree zone epoch d hz _ ?_ c h2
        rw [contains_eq_false_iff_not_mem]
        intro hm
        exact (contains_eq_false_iff_not_mem.mp h.2) (List.mem_of_mem_drop hm)
    · have hstep : strftimeChunks zone epoch d (b :: rest) =
          ⟨[b], 0, 32, []⟩ :: strftimeChunks zone epoch d rest := by
        rw [strftimeChunks.eq_def]
        simp
      have hc' : c ∈ ⟨[b], 0, 32, []⟩ :: strftimeChunks zone epoch d rest := by
        rw [← hstep]; rw [strftimeChunks.eq_def]; exact hc
      rcases List.mem_cons.mp hc' with rfl | htl
      · refine ⟨?_, by simp, rfl⟩
        simp [h.1]
      · exact strftimeChunks_hashFree zone epoch d hz rest h.2 c htl
termination_by input _ _ _ => input.length
decreasing_by all_goals simp <;> omega

theorem renderTime_hashFree (budget : Nat) :
    ∀ chunks : List TimeChunk, (∀ c ∈ chunks, ChunkHashFree c) →
      (renderTime budget chunks).1.contains 35 = false
  | [], _ => rfl
  | c :: cs, h => by
    unfold renderTime
    split
    · rfl
    · exact append_no_hash (chunk_render_no_hash (h c (by simp)))
        (renderTime_hashFree (budget - c.length) cs (fun x hx => h x (by simp [hx])))

theorem strftime_hashFree (zone : TimeZone) (epoch : Int) (budget : Nat) (input : Bytes)
    (hz : (cString zone.abbreviation).contains 35 = false)
    (hi : (cString input).contains 35 = false) :
    (strftime zone epoch budget input).1.contains 35 = false :=
  renderTime_hashFree budget _ (strftimeChunks_hashFree zone epoch _ hz (cString input) hi)

def isStatic (flags : Flags) (input : Bytes) : Bool :=
  !input.contains 0 && !input.contains 35 && (!flags.time || !input.contains 37)

theorem expandAt_static (sources : Given σ) (depth : Nat) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (input : Bytes)
    (hs : isStatic flags input = true) :
    expandAt sources (depth + 1) scope locals flags ancestors input = .ok input := by
  unfold isStatic at hs
  have h1 : (!input.contains 0 && !input.contains 35) = true ∧ (!flags.time || !input.contains 37) = true :=
    (Bool.and_eq_true _ _).mp hs
  have h2 : (!input.contains 0) = true ∧ (!input.contains 35) = true :=
    (Bool.and_eq_true _ _).mp h1.1
  have h0 : input.contains 0 = false := by cases h : input.contains 0 <;> simp_all
  have h35 : input.contains 35 = false := by cases h : input.contains 35 <;> simp_all
  have hcs : cString input = input := cString_of_no_zero h0
  have hnotime : (flags.time && (cString input).contains 37) = false := by
    rw [hcs]
    cases hf : flags.time <;> cases hc : input.contains 37 <;> simp_all
  rw [expandAt_admitted _ _ _ _ _ _ _ hnotime, hcs]
  exact scan_hashFree _ flags input none h35

theorem expandAt_hashFree (sources : Given σ) (depth : Nat) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (input : Bytes)
    (h35 : (cString input).contains 35 = false)
    (htime : (flags.time && (cString input).contains 37) = false ∨
      ∃ zone, sources.zone = some zone ∧ (cString zone.abbreviation).contains 35 = false) :
    ∃ out, expandAt sources (depth + 1) scope locals flags ancestors input = .ok out ∧
      out.length ≤ max (cString input).length 8191 := by
  rcases htime with hno | ⟨zone, hzone, habbr⟩
  · rw [expandAt_admitted _ _ _ _ _ _ _ hno]
    exact ⟨cString input, scan_hashFree _ flags (cString input) none h35, Nat.le_max_left _ _⟩
  · unfold expandAt
    obtain ⟨tp, htp, htp_len⟩ := timePass_total sources flags (cString input) zone hzone
    rw [htp]
    simp only [Bind.bind, Except.bind]
    have htp35 : tp.contains 35 = false := by
      rw [timePass_spec, hzone] at htp
      by_cases hact : (flags.time && (cString input).contains 37) = true
      · simp only [hact, ↓reduceIte, Except.ok.injEq] at htp
        subst htp
        split
        · exact strftime_hashFree zone sources.now 8191 (cString input) habbr
            (by rw [cString_of_no_zero (cString_no_zero input)]; exact h35)
        · rfl
      · have hactf : (flags.time && (cString input).contains 37) = false := by
          cases h : (flags.time && (cString input).contains 37) <;> simp_all
        simp only [hactf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at htp
        rw [← htp]
        exact h35
    refine ⟨tp, scan_hashFree _ flags tp none htp35, ?_⟩
    by_cases hact : (flags.time && (cString input).contains 37) = true
    · exact Nat.le_trans (htp_len hact) (Nat.le_max_right _ _)
    · have hactf : (flags.time && (cString input).contains 37) = false := by
        cases h : (flags.time && (cString input).contains 37) <;> simp_all
      rw [timePass_spec, hzone] at htp
      simp only [hactf, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at htp
      rw [← htp]
      exact Nat.le_max_left _ _

theorem strftimeChunks_append_no_percent (zone : TimeZone) (epoch : Int) (d : Calendar)
    (suf : Bytes) (hsuf : suf.contains 37 = false) :
    strftimeChunks zone epoch d suf = suf.map (fun b => ⟨[b], 0, 32, []⟩) := by
  induction suf with
  | nil => rw [strftimeChunks.eq_def]; rfl
  | cons b tl ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hsuf
    have hne : b ≠ 37 := Ne.symm hsuf.1
    have hstep : strftimeChunks zone epoch d (b :: tl) = ⟨[b], 0, 32, []⟩ :: strftimeChunks zone epoch d tl := by
      rw [strftimeChunks.eq_def]; simp
    rw [hstep, ih hsuf.2, List.map_cons]

theorem renderTime_append_true (budget : Nat) :
    ∀ (xs ys : List TimeChunk) (out : Bytes),
      renderTime budget (xs ++ ys) = (out, true) →
      ∃ out1 out2, renderTime budget xs = (out1, true) ∧
        renderTime (budget - out1.length) ys = (out2, true) ∧ out = out1 ++ out2
  | [], ys, out, h => ⟨[], out, rfl, by simpa using h, rfl⟩
  | x :: xs, ys, out, h => by
    rw [List.cons_append, renderTime] at h
    by_cases hov : x.length > budget
    · simp [hov] at h
    · simp only [hov, ↓reduceIte] at h
      cases hrec : renderTime (budget - x.length) (xs ++ ys) with
      | mk o ok =>
        rw [hrec] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨o1, o2, h1, h2, hcat⟩ := renderTime_append_true (budget - x.length) xs ys o hrec
        refine ⟨x.render ++ o1, o2, ?_, ?_, ?_⟩
        · rw [renderTime]; simp [hov, h1]
        · simp only [List.length_append, TimeChunk.render_length, Nat.sub_add_eq]
          exact h2
        · rw [hcat, List.append_assoc]

theorem renderTime_plain_bytes (budget : Nat) :
    ∀ (s : Bytes) (out : Bytes),
      renderTime budget (s.map fun b => ⟨[b], 0, 32, []⟩) = (out, true) → out = s
  | [], out, h => by simp [renderTime] at h; exact h
  | b :: tl, out, h => by
    simp only [List.map_cons, renderTime, TimeChunk.length, TimeChunk.render,
      List.length_nil, List.length_cons, Nat.max_eq_right (Nat.zero_le 1), Nat.zero_add,
      Nat.zero_sub, List.replicate_zero, List.nil_append] at h
    split at h
    · simp at h
    · cases hr : renderTime (budget - 1) (tl.map fun b => ⟨[b], 0, 32, []⟩) with
      | mk o ok =>
        rw [hr] at h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [renderTime_plain_bytes (budget - 1) tl o hr]
        rfl

theorem timeSpec_append_of_lt (pre suf : Bytes)
    (hfl : (pre.takeWhile timeFlag).length < pre.length)
    (hdig_not_all : ((pre.drop (pre.takeWhile timeFlag).length).takeWhile timeDigit).length <
        (pre.drop (pre.takeWhile timeFlag).length).length) :
    timeSpec (pre ++ suf) = timeSpec pre := by
  have htf : (pre ++ suf).takeWhile timeFlag = pre.takeWhile timeFlag :=
    takeWhile_append_of_lt timeFlag pre suf hfl
  have hdrop : (pre ++ suf).drop (pre.takeWhile timeFlag).length =
      pre.drop (pre.takeWhile timeFlag).length ++ suf :=
    List.drop_append_of_le_length (length_takeWhile_le _ _)
  have htd : (pre.drop (pre.takeWhile timeFlag).length ++ suf).takeWhile timeDigit =
      (pre.drop (pre.takeWhile timeFlag).length).takeWhile timeDigit :=
    takeWhile_append_of_lt timeDigit _ suf hdig_not_all
  have hcode : (pre.drop (pre.takeWhile timeFlag).length ++ suf)[
      ((pre.drop (pre.takeWhile timeFlag).length).takeWhile timeDigit).length]? =
      (pre.drop (pre.takeWhile timeFlag).length)[
        ((pre.drop (pre.takeWhile timeFlag).length).takeWhile timeDigit).length]? :=
    List.getElem?_append_left hdig_not_all
  unfold timeSpec
  dsimp only
  rw [htf, hdrop, htd, hcode]

def timeCleanPrefix (input : Bytes) : Bool :=
  match input with
  | [] => true
  | 35 :: _ => false
  | 37 :: rest =>
    let flags := rest.takeWhile timeFlag
    let afterFlags := rest.drop flags.length
    let digits := afterFlags.takeWhile timeDigit
    let parsed := timeSpec rest
    flags.length < rest.length && digits.length < afterFlags.length &&
      parsed.2 < rest.length && !(rest.take (parsed.2 + 1)).contains 35 &&
      timeCleanPrefix (rest.drop (parsed.2 + 1))
  | _ :: rest => timeCleanPrefix rest
termination_by input.length
decreasing_by all_goals simp <;> omega

theorem timeCleanPrefix_no_hash : ∀ input : Bytes, timeCleanPrefix input = true → input.contains 35 = false
  | [], _ => rfl
  | b :: rest, h => by
    by_cases h35 : b = 35
    · subst h35; rw [timeCleanPrefix.eq_def] at h; cases h
    · by_cases h37 : b = 37
      · subst h37
        rw [timeCleanPrefix.eq_def] at h
        dsimp only at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        have h2 := timeCleanPrefix_no_hash (rest.drop ((timeSpec rest).2 + 1)) h.2
        have hsplit : rest = rest.take ((timeSpec rest).2 + 1) ++ rest.drop ((timeSpec rest).2 + 1) :=
          (List.take_append_drop _ _).symm
        have hrest : rest.contains 35 = false := by
          rw [hsplit]
          exact append_no_hash h.1.2 h2
        rw [List.contains_cons, hrest]
        decide
      · have hstep : timeCleanPrefix (b :: rest) = timeCleanPrefix rest := by
          rw [timeCleanPrefix.eq_def]; simp
        rw [hstep] at h
        have hrest := timeCleanPrefix_no_hash rest h
        rw [List.contains_cons, hrest, Bool.or_false, beq_eq_false_iff_ne]
        exact Ne.symm h35
termination_by input => input.length
decreasing_by all_goals simp <;> omega

theorem strftimeChunks_37 (zone : TimeZone) (epoch : Int) (d : Calendar) (rest : Bytes) :
    strftimeChunks zone epoch d (37 :: rest) =
      let parsed := timeSpec rest
      let raw := 37 :: rest.take (parsed.2 + 1)
      timeConversion zone epoch d parsed.1 raw (rest[parsed.2]?.getD 0) ++
        strftimeChunks zone epoch d (rest.drop (parsed.2 + 1)) := by
  rw [strftimeChunks.eq_def]
  rfl

theorem strftimeChunks_append_clean (zone : TimeZone) (epoch : Int) (d : Calendar) :
    ∀ (pre suf : Bytes), timeCleanPrefix pre = true →
      strftimeChunks zone epoch d (pre ++ suf) =
        strftimeChunks zone epoch d pre ++ strftimeChunks zone epoch d suf
  | [], suf, _ => by
    rw [List.nil_append]
    have hnil : strftimeChunks zone epoch d [] = [] := by rw [strftimeChunks.eq_def]
    rw [hnil, List.nil_append]
  | b :: rest, suf, h => by
    by_cases h35 : b = 35
    · subst h35; rw [timeCleanPrefix.eq_def] at h; cases h
    · by_cases h37 : b = 37
      · subst h37
        rw [timeCleanPrefix.eq_def] at h
        dsimp only at h
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨hfl, hdl⟩, hplt⟩, _⟩, hrec⟩ := h
        have hsp := timeSpec_append_of_lt rest suf hfl hdl
        rw [List.cons_append, strftimeChunks_37, strftimeChunks_37 zone epoch d rest]
        dsimp only
        rw [hsp]
        have htake : (rest ++ suf).take ((timeSpec rest).2 + 1) = rest.take ((timeSpec rest).2 + 1) :=
          List.take_append_of_le_length (by omega)
        have hget : (rest ++ suf)[(timeSpec rest).2]? = rest[(timeSpec rest).2]? :=
          List.getElem?_append_left hplt
        have hdrop : (rest ++ suf).drop ((timeSpec rest).2 + 1) =
            rest.drop ((timeSpec rest).2 + 1) ++ suf :=
          List.drop_append_of_le_length (by omega)
        rw [htake, hget, hdrop, strftimeChunks_append_clean zone epoch d _ suf hrec, List.append_assoc]
      · have hstep : timeCleanPrefix (b :: rest) = timeCleanPrefix rest := by
          rw [timeCleanPrefix.eq_def]; simp
        rw [hstep] at h
        have hs1 : strftimeChunks zone epoch d (b :: (rest ++ suf)) =
            ⟨[b], 0, 32, []⟩ :: strftimeChunks zone epoch d (rest ++ suf) := by
          rw [strftimeChunks.eq_def]; simp
        have hs2 : strftimeChunks zone epoch d (b :: rest) =
            ⟨[b], 0, 32, []⟩ :: strftimeChunks zone epoch d rest := by
          rw [strftimeChunks.eq_def]; simp
        rw [List.cons_append, hs1, hs2, strftimeChunks_append_clean zone epoch d rest suf h, List.cons_append]
termination_by pre _ _ => pre.length
decreasing_by all_goals simp <;> omega

def timeSeparatedClean (input : Bytes) : Bool :=
  let pre := input.takeWhile (· != 35)
  let suf := input.drop pre.length
  timeCleanPrefix pre && !suf.contains 37

theorem timePass_separated_scan (sources : Given σ) (flags : Flags) (input : Bytes)
    (zone : TimeZone) (hzone : sources.zone = some zone)
    (habbr : (cString zone.abbreviation).contains 35 = false)
    (hsep : timeSeparatedClean (cString input) = true)
    (replacer : Bytes → Except Reason (Option Bytes))
    (hsuf_ok : ∃ out, scan replacer flags (cString input) none = .ok out ∧
      ∀ B, (∀ out', scan replacer flags (cString input) none = .ok out' → out'.length ≤ B) → out.length ≤ B) :
    ∃ out, (do
      let tp ← timePass sources flags (cString input)
      scan replacer flags tp none) = .ok out ∧
      (∀ B, (∀ s_out, scan replacer flags (cString input) none = .ok s_out → s_out.length ≤ B) →
        out.length ≤ 8191 + B) := by
  let pre := (cString input).takeWhile (· != 35)
  let suf := (cString input).drop pre.length
  have hcs_eq : cString input = pre ++ suf := (takeWhile_append_drop_len (· != 35) (cString input)).symm
  unfold timeSeparatedClean at hsep
  dsimp only at hsep
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hsep
  obtain ⟨hclean, hsuf37⟩ := hsep
  have hpre35 : pre.contains 35 = false := timeCleanPrefix_no_hash pre hclean
  obtain ⟨s_out, hs_out, _⟩ := hsuf_ok
  rw [hcs_eq, scan_append_hashFree replacer flags pre suf none hpre35] at hs_out
  cases hsc_suf : scan replacer flags suf none with
  | error e => simp [hsc_suf, Except.map] at hs_out
  | ok suf_out =>
    simp only [hsc_suf, Except.map, Except.ok.injEq] at hs_out
    rw [timePass_spec, hzone]
    by_cases hact : (flags.time && (cString input).contains 37) = true
    · simp only [hact, ↓reduceIte, Bind.bind, Except.bind]
      by_cases hok : (calendarValid (calendar (sources.now + zone.offset)) &&
          (strftime zone sources.now 8191 (cString input)).2) = true
      · simp only [hok, ↓reduceIte]
        have hcomp : (strftime zone sources.now 8191 (cString input)).2 = true := (Bool.and_eq_true _ _).mp hok |>.2
        unfold strftime at hcomp ⊢
        dsimp only at hcomp ⊢
        have hcs_id : cString (cString input) = cString input := cString_of_no_zero (cString_no_zero input)
        rw [hcs_id, hcs_eq, strftimeChunks_append_clean zone sources.now _ pre suf hclean,
          strftimeChunks_append_no_percent zone sources.now _ suf hsuf37] at hcomp ⊢
        cases hrt : renderTime 8191
            (strftimeChunks zone sources.now (calendar (sources.now + zone.offset)) pre ++
              suf.map fun b => ⟨[b], 0, 32, []⟩) with
        | mk rendered flag =>
          rw [hrt] at hcomp
          dsimp only at hcomp
          subst hcomp
          obtain ⟨o1, o2, h1, h2, hcat⟩ := renderTime_append_true 8191 _ _ rendered hrt
          have ho2 : o2 = suf := renderTime_plain_bytes _ suf o2 h2
          subst ho2
          have ho1_35 : o1.contains 35 = false := by
            have := renderTime_hashFree 8191 (strftimeChunks zone sources.now (calendar (sources.now + zone.offset)) pre)
              (strftimeChunks_hashFree zone sources.now _ habbr pre hpre35)
            rw [h1] at this
            exact this
          have ho1_len : o1.length ≤ 8191 := by
            have := renderTime_bounded 8191 (strftimeChunks zone sources.now (calendar (sources.now + zone.offset)) pre)
            rw [h1] at this
            exact this
          rw [hcat, scan_append_hashFree replacer flags o1 suf none ho1_35, hsc_suf]
          refine ⟨o1 ++ suf_out, rfl, fun B hB => ?_⟩
          have hsB := hB (pre ++ suf_out) (by rw [scan_append_hashFree _ _ _ _ _ hpre35, hsc_suf]; rfl)
          simp only [List.length_append] at hsB ⊢
          omega
      · have hokf : (calendarValid (calendar (sources.now + zone.offset)) &&
            (strftime zone sources.now 8191 (cString input)).2) = false := by
          cases h : (calendarValid (calendar (sources.now + zone.offset)) &&
            (strftime zone sources.now 8191 (cString input)).2) <;> simp_all
        simp only [hokf, Bool.false_eq_true, ↓reduceIte]
        exact ⟨[], by rw [scan.eq_def], fun _ _ => Nat.zero_le _⟩
    · have hactf : (flags.time && (cString input).contains 37) = false := by
        cases h : (flags.time && (cString input).contains 37) <;> simp_all
      simp only [hactf, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
      rw [hcs_eq, scan_append_hashFree replacer flags pre suf none hpre35, hsc_suf]
      refine ⟨pre ++ suf_out, rfl, fun B hB => ?_⟩
      have hsB := hB (pre ++ suf_out) rfl
      omega

def parseModifiersSyntax (input : Bytes) : List Modifier × Option (List Modifier × Bytes) :=
  match input with
  | [] => ([], none)
  | first :: tail =>
    match modifierPass first tail with
    | .done body => ([], some ([], body))
    | .invalid => ([], none)
    | .step modifier extra =>
      let (steps, remaining) := parseModifiersSyntax (tail.drop extra)
      (modifier :: steps, remaining.map fun (mods, body) => (modifier :: mods, body))
termination_by input.length
decreasing_by simp; omega

inductive EvalModList (eval : Bytes → Result) : List Modifier → List Modifier → Prop where
  | nil : EvalModList eval [] []
  | cons {name : Bytes} {rawArgs evalArgs : List Bytes} {ms ms' : List Modifier} :
      rawArgs.mapM (fun a => eval (unescape 0 a)) = .ok evalArgs →
      EvalModList eval ms ms' →
      EvalModList eval (⟨name, rawArgs⟩ :: ms) (⟨name, evalArgs⟩ :: ms')

theorem mapM_except_of_forall {α β : Type} (f : α → Except Reason β) :
    ∀ xs : List α, (∀ x ∈ xs, ∃ y, f x = .ok y) → ∃ ys, xs.mapM f = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨ys, hys⟩ := mapM_except_of_forall f xs (fun a ha => h a (by simp [ha]))
    exact ⟨y :: ys, by simp [hy, hys, Bind.bind, Except.bind, Pure.pure, Except.pure]⟩

theorem mapM_except_length {α β : Type} (f : α → Except Reason β) :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → ys.length = xs.length
  | [], ys, h => by simp [Pure.pure, Except.pure] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | error e => simp [hx, Bind.bind, Except.bind] at h
    | ok y =>
      simp only [hx, Bind.bind, Except.bind] at h
      cases hxs : xs.mapM f with
      | error e => simp [hxs] at h
      | ok yt =>
        simp only [hxs, Pure.pure, Except.pure, Except.ok.injEq] at h
        subst h
        simp only [List.length_cons, mapM_except_length f hxs]

theorem mapM_except_getElem? {α β : Type} (f : α → Except Reason β) :
    ∀ {xs : List α} {ys : List β} (i : Nat),
      xs.mapM f = .ok ys →
      ∀ x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = .ok y
  | [], _, _, _, _, h => by cases h
  | x :: xs, ys, i, hm, a, ha => by
    simp only [List.mapM_cons] at hm
    cases hx : f x with
    | error e => simp [hx, Bind.bind, Except.bind] at hm
    | ok y =>
      simp only [hx, Bind.bind, Except.bind] at hm
      cases hxs : xs.mapM f with
      | error e => simp [hxs] at hm
      | ok yt =>
        simp only [hxs, Pure.pure, Except.pure, Except.ok.injEq] at hm
        subst hm
        cases i with
        | zero =>
          simp at ha; subst ha
          exact ⟨y, rfl, hx⟩
        | succ i' =>
          exact mapM_except_getElem? f i' hxs a ha

theorem parseModifiers_of_syntax (eval : Bytes → Result) :
    ∀ (input : Bytes),
      (∀ m ∈ (parseModifiersSyntax input).1, ∀ a ∈ m.args, ∃ v, eval (unescape 0 a) = .ok v) →
      match (parseModifiersSyntax input).2 with
      | none => parseModifiers eval input = .ok none
      | some (mods, body) =>
        ∃ mods', parseModifiers eval input = .ok (some (mods', body)) ∧ EvalModList eval mods mods'
  | [], _ => by rw [parseModifiersSyntax.eq_def, parseModifiers.eq_def]
  | first :: tail, hargs => by
    rw [parseModifiersSyntax.eq_def] at hargs ⊢
    rw [parseModifiers.eq_def]
    cases hp : modifierPass first tail with
    | done body => simp only [hp]; exact ⟨[], rfl, .nil⟩
    | invalid => simp only [hp]
    | step modifier extra =>
      simp only [hp] at hargs ⊢
      obtain ⟨eArgs, heArgs⟩ := mapM_except_of_forall (fun a => eval (unescape 0 a)) modifier.args
        (fun a ha => hargs modifier (by simp) a ha)
      have ih := parseModifiers_of_syntax eval (tail.drop extra)
        (fun m hm a ha => hargs m (by simp [hm]) a ha)
      simp only [heArgs, Bind.bind, Except.bind]
      cases hrem : (parseModifiersSyntax (tail.drop extra)).2 with
      | none =>
        rw [hrem] at ih
        simp only [ih, Option.map_none, Pure.pure, Except.pure]
      | some pair =>
        obtain ⟨mods, body⟩ := pair
        rw [hrem] at ih
        obtain ⟨mods', hpm, hev⟩ := ih
        simp only [hpm, Option.map_some, Pure.pure, Except.pure]
        exact ⟨⟨modifier.name, eArgs⟩ :: mods', rfl, .cons heArgs hev⟩
termination_by input _ => input.length
decreasing_by simp; omega

theorem parseModifiersSyntax_sub :
    ∀ (input : Bytes) (mods : List Modifier) (body : Bytes),
      (parseModifiersSyntax input).2 = some (mods, body) →
      (parseModifiersSyntax input).1 = mods
  | [], _, _, h => by rw [parseModifiersSyntax.eq_def] at h; cases h
  | first :: tail, mods, body, h => by
    rw [parseModifiersSyntax.eq_def] at h ⊢
    cases hp : modifierPass first tail with
    | done b =>
      simp only [hp, Option.some.injEq, Prod.mk.injEq] at h ⊢
      exact h.1
    | invalid => simp [hp] at h
    | step m extra =>
      simp only [hp] at h ⊢
      cases hrem : (parseModifiersSyntax (tail.drop extra)).2 with
      | none => simp [hrem] at h
      | some pair =>
        obtain ⟨ms, b⟩ := pair
        simp only [hrem, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact congrArg (m :: ·) (parseModifiersSyntax_sub (tail.drop extra) ms b hrem)
termination_by input _ _ _ => input.length
decreasing_by simp; omega

theorem alias_length_le (b : UInt8) : (alias b).elim 0 List.length ≤ 12 := by
  have hall : (List.range 256).all (fun n => (alias (UInt8.ofNat n)).elim 0 List.length ≤ 12) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall b.toNat (List.mem_range.mpr b.toNat_lt)
  have hof : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [hof] at hmem
  exact decide_eq_true_eq.mp hmem

theorem hashes_length_le (tail : Bytes) (bound : Option Nat) :
    match hashes tail bound with
    | .stop out => out.length ≤ tail.length + 1
    | .next out extra _ => out.length + (tail.drop extra).length ≤ tail.length + 1
    | .key key _ _ => key.length ≤ max 12 tail.length := by
  have htw : (tail.takeWhile (· == 35)).length ≤ tail.length := length_takeWhile_le _ tail
  cases hd : tail.drop ((tail.takeWhile (· == 35)).length + 1 - 1) with
  | nil =>
    have hhs : hashes tail bound = .stop (List.replicate (((tail.takeWhile (· == 35)).length + 1) / 2) 35) := by
      unfold hashes; dsimp only; rw [hd]
    rw [hhs]
    simp only [List.length_replicate]
    omega
  | cons b rest =>
    have hdl : tail.length - ((tail.takeWhile (· == 35)).length + 1 - 1) = rest.length + 1 := by
      have := congrArg List.length hd
      simpa [List.length_drop] using this
    by_cases h91 : b = 91
    · subst h91
      have hhs : hashes tail bound =
          .next (List.replicate ((tail.takeWhile (· == 35)).length + 1) 35 ++ [91])
            ((tail.takeWhile (· == 35)).length + 1)
            ((seek [93] 0 (35 :: tail)).map (tail.length + 1 - ·)) := by
        unfold hashes; dsimp only; rw [hd]; rfl
      rw [hhs]
      simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
        List.length_drop]
      omega
    · have hne : ∀ st, b :: rest ≠ 91 :: st := fun _ h => h91 (List.cons.inj h).1
      have hhs : hashes tail bound =
          .next (List.replicate (((tail.takeWhile (· == 35)).length + 1) / 2) 35)
            (((tail.takeWhile (· == 35)).length + 1) - 1 - ((tail.takeWhile (· == 35)).length + 1) % 2) bound := by
        unfold hashes; dsimp only; rw [hd]
        split
        · rename_i heq; cases heq
        · rename_i st heq; exact absurd heq (hne st)
        · rfl
      rw [hhs]
      simp only [List.length_replicate, List.length_drop]
      omega

theorem scanStep_length_le (flags : Flags) (bound : Option Nat) (first : UInt8) (tail : Bytes)
    (step : ScanStep) (h : scanStep flags bound first tail = .ok step) :
    match step with
    | .stop out => out.length ≤ tail.length + 1
    | .next out extra _ => out.length + (tail.drop extra).length ≤ tail.length + 1
    | .key key _ _ => key.length ≤ max 12 tail.length := by
  unfold scanStep at h
  by_cases h35 : first = 35
  · subst h35
    simp only [beq_self_eq_true, ↓reduceIte] at h
    unfold hashStep at h
    cases tail with
    | nil =>
      simp only [Except.ok.injEq] at h; subst h; simp
    | cons b after =>
      by_cases hb40 : b = 40
      · subst hb40
        dsimp only at h
        cases hsk : seekJob 1 after with
        | none => simp only [hsk, Except.ok.injEq] at h; subst h; simp
        | some idx =>
          simp only [hsk] at h
          by_cases hnj : flags.noJobs = true
          · simp only [hnj, ↓reduceIte, Except.ok.injEq] at h
            subst h
            simp only [List.length_nil, List.length_drop, List.length_cons]
            omega
          · simp only [hnj] at h; cases h
      · by_cases hb123 : b = 123
        · subst hb123
          dsimp only at h
          cases hsk : seek [125] 0 (35 :: 123 :: after) with
          | none => simp only [hsk, Except.ok.injEq] at h; subst h; simp
          | some idx =>
            simp only [hsk, Except.ok.injEq] at h
            subst h
            simp only [List.length_take, List.length_cons]
            omega
        · by_cases hb91 : b = 91
          · subst hb91
            injection h with hstep
            have hle := hashes_length_le (91 :: after) bound
            rw [hstep] at hle
            cases step <;> exact hle
          · by_cases hb35 : b = 35
            · subst hb35
              injection h with hstep
              have hle := hashes_length_le (35 :: after) bound
              rw [hstep] at hle
              cases step <;> exact hle
            · by_cases hb44 : b = 44
              · subst hb44
                simp only [Except.ok.injEq] at h; subst h
                simp only [List.length_cons, List.length_nil, List.length_drop]
                omega
              · by_cases hb125 : b = 125
                · subst hb125
                  simp only [Except.ok.injEq] at h; subst h
                  simp only [List.length_cons, List.length_nil, List.length_drop]
                  omega
                · have hstep_eq : hashStep flags bound (b :: after) =
                      match (if bound.all (after.length < ·) then alias b else none) with
                      | some name => .ok (.key name 1 bound)
                      | none => .ok (.next [35, b] 1 bound) := by
                    unfold hashStep
                    split
                    · rename_i heq; cases heq
                    · rename_i _ heq; exact absurd (List.cons.inj heq).1 hb40
                    · rename_i _ heq; exact absurd (List.cons.inj heq).1 hb123
                    · rename_i _ heq; exact absurd (List.cons.inj heq).1 hb91
                    · rename_i _ heq; exact absurd (List.cons.inj heq).1 hb35
                    · rename_i _ heq; exact absurd (List.cons.inj heq).1 hb44
                    · rename_i _ heq; exact absurd (List.cons.inj heq).1 hb125
                    · rename_i next af heq
                      injection heq with h1 h2
                      subst h1 h2
                      rfl
                  change hashStep flags bound (b :: after) = .ok step at h
                  rw [hstep_eq] at h
                  cases hal : (if bound.all (after.length < ·) then alias b else none) with
                  | none =>
                    simp only [hal, Except.ok.injEq] at h; subst h
                    simp only [List.length_cons, List.length_nil, List.length_drop]
                    omega
                  | some name =>
                    simp only [hal, Except.ok.injEq] at h; subst h
                    have hle : name.length ≤ 12 := by
                      split at hal
                      · have := alias_length_le b
                        rw [hal] at this
                        exact this
                      · cases hal
                    omega
  · have hne : (first == 35) = false := beq_false_of_ne h35
    simp only [hne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
    subst h
    simp only [List.length_cons, List.length_nil, List.drop_zero]
    omega

theorem scan_keys_total_bound (replaceKey : Bytes → Except Reason (Option Bytes)) (flags : Flags)
    (keyBound : Bytes → Nat) :
    ∀ (input : Bytes) (bound : Option Nat) (keys : List Bytes),
      scanKeys flags input bound = some keys →
      (∀ key ∈ keys, ∃ value, replaceKey key = .ok value ∧ value.elim 0 List.length ≤ keyBound key) →
      ∃ value, scan replaceKey flags input bound = .ok value ∧
        value.length ≤ input.length + (keys.map keyBound).sum
  | [], _, keys, scanned, _ => by
    rw [scanKeys.eq_def] at scanned
    injection scanned with hk; subst hk
    exact ⟨[], by rw [scan.eq_def], Nat.zero_le _⟩
  | b :: tail, bound, keys, scanned, lookup => by
    rw [scanKeys.eq_def] at scanned
    rw [scan.eq_def]
    cases step : scanStep flags bound b tail with
    | error reason => simp [step] at scanned
    | ok action =>
      have hsl := scanStep_length_le flags bound b tail action step
      cases action with
      | stop out =>
        simp only [step, Option.some.injEq] at scanned
        subst scanned
        refine ⟨out, by simp [step], ?_⟩
        simp only [List.length_cons, List.map_nil, List.sum_nil, Nat.add_zero]
        exact hsl
      | next out extra nextBound =>
        have hit : scanKeys flags (tail.drop extra) nextBound = some keys := by simpa [step] using scanned
        obtain ⟨rest, restEq, hlen⟩ :=
          scan_keys_total_bound replaceKey flags keyBound (tail.drop extra) nextBound keys hit lookup
        refine ⟨out ++ rest, by simp [step, restEq, Except.map], ?_⟩
        simp only [List.length_append, List.length_cons] at hsl hlen ⊢
        omega
      | key key extra nextBound =>
        cases hs : scanKeys flags (tail.drop extra) nextBound with
        | none => simp [step, hs] at scanned
        | some keys' =>
          have allKeys : key :: keys' = keys := by simpa [step, hs] using scanned
          subst keys
          obtain ⟨answer, hv, hbl⟩ := lookup key (by simp)
          cases answer with
          | none => exact ⟨[], by simp [step, hv], Nat.zero_le _⟩
          | some out =>
            obtain ⟨rest, restEq, hlen⟩ :=
              scan_keys_total_bound replaceKey flags keyBound (tail.drop extra) nextBound keys' hs
                (fun k hk => lookup k (by simp [hk]))
            refine ⟨out ++ rest, by simp [step, hv, restEq, Except.map], ?_⟩
            simp only [Option.elim] at hbl
            simp only [List.length_append, List.length_cons, List.map_cons, List.sum_cons,
              List.length_drop] at hlen ⊢
            omega
termination_by input _ _ _ _ => input.length
decreasing_by all_goals simp <;> omega

theorem scanKeys_stats (flags : Flags) :
    ∀ (input : Bytes) (bound : Option Nat) (keys : List Bytes),
      scanKeys flags input bound = some keys →
      keys.length ≤ input.length ∧ ∀ k ∈ keys, k.length ≤ max 12 input.length
  | [], _, keys, h => by
    rw [scanKeys.eq_def] at h
    injection h with hk; subst hk
    exact ⟨Nat.le_refl 0, fun _ hm => by cases hm⟩
  | b :: tail, bound, keys, h => by
    rw [scanKeys.eq_def] at h
    cases step : scanStep flags bound b tail with
    | error _ => simp [step] at h
    | ok action =>
      have hsl := scanStep_length_le flags bound b tail action step
      cases action with
      | stop _ =>
        simp only [step, Option.some.injEq] at h; subst h
        exact ⟨Nat.zero_le _, fun _ hm => by cases hm⟩
      | next _ extra nextBound =>
        have hit : scanKeys flags (tail.drop extra) nextBound = some keys := by simpa [step] using h
        obtain ⟨hl, hk⟩ := scanKeys_stats flags (tail.drop extra) nextBound keys hit
        simp only [List.length_drop, List.length_cons] at hl hk ⊢
        exact ⟨by omega, fun k hm => Nat.le_trans (hk k hm) (by omega)⟩
      | key key extra nextBound =>
        cases hs : scanKeys flags (tail.drop extra) nextBound with
        | none => simp [step, hs] at h
        | some keys' =>
          have allKeys : key :: keys' = keys := by simpa [step, hs] using h
          subst keys
          obtain ⟨hl, hk⟩ := scanKeys_stats flags (tail.drop extra) nextBound keys' hs
          simp only [List.length_drop, List.length_cons] at hl hk hsl ⊢
          refine ⟨by omega, fun k hm => ?_⟩
          rcases List.mem_cons.mp hm with rfl | htl
          · omega
          · exact Nat.le_trans (hk k htl) (by omega)
termination_by input _ _ _ => input.length
decreasing_by all_goals simp <;> omega

theorem cString_quoteStyle : ∀ s : Bytes, cString (quoteStyle s) = quoteStyle (cString s)
  | [] => rfl
  | b :: rest => by
    by_cases h0 : b = 0
    · subst h0
      simp [cString, quoteStyle]
    · have hne0 : (b != 0) = true := by simp [h0]
      have h35ne0 : ((35 : UInt8) != 0) = true := by decide
      by_cases h35 : b = 35
      · subst h35
        unfold cString quoteStyle
        simp only [List.flatMap_cons, ↓reduceIte, List.takeWhile_cons, h35ne0]
        exact congrArg (35 :: 35 :: ·) (cString_quoteStyle rest)
      · have hne35 : (b == 35) = false := beq_false_of_ne h35
        unfold cString quoteStyle
        simp only [List.takeWhile_cons, hne0, List.flatMap_cons, hne35, Bool.false_eq_true,
          ↓reduceIte, List.cons_append, List.nil_append]
        exact congrArg (b :: ·) (cString_quoteStyle rest)

theorem expandAt_quoteStyle_total_bound (sources : Given σ) (depth : Nat) (scope : σ)
    (locals : Locals) (flags : Flags) (ancestors : List LoopKind) (s : Bytes)
    (hnotime : (flags.time && (cString (quoteStyle s)).contains 37) = false) :
    ∃ out, expandAt sources (depth + 1) scope locals flags ancestors (quoteStyle s) = .ok out ∧
      out.length ≤ 2 * s.length := by
  rw [expandAt_admitted _ _ _ _ _ _ _ hnotime, cString_quoteStyle]
  obtain ⟨out, hout, hlen⟩ := scan_quoteStyle_total_bound
    (replace sources (expandAt sources depth) scope locals flags ancestors) flags (cString s) none
  refine ⟨out, hout, ?_⟩
  have h1 := quoteStyle_length_le (cString s)
  have h2 := cString_length_le s
  omega

theorem scan_single_byte_total_bound (replacer : Bytes → Except Reason (Option Bytes))
    (flags : Flags) (b : UInt8) (bound : Option Nat) :
    ∃ out, scan replacer flags [b] bound = .ok out ∧ out.length ≤ 1 := by
  rw [scan.eq_def]
  by_cases h35 : b = 35
  · subst h35
    refine ⟨[], ?_, Nat.zero_le _⟩
    simp [scanStep, hashStep]
  · have hne : (b == 35) = false := beq_false_of_ne h35
    refine ⟨[b], ?_, Nat.le_refl 1⟩
    simp only [scanStep, hne, Bool.false_eq_true, ↓reduceIte, List.drop_zero]
    rw [scan.eq_def]
    rfl

theorem expandAt_single_byte_total_bound (sources : Given σ) (depth : Nat) (scope : σ)
    (locals : Locals) (flags : Flags) (ancestors : List LoopKind) (s : Bytes)
    (hs : s.length ≤ 1)
    (htime : flags.time = false ∨
      ∃ zone, sources.zone = some zone ∧ (cString zone.abbreviation).contains 35 = false) :
    ∃ out, expandAt sources (depth + 1) scope locals flags ancestors s = .ok out ∧
      out.length ≤ max 1 8191 := by
  cases hcs : cString s with
  | nil =>
    have hnotime : (flags.time && (cString s).contains 37) = false := by rw [hcs]; simp
    rw [expandAt_admitted _ _ _ _ _ _ _ hnotime, hcs]
    exact ⟨[], by rw [scan.eq_def], Nat.zero_le _⟩
  | cons b tl =>
    have htl : tl = [] := by
      have hlen := cString_length_le s
      rw [hcs] at hlen
      cases tl with
      | nil => rfl
      | cons _ _ => simp only [List.length_cons] at hlen; omega
    subst htl
    by_cases h35 : b = 35
    · subst h35
      have hnotime : (flags.time && (cString s).contains 37) = false := by rw [hcs]; simp
      rw [expandAt_admitted _ _ _ _ _ _ _ hnotime, hcs]
      obtain ⟨out, hout, hlen⟩ := scan_single_byte_total_bound _ flags 35 none
      exact ⟨out, hout, by omega⟩
    · have hb35 : (cString s).contains 35 = false := by
        rw [hcs]; simp [Ne.symm h35]
      have htm : (flags.time && (cString s).contains 37) = false ∨
          ∃ zone, sources.zone = some zone ∧ (cString zone.abbreviation).contains 35 = false := by
        rcases htime with hf | hz
        · exact Or.inl (by simp [hf])
        · exact Or.inr hz
      obtain ⟨out, hout, hlen⟩ := expandAt_hashFree sources depth scope locals flags ancestors s hb35 htm
      have hcl : (cString s).length ≤ 1 := Nat.le_trans (cString_length_le s) hs
      exact ⟨out, hout, by omega⟩

theorem boolean_no_hash (b : Bool) : (boolean b).contains 35 = false := by
  cases b <;> decide

theorem intercalate_no_hash (sep : Bytes) (hsep : sep.contains 35 = false) :
    ∀ xs : List Bytes, (∀ x ∈ xs, x.contains 35 = false) → (List.intercalate sep xs).contains 35 = false
  | [], _ => rfl
  | [x], hx => by simpa [List.intercalate, List.intersperse] using hx x (by simp)
  | x :: y :: rest, hx => by
    have hstep : List.intercalate sep (x :: y :: rest) = x ++ sep ++ List.intercalate sep (y :: rest) := by
      simp [List.intercalate, List.intersperse, List.append_assoc]
    rw [hstep]
    exact append_no_hash (append_no_hash (hx x (by simp)) hsep)
      (intercalate_no_hash sep hsep (y :: rest) (fun a ha => hx a (by simp [ha])))

theorem cons_no_hash {b : UInt8} {rest : Bytes} (hb : b ≠ 35) (h : rest.contains 35 = false) :
    (b :: rest).contains 35 = false := by
  rw [List.contains_cons, h, Bool.or_false, beq_eq_false_iff_ne]
  exact Ne.symm hb

theorem toSgr_no_hash (theme : Nat → Option Int) (bg : Bool) (input : Bytes) :
    (toSgr theme bg input).contains 35 = false := by
  unfold toSgr
  dsimp only [Id.run, Pure.pure]
  split
  · rfl
  · cases Tmuxspec.Options.colourFromString Tmuxspec.Options.colourNames input with
    | none => rfl
    | some val =>
      let v : Int := if Tmuxspec.Options.Colour.hasFlag val Tmuxspec.Options.Colour.themeFlag then
          (theme (val % 256).toNat).getD (#[0, 7, 7, 0, 2, 3, 1, 4, 6, 5][(val % 256).toNat]?.getD 8)
        else val
      let off : Int := if bg then 40 else 30
      let ps : List Int := if v == 8 || v == 9 then [off + 9]
        else if Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.rgbFlag then
          [off + 8, 2, v / 65536 % 256, v / 256 % 256, v % 256]
        else if Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.indexedFlag then [off + 8, 5, v % 256]
        else if 0 ≤ v && v ≤ 7 then [off + v]
        else if 90 ≤ v && v ≤ 97 then [off + v - 30]
        else []
      change (if ps.isEmpty then [] else [27, 91] ++ List.intercalate [59] (ps.map decimal) ++ [109]).contains 35 = false
      split
      · rfl
      · refine append_no_hash (append_no_hash (show ([27, 91] : Bytes).contains 35 = false by decide) ?_)
          (show ([109] : Bytes).contains 35 = false by decide)
        refine intercalate_no_hash [59] (by decide) _ ?_
        intro x hx
        obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
        exact decimal_no_hash p

theorem themeColourToString_tail_no_hash (i : Nat) (hi : i < 256) :
    (Tmuxspec.Options.colourToString (Tmuxspec.Options.Colour.themeFlag + Int.ofNat i)).tail.contains 35 = false := by
  have hall : (List.range 256).all (fun n =>
      !(Tmuxspec.Options.colourToString (Tmuxspec.Options.Colour.themeFlag + Int.ofNat n)).tail.contains 35) = true := by
    decide +kernel
  have hmem := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  cases h : (Tmuxspec.Options.colourToString (Tmuxspec.Options.Colour.themeFlag + Int.ofNat i)).tail.contains 35 <;> simp_all

theorem rgbDigits_no_hash (v : Nat) (hv : v < 0x1000000) :
    ((Tmuxspec.Options.Colour.rgbDigits v).map Tmuxspec.Options.Colour.printHexDigit).contains 35 = false := by
  have hhex : ∀ n < 16, Tmuxspec.Options.Colour.printHexDigit n ≠ 35 := by
    have hall : (List.range 16).all (fun n => Tmuxspec.Options.Colour.printHexDigit n != 35) = true := by
      decide +kernel
    intro n hn
    have hmem := List.all_eq_true.mp hall n (List.mem_range.mpr hn)
    simpa using hmem
  have hlt : ∀ d ∈ Tmuxspec.Options.Colour.rgbDigits v, d < 16 := by
    unfold Tmuxspec.Options.Colour.rgbDigits
    intro d hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [contains_eq_false_iff_not_mem]
  intro hm
  obtain ⟨d, hd, hpd⟩ := List.mem_map.mp hm
  exact hhex d (hlt d hd) hpd

theorem rgbColourToString_tail_no_hash (v : Int)
    (hrgb : Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.rgbFlag = true) :
    (Tmuxspec.Options.colourToString v).tail.contains 35 = false := by
  by_cases hm1 : v = -1
  · subst hm1; decide +kernel
  · have hm1f : (v == -1) = false := beq_false_of_ne hm1
    by_cases hth : Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.themeFlag = true
    · have hi_lt : (v % 256).toNat < 256 := by omega
      have hsame : Tmuxspec.Options.colourToString v =
          Tmuxspec.Options.colourToString (Tmuxspec.Options.Colour.themeFlag + Int.ofNat (v % 256).toNat) := by
        have hne' : (Tmuxspec.Options.Colour.themeFlag + Int.ofNat (v % 256).toNat == -1) = false := by
          unfold Tmuxspec.Options.Colour.themeFlag; simp; omega
        have hth' : Tmuxspec.Options.Colour.hasFlag (Tmuxspec.Options.Colour.themeFlag + Int.ofNat (v % 256).toNat)
            Tmuxspec.Options.Colour.themeFlag = true := by
          unfold Tmuxspec.Options.Colour.hasFlag Tmuxspec.Options.Colour.themeFlag
          simp only [decide_eq_true_eq]
          have hlo : (0 : Int) ≤ Int.ofNat (v % 256).toNat := Int.natCast_nonneg _
          have hhi : Int.ofNat (v % 256).toNat < 256 := Int.ofNat_lt.mpr hi_lt
          omega
        have hmod' : ((Tmuxspec.Options.Colour.themeFlag + Int.ofNat (v % 256).toNat) % 256).toNat = (v % 256).toNat := by
          unfold Tmuxspec.Options.Colour.themeFlag
          have hlo : (0 : Int) ≤ Int.ofNat (v % 256).toNat := Int.natCast_nonneg _
          have hhi : Int.ofNat (v % 256).toNat < 256 := Int.ofNat_lt.mpr hi_lt
          have hrem : (67108864 + Int.ofNat (v % 256).toNat) % 256 = Int.ofNat (v % 256).toNat := by omega
          rw [hrem]; rfl
        unfold Tmuxspec.Options.colourToString
        simp only [hm1f, hne', Bool.false_eq_true, ↓reduceIte, hth, hth', hmod']
      rw [hsame]
      exact themeColourToString_tail_no_hash _ hi_lt
    · have hthf : Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.themeFlag = false := by
        cases h : Tmuxspec.Options.Colour.hasFlag v Tmuxspec.Options.Colour.themeFlag <;> simp_all
      unfold Tmuxspec.Options.colourToString
      simp only [hm1f, hthf, Bool.false_eq_true, ↓reduceIte, hrgb, List.tail_cons]
      exact rgbDigits_no_hash (v % 0x1000000).toNat (by omega)

theorem forceRgb_no_hash (c : Int) : (forceRgb c).contains 35 = false := by
  unfold forceRgb
  by_cases h1 : Tmuxspec.Options.Colour.hasFlag c Tmuxspec.Options.Colour.rgbFlag = true
  · simp only [h1, ↓reduceIte, Option.map_some, Option.getD_some]
    exact rgbColourToString_tail_no_hash c h1
  · have h1f : Tmuxspec.Options.Colour.hasFlag c Tmuxspec.Options.Colour.rgbFlag = false := by
      cases h : Tmuxspec.Options.Colour.hasFlag c Tmuxspec.Options.Colour.rgbFlag <;> simp_all
    simp only [h1f, Bool.false_eq_true, ↓reduceIte]
    have hmk : ∀ i < 256, (Tmuxspec.Options.colourToString
        (Tmuxspec.Options.Colour.rgbFlag + Int.ofNat (paletteRgb i))).tail.contains 35 = false := by
      intro i hi
      have hplt := paletteRgb_lt i hi
      have hrf : Tmuxspec.Options.Colour.hasFlag
          (Tmuxspec.Options.Colour.rgbFlag + Int.ofNat (paletteRgb i))
          Tmuxspec.Options.Colour.rgbFlag = true := by
        unfold Tmuxspec.Options.Colour.hasFlag Tmuxspec.Options.Colour.rgbFlag
        simp only [decide_eq_true_eq]
        have hlo : (0 : Int) ≤ Int.ofNat (paletteRgb i) := Int.natCast_nonneg _
        have hhi : Int.ofNat (paletteRgb i) < 0x1000000 := Int.ofNat_lt.mpr hplt
        omega
      exact rgbColourToString_tail_no_hash _ hrf
    split
    · simp only [Option.map_some, Option.getD_some]; exact hmk _ (by omega)
    · split
      · rename_i hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
        simp only [Option.map_some, Option.getD_some]; exact hmk _ (by omega)
      · split
        · rename_i hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
          simp only [Option.map_some, Option.getD_some]; exact hmk _ (by omega)
        · rfl

theorem Binary64.print_no_hash (v : Binary64) (prec : Nat) :
    (v.print prec).contains 35 = false := by
  unfold Binary64.print
  refine append_no_hash (by cases v.negative <;> decide) ?_
  cases v with
  | infinity _ => dsimp only; decide +kernel
  | nan _ _ => dsimp only; decide +kernel
  | finite _ shift mant =>
    dsimp only
    unfold Binary64.fixedMagnitude
    dsimp only
    split
    · exact decimal_no_hash _
    · exact append_no_hash (append_no_hash (decimal_no_hash _)
        (show ([46] : Bytes).contains 35 = false by decide))
        (decimalPad_no_hash _ 48 (by decide) _)

theorem expressionValue_no_hash (floating : Bool) (prec : Nat) (op : ArithmeticOp) (a b : Binary64) :
    (expressionValue floating prec op a b).contains 35 = false := by
  unfold expressionValue
  exact Binary64.print_no_hash _ prec

theorem relativeTime_no_hash (age : Int) : (relativeTime age).contains 35 = false := by
  have hpart : ∀ (c : UInt8), c ≠ 35 → ∀ (n : Int),
      (if n == 0 then ([] : Bytes) else decimal n ++ [c]).contains 35 = false := by
    intro c hc n
    split
    · rfl
    · exact append_no_hash (decimal_no_hash n) (cons_no_hash hc rfl)
  unfold relativeTime
  dsimp only
  split
  · exact append_no_hash (hpart 100 (by decide) _) (hpart 104 (by decide) _)
  · split
    · exact append_no_hash (hpart 104 (by decide) _) (hpart 109 (by decide) _)
    · split
      · exact append_no_hash (hpart 109 (by decide) _) (hpart 115 (by decide) _)
      · exact append_no_hash (decimal_no_hash _) (cons_no_hash (by decide) rfl)

theorem prettyTime_no_hash (now localTime : Int) : (prettyTime now localTime).contains 35 = false := by
  unfold prettyTime
  dsimp only
  have hcn := calendar_names_no_hash (calendar localTime)
  split
  · rfl
  · split
    · exact append_no_hash (append_no_hash (decimalPad_no_hash _ 48 (by decide) _)
        (show ([58] : Bytes).contains 35 = false by decide))
        (decimalPad_no_hash _ 48 (by decide) _)
    · split
      · exact append_no_hash hcn.1 (decimalPad_no_hash _ 48 (by decide) _)
      · split
        · exact append_no_hash (decimalPad_no_hash _ 48 (by decide) _) hcn.2.1
        · exact append_no_hash hcn.2.1 (decimalPad_no_hash _ 48 (by decide) _)

theorem ctime_no_hash (localTime : Int) :
    match ctime localTime with
    | none => True
    | some out => out.contains 35 = false := by
  unfold ctime
  dsimp only
  by_cases hbad : (!calendarValid (calendar localTime) || (calendar localTime).year < -999 ||
      (calendar localTime).year > 9999) = true
  · simp only [hbad, ↓reduceIte]
  · have hbadf : (!calendarValid (calendar localTime) || (calendar localTime).year < -999 ||
        (calendar localTime).year > 9999) = false := by
      cases hc : (!calendarValid (calendar localTime) || (calendar localTime).year < -999 ||
        (calendar localTime).year > 9999) <;> simp_all
    simp only [hbadf, Bool.false_eq_true, ↓reduceIte]
    have hcn := calendar_names_no_hash (calendar localTime)
    have hsp : ([32] : Bytes).contains 35 = false := by decide
    have hcl : ([58] : Bytes).contains 35 = false := by decide
    exact append_no_hash (append_no_hash (append_no_hash (append_no_hash (append_no_hash
      (append_no_hash (append_no_hash (append_no_hash (append_no_hash (append_no_hash
      (append_no_hash (append_no_hash hcn.1 hsp) hcn.2.1) hsp)
      (decimalPad_no_hash _ 32 (by decide) _)) hsp)
      (decimalPad_no_hash _ 48 (by decide) _)) hcl)
      (decimalPad_no_hash _ 48 (by decide) _)) hcl)
      (decimalPad_no_hash _ 48 (by decide) _)) hsp)
      (decimal_no_hash _)

theorem lookupTime_no_hash (now : Int) (set : Settings) (val : Value) (tz : Option TimeZone)
    (hz : ∀ zone, tz = some zone → (cString zone.abbreviation).contains 35 = false)
    (hfmt : ∀ fmt, set.customTime = some fmt → (cString fmt).contains 35 = false)
    (out : Bytes) (h : lookupTime now set val tz = .ok (some out)) :
    out.contains 35 = false := by
  unfold lookupTime at h
  cases ht : timeValue val with
  | none => simp [ht, Pure.pure, Except.pure] at h
  | some secs =>
    simp only [ht] at h
    by_cases hrel : set.has .relativeTime = true
    · simp only [hrel, ↓reduceIte] at h
      split at h
      · simp [Pure.pure, Except.pure] at h
      · simp only [Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h; exact relativeTime_no_hash _
    · simp only [hrel, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hdiff : set.has .timeDifference = true
      · simp only [hdiff, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
        subst h; exact decimal_no_hash _
      · simp only [hdiff, Bool.false_eq_true, ↓reduceIte] at h
        cases htz : tz with
        | none => simp [htz, throw, throwThe, MonadExceptOf.throw] at h
        | some zone =>
          simp only [htz] at h
          by_cases hpr : set.has .prettyTime = true
          · simp only [hpr, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
            subst h; exact prettyTime_no_hash _ _
          · simp only [hpr, Bool.false_eq_true, ↓reduceIte] at h
            cases hcf : set.customTime with
            | none =>
              simp only [hcf, Pure.pure, Except.pure, Except.ok.injEq] at h
              have hct := ctime_no_hash (secs + zone.offset)
              rw [h] at hct
              exact hct
            | some fmt =>
              simp only [hcf] at h
              split at h
              · simp [Pure.pure, Except.pure] at h
              · split at h
                · simp only [Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h
                  subst h
                  exact strftime_hashFree zone secs 511 fmt (hz zone htz) (hfmt fmt hcf)
                · simp [throw, throwThe, MonadExceptOf.throw] at h

theorem mem_reverse_iff {α : Type} {x : α} {xs : List α} : x ∈ xs.reverse ↔ x ∈ xs :=
  List.mem_reverse

theorem dropWhile_no_hash (p : UInt8 → Bool) :
    ∀ s : Bytes, s.contains 35 = false → (s.dropWhile p).contains 35 = false
  | [], _ => rfl
  | b :: rest, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff] at h
    unfold List.dropWhile
    split
    · exact dropWhile_no_hash p rest h.2
    · rw [List.contains_cons, h.1, h.2]; rfl

theorem takeWhile_no_hash (p : UInt8 → Bool) :
    ∀ s : Bytes, s.contains 35 = false → (s.takeWhile p).contains 35 = false
  | [], _ => rfl
  | b :: rest, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff] at h
    unfold List.takeWhile
    split
    · rw [List.contains_cons, h.1, takeWhile_no_hash p rest h.2]; rfl
    · rfl

theorem reverse_no_hash (s : Bytes) (h : s.contains 35 = false) : s.reverse.contains 35 = false := by
  rw [contains_eq_false_iff_not_mem] at h ⊢
  intro hm
  exact h (List.mem_reverse.mp hm)

theorem basename_no_hash (s : Bytes) (h : s.contains 35 = false) : (basename s).contains 35 = false := by
  unfold basename
  split
  · decide
  · dsimp only
    split
    · decide
    · exact reverse_no_hash _ (takeWhile_no_hash _ _ (dropWhile_no_hash _ _ (reverse_no_hash s h)))

theorem dirname_no_hash (s : Bytes) (h : s.contains 35 = false) : (dirname s).contains 35 = false := by
  unfold dirname
  dsimp only
  split
  · split
    · exact h
    · split <;> decide
  · split
    · exact dropWhile_no_hash _ _ (dropWhile_no_hash _ _ (reverse_no_hash s h))
    · split
      · decide
      · exact reverse_no_hash _ (dropWhile_no_hash _ _ (dropWhile_no_hash _ _ (dropWhile_no_hash _ _ (reverse_no_hash s h))))

theorem quoteShell_no_hash : ∀ s : Bytes, s.contains 35 = false → (quoteShell s).contains 35 = false
  | [], _ => rfl
  | b :: rest, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    unfold quoteShell
    rw [List.flatMap_cons]
    refine append_no_hash ?_ (quoteShell_no_hash rest h.2)
    split
    · simp [h.1]
    · simp [h.1]

theorem quoteSingle_no_hash : ∀ s : Bytes, s.contains 35 = false → (quoteSingle s).contains 35 = false := by
  intro s h
  unfold quoteSingle
  refine append_no_hash (append_no_hash (show ([39] : Bytes).contains 35 = false by decide) ?_)
    (show ([39] : Bytes).contains 35 = false by decide)
  induction s with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    rw [List.flatMap_cons]
    refine append_no_hash ?_ (ih h.2)
    split
    · decide
    · simp [h.1]

theorem quoteStyle_no_hash : ∀ s : Bytes, s.contains 35 = false → (quoteStyle s).contains 35 = false
  | [], _ => rfl
  | b :: rest, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    unfold quoteStyle
    rw [List.flatMap_cons]
    refine append_no_hash ?_ (quoteStyle_no_hash rest h.2)
    have hne : b ≠ 35 := Ne.symm h.1
    simp [hne, h.1]

theorem visByte_no_hash (style : Tmuxspec.Parse.Quote) (b : UInt8) (next : Option UInt8) (hb : b ≠ 35) :
    (Tmuxspec.Parse.visByte style b next).contains 35 = false := by
  unfold Tmuxspec.Parse.visByte
  split
  · simp [Ne.symm hb, Tmuxspec.Parse.Args.ascii]
  · split
    · split
      · simp [Ne.symm hb, Tmuxspec.Parse.Args.ascii]
      · simp [Ne.symm hb]
    · split
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · decide +kernel
      · rename_i n _ _ _ _ _ _ _
        have hoct : ∀ d < 8, Tmuxspec.Parse.Args.ascii '0' + d.toUInt8 ≠ 35 := by
          have hall : (List.range 8).all (fun d => Tmuxspec.Parse.Args.ascii '0' + d.toUInt8 != 35) = true := by
            decide +kernel
          intro d hd
          simpa using List.all_eq_true.mp hall d (List.mem_range.mpr hd)
        have hblt : b.toNat < 256 := b.toNat_lt
        have h1 := hoct (b.toNat / 64) (by omega)
        have h2 := hoct (b.toNat / 8 % 8) (by omega)
        have h3 := hoct (b.toNat % 8) (by omega)
        exact cons_no_hash (by decide +kernel) (cons_no_hash h1 (cons_no_hash h2 (cons_no_hash h3 rfl)))

theorem vis_no_hash (style : Tmuxspec.Parse.Quote) :
    ∀ s : Bytes, s.contains 35 = false → (Tmuxspec.Parse.vis style s).contains 35 = false
  | [], _ => rfl
  | [a], h => by
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_eq_false_iff_ne] at h
    exact visByte_no_hash style a none (Ne.symm h)
  | a :: b :: [], h => by
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at h
    unfold Tmuxspec.Parse.vis
    dsimp only
    split
    · exact cons_no_hash (Ne.symm h.1) (cons_no_hash (Ne.symm h.2) rfl)
    · exact append_no_hash (visByte_no_hash style a (some b) (Ne.symm h.1))
        (vis_no_hash style [b] (cons_no_hash (Ne.symm h.2) rfl))
  | a :: b :: c :: [], h => by
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at h
    unfold Tmuxspec.Parse.vis
    dsimp only
    split
    · exact cons_no_hash (Ne.symm h.1) (cons_no_hash (Ne.symm h.2.1)
        (vis_no_hash style [c] (cons_no_hash (Ne.symm h.2.2) rfl)))
    · split
      · exact cons_no_hash (Ne.symm h.1) (cons_no_hash (Ne.symm h.2.1) (cons_no_hash (Ne.symm h.2.2) rfl))
      · exact append_no_hash (visByte_no_hash style a (some b) (Ne.symm h.1))
          (vis_no_hash style [b, c] (cons_no_hash (Ne.symm h.2.1) (cons_no_hash (Ne.symm h.2.2) rfl)))
  | a :: b :: c :: d :: tl, h => by
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    unfold Tmuxspec.Parse.vis
    dsimp only
    split
    · exact cons_no_hash (Ne.symm h.1) (cons_no_hash (Ne.symm h.2.1)
        (vis_no_hash style (c :: d :: tl) (cons_no_hash (Ne.symm h.2.2.1) (cons_no_hash (Ne.symm h.2.2.2.1) h.2.2.2.2))))
    · split
      · exact cons_no_hash (Ne.symm h.1) (cons_no_hash (Ne.symm h.2.1) (cons_no_hash (Ne.symm h.2.2.1)
          (vis_no_hash style (d :: tl) (cons_no_hash (Ne.symm h.2.2.2.1) h.2.2.2.2))))
      · split
        · exact cons_no_hash (Ne.symm h.1) (cons_no_hash (Ne.symm h.2.1) (cons_no_hash (Ne.symm h.2.2.1)
            (cons_no_hash (Ne.symm h.2.2.2.1) (vis_no_hash style tl h.2.2.2.2))))
        · exact append_no_hash (visByte_no_hash style a (some b) (Ne.symm h.1))
            (vis_no_hash style (b :: c :: d :: tl)
              (cons_no_hash (Ne.symm h.2.1) (cons_no_hash (Ne.symm h.2.2.1) (cons_no_hash (Ne.symm h.2.2.2.1) h.2.2.2.2))))

theorem parse_escape_no_hash (s : Bytes) (h : s.contains 35 = false) :
    (Tmuxspec.Parse.escape s).contains 35 = false := by
  unfold Tmuxspec.Parse.escape
  cases s with
  | nil => decide +kernel
  | cons first rest =>
    dsimp only
    simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
    split
    · exact cons_no_hash (by decide +kernel) (cons_no_hash (Ne.symm h.1) rfl)
    · have hs : (first :: rest).contains 35 = false := cons_no_hash (Ne.symm h.1) h.2
      have hv := vis_no_hash (Tmuxspec.Parse.quoteStyle (first :: rest)) (first :: rest) hs
      cases hq : Tmuxspec.Parse.quoteStyle (first :: rest) with
      | bare =>
        rw [hq] at hv
        dsimp only
        split
        · exact cons_no_hash (by decide +kernel) hv
        · exact hv
      | single =>
        rw [hq] at hv
        dsimp only
        exact cons_no_hash (by decide +kernel)
          (append_no_hash hv (show [Tmuxspec.Parse.Args.ascii '\''].contains 35 = false by decide +kernel))
      | double =>
        rw [hq] at hv
        dsimp only
        have hinner : (if (Tmuxspec.Parse.vis .double (first :: rest)).head? == some (Tmuxspec.Parse.Args.ascii '~')
            then Tmuxspec.Parse.Args.ascii '\\' :: Tmuxspec.Parse.vis .double (first :: rest)
            else Tmuxspec.Parse.vis .double (first :: rest)).contains 35 = false := by
          split
          · exact cons_no_hash (by decide +kernel) hv
          · exact hv
        exact cons_no_hash (by decide +kernel)
          (append_no_hash hinner (show [Tmuxspec.Parse.Args.ascii '"'].contains 35 = false by decide +kernel))

theorem lookupTransform_no_hash (set : Settings) (t : Bytes) (h : t.contains 35 = false) :
    (let text := if set.has .basename then basename t else t
     let text := if set.has .dirname then dirname text else text
     let text := if set.has .quoteShell then quoteShell text else text
     let text := if set.has .quoteSingle then quoteSingle text else text
     let text := if set.has .quoteStyle then quoteStyle text else text
     if set.has .quoteArgument then Tmuxspec.Parse.escape text else text).contains 35 = false := by
  dsimp only
  have h1 : (if set.has .basename then basename t else t).contains 35 = false := by
    split
    · exact basename_no_hash _ h
    · exact h
  generalize (if set.has .basename then basename t else t) = t1 at h1 ⊢
  have h2 : (if set.has .dirname then dirname t1 else t1).contains 35 = false := by
    split
    · exact dirname_no_hash _ h1
    · exact h1
  generalize (if set.has .dirname then dirname t1 else t1) = t2 at h2 ⊢
  have h3 : (if set.has .quoteShell then quoteShell t2 else t2).contains 35 = false := by
    split
    · exact quoteShell_no_hash _ h2
    · exact h2
  generalize (if set.has .quoteShell then quoteShell t2 else t2) = t3 at h3 ⊢
  have h4 : (if set.has .quoteSingle then quoteSingle t3 else t3).contains 35 = false := by
    split
    · exact quoteSingle_no_hash _ h3
    · exact h3
  generalize (if set.has .quoteSingle then quoteSingle t3 else t3) = t4 at h4 ⊢
  have h5 : (if set.has .quoteStyle then quoteStyle t4 else t4).contains 35 = false := by
    split
    · exact quoteStyle_no_hash _ h4
    · exact h4
  generalize (if set.has .quoteStyle then quoteStyle t4 else t4) = t5 at h5 ⊢
  split
  · exact parse_escape_no_hash _ h5
  · exact h5

theorem Given.timestampZone_no_hash (sources : Given σ) (set : Settings) (value : Value)
    (hz : ∀ zone, sources.zone = some zone → (cString zone.abbreviation).contains 35 = false)
    (zone : TimeZone) (found : sources.timestampZone set value = some zone) :
    (cString zone.abbreviation).contains 35 = false := by
  unfold Given.timestampZone at found
  cases h : sources.zone with
  | some defined =>
    simp only [h, Option.orElse, Option.some.injEq] at found
    exact found ▸ hz defined h
  | none =>
    simp only [h, Option.orElse] at found
    cases value with
    | missing | outside _ | time _ => cases found
    | text _ =>
      change (if sources.utcTimestamps && !set.has .prettyTime then some TimeZone.utc else none) =
        some zone at found
      split at found
      · cases found
        decide
      · cases found

theorem lookupValue_no_hash (sources : Given σ) (scope : σ) (locals : Locals) (set : Settings)
    (name out : Bytes)
    (hz : ∀ zone, sources.zone = some zone → (cString zone.abbreviation).contains 35 = false)
    (hfmt : ∀ fmt, set.customTime = some fmt → (cString fmt).contains 35 = false)
    (hval : (valueText (sources.lookup scope .ordinary locals name)).contains 35 = false)
    (h : lookupValue sources scope locals set name = .ok (some out)) :
    out.contains 35 = false := by
  unfold lookupValue at h
  dsimp only at h
  by_cases ht : set.has .time = true
  · simp only [ht, ↓reduceIte] at h
    cases hv : sources.lookup scope .withoutEnvironment locals name with
    | outside r => simp [hv] at h
    | missing | text _ | time _ =>
      simp only [hv] at h
      exact lookupTime_no_hash sources.now set _ (sources.timestampZone set _)
        (sources.timestampZone_no_hash set _ hz) hfmt out h
  · have htf : set.has .time = false := by cases hc : set.has .time <;> simp_all
    simp only [htf, Bool.false_eq_true, ↓reduceIte] at h
    generalize hv_eq : sources.lookup scope .ordinary locals name = v at hval h
    cases v with
    | outside r => cases h
    | missing => simp at h
    | text s =>
      have hne : (Value.text s == Value.missing || Value.text s == Value.time 0) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at h
      subst h
      exact lookupTransform_no_hash set _ hval
    | time secs =>
      by_cases h0 : secs = 0
      · subst h0; simp at h
      · have h0f : (Value.time secs == Value.missing || Value.time secs == Value.time 0) = false := by
          simp [h0]
        simp only [h0f, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Option.some.injEq] at h
        subst h
        exact lookupTransform_no_hash set _ hval

theorem EvalModList.length_eq {eval : Bytes → Result} {ms ms' : List Modifier}
    (h : EvalModList eval ms ms') : ms'.length = ms.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem EvalModList.forall2_shape {eval : Bytes → Result} {ms ms' : List Modifier}
    (h : EvalModList eval ms ms') :
    ∀ i : Nat, match ms[i]?, ms'[i]? with
      | none, none => True
      | some m, some m' =>
        m'.name = m.name ∧ m'.args.length = m.args.length ∧
        ∀ (j : Nat) (a : Bytes), m.args[j]? = some a → ∃ v, m'.args[j]? = some v ∧ eval (unescape 0 a) = .ok v
      | _, _ => False := by
  induction h with
  | nil => intro i; simp
  | cons hm _ ih =>
    intro i
    cases i with
    | zero =>
      change _ = _ ∧ _ = _ ∧ _
      exact ⟨rfl, mapM_except_length _ hm, fun j a ha => mapM_except_getElem? _ j hm a ha⟩
    | succ i' =>
      simp only [List.getElem?_cons_succ]
      exact ih i'

theorem EvalModList.exists_mem {eval : Bytes → Result} {ms ms' : List Modifier}
    (h : EvalModList eval ms ms') {m' : Modifier} (hm' : m' ∈ ms') :
    ∃ m ∈ ms, m'.name = m.name ∧ m'.args.length = m.args.length ∧
      ∀ (j : Nat) (a : Bytes), m.args[j]? = some a → ∃ v, m'.args[j]? = some v ∧ eval (unescape 0 a) = .ok v := by
  induction h with
  | nil => cases hm'
  | @cons name rawArgs evalArgs rest rest' hm _ ih =>
    rcases List.mem_cons.mp hm' with rfl | htl
    · exact ⟨⟨name, rawArgs⟩, by simp, rfl, mapM_except_length _ hm,
        fun j a ha => mapM_except_getElem? _ j hm a ha⟩
    · obtain ⟨m, hmem, hshape⟩ := ih htl
      exact ⟨m, by simp [hmem], hshape⟩

theorem EvalModList.exists_mem_left {eval : Bytes → Result} {ms ms' : List Modifier}
    (h : EvalModList eval ms ms') {m : Modifier} (hm : m ∈ ms) :
    ∃ m' ∈ ms', m'.name = m.name ∧ m'.args.length = m.args.length ∧
      ∀ (j : Nat) (a : Bytes), m.args[j]? = some a → ∃ v, m'.args[j]? = some v ∧ eval (unescape 0 a) = .ok v := by
  induction h with
  | nil => cases hm
  | @cons name rawArgs evalArgs rest rest' hmap _ ih =>
    rcases List.mem_cons.mp hm with rfl | htl
    · exact ⟨⟨name, evalArgs⟩, by simp, rfl, mapM_except_length _ hmap,
        fun j a ha => mapM_except_getElem? _ j hmap a ha⟩
    · obtain ⟨m', hmem, hshape⟩ := ih htl
      exact ⟨m', by simp [hmem], hshape⟩

end Tmuxspec.Format
