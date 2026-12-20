import Tmuxspec.Layout.JsonLex

namespace Tmuxspec.LayoutJson

def charsBytes (cs : List Char) : Bytes := bytes (String.ofList cs)

@[simp] theorem bytes_ofList (cs : List Char) : bytes (String.ofList cs) = charsBytes cs := rfl

@[simp] theorem charsBytes_append (a b : List Char) :
    charsBytes (a ++ b) = charsBytes a ++ charsBytes b := by
  simp [charsBytes, bytes]

theorem charsBytes_toList (s : String) : charsBytes s.toList = bytes s := by
  rw [← bytes_ofList, String.ofList_toList]

def digitsBytes (n : Nat) : Bytes := charsBytes (Nat.toDigits 10 n)

theorem digitChar_bytes {n : Nat} (hn : n < 10) :
    charsBytes [n.digitChar] = [UInt8.ofNat (n + 48)] := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by
    omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem digitsBytes_small {n : Nat} (hn : n < 10) :
    digitsBytes n = [UInt8.ofNat (n + 48)] := by
  rw [digitsBytes, Nat.toDigits_of_lt_base hn, digitChar_bytes hn]

theorem digitsBytes_large {n : Nat} (hn : 10 ≤ n) :
    digitsBytes n = digitsBytes (n / 10) ++ [UInt8.ofNat (n % 10 + 48)] := by
  rw [digitsBytes, Nat.toDigits_of_base_le (by decide) hn, charsBytes_append,
    digitChar_bytes (Nat.mod_lt _ (by decide))]
  rfl

theorem digitByte_toNat {n : Nat} (h : n < 10) : (UInt8.ofNat (n + 48)).toNat = n + 48 := by
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 48 < 256)]

def DigitByte (b : UInt8) : Prop := 48 ≤ b.toNat ∧ b.toNat ≤ 57

theorem digitByte_ofNat {n : Nat} (h : n < 10) : DigitByte (UInt8.ofNat (n + 48)) := by
  unfold DigitByte
  rw [digitByte_toNat h]
  omega

theorem digitByte_mem (n : Nat) {b : UInt8} (h : b ∈ digitsBytes n) : DigitByte b := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 10
    · rw [digitsBytes_small hn] at h
      obtain rfl := List.mem_singleton.mp h
      exact digitByte_ofNat hn
    · rw [digitsBytes_large (by omega)] at h
      rcases List.mem_append.mp h with hm | hm
      · exact ih (n / 10) (by omega) hm
      · obtain rfl := List.mem_singleton.mp hm
        exact digitByte_ofNat (Nat.mod_lt _ (by decide))

theorem digitsBytes_head (n : Nat) :
    ∃ b bs, digitsBytes n = b :: bs ∧ (b = 48 → n = 0) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 10
    · refine ⟨UInt8.ofNat (n + 48), [], digitsBytes_small hn, ?_⟩
      intro hb
      have eq := congrArg UInt8.toNat hb
      rw [digitByte_toNat hn] at eq
      change n + 48 = 48 at eq
      omega
    · obtain ⟨b, bs, eq, positive⟩ := ih (n / 10) (by omega)
      refine ⟨b, bs ++ [UInt8.ofNat (n % 10 + 48)], ?_, ?_⟩
      · rw [digitsBytes_large (by omega), eq]
        rfl
      · intro hb
        have := positive hb
        omega

theorem digit_true {b : UInt8} (h : DigitByte b) : digit b = true := by
  have h₁ : (48 : UInt8) ≤ b := h.1
  have h₂ : b ≤ (57 : UInt8) := h.2
  simp [digit, h₁, h₂]

def pushDigit (n : Nat) (b : UInt8) : Option Nat :=
  if digit b then some (n * 10 + (b.toNat - 48)) else none

theorem pushDigit_byte {n : Nat} (hn : n < 10) (acc : Nat) :
    pushDigit acc (UInt8.ofNat (n + 48)) = some (acc * 10 + n) := by
  simp only [pushDigit, digit_true (digitByte_ofNat hn), ite_true, digitByte_toNat hn]
  congr 1

theorem foldDigits (n a : Nat) :
    (digitsBytes n).foldlM pushDigit a = some (a * 10 ^ (digitsBytes n).length + n) := by
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    by_cases hn : n < 10
    · rw [digitsBytes_small hn]
      simp only [List.foldlM_cons, pushDigit_byte hn, bind, Option.bind, List.foldlM_nil,
        pure, List.length_cons, List.length_nil, Nat.zero_add, Nat.pow_one]
    · have hd : n % 10 < 10 := Nat.mod_lt _ (by decide)
      rw [digitsBytes_large (by omega), List.foldlM_append, ih (n / 10) (by omega)]
      simp only [List.foldlM_cons, bind, Option.bind, pushDigit_byte hd, List.foldlM_nil,
        pure, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
        Nat.pow_succ, Nat.add_mul, Nat.mul_assoc]
      congr 1
      omega

theorem decimal_digits (n : Nat) : decimal (digitsBytes n) = some n := by
  obtain ⟨b, bs, eq, canon⟩ := digitsBytes_head n
  have head : (b == 48 && !bs.isEmpty) = false := by
    by_cases hb : b = 48
    · have hz := canon hb
      subst n
      change [48] = b :: bs at eq
      simp_all
    · simp [hb]
  rw [eq, decimal, head]
  simp only [Bool.false_eq_true, ite_false]
  rw [← eq]
  have hx := foldDigits n 0
  unfold pushDigit at hx
  simpa only [Nat.zero_mul, Nat.zero_add] using hx

def integerBytes : Int → Bytes
  | .ofNat n => digitsBytes n
  | .negSucc n => 45 :: digitsBytes (n + 1)

theorem readBare_integer (input : Bytes) (offset : Nat) (n : Int)
    (lo : -9223372036854775808 ≤ n) (hi : n ≤ 9223372036854775807) :
    readBare input offset (integerBytes n) = .ok (.num n) := by
  cases n with
  | ofNat n =>
    obtain ⟨b, bs, eq, _⟩ := digitsBytes_head n
    have db : DigitByte b := digitByte_mem n (by rw [eq]; simp)
    have hb : b ≠ 45 := by
      intro h
      subst b
      obtain ⟨h, _⟩ := db
      change 48 ≤ 45 at h
      omega
    change (n : Int) ≤ 9223372036854775807 at hi
    have max : n ≤ 9223372036854775807 := by omega
    have head : (digitsBytes n).head? = some b := by rw [eq]; rfl
    simp only [readBare, integerBytes, head, Option.some.injEq, beq_iff_eq, hb,
      ite_false, Option.any, digit_true db, ite_true, decimal_digits, max, pure, Except.pure]
    rfl
  | negSucc n =>
    obtain ⟨b, bs, eq, _⟩ := digitsBytes_head (n + 1)
    have db : DigitByte b := digitByte_mem (n + 1) (by rw [eq]; simp)
    have max : n + 1 ≤ 9223372036854775808 := by omega
    have neg : -((n + 1 : Nat) : Int) = Int.negSucc n := by omega
    have head : (digitsBytes (n + 1)).head? = some b := by rw [eq]; rfl
    simp only [readBare, integerBytes, List.head?_cons, beq_self_eq_true, ite_true, List.drop_succ_cons,
      List.drop_zero, head, Option.any, digit_true db, decimal_digits, max, neg, pure, Except.pure]

inductive Punct where
  | openObj | closeObj | openArr | closeArr | colon | comma
deriving DecidableEq

def Punct.byte : Punct → UInt8
  | .openObj => 123
  | .closeObj => 125
  | .openArr => 91
  | .closeArr => 93
  | .colon => 58
  | .comma => 44

def Punct.kind : Punct → Kind
  | .openObj => .openObject
  | .closeObj => .closeObject
  | .openArr => .openArray
  | .closeArr => .closeArray
  | .colon => .colon
  | .comma => .comma

inductive Atom where
  | punct (p : Punct)
  | quoted (raw : Bytes)
  | bare (raw : Bytes) (close : Punct)

def Atom.source : Atom → Bytes
  | .punct p => [p.byte]
  | .quoted raw => [34] ++ raw ++ [34]
  | .bare raw close => [58] ++ raw ++ [close.byte]

def Atom.tokens (pos : Nat) : Atom → List Token
  | .punct p => [⟨p.kind, pos, []⟩]
  | .quoted raw =>
    [⟨.quote, pos, []⟩, ⟨.value, pos + 1, raw⟩, ⟨.quote, pos + 1 + raw.length, []⟩]
  | .bare raw close =>
    [⟨.colon, pos, []⟩, ⟨.value, pos + 1, raw⟩, ⟨close.kind, pos + 1 + raw.length, []⟩]

def Atom.lastKind : Atom → Kind
  | .punct p | .bare _ p => p.kind
  | .quoted _ => .quote

def Atom.cost : Atom → Nat
  | .punct _ => 1
  | _ => 3

def Atom.lastPos (pos : Nat) : Atom → Nat
  | .punct _ => pos
  | .quoted raw | .bare raw _ => pos + 1 + raw.length

def PlainByte (b : UInt8) : Prop := 32 ≤ b ∧ b ≠ 34 ∧ b ≠ 92

def Atom.Valid : Atom → Prop
  | .punct _ => True
  | .quoted raw => raw ≠ [] ∧ ∀ b ∈ raw, PlainByte b
  | .bare raw close =>
    (∃ b bs, raw = b :: bs ∧ punctuation b = .value) ∧
      (∀ b ∈ raw, bareDelimiter b = false ∧ b ≠ 0) ∧ bareDelimiter close.byte = true

theorem stringScan_plain (raw rest : Bytes) (good : ∀ b ∈ raw, PlainByte b) :
    stringScan (raw ++ 34 :: rest) = some (raw, 34 :: rest) := by
  induction raw with
  | nil => rfl
  | cons b raw ih =>
    obtain ⟨lo, h₁, h₂⟩ := good b (by simp)
    have hh := ih (fun c hc => good c (by simp [hc]))
    simp only [List.cons_append]
    rw [stringScan.eq_def]
    have hl : ¬ b < 32 := by
      intro hb
      change b.toNat < 32 at hb
      change 32 ≤ b.toNat at lo
      omega
    split <;> simp_all [hl, bind, Option.bind, pure]

theorem scanValue_bare (raw rest : Bytes) (b : UInt8) (ne : raw ≠ [])
    (good : ∀ c ∈ raw, bareDelimiter c = false) (delim : bareDelimiter b = true) :
    scanValue .colon (raw ++ b :: rest) = some (raw, b :: rest) := by
  cases raw with
  | nil => contradiction
  | cons first raw =>
    have pass : ∀ c ∈ raw, (!bareDelimiter c) = true := by
      intro c hc
      simp [good c (by simp [hc])]
    simp [scanValue, List.dropWhile_append_of_pos pass, List.takeWhile_append_of_pos pass, delim]

theorem tokenize_punct (input rest : Bytes) (p : Punct) (fuel pos last : Nat) (prev : Kind) :
    tokenize input (fuel + 1) (p.byte :: rest) pos last false prev =
      (tokenize input fuel rest (pos + 1) pos false p.kind).map
        (⟨p.kind, pos, []⟩ :: ·) := by
  cases p <;> rfl

theorem tokenize_colon (input rest : Bytes) (fuel pos last : Nat) (prev : Kind) :
    tokenize input (fuel + 1) (58 :: rest) pos last false prev =
      (tokenize input fuel rest (pos + 1) pos false .colon).map (⟨.colon, pos, []⟩ :: ·) := rfl

theorem tokenize_open_quote (input rest : Bytes) (fuel pos last : Nat) (prev : Kind) :
    tokenize input (fuel + 1) (34 :: rest) pos last false prev =
      (tokenize input fuel rest (pos + 1) pos true .quote).map (⟨.quote, pos, []⟩ :: ·) := rfl

theorem tokenize_close_quote (input rest : Bytes) (fuel pos last : Nat) :
    tokenize input (fuel + 1) (34 :: rest) pos last true .value =
      (tokenize input fuel rest (pos + 1) pos false .quote).map (⟨.quote, pos, []⟩ :: ·) := rfl

theorem tokenize_quoted_payload (input raw rest : Bytes) (fuel pos last : Nat)
    (ne : raw ≠ []) (good : ∀ b ∈ raw, PlainByte b) :
    tokenize input (fuel + 1) (raw ++ 34 :: rest) pos last true .quote =
      (tokenize input fuel (34 :: rest) (pos + raw.length) pos true .value).map
        (⟨.value, pos, raw⟩ :: ·) := by
  cases raw with
  | nil => contradiction
  | cons b bs =>
    have hq := (good b (by simp)).2.1
    have neq : (b != 34) = true := by simp [hq]
    have scan := stringScan_plain (b :: bs) rest good
    simp only [List.cons_append] at scan ⊢
    simp [tokenize, neq, scanValue, scan, Functor.map, Except.map]

theorem jsonSpace_false_of_not_bareDelimiter {b : UInt8} (h : bareDelimiter b = false) :
    jsonSpace b = false := by
  unfold jsonSpace
  have h' : cSpace b = false := by simpa [bareDelimiter] using (Bool.or_eq_false_iff.mp h).2
  have eq : b ≠ 32 ∧ b ≠ 9 ∧ b ≠ 10 ∧ b ≠ 13 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst b <;> contradiction
  simp [eq.1, eq.2.1, eq.2.2.1, eq.2.2.2]

theorem tokenize_bare_payload (input raw rest : Bytes) (close : Punct) (fuel pos last : Nat)
    (start : ∃ b bs, raw = b :: bs ∧ punctuation b = .value)
    (good : ∀ b ∈ raw, bareDelimiter b = false) (ending : bareDelimiter close.byte = true) :
    tokenize input (fuel + 1) (raw ++ close.byte :: rest) pos last false .colon =
      (tokenize input fuel (close.byte :: rest) (pos + raw.length) pos false .value).map
        (⟨.value, pos, raw⟩ :: ·) := by
  obtain ⟨b, bs, rfl, kind⟩ := start
  have ws := jsonSpace_false_of_not_bareDelimiter (good b (by simp))
  have scan := scanValue_bare (b :: bs) rest close.byte (by simp) good ending
  simp only [List.cons_append] at scan ⊢
  simp [tokenize, ws, kind, scan, Functor.map, Except.map]

def atomBytes (seq : List Atom) : Bytes := seq.flatMap Atom.source

def atomTokens (pos : Nat) : List Atom → List Token
  | [] => []
  | a :: rest => a.tokens pos ++ atomTokens (pos + a.source.length) rest

theorem map_map_except (e : Except ε α) (f : α → β) (g : β → γ) :
    (e.map f).map g = e.map (g ∘ f) := by cases e <;> rfl

theorem atom_cost_le {a : Atom} (valid : a.Valid) : a.cost ≤ a.source.length := by
  cases a with
  | punct p => cases p <;> decide
  | quoted raw =>
    have ne := valid.1
    cases raw with
    | nil => contradiction
    | cons b bs => simp [Atom.cost, Atom.source]
  | bare raw close =>
    obtain ⟨⟨b, bs, rfl, _⟩, _⟩ := valid
    simp [Atom.cost, Atom.source]

theorem tokenize_atom (input rest : Bytes) (a : Atom) (fuel pos last : Nat) (prev : Kind)
    (valid : a.Valid) :
    tokenize input (fuel + a.cost) (a.source ++ rest) pos last false prev =
      (tokenize input fuel rest (pos + a.source.length) (a.lastPos pos) false a.lastKind).map
        (a.tokens pos ++ ·) := by
  cases a with
  | punct p =>
    exact tokenize_punct input rest p fuel pos last prev
  | quoted raw =>
    simp only [Atom.cost, Atom.source, Atom.lastPos, Atom.lastKind, Atom.tokens, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append]
    rw [tokenize_open_quote input (raw ++ 34 :: rest) (fuel + 2) pos last prev,
      tokenize_quoted_payload input raw rest (fuel + 1) (pos + 1) pos valid.1 valid.2,
      tokenize_close_quote input rest fuel (pos + 1 + raw.length) (pos + 1)]
    simp only [map_map_except, Function.comp_apply, List.length_cons, List.length_append,
      List.length_singleton, List.length_nil, Nat.zero_add, List.cons_append]
    rw [show pos + (raw.length + 1 + 1) = pos + 1 + raw.length + 1 by omega]
    rfl
  | bare raw p =>
    simp only [Atom.cost, Atom.source, Atom.lastPos, Atom.lastKind, Atom.tokens, List.append_assoc,
      List.singleton_append, List.cons_append, List.nil_append]
    rw [tokenize_colon input (raw ++ p.byte :: rest) (fuel + 2) pos last prev,
      tokenize_bare_payload input raw rest p (fuel + 1) (pos + 1) pos valid.1 (fun b hb => (valid.2.1 b hb).1) valid.2.2,
      tokenize_punct input rest p fuel (pos + 1 + raw.length) (pos + 1) .value]
    simp only [map_map_except, Function.comp_apply, List.length_cons, List.length_append,
      List.length_singleton, List.length_nil, Nat.zero_add, List.cons_append]
    rw [show pos + (raw.length + 1 + 1) = pos + 1 + raw.length + 1 by omega]
    rfl

theorem tokenize_atoms (input : Bytes) (atoms : List Atom) (fuel pos last : Nat) (prev : Kind)
    (valid : ∀ a ∈ atoms, a.Valid) (size : (atomBytes atoms).length ≤ fuel) :
    ∃ endPos, tokenize input fuel (atomBytes atoms) pos last false prev =
      .ok (atomTokens pos atoms ++ [⟨.eof, endPos, []⟩]) := by
  induction atoms generalizing fuel pos last prev with
  | nil => exact ⟨last, by cases fuel <;> rfl⟩
  | cons a atoms ih =>
    have aValid := valid a (by simp)
    have hc := atom_cost_le aValid
    have hl : a.source.length + (atomBytes atoms).length ≤ fuel := by
      simpa [atomBytes] using size
    obtain ⟨ending, decoded⟩ := ih (fuel - a.cost) (pos + a.source.length) (a.lastPos pos)
      a.lastKind (fun b hb => valid b (by simp [hb])) (by omega)
    refine ⟨ending, ?_⟩
    change tokenize input fuel (a.source ++ atomBytes atoms) pos last false prev = _
    rw [show fuel = fuel - a.cost + a.cost by omega]
    rw [tokenize_atom input (atomBytes atoms) a _ _ _ _ aValid, decoded]
    simp [atomTokens, Except.map, List.append_assoc]

end Tmuxspec.LayoutJson
