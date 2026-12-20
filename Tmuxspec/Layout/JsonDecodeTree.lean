import Tmuxspec.Layout.JsonDecode

namespace Tmuxspec.LayoutJson

abbrev KeyValues := List (Bytes × Value)

inductive Fragment where
  | object (fs : KeyValues)
  | fields (fs : KeyValues)
  | members (vs : List Value)
  | field (v : Value) (close : Punct)

inductive Emission : Nat → Fragment → List Atom → Prop
  | object {n fs as} :
      Emission n (.fields fs) as →
      Emission (n + 1) (.object fs) (.punct .openObj :: as)
  | noFields {n} : Emission n (.fields []) [.punct .closeObj]
  | lastField {n key v as} :
      (Atom.quoted key).Valid → Emission n (.field v .closeObj) as →
      Emission n (.fields [(key, v)]) (.quoted key :: as)
  | nextField {n key v fs as tail} :
      (Atom.quoted key).Valid → key ∉ fs.map Prod.fst → fs ≠ [] →
      Emission n (.field v .comma) as → Emission n (.fields fs) tail →
      Emission n (.fields ((key, v) :: fs)) (.quoted key :: (as ++ tail))
  | noMembers {n} : Emission n (.members []) [.punct .closeArr]
  | lastMember {n fs as} :
      Emission n (.object fs) as →
      Emission n (.members [.object fs]) (as ++ [.punct .closeArr])
  | nextMember {n fs vs as tail} :
      vs ≠ [] → Emission n (.object fs) as → Emission n (.members vs) tail →
      Emission n (.members (.object fs :: vs)) (as ++ .punct .comma :: tail)
  | quoted {n raw close} :
      (Atom.quoted raw).Valid →
      Emission n (.field (.str raw) close) [.punct .colon, .quoted raw, .punct close]
  | numeric {n val close} :
      (Atom.bare (integerBytes val) close).Valid →
      -9223372036854775808 ≤ val → val ≤ 9223372036854775807 →
      Emission n (.field (.num val) close) [.bare (integerBytes val) close]
  | truth {n close} :
      (Atom.bare (bytes "true") close).Valid →
      Emission n (.field (.bool true) close) [.bare (bytes "true") close]
  | objField {n fs close as} :
      Emission n (.object fs) as →
      Emission n (.field (.object fs) close) (.punct .colon :: as ++ [.punct close])
  | arrField {n vs close as} :
      Emission n (.members vs) as →
      Emission n (.field (.array vs) close) (.punct .colon :: .punct .openArr :: as ++ [.punct close])

theorem atomBytes_append (a b : List Atom) : atomBytes (a ++ b) = atomBytes a ++ atomBytes b := by
  simp [atomBytes]

theorem atomTokens_append (pos : Nat) (a b : List Atom) :
    atomTokens pos (a ++ b) = atomTokens pos a ++ atomTokens (pos + (atomBytes a).length) b := by
  induction a generalizing pos with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, atomTokens, ih, List.append_assoc, atomBytes, List.flatMap_cons,
      List.length_append, Nat.add_assoc]

theorem atomTokens_length_ge (pos : Nat) (as : List Atom) : as.length ≤ (atomTokens pos as).length := by
  induction as generalizing pos with
  | nil => simp [atomTokens]
  | cons a as ih =>
    have hs := ih (pos + a.source.length)
    cases a <;> simp only [atomTokens, Atom.tokens, List.length_cons, List.length_nil,
      List.length_append] <;> omega

theorem Emission.valid {n frag as} (h : Emission n frag as) : ∀ a ∈ as, a.Valid := by
  induction h <;> simp_all [Atom.Valid, or_imp, forall_and]

theorem object_head {n fs as} (h : Emission n (.object fs) as) :
    ∃ body, as = .punct .openObj :: body := by cases h; exact ⟨_, rfl⟩

theorem fields_head {n fs as} (h : Emission n (.fields fs) as) (ne : fs ≠ []) :
    ∃ key body, as = .quoted key :: body := by cases h <;> simp_all

theorem members_head {n vs as} (h : Emission n (.members vs) as) (ne : vs ≠ []) :
    ∃ body, as = .punct .openObj :: body := by
  cases h with
  | noMembers => contradiction
  | lastMember h | nextMember _ h _ =>
    obtain ⟨_, rfl⟩ := object_head h
    exact ⟨_, rfl⟩

def Fresh (seen : List Bytes) (fs : KeyValues) : Prop :=
  ∀ key ∈ fs.map Prod.fst, key ∉ seen

def Decodes (n : Nat) (frag : Fragment) (as : List Atom) : Prop :=
  match frag with
  | .object fs =>
    ∀ input pos suffix, readObject input n (atomTokens pos as ++ suffix) = .ok (.object fs, suffix)
  | .field v close =>
    ∀ input pos suffix, ∃ off,
      readFieldValue input (readObject input n) ((atomTokens pos as ++ suffix).drop 1) =
        .ok (v, ⟨close.kind, off, []⟩ :: suffix)
  | .fields fs =>
    ∀ input pos suffix fuel seen, as.length ≤ fuel → Fresh seen fs →
      readFields input (readObject input n) fuel (atomTokens pos as ++ suffix) seen =
        .ok (fs, suffix)
  | .members vs =>
    ∀ input pos suffix fuel, as.length ≤ fuel →
      readMembers input (readObject input n) fuel (atomTokens pos as ++ suffix) =
        .ok (vs, suffix)

theorem readFields_last_entry {input : Bytes} {tokens suffix : List Token}
    {n fuel off pos : Nat} {seen : List Bytes} {key : Bytes} {val : Value}
    (fresh : key ∉ seen)
    (h : readFieldValue input (readObject input n) (tokens.drop 1) =
      .ok (val, ⟨.closeObject, off, []⟩ :: suffix))
    (colon : begins .colon tokens = true) :
    readFields input (readObject input n) (fuel + 2)
      (⟨.quote, pos, []⟩ :: ⟨.value, pos + 1, key⟩ ::
        ⟨.quote, pos + 1 + key.length, []⟩ :: tokens) seen =
      .ok ([(key, val)], suffix) := by
  simp [begins] at colon
  simp [List.drop_one] at h
  simp [readFields, begins, readQuoted, fresh, h, colon, afterEntry,
    bind, Except.bind, Functor.map, Except.map, pure, Except.pure]

theorem readFields_next_entry {input : Bytes} {tokens rest suffix : List Token}
    {n fuel off pos : Nat} {seen : List Bytes} {key : Bytes} {val : Value} {fs : KeyValues}
    (fresh : key ∉ seen)
    (h : readFieldValue input (readObject input n) (tokens.drop 1) =
      .ok (val, ⟨.comma, off, []⟩ :: rest))
    (colon : begins .colon tokens = true)
    (next : begins .closeObject rest = false)
    (tail : readFields input (readObject input n) fuel rest (key :: seen) = .ok (fs, suffix)) :
    readFields input (readObject input n) (fuel + 1)
      (⟨.quote, pos, []⟩ :: ⟨.value, pos + 1, key⟩ ::
        ⟨.quote, pos + 1 + key.length, []⟩ :: tokens) seen =
      .ok ((key, val) :: fs, suffix) := by
  simp [begins] at colon next
  simp [List.drop_one] at h
  simp [readFields, begins, readQuoted, fresh, h, colon, afterEntry, next, tail,
    bind, Except.bind, Functor.map, Except.map, pure, Except.pure]

theorem atom_field_colon {n v close as} (h : Emission n (.field v close) as)
    (pos : Nat) (suffix : List Token) : begins .colon (atomTokens pos as ++ suffix) = true := by
  cases h <;> rfl

theorem atom_field_nonempty {n v close as} (h : Emission n (.field v close) as) : 0 < as.length := by
  cases h <;> simp

theorem atom_fields_not_close {n fs as} (h : Emission n (.fields fs) as)
    (ne : fs ≠ []) (pos : Nat) (suffix : List Token) :
    begins .closeObject (atomTokens pos as ++ suffix) = false := by
  obtain ⟨_, _, rfl⟩ := fields_head h ne
  rfl

theorem atom_members_not_close {n vs as} (h : Emission n (.members vs) as)
    (ne : vs ≠ []) (pos : Nat) (suffix : List Token) :
    begins .closeArray (atomTokens pos as ++ suffix) = false := by
  obtain ⟨_, rfl⟩ := members_head h ne
  rfl

theorem Emission.decodes {n frag as} (h : Emission n frag as) : Decodes n frag as := by
  induction h with
  | @object n fs as h ih =>
    intro input pos suffix
    have hlen : as.length ≤ (atomTokens (pos + 1) as ++ suffix).length := by
      have := atomTokens_length_ge (pos + 1) as
      simp only [List.length_append]
      omega
    have result := ih input (pos + 1) suffix _ [] hlen (by simp [Fresh])
    simp only [atomTokens, Atom.source, Atom.tokens, Punct.kind, List.length_cons,
      List.length_nil, List.cons_append, readObject, List.drop_succ_cons, List.drop_zero,
      List.append_assoc, List.nil_append, Nat.zero_add, bind, Except.bind, result, pure, Except.pure]
  | noFields =>
    intro input pos suffix fuel seen len fresh
    cases fuel with
    | zero => simp at len
    | succ m => rfl
  | @lastField n key val as hk h ih =>
    intro input pos suffix fuel seen len fresh
    have hs := atom_field_nonempty h
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 2 := ⟨fuel - 2, by simp at len; omega⟩
    have new : key ∉ seen := fresh key (by simp)
    obtain ⟨off, decoded⟩ := ih input (pos + ((Atom.quoted key).source).length) suffix
    exact readFields_last_entry new decoded (atom_field_colon h _ _)
  | @nextField n key val fs as tail hk unique ne h ht ih it =>
    intro input pos suffix fuel seen len fresh
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by simp at len; omega⟩
    let mid := pos + ((Atom.quoted key).source).length
    let endPos := mid + (atomBytes as).length
    have enough : tail.length ≤ m := by simp at len; omega
    have freshTail : Fresh (key :: seen) fs := by
      intro next hn
      have absent : next ∉ seen := fresh next (by simp [hn])
      have diff : next ≠ key := by intro he; subst next; exact unique hn
      simp [diff, absent]
    have rest := it input endPos suffix m (key :: seen) enough freshTail
    obtain ⟨off, decoded⟩ := ih input mid (atomTokens endPos tail ++ suffix)
    have colon := atom_field_colon h mid (atomTokens endPos tail ++ suffix)
    have next := atom_fields_not_close ht ne endPos suffix
    simp only [atomTokens, Atom.tokens, atomTokens_append, List.cons_append, List.append_assoc]
    exact readFields_next_entry (fresh key (by simp)) decoded colon next rest
  | noMembers =>
    intro input pos suffix fuel len
    cases fuel with
    | zero => simp at len
    | succ m => rfl
  | @lastMember n fs as h ih =>
    intro input pos suffix fuel len
    have ne : as ≠ [] := by obtain ⟨_, rfl⟩ := object_head h; simp
    have size : 0 < as.length := List.length_pos_iff.mpr ne
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 2 := ⟨fuel - 2, by simp at len; omega⟩
    have ho := ih input pos (⟨.closeArray, pos + (atomBytes as).length, []⟩ :: suffix)
    have openObj : begins .openObject
        (atomTokens pos as ++ ⟨.closeArray, pos + (atomBytes as).length, []⟩ :: suffix) = true := by
      obtain ⟨_, rfl⟩ := object_head h
      rfl
    have notClose : begins .closeArray
        (atomTokens pos as ++ ⟨.closeArray, pos + (atomBytes as).length, []⟩ :: suffix) = false := by
      obtain ⟨_, rfl⟩ := object_head h
      rfl
    simp only [atomTokens_append, atomTokens, Atom.tokens, Punct.kind, List.cons_append,
      List.nil_append, List.append_assoc]
    change readMembers input (readObject input n) (m + 2)
      (atomTokens pos as ++ ⟨.closeArray, pos + (atomBytes as).length, []⟩ :: suffix) = _
    rw [readMembers]
    simp only [notClose, Bool.false_eq_true, ite_false, openObj, Bool.not_true, ho,
      bind, Except.bind]
    have close : afterEntry input .closeArray "invalid array"
        (⟨.closeArray, pos + (atomBytes as).length, []⟩ :: suffix) =
      .ok (⟨.closeArray, pos + (atomBytes as).length, []⟩ :: suffix) := rfl
    rw [close]
    rfl
  | @nextMember n fs vs as tail ne ho ht ih it =>
    intro input pos suffix fuel len
    obtain ⟨m, rfl⟩ : ∃ m, fuel = m + 1 := ⟨fuel - 1, by simp at len; omega⟩
    let endPos := pos + (atomBytes as).length
    have enough : tail.length ≤ m := by simp at len; omega
    have rest := it input (endPos + 1) suffix m enough
    let toks := atomTokens (endPos + 1) tail ++ suffix
    let tokens := atomTokens pos as ++ ⟨.comma, endPos, []⟩ :: toks
    have decoded := ih input pos (⟨.comma, endPos, []⟩ :: toks)
    have openObj : begins .openObject tokens = true := by
      obtain ⟨_, rfl⟩ := object_head ho
      rfl
    have notClose : begins .closeArray tokens = false := by
      obtain ⟨_, rfl⟩ := object_head ho
      rfl
    have next := atom_members_not_close ht ne (endPos + 1) suffix
    simp only [atomTokens_append, atomTokens, Atom.tokens, Punct.kind, List.cons_append,
      List.nil_append, List.append_assoc]
    change readMembers input (readObject input n) (m + 1) tokens = _
    rw [readMembers]
    simp only [notClose, Bool.false_eq_true, ite_false, openObj, Bool.not_true,
      show readObject input n tokens = _ from decoded, bind, Except.bind]
    have separator : afterEntry input .closeArray "invalid array"
        (⟨.comma, endPos, []⟩ :: toks) = .ok toks := by
      simp only [afterEntry, show begins .comma (⟨.comma, endPos, []⟩ :: toks) = true from rfl,
        ite_true, List.drop_succ_cons, List.drop_zero, show begins .closeArray toks = false from next, Bool.false_eq_true, ite_false]
    rw [separator]
    simp only [show readMembers input (readObject input n) m toks = _ from rest, pure, Except.pure]
  | quoted hk =>
    intro input pos suffix
    exact ⟨_, rfl⟩
  | @numeric n val close valid lo hi =>
    intro input pos suffix
    refine ⟨pos + 1 + (integerBytes val).length, ?_⟩
    simp [atomTokens, Atom.tokens, readFieldValue, readBare_integer _ _ _ lo hi,
      bind, Except.bind, pure, Except.pure]
  | truth ht =>
    intro input pos suffix
    exact ⟨_, rfl⟩
  | @objField n fs close as h ih =>
    intro input pos suffix
    refine ⟨pos + 1 + (atomBytes as).length, ?_⟩
    have decoded := ih input (pos + 1) (⟨close.kind, pos + 1 + (atomBytes as).length, []⟩ :: suffix)
    obtain ⟨body, rfl⟩ := object_head h
    simpa only [atomTokens, atomTokens_append, Atom.tokens, Punct.kind, Atom.source,
      List.cons_append, List.nil_append, List.append_assoc, List.drop_succ_cons, List.drop_zero,
      List.length_cons, List.length_nil, readFieldValue, atomBytes, List.flatMap_cons,
      List.length_append, List.nil_append, Nat.zero_add, Nat.add_assoc, Nat.add_comm 1] using decoded
  | @arrField n vs close as h ih =>
    intro input pos suffix
    refine ⟨pos + 1 + 1 + (atomBytes as).length, ?_⟩
    let tail := ⟨close.kind, pos + 1 + 1 + (atomBytes as).length, []⟩ :: suffix
    have hlen : as.length ≤ (atomTokens (pos + 1 + 1) as ++ tail).length := by
      have := atomTokens_length_ge (pos + 1 + 1) as
      simp only [List.length_append]
      omega
    have decoded := ih input (pos + 1 + 1) tail _ hlen
    simp only [atomTokens, atomTokens_append, Atom.tokens, Punct.kind, Atom.source,
      List.cons_append, List.nil_append, List.append_assoc, List.drop_succ_cons, List.drop_zero,
      List.length_cons, List.length_nil, readFieldValue, tail] at decoded ⊢
    simp only [decoded, bind, Except.bind, pure, Except.pure]

theorem Atom.source_no_nul {a : Atom} (valid : a.Valid) : (0 : UInt8) ∉ a.source := by
  cases a with
  | punct p => cases p <;> decide
  | quoted raw =>
    have absent : (0 : UInt8) ∉ raw := by
      intro h
      exact (by decide : ¬(32 : UInt8) ≤ 0) (valid.2 _ h).1
    simp [Atom.source, absent, show (0 : UInt8) ≠ 34 by decide]
  | bare raw close =>
    have absent : (0 : UInt8) ∉ raw := fun h => (valid.2.1 _ h).2 rfl
    have notNull : (0 : UInt8) ≠ close.byte := by cases close <;> decide
    simp [Atom.source, absent, notNull, show (0 : UInt8) ≠ 58 by decide]

theorem cInput_no_nul {raw : Bytes} (h : (0 : UInt8) ∉ raw) : cInput raw = raw := by
  induction raw with
  | nil => rfl
  | cons a as ih =>
    have ah : a ≠ 0 := by intro e; subst a; exact h (by simp)
    have ht : (0 : UInt8) ∉ as := fun hm => h (by simp [hm])
    simp [cInput, ah, show as.takeWhile (· != 0) = as from ih ht]

theorem decode_emission {fields as} (h : Emission 200 (.object fields) as) :
    readValue ((atomBytes as).dropWhile cSpace) = .ok (.object fields) := by
  obtain ⟨body, rfl⟩ := object_head h
  let source := atomBytes (.punct .openObj :: body)
  have first : source = 123 :: atomBytes body := rfl
  have pre : source.dropWhile cSpace = source := by rw [first]; rfl
  have absent : (0 : UInt8) ∉ source := by
    intro hm
    obtain ⟨a, ha, hb⟩ := List.mem_flatMap.mp hm
    exact Atom.source_no_nul (h.valid a ha) hb
  obtain ⟨off, toks⟩ := tokenize_atoms source (.punct .openObj :: body) source.length 0 0 .eof
    h.valid (Nat.le_refl _)
  change tokenize source source.length source 0 0 false .eof = _ at toks
  have parses := h.decodes source 0 [⟨.eof, off, []⟩]
  have opener : begins .openObject
      (atomTokens 0 (.punct .openObj :: body) ++ [⟨.eof, off, []⟩]) = true := rfl
  have nonempty : source.isEmpty = false := by rw [first]; rfl
  change readValue (source.dropWhile cSpace) = _
  simp only [pre, readValue, cInput_no_nul absent, nonempty, Bool.false_eq_true, ite_false,
    toks, bind, Except.bind, opener, Bool.not_true, parses]
  simp [begins, pure, Except.pure]

def Spells (depth : Nat) (value : Value) (content : Bytes) : Prop :=
  ∀ close, close = Punct.comma ∨ close = .closeObj →
    ∃ as, Emission depth (.field value close) as ∧ atomBytes as = [58] ++ content ++ [close.byte]

theorem spells_string (n : Nat) (raw : Bytes) (h : (Atom.quoted raw).Valid) :
    Spells n (.str raw) (34 :: raw ++ [34]) :=
  fun close _ => ⟨_, .quoted h, by simp [atomBytes, Atom.source, Punct.byte, List.append_assoc]⟩

theorem digitByte_punctuation {b : UInt8} (h : DigitByte b) : punctuation b = .value := by
  unfold punctuation
  obtain ⟨lo, hi⟩ := h
  split <;> first | rfl | omega

instance (b : UInt8) : Decidable (DigitByte b) :=
  inferInstanceAs (Decidable (48 ≤ b.toNat ∧ b.toNat ≤ 57))

instance (b : UInt8) : Decidable (PlainByte b) :=
  inferInstanceAs (Decidable (32 ≤ b ∧ b ≠ 34 ∧ b ≠ 92))

theorem quoted_of_test {raw : Bytes} (h : (!raw.isEmpty && raw.all (fun b => decide (PlainByte b))) = true) :
    (Atom.quoted raw).Valid := by
  obtain ⟨hne, hall⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨List.isEmpty_eq_false_iff.mp (by simpa using hne), fun b hb => ?_⟩
  exact of_decide_eq_true (List.all_eq_true.mp hall b hb)

theorem digitByte_ne {b : UInt8} (h : DigitByte b) (x : UInt8) (hx : ¬DigitByte x) : b ≠ x :=
  fun e => hx (e ▸ h)

theorem digitByte_plain {b : UInt8} (h : DigitByte b) : PlainByte b := by
  have hlo : (32 : UInt8) ≤ b := by
    have hl := h.1
    change 32 ≤ b.toNat
    omega
  exact ⟨hlo, digitByte_ne h 34 (by decide), digitByte_ne h 92 (by decide)⟩

theorem digitByte_delimiter {b : UInt8} (h : DigitByte b) : bareDelimiter b = false := by
  have hn₁ := digitByte_ne h 93 (by decide)
  have hn₂ := digitByte_ne h 125 (by decide)
  have hn₃ := digitByte_ne h 44 (by decide)
  have hn₄ := digitByte_ne h 32 (by decide)
  have hn₅ : ¬b ≤ (13 : UInt8) := by
    have hl := h.1
    change ¬ b.toNat ≤ 13
    omega
  simp [bareDelimiter, cSpace, hn₁, hn₂, hn₃, hn₄, hn₅]

theorem integerAtom_valid (v : Int) (close : Punct) (hc : close = .comma ∨ close = .closeObj) :
    (Atom.bare (integerBytes v) close).Valid := by
  have ending : bareDelimiter close.byte = true := by rcases hc with rfl | rfl <;> decide
  have each (n : Nat) : ∀ b ∈ digitsBytes n, bareDelimiter b = false ∧ b ≠ 0 := by
    intro b hb
    have h := digitByte_mem n hb
    exact ⟨digitByte_delimiter h, digitByte_ne h 0 (by decide)⟩
  cases v with
  | ofNat n =>
    obtain ⟨b, bs, eq, _⟩ := digitsBytes_head n
    exact ⟨⟨b, bs, eq, digitByte_punctuation (digitByte_mem n (by rw [eq]; simp))⟩, each n, ending⟩
  | negSucc n =>
    refine ⟨⟨45, _, rfl, rfl⟩, ?_, ending⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | h
    · decide
    · exact each (n + 1) b h

theorem spells_integer (n : Nat) (v : Int)
    (lo : -9223372036854775808 ≤ v) (hi : v ≤ 9223372036854775807) :
    Spells n (.num v) (integerBytes v) :=
  fun close hc => ⟨_, .numeric (integerAtom_valid v close hc) lo hi, by simp [atomBytes, Atom.source]⟩

theorem spells_true (n : Nat) : Spells n (.bool true) (bytes "true") := by
  intro close hc
  have good : (Atom.bare (bytes "true") close).Valid := by
    have hall : (bytes "true").all (fun b => decide (bareDelimiter b = false ∧ b ≠ 0)) = true := by decide
    have hg : ∀ b ∈ bytes "true", bareDelimiter b = false ∧ b ≠ 0 :=
      fun b hb => of_decide_eq_true (List.all_eq_true.mp hall b hb)
    refine ⟨⟨116, [114,117,101], rfl, rfl⟩, hg, ?_⟩
    rcases hc with rfl | rfl <;> decide
  exact ⟨_, .truth good, by simp [atomBytes, Atom.source]⟩

structure PrintedField where
  key : Bytes
  value : Value
  text : Bytes

def PrintedField.prefix (f : PrintedField) : Bytes := [34] ++ f.key ++ [34, 58] ++ f.text

def printedFields : List PrintedField → Bytes
  | [] => [125]
  | [f] => f.prefix ++ [125]
  | f :: next :: tail => f.prefix ++ [44] ++ printedFields (next :: tail)

def PrintedField.entry (f : PrintedField) : Bytes × Value := (f.key, f.value)

def PrintedField.Valid (depth : Nat) (f : PrintedField) : Prop :=
  (Atom.quoted f.key).Valid ∧ Spells depth f.value f.text

theorem spell_fields (depth : Nat) (fs : List PrintedField)
    (keys : (fs.map PrintedField.key).Nodup) (valid : ∀ f ∈ fs, f.Valid depth) :
    ∃ as, Emission depth (.fields (fs.map PrintedField.entry)) as ∧ atomBytes as = printedFields fs := by
  induction fs with
  | nil => exact ⟨_, .noFields, rfl⟩
  | cons f tail ih =>
    have h := valid f (by simp)
    cases tail with
    | nil =>
      obtain ⟨as, emit, raw⟩ := h.2 .closeObj (.inr rfl)
      refine ⟨.quoted f.key :: as, .lastField h.1 emit, ?_⟩
      change (Atom.quoted f.key).source ++ atomBytes as = _
      rw [raw]
      simp [Atom.source, printedFields, PrintedField.prefix, Punct.byte, List.append_assoc]
    | cons g tail =>
      obtain ⟨as, emit, raw⟩ := h.2 .comma (.inl rfl)
      obtain ⟨rest, erest, rrest⟩ := ih (List.nodup_cons.mp keys).2
        (fun it hi => valid it (by simp [hi]))
      have fresh : f.key ∉ ((g :: tail).map PrintedField.entry).map Prod.fst := by
        simpa [List.map_map, Function.comp_def, PrintedField.entry] using (List.nodup_cons.mp keys).1
      refine ⟨_, .nextField h.1 fresh (by simp) emit erest, ?_⟩
      change (Atom.quoted f.key).source ++ atomBytes (as ++ rest) = _
      rw [atomBytes_append, raw, rrest]
      simp [Atom.source, PrintedField.prefix, printedFields, Punct.byte, List.append_assoc]

theorem spells_object {depth fields as} (h : Emission depth (.object fields) as) :
    Spells depth (.object fields) (atomBytes as) :=
  fun close _ => ⟨_, .objField h, by
    change [58] ++ atomBytes (as ++ [.punct close]) = _
    rw [atomBytes_append]
    rfl⟩

theorem spells_array {depth values as} (h : Emission depth (.members values) as) :
    Spells depth (.array values) (91 :: atomBytes as) :=
  fun close _ => ⟨_, .arrField h, by
    change 58 :: 91 :: atomBytes (as ++ [.punct close]) = _
    rw [atomBytes_append]
    rfl⟩

end Tmuxspec.LayoutJson
