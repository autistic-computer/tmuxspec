import Tmuxspec.Parse.Round
import Tmuxspec.Parse.File

namespace Tmuxspec.Parse

open Lex

def BareEscaped (v : Bytes) : Prop :=
  v ≠ [] ∧ quoteStyle v = .bare ∧ 0 ∉ v ∧ isAssignment v = false

instance (v : Bytes) : Decidable (BareEscaped v) := by
  unfold BareEscaped
  infer_instance

def SimpleEscaped (v : Bytes) : Prop := Simple v ∨ BareEscaped v

instance (v : Bytes) : Decidable (SimpleEscaped v) := by
  unfold SimpleEscaped
  infer_instance

private def bareAlphabet (b : UInt8) : Prop := b ∉ bytes " #';${}%" ∧ b ≠ 34

private instance (b : UInt8) : Decidable (bareAlphabet b) := by
  unfold bareAlphabet
  infer_instance

private def BareLiteral (b : UInt8) : Prop :=
  bareAlphabet b ∧ 32 ≤ b ∧ b ≠ 92 ∧ b ≠ 255

private instance (b : UInt8) : Decidable (BareLiteral b) := by
  unfold BareLiteral
  infer_instance

private def pairCodes : Bytes := [92, 126, 97, 98, 102, 118, 114, 110, 116]

private def pairValue (b : UInt8) : UInt8 :=
  match b with
  | 97 => 7 | 98 => 8 | 102 => 12 | 118 => 11 | 114 => 13 | 110 => 10 | 116 => 9
  | _ => b

private def octalValue (a b c : UInt8) : UInt8 :=
  UInt8.ofNat (8 * (8 * (a.toNat - 48) + (b.toNat - 48)) + (c.toNat - 48))

private inductive ByteSpelling : UInt8 → Bytes → Prop where
  | literal {b} : BareLiteral b → ByteSpelling b [b]
  | pair {c} : c ∈ pairCodes → ByteSpelling (pairValue c) [92, c]
  | octal {a b c} : 48 ≤ a → a ≤ 51 → 48 ≤ b → b ≤ 55 → 48 ≤ c → c ≤ 55 →
      ByteSpelling (octalValue a b c) [92, a, b, c]

private def checkByte (b : UInt8) : Bytes → Bool
  | [c] => decide (c = b ∧ BareLiteral b)
  | [s, c] => decide (s = 92 ∧ c ∈ pairCodes ∧ pairValue c = b)
  | [s, a, c, d] =>
    decide (s = 92 ∧ (48 ≤ a ∧ a ≤ 51) ∧ (48 ≤ c ∧ c ≤ 55) ∧
      (48 ≤ d ∧ d ≤ 55) ∧ octalValue a c d = b)
  | _ => false

private theorem checkByte_sound {b : UInt8} {p : Bytes} (h : checkByte b p = true) :
    ByteSpelling b p := by
  unfold checkByte at h
  split at h
  · obtain ⟨rfl, hb⟩ := of_decide_eq_true h
    exact .literal hb
  · obtain ⟨rfl, hc, rfl⟩ := of_decide_eq_true h
    exact .pair hc
  · obtain ⟨rfl, ha, hc, hd, rfl⟩ := of_decide_eq_true h
    exact .octal ha.1 ha.2 hc.1 hc.2 hd.1 hd.2
  · contradiction

private inductive BareSpelling : Bytes → Bytes → Prop where
  | nil : BareSpelling [] []
  | cons {b p v ps} : ByteSpelling b p → BareSpelling v ps → BareSpelling (b :: v) (p ++ ps)

private theorem visByte_spelling (b : UInt8) (next : Option UInt8) (safe : bareAlphabet b) :
    ByteSpelling b (visByte .bare b next) := by
  apply checkByte_sound
  have same : visByte .bare b next = visByte .bare b none := by
    simp [visByte, show (Quote.bare == Quote.double) = false by decide]
  rw [same]
  exact (show ∀ i : Fin UInt8.size, bareAlphabet (UInt8.ofFin i) →
    checkByte (UInt8.ofFin i) (visByte .bare (UInt8.ofFin i) none) = true
    from by decide +kernel) b.toFin safe

private theorem high_literal (b : UInt8) (lo : 128 ≤ b) (hi : b ≤ 244) :
    ByteSpelling b [b] :=
  .literal ((show ∀ i : Fin UInt8.size, 128 ≤ UInt8.ofFin i → UInt8.ofFin i ≤ 244 →
    BareLiteral (UInt8.ofFin i) from by decide +kernel) b.toFin lo hi)

private theorem continuation_literal (b : UInt8)
    (h : (decide ((128 : UInt8) ≤ b) && decide (b ≤ 191)) = true) :
    ByteSpelling b [b] := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact high_literal b h.1 (UInt8.le_trans h.2 (by decide))

private theorem vis_spelling (v : Bytes) (safe : ∀ b ∈ v, bareAlphabet b) :
    BareSpelling v (vis .bare v) := by
  induction v using vis.induct .bare with
  | case1 => exact .nil
  | case2 a _ =>
    simpa only [List.append_nil, vis] using
      BareSpelling.cons (visByte_spelling a none (safe a (by simp))) .nil
  | case3 a b tail h _ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_left h]
    simp only [utf8Two, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
    obtain ⟨lo, hi, hb⟩ := h
    exact .cons (high_literal a (UInt8.le_trans (by decide) lo) (UInt8.le_trans hi (by decide)))
      (.cons (continuation_literal b hb) (ih (fun d hd => safe d (by simp [hd]))))
  | case4 a b h ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h]
    exact .cons (visByte_spelling a (some b) (safe a (by simp)))
      (ih (fun d hd => safe d (List.mem_cons_of_mem _ hd)))
  | case5 a b h₂ c tail h₃ _ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h₂, ite_eq_left h₃]
    simp only [utf8Three, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h₃
    obtain ⟨lo, hi, hb, hc, _⟩ := h₃
    exact .cons (high_literal a (UInt8.le_trans (by decide) lo) (UInt8.le_trans hi (by decide)))
      (.cons (continuation_literal b hb) (.cons (continuation_literal c hc)
        (ih (fun d hd => safe d (by simp [hd])))))
  | case6 a b h₂ c h₃ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h₂, ite_eq_right h₃]
    exact .cons (visByte_spelling a (some b) (safe a (by simp)))
      (ih (fun d hd => safe d (List.mem_cons_of_mem _ hd)))
  | case7 a b h₂ c h₃ d tail h₄ _ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h₂, ite_eq_right h₃, ite_eq_left h₄]
    simp only [utf8Four, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h₄
    obtain ⟨lo, hi, hb, hc, hd, _⟩ := h₄
    exact .cons (high_literal a (UInt8.le_trans (by decide) lo) hi)
      (.cons (continuation_literal b hb) (.cons (continuation_literal c hc)
        (.cons (continuation_literal d hd) (ih (fun e he => safe e (by simp [he]))))))
  | case8 a b h₂ c h₃ d tail h₄ ih =>
    rw [vis.eq_def]
    simp only [ite_eq_right h₂, ite_eq_right h₃, ite_eq_right h₄]
    exact .cons (visByte_spelling a (some b) (safe a (by simp)))
      (ih (fun e he => safe e (List.mem_cons_of_mem _ he)))

private def protectTilde (p : Bytes) : Bytes :=
  if p.head? == some 126 then 92 :: p else p

private theorem protect_spelling {v p : Bytes} (h : BareSpelling v p) :
    BareSpelling v (protectTilde p) := by
  cases h with
  | nil => exact .nil
  | @cons b p v ps head tail =>
    cases head with
    | literal hb =>
      by_cases tilde : b = 126
      · subst b
        exact .cons (ByteSpelling.pair (c := 126) (by decide)) tail
      · simpa [protectTilde, tilde] using BareSpelling.cons (.literal hb) tail
    | pair hc => exact .cons (.pair hc) tail
    | octal ha hA hb hB hc hC => exact .cons (.octal ha hA hb hB hc hC) tail

private theorem escape_spelling {v : Bytes} (h : BareEscaped v) :
    BareSpelling v (escape v) ∧ (escape v).head? ≠ some 126 := by
  obtain ⟨ne, style, _, _⟩ := h
  have alphabet : ∀ b ∈ v, bareAlphabet b := by
    have ⟨noDouble, noSingle⟩ : v.any (bytes " #';${}%").contains = false ∧
        v.contains (Args.ascii '"') = false := by
      unfold quoteStyle at style
      split at style
      · contradiction
      · split at style
        · contradiction
        · simp_all
    have quoteByte : Args.ascii '"' = 34 := by decide
    intro b hb
    exact ⟨fun hm => List.any_eq_false.mp noDouble b hb (by simpa using hm),
      fun eq => by subst b; exact (by simpa [quoteByte] using noSingle : (34 : UInt8) ∉ v) hb⟩
  have print : escape v = protectTilde (vis .bare v) := by
    cases v with
    | nil => contradiction
    | cons a tail =>
      rw [escape, style]
      by_cases ht : tail = [] ∧ a = 126
      · obtain ⟨rfl, rfl⟩ := ht
        decide +kernel
      · have skip : ¬ ((tail = [] ∧ a ≠ Args.ascii ' ') ∧ a = 126) :=
          fun h => ht ⟨h.1.1, h.2⟩
        have htByte : Args.ascii '~' = 126 := by decide
        have slashByte : Args.ascii '\\' = 92 := by decide
        simp [protectTilde, htByte, slashByte, skip]
  rw [print]
  refine ⟨protect_spelling (vis_spelling v alphabet), ?_⟩
  unfold protectTilde
  split
  · change some (92 : UInt8) ≠ some 126
    decide
  · rename_i h
    exact fun eq => h (by simp [eq])

private def BareBoundary (rest : Bytes) : Prop :=
  rest = [] ∨ ∃ tail, rest = 32 :: tail

private theorem bare_boundary {rest : Bytes} (h : BareBoundary rest) : QuoteBoundary rest := by
  rcases h with rfl | ⟨tail, rfl⟩
  · trivial
  · rfl

private theorem literal_run (body rest : Bytes) (escapes : Nat)
    (nl : 10 ∉ body) (ff : 255 ∉ body) (boundary : BareBoundary rest) :
    LiteralRun escapes (body ++ rest) := by
  induction body generalizing escapes with
  | nil =>
    rcases boundary with rfl | ⟨tail, rfl⟩
    · simp [LiteralRun]
    · exact (literalRun_byte escapes 32 tail (by decide)).mpr ⟨by simp, by decide⟩
  | cons b body ih =>
    by_cases slash : b = 92
    · subst b
      exact (literalRun_slash escapes _).mpr
        (ih (escapes + 1) (fun h => nl (List.mem_cons_of_mem _ h))
          (fun h => ff (List.mem_cons_of_mem _ h)))
    · exact (literalRun_byte escapes b _ slash).mpr
        ⟨fun h => nl (h.1 ▸ List.mem_cons_self), fun h => ff (h ▸ List.mem_cons_self)⟩

private theorem read_bare_data (s : LexCursor) (b : UInt8) (body rest : Bytes)
    (view : literalView s = (b :: body) ++ rest)
    (nl : 10 ∉ b :: body) (ff : 255 ∉ b :: body) (boundary : BareBoundary rest) :
    (read s).1 = some b ∧ literalView (read s).2 = body ++ rest ∧
      (read s).2.currentLine = s.currentLine ∧ (read s).2.firstError = s.firstError := by
  have h := read_chunk s b (body ++ rest) view (by
    intro zero
    have ready := literal_run (b :: body) rest 0 nl ff boundary
    rw [← view] at ready
    simpa [literalView, zero] using ready)
  exact ⟨h.1, h.2.1, h.2.2.2⟩

private theorem spelling_safe {v body : Bytes} (h : BareSpelling v body) :
    10 ∉ body ∧ 255 ∉ body := by
  induction h with
  | nil => simp
  | @cons b p v ps head _ ih =>
    have safe : 10 ∉ p ∧ 255 ∉ p := by
      cases head with
      | @literal b hb =>
        exact (show ∀ i : Fin UInt8.size, BareLiteral (UInt8.ofFin i) →
          (10 : UInt8) ∉ [UInt8.ofFin i] ∧ (255 : UInt8) ∉ [UInt8.ofFin i]
          from by decide +kernel) b.toFin hb
      | @pair c hc =>
        exact (show ∀ i : Fin UInt8.size, UInt8.ofFin i ∈ pairCodes →
          (10 : UInt8) ∉ [92, UInt8.ofFin i] ∧ (255 : UInt8) ∉ [92, UInt8.ofFin i]
          from by decide +kernel) c.toFin hc
      | octal ha hA hb hB hc hC =>
        have digit (d : UInt8) (lo : 48 ≤ d) (hi : d ≤ 55) : 10 ≠ d ∧ 255 ≠ d :=
          ⟨fun h => (show ¬ (48 : UInt8) ≤ 10 by decide) (h.symm ▸ lo),
            fun h => (show ¬ (255 : UInt8) ≤ 55 by decide) (h.symm ▸ hi)⟩
        have a := digit _ ha (UInt8.le_trans hA (by decide))
        have b := digit _ hb hB
        have c := digit _ hc hC
        simp [a.1, a.2, b.1, b.2, c.1, c.2]
    simp only [List.mem_append, not_or]
    exact ⟨⟨safe.1, ih.1⟩, ⟨safe.2, ih.2⟩⟩

private def SpellingBoundary (rest : Bytes) : Prop :=
  BareBoundary rest ∨ ∃ tail, rest = 10 :: tail

private theorem spelling_boundary {rest : Bytes} (h : SpellingBoundary rest) : QuoteBoundary rest := by
  rcases h with old | ⟨tail, rfl⟩
  · exact bare_boundary old
  · rfl

private theorem literal_byte (b : UInt8) (rest : Bytes) (escapes : Nat)
    (slash : b ≠ 92) (nl : b ≠ 10) (ff : b ≠ 255) : LiteralRun escapes (b :: rest) :=
  (literalRun_byte escapes b rest slash).mpr ⟨fun h => nl h.1, ff⟩

private theorem literal_digit (b : UInt8) (rest : Bytes) (escapes : Nat)
    (lo : 48 ≤ b) (hi : b ≤ 55) : LiteralRun escapes (b :: rest) := by
  apply literal_byte
  all_goals intro eq; subst b; contradiction

private theorem pair_run (rest : Bytes) (c : UInt8) (hc : c ∈ pairCodes)
    (safe : LiteralRun 0 rest) : LiteralRun 1 (c :: rest) := by
  by_cases slash : c = 92
  · subst c
    rw [literalRun_slash]
    simp only [LiteralRun] at safe ⊢
    exact ⟨fun h => by have h := safe.1 h; omega, safe.2⟩
  · have valid : c ≠ 10 ∧ c ≠ 255 :=
      (show ∀ i : Fin UInt8.size, UInt8.ofFin i ∈ pairCodes →
        UInt8.ofFin i ≠ 10 ∧ UInt8.ofFin i ≠ 255 from by decide +kernel) c.toFin hc
    exact literal_byte c rest 1 slash valid.1 valid.2

private theorem spelling_run {v body : Bytes} (spell : BareSpelling v body)
    (rest : Bytes) (boundary : SpellingBoundary rest) : LiteralRun 0 (body ++ rest) := by
  induction spell with
  | nil =>
    rcases boundary with old | ⟨tail, rfl⟩
    · simpa using literal_run [] rest 0 (by simp) (by simp) old
    · simp [LiteralRun]
  | @cons b p v ps head _ ih =>
    cases head with
    | literal hb =>
      have safe : b ≠ 10 :=
        (show ∀ i : Fin UInt8.size, 32 ≤ UInt8.ofFin i → UInt8.ofFin i ≠ 10
          from by decide +kernel) b.toFin hb.2.1
      exact literal_byte b (ps ++ rest) 0 hb.2.2.1 safe hb.2.2.2
    | pair hc =>
      simpa only [List.cons_append, List.nil_append, literalRun_slash] using pair_run _ _ hc ih
    | octal ha hA _ _ _ _ =>
      simpa only [List.cons_append, List.nil_append, literalRun_slash] using
        literal_digit _ (_ :: _ :: (ps ++ rest)) 1 ha (UInt8.le_trans hA (by decide))

private theorem read_physical_data (s : LexCursor) (b : UInt8) (tail : Bytes)
    (view : literalView s = b :: tail) (odd : Bool) (ready : SingleReady s odd)
    (safe : LiteralRun (if odd then 1 else 0) (b :: tail)) :
    (read s).1 = some b ∧ literalView (read s).2 = tail ∧
      (read s).2.currentLine = s.currentLine ∧ (read s).2.firstError = s.firstError ∧
      SingleReady (read s).2 (if b = 92 then !odd else false) := by
  have canRead (zero : s.escapes = 0) : LiteralRun 0 s.unread := by
    have input : s.unread = b :: tail := by simpa [literalView, zero] using view
    rw [input]
    cases odd
    · exact safe
    · by_cases slash : b = 92
      · have notSlash := ready (.inl rfl)
        rw [input, slash] at notSlash
        exact (notSlash rfl).elim
      · have ff := ((literalRun_byte 1 b tail slash).mp safe).2
        exact (literalRun_byte 0 b tail slash).mpr ⟨by simp, ff⟩
  have h := read_chunk s b tail view canRead
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2, read_ready s odd ready canRead b h.1⟩

private def SpellingReady (rest : Bytes) (s : LexCursor) (odd : Bool) : Prop :=
  ¬ BareBoundary rest → SingleReady s odd

private theorem read_spelling_data (s : LexCursor) (b : UInt8) (body rest : Bytes)
    (view : literalView s = (b :: body) ++ rest) (nl : 10 ∉ b :: body) (ff : 255 ∉ b :: body)
    (odd : Bool) (ready : SpellingReady rest s odd)
    (safe : LiteralRun (if odd then 1 else 0) ((b :: body) ++ rest)) :
    (read s).1 = some b ∧ literalView (read s).2 = body ++ rest ∧
      (read s).2.currentLine = s.currentLine ∧ (read s).2.firstError = s.firstError ∧
      SpellingReady rest (read s).2 (if b = 92 then !odd else false) := by
  classical
  by_cases ordinary : BareBoundary rest
  · obtain ⟨ch, remaining, line, error⟩ := read_bare_data s b body rest view nl ff ordinary
    exact ⟨ch, remaining, line, error, fun different => (different ordinary).elim⟩
  · obtain ⟨ch, remaining, line, error, next⟩ :=
      read_physical_data s b (body ++ rest) view odd (ready ordinary) safe
    exact ⟨ch, remaining, line, error, fun _ => next⟩

private theorem pair_escape {c : UInt8} {s next : LexCursor}
    (h : c ∈ pairCodes) (step : read s = (some c, next)) :
    Lex.escape s = (some [pairValue c], next) := by
  simp only [pairCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := h <;>
    rw [Lex.escape, step] <;> rfl

private theorem octal_escape {a b c : UInt8} {s s₁ s₂ s₃ : LexCursor}
    (ha : 48 ≤ a) (hA : a ≤ 51) (hb : 48 ≤ b) (hB : b ≤ 55) (hc : 48 ≤ c) (hC : c ≤ 55)
    (r₀ : read s = (some a, s₁)) (r₁ : read s₁ = (some b, s₂))
    (r₂ : read s₂ = (some c, s₃)) :
    Lex.escape s = (some [octalValue a b c], s₃) := by
  simp [Lex.escape, r₀, r₁, r₂, ha, hA, hb, hB, hc, hC, octal, octalValue]

private theorem word_guards {b : UInt8} (h : BareLiteral b) :
    wordEnd b = false ∧ b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 92 ∧ b ≠ 36 ∧ b ≠ 39 ∧ b ≠ 34 :=
  (show ∀ i : Fin UInt8.size, BareLiteral (UInt8.ofFin i) →
    let b := UInt8.ofFin i
    wordEnd b = false ∧ b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 92 ∧ b ≠ 36 ∧ b ≠ 39 ∧ b ≠ 34
    from by decide +kernel) b.toFin h

private theorem scan_slash (ctx : Ctx) (env : Env) (s next : LexCursor) (d : UInt8)
    (fuel : Nat) (last : Option Lex.Quote) (rev : Bytes) (slash : (read s).1 = some 92)
    (decodes : Lex.escape (read s).2 = (some [d], next)) :
    scanWord ctx env (fuel + 1) (read s).1 .bare last rev (read s).2 =
      scanWord ctx env fuel (read next).1 .bare (some .bare) (d :: rev) (read next).2 := by
  rw [slash, scanWord]
  change (match Lex.escape (read s).2 with
    | (none, done) => (none, done)
    | (some bs, done) => scanWord ctx env fuel (read done).1 .bare (some .bare)
        (bs.reverse ++ rev) (read done).2) = _
  rw [decodes]
  rfl

private theorem scan_spelling_line (ctx : Ctx) (env : Env) {v body : Bytes}
    (spell : BareSpelling v body) (rest : Bytes) (boundary : SpellingBoundary rest)
    (s : LexCursor) (fuel : Nat) (last : Option Lex.Quote) (rev : Bytes)
    (view : literalView s = body ++ rest) (enough : body.length + 1 ≤ fuel)
    (tilde : body.head? = some 126 → last = some .bare) (ready : SpellingReady rest s false) :
    ∃ done, scanWord ctx env fuel (read s).1 .bare last rev (read s).2 =
      (some (rev.reverse ++ v), done) ∧
      done.unread = rest ∧ done.escapes = 0 ∧
      done.currentLine = s.currentLine ∧ done.firstError = s.firstError := by
  induction spell generalizing s fuel last rev with
  | nil =>
    obtain ⟨unread, zero⟩ := cursor_of_view s rest (spelling_boundary boundary) view
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      exact ⟨s, by simpa using (finish_quoted_boundary ctx env s fuel last rev
        (unread ▸ spelling_boundary boundary) zero), unread, zero, rfl, rfl⟩
  | @cons b p v ps head tail ih =>
    obtain ⟨nl, ff⟩ := spelling_safe (BareSpelling.cons head tail)
    have run := spelling_run (BareSpelling.cons head tail) rest boundary
    cases fuel with
    | zero => omega
    | succ fuel =>
      have descend (next : LexCursor) (hv : literalView next = ps ++ rest)
          (hl : next.currentLine = s.currentLine) (he : next.firstError = s.firstError)
          (budget : ps.length + 1 ≤ fuel) (ready : SpellingReady rest next false) :
          ∃ done, scanWord ctx env fuel (read next).1 .bare (some .bare) (b :: rev) (read next).2 =
            (some (rev.reverse ++ b :: v), done) ∧
            done.unread = rest ∧ done.escapes = 0 ∧
            done.currentLine = s.currentLine ∧ done.firstError = s.firstError := by
        obtain ⟨done, eq, hu, hz, line, err⟩ :=
          ih next fuel (some .bare) (b :: rev) hv budget (fun _ => rfl) ready
        exact ⟨done, by simpa [List.reverse_cons, List.append_assoc] using eq,
          hu, hz, line.trans hl, err.trans he⟩
      cases head with
      | literal hb =>
        obtain ⟨ch, hv, hl, he, nextReady⟩ := read_spelling_data s b ps rest view nl ff false ready run
        obtain ⟨hend, hcr, hnl, hslash, hd, hq, hQ⟩ := word_guards hb
        have ht : ¬ (b = 126 ∧ last ≠ some Lex.Quote.bare) := by
          rintro ⟨rfl, bad⟩
          exact bad (tilde rfl)
        rw [ch, scanWord]
        simp [hend, hcr, hnl, hslash, hd, hq, hQ, ht, quote]
        exact descend (read s).2 hv hl he (by simp at enough; omega)
          (by simpa [hslash] using nextReady)
      | @pair c hc =>
        obtain ⟨slash, hv, hl, he, nextReady⟩ := read_spelling_data s 92 (c :: ps) rest
          view nl ff false ready run
        let s₀ := (read s).2
        obtain ⟨ch, hv₀, hl₀, he₀, finalReady⟩ := read_spelling_data s₀ c ps rest hv
          (fun h => nl (List.mem_cons_of_mem _ h)) (fun h => ff (List.mem_cons_of_mem _ h)) true (by simpa using nextReady) (pair_run _ c hc (spelling_run tail rest boundary))
        have decoded := pair_escape hc (Prod.ext ch rfl)
        rw [scan_slash ctx env s (read s₀).2 _ fuel last rev slash decoded]
        exact descend _ hv₀ (hl₀.trans hl) (he₀.trans he) (by simp at enough; omega)
          (by simpa using finalReady)
      | @octal a c d ha hA hc hC hd hD =>
        obtain ⟨slash, hv, hl, he, nextReady⟩ := read_spelling_data s 92 (a :: c :: d :: ps) rest view nl ff false ready run
        let s₀ := (read s).2
        have nl₀ := fun h => nl (List.mem_cons_of_mem 92 h)
        have ff₀ := fun h => ff (List.mem_cons_of_mem 92 h)
        obtain ⟨ch₀, hv₀, hl₀, he₀, ready₀⟩ := read_spelling_data s₀ a (c :: d :: ps) rest hv nl₀ ff₀
          true (by simpa using nextReady) (literal_digit a _ 1 ha (UInt8.le_trans hA (by decide)))
        let s₁ := (read s₀).2
        have nonSlash (b : UInt8) (hi : b ≤ 55) : b ≠ 92 := by
          rintro rfl
          contradiction
        have nl₁ := fun h => nl₀ (List.mem_cons_of_mem _ h)
        have ff₁ := fun h => ff₀ (List.mem_cons_of_mem _ h)
        obtain ⟨ch₁, hv₁, hl₁, he₁, ready₁⟩ := read_spelling_data s₁ c (d :: ps) rest hv₀ nl₁ ff₁
          false (by simpa [nonSlash a (UInt8.le_trans hA (by decide))] using ready₀)
          (literal_digit c _ 0 hc hC)
        let s₂ := (read s₁).2
        obtain ⟨ch₂, hv₂, hl₂, he₂, ready₂⟩ := read_spelling_data s₂ d ps rest hv₁
          (fun h => nl₁ (List.mem_cons_of_mem _ h)) (fun h => ff₁ (List.mem_cons_of_mem _ h))
          false (by simpa [nonSlash c hC, s₂] using ready₁) (literal_digit d _ 0 hd hD)
        have decoded := octal_escape ha hA hc hC hd hD (Prod.ext ch₀ rfl)
          (Prod.ext ch₁ rfl) (Prod.ext ch₂ rfl)
        rw [scan_slash ctx env s (read s₂).2 _ fuel last rev slash decoded]
        exact descend _ hv₂ (hl₂.trans (hl₁.trans (hl₀.trans hl)))
          (he₂.trans (he₁.trans (he₀.trans he))) (by simp at enough; omega)
          (by simpa [nonSlash d hD] using ready₂)

private theorem scan_spelling (ctx : Ctx) (env : Env) {v body : Bytes}
    (spell : BareSpelling v body) (rest : Bytes) (boundary : BareBoundary rest)
    (s : LexCursor) (fuel : Nat) (last : Option Lex.Quote) (rev : Bytes)
    (view : literalView s = body ++ rest) (enough : body.length + 1 ≤ fuel)
    (tilde : body.head? = some 126 → last = some .bare) :
    ∃ done, scanWord ctx env fuel (read s).1 .bare last rev (read s).2 =
      (some (rev.reverse ++ v), done) ∧
      done.unread = rest ∧ done.escapes = 0 ∧
      done.currentLine = s.currentLine ∧ done.firstError = s.firstError :=
  scan_spelling_line ctx env spell rest (.inl boundary) s fuel last rev view enough tilde
    (fun different => (different boundary).elim)

private def DispatchWord (b : UInt8) : Prop :=
  space b = false ∧ b ≠ 35 ∧ b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 59 ∧
    b ≠ 123 ∧ b ≠ 125 ∧ b ≠ 37

private instance (b : UInt8) : Decidable (DispatchWord b) := by
  unfold DispatchWord
  infer_instance

private theorem spelling_head {v p : Bytes} (h : BareSpelling v p) (ne : v ≠ []) :
    ∃ b tail, p = b :: tail ∧ DispatchWord b := by
  cases h with
  | nil => contradiction
  | cons hd _ =>
    cases hd with
    | literal hb =>
      exact ⟨_, _, rfl, (show ∀ i : Fin UInt8.size, BareLiteral (UInt8.ofFin i) →
        DispatchWord (UInt8.ofFin i) from by decide +kernel) _ hb⟩
    | pair _ => exact ⟨92, _, rfl, by decide⟩
    | octal _ _ _ _ _ _ => exact ⟨92, _, rfl, by decide⟩

private theorem lex_bareEscaped_line_suffix (ctx : Ctx) (env : Env) (v rest past : Bytes) (n : Nat)
    (h : BareEscaped v) (boundary : SpellingBoundary rest) :
    ∃ consumed, lexNext ctx env (roundState (escape v ++ rest) n past) =
      (.word v, roundState rest n consumed) := by
  obtain ⟨spell, nt⟩ := escape_spelling h
  obtain ⟨b, tail, printed, hs, hh, hcr, hnl, hsemi, hleft, hright, hp⟩ :=
    spelling_head spell h.1
  let s := cursor (escape v ++ rest) n past
  have view : literalView s = escape v ++ rest := rfl
  have readView : literalView s = (b :: tail) ++ rest := view.trans (congrArg (· ++ rest) printed)
  have ready : SpellingReady rest s false := by
    intro _
    simp [s, cursor, SingleReady]
  obtain ⟨nl, ff⟩ := spelling_safe spell
  have run := spelling_run spell rest boundary
  rw [printed] at run
  have ⟨ch, hv, _, _, _⟩ := read_spelling_data s b tail rest readView (printed ▸ nl) (printed ▸ ff) false ready run
  have len : (read s).2.weight = tail.length + rest.length := by
    simpa [literalView, LexCursor.weight, Nat.add_comm (read s).2.escapes] using congrArg List.length hv
  obtain ⟨done, scan, unread, zero, line, err⟩ :=
    scan_spelling_line ctx env spell rest boundary s ((read s).2.weight + 2) none [] view
      (by simp [len, printed]) (fun ht => (nt ht).elim) ready
  rw [ch, List.reverse_nil, List.nil_append] at scan
  have doneCursor : done = cursor rest n done.past := by
    cases done
    simp_all only [s, cursor]
  refine ⟨done.past, ?_⟩
  change finishDispatch false (dispatch ctx env false ((escape v ++ rest).length + 1) s) = _
  rw [dispatch, show read s = (some b, (read s).2) from Prod.ext ch rfl]
  simp only [hs, Bool.false_eq_true, ite_false, hh, dispatchByte, cr, hcr, hnl, hsemi,
    hleft, hright, hp]
  change finishDispatch false
    (.emit (scanResult classifyWord (scanWord ctx env ((read s).2.weight + 2)
      (some b) .bare none [] (read s).2)).1,
    (scanWord ctx env ((read s).2.weight + 2) (some b) .bare none [] (read s).2).2) = _
  rw [scan]
  have state : ({ toLexCursor := done } : LexState) = roundState rest n done.past := by
    exact congrArg (fun c : LexCursor => ({ toLexCursor := c } : LexState)) doneCursor
  change (classifyWord (cString v), ({ toLexCursor := done } : LexState)) = _
  simp [cString_eq _ h.2.2.1, classifyWord, h.2.2.2, state]

private theorem lex_bareEscaped_suffix (ctx : Ctx) (env : Env) (v rest past : Bytes) (n : Nat)
    (h : BareEscaped v) (boundary : BareBoundary rest) :
    ∃ consumed, lexNext ctx env (roundState (escape v ++ rest) n past) =
      (.word v, roundState rest n consumed) :=
  lex_bareEscaped_line_suffix ctx env v rest past n h (.inl boundary)

private theorem lex_escaped_line_suffix (ctx : Ctx) (env : Env) (v rest past : Bytes) (n : Nat)
    (safe : SimpleEscaped v) (boundary : SpellingBoundary rest) :
    ∃ consumed, lexNext ctx env (roundState (escape v ++ rest) n past) =
      (.word v, roundState rest n consumed) := by
  rcases safe with simple | bare
  · exact lex_escape_suffix ctx env v rest past n simple (spelling_boundary boundary)
  · exact lex_bareEscaped_line_suffix ctx env v rest past n bare boundary

private theorem lex_escaped_suffix (ctx : Ctx) (env : Env) (v rest past : Bytes) (n : Nat)
    (safe : SimpleEscaped v) (boundary : BareBoundary rest) :
    ∃ consumed, lexNext ctx env (roundState (escape v ++ rest) n past) =
      (.word v, roundState rest n consumed) := by
  rcases safe with simple | bare
  · exact lex_escape_suffix ctx env v rest past n simple (bare_boundary boundary)
  · exact lex_bareEscaped_suffix ctx env v rest past n bare boundary

private theorem printedCommand_step (w u : Bytes) (ws : List Bytes) :
    printedCommand (w :: u :: ws) = escape w ++ 32 :: printedCommand (u :: ws) := by
  simp only [printedCommand, List.map_cons, List.intercalate_cons_cons,
    show bytes " " = [32] by decide +kernel, List.append_assoc, List.cons_append, List.nil_append]

private theorem trace_escaped_line_words (ctx : Ctx) (env : Env) (n : Nat) (ws : List Bytes)
    (rest : Bytes) (tokens : List Token) (safe : ∀ w ∈ ws, SimpleEscaped w)
    (boundary : SpellingBoundary rest) {finished : LexState → Prop}
    (after : ∀ past, LineTrace ctx env n finished (roundState rest n past) tokens) (past : Bytes) :
    LineTrace ctx env n finished (roundState (printedCommand ws ++ rest) n past)
      (ws.map Token.word ++ tokens) := by
  induction ws generalizing past with
  | nil => exact after past
  | cons w ws ih =>
    have head := safe w (by simp)
    cases ws with
    | nil =>
      obtain ⟨done, step⟩ := lex_escaped_line_suffix ctx env w rest past n head boundary
      simpa [printedCommand] using LineTrace.step (line := n) rfl step (after done)
    | cons u ws =>
      rw [printedCommand_step, List.append_assoc]
      obtain ⟨done, step⟩ := lex_escaped_line_suffix ctx env w
        (32 :: (printedCommand (u :: ws) ++ rest)) past n head (.inl (.inr ⟨_, rfl⟩))
      exact .step rfl step (lineTrace_space (by simp)
        (ih (fun v hv => safe v (List.mem_cons_of_mem _ hv)) _))

private theorem trace_escaped_line_input (ctx : Ctx) (env : Env) (n : Nat) (wss : List (List Bytes))
    (safe : ∀ ws ∈ wss, ∀ w ∈ ws, SimpleEscaped w) (suffix : Bytes) (closing : List Token)
    (nonempty : closing ≠ []) (boundary : SpellingBoundary suffix) {finished : LexState → Prop}
    (after : ∀ past, LineTrace ctx env n finished (roundState suffix n past) closing) (past : Bytes) :
    LineTrace ctx env n finished (roundState (printedInput wss ++ suffix) n past)
      (flatTokens wss ++ closing) := by
  induction wss generalizing past with
  | nil => exact after past
  | cons ws wss ih =>
    have head := safe ws (by simp)
    cases wss with
    | nil =>
      simpa [printedInput, flatTokens] using
        trace_escaped_line_words ctx env n ws suffix closing head boundary after past
    | cons vs wss =>
      rw [printedInput_cons _ _ (by simp), flatTokens]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.append_assoc, List.cons_append]
      exact trace_escaped_line_words ctx env n ws (32 :: 59 :: 32 :: (printedInput (vs :: wss) ++ suffix))
        (.semicolon :: (flatTokens (vs :: wss) ++ closing)) head (.inl (.inr ⟨_, rfl⟩))
        (fun _ => lineTrace_separator (lineTrace_space (by simp [nonempty])
          (ih (fun us hu => safe us (List.mem_cons_of_mem _ hu)) _))) past

private theorem trace_escaped_words (ctx : Ctx) (env : Env) (n : Nat) (ws : List Bytes)
    (rest : Bytes) (tokens : List Token) (safe : ∀ w ∈ ws, SimpleEscaped w)
    (boundary : BareBoundary rest) (after : ∀ past, LexTrace ctx env n (roundState rest n past) tokens)
    (past : Bytes) :
    LexTrace ctx env n (roundState (printedCommand ws ++ rest) n past)
      (ws.map Token.word ++ tokens) :=
  (trace_escaped_line_words ctx env n ws rest tokens safe (.inl boundary)
    (fun past => (after past).toLineTrace) past).toLexTrace

private theorem trace_escaped_input (ctx : Ctx) (env : Env) (n : Nat) (wss : List (List Bytes))
    (safe : ∀ ws ∈ wss, ∀ w ∈ ws, SimpleEscaped w) (past : Bytes) :
    LexTrace ctx env n (roundState (printedInput wss) n past)
      (flatTokens wss ++ [.newline, .eof]) := by
  simpa only [List.append_nil] using
    (trace_escaped_line_input ctx env n wss safe [] [.newline, .eof] (by simp) (.inl (.inl rfl))
      (fun past => (trace_eof ctx env n past).toLineTrace) past).toLexTrace

theorem lexTrace_printed_escaped (ctx : Ctx) (env : Env) (n : Nat) (wss : List (List Bytes))
    (safe : ∀ ws ∈ wss, ∀ w ∈ ws, SimpleEscaped w) :
    LexTrace ctx env n (LexState.start (printedInput wss) n)
      (flatTokens wss ++ [.newline, .eof]) :=
  trace_escaped_input ctx env n wss safe []

private theorem lineTrace_printed_escaped (ctx : Ctx) (env : Env) (n : Nat)
    (wss : List (List Bytes)) (safe : ∀ ws ∈ wss, ∀ w ∈ ws, SimpleEscaped w) :
    LineTrace ctx env n (AtPhysicalLineEnd n) (LexState.start (printedInput wss ++ [10]) n)
      (flatTokens wss ++ [.newline]) :=
  trace_escaped_line_input ctx env n wss safe [10] [.newline] (by simp) (.inr ⟨[], rfl⟩)
    (fun past => .step rfl rfl (.done _ rfl ⟨past, rfl⟩)) []

private theorem printedCommand_length (ws : List Bytes) (safe : ∀ w ∈ ws, SimpleEscaped w) :
    ws.length ≤ (printedCommand ws).length := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw : 1 ≤ (escape w).length := by
      have head := safe w (by simp)
      obtain ⟨done, step⟩ := lex_escaped_suffix {} Env.empty w [] [] 0 head (.inl rfl)
      cases hp : escape w with
      | nil =>
        rw [hp] at step
        have impossible : Token.newline = Token.word w := congrArg Prod.fst step
        contradiction
      | cons => simp
    cases ws with
    | nil => simpa [printedCommand] using hw
    | cons u ws =>
      rw [printedCommand_step]
      have tail := ih (fun v hv => safe v (List.mem_cons_of_mem _ hv))
      simp only [List.length_cons, List.length_append] at tail ⊢
      omega

private theorem printedInput_length (wss : List (List Bytes))
    (safe : ∀ ws ∈ wss, ∀ w ∈ ws, SimpleEscaped w) :
    (flatTokens wss).length ≤ (printedInput wss).length := by
  induction wss with
  | nil => simp [flatTokens, printedInput]
  | cons ws wss ih =>
    have head := printedCommand_length ws (safe ws (by simp))
    cases wss with
    | nil => simpa [flatTokens, printedInput] using head
    | cons vs wss =>
      have tail := ih (fun us hu => safe us (List.mem_cons_of_mem _ hu))
      rw [printedInput_cons _ _ (by simp), flatTokens]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, List.length_append,
        List.length_cons, List.length_map]
      omega

structure PrintableEscaped (ctx : Ctx) (cs : List Cmd) : Prop where
  nonempty : cs ≠ []
  reparsable : ∀ c ∈ cs, Reparsable table c
  words : ∀ c ∈ cs, ∀ w ∈ rawWords table c, SimpleEscaped w
  sameGroup : cs.Pairwise (fun a b => commandGroup a = commandGroup b)
  noAlias : ∀ c ∈ cs, ctx.flags.noAlias = true ∨
    Build.aliasFor ctx ((rawWords table c).headD []) = none

private theorem rawWords_nonempty {c : Cmd} (valid : Reparsable table c) :
    rawWords table c ≠ [] := by
  cases c with
  | mk i line group flags args =>
    obtain ⟨entry, get, _⟩ := valid
    simp [rawWords, commandWords, get]

private theorem printCmd_escapedWords {c : Cmd} (valid : Reparsable table c) :
    printCmd table c = printedCommand (rawWords table c) := by
  have words : printedWords table c = (rawWords table c).map escape := by
    simp only [printedWords, rawWords, List.map_map]
    apply List.map_congr_left
    intro word mem
    have plain := reparsable_plainWords valid word mem
    cases word with
    | literal w => exact (escape_plain w plain.1 plain.2).symm
    | escaped w => rfl
  cases c with
  | mk i line group flags args =>
    obtain ⟨entry, get, _, _, _, _, text, _, _⟩ := valid
    rw [printCmd_words get text, words, printedCommand]

private theorem printList_escapedWords (cs : List Cmd)
    (valid : ∀ c ∈ cs, Reparsable table c)
    (sameGroup : cs.Pairwise (fun a b => commandGroup a = commandGroup b)) :
    printList table cs = printedInput (cs.map (rawWords table)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have head := printCmd_escapedWords (valid c (by simp))
    cases cs with
    | nil => simpa [printList, printedInput] using head
    | cons d ds =>
      obtain ⟨same, tailGroup⟩ := List.pairwise_cons.mp sameGroup
      have tail := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) tailGroup
      rw [List.map_cons, printedInput_cons _ _ (by simp), printList, head, tail]
      simp only [List.head?_cons, same d (by simp), ite_true]
      rw [show bytes " ; " = [32, 59, 32] by decide +kernel]
      simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem parseString_printList_escaped (ctx : Ctx) (env : Env) (cs : List Cmd)
    (printable : PrintableEscaped ctx cs) :
    (parseString ctx env (printList table cs)).result = .ok (cs.map (replaceLocation 0 0)) ∧
    (parseString ctx env (printList table cs)).env = env := by
  rw [printList_escapedWords cs printable.reparsable printable.sameGroup]
  let ws := cs.map (rawWords table)
  have safe : ∀ vs ∈ ws, ∀ w ∈ vs, SimpleEscaped w := by
    intro vs mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    exact printable.words c hc
  have cInput := cString_eq (printedInput ws) (printedInput_noNul ws)
  refine parseString_flat ctx env (printedInput ws) ws (cs.map (replaceLocation 0 0))
    ?_ ?_ (by simp [ws]) ?_ ?_
    (cInput.symm ▸ lexTrace_printed_escaped (stringCtx ctx) env 0 ws safe)
  · intro vs mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    exact rawWords_nonempty (printable.reparsable c hc)
  · intro name args mem
    obtain ⟨c, hc, words⟩ := List.mem_map.mp mem
    have h := printable.noAlias c hc
    rw [words] at h
    exact h
  · intro i hi
    have index : i < cs.length := by simpa [ws] using hi
    have parsed := parseCmd_rawWords (printable.reparsable cs[i] (List.getElem_mem index)) 0 0
    simpa only [ws, List.getElem_map] using parsed
  · have length := printedInput_length ws safe
    rw [cInput]
    unfold tokenBudget
    omega

theorem sourceFile_printList (ctx : Ctx) (env : Env) (name : Bytes) (cs : List Cmd)
    (printable : PrintableEscaped (sourceCtx ctx name) cs) :
    (sourceFile ctx env name (printList table cs ++ [10])).1 =
      Lex.cString name ++ bytes ":1: " ++ printList table cs ++ [10] := by
  let fileCtx := sourceCtx ctx name
  let built := cs.map (replaceLocation 1 0)
  let ws := cs.map (rawWords table)
  have words (c : Cmd) : rawWords table (replaceLocation 1 0 c) = rawWords table c := by
    cases c
    rfl
  have valid : ∀ c ∈ built, Reparsable table c := by
    intro c mem
    obtain ⟨original, hc, rfl⟩ := List.mem_map.mp mem
    have originalValid := printable.reparsable original hc
    cases original
    exact originalValid
  have groups : built.Pairwise (fun a b => commandGroup a = commandGroup b) := by
    rw [show built = cs.map (replaceLocation 1 0) from rfl, List.pairwise_map]
    apply List.pairwise_of_forall
    intro a b
    cases a
    cases b
    rfl
  have builtWords : built.map (rawWords table) = ws := by simp [built, ws, List.map_map, words]
  have samePrint : printList table built = printList table cs := by
    rw [printList_escapedWords _ valid groups, builtWords,
      printList_escapedWords _ printable.reparsable printable.sameGroup]
  have safe : ∀ vs ∈ ws, ∀ w ∈ vs, SimpleEscaped w := by
    intro vs mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    exact printable.words c hc
  have nonempty : ∀ vs ∈ ws, vs ≠ [] := by
    intro vs mem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
    exact rawWords_nonempty (printable.reparsable c hc)
  have budget : (flatTokens ws).length + 3 ≤ tokenBudget (printedInput ws ++ [10]) := by
    have length := printedInput_length ws safe
    simp only [tokenBudget, List.length_append, List.length_singleton]
    omega
  have parsed : parseText fileCtx env (printedInput ws ++ [10]) = ⟨flatRaw 1 ws, env, none⟩ :=
    parseTokens_physicalLine _ _ _ _ ws _ nonempty budget
      (lineTrace_printed_escaped fileCtx env 1 ws safe)
  have commands : flatRaw 1 ws = built.map (fun c => (1, (rawWords table c).map RawArg.text)) := by
    rw [← builtWords]
    simp [flatRaw, List.map_map, Function.comp_def]
  have builtNonempty : built ≠ [] := by simpa [built] using printable.nonempty
  have trace := BuildVerbose.commands_flat_trace (buildOps fileCtx) fileCtx 1 0
    (rawWords table) built ⟨env, 1, 0⟩ none [] [] (.inr ⟨rfl, rfl, rfl⟩)
    (fun _ => builtNonempty) (by
      intro c mem
      obtain ⟨original, hc, rfl⟩ := List.mem_map.mp mem
      have reparsable := printable.reparsable original hc
      have alias := printable.noAlias original hc
      cases hw : rawWords table original with
      | nil => exact (rawWords_nonempty reparsable hw).elim
      | cons head args =>
        refine ⟨head, args, (words original).trans hw, ?_, ?_, ?_⟩
        · simpa [fileCtx, sourceCtx, hw] using alias
        · simpa only [buildOps, hw] using parseCmd_rawWords reparsable 1 0
        · cases original
          rfl)
  rw [printList_escapedWords _ printable.reparsable printable.sameGroup]
  unfold sourceFile
  change (let result := parseText fileCtx env (printedInput ws ++ [10])
    if (printedInput ws ++ [10]).isEmpty then ([], env)
    else match result.error with
      | some error => ((Build.atLine fileCtx error.line error.message).message ++ [10], result.env)
      | none =>
        if result.commands.isEmpty then ([], result.env)
        else
          let (built, lines) := buildVerbose (buildOps fileCtx) fileCtx result.env 0 result.commands
          (lines.flatMap (· ++ [10]), built.env)).1 = Lex.cString name ++ bytes ":1: " ++ printedInput ws ++ [10]
  have hasInput : (printedInput ws ++ [10]).isEmpty = false := by
    cases printedInput ws <;> rfl
  simp only [hasInput, Bool.false_eq_true, ite_false, parsed, commands, List.isEmpty_map]
  have notEmpty : built.isEmpty = false := by
    cases h : built with
    | nil => exact (builtNonempty h).elim
    | cons => rfl
  simp only [notEmpty, Bool.false_eq_true, ite_false, buildVerbose]
  change ((BuildVerbose.commands (buildOps fileCtx) fileCtx false ⟨env, 1, 0⟩ none
      (built.map (fun c => (1, (rawWords table c).map RawArg.text))) [] ⟨1, []⟩).2.reversed.reverse).flatMap
      (· ++ [10]) = _
  rw [trace]
  simp [BuildVerbose.Trace.flush, BuildVerbose.Trace.emit, fileCtx, sourceCtx, Build.atLine,
    samePrint, printList_escapedWords _ printable.reparsable printable.sameGroup, ws]
  decide +kernel

example : SimpleEscaped (bytes "a\tb") ∧ ¬ Simple (bytes "a\tb") := by decide +kernel

example : SimpleEscaped [126, 92, 10, 27, 255] ∧ ¬ Simple [126, 92, 10, 27, 255] := by
  decide +kernel

example : ¬ SimpleEscaped (bytes "a\"\tb") ∧
    (lexAll {} Env.empty (escape (bytes "a\"\tb")) 0).1 =
      [.word (bytes "a\"\\tb"), .newline, .eof] := by decide +kernel

example : ¬ SimpleEscaped (bytes "A=x") ∧
    (lexAll {} Env.empty (escape (bytes "A=x")) 0).1 =
      [.equals (bytes "A=x"), .newline, .eof] := by decide +kernel

example : ¬ SimpleEscaped [97, 0, 98] ∧
    (lexAll {} Env.empty (escape [97, 0, 98]) 0).1 =
      [.word [97], .newline, .eof] := by decide +kernel

end Tmuxspec.Parse
