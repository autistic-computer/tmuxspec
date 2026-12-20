import Tmuxspec.Parse.Lex

namespace Tmuxspec.Parse

open Lex

private def cost : Option UInt8 → Nat
  | none => 0
  | some _ => 1

private theorem rawRun_weight (s : LexCursor) (input : Bytes) :
    (rawRun s input).2.weight + cost (rawRun s input).1 ≤ input.length + s.escapes := by
  induction input generalizing s with
  | nil =>
    simp only [rawRun]
    split <;> simp [LexCursor.weight, cost, *] <;> omega
  | cons b tail ih =>
    simp only [rawRun]
    split
    · split <;> simp [LexCursor.weight, cost, *] <;> omega
    · split
      · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          ih { s with past := b :: s.past, escapes := s.escapes + 1 }
      · split
        · have h := ih { s with past := b :: s.past, escapes := s.escapes - 1,
                                currentLine := s.currentLine + 1 }
          simp only [List.length_cons] at ⊢
          simp only at h
          exact Nat.le_trans h (by omega)
        · split <;> simp [LexCursor.weight, cost, *] <;> omega

private theorem rawRun_empty (s : LexCursor) (input : Bytes) :
    (rawRun s input).1 = none →
      (rawRun s input).2.weight = 0 ∨ (rawRun s input).2.weight < input.length + s.escapes := by
  induction input generalizing s with
  | nil =>
    simp only [rawRun]
    split <;> simp [LexCursor.weight, *]
  | cons b tail ih =>
    simp only [rawRun]
    split
    · split <;> simp [LexCursor.weight, *] <;> omega
    · split
      · simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
          ih { s with past := b :: s.past, escapes := s.escapes + 1 }
      · split
        · intro hn
          have h := ih { s with past := b :: s.past, escapes := s.escapes - 1,
                                currentLine := s.currentLine + 1 } hn
          simp only [List.length_cons]
          simp only at h
          omega
        · split <;> simp

private theorem read_weight (s : LexCursor) :
    (read s).2.weight + cost (read s).1 ≤ s.weight := by
  simp only [Lex.read]
  split
  · exact rawRun_weight s s.unread
  · simp only [LexCursor.weight, cost]
    omega

private theorem read_empty (s : LexCursor) :
    (read s).1 = none → (read s).2.weight = 0 ∨ (read s).2.weight < s.weight := by
  simp only [Lex.read]
  split
  · exact rawRun_empty s s.unread
  · simp

private theorem unget_weight (b : Option UInt8) (s : LexCursor) :
    (unget b s).weight ≤ s.weight + cost b := by
  cases b <;> cases h : s.past <;> simp [unget, LexCursor.weight, cost, h] <;> omega

private theorem unget_read (s : LexCursor) :
    (unget (read s).1 (read s).2).weight ≤ s.weight :=
  Nat.le_trans (unget_weight _ _) (read_weight s)

private theorem takeUntil_weight (stop : UInt8 → Bool) (fuel : Nat) (s : LexCursor) :
    (takeUntil stop fuel s).2.weight + cost (takeUntil stop fuel s).1 ≤ s.weight := by
  induction fuel generalizing s with
  | zero => simp [takeUntil, cost]
  | succ fuel ih =>
    have h := read_weight s
    simp only [takeUntil]
    split
    · rename_i next he
      simpa [he, cost] using h
    · rename_i b next he
      simp only [he, cost] at h
      split
      · exact h
      · have hn := ih next
        omega

private theorem takeUntil_empty (stop : UInt8 → Bool) (fuel : Nat) (s : LexCursor)
    (enough : s.weight < fuel) :
    (takeUntil stop fuel s).1 = none →
      (takeUntil stop fuel s).2.weight = 0 ∨ (takeUntil stop fuel s).2.weight < s.weight := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    have hw := read_weight s
    have he := read_empty s
    simp only [takeUntil]
    split
    · rename_i next h
      simpa [h] using he
    · rename_i b next h
      simp only [h, cost] at hw
      split
      · simp
      · intro hn
        have := ih next (by omega) hn
        omega


private theorem read_le (s : LexCursor) : (read s).2.weight ≤ s.weight := by
  have := read_weight s
  omega

private theorem takeUntil_le (stop : UInt8 → Bool) (fuel : Nat) (s : LexCursor) :
    (takeUntil stop fuel s).2.weight ≤ s.weight := by
  have := takeUntil_weight stop fuel s
  omega

private theorem scanName_weight (classify : UInt8 → NameScan) (invalid : Option String) (tooLong : String)
    (fuel left : Nat) (rev : Bytes) (s : LexCursor) :
    (scanName classify invalid tooLong fuel left rev s).2.weight ≤ s.weight := by
  induction fuel generalizing left rev s with
  | zero => simp [scanName]
  | succ fuel ih =>
    have hw := read_le s
    have hu := unget_read s
    rcases h : read s with ⟨ch, next⟩
    rw [h] at hw hu
    simp only [scanName, h]
    split
    · exact hu
    · exact hw
    · split <;> exact hw
    · split
      · exact Nat.le_trans (ih _ _ _) hw
      · exact hw

private theorem scanPercent_weight (fuel : Nat) (rev : Bytes) (s : LexCursor) :
    (scanPercent fuel rev s).2.weight ≤ s.weight := by
  induction fuel generalizing rev s with
  | zero => simp [scanPercent]
  | succ fuel ih =>
    have hw := read_le s
    have hu := unget_read s
    simp only [scanPercent]
    split
    · rename_i next h
      simpa [h] using hw
    · rename_i b next h
      rw [h] at hw hu
      split
      · exact hu
      · exact Nat.le_trans (ih _ _) hw

private theorem scanFormat_weight (fuel depth : Nat) (rev : Bytes) (s : LexCursor) :
    (scanFormat fuel depth rev s).2.weight ≤ s.weight := by
  induction fuel generalizing depth rev s with
  | zero => simp [scanFormat]
  | succ fuel ih =>
    have hw := read_le s
    simp only [scanFormat]
    split
    · rename_i next h
      simpa [h] using hw
    · rename_i next h
      simpa [h] using hw
    · rename_i next h
      rw [h] at hw
      have hn := read_le next
      split
      · rename_i after he
        exact Nat.le_trans (by simpa [he] using hn) hw
      · rename_i after he
        exact Nat.le_trans (by simpa [he] using hn) hw
      · rename_i b after hnlf he
        exact Nat.le_trans (ih _ _ _) (Nat.le_trans (by simpa [he] using hn) hw)
    · rename_i next h
      rw [h] at hw
      split
      · exact hw
      · exact Nat.le_trans (ih _ _ _) hw
    · rename_i b next _ _ _ h
      rw [h] at hw
      exact Nat.le_trans (ih _ _ _) hw

private theorem unicode_weight (message : String) (digits value : Nat) (s : LexCursor) :
    (unicode message digits value s).2.weight ≤ s.weight := by
  induction digits generalizing value s with
  | zero => simp only [unicode]; split <;> exact Nat.le_refl _
  | succ digits ih =>
    have hw := read_le s
    simp only [unicode]
    split
    · rename_i next h
      simpa [h] using hw
    · rename_i next h
      simpa [h] using hw
    · rename_i b next _ h
      rw [h] at hw
      split
      · exact hw
      · exact Nat.le_trans (ih _ _) hw

private theorem octal_weight (digits value : Nat) (s : LexCursor) :
    (octal digits value s).2.weight ≤ s.weight := by
  induction digits generalizing value s with
  | zero => simp [octal]
  | succ digits ih =>
    have hw := read_le s
    simp only [octal]
    split
    · rename_i b next h
      rw [h] at hw
      split
      · exact Nat.le_trans (ih _ _) hw
      · exact hw
    · rename_i next h
      simpa [h, fail, LexCursor.weight] using hw

private theorem escape_weight (s : LexCursor) : (escape s).2.weight ≤ s.weight := by
  have hw := read_le s
  simp only [escape]
  split
  · rename_i next h
    simpa [h] using hw
  · rename_i b next h
    rw [h] at hw
    split
    · exact Nat.le_trans (octal_weight _ _ _) hw
    · split
      · exact hw
      · split
        · exact Nat.le_trans (unicode_weight _ _ _ _) hw
        · exact Nat.le_trans (unicode_weight _ _ _ _) hw
        · exact hw

private theorem expandVar_weight (env : Env) (s : LexCursor) :
    (expandVar env s).2.weight ≤ s.weight := by
  have hw := read_le s
  have hu := unget_read s
  simp only [expandVar]
  split
  · rename_i next h
    simpa [h] using hw
  · rename_i b next h
    rw [h] at hw hu
    split
    · exact Nat.le_trans (scanName_weight _ _ _ _ _ _ _) hw
    · split
      · exact Nat.le_trans (scanName_weight _ _ _ _ _ _ _) hw
      · exact hu

private theorem tilde_weight (ctx : Ctx) (env : Env) (s : LexCursor) :
    (tilde ctx env s).2.weight ≤ s.weight := by
  simp only [tilde]
  apply scanName_weight

private theorem quotedLine_weight (s : LexCursor) :
    (quotedLine s).2.weight + cost (quotedLine s).1 ≤ s.weight := by
  let start := { s with currentLine := s.currentLine + 1 }
  let first := takeUntil (fun b => !space b) (start.weight + 1) start
  have hw : first.2.weight + cost first.1 ≤ s.weight :=
    takeUntil_weight (fun b => !space b) (start.weight + 1) start
  simp only [quotedLine]
  split
  · rename_i h
    rw [h] at hw
    have hb : first.2.weight + 1 ≤ s.weight := hw
    have hn := read_le first.2
    have hu := unget_read first.2
    split
    · rename_i b after he
      rw [he] at hn hu
      split
      · change (unget (some b) after).weight + 1 ≤ s.weight
        change (unget (some b) after).weight ≤ first.2.weight at hu
        omega
      · exact Nat.le_trans (takeUntil_weight _ _ _) (Nat.le_trans hn (by omega))
    · rename_i after he
      rw [he] at hn
      exact Nat.le_trans (takeUntil_weight _ _ _) (Nat.le_trans hn (by omega))
  · exact hw


private def refund (ch : Option UInt8) (q : Quote) : Nat :=
  match ch with
  | none => 0
  | some b => if q = .bare && wordEnd b then 1 else 0

private theorem refund_le (ch : Option UInt8) (q : Quote) : refund ch q ≤ cost ch := by
  cases ch <;> simp [refund, cost]
  split <;> decide

private theorem scanWord_weight (ctx : Ctx) (env : Env) (fuel : Nat) (ch : Option UInt8)
    (q : Quote) (last : Option Quote) (rev : Bytes) (s : LexCursor) :
    (scanWord ctx env fuel ch q last rev s).2.weight ≤ s.weight + refund ch q := by
  induction fuel generalizing ch q last rev s with
  | zero => simp [scanWord]
  | succ fuel ih =>
    have step (q : Quote) (last : Option Quote) (rev : Bytes) (s : LexCursor) :
        (scanWord ctx env fuel (read s).1 q last rev (read s).2).2.weight ≤ s.weight := by
      have hr := read_weight s
      have hf := refund_le (read s).1 q
      have hw := ih (read s).1 q last rev (read s).2
      omega
    have append (out : Expansion) (h : out.2.weight ≤ s.weight) :
        (match out with
        | (none, next) => (none, next)
        | (some bs, next) =>
          scanWord ctx env fuel (read next).1 q (some q) (bs.reverse ++ rev) (read next).2).2.weight
        ≤ s.weight := by
      rcases out with ⟨result, next⟩
      cases result with
      | none => exact h
      | some bs => exact Nat.le_trans (step _ _ _ _) h
    cases ch with
    | none => simp [scanWord, refund]
    | some b =>
      simp only [scanWord, refund]
      split
      · exact unget_weight _ _
      · simp only [Nat.add_zero]
        split
        · have hu := unget_read s
          split
          · rename_i next h
            simpa only [h] using hu
          · rename_i ch next _ h
            rw [h] at hu
            exact Nat.le_trans (step _ _ _ _) hu
        · split
          · have hw := ih (quotedLine s).1 q last (10 :: rev) (quotedLine s).2
            have hr := refund_le (quotedLine s).1 q
            have hq := quotedLine_weight s
            exact Nat.le_trans hw (by omega)
          · split
            · exact append _ (escape_weight s)
            · split
              · exact append _ (tilde_weight ctx env s)
              · split
                · exact append _ (expandVar_weight env s)
                · split <;> exact step _ _ _ _

private theorem cr_weight (b : UInt8) (s : LexCursor) : (cr b s).2.weight ≤ s.weight := by
  unfold cr
  split
  · have hw := read_le s
    have hu := unget_read s
    split
    · rename_i next h
      simpa only [h] using hw
    · rename_i ch next _ h
      simpa only [h] using hu
  · exact Nat.le_refl _

private theorem cr_space (b : UInt8) (s : LexCursor) (h : space b = false) :
    space (cr b s).1 = false := by
  unfold cr
  split
  · split <;> rfl
  · exact h

private def DispatchGood (initial : LexCursor) : Dispatch × LexCursor → Prop
  | (.endOfInput, s) => s.weight = 0 ∨ s.weight < initial.weight
  | (.emit token _ _, _) => token ≠ .eof

private theorem scanHash_bound (condition : Bool) (s : LexCursor) :
    (scanHash condition s).2.weight ≤ s.weight ∧ (scanHash condition s).1 ≠ some .eof := by
  have hw := read_le s
  simp only [scanHash]
  split
  · rename_i next h
    exact ⟨by simpa [h] using hw, by simp⟩
  · rename_i b next h
    rw [h] at hw
    split
    · have hf := scanFormat_weight (next.weight + 1) 1 [123, 35] next
      rcases he : scanFormat (next.weight + 1) 1 [123, 35] next with ⟨payload, done⟩
      rw [he] at hf
      simp only [scanResult]
      refine ⟨Nat.le_trans hf hw, ?_⟩
      cases payload <;> simp
    · split
      · exact ⟨hw, by simp⟩
      · have ht := takeUntil_le (· == 10) (next.weight + 1) next
        have he := takeUntil_empty (· == 10) (next.weight + 1) next (by omega)
        split
        · rename_i c done h
          rw [h] at ht
          exact ⟨Nat.le_trans ht hw, by simp⟩
        · rename_i done h
          rw [h] at he
          have hz : done.weight = 0 ∨ done.weight < next.weight := he rfl
          have hl : done.weight ≤ next.weight := by omega
          exact ⟨Nat.le_trans hl hw, by simp⟩

private theorem dispatchByte_bound (ctx : Ctx) (env : Env)
    (b : UInt8) (s : LexCursor) (hspace : space b = false) :
    (dispatchByte ctx env b s).2.weight ≤ s.weight ∧
      DispatchGood s (dispatchByte ctx env b s) := by
  have hw := cr_weight b s
  have hs := cr_space b s hspace
  rcases hp : cr b s with ⟨byte, next⟩
  rw [hp] at hw hs
  simp only [dispatchByte, hp]
  split
  · exact ⟨hw, by simp [DispatchGood]⟩
  · split
    · exact ⟨hw, by simp [DispatchGood]⟩
    · split
      · exact ⟨hw, by simp [DispatchGood]⟩
      · split
        · exact ⟨hw, by simp [DispatchGood]⟩
        · split
          · have hw' := scanPercent_weight (next.weight + 1) [37] next
            rcases he : scanPercent (next.weight + 1) [37] next with ⟨payload, done⟩
            rw [he] at hw'
            rcases ht : percentToken payload with ⟨token, flag⟩
            refine ⟨Nat.le_trans hw' hw, ?_⟩
            change token ≠ .eof
            have ht' := congrArg Prod.fst ht
            simp only [percentToken] at ht'
            repeat' split at ht'
            all_goals rw [← ht']; simp
          · have hend : wordEnd byte = false := by
              simp [wordEnd, *]
            have hw' := scanWord_weight ctx env (next.weight + 2) (some byte) .bare none [] next
            simp [refund, hend] at hw'
            rcases he : scanWord ctx env (next.weight + 2) (some byte) .bare none [] next with
              ⟨payload, done⟩
            rw [he] at hw'
            simp only [scanResult]
            refine ⟨Nat.le_trans hw' hw, ?_⟩
            cases payload with
            | none => simp [DispatchGood]
            | some word => simp [DispatchGood, classifyWord]; split <;> simp

private theorem dispatch_bound (ctx : Ctx) (env : Env) (condition : Bool) (fuel : Nat)
    (s : LexCursor) (enough : s.weight < fuel) :
    DispatchGood s (dispatch ctx env condition fuel s) ∧
      (match (dispatch ctx env condition fuel s).1 with
        | .endOfInput => True
        | .emit .. => (dispatch ctx env condition fuel s).2.weight < s.weight) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    have resume (next : LexCursor) (hn : next.weight < s.weight) :
        DispatchGood s (dispatch ctx env condition fuel next) ∧
          (match (dispatch ctx env condition fuel next).1 with
            | .endOfInput => True
            | .emit .. => (dispatch ctx env condition fuel next).2.weight < s.weight) := by
      have hh := ih next (by omega)
      rcases h : dispatch ctx env condition fuel next with ⟨kind, done⟩
      rw [h] at hh
      cases kind with
      | endOfInput =>
        have hz : done.weight = 0 ∨ done.weight < next.weight := hh.1
        exact ⟨show done.weight = 0 ∨ done.weight < s.weight by omega, trivial⟩
      | emit token eol condition =>
        exact ⟨hh.1, Nat.lt_trans hh.2 hn⟩
    have hw := read_weight s
    have he := read_empty s
    simp only [dispatch]
    split
    · rename_i next h
      rw [h] at he
      exact ⟨he rfl, trivial⟩
    · rename_i b next h
      simp only [h, cost] at hw
      split
      · exact resume next (by omega)
      · rename_i hs
        split
        · have hh := scanHash_bound condition next
          split
          · rename_i token done h
            rw [h] at hh
            have hl : done.weight ≤ next.weight := hh.1
            exact ⟨by simpa [DispatchGood] using hh.2, by change done.weight < s.weight; omega⟩
          · rename_i done h
            rw [h] at hh
            have hl : done.weight ≤ next.weight := hh.1
            exact resume done (by omega)
        · have hb := dispatchByte_bound ctx env b next (Bool.eq_false_iff.mpr hs)
          rcases hr : dispatchByte ctx env b next with ⟨kind, done⟩
          rw [hr] at hb
          have hl : done.weight ≤ next.weight := hb.1
          have ht : done.weight < s.weight := by omega
          cases kind with
          | endOfInput => exact ⟨Or.inr ht, trivial⟩
          | emit token eol condition => exact ⟨hb.2, ht⟩

theorem lexNext_eof (ctx : Ctx) (env env' : Env) (s next : LexState)
    (h : lexNext ctx env s = (.eof, next)) (hzero : next.weight = 0) :
    lexNext ctx env' next = (.eof, next) := by
  have hb := dispatch_bound ctx env s.condition (s.weight + 1) s.enter (by
    change s.weight < s.weight + 1
    omega)
  cases hd : dispatch ctx env s.condition (s.weight + 1) s.enter with
  | mk result done =>
    rw [hd] at hb
    rw [lexNext, hd] at h
    cases result with
    | endOfInput =>
      simp only [finishDispatch] at h
      split at h
      · obtain ⟨_, rfl⟩ := Prod.mk.inj h
        have hz : done.unread.length + done.escapes = 0 := hzero
        have hu : done.unread = [] := List.length_eq_zero_iff.mp (by omega)
        have he : done.escapes = 0 := by omega
        cases done
        simp_all [lexNext, LexState.weight, LexState.line, LexState.enter, LexCursor.weight,
          dispatch, Lex.read, rawRun, finishDispatch]
      · simp at h
    | emit token eol condition =>
      exact False.elim (hb.1 (congrArg Prod.fst h))

def LexState.remaining (s : LexState) : Nat := s.weight + if s.eof then 0 else 1

theorem lexNext_progress (ctx : Ctx) (env : Env) (s : LexState)
    (h : (lexNext ctx env s).1 ≠ .eof) :
    (lexNext ctx env s).2.remaining < s.remaining := by
  have hb := dispatch_bound ctx env s.condition (s.weight + 1) s.enter (by
    change s.weight < s.weight + 1
    omega)
  cases hd : dispatch ctx env s.condition (s.weight + 1) s.enter with
  | mk result done =>
    rw [hd] at hb
    rw [lexNext, hd] at h ⊢
    cases result with
    | endOfInput =>
      have hz : done.weight = 0 ∨ done.weight < s.weight := hb.1
      cases he : s.eof
      · simp [finishDispatch, LexState.remaining, LexState.weight, he]
        change done.weight < s.weight + 1
        omega
      · simp [finishDispatch, he] at h
    | emit token eol condition =>
      have ht : done.weight < s.weight := hb.2
      exact Nat.add_lt_add_right ht _


def Plain (b : UInt8) : Bool :=
  letter b || digit b || b == 45 || b == 95 || b == 46 || b == 47 ||
    b == 58 || b == 64 || b == 43 || b == 44

def WordBoundary (d : UInt8) : Prop := d = 32 ∨ d = 10

private theorem plain_guards (b : UInt8) (h : Plain b = true) :
    space b = false ∧ wordEnd b = false ∧
    b ≠ 13 ∧ b ≠ 10 ∧ b ≠ 92 ∧ b ≠ 126 ∧ b ≠ 36 ∧ b ≠ 39 ∧ b ≠ 34 ∧
    b ≠ 59 ∧ b ≠ 123 ∧ b ≠ 125 ∧ b ≠ 35 ∧ b ≠ 37 ∧ b ≠ 61 := by
  simp only [Plain, letter, Utf8Locale.letter, instUtf8Locale, digit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat] at h
  simp only [wordEnd, space, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq,
    ← UInt8.toNat_inj, UInt8.reduceToNat]
  omega

private theorem plain_bytes (b : UInt8) (h : Plain b = true) : b ≠ 0 ∧ b ≠ 255 := by
  simp only [Plain, letter, Utf8Locale.letter, instUtf8Locale, digit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le, beq_iff_eq, ← UInt8.toNat_inj, UInt8.reduceToNat] at h
  simp only [ne_eq, ← UInt8.toNat_inj, UInt8.reduceToNat]
  omega

theorem cString_eq (w : Bytes) (h : 0 ∉ w) : cString w = w := by
  induction w with
  | nil => rfl
  | cons b tail ih =>
    simp only [List.mem_cons, not_or] at h
    have ht := ih h.2
    simp [cString, Ne.symm h.1] at ht ⊢
    exact ht

def cursor (unread : Bytes) (n : Nat) (past : Bytes) : LexCursor :=
  { unread, currentLine := n, past }

theorem read_literal (b : UInt8) (bs : Bytes) (n : Nat) (past : Bytes)
    (h : b ≠ 92) (hff : b ≠ 255) :
    read (cursor (b :: bs) n past) = (some b, cursor bs n (b :: past)) := by
  simp [Lex.read, cursor, rawRun, h, hff]

private theorem finish_boundary (ctx : Ctx) (env : Env) (fuel : Nat) (last : Option Quote)
    (rev rest past : Bytes) (n : Nat) (d : UInt8) (h : WordBoundary d) :
    scanWord ctx env (fuel + 1) (read (cursor (d :: rest) n past)).1 .bare last rev
      (read (cursor (d :: rest) n past)).2 =
        (some rev.reverse, cursor (d :: rest) n past) := by
  have hread := read_literal d rest n past
    (by rcases h with rfl | rfl <;> decide) (by rcases h with rfl | rfl <;> decide)
  rw [hread]
  rcases h with rfl | rfl <;> rfl

private theorem scanPlain (ctx : Ctx) (env : Env) (b d : UInt8) (w rest : Bytes)
    (n fuel : Nat) (last : Option Quote) (rev past : Bytes) (hb : Plain b = true)
    (hw : w.all Plain = true) (hd : WordBoundary d) (enough : w.length + 2 ≤ fuel) :
    scanWord ctx env fuel (some b) .bare last rev (cursor (w ++ d :: rest) n past) =
      (some (rev.reverse ++ b :: w), cursor (d :: rest) n (w.reverse ++ past)) := by
  induction w generalizing b fuel last rev past with
  | nil =>
    rcases fuel with _ | _ | fuel
    · omega
    · simp at enough
    · rcases plain_guards b hb with ⟨_, he, hcr, hnl, hbs, htilde, hvar, hsq, hdq, _⟩
      have hfinish := finish_boundary ctx env fuel (some .bare) (b :: rev) rest past n d hd
      rw [scanWord]
      simpa [he, hcr, hnl, hbs, htilde, hvar, quote, hsq, hdq] using hfinish
  | cons c tail ih =>
    rcases fuel with _ | fuel
    · omega
    · rcases plain_guards b hb with ⟨_, he, hcr, hnl, hbs, htilde, hvar, hsq, hdq, _⟩
      have ⟨hc, ht⟩ : Plain c = true ∧ tail.all Plain = true := by simpa using hw
      have hcbs := (plain_guards c hc).2.2.2.2.1
      have hstep := ih c fuel (some .bare) (b :: rev) (c :: past) hc ht (by
        simp only [List.length_cons] at enough
        omega)
      rw [scanWord]
      simpa [he, hcr, hnl, hbs, htilde, hvar, quote, hsq, hdq,
        read_literal _ _ _ _ hcbs (plain_bytes c hc).2, List.append_assoc] using hstep

theorem lex_plain_word (ctx : Ctx) (env : Env) (b d : UInt8) (w rest : Bytes) (n : Nat)
    (hb : Plain b = true) (hw : w.all Plain = true) (hd : WordBoundary d)
    (ha : isAssignment (b :: w) = false) :
    lexNext ctx env (LexState.start ((b :: w) ++ d :: rest) n) =
      (.word (b :: w), { LexState.start (d :: rest) n with past := (b :: w).reverse }) := by
  rcases plain_guards b hb with
    ⟨hspace, _, hcr, hlf, hbs, _, _, _, _, hsemi, hlbrace, hrbrace, hhash, hpct, _⟩
  let next := cursor (w ++ d :: rest) n [b]
  have hscan := scanPlain ctx env b d w rest n (next.weight + 2) none [] [b] hb hw hd (by
    simp [next, cursor, LexCursor.weight])
  change finishDispatch false
    (dispatch ctx env false ((b :: (w ++ d :: rest)).length + 1)
      (cursor (b :: (w ++ d :: rest)) n [])) = _
  rw [List.length_cons, dispatch, read_literal _ _ _ _ hbs (plain_bytes b hb).2]
  simp only [hspace, Bool.false_eq_true, ite_false, dispatchByte, cr, hcr, hlf, hsemi, hlbrace,
    hrbrace, hhash, hpct]
  change finishDispatch false (Dispatch.emit
    (scanResult classifyWord (scanWord ctx env (next.weight + 2) (some b) .bare none [] next)).1,
    (scanWord ctx env (next.weight + 2) (some b) .bare none [] next).2) = _
  rw [hscan]
  have hn : 0 ∉ b :: w := by
    intro hm
    rcases List.mem_cons.mp hm with h | h
    · exact (plain_bytes b hb).1 h.symm
    · exact (plain_bytes 0 (List.all_eq_true.mp hw 0 h)).1 rfl
  simp [finishDispatch, scanResult, cString_eq _ hn, classifyWord, ha, cursor, LexState.start]


def literalView (s : LexCursor) : Bytes :=
  List.replicate s.escapes 92 ++ s.unread

def rawView (s : LexCursor) : Bytes := s.past.reverse ++ s.unread

def LiteralRun (escapes : Nat) (input : Bytes) : Prop :=
  ((input.dropWhile (· == 92)).head? = some 10 →
    (escapes + (input.takeWhile (· == 92)).length) % 2 = 0) ∧
  (input.dropWhile (· == 92)).head? ≠ some 255

theorem literalRun_slash (escapes : Nat) (tail : Bytes) :
    LiteralRun escapes (92 :: tail) ↔ LiteralRun (escapes + 1) tail := by
  simp [LiteralRun, ← Nat.add_assoc, Nat.add_right_comm]

theorem literalRun_byte (escapes : Nat) (b : UInt8) (tail : Bytes) (hb : b ≠ 92) :
    LiteralRun escapes (b :: tail) ↔ ¬(b = 10 ∧ escapes % 2 = 1) ∧ b ≠ 255 := by
  simp [LiteralRun, hb]

private theorem rawRun_views (s : LexCursor) (input : Bytes)
    (h : LiteralRun s.escapes input) :
    let (ch, next) := rawRun s input
    ch.toList ++ literalView next = List.replicate s.escapes 92 ++ input ∧
    rawView next = s.past.reverse ++ input ∧
    next.currentLine = s.currentLine ∧ next.firstError = s.firstError ∧
    (ch = none → literalView next = []) := by
  induction input generalizing s with
  | nil =>
    by_cases he : s.escapes = 0
    · simp [rawRun, he, literalView, rawView]
    · have hs : s.escapes - 1 + 1 = s.escapes := by omega
      simp [rawRun, he, literalView, rawView, ← List.replicate_succ, hs]
  | cons b tail ih =>
    by_cases hb : b = 92
    · subst b
      have ht := (literalRun_slash s.escapes tail).mp h
      have hr := ih { s with past := 92 :: s.past, escapes := s.escapes + 1 } ht
      simpa [rawRun, List.replicate_succ', List.reverse_cons, List.append_assoc] using hr
    · obtain ⟨hn, hff⟩ := (literalRun_byte s.escapes b tail hb).mp h
      by_cases he : s.escapes = 0
      · simp [rawRun, hff, hb, he, literalView, rawView, List.append_assoc]
      · have hs : s.escapes - 1 + 1 = s.escapes := by omega
        have hr := congrArg (fun k => List.replicate k (92 : UInt8) ++ (b :: tail)) hs
        simpa [rawRun, hff, hb, hn, he, literalView, rawView, List.replicate_succ] using hr

private theorem rawRun_ready (s : LexCursor) (input : Bytes) (h : LiteralRun s.escapes input) :
    let (ch, next) := rawRun s input
    if ch = some 92 then next.unread.head? ≠ some 92 else next.escapes = 0 := by
  induction input generalizing s with
  | nil => simp only [rawRun]; split <;> simp_all
  | cons b tail ih =>
    by_cases hb : b = 92
    · subst b
      simpa [rawRun] using ih _ ((literalRun_slash s.escapes tail).mp h)
    · obtain ⟨hn, hff⟩ := (literalRun_byte s.escapes b tail hb).mp h
      by_cases he : s.escapes = 0 <;> simp [rawRun, hff, hb, hn, he]

private theorem read_views (s : LexCursor) (h : s.escapes = 0 → LiteralRun 0 s.unread) :
    (read s).1.toList ++ literalView (read s).2 = literalView s ∧
    rawView (read s).2 = rawView s ∧
    (read s).2.currentLine = s.currentLine ∧ (read s).2.firstError = s.firstError ∧
    ((read s).1 = none → literalView (read s).2 = []) := by
  by_cases he : s.escapes = 0
  · rw [Lex.read, ite_eq_left he]
    have hn : LiteralRun s.escapes s.unread := he ▸ h he
    have hr := rawRun_views s s.unread hn
    cases hraw : rawRun s s.unread
    simpa [hraw, literalView, rawView] using hr
  · have hs : s.escapes - 1 + 1 = s.escapes := by omega
    have hr := congrArg (fun k => List.replicate k (92 : UInt8) ++ s.unread) hs
    simpa [Lex.read, he, literalView, rawView, List.replicate_succ] using hr

def SingleReady (s : LexCursor) (odd : Bool) : Prop :=
  odd = true ∨ s.escapes ≠ 0 → s.unread.head? ≠ some 92

theorem read_ready (s : LexCursor) (odd : Bool) (h : SingleReady s odd)
    (hsafe : s.escapes = 0 → LiteralRun 0 s.unread) (b : UInt8)
    (hr : (read s).1 = some b) : SingleReady (read s).2 (if b = 92 then !odd else false) := by
  have hs : if (read s).1 = some 92 then
      (read s).2.unread.head? ≠ some 92 else (read s).2.escapes = 0 := by
    by_cases he : s.escapes = 0
    · rw [Lex.read, ite_eq_left he]
      have hh := rawRun_ready s s.unread (he ▸ hsafe he)
      cases hraw : rawRun s s.unread
      simpa [hraw] using hh
    · simpa [Lex.read, he] using h (Or.inr he)
  rw [hr] at hs
  by_cases hb : b = 92
  · have hu : (read s).2.unread.head? ≠ some 92 := by simpa [hb] using hs
    intro _
    exact hu
  · have he : (read s).2.escapes = 0 := by simpa [hb] using hs
    simp [SingleReady, hb, he]

private def afterQuotedLF : Bytes → Prop
  | [] => True
  | b :: tail =>
    space b = false ∧
      (b = 35 → ∃ c, tail.head? = some c ∧ protectedHash c = true)

def singleBody (odd : Bool) : Bytes → Prop
  | [] => True
  | b :: tail =>
    if b = 92 then singleBody (!odd) tail
    else b ≠ 39 ∧
      (b = 10 → odd = false ∧ afterQuotedLF tail) ∧
      singleBody false tail ∧ b ≠ 255

def SingleSafe (w : Bytes) : Prop := singleBody false w

private theorem singleBody_other (odd : Bool) (b : UInt8) (tail : Bytes) (h : b ≠ 92) :
    singleBody odd (b :: tail) ↔
      b ≠ 39 ∧ (b = 10 → odd = false ∧ afterQuotedLF tail) ∧
      singleBody false tail ∧ b ≠ 255 := by
  simp [singleBody, h]

private theorem single_head_run (w rest : Bytes) (odd : Bool) (hw : singleBody odd w) :
    LiteralRun (if odd then 1 else 0) (w ++ 39 :: rest) := by
  induction w generalizing odd with
  | nil => simp [LiteralRun]
  | cons b tail ih =>
    by_cases hbs : b = 92
    · subst b
      have ht : singleBody (!odd) tail := by simpa [singleBody] using hw
      obtain ⟨hl, hff⟩ := ih (!odd) ht
      rw [List.cons_append, literalRun_slash]
      refine ⟨?_, hff⟩
      intro h
      have he := hl h
      cases odd <;> simp_all <;> omega
    · obtain ⟨_, hl, _, hff⟩ := (singleBody_other odd b tail hbs).mp hw
      rw [List.cons_append, literalRun_byte _ _ _ hbs]
      refine ⟨?_, hff⟩
      rintro ⟨hb, hn⟩
      simp [(hl hb).1] at hn

private theorem single_reader_safe (s : LexCursor) (w rest : Bytes) (odd : Bool)
    (hview : literalView s = w ++ 39 :: rest) (hw : singleBody odd w)
    (hready : SingleReady s odd) (he : s.escapes = 0) : LiteralRun 0 s.unread := by
  cases odd
  · simpa [literalView, he] using (show LiteralRun 0 (literalView s) from hview ▸ single_head_run w rest false hw)
  · have hn := hready (Or.inl rfl)
    have hu : s.unread = w ++ 39 :: rest := by simpa [literalView, he] using hview
    rw [hu]
    cases w with
    | nil => simp [LiteralRun]
    | cons b tail =>
      have hb : b ≠ 92 := by simpa [hu] using hn
      have hff := ((singleBody_other true b tail hb).mp hw).2.2.2
      simp [literalRun_byte _ _ _ hb, hff]

theorem read_chunk (s : LexCursor) (b : UInt8) (tail : Bytes)
    (hview : literalView s = b :: tail)
    (hs : s.escapes = 0 → LiteralRun 0 s.unread) :
    (read s).1 = some b ∧ literalView (read s).2 = tail ∧
      rawView (read s).2 = rawView s ∧ (read s).2.currentLine = s.currentLine ∧
      (read s).2.firstError = s.firstError := by
  have ⟨hv, hr, hl, hd, hn⟩ := read_views s hs
  rw [hview] at hv
  rcases hh : read s with ⟨ch, next⟩
  rw [hh] at hv hr hl hd hn
  cases ch with
  | none =>
    simp [hn rfl] at hv
  | some c =>
    have heq : c = b ∧ literalView next = tail := List.cons.inj hv
    exact ⟨congrArg some heq.1, heq.2, hr, hl, hd⟩

private theorem read_single (s : LexCursor) (w rest : Bytes) (odd : Bool)
    (hview : literalView s = w ++ 39 :: rest) (hsafe : singleBody odd w)
    (hready : SingleReady s odd) :
    (read s).1 = some (w.headD 39) ∧
      literalView (read s).2 = (w ++ 39 :: rest).tail ∧
      rawView (read s).2 = rawView s ∧ (read s).2.currentLine = s.currentLine ∧
      (read s).2.firstError = s.firstError := by
  have hs := single_reader_safe s w rest odd hview hsafe hready
  cases w with
  | nil => exact read_chunk s 39 rest hview hs
  | cons b tail => exact read_chunk s b (tail ++ 39 :: rest) hview hs

def QuoteBoundary : Bytes → Prop
  | [] => True
  | b :: _ => wordEnd b = true

private theorem wordEnd_not_slash (b : UInt8) (h : wordEnd b = true) : b ≠ 92 := by
  rintro rfl
  contradiction

private theorem wordEnd_not_ff (b : UInt8) (h : wordEnd b = true) : b ≠ 255 := by
  rintro rfl
  contradiction

theorem cursor_of_view (s : LexCursor) (rest : Bytes) (hd : QuoteBoundary rest)
    (h : literalView s = rest) :
    s.unread = rest ∧ s.escapes = 0 := by
  cases he : s.escapes with
  | zero => exact ⟨by simpa [literalView, he] using h, rfl⟩
  | succ e =>
    cases rest with
    | nil => simp [literalView, he, List.replicate_succ] at h
    | cons d rest =>
      have hh : 92 = d := (List.cons.inj (by simpa [literalView, he, List.replicate_succ] using h)).1
      exact False.elim (wordEnd_not_slash d hd hh.symm)

theorem finish_quoted_boundary (ctx : Ctx) (env : Env) (s : LexCursor) (fuel : Nat)
    (last : Option Quote) (rev : Bytes) (hd : QuoteBoundary s.unread) (he : s.escapes = 0) :
    scanWord ctx env (fuel + 1) (read s).1 .bare last rev (read s).2 =
      (some rev.reverse, s) := by
  cases s with
  | mk unread n past escapes diag =>
    change escapes = 0 at he
    subst escapes
    cases unread with
    | nil => rfl
    | cons d rest =>
      have hb : wordEnd d = true := hd
      have hbs := wordEnd_not_slash d hb
      simp [Lex.read, rawRun, hbs, wordEnd_not_ff d hb, scanWord, hb, unget]

private theorem keepHash_read (s : LexCursor) (b : UInt8) (rest : Bytes)
    (hv : literalView s = b :: rest) (hb : protectedHash b = true) :
    ∃ next, read s = (some b, next) ∧ unget (some b) next = s := by
  have hbs : b ≠ 92 := by rintro rfl; contradiction
  have hff : b ≠ 255 := by rintro rfl; contradiction
  have hz : s.escapes = 0 := by
    cases he : s.escapes with
    | zero => rfl
    | succ e =>
      have hh : 92 = b := (List.cons.inj (by simpa [literalView, he, List.replicate_succ] using hv)).1
      exact False.elim (hbs hh.symm)
  have hu : s.unread = b :: rest := by simpa [literalView, hz] using hv
  cases s with
  | mk unread n past escapes diag =>
    change unread = b :: rest at hu
    change escapes = 0 at hz
    subst unread
    subst escapes
    refine ⟨{ unread := rest, currentLine := n, past := b :: past, firstError := diag }, ?_, rfl⟩
    simp [Lex.read, rawRun, hbs, hff]

private theorem quotedLine_literal (s : LexCursor) (w rest : Bytes) (hs : afterQuotedLF w)
    (hch : (read { s with currentLine := s.currentLine + 1 }).1 = some (w.headD 39))
    (hv : literalView (read { s with currentLine := s.currentLine + 1 }).2 =
      (w ++ 39 :: rest).tail) :
    quotedLine s = read { s with currentLine := s.currentLine + 1 } := by
  let start := { s with currentLine := s.currentLine + 1 }
  change (read start).1 = some (w.headD 39) at hch
  change literalView (read start).2 = _ at hv
  rcases hr : read start with ⟨ch, next⟩
  rw [hr] at hch hv
  have hc : ch = some (w.headD 39) := hch
  subst ch
  have hspace : space (w.headD 39) = false := by
    cases w with
    | nil => decide
    | cons b tail => exact hs.1
  have htake : takeUntil (fun b => !space b) (start.weight + 1) start =
      (some (w.headD 39), next) := by
    rw [takeUntil, hr]
    simp at hspace
    simp [hspace]
  change (if (takeUntil (fun b => !space b) (start.weight + 1) start).1 = some 35 then _
    else takeUntil (fun b => !space b) (start.weight + 1) start) = _
  rw [htake]
  by_cases hhash : w.headD 39 = 35
  · cases w with
    | nil => contradiction
    | cons b tail =>
      change b = 35 at hhash
      subst b
      obtain ⟨c, hc, hp⟩ := hs.2 rfl
      cases tail with
      | nil => simp at hc
      | cons c' tail =>
        simp only [List.head?_cons, Option.some.injEq] at hc
        subst c'
        have ⟨done, hread, hback⟩ := keepHash_read next c (tail ++ 39 :: rest) hv hp
        simp [hread, hp, hback]
  · simp at hhash
    simp [hhash]

def SingleResult (s : LexCursor) (w rev rest : Bytes)
    (out : Expansion) : Prop :=
  out.1 = some (rev.reverse ++ w) ∧
  out.2.unread = rest ∧ out.2.escapes = 0 ∧
  rawView out.2 = rawView s ∧ out.2.currentLine = s.currentLine + w.count 10 ∧
  out.2.firstError = s.firstError

theorem scanSingle (ctx : Ctx) (env : Env) (s : LexCursor) (w rest rev : Bytes)
    (last : Option Quote) (fuel : Nat) (odd : Bool) (hd : QuoteBoundary rest)
    (hv : literalView s = w ++ 39 :: rest) (hs : singleBody odd w) (hready : SingleReady s odd)
    (enough : w.length + 2 ≤ fuel) :
    SingleResult s w rev rest
      (scanWord ctx env fuel (read s).1 .single last rev (read s).2) := by
  induction w generalizing s last rev fuel odd with
  | nil =>
    rcases fuel with _ | _ | fuel
    · omega
    · simp at enough
    · have ⟨hch, hview, hr, hl, he⟩ := read_single s [] rest odd hv hs hready
      have ⟨hu, hz⟩ := cursor_of_view (read s).2 rest hd hview
      have hend : QuoteBoundary (read s).2.unread := by rw [hu]; exact hd
      change (read s).1 = some 39 at hch
      rw [hch, scanWord]
      change SingleResult s [] rev rest
        (scanWord ctx env (fuel + 1) (read (read s).2).1 .bare last rev (read (read s).2).2)
      rw [finish_quoted_boundary ctx env (read s).2 fuel last rev hend hz]
      simpa [SingleResult] using ⟨hu, hz, hr, hl, he⟩
  | cons b tail ih =>
    rcases fuel with _ | fuel
    · omega
    · have hf : tail.length + 2 ≤ fuel := by
        simp only [List.length_cons] at enough
        omega
      obtain ⟨hch, hview, hr, hl, he⟩ := read_single s (b :: tail) rest odd hv hs hready
      have hsq : b ≠ 39 := by
        by_cases hbs : b = 92
        · simp [hbs]
        · exact ((singleBody_other odd b tail hbs).mp hs).1
      have htail : singleBody (if b = 92 then !odd else false) tail := by
        by_cases hbs : b = 92
        · simpa [singleBody, hbs] using hs
        · rw [ite_eq_right hbs]
          exact ((singleBody_other odd b tail hbs).mp hs).2.2.1
      change (read s).1 = some b at hch
      have hready' := read_ready s odd hready (single_reader_safe s _ rest odd hv hs hready) b hch
      change literalView (read s).2 = tail ++ 39 :: rest at hview
      rw [hch, scanWord]
      by_cases hlf : b = 10
      · subst b
        let start := { (read s).2 with currentLine := (read s).2.currentLine + 1 }
        have hview' : literalView start = tail ++ 39 :: rest := hview
        have hready'' : SingleReady start false := by simpa [SingleReady, start] using hready'
        have htail' : singleBody false tail := by simpa using htail
        have ⟨hch', hv', _, _, _⟩ := read_single start tail rest false hview' htail' hready''
        have hline : afterQuotedLF tail :=
          ((singleBody_other odd 10 tail (by decide)).mp hs).2.1 rfl |>.2
        have hskip := quotedLine_literal (read s).2 tail rest hline hch' hv'
        have hi := ih start (10 :: rev) last fuel false hview' htail' hready'' hf
        simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, hskip]
        change SingleResult s (10 :: tail) rev rest
          (scanWord ctx env fuel (read start).1 .single last (10 :: rev) (read start).2)
        obtain ⟨hi₁, hi₂, hi₃, hi₄, hi₅, hi₆⟩ := hi
        refine ⟨by simpa [List.append_assoc] using hi₁, hi₂, hi₃, hi₄.trans hr, ?_, hi₆.trans he⟩
        rw [hi₅]
        change (read s).2.currentLine + 1 + tail.count 10 = s.currentLine + (10 :: tail).count 10
        simp [hl, Nat.add_comm, Nat.add_assoc]
      · have hi := ih (read s).2 (b :: rev) (some .single) fuel _ hview htail hready' hf
        simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ite_false,
          hlf, quote, hsq, bne_self_eq_false]
        obtain ⟨hi₁, hi₂, hi₃, hi₄, hi₅, hi₆⟩ := hi
        refine ⟨by simpa [List.append_assoc] using hi₁, hi₂, hi₃, hi₄.trans hr, ?_, hi₆.trans he⟩
        simpa [List.count_cons, hlf, hl] using hi₅

theorem lex_single_quoted (ctx : Ctx) (env : Env) (w rest : Bytes) (n : Nat)
    (hs : SingleSafe w) (hd : QuoteBoundary rest) (ha : isAssignment w = false)
    (hnul : 0 ∉ w) :
    lexNext ctx env (LexState.start (39 :: (w ++ 39 :: rest)) n) =
      (.word w, { LexState.start rest (n + w.count 10) with
        past := (39 :: (w ++ [39])).reverse }) := by
  let next := cursor (w ++ 39 :: rest) n [39]
  have hv : literalView next = w ++ 39 :: rest := rfl
  have hf : w.length + 2 ≤ next.weight + 1 := by simp [LexCursor.weight, next, cursor]
  have h := scanSingle ctx env next w rest [] none (next.weight + 1) false hd hv hs (by
    simp [SingleReady, next, cursor]) hf
  have hstart :
      scanWord ctx env (next.weight + 2) (some 39) .bare none [] next =
        scanWord ctx env (next.weight + 1) (read next).1 .single none [] (read next).2 := rfl
  change finishDispatch false
    (dispatch ctx env false ((39 :: (w ++ 39 :: rest)).length + 1)
      (cursor (39 :: (w ++ 39 :: rest)) n [])) = _
  rw [List.length_cons, dispatch, read_literal _ _ _ _ (by decide) (by decide)]
  change finishDispatch false (Dispatch.emit
    (scanResult classifyWord (scanWord ctx env (next.weight + 2) (some 39) .bare none [] next)).1,
    (scanWord ctx env (next.weight + 2) (some 39) .bare none [] next).2) = _
  rw [hstart]
  let out := scanWord ctx env (next.weight + 1) (read next).1 .single none [] (read next).2
  change SingleResult next w [] rest out at h
  obtain ⟨htext, hu, he, hr, hl, hdg⟩ := h
  have hp : out.2.past = (39 :: (w ++ [39])).reverse := by
    have hh : out.2.past.reverse ++ rest =
        (39 :: (w ++ [39])) ++ rest := by
      simpa [rawView, next, cursor, hu, List.append_assoc] using hr
    simpa using congrArg List.reverse (List.append_cancel_right hh)
  have hc : out.2 = cursor rest (n + w.count 10) (39 :: (w ++ [39])).reverse := by
    cases hz : out.2
    simp_all [cursor, next]
  have ht : out.1 = some w := by simpa using htext
  change finishDispatch false (.emit (scanResult classifyWord out).1, out.2) = _
  simp [finishDispatch, scanResult, ht, hc, cString_eq w hnul, classifyWord, ha, cursor, LexState.start]

private def traceCtx : Ctx :=
  { home := some (bytes "/real"), userHomes := [(bytes "u", bytes "/u")] }

private def traceEnv : Env :=
  ⟨[("A", "v"), ("AB", "w"), ("1", "one"), ("H", "sh"), ("E", ""),
      ("W", "a;b $A\n"), ("K", "X=1"), ("HOME", "/g")].map
    fun (k, v) => ⟨bytes k, bytes v, false⟩⟩

private def traceEnd (input : String) (line : Nat) : LexState :=
  { LexState.start [] line with past := (bytes input).reverse, eof := true }

example : lexAll traceCtx traceEnv (bytes "x\r\ny") 1 =
    ([.word (bytes "x"), .newline, .word (bytes "y"), .newline, .eof], traceEnd "x\r\ny" 2) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "x#y #z\n") 1 =
    ([.word (bytes "x#y"), .newline, .newline, .eof], traceEnd "x#y #z\n" 2) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "'x\n  #\nDROP\n  y'") 1 =
    ([.word (bytes "x\n\ny"), .newline, .eof], traceEnd "'x\n  #\nDROP\n  y'" 3) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "a\\\\\\\nb") 1 =
    ([.word (bytes "a\\b"), .newline, .eof], traceEnd "a\\\\\\\nb" 2) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "\\u0041\\U0001F600") 1 =
    ([.word (bytes "A😀"), .newline, .eof], traceEnd "\\u0041\\U0001F600" 1) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "x\\101\\377\\000z") 1 =
    ([.word [120, 65, 255], .newline, .eof], traceEnd "x\\101\\377\\000z" 1) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "\\0\nnext") 1 =
    ([.error], { LexState.start (bytes "next") 1 with past := (bytes "\\0\n").reverse, firstError := some (bytes "invalid octal escape") }) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "$A\\\\\\\nq") 1 =
    ([.word (bytes "v\nq"), .newline, .eof], traceEnd "$A\\\\\\\nq" 2) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "a\"~\" 'a'~ a\"\"~ \"\"~ $M~") 1 =
    ([.word (bytes "a/g"), .word (bytes "a/g"), .word (bytes "a~"), .word (bytes "/g"),
      .word (bytes "~"), .newline, .eof], traceEnd "a\"~\" 'a'~ a\"\"~ \"\"~ $M~" 1) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "\"A=B\" A\\=x $K A\" =\"x") 1 =
    ([.equals (bytes "A=B"), .equals (bytes "A=x"), .equals (bytes "X=1"),
      .word (bytes "A =x"), .newline, .eof], traceEnd "\"A=B\" A\\=x $K A\" =\"x" 1) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "% %1%2 9% z%if") 1 =
    ([.word (bytes "%"), .word (bytes "%1%2"), .word (bytes "9%"), .word (bytes "z%if"),
      .newline, .eof], traceEnd "% %1%2 9% z%if" 1) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "%if  #{a#{b}c} %elif #{#}x}") 1 =
    ([.ifStart, .format (bytes "#{a#{b}c}"), .elif, .format (bytes "#{#}x}"), .newline, .eof],
      traceEnd "%if  #{a#{b}c} %elif #{#}x}" 1) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "%if\n#{x}\n") 1 =
    ([.ifStart, .newline, .newline, .newline, .eof], traceEnd "%if\n#{x}\n" 3) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "%if #{unfinished\nx") 1 =
    ([.ifStart, .error], { LexState.start (bytes "x") 1 with
      past := (bytes "%if #{unfinished\n").reverse }) := by
  decide +kernel

example : lexAll traceCtx traceEnv (bytes "${A-Z} tail") 1 =
    ([.error], { LexState.start (bytes "Z} tail") 1 with past := (bytes "${A-").reverse, firstError := some (bytes "invalid environment variable") }) := by
  decide +kernel

private def traceTokens (input : Bytes) : List Token := (lexAll traceCtx traceEnv input 1).1

example :
    traceTokens (bytes "x" ++ [0] ++ bytes "tail y 'a" ++ [0] ++ bytes "b' " ++ [92, 0] ++
      bytes "c # comment" ++ [0] ++ bytes "tail\n" ++ [0] ++ bytes "line\n") =
      [.word [120], .word [121], .word [97], .word [], .newline, .word [], .newline, .newline, .eof] :=
  by decide +kernel

example :
    traceTokens (bytes "%if" ++ [0] ++ bytes "tail\n%if #{x" ++ [0] ++ bytes "y}\n") =
      [.ifStart, .word [], .newline, .ifStart, .format (bytes "#{x"), .newline, .newline, .eof] :=
  by decide +kernel

private def word (text : String) : Token := .word (bytes text)

example : traceTokens (bytes "send-keys \"a\\000\\377b\"") =
    [word "send-keys", word "a", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-message $\\000") =
    [word "display-message", word "$", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "list-sessions -\\000") =
    [word "list-sessions", word "-", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\000") = [.word [], .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-menu \"\\000x\" a k { list-sessions }") =
    [word "display-menu", .word [], word "a", word "k", .lbrace, word "list-sessions",
      .rbrace, .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-message \"a\\U00000000b\"") =
    [word "display-message", word "a", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-message \"a\\u0000b\"") =
    [word "display-message", word "a", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "A=a\\000b A\\000=b") =
    [.equals (bytes "A=a"), word "A", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "%if #{a" ++ [0] ++ bytes "b}") =
    [.ifStart, .format (bytes "#{a"), .newline, .eof] := by decide +kernel

example : traceTokens (bytes "a\\000\\7") = [.error] := by decide +kernel

example : traceTokens (bytes "display-message x" ++ [0xff] ++ bytes "y") =
    [word "display-message", word "x", word "y", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-message 'a" ++ [0xff] ++ bytes "b'") =
    [word "display-message", word "a", word "b", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-message \"a" ++ [0xff] ++ bytes "b\"") =
    [word "display-message", word "a", word "b", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-message a" ++ [0xff] ++ bytes " ; display-message b") =
    [word "display-message", word "a", .semicolon, word "display-message", word "b",
      .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-message a " ++ [0xff] ++ bytes " display-message b") =
    [word "display-message", word "a", .newline, word "display-message", word "b", .eof] := by
  decide +kernel

example : traceTokens ([0xff] ++ bytes "display-message a") =
    [.newline, word "display-message", word "a", .eof] := by decide +kernel

example : traceTokens (bytes "display-message a ;" ++ [0xff] ++ bytes " display-message b") =
    [word "display-message", word "a", .semicolon, .newline, word "display-message",
      word "b", .eof] := by decide +kernel

example : traceTokens (bytes "display-message a" ++ [0xff, 0xff] ++ bytes "b") =
    [word "display-message", word "a", .newline, word "b", .eof] := by decide +kernel

example : lexAll traceCtx traceEnv
    (bytes "display-message a " ++ [0xff, 0xff] ++ bytes " display-message b") 1 =
    ([word "display-message", word "a", .newline, .eof],
      { LexState.start (bytes " display-message b") 1 with
        past := (bytes "display-message a " ++ [0xff, 0xff]).reverse, eof := true }) := by
  decide +kernel

example : traceTokens (bytes "display-message a #c" ++ [0xff] ++ bytes "\ndisplay-message b") =
    [word "display-message", word "a", .newline, word "display-message", word "b",
      .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-message a" ++ [92, 0xff]) =
    [word "display-message", .error] := by decide +kernel

example : traceTokens (bytes "display-message a" ++ [92, 92, 0xff]) =
    [word "display-message", word "a\\", .newline, .eof] := by decide +kernel

example : traceTokens (bytes "display-message { a" ++ [0xff] ++ bytes " }") =
    [word "display-message", .lbrace, word "a", .rbrace, .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\U0010ffff") =
    [.word [0xf4, 0x8f, 0xbf, 0xbf], .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\U00110000") =
    [.word [0xf4, 0x90, 0x80, 0x80], .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\U001fffff") =
    [.word [0xf7, 0xbf, 0xbf, 0xbf], .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\U00200000") =
    [.word [0xf8, 0x88, 0x80, 0x80, 0x80], .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\U03ffffff") =
    [.word [0xfb, 0xbf, 0xbf, 0xbf, 0xbf], .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\U04000000") =
    [.word [0xfc, 0x84, 0x80, 0x80, 0x80, 0x80], .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\U7fffffff") =
    [.word [0xfd, 0xbf, 0xbf, 0xbf, 0xbf, 0xbf], .newline, .eof] := by decide +kernel

private def traceDiagnostic (input : String) : List Token × Option Bytes :=
  let (tokens, state) := lexAll traceCtx traceEnv (bytes input) 1
  (tokens, state.diagnostic)

example : traceDiagnostic "\\U80000000" = ([.error], some (bytes "invalid \\U argument")) := by
  decide +kernel

example : traceDiagnostic "\\Uffffffff" = ([.error], some (bytes "invalid \\U argument")) := by
  decide +kernel

example : traceDiagnostic "\\U0000d800" = ([.error], some (bytes "invalid \\U argument")) := by
  decide +kernel

example : traceDiagnostic "\\ud800" = ([.error], some (bytes "invalid \\u argument")) := by
  decide +kernel

example : traceTokens (bytes "￿") = [.word [0xef, 0xbf, 0xbf], .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\u0080") = [.word [0xc2, 0x80], .newline, .eof] := by decide +kernel

example : traceTokens (bytes "\\u0000 \\U00000000") =
    [.word [], .word [], .newline, .eof] := by decide +kernel

end Tmuxspec.Parse
