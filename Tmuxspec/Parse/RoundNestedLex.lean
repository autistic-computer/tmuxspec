import Tmuxspec.Parse.RoundLex

namespace Tmuxspec.Parse

open Lex

mutual
  def printedNested : List NestedCommand → Bytes
    | [] => []
    | (name, args) :: rest =>
      escape name ++ printedNestedArgs args ++
        (if rest.isEmpty then [] else 32 :: 59 :: 32 :: printedNested rest)

  def printedNestedArgs : List NestedArg → Bytes
    | [] => []
    | .text word :: rest => 32 :: (escape word ++ printedNestedArgs rest)
    | .block cs :: rest =>
      32 :: 123 :: 32 :: (printedNested cs ++ 32 :: 125 :: printedNestedArgs rest)
end

mutual
  theorem printedNested_noNul (cs : List NestedCommand) : 0 ∉ printedNested cs := by
    cases cs with
    | nil => simp [printedNested]
    | cons cmd rest =>
      obtain ⟨name, args⟩ := cmd
      have tail := printedNested_noNul rest
      rw [printedNested]
      by_cases empty : rest.isEmpty <;>
        simp [empty, escape_noNul, printedNestedArgs_noNul args, tail]
  termination_by sizeOf cs

  private theorem printedNestedArgs_noNul (args : List NestedArg) :
      0 ∉ printedNestedArgs args := by
    cases args with
    | nil => simp [printedNestedArgs]
    | cons arg rest =>
      cases arg with
      | text word => simp [printedNestedArgs, escape_noNul, printedNestedArgs_noNul rest]
      | block cs => simp [printedNestedArgs, printedNested_noNul cs, printedNestedArgs_noNul rest]
  termination_by sizeOf args
end

mutual
  inductive NestedSimple : List NestedCommand → Prop where
    | nil : NestedSimple []
    | cons : Simple name → NestedSimpleArgs args → NestedSimple rest →
        NestedSimple ((name, args) :: rest)

  inductive NestedSimpleArgs : List NestedArg → Prop where
    | nil : NestedSimpleArgs []
    | text : Simple word → NestedSimpleArgs rest → NestedSimpleArgs (.text word :: rest)
    | block : NestedSimple cs → NestedSimpleArgs rest → NestedSimpleArgs (.block cs :: rest)
end

private theorem trace_lbrace {ctx : Ctx} {env : Env} {n : Nat} {input past : Bytes}
    {tokens : List Token}
    (trace : LexTrace ctx env n (roundState (32 :: input) n (123 :: 32 :: past)) tokens) :
    LexTrace ctx env n (roundState (32 :: 123 :: 32 :: input) n past) (.lbrace :: tokens) :=
  .step rfl rfl trace

private theorem trace_rbrace {ctx : Ctx} {env : Env} {n : Nat} {input past : Bytes}
    {tokens : List Token}
    (trace : LexTrace ctx env n (roundState input n (125 :: 32 :: past)) tokens) :
    LexTrace ctx env n (roundState (32 :: 125 :: input) n past) (.rbrace :: tokens) :=
  .step rfl rfl trace

private theorem printedNestedArgs_boundary (args : List NestedArg) (suffix : Bytes)
    (boundary : QuoteBoundary suffix) : QuoteBoundary (printedNestedArgs args ++ suffix) := by
  cases args with
  | nil => simpa [printedNestedArgs] using boundary
  | cons a _ => cases a <;> simp only [printedNestedArgs, List.cons_append] <;> rfl

mutual
  private theorem trace_nested {ctx : Ctx} {env : Env} {n : Nat} {cs : List NestedCommand}
      (simple : NestedSimple cs) (suffix : Bytes) (tokens : List Token)
      (boundary : QuoteBoundary suffix)
      (after : ∀ past, LexTrace ctx env n (roundState suffix n past) tokens) (past : Bytes) :
      LexTrace ctx env n (roundState (printedNested cs ++ suffix) n past)
        (nestedTokens cs ++ tokens) := by
    cases simple with
    | nil => simpa [printedNested, nestedTokens] using after past
    | @cons name args rest nameSimple argsSimple restSimple =>
      have cmd (tail : Bytes) (ts : List Token) (bd : QuoteBoundary tail)
          (resume : ∀ p, LexTrace ctx env n (roundState tail n p) ts) :
          LexTrace ctx env n (roundState ((escape name ++ printedNestedArgs args) ++ tail) n past)
            (.word name :: (nestedArgTokens args ++ ts)) := by
        rw [List.append_assoc]
        obtain ⟨consumed, h⟩ := lex_escape_suffix ctx env name
          (printedNestedArgs args ++ tail) past n nameSimple (printedNestedArgs_boundary _ _ bd)
        exact .step rfl h (trace_nested_args argsSimple tail ts bd resume consumed)
      cases rest with
      | nil => simpa [printedNested, nestedTokens] using cmd suffix tokens boundary after
      | cons next rest =>
        simp only [printedNested, nestedTokens, List.isEmpty_cons, Bool.false_eq_true, ite_false,
          List.append_assoc, List.cons_append] at cmd ⊢
        apply cmd (32 :: 59 :: 32 :: (printedNested (next :: rest) ++ suffix))
          (.semicolon :: (nestedTokens (next :: rest) ++ tokens)) (by rfl)
        intro p
        exact trace_separator (trace_space (trace_nested restSimple suffix tokens boundary after _))
  termination_by sizeOf cs

  private theorem trace_nested_args {ctx : Ctx} {env : Env} {n : Nat} {args : List NestedArg}
      (simple : NestedSimpleArgs args) (suffix : Bytes) (tokens : List Token)
      (boundary : QuoteBoundary suffix)
      (after : ∀ past, LexTrace ctx env n (roundState suffix n past) tokens) (past : Bytes) :
      LexTrace ctx env n (roundState (printedNestedArgs args ++ suffix) n past)
        (nestedArgTokens args ++ tokens) := by
    cases simple with
    | nil => simpa [printedNestedArgs, nestedArgTokens] using after past
    | @text word rest wordSimple restSimple =>
      simp only [printedNestedArgs, nestedArgTokens, List.cons_append, List.append_assoc]
      obtain ⟨consumed, h⟩ := lex_escape_suffix ctx env word
        (printedNestedArgs rest ++ suffix) (32 :: past) n wordSimple
        (printedNestedArgs_boundary _ _ boundary)
      exact trace_space (.step rfl h (trace_nested_args restSimple suffix tokens boundary after consumed))
    | @block cs rest csSimple restSimple =>
      simp only [printedNestedArgs, nestedArgTokens, List.cons_append, List.append_assoc,
        List.nil_append]
      apply trace_lbrace
      apply trace_space
      apply trace_nested csSimple (32 :: 125 :: (printedNestedArgs rest ++ suffix))
        (.rbrace :: (nestedArgTokens rest ++ tokens)) (by rfl)
      intro p
      exact trace_rbrace (trace_nested_args restSimple suffix tokens boundary after _)
  termination_by sizeOf args
end

theorem lexTrace_printedNested (ctx : Ctx) (env : Env) (line : Nat) (cs : List NestedCommand)
    (simple : NestedSimple cs) :
    LexTrace ctx env line (LexState.start (printedNested cs) line)
      (nestedTokens cs ++ [.newline, .eof]) := by
  simpa [roundState, LexState.start] using trace_nested simple [] [.newline, .eof] trivial (trace_eof ctx env line) []

def NestedToken : Token → Prop
  | .word _ | .semicolon | .lbrace | .rbrace => True
  | _ => False

mutual
  theorem nestedTokens_inline (cs : List NestedCommand) (t : Token) (mem : t ∈ nestedTokens cs) :
      NestedToken t := by
    cases cs with
    | nil => simp [nestedTokens] at mem
    | cons c rest =>
      cases c with
      | mk name args =>
        rw [nestedTokens] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · trivial
        rcases List.mem_append.mp mem with arg | tail
        · exact nestedArgTokens_inline args t arg
        · cases rest with
          | nil => simp at tail
          | cons next rest =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false] at tail
            rcases List.mem_cons.mp tail with rfl | later
            · trivial
            · exact nestedTokens_inline (next :: rest) t later
  termination_by sizeOf cs
  decreasing_by all_goals subst_vars; simp_wf; omega

  private theorem nestedArgTokens_inline (args : List NestedArg) (t : Token)
      (mem : t ∈ nestedArgTokens args) : NestedToken t := by
    cases args with
    | nil => simp [nestedArgTokens] at mem
    | cons arg rest =>
      cases arg with
      | text word =>
        rw [nestedArgTokens] at mem
        rcases List.mem_cons.mp mem with rfl | later
        · trivial
        · exact nestedArgTokens_inline rest t later
      | block cs =>
        rw [nestedArgTokens] at mem
        rcases List.mem_cons.mp mem with rfl | mem
        · trivial
        rcases List.mem_append.mp mem with mem | later
        · rcases List.mem_append.mp mem with inside | close
          · exact nestedTokens_inline cs t inside
          · cases List.mem_singleton.mp close
            trivial
        · exact nestedArgTokens_inline rest t later
  termination_by sizeOf args
  decreasing_by all_goals subst_vars; simp_wf; omega
end

private theorem trace_prefix_length {ctx : Ctx} {env : Env} {line : Nat} {s : LexState}
    (front tail : List Token) (trace : LexTrace ctx env line s (front ++ tail))
    (noEnd : ∀ t ∈ front, t ≠ .eof) : front.length ≤ s.remaining := by
  induction front generalizing s with
  | nil => simp
  | cons t rest ih =>
    cases trace with
    | step _ step trace =>
      have notEnd : (lexNext ctx env s).1 ≠ .eof := by
        rw [step]
        exact noEnd t (by simp)
      have progress := lexNext_progress ctx env s notEnd
      rw [step] at progress
      have bound := ih trace (fun t mem => noEnd t (List.mem_cons_of_mem _ mem))
      simp only [List.length_cons] at *
      omega

theorem nested_trace_budget {ctx : Ctx} {env : Env} {line : Nat} {input : Bytes}
    {cs : List NestedCommand}
    (trace : LexTrace ctx env line (LexState.start input line) (nestedTokens cs ++ [.newline, .eof])) :
    (nestedTokens cs).length + 2 ≤ tokenBudget input := by
  have bound := trace_prefix_length _ _ trace (fun t h eq => by
    subst t
    exact nestedTokens_inline cs .eof h)
  change (nestedTokens cs).length ≤ input.length + 0 + 1 at bound
  unfold tokenBudget
  omega

end Tmuxspec.Parse
