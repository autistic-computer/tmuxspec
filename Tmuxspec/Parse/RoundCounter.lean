import Tmuxspec.Parse.Round

namespace Tmuxspec.Parse

private def textArgument : Value → Option Bytes
  | .text word => some word
  | .block _ => none

private structure CommandShape where
  entry : Nat
  line : Nat
  group : Nat
  flags : Args.Flags
  args : List (Option Bytes)
deriving DecidableEq

private def commandShape : Cmd → CommandShape
  | .mk i line group flags args => ⟨i, line, group, flags, args.map textArgument⟩

private theorem textArguments_eq {args : List Value} {words : List Bytes}
    (same : args.map textArgument = words.map some) : args = words.map Value.text := by
  induction words generalizing args with
  | nil => simpa using same
  | cons word words ih =>
    cases args with
    | nil => simp at same
    | cons arg args =>
      obtain ⟨head, tail⟩ := List.cons.inj same
      cases arg with
      | text value => simp [Option.some.inj head, ih tail]
      | block _ => simp [textArgument] at head

private theorem parsedTextCommand {result : Except Bytes Cmd}
    {i line group : Nat} {flags : Args.Flags} {words : List Bytes}
    (shape : result.toOption.map commandShape = some ⟨i, line, group, flags, words.map some⟩) :
    result = .ok (.mk i line group flags (words.map Value.text)) := by
  cases result with
  | error _ => simp [Except.toOption] at shape
  | ok cmd =>
    cases cmd
    simp only [Except.toOption, Option.map_some, commandShape, Option.some.injEq,
      CommandShape.mk.injEq] at shape
    obtain ⟨rfl, rfl, rfl, rfl, args⟩ := shape
    rw [textArguments_eq args]

private def checkTrace (s : LexState) : List Token → Bool
  | [] => decide (s.line = 0)
  | token :: rest =>
    let (actual, next) := lexNext (stringCtx {}) .empty s
    decide (s.line = 0 ∧ actual = token) && checkTrace next rest

private theorem trace_of_check {s : LexState} {tokens : List Token}
    (checked : checkTrace s tokens = true) : LexTrace (stringCtx {}) .empty 0 s tokens := by
  induction tokens generalizing s with
  | nil => exact .done s (of_decide_eq_true checked)
  | cons token rest ih =>
    generalize step : lexNext (stringCtx {}) .empty s = result at checked
    obtain ⟨actual, next⟩ := result
    simp only [checkTrace, step, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨line, rfl⟩, remaining⟩ := checked
    exact .step line step (ih remaining)

private theorem parseSingleton {input : String} (name : String) (args : List String) {cmd : Cmd}
    (parsed : parseCmd table 0 0 ((name :: args).map (Value.text ∘ bytes)) = .ok cmd)
    (enough : (flatTokens [(name :: args).map bytes]).length + 2 ≤
      tokenBudget (Lex.cString (bytes input)))
    (checked : checkTrace (LexState.start (Lex.cString (bytes input)) 0)
      (flatTokens [(name :: args).map bytes] ++ [.newline, .eof]) = true) :
    (parseString {} .empty (bytes input)).result = .ok [cmd] := by
  let words := (name :: args).map bytes
  refine (parseString_flat {} .empty (bytes input) [words] [cmd] ?_ ?_ rfl ?_
    enough (trace_of_check checked)).1
  · simp [words]
  · intros
    exact Or.inr rfl
  · intro i hi
    have zero : i = 0 := Nat.lt_one_iff.mp hi
    subst i
    simpa only [words, List.getElem_cons_zero, List.map_map] using parsed

private theorem printCounterexample {input output : String} {cs reparsed : List Cmd}
    (initial : (parseString {} .empty (bytes input)).result = .ok cs)
    (printed : printList table cs = bytes output)
    (again : (parseString {} .empty (bytes output)).result = .ok reparsed)
    (different : reparsed ≠ cs)
    (locations : cs.map (replaceLocation 0 0) = cs) :
    (parseString {} .empty (bytes input)).result = .ok cs ∧
      printList table cs = bytes output ∧
      (parseString {} .empty (bytes output)).result = .ok reparsed ∧
      reparsed ≠ cs ∧ ¬ Printable {} cs := by
  refine ⟨initial, printed, again, different, ?_⟩
  intro printable
  have same := (parseString_printList {} .empty cs printable).1
  rw [printed, again, locations] at same
  exact different (Except.ok.inj same)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem optional_flag_print_loses_value :
    let cs := [repeatedOmission]
    let reparsed := [Cmd.mk 56 0 0 [(Args.ascii 'D', ⟨1, true, []⟩)] []]
    (parseString {} .empty (bytes "resize-pane -D -D7")).result = .ok cs ∧
      printList table cs = bytes "resize-pane -D --" ∧
      (parseString {} .empty (bytes "resize-pane -D --")).result = .ok reparsed ∧
      reparsed ≠ cs ∧ ¬ Printable {} cs := by
  apply printCounterexample
  · apply parseSingleton "resize-pane" ["-D", "-D7"]
    · apply parsedTextCommand (words := [])
      decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · apply parseSingleton "resize-pane" ["-D", "--"]
    · apply parsedTextCommand (words := [])
      decide +kernel
    · decide +kernel
    · decide +kernel
  · simp [repeatedOmission]
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem double_dash_print_loses_separator :
    let cs := [dashedPositional]
    let reparsed := [Cmd.mk 17 0 0 [(Args.ascii 'p', ⟨1, false, []⟩)] []]
    (parseString {} .empty (bytes "display-message -- -p")).result = .ok cs ∧
      printList table cs = bytes "display-message -p" ∧
      (parseString {} .empty (bytes "display-message -p")).result = .ok reparsed ∧
      reparsed ≠ cs ∧ ¬ Printable {} cs := by
  apply printCounterexample
  · apply parseSingleton "display-message" ["--", "-p"]
    · apply parsedTextCommand (words := [bytes "-p"])
      decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · apply parseSingleton "display-message" ["-p"]
    · apply parsedTextCommand (words := [])
      decide +kernel
    · decide +kernel
    · decide +kernel
  · simp [dashedPositional]
  · rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem single_quote_print_doubles_backslash :
    let cs := [Cmd.mk 66 0 0 [] [.text (bytes "a\"b\\c")]]
    let reparsed := [Cmd.mk 66 0 0 [] [.text (bytes "a\"b\\\\c")]]
    (parseString {} .empty (bytes "send-keys 'a\"b\\c'")).result = .ok cs ∧
      printList table cs = bytes "send-keys 'a\"b\\\\c'" ∧
      (parseString {} .empty (bytes "send-keys 'a\"b\\\\c'")).result = .ok reparsed ∧
      reparsed ≠ cs ∧ ¬ Printable {} cs := by
  apply printCounterexample
  · apply parseSingleton "send-keys" ["a\"b\\c"]
    · apply parsedTextCommand (words := [_])
      decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel
  · apply parseSingleton "send-keys" ["a\"b\\\\c"]
    · apply parsedTextCommand (words := [_])
      decide +kernel
    · decide +kernel
    · decide +kernel
  · have different : bytes "a\"b\\\\c" ≠ bytes "a\"b\\c" := by decide +kernel
    simpa using different
  · rfl

end Tmuxspec.Parse
