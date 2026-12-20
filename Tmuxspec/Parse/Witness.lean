import Tmuxspec.Parse.RoundArgv
import Tmuxspec.Parse.RoundEscaped
import Tmuxspec.Parse.RoundNested

namespace Tmuxspec.Parse.Witness

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

deriving instance DecidableEq for Except

def context : Ctx := {}

def environment : Env := Env.empty.put (bytes "TERM") (bytes "xterm-256color")

def splitCommand (line group : Nat) : Cmd :=
  .mk 82 line group [(104, ⟨1, false, []⟩), (108, ⟨1, false, [bytes "20"]⟩)] []

def selectCommand (line group : Nat) : Cmd :=
  .mk 64 line group [(116, ⟨1, false, [bytes "1"]⟩)] []

def displayCommand (line group : Nat) (message : String) : Cmd :=
  .mk 17 line group [] [.text (bytes message)]

def conditional (line group : Nat) (body : List Cmd) : Cmd :=
  .mk 22 line group [] [.text (bytes "true"), .block body]

def flatCommands : List Cmd := [splitCommand 5 1, selectCommand 5 1]

def flatResult : List Cmd := [splitCommand 0 0, selectCommand 0 0]

def nestedCommands : List Cmd :=
  flatCommands ++ [conditional 5 1 [displayCommand 6 2 "ready"]]

def nestedResult : List Cmd :=
  flatResult ++ [conditional 0 0 [displayCommand 0 4 "ready"]]

def escapedCommands : List Cmd := [displayCommand 5 1 "left\tright"]

theorem split_reparsable : Reparsable table (splitCommand 5 1) := by
  refine ⟨table[82]!, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, trivial, Or.inl rfl, by decide +kernel⟩
  · simp [FlagBefore]
  · rw [show table[82]!.template =
      [98, 66, 58, 99, 58, 100, 101, 58, 69, 102, 70, 58, 104, 73, 107, 108, 58, 109, 58, 112, 58, 80, 82, 58, 115, 58, 83, 58, 116, 58, 84, 58, 118, 87, 90] by decide +kernel]
    exact ⟨⟨rfl, rfl, by decide⟩, ⟨rfl, by decide +kernel, rfl, fun _ _ h => by cases h⟩, trivial⟩

theorem select_reparsable : Reparsable table (selectCommand 5 1) := by
  refine ⟨table[64]!, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, trivial, Or.inl rfl, by decide +kernel⟩
  · simp
  · rw [show table[64]!.template =
      [68, 100, 101, 103, 76, 108, 77, 109, 80, 58, 82, 84, 58, 116, 58, 85, 90] by decide +kernel]
    exact ⟨⟨rfl, by decide +kernel, rfl, fun _ _ h => by cases h⟩, trivial⟩

theorem display_reparsable (line group : Nat) (message : String)
    (ordinary : Args.isFlagWord (.text (bytes message)) = false) :
    Reparsable table (displayCommand line group message) := by
  refine ⟨table[17]!, by decide +kernel, by decide +kernel, by decide +kernel, .nil, trivial, trivial, Or.inl ordinary, rfl⟩

theorem parseString_printList_hypotheses_hold : Printable context flatCommands := by
  refine ⟨by simp [flatCommands], ?_, ?_, ?_, ?_⟩
  · simpa only [flatCommands, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      using And.intro split_reparsable select_reparsable
  · simp only [flatCommands, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    decide +kernel
  · simp [flatCommands, splitCommand, selectCommand, commandGroup]
  · simp only [flatCommands, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    decide +kernel

theorem flat_round_trip :
    (parseString context environment (printList table flatCommands)).result = .ok flatResult ∧
    (parseString context environment (printList table flatCommands)).env = environment :=
  parseString_printList context environment flatCommands parseString_printList_hypotheses_hold

example : printList table flatCommands = bytes "split-window -h -l 20 ; select-pane -t 1" := by
  decide +kernel

example : (parseString context environment (printList table flatCommands)).env = environment :=
  flat_round_trip.2

theorem parseCmd_rawWords_hypotheses_hold : Reparsable table (splitCommand 5 1) :=
  split_reparsable

theorem split_words_round_trip :
    parseCmd table 5 1 ((rawWords table (splitCommand 5 1)).map Value.text) =
      .ok (splitCommand 5 1) :=
  parseCmd_rawWords parseCmd_rawWords_hypotheses_hold 5 1

theorem parseArguments_words_hypotheses_hold : ∀ c ∈ flatCommands, ArgvReparsable context c := by
  simp only [flatCommands, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
  exact ⟨⟨split_reparsable, by unfold ArgvWord; decide +kernel, by decide +kernel⟩,
    ⟨select_reparsable, by unfold ArgvWord; decide +kernel, by decide +kernel⟩⟩

theorem argv_round_trip :
    (parseArguments context environment (argvWords flatCommands)).result = .ok flatResult ∧
    (parseArguments context environment (argvWords flatCommands)).env = environment :=
  parseArguments_words context environment flatCommands parseArguments_words_hypotheses_hold

example : (parseArguments context environment (argvWords flatCommands)).env = environment :=
  argv_round_trip.2

theorem parseString_printList_escaped_hypotheses_hold :
    PrintableEscaped context escapedCommands := by
  refine ⟨by simp [escapedCommands], ?_, ?_, by simp [escapedCommands], ?_⟩
  · intro c hc
    simp only [escapedCommands, List.mem_singleton] at hc
    subst c
    exact display_reparsable 5 1 "left\tright" (by decide +kernel)
  · simp only [escapedCommands, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    decide +kernel
  · simp only [escapedCommands, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    decide +kernel

theorem escaped_round_trip :
    (parseString context environment (printList table escapedCommands)).result =
      .ok [displayCommand 0 0 "left\tright"] ∧
    (parseString context environment (printList table escapedCommands)).env = environment :=
  parseString_printList_escaped context environment escapedCommands
    parseString_printList_escaped_hypotheses_hold

example : ¬ Simple (bytes "left\tright") := by decide +kernel

example : (parseString context environment (printList table escapedCommands)).env = environment :=
  escaped_round_trip.2

private theorem flat_head {i line group : Nat} {flags : Args.Flags} {args : List Value}
    (h : Reparsable table (.mk i line group flags args)) :
    ReparsableHead table (.mk i line group flags args) := by
  obtain ⟨entry, get, lookup, plain, sorted, uses, _, start, positionals⟩ := h
  exact ⟨entry, get, lookup, plain, sorted, uses, start, positionals⟩

theorem parseString_printList_deep_hypotheses_hold : PrintableDeep context nestedCommands := by
  change PrintableDeep context
    [splitCommand 5 1, selectCommand 5 1, conditional 5 1 [displayCommand 6 2 "ready"]]
  refine .cons (flat_head split_reparsable) (by decide +kernel) (by decide +kernel)
    (by simp [selectCommand, conditional, commandGroup]) .nil ?_
  refine .cons (flat_head select_reparsable) (by decide +kernel) (by decide +kernel)
    (by simp [conditional, commandGroup]) .nil ?_
  refine .cons ?_ (by change ∀ w ∈ ([] : List PrintWord), Simple w.raw; simp)
    (by decide +kernel) (by simp) (.text (by decide +kernel) (.block ?_ .nil)) .nil
  · exact ⟨table[22]!, by decide +kernel, by decide +kernel, by decide +kernel, .nil, trivial,
      Or.inl (by decide +kernel), by decide +kernel⟩
  · exact .cons (flat_head (display_reparsable 6 2 "ready" (by decide +kernel)))
      (by change ∀ w ∈ ([] : List PrintWord), Simple w.raw; simp)
      (by decide +kernel) (by simp) (.text (by decide +kernel) .nil) .nil

theorem nested_round_trip :
    (parseString context environment (printList table nestedCommands)).result = .ok nestedResult ∧
    (parseString context environment (printList table nestedCommands)).env = environment := by
  have locations : relocate nestedCommands = nestedResult := by
    simp [nestedCommands, flatCommands, splitCommand, selectCommand, conditional, displayCommand,
      flatResult, nestedResult, relocate, relocateCommands, relocatePositionals]
  simpa only [locations] using
    parseString_printList_deep context environment nestedCommands
      parseString_printList_deep_hypotheses_hold

example : (parseString context environment (printList table nestedCommands)).env = environment :=
  nested_round_trip.2

def flatWords : List (List Bytes) :=
  [["split-window", "-h", "-l", "20"].map bytes, ["select-pane", "-t", "1"].map bytes]

def lineWords : List (List (List Bytes)) :=
  [flatWords, [[bytes "display-message", bytes "ready"]]]

def nestedWords : List NestedCommand :=
  [(bytes "split-window", ["-h", "-l", "20"].map (NestedArg.text ∘ bytes)),
    (bytes "select-pane", ["-t", "1"].map (NestedArg.text ∘ bytes)),
    (bytes "if-shell", [.text (bytes "true"),
      .block [(bytes "display-message", [.text (bytes "ready")])]])]

def grammarFuel : Nat := 32

theorem parse_flat_hypotheses_hold :
    (∀ c ∈ flatWords, c ≠ []) ∧ (flatTokens flatWords).length + 2 ≤ grammarFuel := by decide +kernel

theorem grammar_flat_commands :
    parseTokens listLexer context environment
      (listStart (flatTokens flatWords ++ [.newline, .eof]) 1) grammarFuel =
      ⟨flatRaw 1 flatWords, environment, none⟩ :=
  parse_flat context environment flatWords grammarFuel
    parse_flat_hypotheses_hold.1 parse_flat_hypotheses_hold.2

example :
    parseTokens listLexer context environment
      (listStart (flatTokens flatWords ++ [.newline, .eof]) 1) grammarFuel =
      ⟨flatRaw 1 flatWords, environment, none⟩ := rfl

theorem parse_lines_hypotheses_hold :
    (∀ row ∈ lineWords, ∀ c ∈ row, c ≠ []) ∧ (lineTokens lineWords).length ≤ grammarFuel := by decide +kernel

theorem grammar_line_commands :
    parseTokens listLexer context environment (listStart (lineTokens lineWords) 1) grammarFuel =
      ⟨flatRaw 1 flatWords ++ [(2, [.text (bytes "display-message"), .text (bytes "ready")])],
        environment, none⟩ :=
  parse_lines context environment lineWords grammarFuel
    parse_lines_hypotheses_hold.1 parse_lines_hypotheses_hold.2

example :
    parseTokens listLexer context environment (listStart (lineTokens lineWords) 1) grammarFuel =
      ⟨flatRaw 1 flatWords ++ [(2, [.text (bytes "display-message"), .text (bytes "ready")])],
        environment, none⟩ := rfl

theorem parse_nested_hypotheses_hold :
    (nestedTokens nestedWords).length + 2 ≤ grammarFuel := by decide +kernel

def nestedGrammarResult : List RawCommand :=
  flatRaw 1 flatWords ++ [(1, [.text (bytes "if-shell"), .text (bytes "true"),
    .block [(1, [.text (bytes "display-message"), .text (bytes "ready")])]])]

theorem grammar_nested_commands :
    parseTokens listLexer context environment
      (listStart (nestedTokens nestedWords ++ [.newline, .eof]) 1) grammarFuel =
      ⟨nestedGrammarResult, environment, none⟩ := by
  have raw : nestedRaw 1 nestedWords = nestedGrammarResult := by
    simp [nestedWords, nestedGrammarResult, flatWords, flatRaw, nestedRaw, nestedRawArgs]
  simpa only [show context.firstLine = 1 from rfl, raw] using
    parse_nested context environment nestedWords grammarFuel parse_nested_hypotheses_hold

end Tmuxspec.Parse.Witness
