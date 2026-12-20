import Tmuxspec.Find.ResolveGeometryThm
import Tmuxspec.Find.StrongThm

namespace Tmuxspec.Find.Strong

open Resolution

def examplePane (id : Nat) : Pane :=
  ⟨id, [], false, 0, ⟨0, 0, 1, 1⟩, ⟨0, 0, 1, 1⟩, true, false, false⟩

def exampleWindow (id : Nat) (name : String) : Window :=
  ⟨id, ascii name, 1, 1, [examplePane id], some id, [], [id], none, 0, .off⟩

def exampleSession (name : String) : Session :=
  ⟨1, ascii name, ⟨0, 0⟩, 0, [⟨0, 1⟩, ⟨1, 2⟩], some 0, []⟩

def exampleServer (session : String := "s") (first : String := "other")
    (second : String := "name") : Server :=
  ⟨[exampleSession session], [exampleWindow 1 first, exampleWindow 2 second], [], {}⟩

def exampleResolve (srv : Server) (text : String) (type : FindType) (flags : Flags := {}) : Outcome :=
  resolveTarget srv {} (some (ascii text)) type flags

def exampleState (window : Nat) (index : Int) : FindState :=
  { session := some 1, link := some ⟨1, window - 1⟩, window := some window,
    pane := some window, index }

theorem exampleServer_wf (session first second : String)
    (hs : 0 ∉ ascii session) (hf : 0 ∉ ascii first) (ht : 0 ∉ ascii second) :
    WellFormed (exampleServer session first second) := by
  constructor <;>
    simp [exampleServer, exampleSession, exampleWindow, examplePane, ownedPanes,
      rectInRange, uintMax, intMax, hs, hf, ht] <;> try decide +kernel

theorem window_name_spelling_counterexamples :
    exampleResolve (exampleServer "s" "other" "") "s:" .window ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "a.b") "s:a.b" .window ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "@1") "s:@1" .window ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "+2") "s:+2" .window ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "!") "s:!" .window ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "^") "s:^" .window ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "$" "other") "s:$" .window ≠ .found (exampleState 1 0) ∧
    exampleResolve (exampleServer "s" "other" "0") "s:0" .window ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "7") "s:7" .window { windowIndex := true } ≠
      .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "{start}") "s:{start}" .window ≠
      .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "=name") "s:=name" .window ≠ .found (exampleState 2 1) := by
  decide +kernel

theorem broadened_window_names_examples :
    exampleResolve (exampleServer "s" "other" "~") "s:~" .window = .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "ssh:prod") "s:ssh:prod" .window = .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "$HOME") "s:$HOME" .window = .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "%jobs") "s:%jobs" .window = .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "7") "s:7" .window = .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s" "other" "+2") "s:=+2" .window = .found (exampleState 2 1) := by
  decide +kernel

theorem ambiguous_window_counterexamples :
    exampleResolve (exampleServer "s" "{start}" "{start}") "s:{start}" .window = .found (exampleState 1 0) ∧
    exampleResolve (exampleServer "s" "0" "0") "s:0" .window = .found (exampleState 1 0) ∧
    exampleResolve (exampleServer "s" "name" "different") "s:name" .window = .found (exampleState 1 0) := by
  decide +kernel

theorem session_name_spelling_counterexamples :
    exampleResolve (exampleServer "") "" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "s:") "s:" .session { exactSession := true } ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "s.x") "s.x" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "$2") "$2" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "@2") "@2" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "%2") "%2" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "=s") "=s" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "~") "~" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "q") "s" .session ≠ .found (exampleState 1 (-1)) := by
  decide +kernel

theorem exact_session_spelling_examples :
    exampleResolve (exampleServer "=foo") "==foo" .session = .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "@foo") "=@foo" .session = .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "%foo") "=%foo" .session = .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "$foo") "=$foo" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "$foo") "=$+1" .session = .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "") "=" .session = targetFailure {} "no mouse target" [] ∧
    exampleResolve (exampleServer "x:y") "=x:y" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "x.y") "=x.y" .session ≠ .found (exampleState 1 (-1)) := by
  decide +kernel

def prefixExampleServer : Server :=
  { exampleServer "s" with sessions := [exampleSession "s",
      { exampleSession "shell" with id := 2, current := some 1 }] }

theorem session_prefix_counterexamples :
    exampleResolve prefixExampleServer "s" .session = .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "shell") "sh*" .session = .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "shell") "sh" .session { exactSession := true } =
      targetFailure {} "can't find session: " (ascii "sh") := by
  decide +kernel

theorem session_component_counterexamples :
    exampleResolve (exampleServer "$42") "$42:name" .window ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "=s") "=s:name" .window ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer "s:t") "s:t:name" .window ≠ .found (exampleState 2 1) := by
  decide +kernel

theorem id_and_fallback_counterexamples :
    exampleResolve (exampleServer) "s:%2" .pane ≠ .found (exampleState 2 1) ∧
    exampleResolve (exampleServer) "s:.% +2" .pane = .found (exampleState 2 1) ∧
    exampleResolve (exampleServer) "s.0" .pane = .found (exampleState 1 0) ∧
    exampleResolve (exampleServer) ":s.0" .pane ≠ .found (exampleState 1 0) ∧
    exampleResolve (exampleServer "@3") "@3" .window = targetFailure {} "can't find window: " (ascii "@3") ∧
    exampleResolve (exampleServer "%3") "%3" .pane = targetFailure {} "can't find pane: " (ascii "%3") ∧
    exampleResolve (exampleServer "s" "other" "needle") "s:n*le" .window = .found (exampleState 2 1) := by
  decide +kernel

theorem positional_counterexamples :
    exampleResolve (exampleServer) "{up-of}" .pane ≠ .found (exampleState 1 0) ∧
    exampleResolve (exampleServer) "{top}" .pane { windowIndex := true } =
      targetFailure {} "can't specify pane here" [] ∧
    exampleResolve (exampleServer) "s:+1" .window { windowIndex := true } =
      .found (exampleState 1 1) ∧
    exampleResolve (exampleServer) "s:1" .window { windowIndex := true } =
      .found (exampleState 2 1) := by
  decide +kernel

theorem marked_without_current_counterexample :
    exampleResolve ⟨[], [], [], {}⟩ "~" .pane = targetFailure {} "no current target" [] ∧
    exampleResolve ⟨[], [], [], {}⟩ "{marked}" .window = targetFailure {} "no current target" [] := by
  decide +kernel

def ambiguousExample (name : String) : Server :=
  { exampleServer "s" "other" name with sessions :=
      [{ exampleSession "s" with links := [⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 2⟩] }] }

def ambiguousNameFailure (name : String) (flags : Flags := {}) : Outcome :=
  targetFailure flags "can't find window: " (ascii name)
    { session := some 1, link := some ⟨1, 1⟩, window := some 1 }

theorem ambiguous_spelling_counterexamples :
    exampleResolve (ambiguousExample "") "s:" .window ≠ ambiguousNameFailure "" ∧
    exampleResolve (ambiguousExample "a.b") "s:a.b" .window ≠ ambiguousNameFailure "a.b" ∧
    exampleResolve (ambiguousExample "@1") "s:@1" .window ≠ ambiguousNameFailure "@1" ∧
    exampleResolve (ambiguousExample "+2") "s:+2" .window ≠ ambiguousNameFailure "+2" ∧
    exampleResolve (ambiguousExample "!") "s:!" .window ≠ ambiguousNameFailure "!" ∧
    exampleResolve (ambiguousExample "^") "s:^" .window ≠ ambiguousNameFailure "^" ∧
    exampleResolve (ambiguousExample "$") "s:$" .window ≠ ambiguousNameFailure "$" ∧
    exampleResolve (ambiguousExample "0") "s:0" .window ≠ ambiguousNameFailure "0" ∧
    exampleResolve (ambiguousExample "7") "s:7" .window { windowIndex := true } ≠
      ambiguousNameFailure "7" { windowIndex := true } ∧
    exampleResolve (ambiguousExample "{start}") "s:{start}" .window ≠ ambiguousNameFailure "{start}" ∧
    exampleResolve (ambiguousExample "=name") "s:=name" .window ≠ ambiguousNameFailure "=name" ∧
    exampleResolve (ambiguousExample "name") "s:name" .window ≠ .found (exampleState 2 1) := by
  decide +kernel

def emptyNamedExample : Server :=
  { exampleServer "" with sessions := [exampleSession "",
      ⟨2, ascii "shell", ⟨1, 0⟩, 0, [⟨0, 1⟩], some 0, []⟩] }

theorem session_component_empty_counterexample :
    exampleResolve emptyNamedExample ":name" .window ≠ .found (exampleState 2 1) := by
  decide +kernel

def clientPrefixExample : Server :=
  { exampleServer "q" with
    sessions := [exampleSession "q", { exampleSession "shell" with id := 2, current := some 1 }]
    clients := [⟨ascii "sh", [], some 1, ⟨0, 0⟩, none⟩] }

theorem client_match_preempts_prefix :
    exampleResolve clientPrefixExample "sh" .session = .found (exampleState 1 (-1)) ∧
    sessionPrefixes clientPrefixExample (ascii "sh") =
      [{ exampleSession "shell" with id := 2, current := some 1 }] := by
  decide +kernel

def colonPrefixExample : Server :=
  { exampleServer with sessions := [exampleSession "s",
      { exampleSession "s:long" with id := 2, current := some 1 }] }

theorem prefix_spelling_counterexamples :
    exampleResolve (exampleServer "shell") "" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve colonPrefixExample "s:" .session ≠
      .found { exampleState 2 (-1) with session := some 2, link := some ⟨2, 1⟩ } ∧
    exampleResolve (exampleServer "s.long") "s." .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "$2long") "$2" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "@2long") "@2" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "%2long") "%2" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "=slong") "=s" .session ≠ .found (exampleState 1 (-1)) ∧
    exampleResolve (exampleServer "~long") "~" .session ≠ .found (exampleState 1 (-1)) := by
  decide +kernel

def malformedCurrentExample : Server :=
  { exampleServer with windows :=
    [{ exampleWindow 1 "other" with active := none }, exampleWindow 2 "name"] }

theorem name_wellFormed_counterexample :
    exampleResolve malformedCurrentExample "s" .session = targetFailure {} "no current target" [] ∧
    exampleResolve malformedCurrentExample "s:name" .window = targetFailure {} "no current target" [] := by
  decide +kernel

end Tmuxspec.Find.Strong
