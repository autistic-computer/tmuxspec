import Tmuxspec.Server.Formats
import Tmuxspec.Server.FormatsBuiltins
import Tmuxspec.Format.TotalThm
import Tmuxspec.Server.BaseExample
import Tmuxspec.Format.ExpandThm

namespace Tmuxspec.Server.Formats

open Tmuxspec.Parse (bytes)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

theorem expandFor_plain (ctx : Context) (st : State) (inv : Invocation)
    (target : Find.FindState) (input : Bytes) (plain : input.contains 35 = false) :
    expandFor ctx st inv target input = some (Format.cString input) := by
  have truncated : (Format.cString input).contains 35 = false := by
    have absent : (35 : UInt8) ∉ input := by simpa using plain
    have subset : Format.cString input ⊆ input := (List.takeWhile_sublist _).subset
    simpa using fun present : (35 : UInt8) ∈ Format.cString input => absent (subset present)
  unfold expandFor expandIn
  rw [Format.expand_plain _ _ _ _ truncated (by rfl)]
  rfl

theorem expandFor_plain_nonzero (ctx : Context) (st : State) (inv : Invocation)
    (target : Find.FindState) (input : Bytes) (plain : input.contains 35 = false) (valid : 0 ∉ input) :
    expandFor ctx st inv target input = some input := by
  rw [expandFor_plain _ _ _ _ _ plain, Format.cString_nonzero _ valid]

theorem lookup_builtin (ctx : Context) (st : State) (scope : Scope) (locals : Format.Locals)
    (name : Bytes) (value : Format.Value)
    (unshadowed : optionValue ctx st scope name = none)
    (found : builtin ctx st scope name = some value) :
    lookup ctx st scope .ordinary locals name = value := by
  simp [lookup, unshadowed, found]

theorem builtin_at (ctx : Context) (st : State) (scope : Scope) (name : Bytes) (index : Nat)
    (indexed : (stateVariables ++ clientVariables).findIdx? (fun entry => bytes entry.1 == name) =
      some index) :
    builtin ctx st scope name =
      ((stateVariables ++ clientVariables)[index]?).map (fun entry => entry.2 ctx st scope) := by
  have found := List.of_findIdx?_eq_some indexed
  unfold builtin
  rw [List.find?_eq_bind_findIdx?_getElem?, indexed]
  cases h : (stateVariables ++ clientVariables)[index]? with
  | none => simp [h] at found
  | some entry => simp [h]

theorem expandIn_lookup (ctx : Context) (st : State) (scope : Scope) (name value : Bytes)
    (plain : Format.plainName name = true) (framed : Format.Framed name)
    (found : lookup ctx st scope .ordinary [] name = .text value) :
    expandIn ctx st scope (Format.braces name) = some (Format.cString value) := by
  unfold expandIn
  rw [Format.expand_lookup _ _ _ _ plain framed (by rfl)]
  change (Format.renderedValue (lookup ctx st scope .ordinary [] name)).toOption = _
  rw [found]
  rfl

theorem nonzeroNatText (n : Nat) : 0 ∉ natText n := by
  intro h
  obtain ⟨ch, mem, zero⟩ := List.mem_map.mp h
  have digit := Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
  have value := congrArg UInt8.toNat zero
  simp [UInt8.toNat_ofNat, UInt8.toNat_ofNat'] at value
  simp [Char.isDigit, UInt32.le_iff_toNat_le] at digit
  change ch.val.toNat % 256 = 0 at value
  change 48 ≤ ch.val.toNat ∧ ch.val.toNat ≤ 57 at digit
  omega

theorem nonzeroId (sigil : UInt8) (valid : 0 ≠ sigil) (id : Nat) : 0 ∉ objectId sigil id := by
  simp [objectId, valid, nonzeroNatText]

theorem scoped_session_name (ctx : Context) (st : State) (scope : Scope) (s : Session)
    (session : scope.session = some s)
    (unshadowed : optionValue ctx st scope (bytes "session_name") = none) :
    expandIn ctx st scope (bytes "#{session_name}") = some (Format.cString s.name) := by
  rw [show bytes "#{session_name}" = Format.braces (bytes "session_name") from by decide +kernel]
  apply expandIn_lookup ctx st scope (bytes "session_name") s.name
    (by decide +kernel) (by constructor <;> decide +kernel)
  apply lookup_builtin _ _ _ _ _ _ unshadowed
  rw [builtin_at _ _ _ _ 23 (by decide +kernel)]
  change some (fromObject scope.session (fun s => .text s.name)) = _
  rw [session]
  rfl

theorem scoped_session_id (ctx : Context) (st : State) (scope : Scope) (s : Session)
    (session : scope.session = some s)
    (unshadowed : optionValue ctx st scope (bytes "session_id") = none) :
    expandIn ctx st scope (bytes "#{session_id}") = some (objectId 36 s.id) := by
  rw [← Format.cString_nonzero (objectId 36 s.id) (nonzeroId 36 (by decide) s.id)]
  rw [show bytes "#{session_id}" = Format.braces (bytes "session_id") from by decide +kernel]
  apply expandIn_lookup ctx st scope (bytes "session_id") (objectId 36 s.id)
    (by decide +kernel) (by constructor <;> decide +kernel)
  apply lookup_builtin _ _ _ _ _ _ unshadowed
  rw [builtin_at _ _ _ _ 20 (by decide +kernel)]
  change some (fromObject scope.session (fun s => .text (objectId 36 s.id))) = _
  rw [session]
  rfl

theorem scoped_window_index (ctx : Context) (st : State) (scope : Scope) (s : Session) (l : Winlink)
    (link : scope.link = some (s, l))
    (unshadowed : optionValue ctx st scope (bytes "window_index") = none) :
    expandIn ctx st scope (bytes "#{window_index}") = some (natText l.index) := by
  rw [← Format.cString_nonzero (natText l.index) (nonzeroNatText l.index)]
  rw [show bytes "#{window_index}" = Format.braces (bytes "window_index") from by decide +kernel]
  apply expandIn_lookup ctx st scope (bytes "window_index") (natText l.index)
    (by decide +kernel) (by constructor <;> decide +kernel)
  apply lookup_builtin _ _ _ _ _ _ unshadowed
  rw [builtin_at _ _ _ _ 37 (by decide +kernel)]
  change some (fromObject scope.link (fun (_, l) => number l.index)) = _
  rw [link]
  rfl

theorem scoped_window_id (ctx : Context) (st : State) (scope : Scope) (w : Window)
    (window : scope.window = some w)
    (unshadowed : optionValue ctx st scope (bytes "window_id") = none) :
    expandIn ctx st scope (bytes "#{window_id}") = some (objectId 64 w.id) := by
  rw [← Format.cString_nonzero (objectId 64 w.id) (nonzeroId 64 (by decide) w.id)]
  rw [show bytes "#{window_id}" = Format.braces (bytes "window_id") from by decide +kernel]
  apply expandIn_lookup ctx st scope (bytes "window_id") (objectId 64 w.id)
    (by decide +kernel) (by constructor <;> decide +kernel)
  apply lookup_builtin _ _ _ _ _ _ unshadowed
  rw [builtin_at _ _ _ _ 50 (by decide +kernel)]
  change some (fromObject scope.window (fun w => .text (objectId 64 w.id))) = _
  rw [window]
  rfl

theorem scoped_pane_id (ctx : Context) (st : State) (scope : Scope) (w : Window) (p : Pane)
    (pane : scope.pane = some (w, p))
    (unshadowed : optionValue ctx st scope (bytes "pane_id") = none) :
    expandIn ctx st scope (bytes "#{pane_id}") = some (objectId 37 p.id) := by
  rw [← Format.cString_nonzero (objectId 37 p.id) (nonzeroId 37 (by decide) p.id)]
  rw [show bytes "#{pane_id}" = Format.braces (bytes "pane_id") from by decide +kernel]
  apply expandIn_lookup ctx st scope (bytes "pane_id") (objectId 37 p.id)
    (by decide +kernel) (by constructor <;> decide +kernel)
  apply lookup_builtin _ _ _ _ _ _ unshadowed
  rw [builtin_at _ _ _ _ 73 (by decide +kernel)]
  change some (fromObject scope.pane (fun (_, p) => .text (objectId 37 p.id))) = _
  rw [pane]
  rfl

theorem scoped_pane_index (ctx : Context) (st : State) (scope : Scope) (w : Window) (p : Pane)
    (pane : scope.pane = some (w, p)) (index : Nat) (position : panePosition ctx st w p = some index)
    (unshadowed : optionValue ctx st scope (bytes "pane_index") = none) :
    expandIn ctx st scope (bytes "#{pane_index}") = some (natText index) := by
  rw [← Format.cString_nonzero (natText index) (nonzeroNatText index)]
  rw [show bytes "#{pane_index}" = Format.braces (bytes "pane_index") from by decide +kernel]
  apply expandIn_lookup ctx st scope (bytes "pane_index") (natText index)
    (by decide +kernel) (by constructor <;> decide +kernel)
  apply lookup_builtin _ _ _ _ _ _ unshadowed
  rw [builtin_at _ _ _ _ 74 (by decide +kernel)]
  change some (fromObject scope.pane (fun (w, p) => fromObject (panePosition ctx st w p) number)) = _
  rw [pane]
  change some (fromObject (panePosition ctx st w p) number) = _
  rw [position]
  rfl

theorem expandFor_target_fields (ctx : Context) (st : State) (inv : Invocation)
    (target : Find.FindState) (wf : WellFormed st) (valid : TargetExists st target)
    (catalog : CatalogDisjoint ctx.catalog) (names : OptionNamesValid ctx.catalog st.options) :
    ∃ s ∈ st.sessions, ∃ l ∈ s.links, ∃ w ∈ st.windows, ∃ p ∈ w.panes, ∃ position,
      target.session = some s.id ∧ target.link = some ⟨s.id, l.index⟩ ∧
      target.window = some w.id ∧ target.pane = some p.id ∧
      (w.panes.map Pane.id).idxOf? p.id = some position ∧
      expandFor ctx st inv target (bytes "#{session_name}") = some (Format.cString s.name) ∧
      expandFor ctx st inv target (bytes "#{session_id}") = some (objectId 36 s.id) ∧
      expandFor ctx st inv target (bytes "#{window_index}") = some (natText l.index) ∧
      expandFor ctx st inv target (bytes "#{window_id}") = some (objectId 64 w.id) ∧
      expandFor ctx st inv target (bytes "#{pane_id}") = some (objectId 37 p.id) ∧
      expandFor ctx st inv target (bytes "#{pane_index}") =
        some (natText (paneBaseIndex ctx st w + position)) := by
  obtain ⟨s, sm, l, lm, w, wm, p, pm, ts, tl, tw, tp, ss, sl, sw, sp⟩ :=
    scopeOf_target st inv target wf valid
  let scope := scopeOf st inv target
  have absent (name : String) (member : name ∈ builtinNames) :
      optionValue ctx st scope (bytes name) = none :=
    option_builtin_absent ctx st scope name member catalog names
  have indexMem : p.id ∈ w.panes.map Pane.id := List.mem_map.mpr ⟨p, pm, rfl⟩
  cases pos : (w.panes.map Pane.id).idxOf? p.id with
  | none => exact ((List.idxOf?_eq_none_iff.mp pos) indexMem).elim
  | some i =>
    have paneIndex : panePosition ctx st w p = some (paneBaseIndex ctx st w + i) := by
      simp [panePosition, pos]
    refine ⟨s, sm, l, lm, w, wm, p, pm, i, ts, tl, tw, tp, pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact scoped_session_name ctx st scope s ss (absent _ (by decide +kernel))
    · exact scoped_session_id ctx st scope s ss (absent _ (by decide +kernel))
    · exact scoped_window_index ctx st scope s l sl (absent _ (by decide +kernel))
    · exact scoped_window_id ctx st scope w sw (absent _ (by decide +kernel))
    · exact scoped_pane_id ctx st scope w p sp (absent _ (by decide +kernel))
    · exact scoped_pane_index ctx st scope w p sp _ paneIndex (absent _ (by decide +kernel))

def ModelledBuiltin (key : Bytes) : Prop :=
  ∃ name category, (name, category) ∈ builtinClassification ∧ category.implemented = true ∧
    bytes name = key

theorem expandFor_conditionals_total (ctx : Context) (st : State) (inv : Invocation)
    (target : Find.FindState) (input : Bytes)
    (grammar : Format.ConditionalFormat {} ModelledBuiltin Format.depthLimit input)
    (ready : BuiltinObservations ctx st (scopeOf st inv target)) :
    ∃ value, expandFor ctx st inv target input = some value := by
  let scope := scopeOf st inv target
  have available : ∀ key, ModelledBuiltin key → ∀ reason,
      (given ctx st).lookup scope .ordinary [] key ≠ .outside reason := by
    rintro key ⟨name, category, row, supported, rfl⟩ reason
    obtain ⟨value, found, good, _⟩ := builtin_defined ctx st scope name category row supported (ready.forKey name)
    change lookup ctx st scope .ordinary [] (bytes name) ≠ _
    cases option : optionValue ctx st scope (bytes name) with
    | some output => simp [lookup, option]
    | none =>
      rw [lookup_builtin _ _ _ _ _ _ option found]
      intro eq
      rw [eq] at good
      exact good
  obtain ⟨value, result⟩ := Format.expand_conditionals_total (given ctx st) scope {} input
    ModelledBuiltin grammar available
  refine ⟨value, ?_⟩
  change (Format.expand (given ctx st) scope {} input).toOption = some value
  rw [result]
  rfl

def testEnvironment : Env.Store :=
  let global : Env.Environment :=
    Env.environ_set (Env.environ_set ∅ (Env.cstr "GONE") (Env.cstr "global"))
      (Env.cstr "FALLBACK") (Env.cstr "global")
  let localEnv : Env.Environment :=
    Env.environ_set (Env.environ_clear ∅ (Env.cstr "GONE"))
      (Env.cstr "HIDDEN") (Env.cstr "local") true
  { global, sessions := (∅ : Std.TreeMap Nat Env.Environment).insert 0 localEnv }

def testContext : Context :=
  { convert := workedGiven.convert
    catalog := ⟨#[
      { (default : Options.Row) with name := bytes "allow-rename", type := .flag },
      { (default : Options.Row) with name := bytes "pane-base-index", type := .number },
      { (default : Options.Row) with
        name := bytes "window-size"
        type := .choice
        choices := ["largest", "smallest", "manual", "latest"].map bytes },
      { (default : Options.Row) with
        name := bytes "pane-border-status"
        type := .choice
        choices := ["off", "top", "bottom"].map bytes },
      { (default : Options.Row) with name := bytes "synchronize-panes", type := .flag },
      { (default : Options.Row) with name := bytes "user-keys", type := .string, isArray := true }],
      [(bytes "old-rename", bytes "allow-rename")]⟩
    environment := testEnvironment }

def testOtherWindow : Window :=
  { id := 1, name := bytes "aux", focus := ⟨3, []⟩, panes := [{ id := 3 }]
    layout := { Layout.init 100 30 with root := .pane 3 100 30, manual := some (100, 30) } }

def testState : State :=
  let st := replaceSession workedState
    { workedName with links := [⟨1, 0⟩, ⟨6, 1⟩], lastWindows := [6], cwd := bytes "/srv/name" }
  let st := replaceWindow (insertWindow st testOtherWindow)
    { workedWindow with
      panes := workedWindow.panes.map (fun p =>
        if p.id == 2 then
          { p with
            title := bytes "top"
            startCommand := bytes "cat -"
            startPath := bytes "/srv/name"
            inputOff := true }
        else if p.id == 1 then { p with title := bytes "bottom" }
        else { p with title := bytes "left" })
      tiledZOrder := none, tiledOrderValid := by simp }
  let options := st.options
  let options := Options.addPane (Options.addWindow options 1) 3 1
  let options := Options.options_replace options .server
    ⟨bytes "user-keys", .array [(.index 2, .string (bytes "two")), (.index 10, .string (bytes "ten")),
      (.text (bytes "letter"), .string (bytes "text"))]⟩
  let options := Options.options_replace options (.session 0) ⟨bytes "@tone", .scalar (.string (bytes "local"))⟩
  let options := Options.options_replace options (.window 0) ⟨bytes "@tone", .scalar (.string (bytes "window"))⟩
  let options := Options.options_replace options (.window 1) ⟨bytes "@tone", .scalar (.string (bytes "aux"))⟩
  let options := Options.options_replace options (.pane 2) ⟨bytes "@tone", .scalar (.string (bytes "pane"))⟩
  let options := Options.options_replace options (.window 0) ⟨bytes "pane-base-index", .scalar (.number 4)⟩
  let options := Options.options_replace options (.window 1) ⟨bytes "window-size", .scalar (.number 2)⟩
  let options := Options.options_replace options (.pane 2) ⟨bytes "synchronize-panes", .scalar (.number 1)⟩
  let options := Options.options_replace options (.window 0) ⟨bytes "allow-rename", .scalar (.number 1)⟩
  { st with
    options
    nextWindow := 2
    nextPane := 4
    clock := 10
    clients := st.clients ++ [{ name := bytes "aaa", session := some 1, activity := 2 }, { name := bytes "idle" }] }

def testTarget : Find.FindState :=
  { session := some 0, link := some ⟨0, 1⟩, window := some 0, pane := some 2 }

def testOtherTarget : Find.FindState :=
  { session := some 0, link := some ⟨0, 6⟩, window := some 1 }

def testExpand (input : String) : Option Bytes :=
  expandFor testContext testState {} testTarget (bytes input)

def testClientExpand (input : String) : Option Bytes :=
  expandFor testContext testState { client := some 0 } testTarget (bytes input)

def testAuxExpand (input : String) : Option Bytes :=
  expandFor testContext testState {} testOtherTarget (bytes input)

def testV1 : String :=
  "967f,80x24,0,0{40x24,0,0,0,39x24,41,0[39x12,41,0,2,39x11,41,13,1]}"

def testV2 : String :=
  "{\"V\":2,\"L\":{\"t\":\"h\",\"w\":80,\"h\":24,\"x\":0,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":40,\"h\":24,\"x\":0,\"y\":0,\"l\":1,\"i\":4,\"I\":\"%0\"},{\"t\":\"v\",\"w\":39,\"h\":24,\"x\":41,\"y\":0,\"c\":[{\"t\":\"p\",\"w\":39,\"h\":12,\"x\":41,\"y\":0,\"a\":true,\"i\":5,\"I\":\"%2\"},{\"t\":\"p\",\"w\":39,\"h\":11,\"x\":41,\"y\":13,\"l\":0,\"i\":6,\"I\":\"%1\"}]}]}}"

def shadowedState : State :=
  let options := Options.options_replace workedState.options .server
    ⟨bytes "session_name", .scalar (.string (bytes "shadow"))⟩
  let options := Options.options_replace options .server
    ⟨bytes "window_index", .scalar (.string (bytes "shadow"))⟩
  { workedState with options }

theorem shadowedState_wellFormed : WellFormed shadowedState :=
  { workedState_wellFormed with optionsMatch := { workedState_wellFormed.optionsMatch with } }

theorem linked_session_list_counterexample :
    WellFormed workedState ∧ Find.validState (toFind workedGiven workedState) testTarget = true ∧
      expandFor testContext workedState {} testTarget (bytes "#{window_linked_sessions_list}") = none := by
  exact ⟨workedState_wellFormed, by decide +kernel, by decide +kernel⟩

example : expandFor testContext shadowedState {} testTarget (bytes "#{session_name}") =
    some (bytes "shadow") := by decide +kernel
example : expandFor testContext shadowedState {} testTarget (bytes "#{W:#{window_index} }") =
    some (bytes "shadow ") := by decide +kernel
example : expandFor testContext workedState {} {} [65, 0, 66] = some [65] := by decide +kernel
example : expandIn testContext workedState { session := some { workedName with name := [65, 0, 66] } }
    (bytes "#{session_name}") = some [65] := by decide +kernel
example : expandFor testContext workedState {} { window := some 0 } (bytes "#{window_id}") =
    some [] := by decide +kernel
example : expandFor testContext testState {} { pane := some 1 } (bytes "#{session_id}/#{window_id}/#{pane_id}") =
    some (bytes "/@0/%1") := by decide +kernel
example : expandFor testContext testState { client := some 0 } {} (bytes "#{session_id}/#{window_id}/#{pane_id}/#{pane_format}") =
    some (bytes "$0/@0/%2/0") := by decide +kernel
example : expandForWith testContext testState {} testTarget
    [(bytes "row", bytes "ok"), (bytes "session_name", bytes "ignored"), (bytes "@tone", bytes "ignored")]
    (bytes "#{row}/#{session_name}/#{@tone}") = some (bytes "ok/name/pane") := by decide +kernel
example : expandForWith testContext testState {} testTarget [(bytes "host", bytes "made-up")]
    (bytes "#{host}") = none := by decide +kernel
example : expandForWith testContext testState {} testTarget
    [(bytes "row", bytes "first"), (bytes "row", bytes "last")] (bytes "#{row}") =
    some (bytes "last") := by decide +kernel
example : expandFor testContext testState {} { session := some 0, link := some ⟨0, 6⟩, pane := some 2 }
    (bytes "#{window_id}/#{pane_id}/#{pane_width}") = some (bytes "@1/%2/39") := by decide +kernel
example : expandFor { testContext with newLayouts := fun _ => true } testState { client := some 0 }
    testTarget (bytes "#{window_layout}") = some (bytes testV2) := by decide +kernel
example : testExpand "#{window_layout}" = some (bytes testV2) := by decide +kernel
example : testExpand "#{window_visible_layout}" = some (bytes testV2) := by decide +kernel
example : testClientExpand "#{window_layout}" = some (bytes testV1) := by decide +kernel
example : testClientExpand "#{window_visible_layout}" = some (bytes testV1) := by decide +kernel
example : testExpand "plain text" = some (bytes "plain text") := by decide +kernel
example : testExpand "#S/#I/#W/#P/#D/#F" = some (bytes "name/1/shared/5/%2/*M") := by decide +kernel
example : testExpand "#{active_window_index}" = some (bytes "1") := by decide +kernel
example : testExpand "#{last_window_index}" = some (bytes "6") := by decide +kernel
example : testExpand "#{next_session_id}" = some (bytes "$2") := by decide +kernel
example : testExpand "#{server_sessions}" = some (bytes "2") := by decide +kernel
example : testExpand "#{session_activity}" = none := by decide +kernel
example : testExpand "#{session_created}" = none := by decide +kernel
example : testExpand "#{td:session_created}" = none := by decide +kernel
example : testExpand "#{tr:session_created}" = none := by decide +kernel
example : testExpand "#{t:session_created}" = none := by decide +kernel
example : testExpand "#{tp:session_created}" = none := by decide +kernel
example : testExpand "#{t:FALLBACK}" = some (bytes "") := by decide +kernel
example : testExpand "#{session_attached}" = some (bytes "1") := by decide +kernel
example : testExpand "#{session_attached_list}" = some (bytes "control") := by decide +kernel
example : testExpand "#{session_bell_flag}" = some (bytes "0") := by decide +kernel
example : testExpand "#{session_activity_flag}" = some (bytes "0") := by decide +kernel
example : testExpand "#{session_silence_flag}" = some (bytes "0") := by decide +kernel
example : testExpand "#{session_alert}" = some (bytes "") := by decide +kernel
example : testExpand "#{session_alerts}" = some (bytes "") := by decide +kernel
example : testExpand "#{session_group}" = some (bytes "") := by decide +kernel
example : testExpand "#{session_grouped}" = some (bytes "0") := by decide +kernel
example : testExpand "#{session_group_size}" = some (bytes "") := by decide +kernel
example : testExpand "#{session_many_attached}" = some (bytes "0") := by decide +kernel
example : testExpand "#{session_id}" = some (bytes "$0") := by decide +kernel
example : testExpand "#{session_marked}" = some (bytes "1") := by decide +kernel
example : testExpand "#{session_name}" = some (bytes "name") := by decide +kernel
example : testExpand "#{session_path}" = some (bytes "/srv/name") := by decide +kernel
example : testExpand "#{session_stack}" = some (bytes "1,6") := by decide +kernel
example : testExpand "#{session_windows}" = some (bytes "2") := by decide +kernel
example : testExpand "#{session_format}/#{window_format}/#{pane_format}" = some (bytes "0/0/1") := by decide +kernel
example : testExpand "#{window_active}" = some (bytes "1") := by decide +kernel
example : testExpand "#{window_active_clients}" = some (bytes "2") := by decide +kernel
example : testExpand "#{window_active_clients_list}" = some (bytes "control,aaa") := by decide +kernel
example : testExpand "#{window_active_sessions}" = some (bytes "2") := by decide +kernel
example : testExpand "#{window_active_sessions_list}" = none := by decide +kernel
example : testExpand "#{window_activity}" = none := by decide +kernel
example : testExpand "#{window_linked}" = some (bytes "1") := by decide +kernel
example : testExpand "#{window_linked_sessions}" = some (bytes "2") := by decide +kernel
example : testExpand "#{window_linked_sessions_list}" = none := by decide +kernel
example : testExpand "#{window_end_flag}" = some (bytes "0") := by decide +kernel
example : testExpand "#{window_start_flag}" = some (bytes "1") := by decide +kernel
example : testExpand "#{window_height}" = some (bytes "24") := by decide +kernel
example : testExpand "#{window_width}" = some (bytes "80") := by decide +kernel
example : testExpand "#{window_cell_height}" = some (bytes "32") := by decide +kernel
example : testExpand "#{window_cell_width}" = some (bytes "16") := by decide +kernel
example : testExpand "#{window_id}" = some (bytes "@0") := by decide +kernel
example : testExpand "#{window_index}" = some (bytes "1") := by decide +kernel
example : testExpand "#{window_last_flag}" = some (bytes "0") := by decide +kernel
example : testExpand "#{window_stack_index}" = some (bytes "0") := by decide +kernel
example : testExpand "#{window_marked_flag}" = some (bytes "1") := by decide +kernel
example : testExpand "#{window_modal_pane}" = some (bytes "") := by decide +kernel
example : testExpand "#{window_panes}" = some (bytes "3") := by decide +kernel
example : testExpand "#{window_zoomed_flag}" = some (bytes "0") := by decide +kernel
example : testExpand "#{window_raw_flags}" = some (bytes "*M") := by decide +kernel
example : testExpand "#{window_flags}" = some (bytes "*M") := by decide +kernel
example : testExpand "#{window_activity_flag}/#{window_bell_flag}/#{window_silence_flag}" = some (bytes "0/0/0") := by decide +kernel
example : testExpand "#{?window_flags,flags,empty}" = some (bytes "flags") := by decide +kernel
example : testExpand "#{?window_last_flag,#{host},current}" = some (bytes "current") := by decide +kernel
example : testExpand "#{?window_active,#{host},no}" = none := by decide +kernel
example : testExpand "prefix#{?host,y,n}suffix" = none := by decide +kernel
example : testExpand "#{pane_active}" = some (bytes "1") := by decide +kernel
example : testExpand "#{pane_at_top}" = some (bytes "1") := by decide +kernel
example : testExpand "#{pane_at_bottom}" = some (bytes "0") := by decide +kernel
example : testExpand "#{pane_at_left}" = some (bytes "0") := by decide +kernel
example : testExpand "#{pane_at_right}" = some (bytes "1") := by decide +kernel
example : testExpand "#{pane_bottom}" = some (bytes "11") := by decide +kernel
example : testExpand "#{pane_flags}" = some (bytes "*") := by decide +kernel
example : testExpand "#{pane_floating_flag}" = some (bytes "0") := by decide +kernel
example : testExpand "#{pane_height}" = some (bytes "12") := by decide +kernel
example : testExpand "#{pane_id}" = some (bytes "%2") := by decide +kernel
example : testExpand "#{pane_index}" = some (bytes "5") := by decide +kernel
example : testExpand "#{pane_input_off}" = some (bytes "1") := by decide +kernel
example : testExpand "#{pane_last}" = some (bytes "0") := by decide +kernel
example : testExpand "#{pane_left}" = some (bytes "41") := by decide +kernel
example : testExpand "#{pane_marked}" = some (bytes "1") := by decide +kernel
example : testExpand "#{pane_marked_set}" = some (bytes "1") := by decide +kernel
example : testExpand "#{pane_modal_flag}" = some (bytes "0") := by decide +kernel
example : testExpand "#{pane_pipe}" = some (bytes "0") := by decide +kernel
example : testExpand "#{pane_right}" = some (bytes "79") := by decide +kernel
example : testExpand "#{pane_start_command}" = some (bytes "cat -") := by decide +kernel
theorem recorded_pane_command_list :
    testExpand "#{pane_start_command_list}" = some (bytes "'cat' '-'") := by decide +kernel
example : testExpand "#{pane_start_path}" = some (bytes "/srv/name") := by decide +kernel
example : testExpand "#{pane_synchronized}" = some (bytes "1") := by decide +kernel
example : testExpand "#{pane_top}" = some (bytes "0") := by decide +kernel
example : testExpand "#{pane_unzoomed_height}" = some (bytes "12") := by decide +kernel
example : testExpand "#{pane_unzoomed_width}" = some (bytes "39") := by decide +kernel
example : testExpand "#{pane_width}" = some (bytes "39") := by decide +kernel
example : testExpand "#{pane_x}" = some (bytes "41") := by decide +kernel
example : testExpand "#{pane_y}" = some (bytes "0") := by decide +kernel
example : testExpand "#{pane_z}" = some (bytes "1") := by decide +kernel
example : testExpand "#{pane_zoomed_flag}" = some (bytes "0") := by decide +kernel
theorem recorded_pane_title :
    testExpand "#{pane_title}" = some (bytes "top") := by decide +kernel
example : testExpand "#{pane_pid}" = none := by decide +kernel
example : testExpand "#{W:#{window_index} }" = some (bytes "1 6 ") := by decide +kernel
example : testExpand "#{Wi:<#I>,[#I]}" = some (bytes "[1]<6>") := by decide +kernel
example : testExpand "#{Wnr:#{window_name} }" = some (bytes "shared aux ") := by decide +kernel
example : testExpand "#{Wn:#{window_index} }" = some (bytes "6 1 ") := by decide +kernel
example : testExpand "#{Wt:#{window_index} }" = none := by decide +kernel
example : testExpand "#{W:#{next_@tone}/#{prev_@tone};}" = some (bytes "aux/;/window;") := by decide +kernel
example : testExpand "#{W:#{window_before_active}#{window_after_active}:#{next_window_index}#{prev_window_index};}" = some (bytes "00:6;01:1;") := by decide +kernel
example : testExpand "#{W:#{window_format}#{loop_index}#{loop_last_flag};}" = some (bytes "100;111;") := by decide +kernel
example : testExpand "#{S:#S; }" = some (bytes "name; peer; ") := by decide +kernel
example : testExpand "#{St:#S; }" = some (bytes "peer; name; ") := by decide +kernel
example : testExpand "#{P:<#D>,[#D]}" = some (bytes "<%0><%1>[%2]") := by decide +kernel
example : testExpand "#{P:#D}" = some (bytes "%0%1%2") := by decide +kernel
example : testExpand "#{P:#D}" ≠ testExpand "#{Pi:#D}" := by decide +kernel
example : testExpand "#{Pi:#D}" = some (bytes "%0%2%1") := by decide +kernel
example : testExpand "#{Pir:#D}" = some (bytes "%1%2%0") := by decide +kernel
example : testExpand "#{Pz:#D}" = some (bytes "%1%0%2") := by decide +kernel
example : testExpand "#{Pzr:#D}" = some (bytes "%2%0%1") := by decide +kernel
example : testExpand "#{L:#{client_session}/#{session_name};}" = some (bytes "name/name;peer/name;") := by decide +kernel
example : testExpand "#{Ln:#{client_session};}" = some (bytes "peer;name;") := by decide +kernel
example : testExpand "#{Lt:#{client_session};}" = some (bytes "peer;name;") := by decide +kernel
example : testExpand "#{N:shared}/#{Nw:unknown}/#{Ns:peer}" = some (bytes "1/0/1") := by decide +kernel
example : testExpand "#{@tone}" = some (bytes "pane") := by decide +kernel
example : testExpand "#{allow-rename[anything]}" = some (bytes "1") := by decide +kernel
example : testExpand "#{old-rename}" = some (bytes "1") := by decide +kernel
example : testExpand "#{allow-re}" = some (bytes "") := by decide +kernel
example : testExpand "#{user-keys[002]}/#{user-keys[3]}/#{user-keys[letter]}" = some (bytes "two//text") := by decide +kernel
example : testExpand "#{user-keys}" = some (bytes "two ten text") := by decide +kernel
example : testExpand "#{Ow:#{option_name}=#{option_value};}" = some (bytes "@tone=window;allow-rename=on;pane-base-index=4;") := by decide +kernel
example : testExpand "#{Ov:#{option_array_key}/#{option_array_count}/#{loop_last_flag};}" = some (bytes "2/3/0;10/3/0;letter/3/1;") := by decide +kernel
example : testExpand "#{V:#{environ_name}:#{environ_value}:#{environ_hidden}#{environ_removed};}" = some (bytes "GONE::01;HIDDEN:local:10;") := by decide +kernel
example : testExpand "#{GONE}/#{HIDDEN}/#{FALLBACK}" = some (bytes "/local/global") := by decide +kernel
example : testClientExpand "#{client_control_mode}/#{client_width}/#{client_height}" = some (bytes "1/80/") := by decide +kernel
example : testClientExpand "#{client_session}/#{session_active}" = some (bytes "name/1") := by decide +kernel
example : testClientExpand "#{client_name}" = none := by decide +kernel
example : testClientExpand "#{Ie:TERM}" = some (bytes "") := by decide +kernel
example : testClientExpand "#{Vc:#{environ_name}}" = none := by decide +kernel
example : testClientExpand "#{S:<#S>,[#S]}" = some (bytes "[name]<peer>") := by decide +kernel
example : testAuxExpand "#{window_manual_width}/#{window_manual_height}" = some (bytes "100/30") := by decide +kernel
example : testAuxExpand "#{window_index}/#{window_id}/#{pane_id}" = some (bytes "6/@1/%3") := by decide +kernel
example : testAuxExpand "#{window_flags}/#{window_stack_index}" = some (bytes "-/1") := by decide +kernel
example : testAuxExpand "#{window_end_flag}/#{window_start_flag}" = some (bytes "1/0") := by decide +kernel
example : testAuxExpand "#{?window_last_flag,last,active}" = some (bytes "last") := by decide +kernel
example : testAuxExpand "#{window_linked_sessions_list}" = some (bytes "name") := by decide +kernel
example : testAuxExpand "#{window_active_sessions_list}" = some (bytes "") := by decide +kernel
example : testAuxExpand "#{session_format}#{window_format}#{pane_format}" = some (bytes "010") := by decide +kernel

def testBorderState : State :=
  let options := Options.options_replace testState.options (.window 0)
    ⟨bytes "pane-border-status", .scalar (.number 1)⟩
  { testState with options }

example : expandFor testContext testBorderState {} testTarget
    (bytes "#{pane_top}/#{pane_height}/#{pane_unzoomed_height}/#{pane_at_top}") =
    some (bytes "1/11/11/1") := by decide +kernel
example : expandFor testContext testBorderState {} { testTarget with pane := some 1 }
    (bytes "#{pane_top}/#{pane_height}/#{pane_at_bottom}/#{pane_last}") =
    some (bytes "13/11/1/1") := by decide +kernel

example : expandFor testContext testState {} { session := some 0 }
    (bytes "#{client_control_mode}/#{client_width}/#{session_active}") =
    some (bytes "0/80/0") := by decide +kernel

example :
    let state := { workedState with sessions := [{ workedName with name := bytes "0" }] }
    expandFor testContext state {} testTarget (bytes "#{client_session}|#{S:other,active}") =
      some (bytes "0|active") := by decide +kernel

example :
    let state := replaceSession (replaceSession testState { workedName with name := bytes "a" })
      { workedPeer with name := bytes "b", attached := 1 }
    expandFor testContext state { client := some 0 }
      { session := some 1, link := some ⟨1, 3⟩, window := some 0, pane := some 2 }
      (bytes "#{client_session}") = some (bytes "b") := by decide +kernel

example :
    let state := replaceSession testState { workedName with cwd := [47] }
    expandFor testContext state {} testTarget (bytes "#{session_path}") = none ∧
      expandIn testContext state
        { pane := some (workedWindow, { id := 2, startPath := [47] }) }
        (bytes "#{pane_start_path}") = none := by decide +kernel

example : testExpand "#{session_alerts}|#{window_flags}|#{window_raw_flags}" = some (bytes "|*M|*M") := by
  decide +kernel

example :
    let window := { testOtherWindow with layout := { testOtherWindow.layout with manual := some (1, 1) } }
    expandFor testContext (replaceWindow testState window) {} testOtherTarget
      (bytes "#{window_manual_width}/#{window_manual_height}") = none := by decide +kernel

example :
    let window := { workedWindow with panes := workedWindow.panes.map (fun p =>
      { p with title := if p.id == 2 then [32] else [] }), tiledZOrder := none, tiledOrderValid := by simp }
    expandFor testContext (replaceWindow testState window) {} testTarget
      (bytes "#{Pz:#{pane_id} }") = none := by decide +kernel

def alertFixture (alerts : List (Nat × Nat) := []) : State :=
  let state := insertWindow testState
    { id := 2, name := bytes "third", focus := ⟨4, []⟩, panes := [{ id := 4 }]
      layout := { Layout.init 80 24 with root := .pane 4 80 24 } }
  let options := Options.addPane (Options.addWindow state.options 2) 4 2
  replaceSession { state with marked := none, options, nextWindow := 3, nextPane := 5 }
    { workedName with links := [⟨1, 0⟩, ⟨6, 1⟩, ⟨9, 2⟩], lastWindows := [6], linkAlerts := alerts }

example : expandFor testContext (alertFixture []) {} testTarget
    (bytes "#{W:#{window_flags}/#{window_raw_flags};}") =
    some (bytes "*/*;-/-;/;") := by decide +kernel

example : expandFor testContext (alertFixture [(9, 12), (6, 7), (1, 1)]) {} testTarget
    (bytes ("#{W:#{window_flags}|#{window_raw_flags}|#{window_bell_flag}" ++
      "#{window_activity_flag}#{window_silence_flag};}#{session_alerts}|#{session_alert}|" ++
      "#{session_bell_flag}#{session_activity_flag}#{session_silence_flag}")) =
    some (bytes "!*|!*|100;##!~-|#!~-|111;~|~|001;1!,6#!~,9~|!#~|111") := by decide +kernel

end Tmuxspec.Server.Formats
