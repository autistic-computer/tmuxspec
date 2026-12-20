import Tmuxspec.Server.FormatsBuiltins
import Tmuxspec.Format.TotalRichThm
import Tmuxspec.Format.WidthThm

namespace Tmuxspec.Server.Formats

open Parse (bytes)

def executableCallbacks : List (String × Variable) :=
  Clients.clientVariables ++ (stateVariables ++ clientVariables)

def hasClientCallback (name : String) : Bool :=
  Clients.clientVariables.any (fun entry => bytes entry.1 == bytes name)

def ExecutableBuiltinReady (ctx : Context) (st : State) (scope : Scope) (name : String) : Prop :=
  executableCallbacks.any (fun entry => bytes entry.1 == bytes name) = true ∧
    if hasClientCallback name then
      ∀ c, scope.client = some c → name = "client_height" →
        (c.control || (c.session.isNone && c.tty.isEmpty)) = true
    else BuiltinObservationsFor ctx st scope name

def executableBuiltinMissing (ctx : Context) (st : State) (scope : Scope) (name : String) : Bool :=
  if !hasClientCallback name then !builtinScopePresent scope name || builtinScopedMissing ctx st scope name
  else match name with
    | "client_height" => true
    | "client_session" => (scope.client.bind fun c => c.session.bind (sessionById st)).isNone
    | "client_last_session" => (scope.client.bind fun c => c.lastSession.bind (sessionById st)).isNone
    | "session_attached" | "session_many_attached" => scope.session.isNone
    | "session_attached_list" => scope.session.elim true fun s =>
        noPrintedNames ((Clients.attachedClients st s.id).map Client.name)
    | "window_active_clients" => (Clients.activeClientsFor st scope).isNone
    | "window_active_clients_list" => (Clients.activeClientsFor st scope).elim true fun cs =>
        noPrintedNames (cs.map Client.name)
    | _ => scope.client.isNone

set_option maxHeartbeats 8000000 in
theorem executableBuiltin_defined (ctx : Context) (st : State) (scope : Scope)
    (mode : Format.LookupMode) (locals : Format.Locals) (name : String)
    (ready : ExecutableBuiltinReady ctx st scope name) :
    ∃ value, executableBuiltin ctx st scope (bytes name) = some value ∧ Observable value ∧
      (value = .missing ↔ executableBuiltinMissing ctx st scope name = true) ∧
      (Exec.formatEngine ctx st).lookup scope mode locals (bytes name) =
        (optionValue ctx st scope (bytes name)).elim value Format.Value.text := by
  have clientContract (entry : String × Variable) (member : entry ∈ Clients.clientVariables)
      (height : ∀ c, scope.client = some c → entry.1 = "client_height" →
        (c.control || (c.session.isNone && c.tty.isEmpty)) = true) :
      Observable (entry.2 ctx st scope) ∧
        (entry.2 ctx st scope = .missing ↔ executableBuiltinMissing ctx st scope entry.1 = true) := by
    have namesObservable (names : List Bytes) : Observable (nameList names) := by
      unfold nameList
      dsimp only
      split <;> trivial
    have registered : hasClientCallback entry.1 = true := List.any_eq_true.mpr ⟨entry, member, by simp⟩
    simp only [Clients.clientVariables, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [executableBuiltinMissing, registered, Bool.not_true, Bool.false_eq_true, ite_false]
    all_goals try (cases scope.client <;> simp [fromObject, Observable, bool, number, timestamp] <;> done)
    all_goals try (cases scope.session <;> simp [fromObject, Observable, bool, number] <;> done)
    all_goals try (cases Clients.activeClientsFor st scope <;> simp [fromObject, Observable, number] <;> done)
    · cases h : scope.client with
      | none => simp [fromObject, Observable]
      | some c =>
        simp only [fromObject, h, Option.map_some, Option.getD_some, Option.bind_some]
        cases c.session.bind (sessionById st) <;> simp [text, Observable]
    · cases h : scope.client with
      | none => simp [fromObject, Observable]
      | some c =>
        simp only [fromObject, h, Option.map_some, Option.getD_some, Option.bind_some]
        cases c.lastSession.bind (sessionById st) <;> simp [text, Observable]
    · cases h : scope.client with
      | none => simp [controlClient, fromObject, h, Observable]
      | some c =>
        simp only [controlClient, fromObject, h, Option.map_some, Option.getD_some, height c h rfl, ite_true]
        exact ⟨trivial, by simp⟩
    · cases scope.session with
      | none => simp [fromObject, Observable]
      | some s => simp [fromObject, Clients.namesOn, namesObservable, nameList_missing]
    · cases Clients.activeClientsFor st scope with
      | none => simp [fromObject, Observable]
      | some cs => simp [fromObject, Clients.namesOn, namesObservable, nameList_missing]
  rcases ready with ⟨registered, ready⟩
  let keyMatches := fun entry : String × Variable => bytes entry.1 == bytes name
  cases client : Clients.clientVariables.find? keyMatches with
  | some entry =>
    have member := List.mem_of_find?_eq_some client
    have test : keyMatches entry = true := List.find?_some client
    have key := (Exec.bytes_eq_iff entry.1 name).mp (beq_iff_eq.mp test)
    have isClient : hasClientCallback name = true := List.any_eq_true.mpr ⟨entry, member, test⟩
    simp only [isClient, ite_true] at ready
    obtain ⟨observed, missing⟩ := clientContract entry member (by simpa only [key] using ready)
    have found : executableBuiltin ctx st scope (bytes name) = some (entry.2 ctx st scope) := by
      dsimp only [keyMatches] at client
      simp only [executableBuiltin, client]
    exact ⟨_, found, observed, by simpa only [key] using missing, executableBuiltin_lookup _ _ _ _ _ _ _ found⟩
  | none =>
    have noClient : hasClientCallback name = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨entry, member, test⟩ := List.any_eq_true.mp h
      exact List.find?_eq_none.mp client entry member test
    simp only [noClient, Bool.false_eq_true, ite_false] at ready
    obtain ⟨entry, member, test⟩ := List.any_eq_true.mp registered
    have base := (List.mem_append.mp member).resolve_left (fun h => List.find?_eq_none.mp client entry h test)
    cases foundBase : (stateVariables ++ clientVariables).find? keyMatches with
    | none => exact (List.find?_eq_none.mp foundBase entry base test).elim
    | some row =>
      have test : keyMatches row = true := List.find?_some foundBase
      have key := (Exec.bytes_eq_iff row.1 name).mp (beq_iff_eq.mp test)
      have observed : BuiltinObservationsFor ctx st scope row.1 := key.symm ▸ ready
      have member := List.mem_of_find?_eq_some foundBase
      have found : executableBuiltin ctx st scope (bytes name) = some (row.2 ctx st scope) := by
        dsimp only [keyMatches] at client foundBase
        simp only [executableBuiltin, builtin, client, foundBase]
      refine ⟨_, found, callbacks_observable ctx st scope row observed member, ?_,
        executableBuiltin_lookup _ _ _ _ _ _ _ found⟩
      simpa only [executableBuiltinMissing, noClient, Bool.not_false, ite_true, key] using
        callbacks_missing ctx st scope row observed member

private def executableCaseContext : Context :=
  Exec.formatContext { catalog := { rows := #[], renames := [] } } {}

private def executableClientScope : Scope :=
  { client := some { name := bytes "control", control := true, lastSession := some 42 } }

private def executablePaneScope : Scope :=
  { pane := some (default, { (default : Pane) with id := 7 }) }

theorem executable_client_name_case :
    ExecutableBuiltinReady executableCaseContext default executableClientScope "client_name" ∧
      (Exec.formatEngine executableCaseContext default).lookup executableClientScope .ordinary []
        (bytes "client_name") = .text (bytes "control") := by
  have ready : ExecutableBuiltinReady executableCaseContext default executableClientScope "client_name" := by
    refine ⟨by decide +kernel, ?_⟩
    simp only [show hasClientCallback "client_name" = true from by decide +kernel, ite_true]
    intro _ _ height
    contradiction
  obtain ⟨value, found, _, _, lookup⟩ :=
    executableBuiltin_defined executableCaseContext default executableClientScope .ordinary [] "client_name" ready
  have valueEq : value = .text (bytes "control") := Option.some.inj (found.symm.trans (by decide +kernel))
  exact ⟨ready, by rw [lookup, valueEq]; decide +kernel⟩

theorem executable_pane_id_case :
    ExecutableBuiltinReady executableCaseContext default executablePaneScope "pane_id" ∧
      (Exec.formatEngine executableCaseContext default).lookup executablePaneScope .ordinary []
        (bytes "pane_id") = .text (bytes "%7") := by
  have ready : ExecutableBuiltinReady executableCaseContext default executablePaneScope "pane_id" := by
    refine ⟨by decide +kernel, ?_⟩
    simp only [show hasClientCallback "pane_id" = false from by decide +kernel, Bool.false_eq_true, ite_false]
    exact BuiltinObservationsFor.paneId _ _ _
  obtain ⟨value, found, _, _, lookup⟩ :=
    executableBuiltin_defined executableCaseContext default executablePaneScope .ordinary [] "pane_id" ready
  have valueEq : value = .text (bytes "%7") := Option.some.inj (found.symm.trans (by decide +kernel))
  exact ⟨ready, by rw [lookup, valueEq]; decide +kernel⟩

theorem executable_client_last_session_missing_case :
    ExecutableBuiltinReady executableCaseContext default executableClientScope "client_last_session" ∧
      (Exec.formatEngine executableCaseContext default).lookup executableClientScope .ordinary []
        (bytes "client_last_session") = .missing := by
  have ready : ExecutableBuiltinReady executableCaseContext default executableClientScope "client_last_session" := by
    refine ⟨by decide +kernel, ?_⟩
    simp only [show hasClientCallback "client_last_session" = true from by decide +kernel, ite_true]
    intro _ _ height
    contradiction
  obtain ⟨value, _, _, missing, lookup⟩ :=
    executableBuiltin_defined executableCaseContext default executableClientScope .ordinary [] "client_last_session" ready
  have valueEq : value = .missing := missing.mpr (by decide +kernel)
  exact ⟨ready, by rw [lookup, valueEq]; decide +kernel⟩

theorem expand_executable_rich_total (ctx : Context) (st : State) (scope : Scope)
    (caps : Format.Caps) (flags : Format.Flags) (input : Bytes) (name : Bytes → Prop)
    (maxObs maxLoop : Nat) (reference : ctx.width = Format.referenceWidths)
    (safe : Format.RichFormat caps flags name maxObs maxLoop [] Format.depthLimit input)
    (available : Format.RichAvailable caps (Exec.formatEngine ctx st) scope [] name maxObs maxLoop
      Format.depthLimit (requireWidths := false)) :
    ∃ output, Format.expand (Exec.formatEngine ctx st) scope flags input = .ok output ∧
      (Format.RichBounded caps (Exec.formatEngine ctx st) scope [] name maxObs maxLoop →
        output.length ≤ Format.richLengthBound maxObs maxLoop Format.depthLimit input.length ∧
        output.length ≤ Format.exprBound maxObs maxLoop flags Format.depthLimit input) := by
  let sources := Exec.formatEngine ctx st
  have widths : Format.ValidWidths sources.width := by
    change Format.ValidWidths ctx.width
    rw [reference]
    exact Format.referenceWidths_valid
  have observed := Format.richAvailable_with_widths available widths
  obtain ⟨output, expanded⟩ := Format.expand_rich_total caps sources scope flags input name maxObs maxLoop
    safe observed
  refine ⟨output, expanded, ?_⟩
  intro bounded
  obtain ⟨uniform, hUniform, uniformBound⟩ := Format.expand_rich_length_bound caps sources scope flags
    input name maxObs maxLoop safe observed bounded
  obtain ⟨exactOut, hExact, exactBound⟩ := Format.expand_rich_exact_bound caps sources scope flags
    input name maxObs maxLoop safe observed bounded
  exact ⟨(Except.ok.inj (hUniform.symm.trans expanded)) ▸ uniformBound,
    (Except.ok.inj (hExact.symm.trans expanded)) ▸ exactBound⟩

end Tmuxspec.Server.Formats
