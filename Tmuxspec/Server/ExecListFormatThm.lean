import Tmuxspec.Server.ExecState
import Init.Data.Range.Lemmas

namespace Tmuxspec.Server.Exec

open Parse (bytes)

def listFormatScopes (st : State) (inv : Invocation) (spec : ListFormat) :
    Array (Format.LoopItem Formats.Scope) :=
  spec.rows.toArray.map fun target => { scope := Formats.scopeOf st inv target }

def listFormatInitialScratch (st : State) (inv : Invocation) (spec : ListFormat) :
    Format.Scratch Formats.Scope :=
  spec.scratch.toList.map (·, listFormatScopes st inv spec)

def listFormatRowContext (params : Params) (ctx : Formats.Context) (st : State)
    (inv : Invocation) (spec : ListFormat) (callerOnly : Bool) (i : Nat)
    (scratch : Format.Scratch Formats.Scope) : Option (Format.Given Formats.Scope × Formats.Scope) := do
  let rows := listFormatScopes st inv spec
  let original ← rows[i]?
  let row ← ((spec.scratch.bind (scratch.lookup ·)).getD rows)[i]?
  let scope := if spec.scratch == some .panes then
    Formats.defaults st original.scope.creator original.scope.client original.scope.session
      original.scope.link row.scope.pane []
    else row.scope
  let locals := params.formatLocals ++ [(bytes "line", Formats.natText (spec.line i))]
  let (engine, scope) := scopedFormat ctx st inv scope locals callerOnly false
  return (listFormatEngine ctx spec engine, scope)

def listFormatExpansion (spec : ListFormat) (engine : Format.Given Formats.Scope)
    (scope : Formats.Scope) (text : Bytes) : Format.Expansion Formats.Scope Bytes :=
  Format.expandScratchAt engine Format.depthLimit scope [] {} spec.scratch.toList text

def listFormatRow (params : Params) (ctx : Formats.Context) (st : State) (inv : Invocation)
    (spec : ListFormat) (callerOnly : Bool)
    (expand : Format.Given Formats.Scope → Formats.Scope → Bytes → Format.Expansion Formats.Scope Bytes)
    (i : Nat) : StateT (Format.Scratch Formats.Scope) (Except String) (Option Bytes) := fun scratch => do
  let some (engine, scope) := listFormatRowContext params ctx st inv spec callerOnly i scratch
    | throw "list format"
  let render := expand engine scope
  let finish := fun scratch => do
    let (line, next) ← (render spec.template scratch).mapError
      (formatFailure (if callerOnly then "list format" else "format expansion"))
    return (some line, next)
  match spec.filter with
  | none => finish scratch
  | some filter =>
    let (value, next) ← (render filter scratch).mapError
      (formatFailure (if callerOnly then "list filter format" else "format expansion"))
    if Panes.formatTrue value then finish next else return (none, next)

def listFormatOrdinaryExpansion (engine : Format.Given Formats.Scope) (scope : Formats.Scope)
    (text : Bytes) : Format.Expansion Formats.Scope Bytes :=
  Format.liftResult (Format.expand engine scope {} text)

theorem renderListFormat_spec (params : Params) (ctx : Formats.Context) (st : State)
    (inv : Invocation) (spec : ListFormat) (callerOnly : Bool) :
    renderListFormat params ctx st inv spec callerOnly =
      (((List.range spec.rows.length).mapM
        (listFormatRow params ctx st inv spec callerOnly (listFormatExpansion spec))).run
        (listFormatInitialScratch st inv spec)).map (fun result => result.1.filterMap id) := by
  let row := listFormatRow params ctx st inv spec callerOnly (listFormatExpansion spec)
  let step := fun i (acc : Format.Scratch Formats.Scope × Array Bytes) => do
    let (line, next) ← (row i).run acc.1
    return ForInStep.yield (next, line.elim acc.2 acc.2.push)
  have walk (indices : List Nat) (scratch : Format.Scratch Formats.Scope) (output : Array Bytes) :
      ((forIn indices (scratch, output) step).map fun acc => acc.2.toList) =
        (((indices.mapM row).run scratch).map fun result => output.toList ++ result.1.filterMap id) := by
    induction indices generalizing scratch output with
    | nil => simp [StateT.run, pure, StateT.pure, Except.pure, Except.map]
    | cons i indices ih =>
      simp only [List.forIn_cons, List.mapM_cons, step, StateT.run, bind, StateT.bind, pure, StateT.pure]
      cases rendered : row i scratch with
      | error reason => rfl
      | ok result =>
        rcases result with ⟨line, next⟩
        change ((forIn indices (next, line.elim output output.push) step).map fun acc => acc.2.toList) = _
        rw [ih]
        cases rest : indices.mapM row next with
        | error reason => simp [StateT.run, Except.map, Except.bind, rest]
        | ok result =>
          cases line <;> simp [StateT.run, Except.map, Except.bind, Except.pure, rest,
            Array.toList_push, List.append_assoc]
  simp only [renderListFormat, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', Array.size_map,
    List.size_toArray]
  simp only [bind_pure_comp]
  have ordered := walk (List.range spec.rows.length) (listFormatInitialScratch st inv spec) #[]
  simp only [List.nil_append] at ordered
  rw [← ordered]
  apply congrArg (Except.map (fun (acc : Format.Scratch Formats.Scope × Array Bytes) => acc.2.toList))
  congr 1
  funext i acc
  rcases acc with ⟨scratch, output⟩
  have scopes : listFormatScopes st inv spec =
      spec.rows.toArray.map (fun target => { scope := Formats.scopeOf st inv target }) := rfl
  simp only [step, row, listFormatRow, listFormatRowContext, listFormatExpansion, StateT.run,
    pure, Except.pure, bind, Except.bind, Functor.map, Except.map, ← scopes]
  cases original : (listFormatScopes st inv spec)[i]? with
  | none => rfl
  | some original =>
    cases selected : ((spec.scratch.bind (scratch.lookup ·)).getD (listFormatScopes st inv spec))[i]? with
    | none => rfl
    | some selected =>
      simp only [Option.bind_some]
      cases spec.filter with
      | none =>
        dsimp only
        split <;> rename_i expanded <;> rw [expanded] <;> rfl
      | some filter =>
        dsimp only
        split
        · rename_i expanded
          rw [expanded]
        · rename_i result expanded
          rw [expanded]
          dsimp only
          cases Panes.formatTrue result.1 <;> simp only [Bool.not_false, Bool.not_true,
            ite_true, Bool.false_eq_true, ite_false]
          · rfl
          · split <;> rename_i expanded <;> rw [expanded] <;> rfl

def ListFormatScratchFree (params : Params) (ctx : Formats.Context) (st : State)
    (inv : Invocation) (spec : ListFormat) (callerOnly : Bool) : Prop :=
  let initial := listFormatInitialScratch st inv spec
  ∀ i ∈ List.range spec.rows.length,
    match listFormatRowContext params ctx st inv spec callerOnly i initial with
    | none => True
    | some (engine, scope) =>
      ∀ text, text = spec.template ∨ spec.filter = some text →
        (listFormatExpansion spec engine scope text).run initial =
          (listFormatOrdinaryExpansion engine scope text).run initial

def independentListFormatRow (params : Params) (ctx : Formats.Context) (st : State)
    (inv : Invocation) (spec : ListFormat) (callerOnly : Bool) (i : Nat) :
    Except String (Option Bytes) :=
  ((listFormatRow params ctx st inv spec callerOnly listFormatOrdinaryExpansion i).run
    (listFormatInitialScratch st inv spec)).map Prod.fst

theorem renderListFormat_independent (params : Params) (ctx : Formats.Context) (st : State)
    (inv : Invocation) (spec : ListFormat) (callerOnly : Bool)
    (scratchFree : ListFormatScratchFree params ctx st inv spec callerOnly) :
    renderListFormat params ctx st inv spec callerOnly =
      ((List.range spec.rows.length).mapM
        (independentListFormatRow params ctx st inv spec callerOnly)).map (List.filterMap id) := by
  let initial := listFormatInitialScratch st inv spec
  let row := listFormatRow params ctx st inv spec callerOnly (listFormatExpansion spec)
  let independent := independentListFormatRow params ctx st inv spec callerOnly
  have agree (i : Nat) (hi : i ∈ List.range spec.rows.length) :
      row i initial = (independent i).map (·, initial) := by
    have expansion := scratchFree i hi
    simp only [row, independent, listFormatRow, independentListFormatRow, StateT.run]
    cases context : listFormatRowContext params ctx st inv spec callerOnly i initial with
    | none => rfl
    | some selected =>
      rcases selected with ⟨engine, scope⟩
      dsimp only [initial] at context
      rw [context] at expansion
      dsimp only at expansion
      have template := expansion spec.template (.inl rfl)
      have lift (text : Bytes) :
          listFormatOrdinaryExpansion engine scope text (listFormatInitialScratch st inv spec) =
          (Format.expand engine scope {} text).map
            (·, listFormatInitialScratch st inv spec) := rfl
      simp only [StateT.run] at template
      cases filter : spec.filter with
      | none =>
        dsimp only [initial]
        rw [template, lift]
        cases Format.expand engine scope {} spec.template <;> rfl
      | some text =>
        have pass := expansion text (.inr filter)
        simp only [StateT.run] at pass
        dsimp only [initial]
        rw [pass, lift]
        cases Format.expand engine scope {} text with
        | error reason => rfl
        | ok value =>
          simp only [Except.map, Except.mapError, bind, Except.bind]
          cases Panes.formatTrue value with
          | false => rfl
          | true =>
            simp only [ite_true]
            rw [template, lift]
            cases Format.expand engine scope {} spec.template <;> rfl
  have walk (indices : List Nat) (within : ∀ i ∈ indices, i ∈ List.range spec.rows.length) :
      (indices.mapM row).run initial = (indices.mapM independent).map (·, initial) := by
    induction indices with
    | nil => rfl
    | cons i indices ih =>
      simp only [List.mapM_cons, StateT.run, bind, StateT.bind, pure, StateT.pure,
        agree i (within i (by simp))]
      cases step : independent i with
      | error reason => rfl
      | ok line =>
        simp only [Except.map, Except.bind]
        rw [show List.mapM row indices initial = (indices.mapM independent).map (·, initial) from
          ih (fun j hj => within j (List.mem_cons_of_mem _ hj))]
        cases indices.mapM independent <;> rfl
  rw [renderListFormat_spec]
  change ((List.range spec.rows.length).mapM row |>.run initial).map _ = _
  rw [walk _ (fun _ h => h)]
  cases (List.range spec.rows.length).mapM independent <;> rfl

inductive ListFormatRowFailure
    (row : Nat → StateT (Format.Scratch Formats.Scope) (Except String) (Option Bytes)) :
    List Nat → Format.Scratch Formats.Scope → Prop where
  | here : row i scratch = .error reason → ListFormatRowFailure row (i :: rest) scratch
  | later : row i scratch = .ok (line, next) → ListFormatRowFailure row rest next →
    ListFormatRowFailure row (i :: rest) scratch

theorem renderListFormat_outside_iff (params : Params) (ctx : Formats.Context) (st : State)
    (inv : Invocation) (spec : ListFormat) (callerOnly : Bool) :
    (∃ reason, renderListFormat params ctx st inv spec callerOnly = .error reason) ↔
      ListFormatRowFailure (listFormatRow params ctx st inv spec callerOnly (listFormatExpansion spec))
        (List.range spec.rows.length) (listFormatInitialScratch st inv spec) := by
  let row := listFormatRow params ctx st inv spec callerOnly (listFormatExpansion spec)
  have walk (indices : List Nat) (scratch : Format.Scratch Formats.Scope) :
      (∃ reason, (((indices.mapM row).run scratch).map (fun result => result.1.filterMap id)) =
        .error reason) ↔ ListFormatRowFailure row indices scratch := by
    induction indices generalizing scratch with
    | nil =>
      constructor
      · rintro ⟨_, bad⟩
        cases bad
      · intro bad
        cases bad
    | cons i rest ih =>
      simp only [List.mapM_cons, StateT.run, bind, StateT.bind, pure, StateT.pure]
      cases expanded : row i scratch with
      | error reason =>
        exact ⟨fun _ => .here expanded, fun _ => ⟨reason, rfl⟩⟩
      | ok result =>
        obtain ⟨line, next⟩ := result
        have tail :
            (∃ reason, (do
              let (lines, after) ← rest.mapM row next
              pure (line :: lines, after) : Except String (List (Option Bytes) × Format.Scratch Formats.Scope)).map
                (fun result => result.1.filterMap id) = .error reason) ↔
            (∃ reason, (((rest.mapM row).run next).map (fun result => result.1.filterMap id)) =
                .error reason) := by
          cases remaining : rest.mapM row next <;>
            simp [StateT.run, remaining, bind, Except.bind, pure, Except.pure, Except.map]
        change (∃ reason, (do
          let (lines, after) ← rest.mapM row next
          pure (line :: lines, after) : Except String (List (Option Bytes) × Format.Scratch Formats.Scope)).map
            (fun result => result.1.filterMap id) = .error reason) ↔ _
        rw [tail, ih]
        refine ⟨.later expanded, ?_⟩
        intro bad
        cases bad with
        | here failed => rw [expanded] at failed; cases failed
        | later rendered failed =>
          rw [expanded] at rendered
          cases rendered
          exact failed
  rw [renderListFormat_spec]
  exact walk _ _

end Tmuxspec.Server.Exec
