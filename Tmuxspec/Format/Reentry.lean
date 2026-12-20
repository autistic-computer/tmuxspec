import Tmuxspec.Format.ExpandCore

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

abbrev Scratch (σ : Type) := List (LoopKind × Array (LoopItem σ))
abbrev Expansion (σ : Type) := StateT (Scratch σ) (Except Reason)
abbrev StatefulEvaluate (σ : Type) := σ → Locals → Flags → List LoopKind → Bytes → Expansion σ Bytes

def liftResult (result : Except Reason α) : Expansion σ α :=
  fun state => result.map (·, state)

def writeRows (kind : LoopKind) (rows : List (LoopItem σ)) (state : Scratch σ) : Scratch σ :=
  let old := (state.lookup kind).getD #[]
  (kind, rows.toArray ++ old.extract rows.length old.size) :: state.filter (fun entry => entry.1 != kind)

def sessionIdentity (sources : Given σ) (scope : σ) : Value :=
  sources.lookup scope .ordinary [] (bytes "session_id")

def sameSession (sources : Given σ) (row active : LoopItem σ) : Bool :=
  match sessionIdentity sources row.scope, sessionIdentity sources active.scope with
  | .text rowId, .text activeId => !rowId.isEmpty && rowId == activeId
  | _, _ => row.current

def loopOwner (sources : Given σ) (kind : LoopKind) (scope : σ) : Value :=
  sources.lookup scope .ordinary [] (bytes (if kind == .windows then "session_id" else "window_id"))

def expandLoopScratch (sources : Given σ) (eval : StatefulEvaluate σ) (scope : σ) (flags : Flags)
    (ancestors : List LoopKind) (settings : Settings) (kind : LoopKind) (body : Bytes) :
    Expansion σ (Option Bytes) := do
  if (kind == .windows && !sources.hasObject scope .session) ||
      (kind == .panes && !sources.hasObject scope .window) then return none
  if (kind == .options .session || kind == .environment .session) &&
      !sources.hasObject scope .session then return some []
  if kind == .options .window && !sources.hasObject scope .window then return some []
  if kind == .options .pane && !sources.hasObject scope .pane then return some []
  if let some reason := sources.loopError scope kind settings.sort then throw reason
  let (normal, active) := (if kind.activeTemplate then choose body else none).getD (body, body)
  let rows := sources.loopRows scope kind settings.sort
  if kind.sortScratch then
    let scratch ← get
    let old := (scratch.lookup kind).getD #[]
    if ancestors.contains kind && (rows.length + 99) / 100 > (old.size + 99) / 100 then
      throw .loopReentry
    set (writeRows kind rows scratch)
  let selected := rows.find? (·.current)
  let original := rows.toArray
  let mut output := #[]
  for index in [:original.size] do
    let scratch ← get
    let current := if kind.sortScratch then (scratch.lookup kind).getD original else original
    let visible := (current.extract 0 original.size).map fun row =>
      if kind == .sessions then
        { row with current := selected.any (sameSession sources row) }
      else if kind == .windows || kind == .panes then
        { row with current := row.current && loopOwner sources kind row.scope == loopOwner sources kind scope }
      else row
    let some row := visible[index]? | throw .loopReentry
    let ownerChanged := (kind == .windows || kind == .panes) &&
      loopOwner sources kind row.scope != loopOwner sources kind scope
    let client := fun id => sources.lookup id .ordinary [] (bytes "client_name")
    let clientChanged := kind.sortScratch && kind != .clients && client row.scope != client scope
    let rowScope ←
      if ownerChanged || clientChanged then
        match sources.loopRebase kind scope row.scope with
        | some combined => pure combined
        | none => throw .loopReentry
      else pure row.scope
    let next ← eval rowScope (rowLocals kind visible index ++ row.entries) flags (kind :: ancestors)
      (if row.current then active else normal)
    output := output.push next
  return some output.toList.flatten

def parseScratch (eval : Bytes → Expansion σ Bytes) (input : Bytes) :
    Expansion σ (Option (List Modifier × Bytes)) :=
  match input with
  | [] => pure none
  | first :: tail =>
    match modifierPass first tail with
    | .done body => pure (some ([], body))
    | .invalid => pure none
    | .step modifier extra => do
      let args ← modifier.args.mapM fun arg => eval (unescape 0 arg)
      let remaining ← parseScratch eval (tail.drop extra)
      return remaining.map fun (modifiers, body) => (⟨modifier.name, args⟩ :: modifiers, body)
termination_by input.length
decreasing_by simp; omega

def conditionalScratch (lookup : Bytes → Except Reason (Option Bytes))
    (eval : Bytes → Expansion σ Bytes) : List Bytes → Expansion σ Bytes
  | [] => pure []
  | [fallback] => eval fallback
  | condition :: branch :: rest => do
    let value ← match ← liftResult (lookup condition) with
      | some value => pure value
      | none => do
        let expanded ← eval condition
        pure (if expanded == condition then [] else expanded)
    if truth value then eval branch else conditionalScratch lookup eval rest

def booleanScratch (eval : Bytes → Expansion σ Bytes) (conjunction : Bool) :
    List Bytes → Expansion σ Bytes
  | [] => pure (boolean conjunction)
  | next :: rest => do
    if truth (← eval next) != conjunction then return boolean (!conjunction)
    booleanScratch eval conjunction rest

def ordinaryScratch (sources : Given σ) (scope : σ) (locals : Locals)
    (eval : Bytes → Expansion σ Bytes) (settings : Settings) (body : Bytes) :
    Expansion σ (Option Bytes) := do
  if settings.has .windowName || settings.has .sessionName then
    let kind := if settings.has .windowName then ObjectKind.window else .session
    if kind == .window && !sources.hasObject scope .session then return none
    return some (boolean (sources.nameExists scope kind (← eval body)))
  if settings.has .paneSearch then
    let _ ← eval body
    if sources.hasObject scope .pane then throw .paneSearch
    return some [48]
  if settings.has .repeatValue then
    let some (left, right) := choose body | return none
    let piece ← eval left
    let count ← eval right
    return some (repeatText piece count)
  if settings.has .negate || settings.has .doubleNegate then
    return some (boolean (truth (← eval body) != settings.has .negate))
  if let some conjunction := settings.booleanOp then
    return some (← booleanScratch eval conjunction (splitVisible body))
  if let some modifier := settings.compareOp then
    let some (left, right) := choose body | return none
    let left ← eval left
    let right ← eval right
    return some (← liftResult (compareValues sources modifier left right))
  if body.head? == some 63 then
    return some (← conditionalScratch (lookupValue sources scope locals settings) eval (splitVisible body.tail))
  if let some expression := settings.expression then
    let some op := arithmeticOp (expression.args.headD []) | return some []
    let floating := (expression.args[1]?.getD []).contains 102
    let some precision := (match expression.args[2]? with
      | some input => number input (-100) 100
      | none => some (if floating then 2 else 0)) | return some []
    let some (left, right) := choose body | return some []
    let left ← eval left
    let right ← eval right
    let some a := Binary64.parse left | return some []
    let some b := Binary64.parse right | return some []
    return some (expressionValue floating (if precision < 0 then 6 else precision.toNat) op a b)
  if containsTemplate body then return some (← eval body)
  return some ((← liftResult (lookupValue sources scope locals settings body)).getD [])

def baseScratch (sources : Given σ) (eval : StatefulEvaluate σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (settings : Settings) (body : Bytes) :
    Expansion σ (Option Bytes) := do
  let nested := eval scope locals flags ancestors
  if settings.has .capability || settings.has .feature || settings.has .clientEnvironment ||
      settings.has .animate || settings.has .literal then
    return ← liftResult (baseValue sources (fun _ _ _ _ _ => .ok []) scope locals flags ancestors settings body)
  if settings.has .character || settings.has .colour then
    let text ← nested body
    return ← liftResult (baseValue sources (fun _ _ _ _ _ => .ok text) scope locals flags ancestors settings body)
  let inLoop := expandLoopScratch sources eval scope flags ancestors settings
  if settings.has .sessions then inLoop .sessions body
  else if settings.has .windows then inLoop .windows body
  else if settings.has .panes then inLoop .panes body
  else if settings.has .clients then inLoop .clients body
  else if settings.has .options then
    match optionScope settings.loopFlags with
    | some selected => inLoop (.options selected) body
    | none => pure (some [])
  else if settings.has .environment then
    match environmentScope settings.loopFlags with
    | some selected => inLoop (.environment selected) body
    | none => pure (some [])
  else ordinaryScratch sources scope locals nested settings body

def replaceScratch (sources : Given σ) (eval : StatefulEvaluate σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (key : Bytes) : Expansion σ (Option Bytes) := do
  let (modifiers, body) := (← parseScratch (eval scope locals flags ancestors) key).getD ([], key)
  let settings := modifiers.foldl collect {}
  let some base ← baseScratch sources eval scope locals flags ancestors settings body | return none
  let value ← match rescanFlags settings flags with
    | none => pure base
    | some mode => eval scope locals mode ancestors base
  let value ← settings.substitutions.reverse.foldlM (fun value modifier => do
    let pattern ← eval scope locals flags ancestors (modifier.args.headD [])
    let withText ← eval scope locals flags ancestors (modifier.args[1]?.getD [])
    liftResult (Regex.substitute sources.characters ((modifier.args[2]?.getD []).contains 105)
      pattern withText value)) value
  return some (← liftResult (postprocess (fun _ _ => .ok []) flags
    { settings with switches := settings.switches.filter (fun switch => switch != .expand && switch != .expandTime)
                    substitutions := [] } value sources.width sources.characters))

def scanScratch (replaceKey : Bytes → Expansion σ (Option Bytes)) (flags : Flags)
    (input : Bytes) (bound : Option Nat := none) : Expansion σ Bytes :=
  match input with
  | [] => pure []
  | first :: tail => do
    match ← liftResult (scanStep flags bound first tail) with
    | .stop output => return output
    | .next output extra nextBound =>
      return output ++ (← scanScratch replaceKey flags (tail.drop extra) nextBound)
    | .key key extra nextBound =>
      let some output ← replaceKey key | return []
      return output ++ (← scanScratch replaceKey flags (tail.drop extra) nextBound)
termination_by input.length
decreasing_by all_goals simp <;> omega

def expandScratchAt (sources : Given σ) : Nat → StatefulEvaluate σ
  | 0 => fun _ _ _ _ _ => pure []
  | depth + 1 => fun scope locals flags ancestors input => do
    let input ← liftResult (timePass sources flags (cString input))
    scanScratch (replaceScratch sources (expandScratchAt sources depth) scope locals flags ancestors)
      flags input

def resumeScratch (sources : Given σ) (scope : σ) (flags : Flags) (input : Bytes) : Result → Result

  | .error .loopReentry =>
    if sources.sortScratchEnabled then (expandScratchAt sources depthLimit scope [] flags [] input).run' []
    else .error .loopReentry
  | result => result

def expandWithScratch (sources : Given σ) (scope : σ) (flags : Flags) (input : Bytes) : Result :=
  resumeScratch sources scope flags input (expandWithoutScratch sources scope flags input)

end Tmuxspec.Format
