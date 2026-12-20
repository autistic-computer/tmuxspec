import Tmuxspec.Format.Loops
import Tmuxspec.Format.Fuzzy

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

def conditional (lookup : Bytes → Except Reason (Option Bytes)) (eval : Bytes → Result) :
    List Bytes → Result
  | [] => .ok []
  | [fallback] => eval fallback
  | condition :: branch :: rest => do
    let found ← lookup condition
    let value ← match found with
      | some value => pure value
      | none => do
        let expanded ← eval condition
        pure (if expanded == condition then [] else expanded)
    if truth value then eval branch
    else conditional lookup eval rest

def booleanFold (eval : Bytes → Result) (conjunction : Bool) : List Bytes → Result
  | [] => .ok (boolean conjunction)
  | next :: rest => do
    let value ← eval next
    if truth value != conjunction then return boolean (!conjunction)
    booleanFold eval conjunction rest

def byteCompare : Bytes → Bytes → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: left, b :: right =>
    if a < b then .lt else if a > b then .gt else byteCompare left right

def hasGlobClass : Bytes → Bool
  | 91 :: 58 :: _ => true
  | _ :: rest => hasGlobClass rest
  | [] => false

def globMatch (sources : Given σ) (fold : Bool) (pattern text : Bytes) : Result :=
  match sources.glob fold pattern text with
  | some result => .ok (boolean result)
  | none =>
    let known := Regex.hasCharacterInfo sources.characters
    if fold then
      if known pattern && known text then
        .ok (boolean (Tmuxspec.Find.fnmatchFold sources.characters pattern text))
      else .error .globLocale
    else if hasGlobClass pattern && !known text then .error .globLocale
    else .ok (boolean (Tmuxspec.Find.fnmatchWith
      (Tmuxspec.Find.classPredicate sources.characters) pattern text))

def compareValues (sources : Given σ) (modifier : Modifier) (left right : Bytes) : Result :=
  if modifier.name == [109] then
    let flags := modifier.args.headD []
    if flags.contains 112 then fuzzy true left right sources.width
    else if flags.contains 122 then fuzzy false left right sources.width
    else if flags.contains 114 then
      (Regex.test sources.characters (flags.contains 105) left right).map boolean
    else globMatch sources (flags.contains 105) left right
  else
    let order := byteCompare left right
    .ok (boolean (match modifier.name with
      | [61, 61] => order == .eq
      | [33, 61] => order != .eq
      | [60] => order == .lt
      | [62] => order == .gt
      | [60, 61] => order != .gt
      | [62, 61] => order != .lt
      | _ => false))

def repeatText (piece count : Bytes) : Bytes :=
  match number count 1 10000 with
  | none => []
  | some n => if n.toNat * piece.length > 65536 then [] else (List.replicate n.toNat piece).flatten

def cycle (sources : Given σ) (flags : Flags) (step : Nat) (body : Bytes) : Bytes :=
  if !flags.status || flags.noCycle || body.isEmpty then []
  else
    let frames := body.splitOn 44
    let index := (sources.originMs % 18446744073709551616) / (step * 100) % frames.length
    frames[index]?.getD []

def ordinaryBase (sources : Given σ) (scope : σ) (locals : Locals) (eval : Bytes → Result)
    (set : Settings) (body : Bytes) : Except Reason (Option Bytes) := do
  if set.has .windowName || set.has .sessionName then
    let kind := if set.has .windowName then ObjectKind.window else .session
    if kind == .window && !sources.hasObject scope .session then return none
    return some (boolean (sources.nameExists scope kind (← eval body)))
  if set.has .paneSearch then
    let _ ← eval body
    if sources.hasObject scope .pane then throw .paneSearch
    return some [48]
  if set.has .repeatValue then
    let some (left, right) := choose body | return none
    let piece ← eval left
    let count ← eval right
    return some (repeatText piece count)
  if set.has .negate || set.has .doubleNegate then
    let value ← eval body
    return some (boolean (truth value != set.has .negate))
  if let some conjunction := set.booleanOp then
    return some (← booleanFold eval conjunction (splitVisible body))
  if let some modifier := set.compareOp then
    let some (left, right) := choose body | return none
    let left ← eval left
    let right ← eval right
    return some (← compareValues sources modifier left right)
  if body.head? == some 63 then
    return some (← conditional (lookupValue sources scope locals set) eval (splitVisible body.tail))
  if let some expression := set.expression then
    return some (← arithmetic eval expression body)
  if containsTemplate body then return some (← eval body)
  return some ((← lookupValue sources scope locals set body).getD [])

def baseValue (sources : Given σ) (eval : Evaluate σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (set : Settings) (body : Bytes) :
    Except Reason (Option Bytes) := do
  let nested := eval scope locals flags ancestors
  if set.has .capability || set.has .feature || set.has .clientEnvironment then
    let query := if set.has .clientEnvironment then ClientQuery.environment
      else if set.has .feature then .feature else .capability
    return some (cString (sources.clientQuery scope query body))
  if set.has .animate then return some (cycle sources flags set.cycleStep body)
  if set.has .literal then return some (unescape 0 body)
  if set.has .character then
    let text ← nested body
    let value := (number text 32 126).map fun n => [n.toNat.toUInt8]
    return some (value.getD [])
  if set.has .colour then
    let text ← nested body
    if set.has .foreground || set.has .background then
      return some (toSgr (sources.themeColour scope) (set.has .background) text)
    return some ((Tmuxspec.Options.colourFromString Tmuxspec.Options.colourNames text).map forceRgb |>.getD [])
  let inLoop := expandLoop sources eval scope flags ancestors set
  if set.has .sessions then inLoop .sessions body
  else if set.has .windows then inLoop .windows body
  else if set.has .panes then inLoop .panes body
  else if set.has .clients then inLoop .clients body
  else if set.has .options then
    match optionScope set.loopFlags with
    | some selected => inLoop (.options selected) body
    | none => .ok (some [])
  else if set.has .environment then
    match environmentScope set.loopFlags with
    | some selected => inLoop (.environment selected) body
    | none => .ok (some [])
  else ordinaryBase sources scope locals nested set body

def replace (sources : Given σ) (eval : Evaluate σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (key : Bytes) : Except Reason (Option Bytes) := do
  let parsed ← parseModifiers (eval scope locals flags ancestors) key
  let (modifiers, body) := parsed.getD ([], key)
  let set := modifiers.foldl collect {}
  let some base ← baseValue sources eval scope locals flags ancestors set body | return none
  return some (← postprocess (fun mode => eval scope locals mode ancestors) flags set base sources.width sources.characters)

def alias (byte : UInt8) : Option Bytes :=
  (match byte with
    | 68 => some "pane_id"
    | 70 => some "window_flags"
    | 72 => some "host"
    | 73 => some "window_index"
    | 80 => some "pane_index"
    | 83 => some "session_name"
    | 84 => some "pane_title"
    | 87 => some "window_name"
    | 104 => some "host_short"
    | _ => none).map bytes

inductive ScanStep where
  | stop (output : Bytes)
  | next (output : Bytes) (extra : Nat) (styleBound : Option Nat)
  | key (body : Bytes) (extra : Nat) (styleBound : Option Nat)
deriving DecidableEq, Repr

def hashes (tail : Bytes) (bound : Option Nat) : ScanStep :=
  let count := (tail.takeWhile (· == 35)).length + 1
  match tail.drop (count - 1) with
  | [] => .stop (List.replicate (count / 2) 35)
  | 91 :: _ =>
    let bound := (seek [93] 0 (35 :: tail)).map (tail.length + 1 - ·)
    .next (List.replicate count 35 ++ [91]) count bound
  | _ => .next (List.replicate (count / 2) 35) (count - 1 - count % 2) bound

def hashStep (flags : Flags)
    (bound : Option Nat) (tail : Bytes) : Except Reason ScanStep :=
  match tail with
  | [] => .ok (.stop [])
  | 40 :: after =>
    match seekJob 1 after with
    | none => .ok (.stop [])
    | some index => if flags.noJobs then .ok (.next [] (index + 2) bound) else .error .job
  | 123 :: after =>
    match seek [125] 0 (35 :: tail) with
    | none => .ok (.stop [])
    | some index => .ok (.key (after.take (index - 2)) index bound)
  | 91 :: _ | 35 :: _ => .ok (hashes tail bound)
  | 44 :: _ => .ok (.next [44] 1 bound)
  | 125 :: _ => .ok (.next [125] 1 bound)
  | next :: after =>
    let key := if bound.all (after.length < ·) then alias next else none
    match key with
    | some name => .ok (.key name 1 bound)
    | none => .ok (.next [35, next] 1 bound)

def scanStep (flags : Flags) (bound : Option Nat) (first : UInt8) (tail : Bytes) :
    Except Reason ScanStep :=
  if first == 35 then hashStep flags bound tail else .ok (.next [first] 0 bound)

def scan (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags)
    (input : Bytes) (bound : Option Nat := none) : Result :=
  match input with
  | [] => .ok []
  | first :: tail =>
    match scanStep flags bound first tail with
    | .error reason => .error reason
    | .ok (.stop output) => .ok output
    | .ok (.next output extra nextBound) =>
      (scan replacer flags (tail.drop extra) nextBound).map (output ++ ·)
    | .ok (.key key extra nextBound) =>
      match replacer key with
      | .error reason => .error reason
      | .ok none => .ok []
      | .ok (some output) => (scan replacer flags (tail.drop extra) nextBound).map (output ++ ·)
termination_by input.length
decreasing_by all_goals simp <;> omega

def expandAt (sources : Given σ) : Nat → Evaluate σ
  | 0 => fun _ _ _ _ _ => .ok []
  | depth + 1 => fun scope locals flags ancestors input => do
    let input ← timePass sources flags (cString input)
    scan (replace sources (expandAt sources depth) scope locals flags ancestors) flags input

def expandWithoutScratch (sources : Given σ) (scope : σ) (flags : Flags) (input : Bytes) : Result :=
  expandAt sources depthLimit scope [] flags [] input

end Tmuxspec.Format
