import Tmuxspec.Format.Binary64Roundtrip
import Tmuxspec.Format.StrftimeThm
import Tmuxspec.Format.Rules

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

variable {σ : Type}

theorem parse_single_modifier (eval : Bytes → Result) (first : UInt8) (tail body : Bytes)
    (modifier : Modifier) (extra : Nat)
    (step : modifierPass first tail = .step modifier extra)
    (rest : tail.drop extra = 58 :: body) :
    parseModifiers eval (first :: tail) =
      (modifier.args.mapM (fun arg => eval (unescape 0 arg))).map
        (fun args => some ([⟨modifier.name, args⟩], body)) := by
  have done : parseModifiers eval (58 :: body) = .ok (some ([], body)) := by
    rw [parseModifiers.eq_def]
    rfl
  rw [parseModifiers.eq_def]
  simp only [step, rest, done]
  cases modifier.args.mapM (fun arg => eval (unescape 0 arg)) <;> rfl

def bareModifiers : List Bytes :=
  [[33], [33, 33], [38, 38], [124, 124], [61, 61], [33, 61], [60], [62], [60, 61], [62, 61],
   [108], [69], [84], [98], [100], [113], [99], [83], [87], [80], [76], [79], [86]]

theorem parse_short (eval : Bytes → Result) (a : UInt8) (body : Bytes)
    (delimiter : a ≠ 58 ∧ a ≠ 59 ∧ a ≠ 63)
    (first : (bytes "labdnwETSWPOVL!<>A").contains a = true ∨
      (bytes "ImCLNPSOVst=pReqWcA").contains a = true)
    (notPair : (["||", "&&", "!!", "!=", "==", "<=", ">="].map bytes).contains [a, 58] = false) :
    parseModifiers eval (a :: 58 :: body) = .ok (some ([⟨[a], []⟩], body)) := by
  have step : modifierPass a (58 :: body) = .step ⟨[a], []⟩ 0 := by
    rcases first with ha | ha <;>
      simp only [modifierPass, modifierPrefix, modifierStep, List.headD_cons, List.tail_cons,
        show modifierEnd 58 = true from rfl, beq_iff_eq, delimiter.1, delimiter.2.1,
        delimiter.2.2, ha, notPair, Bool.and_true, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ite_false, ite_true, ite_self]
  exact parse_single_modifier eval a _ body _ 0 step rfl

theorem parse_pair (eval : Bytes → Result) (a b : UInt8) (body : Bytes)
    (delimiter : a ≠ 58 ∧ a ≠ 59 ∧ a ≠ 63)
    (middle : modifierEnd b = false)
    (pair : (["||", "&&", "!!", "!=", "==", "<=", ">="].map bytes).contains [a, b] = true) :
    parseModifiers eval (a :: b :: 58 :: body) = .ok (some ([⟨[a, b], []⟩], body)) := by
  have step : modifierPass a (b :: 58 :: body) = .step ⟨[a, b], []⟩ 1 := by
    simp only [modifierPass, modifierPrefix, modifierStep, List.headD_cons, List.tail_cons,
      show modifierEnd 58 = true from rfl, beq_iff_eq, delimiter.1, delimiter.2.1,
      delimiter.2.2, middle, pair, Bool.and_false, Bool.false_and, Bool.true_and,
      Bool.false_eq_true, ite_false, ite_true]
  exact parse_single_modifier eval a _ body _ 1 step rfl

theorem parse_bare (eval : Bytes → Result) (op body : Bytes) (known : op ∈ bareModifiers) :
    parseModifiers eval (op ++ 58 :: body) = .ok (some ([⟨op, []⟩], body)) := by
  simp only [bareModifiers, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
      h | h | h | h | h | h <;>
    subst op <;> simp only [List.cons_append, List.nil_append] <;>
    first | (apply parse_short <;> decide +kernel) | (apply parse_pair <;> decide +kernel)

theorem replace_single (sources : Given σ) (eval : Evaluate σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (key body : Bytes) (modifier : Modifier)
    (parsed : parseModifiers (eval scope locals flags ancestors) key = .ok (some ([modifier], body))) :
    replace sources eval scope locals flags ancestors key =
      let set := collect {} modifier
      (baseValue sources eval scope locals flags ancestors set body).bind fun base =>
        match base with
        | none => .ok none
        | some base => (postprocess (fun mode => eval scope locals mode ancestors) flags set base sources.width sources.characters).map some := by
  unfold replace
  rw [parsed]
  change (Except.ok _).bind _ = _
  simp only [Except.bind, Option.getD_some, List.foldl_cons, List.foldl_nil]
  cases baseValue sources eval scope locals flags ancestors (collect {} modifier) body with
  | error reason => rfl
  | ok v =>
    cases v with
    | none => rfl
    | some v => cases postprocess (fun mode => eval scope locals mode ancestors) flags (collect {} modifier) v sources.width sources.characters <;> rfl

def Comparison.operator : Ordering → Bytes → Bool
  | order, [61, 61] => order == .eq
  | order, [33, 61] => order != .eq
  | order, [60] => order == .lt
  | order, [62] => order == .gt
  | order, [60, 61] => order != .gt
  | order, [62, 61] => order != .lt
  | _, _ => false

theorem byteCompare_lt (left right : Bytes) :
    byteCompare left right = .lt ↔ List.Lex (· < ·) left right := by
  induction left generalizing right with
  | nil => cases right <;> simp [byteCompare]
  | cons a left ih =>
    cases right with
    | nil => simp [byteCompare]
    | cons b right =>
      rw [byteCompare, List.cons_lex_cons_iff]
      by_cases lt : a < b
      · simp [lt]
      · by_cases gt : b < a
        · have ne : ¬a = b := by intro eq; subst b; simpa using gt
          simp [lt, gt, ne]
        · have eq : a = b := by
            apply UInt8.toNat_inj.mp
            rw [UInt8.lt_iff_toNat_lt] at lt gt
            omega
          simp [lt, gt, eq, ih]

theorem byteCompare_eq (left right : Bytes) :
    byteCompare left right = .eq ↔ left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp [byteCompare]
  | cons a left ih =>
    cases right with
    | nil => simp [byteCompare]
    | cons b right =>
      rw [byteCompare]
      by_cases lt : a < b
      · have ne : ¬a = b := by intro eq; subst b; simpa using lt
        simp [lt, ne]
      · by_cases gt : b < a
        · have ne : ¬a = b := by intro eq; subst b; simpa using gt
          simp [lt, gt, ne]
        · have eq : a = b := by
            apply UInt8.toNat_inj.mp
            rw [UInt8.lt_iff_toNat_lt] at lt gt
            omega
          simp [lt, gt, eq, ih]

theorem expand_comparison (sources : Given σ) (scope : σ) (flags : Flags)
    (op body left right : Bytes)
    (known : op ∈ ([[61, 61], [33, 61], [60], [62], [60, 61], [62, 61]] : List Bytes))
    (frame : Framed (op ++ 58 :: body))
    (time : (flags.time && (braces (op ++ 58 :: body)).contains 37) = false)
    (parts : choose body = some (left, right)) :
    expand sources scope flags (braces (op ++ 58 :: body)) =
      resumeScratch sources scope flags (braces (op ++ 58 :: body)) ((do
      let lhs ← expandAt sources 99 scope [] flags [] left
      let rhs ← expandAt sources 99 scope [] flags [] right
      return boolean (Comparison.operator (byteCompare lhs rhs) op))) := by
  have bare : op ∈ bareModifiers := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at known
    rcases known with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  apply expand_of_core_result
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time,
    replace_single _ _ _ _ _ _ _ _ _ (parse_bare _ _ _ bare)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at known
  cases hl : expandAt sources 99 scope [] flags [] left <;>
    cases hr : expandAt sources 99 scope [] flags [] right <;>
    (rcases known with rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [baseValue, ordinaryBase, collect, Settings.has, parts, compareValues,
      Comparison.operator, hl, hr, bind, Except.bind, pure, Except.pure, Except.map,
      postprocess, rescanFlags, trim, pad]

theorem expand_negation (sources : Given σ) (scope : σ) (flags : Flags) (body : Bytes)
    (frame : Framed (33 :: 58 :: body))
    (time : (flags.time && (braces (33 :: 58 :: body)).contains 37) = false) :
    expand sources scope flags (braces (33 :: 58 :: body)) =
      resumeScratch sources scope flags (braces (33 :: 58 :: body)) ((expandAt sources 99 scope [] flags [] body).map (fun value => boolean (!truth value))) := by
  have parsed : parseModifiers (expandAt sources 99 scope [] flags []) (33 :: 58 :: body) =
      .ok (some ([⟨[33], []⟩], body)) := parse_bare _ [33] body (by decide)
  apply expand_of_core_result
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time,
    replace_single _ _ _ _ _ _ _ _ _ parsed]
  cases h : expandAt sources 99 scope [] flags [] body <;>
    simp [baseValue, ordinaryBase, collect, Settings.has, Settings.withSwitch, h,
      bind, Except.bind, pure, Except.pure, Except.map, postprocess, rescanFlags, trim, pad]

def booleanSequence (eval : Bytes → Result) (conjunction : Bool) : List Bytes → Except Reason Bool
  | [] => .ok conjunction
  | item :: rest => do
    let value ← eval item
    if truth value then
      if conjunction then booleanSequence eval conjunction rest else .ok true
    else
      if conjunction then .ok false else booleanSequence eval conjunction rest

theorem booleanFold_sequence (eval : Bytes → Result) (conjunction : Bool) (parts : List Bytes) :
    booleanFold eval conjunction parts = (booleanSequence eval conjunction parts).map boolean := by
  induction parts with
  | nil => rfl
  | cons item rest ih =>
    cases h : eval item with
    | error reason => simp [booleanFold, booleanSequence, h, bind, Except.bind, Except.map]
    | ok text => cases ht : truth text <;> cases conjunction <;>
        simp [booleanFold, booleanSequence, h, ht, bind, Except.bind, pure, Except.pure, Except.map, ih]

def booleanToken (conjunction : Bool) : Bytes := if conjunction then [38, 38] else [124, 124]

theorem expand_boolean (sources : Given σ) (scope : σ) (flags : Flags) (conjunction : Bool)
    (body : Bytes) (frame : Framed (booleanToken conjunction ++ 58 :: body))
    (time : (flags.time && (braces (booleanToken conjunction ++ 58 :: body)).contains 37) = false) :
    expand sources scope flags (braces (booleanToken conjunction ++ 58 :: body)) =
      resumeScratch sources scope flags (braces (booleanToken conjunction ++ 58 :: body)) ((booleanSequence (expandAt sources 99 scope [] flags []) conjunction (splitVisible body)).map boolean) := by
  apply expand_of_core_result
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time,
    replace_single _ _ _ _ _ _ _ _ _ (parse_bare _ _ _ (by cases conjunction <;> decide))]
  rw [← booleanFold_sequence]
  cases h : booleanFold (expandAt sources 99 scope [] flags []) conjunction (splitVisible body) <;>
    cases conjunction <;> simp [booleanToken, baseValue, ordinaryBase, collect, Settings.has, h,
      bind, Except.bind, pure, Except.pure, Except.map, postprocess, rescanFlags, trim, pad]

def lookupTransform (op : UInt8) (value : Bytes) : Bytes :=
  if op == 98 then basename value else if op == 100 then dirname value else quoteShell value

theorem expand_lookup_transform (sources : Given σ) (scope : σ) (flags : Flags)
    (op : UInt8) (name value : Bytes) (known : op = 98 ∨ op = 100 ∨ op = 113)
    (plain : plainName name = true) (frame : Framed (op :: 58 :: name))
    (time : (flags.time && (braces (op :: 58 :: name)).contains 37) = false)
    (found : sources.lookup scope .ordinary [] name = .text value) :
    expand sources scope flags (braces (op :: 58 :: name)) =
      .ok (lookupTransform op (cString value)) := by
  have hq : name.head? ≠ some 63 := by simp_all [plainName, Bool.and_eq_true]
  have ht : containsTemplate name = false := by simp_all [plainName, Bool.and_eq_true]
  have bare : [op] ∈ bareModifiers := by rcases known with rfl | rfl | rfl <;> decide
  apply expand_of_core_ok
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time]
  change (replace sources (expandAt sources 99) scope [] flags [] ([op] ++ 58 :: name)).map
    (·.getD []) = _
  rw [replace_single _ _ _ _ _ _ _ _ _ (parse_bare _ _ _ bare)]
  rcases known with rfl | rfl | rfl <;>
    simp [baseValue, ordinaryBase, collect, Settings.has, Settings.withSwitch, collectQuote, hq, ht,
      lookupValue, found, valueText, lookupTransform, bind, Except.bind, pure, Except.pure,
      Except.map, postprocess, rescanFlags, trim, pad]

def rescanMode (withTime : Bool) (flags : Flags) : Flags :=
  if withTime then { flags with time := true } else flags

def rescanToken (withTime : Bool) : UInt8 := if withTime then 84 else 69

theorem expand_rescan (sources : Given σ) (scope : σ) (flags : Flags)
    (withTime : Bool) (name value : Bytes) (plain : plainName name = true)
    (frame : Framed (rescanToken withTime :: 58 :: name))
    (time : (flags.time && (braces (rescanToken withTime :: 58 :: name)).contains 37) = false)
    (found : sources.lookup scope .ordinary [] name = .text value) :
    expand sources scope flags (braces (rescanToken withTime :: 58 :: name)) =
      resumeScratch sources scope flags (braces (rescanToken withTime :: 58 :: name)) (expandAt sources 99 scope [] (rescanMode withTime flags) [] (cString value)) := by
  have hq : name.head? ≠ some 63 := by simp_all [plainName, Bool.and_eq_true]
  have ht : containsTemplate name = false := by simp_all [plainName, Bool.and_eq_true]
  have bare : [rescanToken withTime] ∈ bareModifiers := by cases withTime <;> decide
  apply expand_of_core_result
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time]
  change (replace sources (expandAt sources 99) scope [] flags [] ([rescanToken withTime] ++ 58 :: name)).map
    (·.getD []) = _
  rw [replace_single _ _ _ _ _ _ _ _ _ (parse_bare _ _ _ bare)]
  cases h : expandAt sources 99 scope [] (rescanMode withTime flags) [] (cString value) <;>
    cases withTime <;> simp [rescanToken, rescanMode] at h ⊢ <;>
    simp [baseValue, ordinaryBase, collect, Settings.has, Settings.withSwitch, hq, ht,
      lookupValue, found, valueText, bind, Except.bind, pure, Except.pure, Except.map,
      postprocess, rescanFlags, trim, pad, h]

theorem time_pass_outside (sources : Given σ) (scope : σ) (locals : Locals) (flags : Flags)
    (parents : List LoopKind) (depth : Nat) (value : Bytes)
    (percent : (cString value).contains 37 = true) (unknownZone : sources.zone = none)
    (clock : needsTime (cString (cString value)) = true) :
    expandAt sources (depth + 1) scope locals { flags with time := true } parents value =
      .error .strftime := by
  have member : (37 : UInt8) ∈ cString value := by simpa using percent
  simp [expandAt, timePass, timePassWithoutClock, member, unknownZone, clock, Bind.bind, Except.bind] <;> rfl

theorem arithmetic_integer (eval : Bytes → Result) (op body left right a b : Bytes)
    (kind : ArithmeticOp) (x y : Binary64)
    (operator : arithmeticOp op = some kind)
    (parts : choose body = some (left, right))
    (lhs : eval left = .ok a) (rhs : eval right = .ok b)
    (parsedA : Binary64.parse a = some x) (parsedB : Binary64.parse b = some y) :
    arithmetic eval ⟨[101], [op]⟩ body = .ok
      ((binaryArithmetic kind x.integral y.integral).integral.print 0) := by
  unfold arithmetic
  rw [show ([op] : List Bytes).headD [] = op from rfl, operator]
  simp [parts, lhs, rhs, parsedA, parsedB, bind, Except.bind, pure, Except.pure, expressionValue]

theorem expand_integer (sources : Given σ) (scope : σ) (flags : Flags)
    (key op body left right a b : Bytes) (kind : ArithmeticOp) (x y : Binary64)
    (frame : Framed key) (time : (flags.time && (braces key).contains 37) = false)
    (parsed : parseModifiers (expandAt sources 99 scope [] flags []) key =
      .ok (some ([⟨[101], [op]⟩], body)))
    (plain : body.head? ≠ some 63) (operator : arithmeticOp op = some kind)
    (parts : choose body = some (left, right))
    (lhs : expandAt sources 99 scope [] flags [] left = .ok a)
    (rhs : expandAt sources 99 scope [] flags [] right = .ok b)
    (parsedA : Binary64.parse a = some x) (parsedB : Binary64.parse b = some y) :
    expand sources scope flags (braces key) = .ok
      ((binaryArithmetic kind x.integral y.integral).integral.print 0) := by
  apply expand_of_core_ok
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time,
    replace_single _ _ _ _ _ _ _ _ _ parsed]
  have rhsEq := arithmetic_integer (expandAt sources 99 scope [] flags []) op body left right a b
    kind x y operator parts lhs rhs parsedA parsedB
  simp [baseValue, ordinaryBase, collect, Settings.has, plain, rhsEq,
    bind, Except.bind, pure, Except.pure, Except.map, postprocess, rescanFlags, trim, pad]

theorem expand_colour (sources : Given σ) (scope : σ) (flags : Flags) (body : Bytes)
    (frame : Framed (99 :: 58 :: body))
    (time : (flags.time && (braces (99 :: 58 :: body)).contains 37) = false) :
    expand sources scope flags (braces (99 :: 58 :: body)) =
      resumeScratch sources scope flags (braces (99 :: 58 :: body)) ((expandAt sources 99 scope [] flags [] body).map (fun text =>
        ((Tmuxspec.Options.colourFromString Tmuxspec.Options.colourNames text).map forceRgb).getD [])) := by
  have parsed : parseModifiers (expandAt sources 99 scope [] flags []) (99 :: 58 :: body) =
      .ok (some ([⟨[99], []⟩], body)) := parse_bare _ [99] body (by decide)
  apply expand_of_core_result
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ frame time,
    replace_single _ _ _ _ _ _ _ _ _ parsed]
  cases h : expandAt sources 99 scope [] flags [] body <;>
    simp [baseValue, collect, Settings.has, Settings.withFlags, h,
      bind, Except.bind, pure, Except.pure, Except.map, postprocess, rescanFlags, trim, pad]

example : fixed "#{e|/|:-7.5,2}" = .ok (bytes "-3") := by decide +kernel
example : fixed "#{e|/|:3,0}" = .ok (bytes "-9223372036854775808") := by decide +kernel
example : fixed "#{=1:sty}" = .ok (bytes "#[fg=red]A") := by decide +kernel
example : fixed "#{p5:sty}" = .ok (bytes "#[fg=red]AB#[default]C") := by decide +kernel
example : fixed "#{=|1|...|:word}" = .ok (bytes "A...") := by decide +kernel

end Tmuxspec.Format
