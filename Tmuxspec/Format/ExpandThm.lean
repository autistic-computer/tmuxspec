import Tmuxspec.Format.Derived

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

variable {σ : Type}

theorem expandAt_admitted (sources : Given σ) (scope : σ) (locals : Locals) (flags : Flags)
    (ancestors : List LoopKind) (depth : Nat) (input : Bytes)
    (noPrepass : (flags.time && (cString input).contains 37) = false) :
    expandAt sources (depth + 1) scope locals flags ancestors input =
      scan (replace sources (expandAt sources depth) scope locals flags ancestors) flags (cString input) := by
  have original : timePass sources flags (cString input) = .ok (cString input) := by
    unfold timePass
    rw [← Bool.not_and, noPrepass]
    rfl
  simp [expandAt, original, Bind.bind, Except.bind]

theorem scan_plain (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags)
    (input : Bytes) (bound : Option Nat) (plain : input.contains 35 = false) :
    scan replacer flags input bound = .ok input := by
  induction input with
  | nil => rw [scan.eq_def]
  | cons first tail ih =>
    have parts : 35 ≠ first ∧ tail.contains 35 = false := by
      simpa [List.contains_cons] using plain
    rw [scan.eq_def]
    simp [scanStep, Ne.symm parts.1, ih parts.2, Except.map]

theorem expand_plain (sources : Given σ) (scope : σ) (flags : Flags) (input : Bytes)
    (plain : (cString input).contains 35 = false)
    (noPrepass : (flags.time && (cString input).contains 37) = false) :
    expand sources scope flags input = .ok (cString input) := by
  apply expand_of_core_ok
  rw [expandWithoutScratch, depthLimit, expandAt_admitted _ _ _ _ _ _ _ noPrepass]
  exact scan_plain _ _ _ _ plain

theorem cString_nonzero (input : Bytes) (valid : 0 ∉ input) : cString input = input := by
  induction input with
  | nil => rfl
  | cons first tail ih =>
    simp only [List.mem_cons, not_or] at valid
    have h : (first != 0) = true := by simpa using Ne.symm valid.1
    change List.takeWhile (· != 0) (first :: tail) = _
    rw [List.takeWhile_cons, ite_eq_left h]
    exact congrArg (first :: ·) (ih valid.2)

theorem scan_hash_hash (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags)
    (count : Nat) (bound : Option Nat) :
    scan replacer flags (List.replicate count 35) bound = .ok (List.replicate (count / 2) 35) := by
  cases count with
  | zero => rw [scan.eq_def]; rfl
  | succ count =>
    cases count with
    | zero => rw [scan.eq_def]; rfl
    | succ count =>
      rw [List.replicate_succ, scan.eq_def]
      simp [scanStep, List.replicate_succ, hashStep, hashes, List.length_replicate]

theorem expand_hash_hash (sources : Given σ) (scope : σ) (flags : Flags) (count : Nat) :
    expand sources scope flags (List.replicate count 35) = .ok (List.replicate (count / 2) 35) := by
  have hc : cString (List.replicate count 35) = List.replicate count 35 := by
    apply cString_nonzero
    simp
  apply expand_of_core_ok
  rw [expandWithoutScratch, depthLimit, expandAt_admitted _ _ _ _ _ _ _ (by simp [hc]), hc]
  apply scan_hash_hash

theorem scan_hash_style (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags)
    (count : Nat) (rest : Bytes) (bound : Option Nat) :
    scan replacer flags (List.replicate (count + 1) 35 ++ 91 :: rest) bound =
      (scan replacer flags rest
        ((seek [93] 0 (List.replicate (count + 1) 35 ++ 91 :: rest)).map
          ((List.replicate (count + 1) (35 : UInt8) ++ 91 :: rest).length - ·))).map
        (((List.replicate (count + 1) 35) ++ [91]) ++ ·) := by
  have drop : ∀ n, (List.replicate n (35 : UInt8) ++ 91 :: rest).drop (n + 1) = rest := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, Nat.add_assoc] using ih
  rw [List.replicate_succ, List.cons_append, scan.eq_def]
  cases count with
  | zero => simp [scanStep, hashStep, hashes, Except.map]
  | succ count =>
    simp [scanStep, List.replicate_succ, hashStep, hashes, List.takeWhile,
      Except.map, drop]

def unmodified (key : Bytes) : Bool :=
  match key with
  | [] => true
  | first :: tail =>
    match modifierPass first tail with
    | .invalid => true
    | .done _ | .step _ _ => false

def plainName (key : Bytes) : Bool :=
  unmodified key && key.head? != some 63 && !containsTemplate key

theorem parse_unmodified (eval : Bytes → Result) (key : Bytes) (plain : unmodified key = true) :
    parseModifiers eval key = .ok none := by
  cases key with
  | nil => rw [parseModifiers.eq_def]
  | cons first tail =>
    rw [parseModifiers.eq_def]
    cases step : modifierPass first tail <;> simp_all [unmodified]

def renderedValue (value : Value) : Result :=
  match value with
  | .outside reason => .error reason
  | _ => .ok (valueText value)

theorem lookup_unmodified (sources : Given σ) (scope : σ) (locals : Locals) (key : Bytes) :
    (lookupValue sources scope locals {} key).map (·.getD []) =
      renderedValue (sources.lookup scope .ordinary locals key) := by
  cases h : sources.lookup scope .ordinary locals key with
  | missing => simp [lookupValue, Settings.has, h, renderedValue, valueText, Except.map]
  | text value => simp [lookupValue, Settings.has, h, renderedValue, valueText, Except.map]
  | time seconds =>
    by_cases hz : seconds = 0 <;>
      simp [lookupValue, Settings.has, h, hz, renderedValue, valueText, Except.map]
  | outside reason => simp [lookupValue, Settings.has, h, renderedValue, Except.map]

theorem postprocess_unmodified (eval : Flags → Bytes → Result) (flags : Flags) (value : Bytes) (widths : Widths)
    (characters : Tmuxspec.Find.CharacterTable) :
    postprocess eval flags {} value widths characters = .ok value := by
  simp [postprocess, rescanFlags, Settings.has, trim, pad, bind, Except.bind, pure, Except.pure]

theorem replace_lookup (sources : Given σ) (eval : Evaluate σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (key : Bytes) (plain : plainName key = true) :
    replace sources eval scope locals flags ancestors key =
      (renderedValue (sources.lookup scope .ordinary locals key)).map some := by
  have hu : unmodified key = true := by simp_all [plainName, Bool.and_eq_true]
  have hq : key.head? ≠ some 63 := by simp_all [plainName, Bool.and_eq_true]
  have ht : containsTemplate key = false := by simp_all [plainName, Bool.and_eq_true]
  unfold replace
  rw [parse_unmodified _ _ hu]
  simp only [bind, Except.bind, Option.getD_none, List.foldl_nil]
  have h := lookup_unmodified sources scope locals key
  cases lookup : lookupValue sources scope locals {} key with
  | error reason =>
    simp [lookup, Except.map] at h
    rw [← h]
    simp [baseValue, ordinaryBase, Settings.has, hq, ht, lookup, bind, Except.bind, Except.map]
  | ok value =>
    simp [lookup, Except.map] at h
    rw [← h]
    simp [baseValue, ordinaryBase, Settings.has, hq, ht, lookup, bind, Except.bind, pure,
      Except.pure, postprocess_unmodified, Except.map]

def braces (body : Bytes) : Bytes := [35, 123] ++ body ++ [125]

def Framed (body : Bytes) : Prop :=
  cString (braces body) = braces body ∧ seek [125] 0 (braces body) = some (body.length + 2)

theorem scan_framed (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags)
    (body value : Bytes) (framed : Framed body) (replaced : replacer body = .ok (some value)) :
    scan replacer flags (braces body) = .ok value := by
  have closer := framed.2
  rw [braces] at closer ⊢
  rw [scan.eq_def]
  simp only [List.cons_append, List.nil_append] at closer ⊢
  have dropRest : (123 :: (body ++ [125])).drop (body.length + 2) = [] := by simp
  simp [scanStep, hashStep, closer, replaced, dropRest, Except.map, scan.eq_def]

theorem expand_lookup_core (sources : Given σ) (scope : σ) (flags : Flags) (name : Bytes)
    (plain : plainName name = true) (framed : Framed name)
    (noPrepass : (flags.time && (braces name).contains 37) = false) :
    expandWithoutScratch sources scope flags (braces name) =
      renderedValue (sources.lookup scope .ordinary [] name) := by
  rw [expandWithoutScratch, depthLimit, expandAt_admitted _ _ _ _ _ _ _ (by rw [framed.1]; exact noPrepass), framed.1]
  have replaced := replace_lookup sources (expandAt sources 99) scope [] flags [] name plain
  cases result : renderedValue (sources.lookup scope .ordinary [] name) with
  | ok value => exact scan_framed _ _ _ _ framed (by simpa [result, Except.map] using replaced)
  | error reason =>
    have closer := framed.2
    rw [braces] at closer ⊢
    rw [scan.eq_def]
    simp only [List.cons_append, List.nil_append] at closer ⊢
    simp [scanStep, hashStep, closer, replaced, result, Except.map]

theorem parseScratch_unmodified (eval : Bytes → Expansion σ Bytes) (key : Bytes)
    (plain : unmodified key = true) :
    parseScratch eval key = pure none := by
  cases key with
  | nil => rw [parseScratch.eq_def]
  | cons first tail =>
    rw [parseScratch.eq_def]
    cases step : modifierPass first tail <;> simp_all [unmodified]

theorem replaceScratch_lookup (sources : Given σ) (eval : StatefulEvaluate σ) (scope : σ)
    (locals : Locals) (flags : Flags) (ancestors : List LoopKind) (key : Bytes)
    (plain : plainName key = true) :
    replaceScratch sources eval scope locals flags ancestors key =
      liftResult ((renderedValue (sources.lookup scope .ordinary locals key)).map some) := by
  have hu : unmodified key = true := by simp_all [plainName, Bool.and_eq_true]
  have hq : key.head? ≠ some 63 := by simp_all [plainName, Bool.and_eq_true]
  have ht : containsTemplate key = false := by simp_all [plainName, Bool.and_eq_true]
  funext scratch
  unfold replaceScratch
  rw [parseScratch_unmodified _ _ hu]
  have seen := lookup_unmodified sources scope locals key
  cases look : lookupValue sources scope locals {} key <;>
    simp [look, Except.map] at seen <;>
    rw [← seen] <;>
    simp [baseScratch, ordinaryScratch, Settings.has, hq, ht, look, liftResult,
      rescanFlags, postprocess, trim, pad, Bind.bind, Pure.pure, StateT.bind, StateT.pure,
      StateT.run, Except.bind, Except.pure, Except.map]

theorem expand_lookup (sources : Given σ) (scope : σ) (flags : Flags) (name : Bytes)
    (plain : plainName name = true) (framed : Framed name)
    (noPrepass : (flags.time && (braces name).contains 37) = false) :
    expand sources scope flags (braces name) =
      renderedValue (sources.lookup scope .ordinary [] name) := by
  rw [expand_of_core_result (expand_lookup_core sources scope flags name plain framed noPrepass)]
  cases rendered : renderedValue (sources.lookup scope .ordinary [] name) with
  | ok value => rfl
  | error reason =>
    cases reason <;> try rfl
    by_cases enabled : sources.sortScratchEnabled = true
    case neg => simp [resumeScratch, enabled]
    have original : timePass sources flags (cString (braces name)) = .ok (braces name) := by
      rw [framed.1]
      unfold timePass
      rw [← Bool.not_and, noPrepass]
      rfl
    rw [resumeScratch, depthLimit]
    simp only [enabled, ↓reduceIte]
    rw [expandScratchAt]
    simp only [original]
    change (scanScratch (replaceScratch sources (expandScratchAt sources 99) scope [] flags []) flags
      (braces name)).run' [] = _
    have closer := framed.2
    rw [braces] at closer ⊢
    rw [scanScratch.eq_def]
    simp only [List.cons_append, List.nil_append] at closer ⊢
    simp [scanStep, hashStep, closer, replaceScratch_lookup _ _ _ _ _ _ _ plain, rendered,
      Bind.bind, StateT.bind, Except.bind, liftResult, Functor.map, Except.map, StateT.run']

theorem parse_literal (eval : Bytes → Result) (body : Bytes) :
    parseModifiers eval (108 :: 58 :: body) = .ok (some ([⟨[108], []⟩], body)) := by
  have name : (108 : UInt8) ∈ bytes "labdnwETSWPOVL!<>A" := by decide +kernel
  have delimiter : modifierEnd 58 = true := by decide +kernel
  have lit : modifierPass 108 (58 :: body) = .step ⟨[108], []⟩ 0 := by
    simp [modifierPass, modifierPrefix, modifierStep, name, delimiter]
  have done : parseModifiers eval (58 :: body) = .ok (some ([], body)) := by
    rw [parseModifiers.eq_def]
    rfl
  rw [parseModifiers.eq_def]
  simp [lit, done, bind, Except.bind, pure, Except.pure]

theorem replace_literal (sources : Given σ) (eval : Evaluate σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (body : Bytes) :
    replace sources eval scope locals flags ancestors (108 :: 58 :: body) =
      .ok (some (unescape 0 body)) := by
  unfold replace
  rw [parse_literal]
  change (do let value ← postprocess (fun mode => eval scope locals mode ancestors) flags (collect {} ⟨[108], []⟩) (unescape 0 body) sources.width sources.characters
             pure (some value)) = _
  simp [postprocess, rescanFlags, collect, Settings.has, Settings.withSwitch, trim, pad,
    bind, Except.bind, pure, Except.pure]

theorem expand_literalAt (sources : Given σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (depth : Nat) (body : Bytes)
    (framed : Framed (108 :: 58 :: body))
    (noPrepass : (flags.time && (braces (108 :: 58 :: body)).contains 37) = false) :
    expandAt sources (depth + 1) scope locals flags ancestors (braces (108 :: 58 :: body)) =
      .ok (unescape 0 body) := by
  rw [expandAt_admitted _ _ _ _ _ _ _ (by rw [framed.1]; exact noPrepass), framed.1]
  exact scan_framed _ _ _ _ framed (replace_literal _ _ _ _ _ _ _)

theorem expand_literal (sources : Given σ) (scope : σ) (flags : Flags) (body : Bytes)
    (framed : Framed (108 :: 58 :: body))
    (noPrepass : (flags.time && (braces (108 :: 58 :: body)).contains 37) = false) :
    expand sources scope flags (braces (108 :: 58 :: body)) = .ok (unescape 0 body) :=
  expand_of_core_ok (expand_literalAt sources scope [] flags [] 99 body framed noPrepass)

end Tmuxspec.Format
