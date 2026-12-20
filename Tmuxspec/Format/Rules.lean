import Tmuxspec.Format.ExpandThm

namespace Tmuxspec.Format

open Tmuxspec.Parse (bytes)

variable {σ : Type}

theorem scan_framed_result (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags)
    (key : Bytes) (frame : Framed key) :
    scan replacer flags (braces key) = (replacer key).map (·.getD []) := by
  have closer := frame.2
  rw [braces] at closer ⊢
  rw [scan.eq_def]
  simp only [List.cons_append, List.nil_append] at closer ⊢
  have suffix : (123 :: (key ++ [125])).drop (key.length + 2) = [] := by simp
  simp only [scanStep, hashStep, beq_self_eq_true, ite_true, closer, Nat.add_sub_cancel, Nat.sub_self,
    List.take_append, List.take_length, List.take_zero, List.append_nil, suffix]
  cases h : replacer key with
  | error reason => simp [h, Except.map]
  | ok value => cases value <;> simp [h, Except.map, scan.eq_def]

theorem expandAt_framed (sources : Given σ) (scope : σ) (locals : Locals) (flags : Flags)
    (ancestors : List LoopKind) (depth : Nat) (key : Bytes) (frame : Framed key)
    (time : (flags.time && (braces key).contains 37) = false) :
    expandAt sources (depth + 1) scope locals flags ancestors (braces key) =
      (replace sources (expandAt sources depth) scope locals flags ancestors key).map (·.getD []) := by
  rw [expandAt_admitted _ _ _ _ _ _ _ (by rw [frame.1]; exact time), frame.1]
  exact scan_framed_result _ _ _ frame

theorem expandScratchAt_admitted (sources : Given σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (depth : Nat) (input : Bytes)
    (noPrepass : (flags.time && (cString input).contains 37) = false) :
    expandScratchAt sources (depth + 1) scope locals flags ancestors input =
      scanScratch (replaceScratch sources (expandScratchAt sources depth) scope locals flags ancestors)
        flags (cString input) := by
  have original : timePass sources flags (cString input) = .ok (cString input) := by
    unfold timePass
    rw [← Bool.not_and, noPrepass]
    rfl
  rw [expandScratchAt]
  simp only [original] <;> rfl

theorem scanScratch_framed (replacer : Bytes → Expansion σ (Option Bytes)) (flags : Flags)
    (body : Bytes) (framed : Framed body) :
    scanScratch replacer flags (braces body) = (replacer body).map (·.getD []) := by
  have closer := framed.2
  rw [braces] at closer ⊢
  rw [scanScratch.eq_def]
  simp only [List.cons_append, List.nil_append] at closer ⊢
  have dropRest : (123 :: (body ++ [125])).drop (body.length + 2) = [] := by simp
  funext scratch
  cases answer : replacer body scratch with
  | error reason =>
    simp [scanStep, hashStep, closer, dropRest, liftResult, Bind.bind, StateT.bind, Except.bind,
      Except.map, Functor.map, StateT.map, answer]
  | ok result =>
    obtain ⟨value, next⟩ := result
    cases value <;> simp [scanStep, hashStep, closer, dropRest, liftResult, Bind.bind, StateT.bind,
      Except.bind, Except.map, Pure.pure, StateT.pure, Except.pure, Functor.map, StateT.map,
      scanScratch.eq_def _ _ [], answer]

theorem truth_iff (value : Bytes) : truth value = true ↔ value ≠ [] ∧ value ≠ [48] := by
  cases value <;> simp [truth]

def selectBranch (lookup : Bytes → Except Reason (Option Bytes)) (eval : Bytes → Result) :
    List Bytes → Except Reason (Option Bytes)
  | [] => .ok none
  | [fallback] => .ok (some fallback)
  | condition :: branch :: rest => do
    let found ← lookup condition
    let accepted ← match found with
      | some text => .ok (truth text)
      | none => (eval condition).map fun text => text != condition && truth text
    if accepted then return some branch
    selectBranch lookup eval rest

theorem conditional_select (lookup : Bytes → Except Reason (Option Bytes)) (eval : Bytes → Result) :
    (parts : List Bytes) → conditional lookup eval parts =
      (selectBranch lookup eval parts).bind (fun branch => (branch.map eval).getD (.ok []))
  | [] => rfl
  | [_] => rfl
  | condition :: branch :: rest => by
    rw [conditional, selectBranch]
    cases h : lookup condition with
    | error reason => rfl
    | ok value =>
      cases value with
      | some text => cases ht : truth text <;>
          simp [h, ht, Except.bind, bind, pure, Except.pure, conditional_select lookup eval rest]
      | none =>
        cases he : eval condition with
        | error reason => rfl
        | ok text =>
          by_cases same : text = condition
          · simp [h, he, same, truth, Except.map, Except.bind, bind, pure, Except.pure,
              conditional_select lookup eval rest]
          · cases ht : truth text <;>
              simp [h, he, same, ht, Except.map, Except.bind, bind, pure, Except.pure,
                conditional_select lookup eval rest]

theorem replace_conditional (sources : Given σ) (eval : Evaluate σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (body : Bytes) :
    replace sources eval scope locals flags ancestors (63 :: body) =
      (conditional (lookupValue sources scope locals {}) (eval scope locals flags ancestors)
        (splitVisible body)).map some := by
  have parsed : parseModifiers (eval scope locals flags ancestors) (63 :: body) = .ok none := by
    rw [parseModifiers.eq_def]
    rfl
  unfold replace
  rw [parsed]
  simp only [bind, Except.bind, Option.getD_none, List.foldl_nil]
  cases h : conditional (lookupValue sources scope locals {}) (eval scope locals flags ancestors)
      (splitVisible body) <;>
    simp [baseValue, ordinaryBase, Settings.has, h, bind, Except.bind, Except.map, pure,
      Except.pure, postprocess_unmodified]

theorem expand_conditional (sources : Given σ) (scope : σ) (flags : Flags)
    (body : Bytes) (framed : Framed (63 :: body))
    (time : (flags.time && (braces (63 :: body)).contains 37) = false) :
    expand sources scope flags (braces (63 :: body)) =
      resumeScratch sources scope flags (braces (63 :: body)) (let eval := expandAt sources 99 scope [] flags []
        (selectBranch (lookupValue sources scope [] {}) eval (splitVisible body)).bind
          (fun branch => (branch.map eval).getD (.ok []))) := by
  apply expand_of_core_result
  rw [expandWithoutScratch, depthLimit, expandAt_framed _ _ _ _ _ _ _ framed time, replace_conditional]
  rw [← conditional_select]
  cases conditional (lookupValue sources scope [] {}) (expandAt sources 99 scope [] flags [])
    (splitVisible body) <;> rfl

theorem conditional_found (lookup : Bytes → Except Reason (Option Bytes)) (eval : Bytes → Result)
    (condition yes : Bytes) (rest : List Bytes) (value : Bytes)
    (found : lookup condition = .ok (some value)) :
    conditional lookup eval (condition :: yes :: rest) =
      if truth value then eval yes else conditional lookup eval rest := by
  simp [conditional, found, bind, Except.bind, pure, Except.pure]

theorem conditional_missing (lookup : Bytes → Except Reason (Option Bytes)) (eval : Bytes → Result)
    (condition yes : Bytes) (rest : List Bytes) (value : Bytes)
    (missing : lookup condition = .ok none) (expanded : eval condition = .ok value) :
    conditional lookup eval (condition :: yes :: rest) =
      if value != condition && truth value then eval yes else conditional lookup eval rest := by
  by_cases h : value = condition <;> simp [conditional, missing, expanded, h, truth, bind,
    Except.bind, pure, Except.pure]

theorem scan_even_hashes (replacer : Bytes → Except Reason (Option Bytes)) (flags : Flags)
    (count : Nat) (rest : Bytes) (bound : Option Nat)
    (nonHash : rest.head? ≠ some 35) (nonStyle : rest.head? ≠ some 91) :
    scan replacer flags (List.replicate (2 * count) 35 ++ rest) bound =
      (scan replacer flags rest bound).map (List.replicate count 35 ++ ·) := by
  cases count with
  | zero => simp only [Nat.mul_zero, List.replicate_zero, List.nil_append]
            cases scan replacer flags rest bound <;> rfl
  | succ count =>
    have take : (List.replicate (2 * count) 35 ++ rest).takeWhile (· == 35) =
        List.replicate (2 * count) 35 := by
      generalize 2 * count = n
      induction n with
      | zero => cases rest <;> simp_all
      | succ n ih => simp [List.replicate_succ, ih]
    have drop : (List.replicate (2 * count) (35 : UInt8) ++ rest).drop (2 * count) = rest := by simp
    have size : 2 * (count + 1) = (2 * count + 1) + 1 := by omega
    rw [size, List.replicate_succ, List.replicate_succ]
    rw [List.cons_append, List.cons_append, scan.eq_def]
    have even : (2 * count + 1 + 1) / 2 = count + 1 := by omega
    have shift : (2 * count + 1 + 1) % 2 = 0 := by omega
    cases rest with
    | nil =>
      simp [scanStep, hashStep, hashes, take, drop, even, scan.eq_def, Except.map]
    | cons b rest =>
      have hb : b ≠ 91 := by simpa using nonStyle
      have countDrop :
          (35 :: (List.replicate (2 * count) (35 : UInt8) ++ b :: rest)).drop
            (2 * count + 1 + 1 - 1) = b :: rest := by simpa using drop
      simp [scanStep, hashStep, hashes, take, countDrop, hb, even, shift, drop]

theorem expand_hash_hash_prefix_core (sources : Given σ) (scope : σ) (flags : Flags) (rest : Bytes)
    (nonHash : (cString rest).head? ≠ some 35) (nonStyle : (cString rest).head? ≠ some 91)
    (noPrepass : (flags.time && (cString rest).contains 37) = false) :
    expandWithoutScratch sources scope flags (35 :: 35 :: rest) = (expandWithoutScratch sources scope flags rest).map (35 :: ·) := by
  have c : cString (35 :: 35 :: rest) = 35 :: 35 :: cString rest := by
    simp [cString]
  have prefixTime : (flags.time && (cString (35 :: 35 :: rest)).contains 37) = false := by
    simpa [c] using noPrepass
  rw [expandWithoutScratch, expandWithoutScratch, depthLimit, expandAt_admitted _ _ _ _ _ _ _ prefixTime,
    expandAt_admitted _ _ _ _ _ _ _ noPrepass, c]
  exact scan_even_hashes _ _ 1 _ _ nonHash nonStyle

theorem scanScratch_double_hash (replacer : Bytes → Expansion σ (Option Bytes))
    (flags : Flags) (rest : Bytes) (nonHash : rest.head? ≠ some 35)
    (nonStyle : rest.head? ≠ some 91) :
    scanScratch replacer flags (35 :: 35 :: rest) = (scanScratch replacer flags rest).map (35 :: ·) := by
  cases rest with
  | nil =>
    rw [scanScratch.eq_def _ _ [35, 35], scanScratch.eq_def _ _ []]
    rfl
  | cons ch rest =>
    have nh : ch ≠ 35 := by simpa using nonHash
    have ns : ch ≠ 91 := by simpa using nonStyle
    rw [scanScratch.eq_def _ _ (35 :: 35 :: ch :: rest)]
    have step : scanStep flags none 35 (35 :: ch :: rest) = .ok (.next [35] 1 none) := by
      simp [scanStep, hashStep, hashes, nh, ns, Ne.symm nh]
    simp only [step]
    funext scratch
    change (do
      let (next, state) ← scanScratch replacer flags (ch :: rest) none scratch
      pure (35 :: next, state)) = _
    cases response : scanScratch replacer flags (ch :: rest) none scratch <;>
      simp [response, Bind.bind, Except.bind, Functor.map, StateT.map, Except.map, Pure.pure, Except.pure]

theorem expand_hash_hash_prefix (sources : Given σ) (scope : σ) (flags : Flags) (rest : Bytes)
    (nonHash : (cString rest).head? ≠ some 35) (nonStyle : (cString rest).head? ≠ some 91)
    (noPrepass : (flags.time && (cString rest).contains 37) = false) :
    expand sources scope flags (35 :: 35 :: rest) = (expand sources scope flags rest).map (35 :: ·) := by
  rw [expand, expand, expandWithScratch, expandWithScratch,
    expand_hash_hash_prefix_core _ _ _ _ nonHash nonStyle noPrepass]
  cases normal : expandWithoutScratch sources scope flags rest with
  | ok output => rfl
  | error reason =>
    cases reason <;> try rfl
    by_cases enabled : sources.sortScratchEnabled = true
    case neg => simp [resumeScratch, enabled, Except.map]
    have c : cString (35 :: 35 :: rest) = 35 :: 35 :: cString rest := by simp [cString]
    have prefixTime : (flags.time && (cString (35 :: 35 :: rest)).contains 37) = false := by
      simpa [c] using noPrepass
    simp only [Except.map, resumeScratch, depthLimit, enabled, ↓reduceIte]
    rw [expandScratchAt_admitted _ _ _ _ _ _ _ prefixTime,
      expandScratchAt_admitted _ _ _ _ _ _ _ noPrepass, c,
      scanScratch_double_hash _ _ _ nonHash nonStyle]
    cases output : scanScratch
        (replaceScratch sources (expandScratchAt sources 99) scope [] flags []) flags (cString rest) none [] <;>
      simp [StateT.run', StateT.run, Functor.map, StateT.map, Except.map, output]

example :
    let source := { fixture with zone := some ⟨0, bytes "[x]"⟩ }
    let flags : Flags := { time := true }
    expand source .root flags (bytes "##%Z") ≠
      (expand source .root flags (bytes "%Z")).map (35 :: ·) := by decide +kernel

example : fixed "##[x]" = .ok (bytes "##[x]") ∧
    fixed "##[x]" ≠ (fixed "[x]").map (35 :: ·) := by decide +kernel
example : fixed "###S" = (fixed "#S").map (35 :: ·) := by decide +kernel

theorem style_ordinary_hash (flags : Flags) (bound : Nat) (letter : UInt8) (tail : Bytes)
    (ordinary : letter ≠ 40 ∧ letter ≠ 123 ∧ letter ≠ 91 ∧ letter ≠ 35 ∧
      letter ≠ 44 ∧ letter ≠ 125) (inside : bound ≤ tail.length) :
    hashStep flags (some bound) (letter :: tail) = .ok (.next [35, letter] 1 (some bound)) := by
  unfold hashStep
  split <;> simp_all
  simp only [if_neg (Nat.not_lt.mpr inside)]

def aliasTable : List (UInt8 × Bytes) :=
  [(68, bytes "pane_id"), (70, bytes "window_flags"), (72, bytes "host"),
   (73, bytes "window_index"), (80, bytes "pane_index"), (83, bytes "session_name"),
   (84, bytes "pane_title"), (87, bytes "window_name"), (104, bytes "host_short")]

theorem alias_spec_core (sources : Given σ) (scope : σ) (flags : Flags) :
    ∀ entry ∈ aliasTable, expandWithoutScratch sources scope flags [35, entry.1] =
      expandWithoutScratch sources scope flags (braces entry.2) := by
  intro entry mem
  simp only [aliasTable, List.mem_cons, List.not_mem_nil, or_false] at mem
  have proveAlias (letter : UInt8) (name : Bytes) (frame : Framed name)
      (aliasStep : scanStep flags none 35 [letter] = .ok (.key name 1 none))
      (shortTime : (cString [35, letter]).contains 37 = false)
      (longTime : (cString (braces name)).contains 37 = false)
      (nonzero : cString [35, letter] = [35, letter]) :
      expandWithoutScratch sources scope flags [35, letter] = expandWithoutScratch sources scope flags (braces name) := by
    have st : (flags.time && (cString [35, letter]).contains 37) = false := by
      rw [shortTime, Bool.and_false]
    have lt : (flags.time && (cString (braces name)).contains 37) = false := by
      rw [longTime, Bool.and_false]
    rw [expandWithoutScratch, expandWithoutScratch, depthLimit, expandAt_admitted _ _ _ _ _ _ _ st,
      expandAt_admitted _ _ _ _ _ _ _ lt, nonzero, frame.1, scan_framed_result _ _ _ frame,
      scan.eq_def]
    simp only [aliasStep]
    cases replace sources (expandAt sources 99) scope [] flags [] name with
    | error reason => rfl
    | ok value => cases value <;> simp [Except.map, scan.eq_def]
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    apply proveAlias <;> first | (constructor <;> decide +kernel) | rfl |
      (decide +kernel)

theorem scanScratch_alias (replacer : Bytes → Expansion σ (Option Bytes)) (flags : Flags)
    (letter : UInt8) (name : Bytes)
    (step : scanStep flags none 35 [letter] = .ok (.key name 1 none)) :
    scanScratch replacer flags [35, letter] = (replacer name).map (·.getD []) := by
  rw [scanScratch.eq_def]
  simp only [step]
  funext scratch
  cases answer : replacer name scratch with
  | error reason =>
    simp [liftResult, Bind.bind, StateT.bind, Except.bind, Functor.map, StateT.map, Except.map, answer]
  | ok result =>
    obtain ⟨value, next⟩ := result
    cases value <;> simp [liftResult, Bind.bind, StateT.bind, Except.bind, Functor.map,
      StateT.map, Except.map, Pure.pure, StateT.pure, Except.pure, scanScratch.eq_def _ _ [], answer]

theorem alias_spec (sources : Given σ) (scope : σ) (flags : Flags) :
    ∀ entry ∈ aliasTable, expand sources scope flags [35, entry.1] =
      expand sources scope flags (braces entry.2) := by
  intro entry mem
  rw [expand, expand, expandWithScratch, expandWithScratch, alias_spec_core _ _ _ _ mem]
  cases core : expandWithoutScratch sources scope flags (braces entry.2) with
  | ok value => rfl
  | error reason =>
    cases reason <;> try rfl
    by_cases enabled : sources.sortScratchEnabled = true
    case neg => simp [resumeScratch, enabled]
    simp only [resumeScratch, depthLimit, enabled, ↓reduceIte]
    have proveAlias (letter : UInt8) (name : Bytes) (frame : Framed name)
        (aliasStep : scanStep flags none 35 [letter] = .ok (.key name 1 none))
        (shortTime : (cString [35, letter]).contains 37 = false)
        (longTime : (cString (braces name)).contains 37 = false)
        (nonzero : cString [35, letter] = [35, letter]) :
        (expandScratchAt sources 100 scope [] flags [] [35, letter]).run' [] =
          (expandScratchAt sources 100 scope [] flags [] (braces name)).run' [] := by
      have st : (flags.time && (cString [35, letter]).contains 37) = false := by
        rw [shortTime, Bool.and_false]
      have lt : (flags.time && (cString (braces name)).contains 37) = false := by
        rw [longTime, Bool.and_false]
      rw [expandScratchAt_admitted _ _ _ _ _ _ _ st, expandScratchAt_admitted _ _ _ _ _ _ _ lt,
        nonzero, frame.1, scanScratch_framed _ _ _ frame, scanScratch_alias _ _ _ _ aliasStep]
    simp only [aliasTable, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      apply proveAlias <;> first | (constructor <;> decide +kernel) | rfl | (decide +kernel)

example : fixed "#[x=#S, y=#{session_name}, z=#,]" =
    .ok (bytes "#[x=#S, y=zed, z=,]") := by decide +kernel

end Tmuxspec.Format
