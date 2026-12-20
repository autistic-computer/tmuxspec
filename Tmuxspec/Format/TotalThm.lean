import Tmuxspec.Format.Rules

namespace Tmuxspec.Format

variable {σ : Type}

def scanKeys (flags : Flags) (input : Bytes) (bound : Option Nat := none) : Option (List Bytes) :=
  match input with
  | [] => some []
  | first :: tail =>
    match scanStep flags bound first tail with
    | .error _ => none
    | .ok (.stop _) => some []
    | .ok (.next _ extra nextBound) => scanKeys flags (tail.drop extra) nextBound
    | .ok (.key key extra nextBound) => (scanKeys flags (tail.drop extra) nextBound).map (key :: ·)
termination_by input.length
decreasing_by all_goals simp <;> omega

theorem scan_keys_total (replaceKey : Bytes → Except Reason (Option Bytes)) (flags : Flags) :
    (input : Bytes) → (bound : Option Nat) → (keys : List Bytes) →
    scanKeys flags input bound = some keys →
    (∀ key ∈ keys, ∃ value, replaceKey key = .ok value) →
    ∃ value, scan replaceKey flags input bound = .ok value
  | [], _, _, _, _ => ⟨[], by rw [scan.eq_def]⟩
  | b :: tail, bound, keys, scanned, lookup => by
    rw [scanKeys.eq_def] at scanned
    rw [scan.eq_def]
    cases step : scanStep flags bound b tail with
    | error reason => simp [step] at scanned
    | ok action =>
      cases action with
      | stop out => exact ⟨out, by simp [step]⟩
      | next out extra nextBound =>
        have hit : scanKeys flags (tail.drop extra) nextBound = some keys := by simpa [step] using scanned
        obtain ⟨rest, restEq⟩ := scan_keys_total replaceKey flags (tail.drop extra) nextBound keys hit lookup
        exact ⟨out ++ rest, by simp [step, restEq, Except.map]⟩
      | key key extra nextBound =>
        cases hs : scanKeys flags (tail.drop extra) nextBound with
        | none => simp [step, hs] at scanned
        | some keys' =>
          have allKeys : key :: keys' = keys := by simpa [step, hs] using scanned
          subst keys
          obtain ⟨answer, hv⟩ := lookup key (by simp)
          cases answer with
          | none => exact ⟨[], by simp [step, hv]⟩
          | some out =>
            obtain ⟨rest, restEq⟩ := scan_keys_total replaceKey flags
              (tail.drop extra) nextBound keys' hs (fun k hk => lookup k (by simp [hk]))
            exact ⟨out ++ rest, by simp [step, hv, restEq, Except.map]⟩
termination_by input => input.length
decreasing_by all_goals simp <;> omega

def FlatKey (name : Bytes → Prop) (key : Bytes) : Prop :=
  (plainName key = true ∧ name key) ∨ ∃ body, key = 108 :: 58 :: body

def FlatFormat (flags : Flags) (name : Bytes → Prop) (input : Bytes) : Prop :=
  (flags.time && (cString input).contains 37) = false ∧
  ∃ keys, scanKeys flags (cString input) = some keys ∧ ∀ key ∈ keys, FlatKey name key

theorem replace_flat_total (sources : Given σ) (eval : Evaluate σ) (scope : σ)
    (locals : Locals) (flags : Flags) (ancestors : List LoopKind) (name : Bytes → Prop)
    (available : ∀ key, name key → ∀ reason, sources.lookup scope .ordinary locals key ≠ .outside reason)
    (key : Bytes) (grammar : FlatKey name key) :
    ∃ value, replace sources eval scope locals flags ancestors key = .ok value := by
  rcases grammar with ⟨plain, admitted⟩ | ⟨body, rfl⟩
  · rw [replace_lookup _ _ _ _ _ _ _ plain]
    cases value : sources.lookup scope .ordinary locals key with
    | outside reason => exact (available key admitted reason value).elim
    | missing => exact ⟨_, rfl⟩
    | text out => exact ⟨_, rfl⟩
    | time seconds => exact ⟨_, rfl⟩
  · exact ⟨_, replace_literal _ _ _ _ _ _ _⟩

theorem expand_flat_format_total (sources : Given σ) (scope : σ) (flags : Flags)
    (input : Bytes) (name : Bytes → Prop) (safe : FlatFormat flags name input)
    (admitted : ∀ key, name key → ∀ reason, sources.lookup scope .ordinary [] key ≠ .outside reason) :
    ∃ output, expand sources scope flags input = .ok output := by
  obtain ⟨time, keys, scanned, grammar⟩ := safe
  have core : ∃ output, expandWithoutScratch sources scope flags input = .ok output := by
    rw [expandWithoutScratch, depthLimit, expandAt_admitted _ _ _ _ _ _ _ time]
    exact scan_keys_total _ _ _ _ _ scanned fun key mem =>
      replace_flat_total _ _ _ _ _ _ name admitted key (grammar key mem)
  obtain ⟨output, h⟩ := core
  exact ⟨output, expand_of_core_ok h⟩

def BranchGrammar (fragment name : Bytes → Prop) : List Bytes → Prop
  | [] => True
  | [fallback] => fragment fallback
  | condition :: branch :: rest =>
    name condition ∧ fragment condition ∧ fragment branch ∧ BranchGrammar fragment name rest

def ConditionalFormat (flags : Flags) (name : Bytes → Prop) : Nat → Bytes → Prop
  | 0, _ => True
  | depth + 1, input =>
    (flags.time && (cString input).contains 37) = false ∧
    ∃ keys, scanKeys flags (cString input) = some keys ∧ ∀ key ∈ keys,
      FlatKey name key ∨
        ∃ body, key = 63 :: body ∧
          BranchGrammar (ConditionalFormat flags name depth) name (splitVisible body)

theorem conditional_total (lookup : Bytes → Except Reason (Option Bytes)) (eval : Bytes → Result)
    (fragment name : Bytes → Prop)
    (observed : ∀ key, name key → ∃ value, lookup key = .ok value)
    (expanded : ∀ input, fragment input → ∃ value, eval input = .ok value) :
    ∀ parts, BranchGrammar fragment name parts → ∃ value, conditional lookup eval parts = .ok value
  | [], _ => ⟨[], rfl⟩
  | [fallback], safe => expanded fallback safe
  | condition :: branch :: rest, safe => by
    obtain ⟨named, safeCondition, safeBranch, safeRest⟩ := safe
    obtain ⟨looked, hl⟩ := observed condition named
    obtain ⟨cond, hc⟩ := expanded condition safeCondition
    obtain ⟨yes, hy⟩ := expanded branch safeBranch
    obtain ⟨no, hn⟩ := conditional_total lookup eval fragment name observed expanded rest safeRest
    cases looked with
    | none =>
      rw [conditional_missing _ _ _ _ _ _ hl hc]
      split
      · exact ⟨yes, hy⟩
      · exact ⟨no, hn⟩
    | some value =>
      rw [conditional_found _ _ _ _ _ _ hl]
      split
      · exact ⟨yes, hy⟩
      · exact ⟨no, hn⟩

theorem expandAt_conditionals_total (sources : Given σ) (scope : σ) (locals : Locals)
    (flags : Flags) (ancestors : List LoopKind) (name : Bytes → Prop)
    (available : ∀ key, name key → ∀ reason, sources.lookup scope .ordinary locals key ≠ .outside reason) :
    ∀ depth input, ConditionalFormat flags name depth input →
      ∃ output, expandAt sources depth scope locals flags ancestors input = .ok output := by
  intro depth
  induction depth with
  | zero => exact fun _ _ => ⟨[], rfl⟩
  | succ depth ih =>
    rintro input ⟨time, keys, scanned, grammar⟩
    rw [expandAt_admitted _ _ _ _ _ _ _ time]
    apply scan_keys_total _ _ _ _ _ scanned
    intro key mem
    rcases grammar key mem with flat | ⟨body, rfl, parts⟩
    · exact replace_flat_total _ _ _ _ _ _ name available key flat
    · rw [replace_conditional]
      have observed : ∀ key, name key → ∃ value, lookupValue sources scope locals {} key = .ok value := by
        intro key named
        cases found : sources.lookup scope .ordinary locals key with
        | missing => exact ⟨none, by simp [lookupValue, Settings.has, found]⟩
        | text value => exact ⟨some (cString value), by simp [lookupValue, Settings.has, found, valueText]⟩
        | time seconds =>
          by_cases zero : seconds = 0
          · exact ⟨none, by simp [lookupValue, Settings.has, found, zero]⟩
          · exact ⟨some (decimal seconds), by simp [lookupValue, Settings.has, found, zero, valueText]⟩
        | outside reason => exact (available key named reason found).elim
      obtain ⟨value, hv⟩ := conditional_total _ _ _ name observed ih (splitVisible body) parts
      exact ⟨some value, by simp [hv, Except.map]⟩

theorem expand_conditionals_total (sources : Given σ) (scope : σ) (flags : Flags)
    (input : Bytes) (name : Bytes → Prop) (safe : ConditionalFormat flags name depthLimit input)
    (available : ∀ key, name key → ∀ reason, sources.lookup scope .ordinary [] key ≠ .outside reason) :
    ∃ output, expand sources scope flags input = .ok output := by
  obtain ⟨output, h⟩ :=
    expandAt_conditionals_total sources scope [] flags [] name available depthLimit input safe
  exact ⟨output, expand_of_core_ok h⟩

example : expand { fixture with zone := none } .root { noJobs := true } (Tmuxspec.Parse.bytes "#{T:clockfmt}") =
    .error .strftime := by decide +kernel

end Tmuxspec.Format
