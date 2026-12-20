import Tmuxspec.Server.ExecCoverageExclusions4
import Tmuxspec.Server.ExecByteThm

namespace Tmuxspec.Server.Exec

open Parse (bytes)
open CoverageScenes

theorem coverage_partly_witness {name : String} {forms : List String}
    (row : (name, .partly forms) ∈ coverage) :
    ∃ scene ∈ scenes, scene.name = name ∧ Reachable params scene.start.full ∧
      if isQueueCoverage name then
        ∃ next, runArgv params queueInputs (queued scene.start.full) scene.client scene.argv = .done next ∨
          runArgv params queueInputs (queued scene.start.full) scene.client scene.argv = .blocked next
      else ∃ cmd result, prepare scene.start.full scene.argv = .ok cmd ∧
        Sessions.entryName cmd = bytes name ∧
        dispatch params scene.start.full scene.inv scene.argv = .step result := by
  obtain ⟨scene, member, named, reached, checked⟩ := checked_scene _ row rfl
  refine ⟨scene, member, named, reached, ?_⟩
  change scene.name = name at named
  subst name
  cases viaQueue : isQueueCoverage scene.name with
  | false =>
    simp only [viaQueue, Bool.false_eq_true, ite_false]
    exact Scene.dispatch_step checked viaQueue
  | true =>
    simp only [viaQueue, ite_true]
    simp only [Scene.witnesses, viaQueue, ite_true, Bool.and_eq_true] at checked
    have executed := checked.2
    unfold Scene.queuedStep at executed
    split at executed
    · next next done => exact ⟨next, Or.inl done⟩
    · next next waiting => exact ⟨next, Or.inr waiting⟩
    all_goals contradiction

theorem coverage_modelled_witness {name : String} (row : (name, .modelled) ∈ coverage) :
    ∃ scene ∈ scenes, scene.name = name ∧ Reachable params scene.start.full ∧
      ∃ cmd result, prepare scene.start.full scene.argv = .ok cmd ∧
        Sessions.entryName cmd = bytes name ∧
        dispatch params scene.start.full scene.inv scene.argv = .step result := by
  obtain ⟨scene, member, named, reached, checked⟩ := checked_scene _ row rfl
  refine ⟨scene, member, named, reached, ?_⟩
  change scene.name = name at named
  subst name
  apply Scene.dispatch_step checked
  have all : coverage.all (fun (name, row) =>
      if row = .modelled then !isQueueCoverage name else true) = true := by decide +kernel
  have direct : (!isQueueCoverage scene.name) = true := by
    simpa only [ite_true] using List.all_eq_true.mp all _ row
  cases h : isQueueCoverage scene.name
  · rfl
  · rw [h] at direct
    cases direct

theorem parsed_step_coverage {params : Params} {full : Full} {inv : Invocation} {argv : List Bytes}
    {cmd : Parse.Cmd} {result : Result} (parsed : prepare full argv = .ok cmd)
    (ran : dispatch params full inv argv = .step result) :
    ∃ row, coverageFor (Sessions.entryName cmd) = some row ∧ row.supports = true := by
  cases chosen : coverageFor (Sessions.entryName cmd) with
  | none =>
    have out : executeCommand params full inv cmd true false = beyond "missing coverage row" := by
      simp only [executeCommand, chosen]
    simp only [dispatch, dispatchCandidate, parsed] at ran
    rw [execute_outside_iff.mpr out] at ran
    cases ran
  | some row =>
    cases row with
    | outside reason => rw [dispatch_outside parsed chosen] at ran; cases ran
    | modelled | partly _ => exact ⟨_, rfl, rfl⟩

theorem coverage_unique_names (row other : String × Coverage) (member : row ∈ coverage)
    (otherMember : other ∈ coverage) (name : other.1 = row.1) : other = row := by
  have unique : ∀ row ∈ coverage, ∀ other ∈ coverage, other.1 = row.1 → other = row := by
    decide +kernel
  exact unique row member other otherMember name

theorem coverage_outside_iff_witness (row : String × Coverage) (member : row ∈ coverage) :
    row.2.supports = false ↔ ¬ ∃ scene ∈ scenes, scene.name = row.1 ∧ scene.witnesses = true := by
  constructor
  · intro outside any
    obtain ⟨scene, inList, named, _⟩ := any
    have appears : row.1 ∈ (coverage.filter (fun row => row.2.supports)).map Prod.fst := by
      rw [← scene_names]
      exact named ▸ List.mem_map_of_mem inList
    obtain ⟨other, inFiltered, equal⟩ := List.mem_map.mp appears
    have same := coverage_unique_names row other member (List.mem_filter.mp inFiltered).1 equal
    subst other
    simp [outside] at inFiltered
  · intro no
    cases hs : row.2.supports
    · rfl
    · obtain ⟨scene, inList, named, _, checked⟩ := checked_scene row member hs
      exact (no ⟨scene, inList, named, checked⟩).elim

theorem coverage_lookup_row (row : String × Coverage) (member : row ∈ coverage) :
    coverageFor (bytes row.1) = some row.2 := by
  unfold coverageFor
  cases found : coverage.find? (fun item => bytes item.1 == bytes row.1) with
  | none =>
    have missing := List.find?_eq_none.mp found row member
    simp only [beq_self_eq_true, Bool.true_eq_false] at missing
    exact (missing trivial).elim
  | some other =>
    have tested := List.find?_some found
    have name := (bytes_eq_iff _ _).mp (beq_iff_eq.mp tested)
    have same := coverage_unique_names row other member (List.mem_of_find?_eq_some found) name
    rw [same]
    rfl

def SupportedWitness (name : String) : Prop :=
  ∃ params full inv argv cmd,
    Reachable params full ∧
    prepare full argv = .ok cmd ∧
    Sessions.entryName cmd = bytes name ∧
    if isQueueCoverage name then
      ∃ inputs next,
        runArgv params inputs (queued full) inv.client argv = .done next ∨
        runArgv params inputs (queued full) inv.client argv = .blocked next
    else
      ∃ result, dispatch params full inv argv = .step result

theorem coverage_supported_nonvacuous {name : String} {kind : Coverage}
    (row : (name, kind) ∈ coverage) (supported : kind.supports = true) :
    SupportedWitness name := by
  cases kind with
  | outside _ => cases supported
  | modelled =>
    obtain ⟨scene, _, named, reached, cmd, result, parsed, key, ran⟩ := coverage_modelled_witness row
    have direct : isQueueCoverage name = false := by
      have all : coverage.all (fun (n, k) => if k = .modelled then !isQueueCoverage n else true) = true := by
        decide +kernel
      have h := List.all_eq_true.mp all (name, .modelled) row
      simp only [ite_true] at h
      cases hq : isQueueCoverage name
      · rfl
      · rw [hq] at h; cases h
    refine ⟨params, scene.start.full, scene.inv, scene.argv, cmd, reached, parsed, key, ?_⟩
    simp only [direct, Bool.false_eq_true, ite_false]
    exact ⟨result, ran⟩
  | partly forms =>
    obtain ⟨scene, _, named, reached, hRun⟩ := coverage_partly_witness row
    cases hq : isQueueCoverage name with
    | false =>
      simp only [hq, Bool.false_eq_true, ite_false] at hRun
      obtain ⟨cmd, result, parsed, key, ran⟩ := hRun
      refine ⟨params, scene.start.full, scene.inv, scene.argv, cmd, reached, parsed, key, ?_⟩
      simp only [hq, Bool.false_eq_true, ite_false]
      exact ⟨result, ran⟩
    | true =>
      obtain ⟨scene', _, named', _, checked⟩ := checked_scene (name, .partly forms) row rfl
      have hq' : isQueueCoverage scene'.name = true := named'.symm ▸ hq
      simp only [Scene.witnesses, hq', ite_true, Bool.and_eq_true] at checked
      have hParses : scene'.parses = true := checked.1
      unfold Scene.parses at hParses
      cases parsed : prepare scene'.start.full scene'.argv with
      | error _ => simp [parsed] at hParses
      | ok cmd =>
        have key : Sessions.entryName cmd = bytes name := by
          have hK : Sessions.entryName cmd = bytes scene'.name := by simpa only [parsed, beq_iff_eq] using hParses
          exact hK.trans (congrArg bytes named')
        have hQueued : ∃ next', runArgv params queueInputs (queued scene'.start.full) scene'.client scene'.argv = .done next' ∨
            runArgv params queueInputs (queued scene'.start.full) scene'.client scene'.argv = .blocked next' := by
          have hExec := checked.2
          unfold Scene.queuedStep at hExec
          split at hExec
          · next q' done => exact ⟨q', Or.inl done⟩
          · next q' waiting => exact ⟨q', Or.inr waiting⟩
          all_goals contradiction
        refine ⟨params, scene'.start.full, scene'.inv, scene'.argv, cmd, scene'.start.reachable, parsed, key, ?_⟩
        simp only [hq, ite_true]
        obtain ⟨next', ran'⟩ := hQueued
        exact ⟨queueInputs, next', ran'⟩

theorem coverage_table_sound :
    (∀ row ∈ coverage, row.2.supports = true → SupportedWitness row.1) ∧
    (∀ name forms, (name, .partly forms) ∈ coverage → ∀ form ∈ forms, ExclusionWitness name form) :=
  ⟨fun _ member supported => coverage_supported_nonvacuous member supported,
   fun _ _ row _ listed => coverage_partly_exclusions_outside row listed⟩

theorem coverage_outside_iff (row : String × Coverage) (member : row ∈ coverage)
    (direct : isQueueCoverage row.1 = false) :
    row.2.supports = false ↔ ¬ ∃ params full inv argv cmd result,
      Reachable params full ∧ prepare full argv = .ok cmd ∧
        Sessions.entryName cmd = bytes row.1 ∧ dispatch params full inv argv = .step result := by
  constructor
  · rintro outside ⟨params, full, inv, argv, cmd, result, _, parsed, name, ran⟩
    obtain ⟨kind, found, supported⟩ := parsed_step_coverage parsed ran
    rw [name, coverage_lookup_row row member] at found
    cases found
    rw [outside] at supported
    cases supported
  · intro absent
    cases supported : row.2.supports
    · rfl
    · obtain ⟨scene, _, name, reached, checked⟩ := checked_scene row member supported
      obtain ⟨cmd, result, parsed, key, ran⟩ := Scene.dispatch_step checked (name.symm ▸ direct)
      exact (absent ⟨params, scene.start.full, scene.inv, scene.argv, cmd, result, reached, parsed,
        key.trans (congrArg bytes name), ran⟩).elim

def outcomeOutside (reason : Bytes) : Outcome → Bool
  | .outside actual => actual == reason
  | .step _ | .rejected _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem last_window_active_outside :
    outcomeOutside (bytes "resolved target lacks required fields")
      (dispatch params clients { client := some 0 } (["last-window", "-t", "@"].map bytes)) = true := by
  rw [params_checked, clients_checked]
  decide +kernel

set_option maxRecDepth 16384 in
theorem queue_command_requires_queue :
    outcomeSteps (dispatch params empty {} (["run-shell", "-C", "display-message -p yes"].map bytes)) =
      false := by
  rw [params_checked, empty_checked]
  decide +kernel

end Tmuxspec.Server.Exec
