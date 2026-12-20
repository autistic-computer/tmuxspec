import Tmuxspec.Server.HooksTermOutside
import Tmuxspec.Server.WitnessThm

namespace Tmuxspec.Server.Witness

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def decliningParams : Queue.Params :=
  { witnessTermParams with
    execQueued := some fun st q _ _ => some ({ state := st, status := .outside (bytes "declined") }, q)
    chooseJob := fun | [id] => some id | _ => none }

private theorem decliningInputs :
    Queue.TermInputsWithOutside (· = witnessTermState) decliningParams witnessTermSourceTree
      witnessTermHooks witnessTermCalls := by
  let old := witnessTermInputs.withOutside
  refine ⟨old.acyclic, rfl, old.treeGlobTotal, old.stdinAvailable, ?_, ?_, ?_, ?_,
    old.resolveTotal, old.expandTotal, old.cwdTotal, old.shellTotal, old.eventFilterTotal,
    old.hooksWellTyped, old.hookBodies, old.sourceBodies, old.waitNoAfterHook⟩
  · intro exec eq st q prep inv step data ran
    have same := Option.some.inj eq
    subst exec
    obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj ran)
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
  · intro st _ q prep inv step data _ ran status
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj ran)
    rcases status with h | h <;> cases h
  · intro _ st _ q prep inv step data _ ran status
    obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj ran)
    rcases status with h | h <;> cases h
  · intro _ noneQueued
    cases noneQueued

private def inPhase (finished : Bool) : Queue.QState :=
  { witnessTermQState with queue := { witnessTermQState.queue with cfgFinished := finished } }

private theorem inPhaseInputs (finished : Bool) :
    Queue.TermQueueInput (· = witnessTermState) decliningParams witnessTermHooks witnessTermCalls
      (inPhase finished) finished := by
  have wf : (inPhase finished).queue.WellFormed := ⟨witnessTermQState_wf.distinct,
    witnessTermQState_wf.contexts, witnessTermQState_wf.waiters, witnessTermQState_wf.foreground,
    witnessTermQState_wf.sourceDepth, witnessTermQState_wf.events, witnessTermQState_wf.queueKeys,
    witnessTermQState_wf.channelKeys, witnessTermQState_wf.idBound, witnessTermQState_wf.jobIds,
    witnessTermQState_wf.jobBound, witnessTermQState_wf.jobContexts, witnessTermQState_wf.tailFresh,
    witnessTermQState_wf.nonFreshCommand, witnessTermQState_wf.uniqueWaits, witnessTermQState_wf.sourceJobs⟩
  refine ⟨?_, rfl, ?_, rfl, (fun _ h => by cases h), ?_, ?_, ?_, witnessTermQState_cmds, (fun _ h => by cases h)⟩
  · cases finished
    · exact Queue.QueueData.startupWellFormed_iff.mpr ⟨_, wf⟩
    · exact wf
  · refine ⟨fun e he => ?_, fun it hit => ?_⟩
    · simp [inPhase, witnessTermQState] at he
      subst e
      change 0 < 1
      decide
    · simp [inPhase, witnessTermQState, Queue.QueueData.allItems] at hit
      subst it
      change 0 < 1
      decide
  · intro cid positive
    simp [inPhase, witnessTermQState, Exec.queued, Queue.QueueData.openSources, Queue.QueueData.allItems,
      Queue.sourceCallbackFor, witnessTermItem] at positive
  · intro key
    simp [inPhase, witnessTermQState, Exec.queued, Queue.QueueData.openSources, Queue.QueueData.allItems,
      Queue.sourceCallbackFor, witnessTermItem]
  · intro it member msg body
    simp [inPhase, witnessTermQState, Queue.QueueData.allItems] at member
    subst it
    cases body

theorem case_partial_term_inputs :
    Queue.TermInputsWithOutside (· = witnessTermState) witnessTermParams witnessTermSourceTree
      witnessTermHooks witnessTermCalls ∧
    Queue.TermInputsWithOutside (· = witnessTermState) decliningParams witnessTermSourceTree
      witnessTermHooks witnessTermCalls :=
  ⟨witnessTermInputs.withOutside, decliningInputs⟩

theorem case_partial_drain_termination :
    let run := fun finished fuel => Queue.drain decliningParams fuel (inPhase finished)
      (Queue.startScan (inPhase finished).state)
    (∃ fuel, Queue.TerminalQueues (Queue.TermQueuePost true) (run true fuel)) ∧
    (∃ fuel, Queue.TerminalQueues (Queue.TermQueuePost false) (run false fuel)) :=
  ⟨Queue.drain_terminates_with_outside decliningInputs _ (inPhaseInputs true),
    Queue.drain_startup_terminates_with_outside decliningInputs _ (inPhaseInputs false)⟩

theorem case_partial_hooks_termination :
    let run := fun finished fuel => Queue.drain decliningParams fuel (inPhase finished)
      (Queue.startScan (inPhase finished).state)
    (∃ fuel, Queue.TerminalQueues (Queue.TermQueuePost true) (run true fuel)) ∧
    (∃ fuel, Queue.TerminalQueues (Queue.TermQueuePost false) (run false fuel)) :=
  ⟨Queue.hooks_terminate_with_outside decliningInputs _ (inPhaseInputs true),
    Queue.hooks_startup_terminate_with_outside decliningInputs _ (inPhaseInputs false)⟩

theorem case_declining_delegate_ends_both_phases :
    let outside := fun finished =>
      match Queue.drain decliningParams 64 (inPhase finished) (Queue.startScan (inPhase finished).state) with
      | .outside reason => reason == bytes "declined"
      | _ => false
    (outside true && outside false) = true := by
  unfold decliningParams witnessTermParams
  rw [buildParsed_eq_fastBuilder 24]
  decide +kernel

end Tmuxspec.Server.Witness
