import Tmuxspec.Server.ExecRejectionThm
import Tmuxspec.Server.ExecDispositionCases
import Tmuxspec.Server.WitnessThm

namespace Tmuxspec.Server.Exec.RejectionCases

open Parse (bytes)
open Witness ExclusionFixtures

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private def base : Full := initial {}

private def dangling : Full := { base with state := { base.state with
  clients := [{ name := bytes "dangling", session := some 0 }] } }

private def rawBad : Step := { state := dangling.state }

private def rawGood : Step := { state := witnessState }

private def duplicateHistory : Step :=
  let session : Session := { id := 0, name := bytes "alias", links := [], current := 0, lastWindows := [0, 0] }
  { state := { base.state with sessions := [session] } }

example :
    [(match Sessions.checkStep base.state default rawBad with
      | .error .session => true
      | _ => false),
     (match Sessions.checkGroupedStep base.state duplicateHistory with
      | .error .groupedSession => true
      | _ => false),
     (match checkFamily {} base {} default rawBad with
      | .rejected .family => true
      | _ => false),
     (match runJson base rawBad with
      | .rejected .json => true
      | _ => false),
     (match publishDisposition base rawBad with
      | .rejected .disposition => true
      | _ => false),
     (match validate (.step { full := dangling }) with
      | .rejected .publication => true
      | _ => false)].all id = true := by
  decide +kernel

example :
    let q := queued base
    let record : Buffers.Buffer := { name := bytes "duplicate", data := [], kind := .named, created := 0, order := 0 }
    let q := { q with queue := { q.queue with buffers := { records := [record, record] } } }
    (match checkQueueStores (.done q), checkQueueStores (.blocked q) with
     | .rejected .bufferStore, .rejected .bufferStore => true
     | _, _ => false) = true := by
  decide +kernel

example : familyOutside (bytes "command invariant") ≠ .rejected .disposition :=
  familyOutside_ne_invariant _

example : preserveFull witnessFull (.rejected .json) = .rejected .json :=
  preserveFull_invariant witnessFull (.rejected .json) rfl

example : checkFamily witnessParams witnessFull witnessInv swapAcrossCmd rawGood ≠ .rejected .family :=
  checkFamily_ne_invariant witnessState_wellFormed

example : runJson witnessFull rawGood ≠ .rejected .json :=
  runJson_ne_invariant _ _ witnessState_wellFormed

example : publishDisposition witnessFull rawGood ≠ .rejected .disposition :=
  publishDisposition_ne_invariant _ _ true (fun _ =>
    ⟨witnessState_wellFormed, witnessFull_fullInvariant.2⟩)

private def listCmd : Parse.Cmd := directCmd (["list-sessions", "-F", "#{session_name}"].map bytes)

example : familyStepChecked witnessParams witnessFull witnessInv listCmd =
    (familyStep witnessParams witnessFull witnessInv listCmd false).map Except.ok :=
  familyStepChecked_readonly_sound (by decide +kernel) witnessState_wellFormed

example : runFamily witnessParams witnessFull witnessInv listCmd ≠ .rejected .session :=
  runFamily_readonly_ne_invariant (by decide +kernel) witnessState_wellFormed

private theorem swapSafe :
    ¬ ExceptionalCommand Panes.GroupedExceptional witnessParams witnessFull witnessInv swapAcrossCmd :=
  witnessSwapAcross_inputSafe swapAcrossCmd witnessSwapAcross_prepare

private theorem swapChecksAgree :
    familyStepChecked witnessParams witnessFull witnessInv swapAcrossCmd =
      (familyStep witnessParams witnessFull witnessInv swapAcrossCmd false).map Except.ok :=
  (familyStep_sound (panesPreserve_of_counts witnessState_paneCountsFit) witnessFull_fullInvariant swapSafe).2.1

example : familyStepChecked witnessParams witnessFull witnessInv swapAcrossCmd =
    (familyStep witnessParams witnessFull witnessInv swapAcrossCmd false).map Except.ok := by
  have ordinary : Sessions.Plain (givenForCommand witnessParams witnessFull witnessInv swapAcrossCmd)
      witnessState swapAcrossCmd := by decide +kernel
  exact (familyStep_sound_ungrouped_plain (panesPreserve_of_counts witnessState_paneCountsFit)
    witnessFull_wellFormed witnessState_ungrouped ordinary (fun hit => swapSafe (.inr hit))).2.1

private theorem swapRawPreserves (raw : Step)
    (ran : familyStep witnessParams witnessFull witnessInv swapAcrossCmd false = some raw) :
    Panes.GroupStateWF raw.state :=
  (familyStep_sound (panesPreserve_of_counts witnessState_paneCountsFit) witnessFull_fullInvariant swapSafe).2.2 raw ran

private theorem swapFamilyReady (check : InvariantCheck) :
    familyStepChecked witnessParams witnessFull witnessInv swapAcrossCmd ≠ some (.error check) := by
  rw [swapChecksAgree]
  cases familyStep witnessParams witnessFull witnessInv swapAcrossCmd false <;> intro h <;> cases h

example : ∃ raw, familyStepChecked witnessParams witnessFull witnessInv swapAcrossCmd = some (.ok raw) ∧
    familyStep witnessParams witnessFull witnessInv swapAcrossCmd = some raw := by
  let transition := familyStep witnessParams witnessFull witnessInv swapAcrossCmd false
  obtain ⟨raw, ran⟩ := Option.isSome_iff_exists.mp (by decide +kernel : transition.isSome = true)
  have hit : familyStepChecked witnessParams witnessFull witnessInv swapAcrossCmd = some (.ok raw) := by
    simp only [swapChecksAgree,
      show familyStep witnessParams witnessFull witnessInv swapAcrossCmd false = some raw from ran,
      Option.map_some]
  exact ⟨raw, hit, familyStepChecked_legacy hit⟩

private theorem swapFamilyAccepts (check : InvariantCheck) :
    runFamily witnessParams witnessFull witnessInv swapAcrossCmd ≠ .rejected check := by
  apply runFamily_ne_invariant _ (swapFamilyReady check)
  intro raw ran
  have same := (familyStep_sound (panesPreserve_of_counts witnessState_paneCountsFit)
    witnessFull_fullInvariant swapSafe).1
  exact (swapRawPreserves raw (same ▸ ran)).1

example : execute witnessParams witnessFull witnessInv swapAcrossCmd ≠ .rejected .family :=
  execute_ne_invariant
    (fun _ ran _ => windowDispositionStep_preserves
      ⟨witnessState_wellFormed, witnessFull_fullInvariant.2⟩ ran)
    (fun _ ran _ => (checkedPaneStep_wellFormed witnessState_wellFormed witnessFull_fullInvariant.2.1 ran).1)
    (swapFamilyAccepts .family)

example : runFamily witnessParams witnessFull witnessInv swapAcrossCmd =
    runFamily witnessParams witnessFull witnessInv swapAcrossCmd false :=
  (family_without_net witnessFull_wellFormed swapChecksAgree (fun raw ran => (swapRawPreserves raw ran).1)).1

example : ValidFullOutcome (runFamily witnessParams witnessFull witnessInv swapAcrossCmd false) :=
  (family_without_net_full witnessFull_fullInvariant swapChecksAgree swapRawPreserves).2

example : ∃ cmd, prepare witnessFull moveWindowRenumberArgv = .ok cmd ∧
    ExceptionalCommand Panes.GroupedExceptional witnessParams witnessFull witnessInv cmd := by
  have rejected : dispatch witnessParams witnessFull witnessInv moveWindowRenumberArgv = .rejected .family := by
    have found : (match dispatch witnessParams witnessFull witnessInv moveWindowRenumberArgv with
      | .rejected .family => true
      | _ => false) = true := by decide +kernel
    cases out : dispatch witnessParams witnessFull witnessInv moveWindowRenumberArgv with
    | step _ | outside _ => rw [out] at found; cases found
    | rejected check =>
      rw [out] at found
      cases check <;> first | rfl | cases found
  exact invariant_net_unused (panesPreserve_of_counts witnessState_paneCountsFit) witnessFull_fullInvariant rejected

example :
    (∃ cmd, prepare witnessFull swapAcrossArgv = .ok cmd ∧
      Panes.GroupedExceptional (givenForCommand witnessParams witnessFull witnessInv cmd) witnessState witnessInv cmd) ∨
    ∀ check, dispatch witnessParams witnessFull witnessInv swapAcrossArgv ≠ .rejected check := by
  apply invariant_net_unused_plain (panesPreserve_of_counts witnessState_paneCountsFit)
    witnessFull_wellFormed witnessState_ungrouped
  intro cmd parsed
  have same := Except.ok.inj (parsed.symm.trans witnessSwapAcross_prepare)
  subst cmd
  decide +kernel

example : ∃ step, Sessions.run witnessGiven witnessState witnessInv newSessionCmd = some step ∧
    (Server.WellFormed step.state ∨
      (Sessions.Exceptional witnessGiven witnessState witnessInv newSessionCmd ∧ Sessions.boundaryFault step = true)) ∧
    ((Server.WellFormed (Sessions.raw witnessGiven witnessState witnessInv newSessionCmd).state ∧
      step = Sessions.raw witnessGiven witnessState witnessInv newSessionCmd) ∨
      Sessions.Exceptional witnessGiven witnessState witnessInv newSessionCmd) := by
  obtain ⟨step, ran⟩ := Option.isSome_iff_exists.mp (by decide +kernel :
    (Sessions.run witnessGiven witnessState witnessInv newSessionCmd).isSome = true)
  exact ⟨step, ran, Sessions.run_wellFormed_or_exceptional witnessState_wellFormed ran⟩

example : ∃ step,
    runSessionUnchecked witnessGiven witnessState witnessInv newSessionCmd = some step ∧
    Sessions.runWithGroupsChecked witnessGiven witnessState witnessInv newSessionCmd = some (.ok step) ∧
    Panes.GroupStateWF step.state := by
  have ordinary : ¬ Groups.GroupedInputException witnessGiven witnessState witnessInv newSessionCmd := by
    rintro (⟨_, target, selected, _⟩ | ⟨name, _⟩ | ⟨name, _⟩ | ⟨name, _⟩ | ⟨name, _⟩)
    · have absent : Sessions.flag newSessionCmd 't' = none := by decide +kernel
      rw [absent] at selected
      cases selected
    all_goals exact absurd name (by decide +kernel)
  obtain ⟨step, ran⟩ := Option.isSome_iff_exists.mp (by decide +kernel :
    (runSessionUnchecked witnessGiven witnessState witnessInv newSessionCmd).isSome = true)
  have checked := session_runWithGroups_sound witnessState_wellFormed
    witnessFull_fullInvariant.2.1 witnessFull_fullInvariant.2.2 ordinary
  have plain : Sessions.Plain witnessGiven witnessState newSessionCmd := by decide +kernel
  have ungrouped := session_runWithGroups_ungrouped_plain (inv := witnessInv) witnessState_wellFormed
    witnessState_ungrouped plain
  exact ⟨step, ran, by simp only [checked.2.1, ran, Option.map_some], ungrouped.2.2 step ran⟩

private def floatingCmd : Parse.Cmd :=
  directCmd (["new-pane", "-d", "-t", "%0", "-x", "20", "-y", "5", "-X", "4", "-Y", "2"].map bytes)

example : ∃ step, checkedPaneStep witnessParams witnessFull witnessInv floatingCmd = some step ∧
    Panes.GroupStateWF step.state ∧
    runJson witnessFull step = publishJson witnessFull step ∧ ValidFullOutcome (runJson witnessFull step) := by
  obtain ⟨step, ran⟩ := Option.isSome_iff_exists.mp (by decide +kernel :
    (checkedPaneStep witnessParams witnessFull witnessInv floatingCmd).isSome = true)
  have ordinary : ¬ Panes.GroupedExceptional (givenForCommand witnessParams witnessFull witnessInv floatingCmd)
      witnessState witnessInv floatingCmd := by
    rw [Panes.groupedExceptional_ungrouped witnessState_ungrouped]
    decide +kernel
  have noBreak : ¬ Panes.FloatingBreakSameGroup (givenForCommand witnessParams witnessFull witnessInv floatingCmd)
      witnessState witnessInv floatingCmd := by
    intro hit
    exact absurd hit.2.2.1 (by decide +kernel)
  exact ⟨step, ran, checkedPaneStep_preserves witnessFull_fullInvariant ordinary noBreak ran,
    runJson_fullInvariant witnessFull_fullInvariant ordinary noBreak ran⟩

private theorem victimsValid : FullInvariant DispositionCases.victims := by
  have reached : Reachable exclParams DispositionCases.victims :=
    addClientWith_reachable exclClientOnOther_reach _ _ _ _
  have valid : Panes.GroupStateWF DispositionCases.victims.state :=
    @of_decide_eq_true _ (decideDispositionState _) (by decide +kernel)
  exact ⟨reachable_wellFormed reached, valid.2⟩

example : ∃ raw result, windowDispositionStep exclParams DispositionCases.victims {} DispositionCases.killCmd = some raw ∧
    publishDisposition DispositionCases.victims raw = .step result ∧
    publishDisposition DispositionCases.victims raw = publishDisposition DispositionCases.victims raw false ∧
    FullInvariant result.full ∧ Clients.ClientsWF result.full.state ∧ Groups.GroupsOK result.full.state := by
  let request := windowDispositionStep exclParams DispositionCases.victims {} DispositionCases.killCmd
  have accepted : (request.any fun raw => match publishDisposition DispositionCases.victims raw with
      | .step _ => true
      | _ => false) = true := by decide +kernel
  obtain ⟨raw, ran⟩ := Option.isSome_iff_exists.mp (by decide +kernel : request.isSome = true)
  rw [ran] at accepted
  cases published : publishDisposition DispositionCases.victims raw with
  | outside _ | rejected _ => simp [published] at accepted
  | step result =>
    have sound := publishDisposition_fullInvariant victimsValid ran
    have groups := publishDisposition_checked_invariants published
    exact ⟨raw, result, ran, published, sound.1, sound.2 result published,
      (publishDisposition_invariants victimsValid ran published).2.2.2, groups.2.1 victimsValid.2.1⟩

end Tmuxspec.Server.Exec.RejectionCases
