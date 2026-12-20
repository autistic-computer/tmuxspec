import Tmuxspec.Server.ExecClientIdentityThm
import Tmuxspec.Server.ExecDispositionClientsThm
import Tmuxspec.Server.ExecRawFloatingIdentity

namespace Tmuxspec.Server.Exec

open RawClientFrame

theorem familyStep_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {check : Bool} {step : Step} (before : Clients.ClientIdentityWF full.state)
    (ran : familyStep params full inv cmd check = some step) : Clients.ClientIdentityWF step.state := by
  let g := givenForCommand params full inv cmd
  let st := full.state
  let route := if check then Sessions.runWithGroups g st inv cmd else runSessionUnchecked g st inv cmd
  change route.orElse (fun _ => Panes.runWithGroups g st inv cmd) = some step at ran
  cases chosen : route with
  | none => exact (groupedPane_keeps (by simpa only [chosen, Option.orElse_none] using ran)).identity before
  | some result =>
    simp only [chosen, Option.orElse_some, Option.some.injEq] at ran
    subst step
    exact (sessionFamily_keeps chosen).identity before

theorem floatingStep_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (before : Clients.ClientIdentityWF full.state)
    (ran : floatingStep params full inv cmd = some step) : Clients.ClientIdentityWF step.state := by
  unfold floatingStep at ran
  split at ran
  · contradiction
  · dsimp only at ran
    split at ran
    · try dsimp only at ran
      split at ran
      · cases ran; exact before
      · exact (runFloatingUnchecked_keeps (dispose := none) trivial ran).identity before
    · contradiction

private theorem dispositionCore_keeps {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {deferExit floating : Bool} {step : Step}
    (ran : runWindowDispositionCore g st inv cmd deferExit floating = some step) : StepKeeps st step := by
  let dispose := some (windowSessionDispose g deferExit)
  have safe : DisposeKeeps dispose := windowSessionDispose_keeps g deferExit
  unfold runWindowDispositionCore at ran
  dsimp only at ran
  split at ran
  · cases ran; exact Keeps.refl _
  · split at ran
    · split at ran
      · cases ran; exact Keeps.refl _
      · exact runFloatingUnchecked_keeps safe ran
    · split at ran
      · cases ran; exact groupKill_keeps _ _ _ _ _ _ safe
      · cases ran; exact groupUnlink_keeps _ _ _ _ _ _ safe
      · cases ran; exact commandBoundary_keeps (groupRelocate_keeps _ _ _ _ true _ _ safe)
      · cases ran
        exact paneTransition_keeps _ _ _ _ _ fun given args => killPaneGrouped_keeps _ safe given st inv args
      · cases ran
        exact paneTransition_keeps _ _ _ _ _ fun given args => breakPaneGrouped_keeps _ safe given st inv args
      · cases ran
        exact paneTransition_keeps _ _ _ _ _ fun given args => joinOrMoveGrouped_keeps _ _ safe given st inv args
      · cases ran
        exact paneTransition_keeps _ _ _ _ _ fun given args => joinOrMoveGrouped_keeps _ _ safe given st inv args
      · contradiction

theorem windowDispositionStep_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {step : Step} (before : Clients.ClientIdentityWF full.state)
    (ran : windowDispositionStep params full inv cmd = some step) : Clients.ClientIdentityWF step.state := by
  unfold windowDispositionStep at ran
  cases selected : windowDispositionTarget params full inv cmd with
  | none => simp [selected, bind, Option.bind] at ran
  | some floating =>
    simp only [selected, bind, Option.bind] at ran
    simp only [runWindowDisposition] at ran
    obtain ⟨raw, picked, rfl⟩ := Option.map_eq_some_iff.mp ran
    split
    · exact before
    · exact (dispositionCore_keeps picked).identity before

theorem reachable_clientIdentityWF {params : Params} {full : Full} (reached : Reachable params full) :
    Clients.ClientIdentityWF full.state :=
  reachable_clientIdentityWF_of_raw
    (fun _ _ _ _ _ _ => familyStep_clientIdentityWF)
    (fun _ _ _ _ _ => floatingStep_clientIdentityWF)
    (fun _ _ _ _ _ => windowDispositionStep_clientIdentityWF)
    reached

theorem reachable_publishDisposition_indexedExits {params : Params} {g : Given} {full : Full}
    {raw : Step} {result : Result} {visits : List DispositionVisit} {deferExit : Bool}
    (reached : Reachable params full)
    (roster : raw.state.clients = groupDispositionRoster g deferExit visits full.state.clients)
    (published : publishDisposition full raw false = .step result) :
    (result.controlOutput = full.state.clients.zipIdx.filterMap (fun (old, index) =>
      if old.control && old.session.isSome && (replayWindowClient g deferExit visits old).isNone
      then some (index, Parse.bytes "%exit") else none)) ∧
    (raw.state.clients.map Client.created).Nodup :=
  publishDisposition_indexedExits (reachable_clientIdentityWF reached) roster published

end Tmuxspec.Server.Exec
