import Tmuxspec.Server.ExecDispositionRekeyThm
import Tmuxspec.Server.ExecDispositionThm

namespace Tmuxspec.Server.Exec

open Groups Sessions
open Parse (bytes)

theorem DispositionGroups.of_sessions {before after : State}
    (same : after.sessions = before.sessions) : DispositionGroups before after :=
  dispositionGroups_of_unchanged_links (groupsPreserved_of_sessions same)

theorem selectSlot_groupsPreserved {st : State} {s : Session} (member : s ∈ st.sessions) (idx : Nat) :
    Clients.GroupsPreserved st (selectSlot st s idx).1 := by
  unfold selectSlot
  cases linkAt s idx with
  | none => exact Clients.GroupsPreserved.refl _
  | some link =>
    dsimp only
    split
    · exact Clients.GroupsPreserved.refl _
    · have selected : Clients.GroupsPreserved st (Sessions.select st s idx).1 := by
        unfold Sessions.select
        split
        · exact Clients.GroupsPreserved.refl _
        · have fields := selectIndex_fields s idx (some (st.nextWindow, st.clock + 1))
          exact groupsPreserved_replaceSession ⟨s, member, fields.1, fields.2.1, fields.2.2.1, fields.2.2.2⟩
      refine selected.trans ?_
      intro new mem
      obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
      exact ⟨old, oldMem, rfl, rfl, rfl, rfl⟩

theorem paneRunArgs_guardGroupRenumber (g : Given) (st : State) (inv : Invocation)
    (cmd : Parse.Cmd) :
    (Panes.paneRunArgs g st inv cmd).1.guardGroupRenumber = g.guardGroupRenumber := by
  unfold Panes.paneRunArgs
  split
  · rfl
  · split <;> rfl

theorem paneTransition_disposition_accepts {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {run : Panes.Executor}
    (before : Server.WellFormed st) (ordinary : Panes.isZoomToggle cmd = false)
    (body : let raw := run (Panes.paneRunArgs g st inv cmd).1 st inv (Panes.paneRunArgs g st inv cmd).2
      Server.WellFormed raw.state ∧ DispositionGroups st raw.state) :
    @decide _ (decideDispositionPublication st (Panes.paneTransition g st inv cmd run).state) = true := by
  let args := Panes.paneRunArgs g st inv cmd
  let raw := run args.1 st inv args.2
  let name := Panes.textOf (Panes.entryName cmd)
  let finished := Panes.finish st name raw
  let decorated := Panes.decoratePaneStep g st inv cmd finished
  have finishedWF : Server.WellFormed finished.state := Panes.finish_property before body.1
  have finishedGroups : DispositionGroups st finished.state := by
    rcases Panes.finish_sessions st name raw with kept | restored
    · exact body.2.trans (.of_sessions kept)
    · exact .of_sessions restored
  have decoratedGroups : DispositionGroups st decorated.state := by
    rcases Panes.decoratePaneStep_sessions g st inv cmd finished with kept | restored
    · exact finishedGroups.trans (.of_sessions kept)
    · exact .of_sessions restored
  apply @decide_eq_true _ (decideDispositionPublication st _)
  simpa only [Panes.paneTransition, ordinary, Bool.false_eq_true, ite_false, Panes.completePaneStep] using
    (show Server.WellFormed decorated.state ∧ DispositionGroups st decorated.state from
      ⟨decoratePaneStep_wellFormed before finishedWF, decoratedGroups⟩)

theorem finishFloating_dispositionGroups {st : State} {step : Step} (name : String)
    (kept : DispositionGroups st step.state) :
    DispositionGroups st (Panes.finishFloating st name step).state :=
  Panes.finishFloating_property (P := DispositionGroups st) (.refl _) kept

private theorem killPaneGrouped_dispositionGroups {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} (before : Live st) (guarded : g.guardGroupRenumber = true)
    (dispose : Option Dispose) (contract : DisposeContract dispose) :
    DispositionGroups st (Panes.killPaneGrouped dispose g st inv cmd).state := by
  apply Panes.withWindow_prop (P := DispositionGroups st) (.refl _)
  intro target w _
  split
  · exact .refl _
  · cases target.pane with
    | none => exact .refl _
    | some id =>
      dsimp only
      split
      · exact .refl _
      · split
        · exact .of_sessions (Panes.killOthers_sessions ..)
        · split
          · have killed := killWindowId_dispositionGroups w.id true before guarded dispose contract
            cases ran : Groups.killWindowId g st w.id true dispose with
            | error failed =>
              rw [ran] at killed
              obtain ⟨_, _, rfl⟩ := killed
              exact .refl _
            | ok pair =>
              rw [ran] at killed
              obtain ⟨_, _⟩ := pair
              exact killed.2
          · cases ran : Panes.killFromWindow st w id with
            | none => exact .refl _
            | some pair =>
              obtain ⟨_, _⟩ := pair
              exact .of_sessions (Panes.killFromWindow_sessions ran)

private theorem killMixed_dispositionGroups {g : Given} {st : State} {inv : Invocation}
    {cmd : Parse.Cmd} {target : Find.FindState} {w : Window} {id : Nat} {dispose : Dispose}
    (before : Live st) (guarded : g.guardGroupRenumber = true)
    (contract : DisposeContract (some dispose)) :
    DispositionGroups st (Panes.killMixed g st inv cmd target w id (some dispose)).state := by
  apply Panes.killMixed_property (DispositionGroups st) (.refl _) (fun same => .of_sessions same)
  simpa only [Panes.killPaneForGroups, Option.isSome_some, Bool.true_or, ite_true] using
    killPaneGrouped_dispositionGroups (inv := inv) (cmd := cmd) before guarded (some dispose) contract

theorem windowDisposition_killPane_accepts {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {raw : Step} (valid : Server.WellFormed full.state) (groups : GroupsOK full.state)
    (name : entryName cmd = bytes "kill-pane")
    (ran : windowDispositionStep params full inv cmd = some raw) :
    @decide _ (decideDispositionPublication full.state raw.state) = true := by
  apply windowDispositionStep_accepts_of_core valid ran
  let st := full.state
  let g := { givenForCommand params full inv cmd with guardGroupRenumber := true }
  let dispose := some (windowSessionDispose g params.deferWindowSizes)
  let args := Panes.paneRunArgs g st inv cmd
  have before := live_nil valid groups
  have contract : DisposeContract dispose := windowSessionDispose_contract g params.deferWindowSizes
  have spelling : Panes.textOf (entryName cmd) = "kill-pane" := by rw [name]; decide +kernel
  have paneName : Panes.textOf (Panes.entryName cmd) = "kill-pane" := by
    simpa only [panes_entryName_eq] using spelling
  have guard : dispositionInputGuard g st inv cmd = none := by simp [dispositionInputGuard, spelling]
  intro floating step picked
  change runWindowDispositionCore g st inv cmd params.deferWindowSizes floating = some step at picked
  cases floating
  · have eq : Panes.paneTransition g st inv cmd (Panes.killPaneGrouped dispose) = step := by
      simpa [runWindowDispositionCore, guard, spelling, dispose] using picked
    rw [← eq]
    apply paneTransition_disposition_accepts valid (by simp [Panes.isZoomToggle, paneName])
    have guarded : args.1.guardGroupRenumber = true := paneRunArgs_guardGroupRenumber g st inv cmd
    exact ⟨(killPaneGrouped_live args.1 inv args.2 valid groups (Or.inr guarded) dispose contract).1,
      killPaneGrouped_dispositionGroups before guarded dispose contract⟩
  · cases safe : floatingUnsafeReason g st inv cmd with
    | some reason =>
      have eq : Sessions.outside st reason = step := by
        simpa [runWindowDispositionCore, guard, safe, dispose] using picked
      rw [← eq]
      exact @decide_eq_true _ (decideDispositionPublication st st) ⟨valid, .refl _⟩
    | none =>
      have live : Panes.runFloatingUnchecked g st inv cmd dispose = some step := by
        simpa [runWindowDispositionCore, guard, safe, dispose] using picked
      have wf := (runFloatingUnchecked_wellFormed valid groups safe
        (dispose := dispose) (contract := contract) (safeDispose := fun _ _ => Or.inr rfl) live).1
      unfold Panes.runFloatingUnchecked at live
      obtain ⟨body, pickedBody, rfl⟩ := Option.map_eq_some_iff.mp live
      apply @decide_eq_true _ (decideDispositionPublication st _)
      refine ⟨wf, finishFloating_dispositionGroups _ ?_⟩
      have killed : ∀ target w id, DispositionGroups st
          (Panes.killMixed (Panes.floatingTargetGiven g st cmd) st inv cmd target w id dispose).state :=
        fun _ _ _ => killMixed_dispositionGroups before rfl contract
      simp [Panes.floatTransition, paneName, Bind.bind, Option.bind, Pure.pure] at pickedBody
      repeat' first
        | contradiction
        | (cases pickedBody; exact killed _ _ _)
        | dsimp only at pickedBody
        | split at pickedBody

end Tmuxspec.Server.Exec
