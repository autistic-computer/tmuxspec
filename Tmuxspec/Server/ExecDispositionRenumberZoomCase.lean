import Tmuxspec.Server.ExecDispositionRenumberFixtureThm

namespace Tmuxspec.Server.Exec.DispositionCases

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example : dispatch exclParams (withEarlierTransferVisit exclParams zoomAliases) {} transferArgv =
    .outside (bytes Groups.renumberFailure) := by
  rw [zoomAliases_checked, exclParams_rows]
  let full := withEarlierTransferVisit renumberParams (zoomAliasesFrom renumberParams renumberBoot)
  let cmd := (prepare full transferArgv).toOption.getD default
  let g := { givenForCommand renumberParams full {} cmd with guardGroupRenumber := true }
  let prepared := Panes.paneRunArgs g full.state {} cmd
  let engine := prepared.1
  let args := prepared.2
  let targetResolution := resolveTarget engine full.state {} (Panes.flag args 't') .pane {}
  let target := resolvedValue targetResolution
  let sourceResolution := resolveTarget engine full.state {} (Panes.flag args 's') .pane { defaultMarked := true }
  let scope := resolvedValue sourceResolution
  let src := (Panes.targetWindow full.state scope).getD default
  let dst := (Panes.targetWindow full.state target).getD default
  let source := (scope.pane >>= paneIn src).getD default
  let pane := target.pane.getD dst.focus.active
  let ref := Panes.splitReference engine full.state dst args pane
  let parsedSize := Panes.splitSize engine full.state {} args target ref
  let size := (parsedSize.getD (.ok none)).toOption.getD none
  let split := ({ dst.layout with next := full.state.nextPane, paneOrder := some dst.layout.paneIds }).exec
    (Panes.splitCommand args pane size) (Panes.scrollbarExtra engine full.state dst)
  let layout := match split with
    | .done layout => layout
    | _ => dst.layout
  have checks :
      (prepare full transferArgv).isOk = true ∧ outcomeFound targetResolution = true ∧
      outcomeFound sourceResolution = true ∧ (Panes.targetWindow full.state scope).isSome = true ∧
      (Panes.targetWindow full.state target).isSome = true ∧ (scope.pane >>= paneIn src).isSome = true ∧
      target.pane.isSome = true ∧ parsedSize.any Except.isOk = true ∧
      (match split with | .done _ => true | _ => false) = true ∧
      (Sessions.entryName cmd == bytes "move-pane") = false ∧ (source.id == pane) = false ∧
      Panes.scrollbarExtraReady engine full.state dst pane = true ∧
      Panes.splitHasSpace engine full.state dst args pane = true ∧ Sessions.entryName cmd = bytes "join-pane" ∧
      windowDispositionTarget renumberParams full {} cmd = some false ∧
      (Panes.zoomPlan (Panes.zoomTargetGiven g full.state cmd) full.state {} cmd).suppress = false ∧
      src.id ≠ dst.id ∧ src.panes.length = 1 ∧
      transferRemovalFinishes engine full.state args target src dst source renumberParams.deferWindowSizes = true ∧
      (transferRenumberVisits engine full.state args target src dst source renumberParams.deferWindowSizes).findIdx?
        (fun (st, sid) => Groups.blockedRenumber engine st sid) = some 1 := by
    decide +kernel
  obtain ⟨parsedOk, targetOk, scopeOk, srcOk, dstOk, sourceOk, paneOk, sizeLive, splitLive, normalName, different,
    sbReady, space, name, routed, normal, distinct, last, finishes, found⟩ := checks
  have parsed : prepare full transferArgv = .ok cmd := exceptValue default parsedOk
  have targetFound : targetResolution = .found target := outcomeFound_value targetOk
  have scopeFound : sourceResolution = .found scope := outcomeFound_value scopeOk
  have srcFound : Panes.targetWindow full.state scope = some src :=
    optionValue (x := Panes.targetWindow full.state scope) default srcOk
  have dstFound : Panes.targetWindow full.state target = some dst :=
    optionValue (x := Panes.targetWindow full.state target) default dstOk
  have sourceFound : (scope.pane >>= paneIn src) = some source :=
    optionValue (x := scope.pane >>= paneIn src) default sourceOk
  have paneFound : target.pane = some pane := optionValue (x := target.pane) dst.focus.active paneOk
  have sizeFound : parsedSize = some (.ok size) := by
    cases picked : parsedSize with
    | none => simp [picked] at sizeLive
    | some result =>
      cases result with
      | error reason => simp [picked, Except.isOk, Except.toBool] at sizeLive
      | ok value => simp [size, picked, Except.toOption]
  have splitFound : split = .done layout := by
    cases picked : split with
    | done after => simp [layout, picked]
    | undefined | noop =>
      rw [picked] at splitLive
      cases splitLive
  have disposal : windowSessionDispose g renumberParams.deferWindowSizes =
      windowSessionDispose engine renumberParams.deferWindowSizes := by
    apply windowSessionDispose_catalog
    change g.catalog = (Panes.paneRunArgs g full.state {} cmd).1.catalog
    unfold Panes.paneRunArgs
    split
    · rfl
    · split <;> rfl
  have placement : Panes.joinOrMoveGrouped (Sessions.entryName cmd == bytes "move-pane")
        (some (windowSessionDispose engine renumberParams.deferWindowSizes)) engine full.state {} args =
      Panes.transferPaneGrouped engine full.state args target src dst source pane layout
        (some (windowSessionDispose engine renumberParams.deferWindowSizes)) := by
    simp only [Panes.joinOrMoveGrouped, Panes.withWindow, Panes.withTarget, normalName, Bool.false_and,
      Bool.false_eq_true, ite_false, show resolveTarget _ _ _ (Panes.flag args 't') _ _ = _ from targetFound,
      show resolveTarget _ _ _ (Panes.flag args 's') _ _ = _ from scopeFound, srcFound, dstFound, sourceFound,
      paneFound, different, sbReady, space, Bool.not_true, Id.run, Pure.pure]
    simp only [show Panes.splitSize engine full.state {} args target
        (Panes.splitReference engine full.state dst args pane) = some (.ok size) from sizeFound,
      show ({ dst.layout with next := full.state.nextPane, paneOrder := some dst.layout.paneIds }).exec
        (Panes.splitCommand args pane size) (Panes.scrollbarExtra engine full.state dst) = .done layout from splitFound]
  have iff := dispatch_zoomedTransfer_renumber_iff (params := renumberParams) (full := full) (inv := {})
    (argv := transferArgv) (cmd := cmd) (engine := engine) (args := args)
    (target := target) (src := src) (dst := dst) (source := source) (targetPane := pane) (layout := layout)
    parsed (Or.inl name) routed rfl disposal placement normal distinct last finishes
  obtain ⟨state, sid, first⟩ := firstBlockedAt engine
    (transferRenumberVisits engine full.state args target src dst source renumberParams.deferWindowSizes)
    1 found
  exact iff.mpr ⟨1, state, sid, first⟩

end Tmuxspec.Server.Exec.DispositionCases
