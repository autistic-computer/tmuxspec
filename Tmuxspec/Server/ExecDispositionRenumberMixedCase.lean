import Tmuxspec.Server.ExecDispositionRenumberFixtureThm

namespace Tmuxspec.Server.Exec.DispositionCases

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example : dispatch exclParams (withEarlierTransferVisit exclParams mixedAliases) {} transferArgv =
    .outside (bytes Groups.renumberFailure) := by
  rw [mixedAliases_checked, exclParams_rows]
  let full := withEarlierTransferVisit renumberParams (mixedAliasesFrom renumberParams renumberBoot)
  let cmd := (prepare full transferArgv).toOption.getD default
  let g := { givenForCommand renumberParams full {} cmd with guardGroupRenumber := true }
  let engine := Panes.floatingTargetGiven g full.state cmd
  let origin := Panes.zoomTarget engine full.state {} cmd 's' .pane { defaultMarked := true }
  let destination := Panes.zoomTarget engine full.state {} cmd 't' .pane
  let originPair := origin.getD ({}, default)
  let destinationPair := destination.getD ({}, default)
  let target := destinationPair.1
  let src := originPair.2
  let dst := destinationPair.2
  let sourcePane := originPair.1.pane >>= paneIn src
  let source := sourcePane.getD default
  let pane := target.pane.getD dst.focus.active
  let base := mixedTransferState engine full.state src dst
  let dest := mixedTransferDestination engine full.state dst
  let ref := ((dest.root.lookup pane).map fun (rect, _) =>
    Floating.dimension rect (Panes.axis cmd)).getD 0
  let parsedSize := Panes.splitSize engine base {} cmd target ref
  let size := (parsedSize.getD (.ok none)).toOption.getD none
  let split := dest.root.splitTiled pane full.state.nextPane (Panes.axis cmd) (Panes.has cmd 'b') size
  let root := split.getD dest.root
  have checks :
      parsedSize.any Except.isOk = true ∧ split.isSome = true ∧ (prepare full transferArgv).isOk = true ∧
      origin.isSome = true ∧ destination.isSome = true ∧ sourcePane.isSome = true ∧
      Panes.textOf (Panes.entryName cmd) = "join-pane" ∧ (src.floating.isNone && dst.floating.isNone) = false ∧
      Sessions.entryName cmd = bytes "join-pane" ∧ windowDispositionTarget renumberParams full {} cmd = some true ∧
      floatingUnsafeReason g full.state {} cmd = none ∧ src.id ≠ dst.id ∧ source.id ≠ pane ∧
      src.panes.length = 1 ∧ (mixedTransferWindow engine full.state src).id = src.id ∧
      (mixedTransferWindow engine full.state dst).id = dst.id ∧
      (mixedTransferWindow engine full.state src).panes = src.panes ∧
      ((Panes.floatLayoutOf engine full.state src).modal == some source.id ||
        (Panes.floatLayoutOf engine full.state dst).modal == some pane) = false ∧
      (mixedTransferDestination engine full.state dst).root.isFloat pane = false ∧ Panes.has cmd 'f' = false ∧
      (Panes.joinMixed engine full.state {} cmd target src dst source pane
        (some (windowSessionDispose engine renumberParams.deferWindowSizes))).status = .ok ∧
      (transferRenumberVisits engine base cmd target (mixedTransferWindow engine full.state src)
        (mixedTransferWindow engine full.state dst) source renumberParams.deferWindowSizes).findIdx?
        (fun (st, sid) => Groups.blockedRenumber engine st sid) = some 1 := by
    decide +kernel
  obtain ⟨sizeLive, splitLive, parsedOk, fromOk, toOk, sourceOk, spelling, mixed, name, routed, safe, distinct,
    different, last, plainSrc, plainDst, plainPanes, modal, tiled, whole, ok, found⟩ := checks
  have sizeFound : parsedSize = some (.ok size) := by
    cases selected : parsedSize with
    | none => simp [selected] at sizeLive
    | some result =>
      cases result with
      | error reason => simp [selected, Except.isOk, Except.toBool] at sizeLive
      | ok actual => simp [size, selected, Except.toOption]
  have splitFound : split = some root := by
    cases selected : split with
    | none => simp [selected] at splitLive
    | some tree => simp [root, selected]
  have parsed : prepare full transferArgv = .ok cmd := exceptValue default parsedOk
  have fromFound : origin = some originPair := optionValue _ fromOk
  have toFound : destination = some destinationPair := optionValue _ toOk
  have sourceFound : sourcePane = some source := optionValue _ sourceOk
  have hasFloating : ¬ (originPair.2.floating = none ∧ destinationPair.2.floating = none) := by
    intro both
    change (originPair.2.floating.isNone && destinationPair.2.floating.isNone) = false at mixed
    simp [both.1, both.2] at mixed
  have disposal : windowSessionDispose g renumberParams.deferWindowSizes =
      windowSessionDispose engine renumberParams.deferWindowSizes := windowSessionDispose_catalog rfl _
  have traversed : Panes.floatTransition g full.state {} cmd (some (windowSessionDispose g renumberParams.deferWindowSizes)) =
      some (Panes.joinMixed engine full.state {} cmd target src dst source pane
        (some (windowSessionDispose engine renumberParams.deferWindowSizes))) := by
    unfold Panes.floatTransition
    simp [spelling, show Panes.floatingTargetGiven g full.state cmd = engine from rfl,
      show Panes.zoomTarget engine full.state {} cmd 's' .pane { defaultMarked := true } = some originPair from fromFound,
      show Panes.zoomTarget engine full.state {} cmd 't' .pane = some destinationPair from toFound,
      show originPair.1.pane.bind (paneIn originPair.2) = some source from sourceFound,
      hasFloating, target, src, dst, pane, disposal, Bind.bind, Pure.pure]
  have iff := dispatch_mixedTransfer_renumber_iff (params := renumberParams) (full := full) (inv := {})
    (argv := transferArgv) (cmd := cmd) (g := g) (engine := engine)
    (target := target) (src := src) (dst := dst) (source := source) (id := pane) (size := size) (root := root)
    parsed (Or.inl name) routed rfl rfl safe traversed distinct different last plainSrc plainDst plainPanes
    modal tiled whole sizeFound splitFound ok
  obtain ⟨state, sid, first⟩ := firstBlockedAt engine
    (transferRenumberVisits engine base cmd target
      (mixedTransferWindow engine full.state src) (mixedTransferWindow engine full.state dst)
      source renumberParams.deferWindowSizes) 1 found
  exact iff.mpr ⟨1, state, sid, first⟩

end Tmuxspec.Server.Exec.DispositionCases
