import Tmuxspec.Server.ExecDispositionTraceFixtureThm

namespace Tmuxspec.Server.Exec.DispositionCases

open Parse (bytes)
open ExclusionFixtures

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example :
    let full := transferAliases
    let cmd := (prepare full transferArgv).toOption.getD default
    let g := { givenForCommand exclParams full {} cmd with guardGroupRenumber := true }
    let target := match resolveTarget g full.state {} (Panes.flag cmd 't') .pane {} with
      | .found t => t
      | _ => {}
    let src := (windowById full.state 3).getD default
    let dst := (windowById full.state 4).getD default
    let pane := target.pane.getD dst.focus.active
    let size := ((Panes.splitSize g full.state {} cmd target (Panes.splitReference g full.state dst cmd pane)).getD
      (.ok none)).toOption.getD none
    let layout := match ({ dst.layout with next := full.state.nextPane, paneOrder := some dst.layout.paneIds }).exec
      (Panes.splitCommand cmd pane size) with
      | .done after => after
      | _ => dst.layout
    let raw := Panes.transferPaneGrouped g full.state cmd target src dst src.panes.head! pane layout
      (some (windowSessionDispose g false))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  rw [transferAliases_checked, exclParams_rows]
  dsimp only
  let full := transferAliasesFrom renumberParams renumberBoot
  let src := (windowById full.state 3).getD default
  let dst := (windowById full.state 4).getD default
  have checks :
      @decide _ (decideClients full.state) = true ∧
      src.id ≠ dst.id ∧
      src.panes.length = 1 := by
    decide +kernel
  exact transferPaneGrouped_last_rawClientsWF _ _ _ _ _ _ _ _ _ false
    (@of_decide_eq_true _ (decideClients _) checks.1) checks.2.1 checks.2.2

example :
    let full := mixedAliases
    let cmd := (prepare full transferArgv).toOption.getD default
    let g := { givenForCommand exclParams full {} cmd with guardGroupRenumber := true }
    let engine := Panes.floatingTargetGiven g full.state cmd
    let target := ((Panes.zoomTarget engine full.state {} cmd 't' .pane).getD ({}, default)).1
    let src := (windowById full.state 3).getD default
    let dst := (windowById full.state 4).getD default
    let id := target.pane.getD dst.focus.active
    let raw := Panes.joinMixed engine full.state {} cmd target src dst src.panes.head! id
      (some (windowSessionDispose engine false))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  rw [mixedAliases_checked, exclParams_rows]
  dsimp only
  let full := mixedAliasesFrom renumberParams renumberBoot
  let cmd := (prepare full transferArgv).toOption.getD default
  let g := { givenForCommand renumberParams full {} cmd with guardGroupRenumber := true }
  let engine := Panes.floatingTargetGiven g full.state cmd
  let target := ((Panes.zoomTarget engine full.state {} cmd 't' .pane).getD ({}, default)).1
  let src := (windowById full.state 3).getD default
  let dst := (windowById full.state 4).getD default
  let id := target.pane.getD dst.focus.active
  have checks :
      @decide _ (decideClients full.state) = true ∧
      src.id ≠ dst.id ∧
      src.panes.head!.id ≠ id ∧
      (mixedTransferWindow engine full.state src).id ≠ (mixedTransferWindow engine full.state dst).id ∧
      (mixedTransferWindow engine full.state src).panes.length = 1 := by
    decide +kernel
  exact joinMixed_last_rawClientsWF _ _ _ _ _ _ _ _ _ false
    (@of_decide_eq_true _ (decideClients _) checks.1) checks.2.1 checks.2.2.1 checks.2.2.2.1 checks.2.2.2.2

end Tmuxspec.Server.Exec.DispositionCases
