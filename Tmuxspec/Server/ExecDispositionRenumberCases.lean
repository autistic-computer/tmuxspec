import Tmuxspec.Server.ExecDispositionRenumberFixtureThm

namespace Tmuxspec.Server.Exec.DispositionCases

open Parse (bytes)
open ExclusionFixtures

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example :
    let full := mixedAliases
    let cmd := (prepare full transferArgv).toOption.getD default
    let g := { givenForCommand exclParams full {} cmd with guardGroupRenumber := true }
    let engine := Panes.floatingTargetGiven g full.state cmd
    let target := ((Panes.zoomTarget engine full.state {} cmd 't' .pane).getD ({}, default)).1
    let src := (windowById full.state 3).getD default
    let dst := (windowById full.state 4).getD default
    (windowDispositionTarget exclParams full {} cmd = some true) ∧
      transferRenumberInput engine (mixedTransferState engine full.state src dst) cmd target
        (mixedTransferWindow engine full.state src) (mixedTransferWindow engine full.state dst)
        src.panes.head! false = true ∧
      (match dispatch exclParams full {} transferArgv with
      | .outside reason => reason == bytes Groups.renumberFailure
      | _ => false) = true := by
  rw [mixedAliases_checked, exclParams_rows]
  decide +kernel

example :
    let full := zoomAliases
    let cmd := (prepare full transferArgv).toOption.getD default
    let g := { givenForCommand exclParams full {} cmd with guardGroupRenumber := true }
    let (engine, args) := Panes.paneRunArgs g full.state {} cmd
    let target := match resolveTarget engine full.state {} (Panes.flag args 't') .pane {} with
      | .found t => t
      | _ => {}
    let src := (windowById full.state 3).getD default
    let dst := (windowById full.state 4).getD default
    Panes.zoomFastPath full.state cmd = false ∧
      windowDispositionTarget exclParams full {} cmd = some false ∧
      transferRenumberInput engine full.state args target src dst src.panes.head! false = true ∧
      (match dispatch exclParams full {} transferArgv with
      | .outside reason => reason == bytes Groups.renumberFailure
      | _ => false) = true := by
  rw [zoomAliases_checked, exclParams_rows]
  decide +kernel

example :
    let full := [["link-window", "-d", "-s", "other:0", "-t", "main:1"],
      ["new-session", "-d", "-s", "aaa"]].foldl (stepWith exclParams) aliasHistory
    let argv := ["kill-window", "-a", "-t", "main:0"].map bytes
    let cmd := (prepare full argv).toOption.getD default
    let g := { givenForCommand exclParams full {} cmd with guardGroupRenumber := true }
    let owner := (sessionById full.state 0).getD default
    let removed := bulkWindowLinkRemovals g full.state {} cmd owner 0 exclParams.deferWindowSizes
    let projected := removed.toOption.getD full.state
    dispatch exclParams full {} argv = .outside (bytes Groups.renumberFailure) ∧
      FirstBlockedRekey g (projected.sessions.map fun s => (projected, s.id)) 1 projected 2 := by
  rw [aliasHistory_checked, exclParams_rows]
  dsimp only
  let full := [["link-window", "-d", "-s", "other:0", "-t", "main:1"],
    ["new-session", "-d", "-s", "aaa"]].foldl (stepWith renumberParams) (aliasHistoryFrom renumberParams renumberBoot)
  let argv := ["kill-window", "-a", "-t", "main:0"].map bytes
  let cmd := (prepare full argv).toOption.getD default
  let g := { givenForCommand renumberParams full {} cmd with guardGroupRenumber := true }
  let resolved := Sessions.resolve g full.state {} (Sessions.flag cmd 't') .window
  let target := resolved.toOption.getD {}
  let owner := (sessionById full.state 0).getD default
  let removed := bulkWindowLinkRemovals g full.state {} cmd owner 0 renumberParams.deferWindowSizes
  let projected := removed.toOption.getD full.state
  let visits := projected.sessions.map fun s => (projected, s.id)
  have checks :
      visits.findIdx? (fun (st, sid) => Groups.blockedRenumber g st sid) = some 1 ∧
      (projected.sessions.map Session.id)[1]? = some 2 ∧ resolved.isOk = true ∧ target.session = some 0 ∧
      (sessionById full.state 0).isSome = true ∧ removed.isOk = true ∧ (prepare full argv).isOk = true ∧
      Sessions.entryName cmd = bytes "kill-window" ∧ windowDispositionTarget renumberParams full {} cmd = some false ∧
      Sessions.has cmd 'a' = true ∧ target.window = some 0 ∧ owner.links.length ≠ 1 := by
    decide +kernel
  obtain ⟨found, atIndex, resolvedLive, sessionId, ownerLive, removedLive, parsedOk, name, targeted, all, window,
    links⟩ := checks
  have first : FirstBlockedRekey g visits 1 projected 2 := by
    obtain ⟨bound, hit, clear⟩ := List.findIdx?_eq_some_iff_getElem.mp found
    have sid := (List.getElem?_eq_some_iff.mp atIndex).2
    simp only [List.getElem_map] at sid
    have entry : visits[1] = (projected, 2) := by
      change (projected.sessions.map fun s => (projected, s.id))[1] = _
      rw [List.getElem_map, sid]
    refine ⟨bound, entry, ?_, fun earlier before => Bool.eq_false_iff.mpr (clear earlier before)⟩
    change Groups.blockedRenumber g visits[1].1 visits[1].2 = true at hit
    rwa [entry] at hit
  have resolvedOk : resolved = .ok target := exceptValue (x := resolved) {} resolvedLive
  have ownerFound : sessionById full.state 0 = some owner :=
    optionValue (x := sessionById full.state 0) default ownerLive
  have sessionOk : Sessions.resolvedSession full.state target = .ok owner := by
    simp only [Sessions.resolvedSession, sessionId, Option.bind_some, ownerFound, Sessions.require]
  have removals : removed = .ok projected := exceptValue (x := removed) full.state removedLive
  refine ⟨?_, first⟩
  exact (dispatch_killWindowAll_renumber_iff (params := renumberParams) (full := full) (inv := {})
    (argv := argv) (cmd := cmd) (target := target) (wid := 0)
    (exceptValue (x := prepare full argv) default parsedOk)
    name targeted all resolvedOk window sessionOk removals).mpr ⟨links, 1, 2, first⟩

end Tmuxspec.Server.Exec.DispositionCases
