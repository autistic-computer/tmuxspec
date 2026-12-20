import Tmuxspec.Server.ExecDispositionTraceFixtureThm

namespace Tmuxspec.Server.Exec.DispositionCases

open Parse (bytes)
open ExclusionFixtures

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example :
    [["kill-window", "-t", "other:0"],
      ["unlink-window", "-k", "-t", "other:0"],
      ["move-window", "-s", "other:0", "-t", "main:1"],
      ["kill-pane", "-t", "other:0.0"],
      ["break-pane", "-d", "-s", "other:0.0", "-t", "main:1"],
      ["join-pane", "-d", "-s", "other:0.0", "-t", "main:0.0"],
      ["move-pane", "-d", "-s", "other:0.0", "-t", "main:0.0"]].all (fun argv =>
      let cmd := (prepare moving (argv.map bytes)).toOption.getD default
      (windowDispositionStep exclParams moving {} cmd).any fun raw =>
        raw.status == .ok && @decide _ (decideClients raw.state)) = true := by
  rw [moving_checked, exclParams_rows]
  decide +kernel

example :
    let full := stepWith exclParams aliasHistory ["link-window", "-d", "-s", "other:0", "-t", "main:1"]
    let argv := ["kill-window", "-a", "-t", "main:0"].map bytes
    let cmd := (prepare full argv).toOption.getD default
    let owner := (sessionById full.state 0).getD default
    Sessions.Outcomes (Sessions.killGroupedAll guarded full.state {} cmd owner 0
        (dispose := some (windowSessionDispose guarded false)))
      (fun raw => Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state)
      (fun _ => True) := by
  dsimp only
  have before : Clients.ClientsWF
      (stepWith exclParams aliasHistory ["link-window", "-d", "-s", "other:0", "-t", "main:1"]).state := by
    rw [aliasHistory_checked, exclParams_rows]
    exact @of_decide_eq_true _ (decideClients _) (by decide +kernel)
  exact (killGroupedAll_rawClientsWF _ _ _ _ _ _ false before).mono
    (fun _ wf => wf) (fun _ _ => trivial)

example : ∃ raw, windowDispositionStep exclParams victims {} killCmd = some raw ∧
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  rw [victims_checked, killCmd_checked, exclParams_rows]
  let full := victimsFrom renumberParams renumberBoot
  let cmd := killCmdFrom renumberParams renumberBoot
  let g := { givenForCommand renumberParams full {} cmd with guardGroupRenumber := true }
  let resolved := Sessions.resolve g full.state {} (Sessions.flag cmd 't') .window
  let target := resolved.toOption.getD {}
  have checks :
      resolved.toOption.isSome = true ∧
      (windowDispositionStep renumberParams full {} cmd).isSome = true ∧
      @decide _ (decideClients full.state) = true ∧
      Sessions.entryName cmd = bytes "kill-window" ∧
      windowDispositionTarget renumberParams full {} cmd = some false ∧
      target.window = some 1 ∧
      Sessions.has cmd 'a' = false ∧
      Sessions.has cmd 'f' = false := by
    decide +kernel
  obtain ⟨resolvedLive, stepLive, beforeOk, name, routed, wid, noAll, noFilter⟩ := checks
  have found : resolved = .ok target := by
    cases output : resolved with
    | error reason => simp [output, Except.toOption] at resolvedLive
    | ok t => simp [target, output, Except.toOption]
  obtain ⟨raw, ran⟩ := Option.isSome_iff_exists.mp stepLive
  have before : Clients.ClientsWF full.state := @of_decide_eq_true _ (decideClients _) beforeOk
  exact ⟨raw, ran, windowDispositionStep_singleKill_rawClientsWF before name routed found (wid := 1)
    wid noAll noFilter ran⟩

example : ∃ raw result,
    windowDispositionStep exclParams dispositionPeers {} killCmd = some raw ∧
    publishDisposition dispositionPeers raw = .step result ∧
    result.full.state = raw.state ∧ Clients.ClientsWF raw.state := by
  have before := clientsBeforeRemoval
  rw [dispositionPeers_checked] at before
  rw [dispositionPeers_checked, killCmd_checked, exclParams_rows]
  let full := dispositionPeersFrom renumberParams renumberBoot
  let cmd := killCmdFrom renumberParams renumberBoot
  let requested := windowDispositionStep renumberParams full {} cmd
  have checks :
      requested.any (fun raw => match publishDisposition full raw with
        | .step _ => true
        | _ => false) = true ∧
      requested.isSome = true ∧
      Sessions.entryName cmd = bytes "kill-window" := by
    decide +kernel
  obtain ⟨publishes, stepLive, name⟩ := checks
  obtain ⟨raw, ran⟩ := Option.isSome_iff_exists.mp stepLive
  rw [ran] at publishes
  cases published : publishDisposition full raw with
  | outside _ | rejected _ => simp [published] at publishes
  | step result =>
    exact ⟨raw, result, ran, published,
      windowDisposition_killOrUnlink_eq_raw before (Or.inl name) ran published⟩

example :
    let cmd := (prepare dispositionPeers (["kill-pane", "-t", "other:0.0"].map bytes)).toOption.getD default
    let raw := Panes.paneTransition guarded dispositionPeers.state {} cmd
      (Panes.killPaneGrouped (some (windowSessionDispose guarded false)))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  have before := clientsBeforeRemoval
  rw [dispositionPeers_checked] at before
  rw [dispositionPeers_checked, guarded_checked]
  let full := dispositionPeersFrom renumberParams renumberBoot
  let g := guardedFrom renumberParams renumberBoot
  let cmd := (prepare full (["kill-pane", "-t", "other:0.0"].map bytes)).toOption.getD default
  let res := resolveTarget g full.state {} (Panes.flag cmd 't') .pane {}
  let target := resolvedValue res
  let w := (Panes.targetWindow full.state target).getD default
  let id := target.pane.getD 0
  have checks :
      (match res with | .found _ => true | _ => false) = true ∧
      (Panes.targetWindow full.state target).isSome = true ∧
      target.pane = some id ∧
      (paneIn w id).isSome = true ∧
      w.panes.length = 1 ∧
      Panes.has cmd 'a' = false ∧
      Panes.has cmd 'f' = false ∧
      Panes.zoomFastPath full.state cmd = true ∧
      Panes.isZoomToggle cmd = false := by
    decide +kernel
  obtain ⟨resOk, winOk, paneEq, live, last, noAll, noFilter, fast, ordinary⟩ := checks
  have found : res = .found target := resolveValue (result := res) resOk
  have window : Panes.targetWindow full.state target = some w :=
    optionValue (x := Panes.targetWindow full.state target) default winOk
  have valid := killPaneGrouped_rawClientsWF g full.state {} cmd (target := target) (w := w) (id := id)
    false before found window paneEq live last noAll noFilter
  have args : Panes.paneRunArgs g full.state {} cmd = (g, cmd) := by
    simp only [Panes.paneRunArgs, fast, ite_true]
  exact paneTransition_disposition_rawClientsWF (g := g) (inv := {}) (cmd := cmd)
    (execute := Panes.killPaneGrouped (some (windowSessionDispose g false)))
    before ordinary (by rw [args]; exact valid.1)

example :
    let cmd := (prepare dispositionPeers (["unlink-window", "-k", "-t", "other:0"].map bytes)).toOption.getD default
    let raw := Sessions.unlinkGroupedWindow guarded dispositionPeers.state {} cmd
      (dispose := some (windowSessionDispose guarded false))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  have before := clientsBeforeRemoval
  rw [dispositionPeers_checked] at before
  rw [dispositionPeers_checked, guarded_checked]
  let full := dispositionPeersFrom renumberParams renumberBoot
  let g := guardedFrom renumberParams renumberBoot
  let cmd := (prepare full (["unlink-window", "-k", "-t", "other:0"].map bytes)).toOption.getD default
  let res := Sessions.resolve g full.state {} (Sessions.flag cmd 't') .window
  let target := res.toOption.getD {}
  let sRes := Sessions.resolvedSession full.state target
  let s := sRes.toOption.getD default
  let lRes := Sessions.resolvedLink full.state s target
  let l := lRes.toOption.getD default
  have checks :
      res.isOk = true ∧
      sRes.isOk = true ∧
      lRes.isOk = true ∧
      (!Sessions.has cmd 'k' && Sessions.linkCount full.state l.window == (Groups.peers full.state s).length) = false ∧
      s.links.length = 1 := by
    decide +kernel
  obtain ⟨resOk, sOk, lOk, allowed, last⟩ := checks
  have targeted : res = .ok target := exceptValue (x := res) {} resOk
  have session : sRes = .ok s := exceptValue (x := sRes) default sOk
  have link : lRes = .ok l := exceptValue (x := lRes) default lOk
  exact unlinkGroupedWindow_last_rawClientsWF g full.state {} cmd
    (target := target) (s := s) (link := l) false before
    targeted session link allowed last

example :
    let cmd := (prepare dispositionPeers (["unlink-window", "-k", "-t", "other:0"].map bytes)).toOption.getD default
    let raw := Sessions.unlinkGroupedWindow guarded dispositionPeers.state {} cmd
      (dispose := some (windowSessionDispose guarded false))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state :=
  unlinkGroupedWindow_rawClientsWF guarded _ {} _ false clientsBeforeRemoval

example :
    let st := dispositionPeers.state
    let cmd := (prepare dispositionPeers
      (["break-pane", "-d", "-s", "other:0.0", "-t", "main:1"].map bytes)).toOption.getD default
    let src := (sessionById st 1).getD default
    let dst := (sessionById st 0).getD default
    let w := (windowById st 1).getD default
    let raw := Panes.breakExistingGrouped guarded st st {} cmd src dst 0 1 w w.panes.head! none
      (some (windowSessionDispose guarded false))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  let st := dispositionPeers.state
  let dst := (sessionById st 0).getD default
  have found : sessionById st 0 = some dst := by
    change sessionById dispositionPeers.state 0 = some ((sessionById dispositionPeers.state 0).getD default)
    rw [dispositionPeers_checked]
    decide +kernel
  exact breakExistingGrouped_rawClientsWF _ _ _ _ _ _ _ _ _ _ _ none false clientsBeforeRemoval
    clientsBeforeRemoval (Sessions.session_lookup found).1

example :
    let st := dispositionPeers.state
    let cmd := (prepare dispositionPeers
      (["move-window", "-s", "other:0", "-t", "main:1"].map bytes)).toOption.getD default
    let raw := Sessions.relocateGroupedWindow guarded st {} cmd true
      (dispose := some (windowSessionDispose guarded false))
    Clients.ClientsWF raw.state ∧ Clients.finishDisposition raw.state = raw.state := by
  have before := clientsBeforeRemoval
  rw [dispositionPeers_checked] at before
  rw [dispositionPeers_checked, guarded_checked]
  let full := dispositionPeersFrom renumberParams renumberBoot
  let st := full.state
  let g := guardedFrom renumberParams renumberBoot
  let cmd := (prepare full (["move-window", "-s", "other:0", "-t", "main:1"].map bytes)).toOption.getD default
  let sourceResult := Sessions.resolve g st {} (Sessions.flag cmd 's') .window
  let targetResult := Sessions.resolve g st {} (Sessions.flag cmd 't') .window { windowIndex := true }
  let source := sourceResult.toOption.getD {}
  let target := targetResult.toOption.getD {}
  let srcResult := Sessions.resolvedSession st source
  let dstResult := Sessions.resolvedSession st target
  let src := srcResult.toOption.getD default
  let dst := dstResult.toOption.getD default
  let linkResult := Sessions.resolvedLink st src source
  let link := linkResult.toOption.getD default
  have checks :
      dstResult.isOk = true ∧
      sourceResult.isOk = true ∧
      srcResult.isOk = true ∧
      linkResult.isOk = true ∧
      targetResult.isOk = true ∧
      (Sessions.has cmd 'a' || Sessions.has cmd 'b') = false ∧
      Sessions.has cmd 'r' = false ∧
      Sessions.has cmd 's' = true := by
    decide +kernel
  obtain ⟨dstOk, srcResOk, srcOk, linkOk, tgtOk, noShuffle, noRenumber, hasSource⟩ := checks
  have found : Sessions.resolvedSession st target = .ok dst := exceptValue (x := dstResult) default dstOk
  have live := Sessions.resolvedSession_outcomes st target
  rw [found] at live
  exact relocateGroupedWindow_plain_rawClientsWF g st {} cmd source target src dst link false
    before (exceptValue (x := sourceResult) {} srcResOk)
    (exceptValue (x := srcResult) default srcOk)
    (exceptValue (x := linkResult) default linkOk)
    (exceptValue (x := targetResult) {} tgtOk) found live
    noShuffle noRenumber hasSource

end Tmuxspec.Server.Exec.DispositionCases
