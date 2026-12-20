import Tmuxspec.Server.ExecDispositionThm
import Tmuxspec.Server.ExecDispositionRenumberThm
import Tmuxspec.Server.ExecCoverageExclusionsBase

namespace Tmuxspec.Server.Exec.DispositionCases

open Parse (bytes)
open ExclusionFixtures

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def victims : Full := addClientWith exclClientOnOther "keeper" (some 0)

def moving : Full := stepWith exclParams victims ["set-option", "-t", "other", "detach-on-destroy", "off"]

def killArgv : List Bytes := ["kill-window", "-t", "other:0"].map bytes

def killCmd : Parse.Cmd := (prepare victims killArgv).toOption.getD default

def guarded : Given := { givenForCommand exclParams victims {} killCmd with guardGroupRenumber := true }

def candidate : Session := (sessionById victims.state 1).getD default

private theorem candidateFound : sessionById victims.state 1 = some candidate := by decide +kernel

def aliasHistory : Full :=
  [["new-session", "-d", "-s", "alias"],
    ["link-window", "-d", "-s", "alias:0", "-t", "alias:3"],
    ["select-window", "-t", "alias:3"],
    ["new-window", "-t", "alias:5"],
    ["set-option", "-t", "alias", "renumber-windows", "on"]].foldl (stepWith exclParams) victims

example :
    let full := stepWith exclParams aliasHistory ["link-window", "-dk", "-s", "alias:0", "-t", "other:0"]
    Groups.blockedRenumber guarded full.state 2 = true ∧
    singleWindowRenumberInput guarded full.state 2 false = false ∧
    (match dispatch exclParams full {} killArgv with
    | .step result => result.status == .ok &&
        (sessionById result.full.state 2).any (fun s => s.links.map Winlink.index == [0])
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

example :
    let full := [["new-window", "-d", "-t", "alias:6"],
      ["link-window", "-dk", "-s", "alias:6", "-t", "other:0"],
      ["set-option", "-t", "alias", "base-index", "2147483645"]].foldl (stepWith exclParams) aliasHistory
    full.state.sessions.all (fun s => !Groups.blockedRenumber guarded full.state s.id) = true ∧
    singleWindowRenumberInput guarded full.state 4 false = true ∧
    [killArgv, ["kill-pane", "-t", "other:0.0"].map bytes].all (fun argv =>
      match dispatch exclParams full {} argv with
      | .outside reason => reason == bytes Groups.renumberFailure
      | .step _ | .rejected _ => false) = true := by
  decide +kernel

example :
    let full := [["new-session", "-d", "-s", "peer", "-t", "main"],
      ["set-option", "-t", "peer", "base-index", "7"],
      ["set-option", "-t", "peer", "renumber-windows", "on"],
      ["link-window", "-d", "-s", "other:0", "-t", "main:1"]].foldl (stepWith exclParams) victims
    singleWindowRenumberInput guarded full.state 1 false = false ∧
    (match dispatch exclParams full {} killArgv with
    | .step result => result.status == .ok && Groups.blockedRenumber guarded result.full.state 2
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

example :
    let full := stepWith exclParams aliasHistory ["link-window", "-d", "-s", "other:0", "-t", "main:1"]
    let argv := ["kill-window", "-a", "-t", "main:0"].map bytes
    let cmd := (prepare full argv).toOption.getD default
    let owner := (sessionById full.state 0).getD default
    ((bulkWindowLinkRemovals guarded full.state {} cmd owner 0 false).toOption.any fun post =>
      post.sessions.any fun visit => Groups.blockedRenumber guarded post visit.id) = true ∧
    (match dispatch exclParams full {} argv with
    | .outside reason => reason == bytes Groups.renumberFailure
    | .step _ | .rejected _ => false) = true := by
  decide +kernel

example :
    let full := [["new-window", "-d", "-t", "alias:6"],
      ["link-window", "-dk", "-s", "alias:5", "-t", "other:0"]].foldl (stepWith exclParams) aliasHistory
    let argv := ["join-pane", "-s", "other:0.0", "-t", "alias:6.0"].map bytes
    let cmd := (prepare full argv).toOption.getD default
    let g := { givenForCommand exclParams full {} cmd with guardGroupRenumber := true }
    let target := match resolveTarget g full.state {} (Panes.flag cmd 't') .pane {} with
      | .found target => target
      | _ => {}
    let src := (windowById full.state 3).getD default
    let dst := (windowById full.state 4).getD default
    singleWindowRenumberInput guarded full.state 3 false = false ∧
    transferRenumberInput g full.state cmd target src dst src.panes.head! false = true ∧
    [argv, ["move-pane", "-s", "other:0.0", "-t", "alias:6.0"].map bytes].all (fun argv =>
      match dispatch exclParams full {} argv with
      | .outside reason => reason == bytes Groups.renumberFailure
      | .step _ | .rejected _ => false) = true := by
  decide +kernel

example :
    dispositionRenumberSafe guarded aliasHistory.state = false ∧
    Groups.blockedRenumber guarded aliasHistory.state 2 = true ∧
    (match dispatch exclParams aliasHistory {} killArgv with
    | .step result => result.status == .ok && result.full.state.sessions.map Session.id == [2, 0] &&
        result.full.state.clients.map Client.session == [some 0] && result.controlOutput == [(0, bytes "%exit")]
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

example :
    ∃ s, sessionById aliasHistory.state 2 = some s ∧
      Sessions.optionNumber guarded aliasHistory.state (.session 2) "renumber-windows" ≠ 0 ∧
      ∃ p ∈ Groups.peers aliasHistory.state s, Sessions.renumberCollision guarded aliasHistory.state p = true ∨
        Sessions.baseIndex guarded aliasHistory.state p ≠ Sessions.baseIndex guarded aliasHistory.state s :=
  dispositionInputGuard_renumber (by decide +kernel)

example :
    let full := [["new-window", "-d", "-t", "alias:6"],
      ["link-window", "-dk", "-s", "alias:6", "-t", "other:0"]].foldl (stepWith exclParams) aliasHistory
    (match dispatch exclParams full {} killArgv with
    | .outside reason => reason == bytes "disposition renumber collision"
    | .step _ | .rejected _ => false) = true := by
  decide +kernel

example :
    let full := [["new-session", "-d", "-s", "peer", "-t", "main"],
      ["set-option", "-t", "peer", "base-index", "7"],
      ["set-option", "-t", "main", "renumber-windows", "on"],
      ["link-window", "-d", "-s", "other:0", "-t", "main:1"]].foldl (stepWith exclParams) victims
    (match dispatch exclParams full {} killArgv with
    | .outside reason => reason == bytes "disposition renumber collision"
    | .step _ | .rejected _ => false) = true := by
  decide +kernel

private theorem intact : Panes.GroupStateWF victims.state :=
  @of_decide_eq_true _ (decideDispositionState _) (by decide +kernel)

private theorem live : Groups.Live victims.state := Groups.live_nil intact.1 intact.2.1

private def dst : Window := (windowById victims.state 0).getD default
private def src : Window := (windowById victims.state 1).getD default
private def source : Pane := src.panes.head!

example :
    let window := { src with floating := some (Panes.floatLayoutOf guarded victims.state src) }
    let full := { victims with state := replaceWindow victims.state window }
    let argv := ["kill-pane", "-t", "other:0.0"].map bytes
    let cmd := (prepare full argv).toOption.getD default
    windowDispositionTarget exclParams full {} cmd = some true ∧
    singleWindowRenumberInput guarded full.state 1 false = false ∧
    (match dispatch exclParams full {} argv with
    | .step result => result.status == .ok && result.controlOutput == [(0, bytes "%exit")]
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

private theorem hasDst : dst ∈ victims.state.windows := by
  have found : (windowById victims.state 0).isSome := by decide +kernel
  exact List.mem_of_find?_eq_some (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp found) default).symm

private theorem hasSrc : src ∈ victims.state.windows := by
  have found : (windowById victims.state 1).isSome := by decide +kernel
  exact List.mem_of_find?_eq_some (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp found) default).symm

private theorem hasSource : source ∈ src.panes := by decide +kernel

private def transferred : Layout :=
  { Layout.init 80 24 with root := .node .lr 80 24 [.pane 2 39 24, .pane 0 40 24], next := 3 }

example : Server.WellFormed (Panes.transferPaneGrouped guarded victims.state killCmd {} src dst source 0 transferred).state :=
  (transferPaneGrouped_live_of_perm guarded killCmd {} intact.1 intact.2.1 hasSrc hasDst hasSource
    (by decide +kernel) (fun _ _ => Or.inr rfl)).1

example : Server.WellFormed (Panes.transferPaneForGroups guarded victims.state killCmd {} src dst source 0 transferred).state :=
  (transferPaneForGroups_live_of_perm guarded killCmd {} intact.1 intact.2.1 hasSrc hasDst hasSource
    (by decide +kernel) (safe := fun _ _ _ => Or.inr rfl)).1

example : Server.WellFormed (Panes.killPaneGrouped none guarded victims.state {} killCmd).state :=
  (killPaneGrouped_live guarded {} killCmd intact.1 intact.2.1 (Or.inr rfl)).1

example : Server.WellFormed (Panes.joinMixed guarded victims.state {} killCmd {} src dst source 0).state :=
  (joinMixed_live_of_guard guarded {} killCmd {} intact.1 intact.2.1 hasSrc hasDst hasSource
    (guardId := fun _ _ _ => by decide +kernel) (guardRen := fun _ _ _ _ _ => Or.inr rfl)).1

example : Server.WellFormed (Panes.killMixed guarded victims.state {} killCmd {} src 1).state :=
  (killMixed_live_of_guard guarded {} killCmd {} 1 intact.1 intact.2.1 hasSrc
    (guardOne := fun _ _ _ => Or.inr rfl) (guardAll := fun _ _ _ => by decide +kernel)).1

private def floatingCmd : Parse.Cmd := (prepare victims
  (["new-pane", "-d", "-t", "%0", "-x", "20", "-y", "5", "-X", "4", "-Y", "2"].map bytes)).toOption.getD default

example : ∃ raw step,
    Panes.floatTransition guarded victims.state {} floatingCmd = some raw ∧
    Panes.runFloatingUnchecked guarded victims.state {} floatingCmd = some step ∧
    Server.WellFormed raw.state ∧ Server.WellFormed step.state := by
  obtain ⟨raw, transition⟩ : ∃ raw, Panes.floatTransition guarded victims.state {} floatingCmd = some raw :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  obtain ⟨step, ran⟩ : ∃ step, Panes.runFloatingUnchecked guarded victims.state {} floatingCmd = some step :=
    Option.isSome_iff_exists.mp (by decide +kernel)
  have safe : floatingUnsafeReason guarded victims.state {} floatingCmd = none := by decide +kernel
  exact ⟨raw, step, transition, ran, (floatTransition_wellFormed intact.1 intact.2.1 safe (ran := transition)).1,
    (runFloatingUnchecked_wellFormed intact.1 intact.2.1 safe (ran := ran)).1⟩

example : Groups.Live (Groups.renumberGroup guarded victims.state 1) :=
  Groups.renumberGroup_open_guarded live 1 (Or.inr rfl)

example : Groups.Synchronized (Groups.renumberGroup guarded victims.state 1) :=
  (Groups.renumberGroup_roster_sync_local guarded live intact.2.2 1 (by
    intro s found _ p member
    have eq : s = candidate := Option.some.inj (found.symm.trans candidateFound)
    subst s
    have alone : candidate.group = none := by decide +kernel
    have same : p = candidate := by simpa [Groups.peers, alone] using member
    rw [same])).2.1

example : Sessions.Outcomes (Groups.killWindowId guarded victims.state 1 true
    (some (windowSessionDispose guarded false)))
    (fun next => Groups.Live next.1 ∧ SafeDispositionRenumber guarded next.1)
    Sessions.DeferredOutside :=
  killWindowId_live_with_guard guarded victims.state 1 true live (Or.inr rfl) _
    (windowSessionDispose_contract guarded false)

example :
    Sessions.Outcomes (Groups.destroyCandidate none victims.state 1 (some (windowSessionDispose guarded false)))
      (fun out => out.1.clients = victims.state.clients.filterMap
        (windowDispositionClient guarded false (victims.state, candidate, none)))
      (fun _ => False) :=
  destroyCandidate_disposition candidateFound false none (by decide +kernel)

example :
    let link := candidate.links.head!
    Sessions.Outcomes (Groups.detachLink victims.state candidate link none
        (some (windowSessionDispose guarded false)))
      (fun out =>
        let view := groupDispositionVisits guarded false none (Groups.peers victims.state candidate) victims.state
        out.1 = view.1 ∧ ((victims.state.clients.map Client.created).Nodup →
          out.1.clients = groupDispositionRoster guarded false view.2 victims.state.clients))
      (fun _ => False) :=
  detachLastLink_disposition guarded false victims.state candidate (candidate.links.head!) none (by decide +kernel)

example : ∃ raw result,
    runWindowDispositionCore guarded victims.state {} killCmd false false = some raw ∧
    publishDisposition victims raw false = .step result ∧
    Panes.GroupStateWF raw.state ∧ Clients.ClientsWF result.full.state := by
  obtain ⟨raw, ran⟩ : ∃ raw, runWindowDispositionCore guarded victims.state {} killCmd false false = some raw := by
    exact Option.isSome_iff_exists.mp (by decide +kernel)
  have status : ∃ result, publishDisposition victims raw false = .step result := by
    cases actual : publishDisposition victims raw false with
    | step result => exact ⟨result, rfl⟩
    | outside _ | rejected _ =>
      have no : (match (runWindowDispositionCore guarded victims.state {} killCmd false false).map
        (fun raw => publishDisposition victims raw false) with
        | some (.step _) => true
        | _ => false) = true := by decide +kernel
      simp [ran, actual] at no
  obtain ⟨result, published⟩ := status
  exact ⟨raw, result, ran, published,
    runWindowDispositionCore_preserves intact (by decide +kernel) rfl ran,
    (publishDisposition_unchecked_clientsWF published).1⟩

def movedAndKept (argv : List String) : Bool :=
  match dispatch exclParams moving {} (argv.map bytes) with
  | .outside _ | .rejected _ => false
  | .step result =>
    result.status == .ok && result.full.state.clients.map (fun c => (c.name, c.session)) ==
      [(bytes "client-40001", some 0), (bytes "keeper", some 0)] &&
    (result.events.filter (· == bytes "client-session-changed")).length == 1 &&
    result.controlOutput.isEmpty

example : movedAndKept ["kill-window", "-t", "other:0"] = true := by decide +kernel
example : movedAndKept ["unlink-window", "-k", "-t", "other:0"] = true := by decide +kernel
example : movedAndKept ["move-window", "-s", "other:0", "-t", "main:1"] = true := by decide +kernel
example : movedAndKept ["kill-pane", "-t", "other:0.0"] = true := by decide +kernel
example : movedAndKept ["break-pane", "-d", "-s", "other:0.0", "-t", "main:1"] = true := by decide +kernel
example : movedAndKept ["join-pane", "-d", "-s", "other:0.0", "-t", "main:0.0"] = true := by decide +kernel
example : movedAndKept ["move-pane", "-d", "-s", "other:0.0", "-t", "main:0.0"] = true := by decide +kernel
example : movedAndKept ["kill-session", "-t", "other"] = true := by decide +kernel

private def killSessionCmd : Parse.Cmd :=
  (prepare moving (["kill-session", "-t", "other"].map bytes)).toOption.getD default

example :
    let result := Clients.killSession guarded moving.state {} killSessionCmd
    let original := moving.state.clients.zipIdx.map Prod.swap
    ∃ visits, visits = Clients.killSessionVisits guarded moving.state
        ((sessionById moving.state 1).getD default) killSessionCmd ∧
      (∀ v ∈ visits, sessionById v.1 v.2.id = some v.2) ∧
      let replay := Clients.replayDispositionVisits guarded visits original
      replay.1.map Prod.snd = result.change.state.clients ∧ replay.2.1.IsPrefix result.events ∧
        replay.2.2 = result.output := by
  let resolved := Sessions.resolve guarded moving.state {} (Sessions.flag killSessionCmd 't') .session
  let target := resolved.toOption.getD {}
  have found : resolved = .ok target := by
    have succeeds : resolved.toOption.isSome = true := by decide +kernel
    cases ran : resolved with
    | error reason => simp [ran, Except.toOption] at succeeds
    | ok result => simp [target, ran, Except.toOption]
  exact killSession_disposition (g := guarded) (st := moving.state) (inv := {}) (cmd := killSessionCmd)
    (target := target) (s := (sessionById moving.state 1).getD default)
    found (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

example :
    let before := addClientWith exclClientOnOther "client-40001" (some 0)
    (match dispatch exclParams before {} killArgv with
    | .step result => result.status == .ok && result.full.state.clients.map Client.session == [some 0] &&
        (result.events.filter (· == bytes "client-closed")).length == 1 && result.controlOutput == [(0, bytes "%exit")]
    | .outside _ | .rejected _ => false) = true := by
  decide +kernel

example :
    let before := stepWith exclParams moving ["new-session", "-d", "-s", "peer", "-t", "other"]
    [["kill-window", "-t", "other:0"], ["kill-session", "-g", "-t", "other"]].all fun argv =>
      match dispatch exclParams before {} (argv.map bytes) with
      | .outside _ | .rejected _ => false
      | .step result => result.status == .ok && result.full.state.clients.map Client.name == [bytes "keeper"] &&
          (result.events.filter (fun ev => ev == bytes "client-session-changed" || ev == bytes "client-closed")) ==
            [bytes "client-session-changed", bytes "client-closed"] && result.controlOutput == [(0, bytes "%exit")] := by
  decide +kernel

example : ∃ (change : Clients.Change moving.state) (events : List Bytes) (output : List (Nat × Bytes)),
    let before := (moving.state.clients.zipIdx.map Prod.swap)
    before.map Prod.snd = moving.state.clients ∧
    Clients.killSelected guarded moving.state none [1] before = .ok (change, events, output) ∧
    ∃ visits : List (State × Session), visits = Clients.killSelectedVisits guarded none [1] moving.state ∧
      (visits.map fun (_, s) => s.id).Sublist [1] ∧
      (∀ v ∈ visits, sessionById v.1 v.2.id = some v.2) ∧
      let replay := Clients.replayDispositionVisits guarded visits before
      replay.1.map Prod.snd = change.state.clients ∧ replay.2.1 = events ∧ replay.2.2 = output := by
  let before := moving.state.clients.zipIdx.map Prod.swap
  have aligned : before.map Prod.snd = moving.state.clients := by decide +kernel
  cases ran : Clients.killSelected guarded moving.state none [1] before with
  | error reason =>
    have ok : (Clients.killSelected guarded moving.state none [1] before).isOk = true := by decide +kernel
    simp [ran, Except.isOk, Except.toBool] at ok
  | ok returned =>
    obtain ⟨change, events, output⟩ := returned
    refine ⟨change, events, output, aligned, ?_, Clients.killSelected_disposition aligned ran⟩
    first | exact ran | rfl

def transferAliases : Full :=
  [["new-window", "-d", "-t", "alias:6"],
    ["link-window", "-dk", "-s", "alias:5", "-t", "other:0"]].foldl (stepWith exclParams) aliasHistory

def mixedAliases : Full :=
  stepWith exclParams transferAliases ["new-pane", "-d", "-t", "alias:6.0", "-x", "20", "-y", "5"]

def zoomAliases : Full :=
  [["split-window", "-hd", "-t", "alias:6.0"],
    ["resize-pane", "-Z", "-t", "alias:6.0"]].foldl (stepWith exclParams) transferAliases

def transferArgv : List Bytes := ["join-pane", "-s", "other:0.0", "-t", "alias:6.0"].map bytes

theorem exceptValue {x : Except α β} (fallback : β) (ok : x.isOk = true) :
    x = .ok (x.toOption.getD fallback) := by
  cases x <;> simp_all [Except.isOk, Except.toBool, Except.toOption]

theorem optionValue {x : Option α} (fallback : α) (ok : x.isSome = true) :
    x = some (x.getD fallback) :=
  (Option.getD_of_ne_none (Option.isSome_iff_ne_none.mp ok) fallback).symm

def resolvedValue (result : Find.Outcome) : Find.FindState :=
  match result with
  | .found target => target
  | _ => {}

theorem resolveValue {result : Find.Outcome}
    (ok : (match result with | .found _ => true | _ => false) = true) :
    result = .found (resolvedValue result) := by
  cases result with
  | found _ => rfl
  | failed _ _ _ | fatal =>
    change false = true at ok
    cases ok


end Tmuxspec.Server.Exec.DispositionCases
