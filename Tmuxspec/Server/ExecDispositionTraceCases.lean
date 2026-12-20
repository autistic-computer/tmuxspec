import Tmuxspec.Server.ExecDispositionTraceFixtureThm

namespace Tmuxspec.Server.Exec.DispositionCases

open Parse (bytes)
open ExclusionFixtures

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

example :
    let before := dispositionPeers
    let group := (sessionById before.state 1).getD default
    let cmd := (prepare before (["kill-session", "-g", "-t", "other"].map bytes)).toOption.getD default
    let client := before.state.clients.head!
    let windowVisits := (killWindowRemovalTrace guarded false before.state 1 true).map
      (fun (state, session, _) => (state, session))
    let sessionVisits := Clients.killSessionVisits guarded before.state group cmd
    let original := before.state.clients.zipIdx.map Prod.swap
    windowVisits.map (fun visit => visit.2.id) = [1, 2] ∧
      sessionVisits.map (fun visit => visit.2.id) = [1, 2] ∧
      Clients.originalClientDisposition guarded windowVisits 0 client = [(0, 1, .move 2), (0, 2, .exit)] ∧
      Clients.originalClientDisposition guarded sessionVisits 0 client = [(0, 1, .move 2), (0, 2, .exit)] ∧
      (Clients.replayDispositionVisits guarded sessionVisits original).2.2 = [(0, bytes "%exit")] := by
  rw [dispositionPeers_checked, guarded_checked]
  decide +kernel

example :
    let before := dispositionPeers.state
    let trace := (killWindowRemovalTrace guarded false before 1 true).map
      (fun (state, session, _) => (state, session))
    (0, bytes "%exit") ∈ (Clients.replayDispositionVisits guarded trace (before.clients.zipIdx.map Prod.swap)).2.2 := by
  rw [dispositionPeers_checked, guarded_checked]
  let before := (dispositionPeersFrom renumberParams renumberBoot).state
  let g := guardedFrom renumberParams renumberBoot
  let trace := (killWindowRemovalTrace g false before 1 true).map
    (fun (state, session, _) => (state, session))
  have checks :
      (0, before.clients.head!) ∈ before.clients.zipIdx.map Prod.swap ∧
      (0, 2, .exit) ∈ Clients.originalClientDisposition g trace 0 before.clients.head! := by
    decide +kernel
  exact Clients.originalClientDisposition_exit (sid := 2) (c := before.clients.head!) checks.1 checks.2

example : Sessions.Outcomes (Groups.killWindowId guarded dispositionPeers.state 1 true
      (some (windowSessionDispose guarded false)))
      (fun out => Clients.ClientsWF out.1 ∧ Clients.finishDisposition out.1 = out.1)
      (fun _ => False) :=
  killWindowId_rawClientsWF guarded dispositionPeers.state 1 true false clientsBeforeRemoval

example : Sessions.Outcomes (Groups.destroyGroup dispositionPeers.state
      ((sessionById dispositionPeers.state 1).getD default) (some 1)
      (some (windowSessionDispose guarded false)))
      (fun out => Clients.ClientsWF out.1 ∧ Clients.finishDisposition out.1 = out.1)
      (fun _ => False) :=
  destroyGroup_rawClientsWF guarded _ _ _ false clientsBeforeRemoval

example : Clients.finishDisposition dispositionPeers.state = dispositionPeers.state :=
  Clients.finishDisposition_eq_self clientsBeforeRemoval

example :
    let staged := (Clients.disposeSessionClients guarded dispositionPeers.state 1 false).1
    Clients.ClientsWF staged ∧
      Clients.ClientsWF (Groups.destroyMember staged ((sessionById dispositionPeers.state 1).getD default) (some 1)).1 := by
  have edited := Clients.disposeSessionClients_rawWF guarded dispositionPeers.state 1 false clientsBeforeRemoval
  have key : ((sessionById dispositionPeers.state 1).getD default).id = 1 := by
    rw [dispositionPeers_checked]
    decide +kernel
  exact ⟨edited.1, destroyMember_clientsWF _ _ edited.1 (by simpa only [key] using edited.2)⟩

example : let raw := (Clients.killSession guarded moving.state {} closeSessionCmd).change.state
    Clients.ClientsWF raw ∧ Clients.finishDisposition raw = raw := by
  have checks :
      @decide _ (Sessions.decideState (movingFrom renumberParams renumberBoot).state) = true ∧
      @decide _ (decideClients (movingFrom renumberParams renumberBoot).state) = true := by
    decide +kernel
  have wf : Server.WellFormed moving.state := by
    rw [moving_checked]
    exact @of_decide_eq_true _ (Sessions.decideState _) checks.1
  have cwf : Clients.ClientsWF moving.state := by
    rw [moving_checked]
    exact @of_decide_eq_true _ (decideClients _) checks.2
  exact Clients.killSession_finishDisposition guarded moving.state {} closeSessionCmd wf cwf

example :
    let base := (initial exclParams).state
    let synthetic := { base with clients := [default, default] }
    Clients.ClientsWF synthetic ∧ ¬ Clients.ClientIdentityWF synthetic := by
  rw [exclEmpty_checked]
  dsimp only
  have checks :
      let synthetic := { renumberBoot.state with clients := [default, default] }
      @decide _ (decideClients synthetic) = true ∧ @decide _ (decideIdentity synthetic) = false := by
    decide +kernel
  exact ⟨@of_decide_eq_true _ (decideClients _) checks.1,
    @of_decide_eq_false _ (decideIdentity _) checks.2⟩

example : Clients.ClientIdentityWF (Clients.disposeSessionClients guarded dispositionPeers.state 1 false).1 :=
  Clients.disposeSessionClients_identityWF guarded _ 1 false identityBeforeRemoval

example : Clients.ClientIdentityWF
    (appendClient dispositionPeers (bytes "client-40001") (some 0)).state :=
  appendClient_identityWF dispositionPeers (bytes "client-40001") (some 0) true {} identityBeforeRemoval

example :
    let name := bytes "client-40001"
    let full := addClientWith exclClientOnOther "client-40001" (some 0)
    Reachable exclParams full ∧ Clients.ClientIdentityWF full.state ∧
      full.state.clients.map Client.name = [name, name] ∧
      full.state.sessions.length = 2 ∧
      (match dispatch exclParams full {} killArgv with
      | .step result => result.controlOutput == [(0, bytes "%exit")] &&
          result.full.state.clients.map Client.session == [some 0] &&
          result.full.state.clients.map Client.name == [name] &&
          @decide _ (decideIdentity result.full.state)
      | _ => false) = true := by
  dsimp only
  refine ⟨addClientWith_reachable exclClientOnOther_reach _ _, ?_⟩
  rw [exclClientOnOther_checked, exclParams_rows]
  let name := bytes "client-40001"
  let full := addClientWith (clientOnOtherFrom renumberParams renumberBoot) "client-40001" (some 0)
  have checks :
      @decide _ (decideIdentity full.state) = true ∧
      full.state.clients.map Client.name = [name, name] ∧
      full.state.sessions.length = 2 ∧
      (match dispatch renumberParams full {} killArgv with
      | .step result => result.controlOutput == [(0, bytes "%exit")] &&
          result.full.state.clients.map Client.session == [some 0] &&
          result.full.state.clients.map Client.name == [name] &&
          @decide _ (decideIdentity result.full.state)
      | _ => false) = true := by
    decide +kernel
  exact ⟨@of_decide_eq_true _ (decideIdentity _) checks.1, checks.2.1, checks.2.2.1, checks.2.2.2⟩

example : (0 : Nat) = 0 := by
  let st := (dispositionPeersFrom renumberParams renumberBoot).state
  let old := st.clients.head!
  let moved := { old with session := some 2, lastSession := none }
  have identity : Clients.ClientIdentityWF st := by
    have h := identityBeforeRemoval
    rewrite [dispositionPeers_checked] at h
    exact h
  have checks :
      st.clients[0]? = some old ∧
      sameDispositionClient old moved = true := by
    decide +kernel
  exact sameDispositionClient_originalIndex (old := old) (new := old) (target := moved)
    identity checks.1 checks.1 checks.2 checks.2

example : ∃ raw result,
    publishDisposition dispositionPeers raw false = .step result ∧
    result.full.state = raw.state ∧ result.controlOutput = [(0, bytes "%exit")] ∧
      (result.full.state.clients.map Client.created).Nodup := by
  let killed := Groups.killWindowId guarded dispositionPeers.state 1 true
    (some (windowSessionDispose guarded false))
  let visits := killWindowRemovalTrace guarded false dispositionPeers.state 1 true
  have valid := killWindowId_rawClientsWF guarded dispositionPeers.state 1 true false clientsBeforeRemoval
  have trace := killWindowId_disposition guarded false dispositionPeers.state 1 true
  cases ran : killed with
  | error reason =>
    change Sessions.Outcomes killed _ _ at trace
    rw [ran] at trace
    cases trace
  | ok out =>
    rcases out with ⟨after, events⟩
    change Sessions.Outcomes killed _ _ at trace valid
    rw [ran] at trace valid
    let raw := Sessions.groupStep after events
    cases published : publishDisposition dispositionPeers raw false with
    | outside _ | rejected _ =>
      simp [publishDisposition, raw, Sessions.groupStep] at published
    | step result =>
      have eq := publishDisposition_unchecked_of_rawClientsWF valid.1 published
      have lines := publishDisposition_indexedExits (visits := visits) identityBeforeRemoval
        (trace.2 identityBeforeRemoval.distinct) published
      refine ⟨raw, result, published, eq.1, lines.1.trans ?_, eq.1.symm ▸ lines.2⟩
      rw [dispositionPeers_checked, guarded_checked]
      decide +kernel

private def dispositionRekeyPrefix : List Request :=
  groupCollisionTrace ++
    [Request.run none (["new-session", "-d", "-s", "anchor"].map bytes),
     Request.run none (["new-session", "-d", "-s", "victim"].map bytes),
     Request.run none (["link-window", "-d", "-s", "victim:0", "-t", "anchor:1"].map bytes),
     Request.client (bytes "/dev/pts/9") (some 4),
     Request.run none (["set-option", "-g", "base-index", "5"].map bytes),
     Request.run none (["set-option", "-g", "renumber-windows", "on"].map bytes)]

private def bulkDispositionRekeyed : Outcome → Bool
  | .step result => result.status == .ok &&
      result.full.state.sessions.flatMap (fun s => s.links.map fun l => (s.name, l.index, l.window)) ==
        [(bytes "anchor", 5, 4), (bytes "g", 5, 2), (bytes "s1", 5, 0), (bytes "s1", 6, 1),
          (bytes "s3", 5, 0), (bytes "s3", 6, 1)]
  | _ => false

theorem case_bulk_disposition_rekeys_reachable :
    let exe := dispositionRekeyPrefix.foldl (fun exe req => (step exe req).1) syncFixtureBoot
    let argv := ["kill-window", "-a", "-t", "anchor:0"].map bytes
    exe.Reachable ∧ ¬ Groups.Synchronized exe.full.state ∧
      Clients.ClientsWF exe.full.state ∧ Clients.ClientIdentityWF exe.full.state ∧
      bulkDispositionRekeyed (dispatchCandidate exe.params exe.full {} argv) = true := by
  refine ⟨exe_fold_reachable syncFixtureBoot_reachable dispositionRekeyPrefix, ?_⟩
  rw [syncFixtureBoot_checked]
  let exe := dispositionRekeyPrefix.foldl (fun exe req => (step exe req).1) syncExeBoot
  let argv := ["kill-window", "-a", "-t", "anchor:0"].map bytes
  have checks :
      Groups.isSynchronized exe.full.state = false ∧
      @decide _ (decideClients exe.full.state) = true ∧
      @decide _ (decideIdentity exe.full.state) = true ∧
      bulkDispositionRekeyed (dispatchCandidate exe.params exe.full {} argv) = true := by
    decide +kernel
  exact ⟨Groups.isSynchronized_false_not_synchronized checks.1,
    @of_decide_eq_true _ (decideClients _) checks.2.1,
    @of_decide_eq_true _ (decideIdentity _) checks.2.2.1,
    checks.2.2.2⟩

end Tmuxspec.Server.Exec.DispositionCases
