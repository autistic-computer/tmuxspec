import Tmuxspec.Server.ExecDispositionRenumberFixtureThm
import Tmuxspec.Server.ExecDispositionClientsThm
import Tmuxspec.Server.ExecSyncFixtureThm

namespace Tmuxspec.Server.Exec.DispositionCases

open Parse (bytes)
open ExclusionFixtures

set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem exclEmpty_checked : initial exclParams = renumberBoot := by
  rw [exclParams_rows, renumberBoot_checked]

theorem exclClientOnOther_checked : exclClientOnOther = clientOnOtherFrom renumberParams renumberBoot := by
  have unfolded : exclClientOnOther = clientOnOtherFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

theorem victims_checked : victims = victimsFrom renumberParams renumberBoot := by
  have unfolded : victims = victimsFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

def movingFrom (p : Params) (boot : Full) : Full :=
  stepWith p (victimsFrom p boot) ["set-option", "-t", "other", "detach-on-destroy", "off"]

theorem moving_checked : moving = movingFrom renumberParams renumberBoot := by
  have unfolded : moving = movingFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

def dispositionPeers : Full :=
  stepWith exclParams moving ["new-session", "-d", "-s", "peer", "-t", "other"]

def dispositionPeersFrom (p : Params) (boot : Full) : Full :=
  stepWith p (movingFrom p boot) ["new-session", "-d", "-s", "peer", "-t", "other"]

theorem dispositionPeers_checked : dispositionPeers = dispositionPeersFrom renumberParams renumberBoot := by
  have unfolded : dispositionPeers = dispositionPeersFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

theorem transferAliases_checked : transferAliases = transferAliasesFrom renumberParams renumberBoot := by
  have unfolded : transferAliases = transferAliasesFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

def closeSessionCmd : Parse.Cmd :=
  (prepare moving (["kill-session", "-t", "other"].map bytes)).toOption.getD default

def closeSessionCmdFrom (p : Params) (boot : Full) : Parse.Cmd :=
  (prepare (movingFrom p boot) (["kill-session", "-t", "other"].map bytes)).toOption.getD default

theorem closeSessionCmd_checked : closeSessionCmd = closeSessionCmdFrom renumberParams renumberBoot := by
  have unfolded : closeSessionCmd = closeSessionCmdFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

def killCmdFrom (p : Params) (boot : Full) : Parse.Cmd :=
  (prepare (victimsFrom p boot) killArgv).toOption.getD default

theorem killCmd_checked : killCmd = killCmdFrom renumberParams renumberBoot := by
  have unfolded : killCmd = killCmdFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

def guardedFrom (p : Params) (boot : Full) : Given :=
  { givenForCommand p (victimsFrom p boot) {} (killCmdFrom p boot) with guardGroupRenumber := true }

theorem guarded_checked : guarded = guardedFrom renumberParams renumberBoot := by
  have unfolded : guarded = guardedFrom exclParams (initial exclParams) := rfl
  rw [unfolded, exclParams_rows, renumberBoot_checked]

private def seedSync (p : Params) (options : Options.World) : Full :=
  let environment : Env.Store := { global := p.globalEnvironment }
  ⟨Access.initializeAcl
      { Server.initial (givenWith p (fun _ => environment) environment) p.startup with
        promptHistory := p.initialPromptHistory
        options := { options with sessions := [], windows := [], panes := [] } } p.serverUid,
    environment, {}, p.keyDefaults⟩

def syncRootOptions : Options.World :=
  ⟨⟨[]⟩,
    ⟨[⟨bytes "base-index", .scalar (.number 0)⟩,
      ⟨bytes "default-shell", .scalar (.string (bytes "/bin/sh"))⟩,
      ⟨bytes "default-size", .scalar (.string (bytes "80x24"))⟩,
      ⟨bytes "key-table", .scalar (.string (bytes "root"))⟩,
      ⟨bytes "renumber-windows", .scalar (.number 0)⟩]⟩,
    ⟨[]⟩, [], [], []⟩

private theorem syncRootOptions_checked :
    Options.initial (conversion syncFixtureRowsParams { global := syncFixtureRowsParams.globalEnvironment })
      syncFixtureRowsParams.catalog syncFixtureRowsParams.startup = syncRootOptions := by
  decide +kernel

def syncBoot : Full := seedSync syncFixtureRowsParams syncRootOptions

theorem syncBoot_checked : initial syncFixtureRowsParams = syncBoot := by
  have seeded : initial syncFixtureRowsParams = seedSync syncFixtureRowsParams
      (Options.initial (conversion syncFixtureRowsParams { global := syncFixtureRowsParams.globalEnvironment })
        syncFixtureRowsParams.catalog syncFixtureRowsParams.startup) := rfl
  rw [seeded, syncRootOptions_checked]
  rfl

def syncExeBoot : Exe :=
  { params := syncFixtureRowsParams
    queue := queued syncBoot
    inputs := { requireCallerDirectory := true, build := Queue.Cases.fixtureBuilder } }

theorem syncFixtureBoot_checked : syncFixtureBoot = syncExeBoot := by
  rw [syncFixtureBoot_eq]
  unfold syncFixtureRowsBoot boot
  rw [syncBoot_checked]
  rfl

def decideClients (st : State) : Decidable (Clients.ClientsWF st) := by
  let last (c : Client) : Decidable (∀ id, c.lastSession = some id → id ∈ st.sessions.map Session.id) := by
    cases h : c.lastSession with
    | none => exact isTrue (by simp)
    | some id =>
      apply decidable_of_iff (id ∈ st.sessions.map Session.id)
      constructor
      · intro mem sid ref
        exact (Option.some.inj ref) ▸ mem
      · intro valid
        exact valid id rfl
  letI : Decidable (∀ c ∈ st.clients, ∀ id, c.lastSession = some id → id ∈ st.sessions.map Session.id) :=
    Sessions.decideMembers st.clients _ last
  letI : Decidable (∀ s ∈ st.sessions, s.attached = Clients.attachedCount st.clients s.id) :=
    Sessions.decideMembers st.sessions _ fun _ => inferInstance
  exact decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun wf => ⟨wf.lastSessions, wf.counts⟩⟩

def decideIdentity (st : State) : Decidable (Clients.ClientIdentityWF st) := by
  letI : Decidable (∀ c ∈ st.clients, c.created ≤ st.clock) :=
    Sessions.decideMembers st.clients _ fun _ => inferInstance
  exact decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun wf => ⟨wf.distinct, wf.bounded⟩⟩

private theorem peersWF_checked :
    @decide _ (decideClients (dispositionPeersFrom renumberParams renumberBoot).state) = true ∧
      @decide _ (decideIdentity (dispositionPeersFrom renumberParams renumberBoot).state) = true := by
  decide +kernel

theorem clientsBeforeRemoval : Clients.ClientsWF dispositionPeers.state := by
  rw [dispositionPeers_checked]
  exact @of_decide_eq_true _ (decideClients _) peersWF_checked.1

theorem identityBeforeRemoval : Clients.ClientIdentityWF dispositionPeers.state := by
  rw [dispositionPeers_checked]
  exact @of_decide_eq_true _ (decideIdentity _) peersWF_checked.2

end Tmuxspec.Server.Exec.DispositionCases
