import Tmuxspec.Server.ExecThm

namespace Tmuxspec.Server.Exec

theorem runMaintenance_effect {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (ran : runMaintenance params full inv cmd = .step result) :
    Maintenance.Effect full.state result.full.state := by
  let step := Maintenance.run (givenForCommand params full inv cmd) full.state inv cmd
  change publishFamily params full inv cmd step = .step result at ran
  cases status : step.status <;> simp only [publishFamily, status] at ran <;> cases ran
  all_goals exact Maintenance.run_effect _ _ _ _

theorem runMaintenance_fullInvariant {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} (wf : FullInvariant full) : ValidFullOutcome (runMaintenance params full inv cmd) := by
  intro result ran
  have effect := runMaintenance_effect ran
  exact ⟨runMaintenance_wellFormed wf.1 result ran,
    effect.groupsOK wf.1.server wf.2.1, effect.sync wf.1.server wf.2.2⟩

theorem runMaintenance_clientIdentityWF {params : Params} {full : Full} {inv : Invocation}
    {cmd : Parse.Cmd} {result : Result} (before : Clients.ClientIdentityWF full.state)
    (ran : runMaintenance params full inv cmd = .step result) :
    Clients.ClientIdentityWF result.full.state := by
  have effect := runMaintenance_effect ran
  refine ⟨?_, ?_⟩
  · simpa only [effect.clients] using before.distinct
  · intro c hc
    exact Nat.le_trans (before.bounded c (effect.clients ▸ hc)) effect.clock

end Tmuxspec.Server.Exec
