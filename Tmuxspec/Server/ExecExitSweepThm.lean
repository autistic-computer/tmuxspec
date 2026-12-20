import Tmuxspec.Server.ExecQueue
import Tmuxspec.Server.ClientsUnattachedThm

namespace Tmuxspec.Server.Exec

theorem lossHold_none {g : Given} {st : State} (free : lossHold g st = none) :
    sweepMovesClients g st = false ∧ sweepWalkSkips g st = false := by
  unfold lossHold at free
  cases moves : sweepMovesClients g st <;> cases skips : sweepWalkSkips g st <;> simp_all

theorem exitSweep_runs_sweep {g : Given} {st : State} {lost : Bool} (lostTrue : lost = true)
    (on : Clients.autoDestroy g st = true) (free : lossHold g st = none) :
    ∃ removed events exits visits, exitSweepRun g st = .ok (removed, events, exits, visits) ∧
      Clients.walkSkips visits = false ∧ exitSweep g lost st = (removed, visits) := by
  obtain ⟨still, walk⟩ := lossHold_none free
  obtain ⟨removed, events, exits, visits, ran⟩ := Clients.sweepUnattached_succeeds g st
    (st.clients.zipIdx.map fun (c, i) => (i, c)) (st.sessions.map Session.id)
  have run : exitSweepRun g st = .ok (removed, events, exits, visits) := ran
  refine ⟨removed, events, exits, visits, run, ?_, ?_⟩
  · simpa [sweepWalkSkips, on, run] using walk
  · have same : (removed.state.clients.map Client.session == st.clients.map Client.session) = true := by
      simpa [sweepMovesClients, on, run] using still
    simp [exitSweep, lostTrue, on, run, same]

theorem sweepUnattached_name_order {g : Given} {st : State} {rows : List (Nat × Client)}
    {change : Clients.Change st} {events : List Bytes} {exits : List (Nat × Bytes)}
    {visits : List (State × Session)} (wf : RegistryWF st) (aligned : rows.map Prod.snd = st.clients)
    (ran : Clients.sweepUnattached g st rows (st.sessions.map Session.id) = .ok (change, events, exits, visits)) :
    ∃ visited : List Session, visited.Sublist st.sessions ∧
      visited.map Session.id = visits.map (fun (_, s) => s.id) ∧
      visited.Pairwise (fun a b => List.Lex (· < ·) a.name b.name) := by
  obtain ⟨_, order, _⟩ := Clients.sweepUnattached_disposition aligned ran
  obtain ⟨visited, sub, same⟩ := List.sublist_map_iff.mp order
  exact ⟨visited, sub, same.symm, wf.sessionOrder.sublist sub⟩

theorem exitSweep_idle {g : Given} {st : State} {lost : Bool}
    (idle : lost = false ∨ Clients.autoDestroy g st = false) :
    exitSweep g lost st = (Clients.unchanged st, []) := by
  rcases idle with idle | idle <;> simp [exitSweep, idle]

theorem exitHold_lossHold (params : Params) (q : QueueState) (free : exitHold params q = none)
    (lost : exitLost q = true) :
    let lostQueue := (settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
    let base := { q with state := (finishAccessExits q).state, queue := lostQueue }
    let g := queueSizing params base
    lossHold g (queuedRecalculation g base).change.state = none := by
  intro lostQueue base g
  simp only [exitHold] at free
  split at free
  · cases free
  · split at free
    · cases free
    · split at free
      · cases free
      · split at free
        · cases free
        · simpa [lost] using free

theorem settleQueue_sweep_unguarded (params : Params) (q : QueueState) (free : exitHeld params q = false) :
    let lostQueue := (settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
    let base := { q with state := (finishAccessExits q).state, queue := lostQueue }
    let g := queueSizing params base
    let st := (queuedRecalculation g base).change.state
    exitLost q = true → Clients.autoDestroy g st = true →
      ∃ removed events exits visits, exitSweepRun g st = .ok (removed, events, exits, visits) ∧
        Clients.walkSkips visits = false ∧ exitSweep g (exitLost q) st = (removed, visits) := by
  intro lostQueue base g st lost on
  have none : exitHold params q = none := by
    cases h : exitHold params q with
    | none => rfl
    | some _ => simp [exitHeld, h] at free
  exact exitSweep_runs_sweep lost on (exitHold_lossHold params q none lost)

theorem lossSweep_unguarded (params : Params) (inputs : QueueInputs) (recipients : State) (q : QueueState)
    (free : lossHold (queueSizing params q) q.state = none)
    (on : Clients.autoDestroy (queueSizing params q) q.state = true) :
    ∃ removed events exits visits,
      exitSweepRun (queueSizing params q) q.state = .ok (removed, events, exits, visits) ∧
      Clients.walkSkips visits = false ∧ (lossSweep params inputs recipients q).1.state = removed.state := by
  obtain ⟨removed, events, exits, visits, run, walk, eq⟩ := exitSweep_runs_sweep (lost := true) rfl on free
  exact ⟨removed, events, exits, visits, run, walk, by simp [lossSweep, eq]⟩

end Tmuxspec.Server.Exec
