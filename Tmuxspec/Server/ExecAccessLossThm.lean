import Tmuxspec.Server.ExecQueue

namespace Tmuxspec.Server.Exec

open Parse (bytes)

theorem clientLost_deferredSizes (q : Queue.QueueData) (client : Nat) :
    (Queue.clientLost q client).deferredSizes = q.deferredSizes := by
  have hEv : (Queue.clientLostEvents q client).deferredSizes = q.deferredSizes := by
    unfold Queue.clientLostEvents
    dsimp only
    have hCont : ∀ (ids : List Nat) (acc : Queue.QueueData),
        (Queue.continueItems acc ids).deferredSizes = acc.deferredSizes := by
      intro ids
      induction ids with
      | nil => intro _; rfl
      | cons _ rest ih => intro acc; exact ih _
    exact hCont _ _
  have hCh : ∀ (q0 : Queue.QueueData), (Queue.clientLostChannels q0 client).deferredSizes = q0.deferredSizes := by
    intro q0
    unfold Queue.clientLostChannels
    dsimp only
    have hCont : ∀ (ids : List Nat) (acc : Queue.QueueData),
        (Queue.continueItems acc ids).deferredSizes = acc.deferredSizes := by
      intro ids
      induction ids with
      | nil => intro _; rfl
      | cons _ rest ih => intro acc; exact ih _
    exact hCont _ _
  exact (hCh _).trans hEv

theorem noteLines_suppresses_exiting (params : Params) (before : Full) (data : Queue.QueueData)
    (inv : Invocation) (cmd : Parse.Cmd) (result : Result) {i : Nat} {c : Client} {line : Bytes}
    (found : before.state.clients[i]? = some c) (exiting : c.accessExit.isSome = true)
    (noControl : (i, line) ∉ result.controlOutput) (notExit : line ≠ bytes "%exit") :
    (i, line) ∉ noteLines params before data inv cmd result := by
  unfold noteLines
  dsimp only
  simp only [List.mem_append, not_or]
  refine ⟨⟨?_, noControl⟩, ?_⟩
  · intro h
    obtain ⟨⟨j, lines⟩, hRow, hIn⟩ := List.mem_flatMap.mp h
    obtain ⟨_, hKeep⟩ := List.mem_filter.mp hRow
    obtain ⟨_, _, hEq⟩ := List.mem_map.mp hIn
    cases hEq
    simp [found, exiting] at hKeep
  · split
    · intro h
      obtain ⟨j, _, hSome⟩ := List.mem_filterMap.mp h
      cases hCl : before.state.clients[j]? with
      | none => simp [hCl] at hSome
      | some cl =>
        simp [hCl] at hSome
        exact notExit hSome.2.2.symm
    · exact List.not_mem_nil

private theorem clientLost_foldl_deferredSizes (exiting : List (Nat × Nat × Bytes)) (data : Queue.QueueData) :
    (exiting.foldl (fun d (index, _, _) => Queue.clientLost d index) data).deferredSizes = data.deferredSizes := by
  induction exiting generalizing data with
  | nil => rfl
  | cons row rest ih =>
    obtain ⟨index, _, _⟩ := row
    exact (ih _).trans (clientLost_deferredSizes data index)

private theorem dueSizes_nil (st : State) : Sizes.dueSizes st [] = [] := by
  simp [Sizes.dueSizes, List.lookup]

private theorem recalculate_nil_state (g : Given) (st : State) :
    (Sizes.recalculate g st []).change.state = st := by
  simp [Sizes.recalculate, dueSizes_nil, Sizes.applyResizePlan, Clients.unchanged]

private theorem recalculate_nil_pending (g : Given) (st : State) :
    (Sizes.recalculate g st []).pending = [] := by
  simp [Sizes.recalculate, Sizes.remainingDeferredSizes]

theorem settleQueue_accessControl_defers_resize (params : Params) (inputs : QueueInputs) (q : QueueState)
    (before : Option State) (ctrl : accessControlLoss q = true) (empty : q.queue.deferredSizes = []) :
    let connected := (finishAccessExits q).state
    let lostQueue := (settlementLosses q).foldl (fun data (index, _, _) => Queue.clientLost data index) q.queue
    let latest := latestAfterRemoval connected lostQueue.latestWindowClients
    let baseQueue := { lostQueue with latestWindowClients := latest }
    let g := queueSizing params { q with state := connected, queue := baseQueue }
    let swept := (exitSweep g (exitLost q) connected).1.state
    let manual := drainResizePlan params { q with state := swept, queue := baseQueue }
    let state := (Clients.applyResizePlan swept manual (some g)).1.state
    (settleQueue params inputs q before).state = state ∧
      (settleQueue params inputs q before).queue.deferredSizes =
        Sizes.recordDeferredSizes state [] (postAccessPlan g state) [] := by
  intro connected lostQueue latest baseQueue g swept manual state
  have hDef : lostQueue.deferredSizes = [] :=
    (clientLost_foldl_deferredSizes (settlementLosses q) q.queue).trans empty
  have hRecS : (settleRecalc g q { q with state := connected, queue := baseQueue }).change.state = connected := by
    unfold settleRecalc
    simp only [ctrl, ite_true]
    change (Sizes.recalculate g connected lostQueue.deferredSizes).change.state = connected
    rw [hDef]
    exact recalculate_nil_state g connected
  have hRecP : (settleRecalc g q { q with state := connected, queue := baseQueue }).pending = [] := by
    unfold settleRecalc
    simp only [ctrl, ite_true]
    change (Sizes.recalculate g connected lostQueue.deferredSizes).pending = []
    rw [hDef]
    exact recalculate_nil_pending g connected
  let f : State → State := fun s =>
    let sw := (exitSweep g (exitLost q) s).1.state
    (Clients.applyResizePlan sw (drainResizePlan params { q with state := sw, queue := baseQueue }) (some g)).1.state
  have hSt : (settleQueue params inputs q before).state = state := by
    change f (settleRecalc g q { q with state := connected, queue := baseQueue }).change.state = f connected
    exact congrArg f hRecS
  refine ⟨hSt, ?_⟩
  change (if accessControlLoss q then
    Sizes.recordDeferredSizes (settleQueue params inputs q before).state
      (settleRecalc g q { q with state := connected, queue := baseQueue }).pending
      (postAccessPlan g (settleQueue params inputs q before).state) []
    else _) = _
  simp only [ctrl, ite_true, hSt, hRecP]

end Tmuxspec.Server.Exec
