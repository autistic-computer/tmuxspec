import Tmuxspec.Server.QueueWaitThm
import Tmuxspec.Server.ExecThm

namespace Tmuxspec.Server.Queue

open Parse (bytes)

variable {surplus : Option Nat → Nat}

theorem wait_unlock_any_caller (st : State) (q : QueueData) (prep : Prepared) (name : Bytes)
    (cmd : ChannelCommand prep.command name)
    (noSignal : prep.command.has 'S' = false) (noLock : prep.command.has 'L' = false)
    (unlock : prep.command.has 'U' = true)
    (channel : Channel) (lookup : get q.channels name = some channel) (held : channel.locked = true)
    (commandLine : Bool) :
    waitFor st q prep commandLine = .ok
      (match channel.lockers with
      | [] => (setChannel q name (removeWoken { channel with locked := false }), .normal)
      | first :: rest =>
        (continueItems (setChannel q name (some { channel with lockers := rest })) [first], .normal)) := by
  cases pending : channel.lockers <;>
    simp [waitFor, cmd.channel, cmd.noList, cmd.noNamed, noSignal, noLock, unlock, lookup,
      channelStep, held, pending, continueItems, Pure.pure, Except.pure]

theorem clientLost_keeps_wait_order (q : QueueData) (dead : Nat) :
    (clientLost q dead).eventWaiters = q.eventWaiters.filter (fun waiter => !(waiter.pane.isNone && waiterBelongs q dead waiter.item)) ∧
    (∀ name after, (name, after) ∈ (clientLost q dead).channels →
      ∃ before, (name, before) ∈ q.channels ∧
        after.waiters = before.waiters.filter (fun id => !waiterBelongs q dead id) ∧
        after.lockers = before.lockers.filter (fun id => !waiterBelongs q dead id) ∧
        after.locked = before.locked) ∧
    (∀ name ch, get q.channels name = some ch → ch.locked = true →
      get (clientLost q dead).channels name = some (ch.dropClient q dead)) := by
  refine ⟨clientLost_eventWaiters q dead, ?_, clientLost_locked q dead⟩
  intro name after present
  obtain ⟨before, member, rfl, _⟩ := clientLost_channel_registrations q dead name after present
  exact ⟨before, member, rfl, rfl, rfl⟩

private theorem plan_preserves_phase {q : QueueData} (wf : q.WellFormed surplus)
    {key : Option Nat} {item : Item} {cmd : Command} (p : Params) (st : State) (prep : Prepared)
    (hParent : prep.parent = item) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (data : QueueData) (disp : Disposition)
    (ran : plan p st q prep = .ok (.complete data disp)) :
    ∃ afterSurplus, data.WellFormedWith (if disp == .wait then some prep.parent.id else none) afterSurplus ∧
    data.cfgFinished = q.cfgFinished ∧ (items data key).head? = some item ∧
    (disp ≠ .wait → item.phase = .fresh) := by
  obtain ⟨_, _, _, _, _, hMem⟩ := head_pending_mem wf hHead
  have hHasCtx : (get q.contexts prep.parent.context).isSome = true := by
    rw [hParent]; exact wf.contexts item hMem cmd hBody
  unfold plan at ran
  dsimp only at ran
  split at ran
  · cases hIf : ifShell p st q prep with
    | error e => simp [hIf, Except.map] at ran
    | ok res =>
      simp only [hIf, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      unfold ifShell at hIf
      cases hArgs : prep.command.args with
      | nil => simp [hArgs] at hIf
      | cons cond rest1 =>
        cases rest1 with
        | nil => simp [hArgs] at hIf
        | cons yes rest2 =>
          simp only [hArgs] at hIf
          cases hExp : expand p st q prep (valueText cond) with
          | error e => simp [hExp, Bind.bind, Except.bind] at hIf
          | ok expanded =>
            simp only [hExp, Bind.bind, Except.bind] at hIf
            split at hIf
            · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hIf
              subst hIf
              obtain ⟨hWfB, hCfgB, hEntB⟩ := insertBranch_wf ((wellFormedWith_none_iff q).mpr wf) p st prep
                (formatBranch expanded yes rest2.head?) none (fun _ => hHasCtx)
              have hDispB : ((insertBranch p st q prep (formatBranch expanded yes rest2.head?) none).2 == .wait) = false := by
                unfold insertBranch
                cases formatBranch expanded yes rest2.head? with
                | none => rfl
                | some v =>
                  dsimp only
                  cases (parseBranch p st q prep v (if (none == some false) = true then some prep.parent else none)).2 with
                  | error _ => rfl
                  | ok _ => rfl
              simp only [hDispB, Bool.false_eq_true, ↓reduceIte]
              exact ⟨surplus, hWfB, hCfgB, head_preserved_of_entries hHead wf.queueKeys hWfB.queueKeys hEntB, fun _ => hFresh⟩
            · cases hSh : shellResult p expanded with
              | error e => simp [hSh] at hIf
              | ok outcome =>
                simp only [hSh, Pure.pure, Except.pure, Except.ok.injEq] at hIf
                subst hIf
                exact ⟨surplus, enqueueJob_wf wf prep (prep.command.has 'b') _ hParent hBody hHead hFresh (fun _ h => by cases h)⟩
  · cases hRun : runShell p st q prep with
    | error e => simp [hRun, Except.map] at ran
    | ok res =>
      simp only [hRun, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨surplus, runShell_wf wf p st prep hParent hBody hHead hFresh res hRun⟩
  · cases hSf : sourceFile p st q prep with
    | error e => simp [hSf, Except.map] at ran
    | ok res =>
      simp only [hSf, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨_, sourceFile_wf_phase wf p st prep hParent hBody hHead hFresh res hSf⟩
  · split at ran
    · cases hWe : waitForEvent st q prep with
      | error e => simp [hWe, Except.map] at ran
      | ok res =>
        simp only [hWe, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact ⟨surplus, waitForEvent_wf wf st prep hParent hBody hHead hFresh res hWe⟩
    · cases hWf : waitFor st q prep (contextAt q prep.parent.context).commandLine with
      | error e => simp [hWf, Except.map] at ran
      | ok res =>
        simp only [hWf, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact ⟨surplus, waitFor_wf wf st prep hParent hBody hHead hFresh res hWf⟩
  · split at ran
    · cases hEx : explicitHook p st q prep with
      | error e => simp [hEx, Except.map] at ran
      | ok res =>
        simp only [hEx, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact ⟨surplus, explicitHook_wf wf p st prep hHead hFresh res hEx⟩
    · simp at ran
  · split at ran
    · cases hSm : showMonitors p st q prep with
      | error e => simp [hSm, Except.map] at ran
      | ok res =>
        simp only [hSm, Except.map, Except.ok.injEq, Plan.complete.injEq] at ran
        obtain ⟨rfl, rfl⟩ := ran
        exact ⟨surplus, showMonitors_wf wf p st prep hHead hFresh res hSm⟩
    · simp at ran
  · split at ran <;> simp at ran
  · split at ran <;> simp at ran
  · simp at ran

private theorem fireCommand_preserves_phase {q : QueueData} (wf : q.WellFormed surplus) (safe : QueueSafe p)
    {key : Option Nat} {item : Item} {cmd : Command}
    (st : State) (hBody : item.body = .command cmd)
    (hHead : (items q key).head? = some item) (hFresh : item.phase = .fresh)
    (next : QState) (ran : fireCommand p st q key item cmd = .ok next) :
    ∃ afterSurplus, next.queue.WellFormed afterSurplus ∧ next.queue.cfgFinished = q.cfgFinished := by
  unfold fireCommand at ran
  dsimp only at ran
  let gq := guard p st q item.client "begin" (contextAt q item.context).control
  have hGS : StructSame q gq := guard_structSame p st q _ _ _
  cases hPrep : prepare p st gq item cmd (p.metadata cmd.name) with
  | error e => simp [gq, hPrep, Except.bind] at ran
  | ok det =>
    obtain ⟨q1, prep, inv, failed⟩ := det
    simp only [gq, hPrep, Except.bind] at ran
    obtain ⟨hPS, hParent, hCmd⟩ := prepare_structSame p st gq item cmd (p.metadata cmd.name) (q1, prep, inv, failed) hPrep
    have hAllS := hGS.trans hPS
    have hWf1 : q1.WellFormed surplus := (wellFormedWith_none_iff q1).mp (((wellFormedWith_none_iff q).mpr wf).of_structSame hAllS)
    have hHd1 : (items q1 key).head? = some item := by rw [items, hAllS.queues]; exact hHead
    cases failed with
    | true =>
      simp only [↓reduceIte, Except.bind, enact] at ran
      cases hFin : finish p st q1 key prep (p.metadata cmd.name) .error with
      | error e => simp [hFin, Except.map] at ran
      | ok out =>
        simp only [hFin, Except.map, Except.ok.injEq] at ran
        subst ran
        obtain ⟨hWfF, hCfgF⟩ := finish_wf p st key prep (p.metadata cmd.name) .error item cmd
          ((wellFormedWith_none_iff q1).mpr hWf1) hParent hBody hHd1 (fun _ => hFresh) out hFin
        exact ⟨_, hWfF, hCfgF.trans hAllS.cfgFinished⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ran
      cases hPl : plan p st q1 prep with
      | error e => simp [hPl, Except.bind] at ran
      | ok choice =>
        simp only [hPl, Except.bind] at ran
        cases choice with
        | delegate =>
          obtain ⟨hWfD, hCfgD⟩ := runDelegated_wf hWf1 safe st prep inv (p.metadata cmd.name)
            hParent hBody hHd1 hFresh next ran
          exact ⟨surplus, hWfD, hCfgD.trans hAllS.cfgFinished⟩
        | complete data disp =>
          simp only [enact] at ran
          obtain ⟨afterSurplus, hWfP, hCfgP, hHdP, hFrP⟩ := plan_preserves_phase hWf1 p st prep hParent hBody hHd1 hFresh data disp hPl
          cases hFin : finish p st data key prep (p.metadata cmd.name) disp with
          | error e => simp [hFin, Except.map] at ran
          | ok out =>
            simp only [hFin, Except.map, Except.ok.injEq] at ran
            subst ran
            obtain ⟨hWfF, hCfgF⟩ := finish_wf p st key prep (p.metadata cmd.name) disp item cmd
              hWfP hParent hBody hHdP hFrP out hFin
            exact ⟨afterSurplus, hWfF, hCfgF.trans (hCfgP.trans hAllS.cfgFinished)⟩

theorem fireItem_preserves_phase {p : Params} {q : QueueData} {key : Option Nat} {item : Item}
    (wf : q.WellFormed surplus) (safe : QueueSafe p) (st : State)
    (head : (items q key).head? = some item) (ready : item.phase ≠ .waiting)
    (next : QState) (ran : fireItem p st q key item = .ok next) :
    ∃ afterSurplus, next.queue.WellFormed afterSurplus ∧ next.queue.cfgFinished = q.cfgFinished := by
  by_cases command : ∃ cmd, item.body = .command cmd ∧ item.phase = .fresh ∧
      ¬(item.client.isSome && (clientAt st item.client).isNone) = true
  · obtain ⟨cmd, body, fresh, alive⟩ := command
    have numberedSame := numbered_structSame q
    have wfNum := (wellFormedWith_none_iff (numbered q)).mp
      (((wellFormedWith_none_iff q).mpr wf).of_structSame numberedSame)
    have fired : fireCommand p st (numbered q) key item cmd = .ok next := by
      simpa only [fireItem, numbered, body, fresh, alive, Bool.false_eq_true, ite_false] using ran
    obtain ⟨updated, kept, config⟩ := fireCommand_preserves_phase wfNum safe st body
      (by rw [items, numberedSame.queues]; exact head) fresh next fired
    exact ⟨updated, kept, config.trans numberedSame.cfgFinished⟩
  · refine ⟨surplus, fireItem_wf_withCommand wf st head ready next ran ?_⟩
    intro cmd body fresh alive _
    exact (command ⟨cmd, body, fresh, alive⟩).elim

def QueueData.WellFormedInPhase (finished : Bool) (data : QueueData) : Prop :=
  ∃ surplus, data.WellFormed surplus ∧ data.cfgFinished = finished

theorem advance_preserves_queue_phase (p : Params) (q : QState) (scan : Scan)
    (safe : QueueSafe p) (wf : q.queue.WellFormed surplus) :
    match advance p q (action p q.queue scan) scan with
    | .ok (next, _) => next.queue.WellFormedInPhase q.queue.cfgFinished
    | .error result => result.HoldsQueue (QueueData.WellFormedInPhase q.queue.cfgFinished) := by
  cases selected : action p q.queue scan with
  | stop =>
    simp only [advance, stopped]
    split <;> exact ⟨surplus, wf, rfl⟩
  | outside _ => trivial
  | rescan => exact ⟨surplus, wf, rfl⟩
  | complete job =>
    simp only [advance]
    cases done : completeJob p q.state q.queue job with
    | error _ => trivial
    | ok data =>
      exact ⟨_, completeJob_wf_phase wf p q.state job (action_complete_mem p q.queue scan job selected)
        data done⟩
  | fire key item rest =>
    obtain ⟨head, ready⟩ := action_fire_spec p q.queue scan key item rest selected
    simp only [advance]
    cases ran : fireItem p q.state q.queue key item with
    | error _ => trivial
    | ok next => exact fireItem_preserves_phase wf safe q.state head ready next ran

theorem drain_preserves_queue_phase (p : Params) (fuel : Nat) (q : QState) (scan : Scan)
    (safe : QueueSafe p) (wf : q.queue.WellFormed surplus) :
    (drain p fuel q scan).HoldsQueue (QueueData.WellFormedInPhase q.queue.cfgFinished) := by
  have kept : ∀ fuel q scan,
      q.queue.WellFormedInPhase q.queue.cfgFinished →
      (drain p fuel q scan).HoldsQueue (QueueData.WellFormedInPhase q.queue.cfgFinished) := by
    intro fuel
    induction fuel with
    | zero =>
      intro q scan initial
      unfold drain
      split
      · unfold stopped
        split <;> exact initial
      · trivial
    | succ fuel ih =>
      intro q scan initial
      obtain ⟨_, wf, _⟩ := initial
      have step := advance_preserves_queue_phase p q scan safe wf
      unfold drain
      cases ran : advance p q (action p q.queue scan) scan with
      | error _ => simpa only [ran] using step
      | ok pair =>
        obtain ⟨next, nextScan⟩ := pair
        rw [ran] at step
        obtain ⟨updated, valid, config⟩ := step
        rw [← config]
        exact ih next nextScan ⟨updated, valid, rfl⟩
  exact kept fuel q scan ⟨surplus, wf, rfl⟩

end Tmuxspec.Server.Queue

namespace Tmuxspec.Server.Exec

private theorem advanceQueueCore_preserves_queue_phase (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (check skip : Bool) (q : QueueState) (scan : Queue.Scan) {surplus : Option Nat → Nat}
    (safe : Queue.QueueSafe (liveQueueParams params inputs p q check skip))
    (wf : q.queue.WellFormed surplus) :
    match advanceQueueCore params inputs p q (Queue.action p q.queue scan) scan check skip with
    | .ok (next, _) => next.queue.WellFormedInPhase q.queue.cfgFinished
    | .error result => result.HoldsQueue (Queue.QueueData.WellFormedInPhase q.queue.cfgFinished) := by
  let live := liveQueueParams params inputs p q check skip
  let act := Queue.action p q.queue scan
  have stepped := Queue.advance_preserves_queue_phase live q.toQState scan safe wf
  change (match Queue.advance live q.toQState act scan with
    | .ok (next, _) => next.queue.WellFormedInPhase q.queue.cfgFinished
    | .error result => result.HoldsQueue (Queue.QueueData.WellFormedInPhase q.queue.cfgFinished)) at stepped
  unfold advanceQueueCore
  cases ran : Queue.advance live q.toQState act scan with
  | error result =>
    rw [ran] at stepped
    simpa only [live, act, ran] using advancingFailure_holdsQueue stepped params inputs live q act check skip
  | ok pair =>
    obtain ⟨next, nextScan⟩ := pair
    rw [ran] at stepped
    obtain ⟨updated, valid, phase⟩ := stepped
    have routed := routeQueueReplies_structSame q.queue next.queue act
    have preserved := (Queue.wellFormedWith_none_iff _).mp
      (((Queue.wellFormedWith_none_iff _).mpr valid).of_structSame routed)
    simp only [live, act, ran]
    exact ⟨updated, preserved, routed.cfgFinished.trans phase⟩

theorem advanceQueue_preserves_queue_phase (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (check skip : Bool) (q : QueueState) (scan : Queue.Scan) {surplus : Option Nat → Nat}
    (safe : ∀ config current, Queue.QueueSafe (liveQueueParams config inputs p current check skip))
    (wf : q.queue.WellFormed surplus) :
    match advanceQueue params inputs p q (Queue.action p q.queue scan) scan check skip with
    | .ok (next, _) => next.queue.WellFormedInPhase q.queue.cfgFinished
    | .error result => result.HoldsQueue (Queue.QueueData.WellFormedInPhase q.queue.cfgFinished) := by
  let act := Queue.action p q.queue scan
  let localParams := clientKeyParams params q act
  let live := liveQueueParams localParams inputs p q
  unfold advanceQueue
  cases ran : stageClientKeys localParams inputs live q act with
  | error _ =>
    simp [act, localParams, live, ran, Except.mapError, Except.bind, Bind.bind, QueueResult.HoldsQueue]
  | ok staged =>
    obtain ⟨valid, config, _, updated, same⟩ := stageClientKeys_schedule p scan wf ran
    have stepped := advanceQueueCore_preserves_queue_phase localParams inputs p check skip staged updated
      (safe localParams staged) valid
    rw [config] at stepped
    simpa only [act, localParams, live, ran, Except.mapError, Except.bind, Bind.bind,
      same localParams inputs check skip] using stepped

theorem drainCommands_preserves_queue_phase (params : Params) (inputs : QueueInputs) (p : Queue.Params)
    (check skip : Bool) (fuel : Nat) (q : QueueState) (scan : Queue.Scan) {surplus : Option Nat → Nat}
    (safe : ∀ config current, Queue.QueueSafe (liveQueueParams config inputs p current check skip))
    (wf : q.queue.WellFormed surplus) :
    (drainCommands params inputs p fuel q scan check skip).HoldsQueue
      (Queue.QueueData.WellFormedInPhase q.queue.cfgFinished) := by
  induction fuel generalizing q scan surplus with
  | zero =>
    unfold drainCommands
    split
    · unfold Queue.stopped
      split <;> exact ⟨surplus, wf, rfl⟩
    · trivial
  | succ fuel ih =>
    unfold drainCommands
    have step := advanceQueue_preserves_queue_phase params inputs p check skip q scan safe wf
    cases ran : advanceQueue params inputs p q (Queue.action p q.queue scan) scan check skip with
    | error _ => simpa only [ran] using step
    | ok pair =>
      obtain ⟨next, nextScan⟩ := pair
      rw [ran] at step
      obtain ⟨updated, valid, phase⟩ := step
      rw [← phase]
      exact ih next nextScan valid

theorem drainCommands_checked_preserves_queue_phase (params : Params) (inputs : QueueInputs)
    (p : Queue.Params) (fuel : Nat) (q : QueueState) (scan : Queue.Scan) {surplus : Option Nat → Nat}
    (wf : q.queue.WellFormed surplus) :
    (drainCommands params inputs p fuel q scan).HoldsQueue
      (Queue.QueueData.WellFormedInPhase q.queue.cfgFinished) :=
  drainCommands_preserves_queue_phase params inputs p true false fuel q scan
    (fun config current => liveQueueParams_queueSafe config inputs p current) wf

theorem splitPaneWait_live_or_resumed {data : Queue.QueueData} {before after : State} {pane id : Nat}
    (wf : data.WellFormed) (p : Queue.Params)
    (registered : Queue.splitPaneWaiter pane id ∈ data.eventWaiters)
    (live : (paneById before pane).isSome = true) :
    (paneById after pane).isSome = true ∨
      ∃ payload ∈ removedPaneWaits data before after, ∀ out,
        Queue.notifyEventWaiters p after data payload = .ok out →
        Queue.splitPaneWaiter pane id ∉ out.eventWaiters ∧
          ∃ resumed : List Nat, resumed.Nodup ∧ id ∈ resumed ∧
            out.queues = (Queue.continueItems data resumed).queues := by
  have binding : (pane, id) ∈ data.paneWaits :=
    List.mem_filterMap.mpr ⟨Queue.splitPaneWaiter pane id, registered, rfl⟩
  cases afterPane : paneById after pane with
  | some _ => exact Or.inl rfl
  | none =>
    rcases removedPaneWaits_observes (after := after) binding live with alive | staged
    · simp [afterPane] at alive
    · exact Or.inr ⟨{ name := Queue.paneWaitName pane }, staged, fun _ ran =>
        Queue.notifyEventWaiters_removedPane wf p after pane id registered afterPane ran⟩

end Tmuxspec.Server.Exec
