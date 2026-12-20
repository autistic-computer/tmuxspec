import Tmuxspec.Server.HooksThm
import Tmuxspec.Server.QueueWaitThm

namespace Tmuxspec.Server.Queue

open Parse (bytes)

def setHookECmd (name : Bytes) : Command :=
  { argv := [bytes "set-hook", bytes "-E", name]
    group := 0
    line := 0
    flags := [(Parse.Args.ascii 'E', { count := 1, values := [], missingFirst := false })]
    args := [.text name] }

theorem setHookECmd_nameStr (name : Bytes) : cmdNameStr (setHookECmd name) = "set-hook" := by
  have h : String.fromUTF8! ⟨(bytes "set-hook").toArray⟩ = "set-hook" := by decide +kernel
  exact h

theorem setHookECmd_flags (name : Bytes) :
    (setHookECmd name).has 'E' = true ∧
    (setHookECmd name).has 'B' = false ∧
    (setHookECmd name).has 'R' = false :=
  ⟨rfl, rfl, rfl⟩

theorem hooks_formats_payload_fields (ev : Hooks.Payload) :
    Hooks.formats ev =
      (bytes "hook", ev.name) :: (bytes "hook_event", ev.name) ::
        ev.fields.map (fun (key, value) => (bytes "hook_" ++ key, value)) := rfl

theorem enqueueEvent_enqueues_and_notifies (p : Params) (st : State) (q : QueueData)
    (payload : Hooks.Payload)
    (hReg : Hooks.registered p.given.catalog (payload.snapshot.getD st) payload.name = true) :
    enqueueEvent p st q payload true =
      (enqueueHook p (payload.snapshot.getD st) q payload.name payload.target (Hooks.formats payload)).bind
        (fun d => notifyEventWaiters p st d payload) := by
  unfold enqueueEvent
  simp [hReg, Bind.bind, Except.bind]

theorem enqueueEvent_suppressed_skips_hook_still_notifies (p : Params) (st : State) (q : QueueData)
    (payload : Hooks.Payload) :
    enqueueEvent p st q payload false = notifyEventWaiters p st q payload := by
  unfold enqueueEvent
  simp [Bind.bind, Except.bind]

theorem enqueueEvent_unregistered_skips_hook_still_notifies (p : Params) (st : State) (q : QueueData)
    (payload : Hooks.Payload) (hooks : Bool)
    (hUnreg : Hooks.registered p.given.catalog (payload.snapshot.getD st) payload.name = false) :
    enqueueEvent p st q payload hooks = notifyEventWaiters p st q payload := by
  unfold enqueueEvent
  simp [hUnreg, Bind.bind, Except.bind]

theorem setHookE_missing_arg_errors (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (hEmpty : prep.command.args = []) :
    explicitHook p st q prep = .ok (hookFailure st q prep (bytes "missing argument")) := by
  simp [explicitHook, hEmpty, pure, Except.pure]

theorem setHookE_too_many_args_errors (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (hFire : prep.command.has 'E' = true) (hNonEmpty : prep.command.args ≠ [])
    (hMany : prep.command.args.length ≠ 1) :
    explicitHook p st q prep = .ok (hookFailure st q prep (bytes "too many arguments")) := by
  have hNE : prep.command.args.isEmpty = false := by cases h : prep.command.args <;> simp_all
  have hLen : (prep.command.args.length != 1) = true := by simp [hMany]
  simp [explicitHook, hNE, hFire, hLen, pure, Except.pure]

theorem setHookE_nonuser_errors (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (arg : Parse.Value) (evName : Bytes)
    (hFire : prep.command.has 'E' = true) (hArgs : prep.command.args = [arg])
    (hExp : expand p st q prep (valueText arg) = .ok evName)
    (hNotUser : Options.isUser evName = false) :
    explicitHook p st q prep = .ok (hookFailure st q prep (bytes "event name must start with @")) := by
  simp [explicitHook, hFire, hArgs, hExp, hNotUser, Bind.bind, Except.bind, pure, Except.pure]

theorem setHookE_fires_event_with_payload (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (arg : Parse.Value) (evName : Bytes)
    (hFire : prep.command.has 'E' = true) (hArgs : prep.command.args = [arg])
    (hExp : expand p st q prep (valueText arg) = .ok evName)
    (hUser : Options.isUser evName = true) :
    let payload : Hooks.Payload := ⟨evName, prep.target,
      Hooks.clientFields st prep.client ++ Hooks.targetFields st prep.target, some st⟩
    explicitHook p st q prep =
      (enqueueEvent p st q payload (!eventHooksSuppressed p q prep.parent)).map (·, .normal) := by
  unfold explicitHook
  simp only [hArgs, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hFire, List.length_cons,
    List.length_nil, bne_self_eq_false, Bool.and_false, List.headD_cons, Bind.bind, Except.bind,
    hExp, hUser, Bool.not_true, Pure.pure, Except.pure, Except.map]

theorem setHookR_missing_hook_noop (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (arg : Parse.Value) (rest : List Parse.Value) (evName : Bytes)
    (hNoE : prep.command.has 'E' = false) (hArgs : prep.command.args = arg :: rest)
    (hExp : expand p st q prep (valueText arg) = .ok evName)
    (hNone : hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st prep.target)) evName = none) :
    explicitHook p st q prep = .ok (q, .normal) := by
  simp [explicitHook, enqueueHook, hArgs, hNoE, hExp, hNone, Bind.bind, Except.bind, pure, Except.pure]

theorem monitorStep_unset_removes_monitor_keeps_option (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (owner : Options.Node) (spec : Hooks.Subscription)
    (hName : prep.command.name = bytes "set-hook")
    (hNoE : prep.command.has 'E' = false) (hB : prep.command.has 'B' = true)
    (hU : prep.command.has 'u' = true)
    (hReq : monitorRequest prep = .ok (owner, spec)) :
    monitorStep p st q prep =
      some (⟨st, .ok, [], none, none, []⟩,
        { q with hookMonitors := q.hookMonitors.filter (fun m => m.owner != owner || m.spec.name != spec.name) }) := by
  unfold monitorStep
  simp [hName, hNoE, hB, hReq, hU, Bind.bind, Except.bind, pure, Except.pure]

theorem monitorStep_installs_monitor (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (owner : Options.Node) (spec : Hooks.Subscription)
    (hName : prep.command.name = bytes "set-hook")
    (hNoE : prep.command.has 'E' = false) (hB : prep.command.has 'B' = true)
    (hNoU : prep.command.has 'u' = false)
    (hReq : monitorRequest prep = .ok (owner, spec))
    (rawVal : Option Bytes)
    (hVal : (if (!prep.command.has 'o' || (Options.options_get_only Options.catalog st.options owner spec.name).isNone) &&
          prep.command.has 'F' then
        (prep.command.args.head?.map valueText).mapM (expand p st q prep)
      else .ok (prep.command.args.head?.map valueText)) = .ok rawVal) :
    let localEntry := Options.options_get_only Options.catalog st.options owner spec.name
    let existing := localEntry.map (fun (_, e) => Options.options_to_string p.given.convert
      Options.catalog e none false)
    let update := !prep.command.has 'o' || localEntry.isNone
    let finalVal := if !update then existing.getD [] else
      match rawVal with
      | none => existing.getD []
      | some v => (if prep.command.has 'a' then existing.getD [] else []) ++ v
    let options := Options.options_replace st.options owner ⟨spec.name, .scalar (.string finalVal)⟩
    let monitor : Hooks.Monitor :=
      { owner, spec, target := prep.target, truthOnly := prep.command.has 'T'
        session := match owner with
          | .server | .globalSession | .globalWindow => none
          | _ => prep.target.session
        due := q.alerts.now + 1 }
    let monitors := q.hookMonitors.filter (fun m => m.owner != owner || m.spec.name != spec.name)
    monitorStep p st q prep =
      some (⟨{ st with options }, .ok, [], none, none, []⟩,
        { q with hookMonitors := monitors ++ [monitor] }) := by
  unfold monitorStep
  simp only [hName, bne_self_eq_false, hNoE, Bool.or_self, hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, hReq, hNoU]
  by_cases hU : ((!prep.command.has 'o' ||
      (Options.options_get_only Options.catalog st.options owner spec.name).isNone) &&
      prep.command.has 'F') = true
  · simp only [hU, ↓reduceIte] at hVal ⊢
    simp only [hVal, Pure.pure, Except.pure]
    cases owner <;> rfl
  · simp only [hU, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hVal ⊢
    subst hVal
    simp only [Pure.pure, Except.pure]
    cases owner <;> rfl

theorem monitorStep_validation_errors (p : Params) (st : State) (q : QueueData)
    (prep : Prepared) (msg : Bytes)
    (hName : prep.command.name = bytes "set-hook")
    (hNoE : prep.command.has 'E' = false) (hB : prep.command.has 'B' = true)
    (hErr : monitorRequest prep = .error msg) :
    monitorStep p st q prep = some (hookErrorStep st msg, q) := by
  unfold monitorStep
  simp [hName, hNoE, hB, hErr, Bind.bind, Except.bind]

theorem sampleMonitor_not_due_noop (p : Params) (st : State) (q : QueueData) (monitor : Hooks.Monitor)
    (hNotDue : q.alerts.now < monitor.due) :
    sampleMonitor p st q monitor = .ok (q, monitor) := by
  unfold sampleMonitor
  simp [hNotDue, pure, Except.pure]

theorem sampleMonitor_single_target_baseline_and_change (p : Params) (st : State) (q : QueueData)
    (monitor : Hooks.Monitor) (target : Find.FindState) (val : Bytes)
    (hDue : monitor.due ≤ q.alerts.now)
    (hTargets : Hooks.monitorTargets st monitor = [target])
    (hSingle : monitor.spec.subject ≠ .allPanes ∧ monitor.spec.subject ≠ .allWindows)
    (hExpand : p.expand p.given st q { current := target } target [] monitor.spec.template = some val) :
    let key := monitorKey monitor.spec.subject target
    let old := get monitor.previous key
    (old = none →
      sampleMonitor p st q monitor = .ok (q, { monitor with
        previous := put monitor.previous key val
        due := q.alerts.now + 1 })) ∧
    (∀ prev, old = some prev → monitor.truthOnly = true → (val = [] ∨ val = bytes "0") →
      sampleMonitor p st q monitor = .ok (q, { monitor with
        previous := put monitor.previous key val
        due := q.alerts.now + 1 })) ∧
    (∀ prev, old = some prev → prev ≠ val →
      (monitor.truthOnly = false ∨ (!val.isEmpty && val != bytes "0") = true) →
      let ev := monitorPayload monitor st target val prev
      sampleMonitor p st q monitor =
        (do
          let q1 ← enqueueHook p st q ev.name ev.target (Hooks.formats ev) none (some monitor.owner) true
          let q2 ← notifyEventWaiters p st q1 ev
          return (q2, { monitor with
            previous := put monitor.previous key val
            count := ⟨monitor.count.fires + 1, q.alerts.now⟩
            due := q.alerts.now + 1 }))) := by
  have hNotLt : ¬(q.alerts.now < monitor.due) := Nat.not_lt.mpr hDue
  cases hS : monitor.spec.subject with
  | allPanes => exact (hSingle.1 hS).elim
  | allWindows => exact (hSingle.2 hS).elim
  | session | window _ | pane _ =>
    refine ⟨?_, ?_, ?_⟩
    · intro hOld
      unfold sampleMonitor
      simp [hNotLt, hS, hTargets, hExpand, hOld, Hooks.monitorChange,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    · intro prev hOld hTruth hFalsy
      have hChg : Hooks.monitorChange monitor.truthOnly (some prev) val = false := by
        unfold Hooks.monitorChange
        rw [hTruth]
        rcases hFalsy with rfl | rfl <;> simp
      unfold sampleMonitor
      simp [hNotLt, hS, hTargets, hExpand, hOld, hChg,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    · intro prev hOld hNe hOk
      have hChg : Hooks.monitorChange monitor.truthOnly (some prev) val = true := by
        unfold Hooks.monitorChange
        have hNeB : (prev != val) = true := by simp [hNe]
        rcases hOk with hF | hT
        · simp [hNeB, hF]
        · simp [hNeB, hT]
      unfold sampleMonitor
      simp only [hNotLt, ↓reduceIte, hS, hTargets, List.foldlM_cons, List.foldlM_nil,
        hExpand, hOld, hChg, Option.getD_some, Bind.bind, Except.bind, Pure.pure, Except.pure]
      cases hEnq : enqueueHook p st q (monitorPayload monitor st target val prev).name
        (monitorPayload monitor st target val prev).target
        (Hooks.formats (monitorPayload monitor st target val prev)) none (some monitor.owner) true with
      | error _ => simp [hS, hEnq, Bind.bind, Except.bind]
      | ok q1 =>
        cases hNot : notifyEventWaiters p st q1 (monitorPayload monitor st target val prev) <;>
          simp [hS, hEnq, hNot, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem eventHook_self_firing_runs_once_with_payload (p : Params) (st : State) (evName : Bytes)
    (owner : Options.Node) (entry : Options.Entry) (bodyText : Bytes)
    (item : Item) (q : QueueData)
    (hCurrent : p.literalCaller = true)
    (hClients : st.clients = [])
    (hUser : Options.isUser evName = true)
    (hReg : Hooks.registered p.given.catalog st evName = true)
    (hMeta : (p.metadata (bytes "set-hook")).targetClient = none ∧
      (p.metadata (bytes "set-hook")).source = none ∧
      (p.metadata (bytes "set-hook")).afterHook = false)
    (hTarget : ∀ (inv : Invocation), inv.client = none →
      ∃ t, targetFor p (toFind p.given st) inv none (setHookECmd evName) (p.metadata (bytes "set-hook")).target = .ok (t, none, false) ∧
        hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st t)) evName = some (owner, entry) ∧
        hookEntryValues entry = [(0, bodyText)] ∧
        p.hookCommands st owner evName 0 bodyText = some [setHookECmd evName])
    (hExpand : ∀ d prep, expand p st d prep evName = .ok evName)
    (hQueues : q.queues = [(none, [item])])
    (hJobs : q.jobs = [])
    (hEvWaiters : q.eventWaiters = [])
    (hItem : item.client = none ∧ item.phase = .fresh ∧ item.body = .command (setHookECmd evName))
    (hTopCtx : (contextAt q item.context).noHooks = false)
    (hFuel : p.fuel = f + 4) :
    ∃ hookCtx : Context, ∃ final : QState,
      run p ⟨st, q⟩ = .done final ∧
      hookCtx.noHooks = true ∧ hookCtx.globalHook = true ∧
      get hookCtx.formats (bytes "hook") = some evName ∧
      get hookCtx.formats (bytes "hook_event") = some evName ∧
      (∃ t, hookCtx.formats = Hooks.formats ⟨evName, t, Hooks.clientFields st none ++ Hooks.targetFields st t, some st⟩) ∧
      (get final.queue.hookCounts (owner, evName)).map (·.fires) =
        some (((get q.hookCounts (owner, evName)).getD {}).fires + 1) ∧
      (∀ entry ∈ final.queue.queues, entry.2 = []) := by
  have hStart : startScan st = ⟨[none], false⟩ := by simp [startScan, hClients]
  have hSrvCl : (toFind p.given st).clients = [] := by simp [toFind, hClients]
  have hCurCl : ∀ cur, Find.Resolution.currentClient (toFind p.given st) ⟨none, cur⟩ = none := by
    intro cur
    unfold Find.Resolution.currentClient
    cases Find.Resolution.bestSession (toFind p.given st) {} (fun _ => true) <;>
      simp [Find.Resolution.bestClient, hSrvCl]
  have hFindCl : ∀ cur, Find.findClient (toFind p.given st) ⟨none, cur⟩ none = none := by
    intro cur; unfold Find.findClient; exact hCurCl cur
  obtain ⟨hPF, _, _⟩ := phase_ne_waiting
  have hNameEq : (setHookECmd evName).name = bytes "set-hook" := rfl
  have hStep1 : ∃ q1 hookItem hookCtx t,
      advance p ⟨st, q⟩ (action p q ⟨[none], false⟩) ⟨[none], false⟩ = .ok (⟨st, q1⟩, ⟨[none], true⟩) ∧
      q1.queues = [(none, [hookItem])] ∧ q1.jobs = [] ∧ q1.eventWaiters = [] ∧
      hookItem.client = none ∧ hookItem.phase = .fresh ∧ hookItem.body = .command (setHookECmd evName) ∧
      contextAt q1 hookItem.context = hookCtx ∧
      hookCtx.noHooks = true ∧ hookCtx.globalHook = true ∧
      hookCtx.formats = Hooks.formats ⟨evName, t, Hooks.clientFields st none ++ Hooks.targetFields st t, some st⟩ ∧
      q1.hookCounts = put q.hookCounts (owner, evName)
        ⟨((get q.hookCounts (owner, evName)).getD {}).fires + 1, p.time (q.number + 1)⟩ := by
    have hAct : action p q ⟨[none], false⟩ = .fire none item [none] := by
      unfold action; simp [items, hQueues, get, hItem.2.1, hPF]
    rw [hAct]
    let qNum := numbered q
    let qG := guard p st qNum none "begin" (contextAt qNum item.context).control
    have hGS := guard_structSame p st qNum none "begin" (contextAt qNum item.context).control
    have hGQ : qG.queues = [(none, [item])] := hGS.queues.trans hQueues
    have hGJ : qG.jobs = [] := hGS.jobs.trans hJobs
    have hGEv : qG.eventWaiters = [] := hGS.eventWaiters.trans hEvWaiters
    have hGHC : qG.hookCounts = q.hookCounts := by
      have : ∀ (d : QueueData) (k : Option Nat) (kind : String) (ctrl : Bool),
          (guard p st d k kind ctrl).hookCounts = d.hookCounts := by
        intro d k kind ctrl; cases k <;> by_cases hC : d.capture <;> simp [guard, hC, emit]
        all_goals split <;> rfl
      exact this qNum none "begin" _
    have hGN : qG.number = q.number + 1 := by
      have : ∀ (d : QueueData) (k : Option Nat) (kind : String) (ctrl : Bool),
          (guard p st d k kind ctrl).number = d.number := by
        intro d k kind ctrl; cases k <;> by_cases hC : d.capture <;> simp [guard, hC, emit]
        all_goals split <;> rfl
      exact this qNum none "begin" _
    have hInvCl : (invocationFor p st qG item).client = none := by
      unfold invocationFor; simp only [hItem.1]; split <;> simp [Option.orElse, hCurCl]
    obtain ⟨t, hTarg, hOpt, hVals, hCmds⟩ := hTarget (invocationFor p st qG item) hInvCl
    let prep0 : Prepared := ⟨none, none, t, item, setHookECmd evName⟩
    have hPrep : prepare p st qG item (setHookECmd evName) (p.metadata (bytes "set-hook")) =
        .ok (qG, prep0, invocationFor p st qG item, false) := by
      unfold prepare; dsimp only
      have hTC := hMeta.1; have hSrc := hMeta.2.1
      have hSrcEq : targetFor p (toFind p.given st) (invocationFor p st qG item) none (setHookECmd evName) none =
          .ok ((Find.fromClient (toFind p.given st) none {}).getD {}, none, false) := rfl
      simp only [hTC, Option.bind_none, hInvCl, hFindCl, Option.isSome_none, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, hSrc, hSrcEq, Pure.pure, Except.pure, Bind.bind,
        Except.bind, Option.elim_none, hTarg, prep0]
    let payload : Hooks.Payload := ⟨evName, t, Hooks.clientFields st none ++ Hooks.targetFields st t, some st⟩
    let hookCtx : Context := {
      current := validCurrent (toFind p.given st) (Hooks.recover p.given st t)
      savedTarget := saveContextTarget st (validCurrent (toFind p.given st) (Hooks.recover p.given st t))
      noHooks := true
      formats := Hooks.formats payload
      globalHook := true }
    have hNotSup : eventHooksSuppressed p qG item = false := by
      unfold eventHooksSuppressed
      have hNH : (contextAt qG item.context).noHooks = false := by
        simp [contextAt, hGS.contexts]; exact hTopCtx
      simp [hNH]
    have hEnq : ∃ q1 hookItem,
        enqueueEvent p st qG payload true = .ok q1 ∧
        q1.queues = [(none, [item, hookItem])] ∧ q1.jobs = [] ∧ q1.eventWaiters = [] ∧
        hookItem.client = none ∧ hookItem.phase = .fresh ∧ hookItem.body = .command (setHookECmd evName) ∧
        contextAt q1 hookItem.context = hookCtx ∧
        q1.hookCounts = put q.hookCounts (owner, evName)
          ⟨((get q.hookCounts (owner, evName)).getD {}).fires + 1, p.time (q.number + 1)⟩ := by
      rw [enqueueEvent_enqueues_and_notifies p st qG payload hReg]
      dsimp only [payload, Option.getD_some]
      unfold enqueueHook
      simp only [hOpt, Bind.bind, Except.bind, hVals, List.foldlM_cons, List.foldlM_nil,
        Bool.false_eq_true, ↓reduceIte, hCmds, Pure.pure, Except.pure, commandBodies,
        List.map_cons, List.map_nil, Option.map_none, Option.all_none, Option.any_none]
      let qC := countHook p qG owner evName
      let fc := freshContext qC hookCtx
      let qApp := append fc.1 none fc.2 [.command (setHookECmd evName)]
      let hookItem : Item := {
        id := fc.1.nextId
        client := none
        context := fc.2
        body := .command (setHookECmd evName)
        phase := .fresh }
      have hAppQ : qApp.queues = [(none, [item, hookItem])] := by
        have hFcQ : fc.1.queues = [(none, [item])] := hGQ
        simp [qApp, append, mkItems, setItems, items, hFcQ, get, put, hookItem]
      have hAppEv : qApp.eventWaiters = [] := hGEv
      have hNotify : notifyEventWaiters p st qApp payload = .ok { qApp with eventWaiters := [] } := by
        unfold notifyEventWaiters
        simp [hAppEv, Bind.bind, Except.bind, Pure.pure, Except.pure]
      refine ⟨{ qApp with eventWaiters := [] }, hookItem, ?_, hAppQ, hGJ, rfl, rfl, rfl, rfl, ?_, ?_⟩
      · change Except.bind (Except.ok qApp) (fun d => notifyEventWaiters p st d payload) = _
        exact hNotify
      · change contextAt qApp fc.2 = hookCtx
        have hCtxEq : qApp.contexts = put qC.contexts qC.nextId hookCtx := rfl
        simp [contextAt, hCtxEq, fc, freshContext, get_put_same]
      · change qC.hookCounts = _
        simp [qC, countHook, hGHC, hGN]
    obtain ⟨q1, hookItem, hEnqEq, hQ1, hJ1, hEv1, hHCl, hHPh, hHBod, hHCtx, hHCount⟩ := hEnq
    have hFire : fireItem p st q none item =
        .ok ⟨st, setItems (guard p st q1 none "end" (contextAt q1 item.context).control) none [hookItem]⟩ := by
      unfold fireItem
      simp only [hItem.2.1, hItem.2.2, hItem.1, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold fireCommand; dsimp only
      have hQGEq : guard p st qNum item.client "begin" (contextAt qNum item.context).control = qG := by
        simp only [qG, hItem.1]
      change (Except.bind (prepare p st (guard p st qNum item.client "begin" (contextAt qNum item.context).control) item (setHookECmd evName) (p.metadata (setHookECmd evName).name)) _) = _
      rw [hQGEq, hNameEq, hPrep]
      simp only [Except.bind, Bool.false_eq_true, ↓reduceIte]
      have hPlan : plan p st qG prep0 = (explicitHook p st qG prep0).map (fun pair => Plan.complete pair.1 pair.2) := by
        unfold plan
        change (match cmdNameStr (setHookECmd evName) with
          | "if-shell" => _ | "run-shell" => _ | "source-file" => _ | "wait-for" => _
          | "set-hook" => if prep0.command.has 'E' || (!prep0.command.has 'B' && prep0.command.has 'R') then
              Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2) (explicitHook p st qG prep0)
            else .ok .delegate
          | "show-hooks" => _ | "confirm-before" | "command-prompt" => _ | _ => _) = _
        rw [setHookECmd_nameStr evName]
        obtain ⟨hE, _, _⟩ := setHookECmd_flags evName
        simp [prep0, hE]
      rw [hPlan]
      have hExpl := setHookE_fires_event_with_payload p st qG prep0 (.text evName) evName
        (setHookECmd_flags evName).1 rfl (hExpand qG prep0) hUser
      rw [hExpl]
      change Except.bind (Except.map _ (Except.map _ (enqueueEvent p st qG payload (!eventHooksSuppressed p qG item)))) _ = _
      rw [hNotSup]
      simp only [Bool.not_false, hEnqEq, Except.map, Except.bind, enact]
      unfold finish applyHooks
      have hNE : (Disposition.normal == Disposition.error) = false := rfl
      have hAF : (p.metadata (bytes "set-hook")).afterHook = false := hMeta.2.2
      simp only [prep0, hItem.1, hNE, hAF, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]
      have hGQ1 : (guard p st q1 none "end" (contextAt q1 item.context).control).queues = [(none, [item, hookItem])] :=
        (guard_structSame p st q1 none "end" (contextAt q1 item.context).control).queues.trans hQ1
      simp [items, hGQ1, get]
    let qEnd1 := guard p st q1 none "end" (contextAt q1 item.context).control
    have hGE1 := guard_structSame p st q1 none "end" (contextAt q1 item.context).control
    let qOut1 := setItems qEnd1 none [hookItem]
    have hOut1Q : qOut1.queues = [(none, [hookItem])] := by
      have hGQ1 : qEnd1.queues = [(none, [item, hookItem])] := hGE1.queues.trans hQ1
      simp [qOut1, setItems, hGQ1, put]
    have hOut1HC : qOut1.hookCounts = put q.hookCounts (owner, evName)
        ⟨((get q.hookCounts (owner, evName)).getD {}).fires + 1, p.time (q.number + 1)⟩ := by
      have : ∀ (d : QueueData) (k : Option Nat) (kind : String) (ctrl : Bool),
          (guard p st d k kind ctrl).hookCounts = d.hookCounts := by
        intro d k kind ctrl; cases k <;> by_cases hC : d.capture <;> simp [guard, hC, emit]
        all_goals split <;> rfl
      exact (this q1 none "end" _).trans hHCount
    have hNotWait1 : (itemAt qOut1 item.id).any (·.phase == .waiting) = false := by
      simp only [itemAt, hOut1Q, List.findSome?_cons, List.findSome?_nil, List.find?_cons, List.find?_nil]
      cases (hookItem.id == item.id) <;> simp [hHPh]
    refine ⟨qOut1, hookItem, hookCtx, t, ?_, hOut1Q, hGE1.jobs.trans hJ1, hGE1.eventWaiters.trans hEv1,
      hHCl, hHPh, hHBod, ?_, rfl, rfl, rfl, hOut1HC⟩
    · unfold advance; dsimp only
      change (match fireItem p st q none item with | _ => _) = _
      rw [hFire]
      change (Except.ok (QState.mk st qOut1, Scan.mk [none] (false || (item.phase == .fresh && !((itemAt qOut1 item.id).any (·.phase == .waiting))))) : Except Result _) = _
      rw [hNotWait1, hItem.2.1]; rfl
    · change contextAt qEnd1 hookItem.context = hookCtx
      simp [contextAt, hGE1.contexts]; exact hHCtx
  obtain ⟨q1, hookItem, hookCtx, t, hAdv1, hQ1, hJ1, hEv1, hHCl, hHPh, hHBod, hHCtx, hNH, hGH, hFmt, hHC1⟩ := hStep1
  have hStep2 : ∃ q2,
      advance p ⟨st, q1⟩ (action p q1 ⟨[none], true⟩) ⟨[none], true⟩ = .ok (⟨st, q2⟩, ⟨[none], true⟩) ∧
      q2.queues = [(none, [])] ∧ q2.jobs = [] ∧ q2.hookCounts = q1.hookCounts := by
    have hAct : action p q1 ⟨[none], true⟩ = .fire none hookItem [none] := by
      unfold action; simp [items, hQ1, get, hHPh, hPF]
    rw [hAct]
    let qNum := numbered q1
    let qG := guard p st qNum none "begin" (contextAt qNum hookItem.context).control
    have hGS := guard_structSame p st qNum none "begin" (contextAt qNum hookItem.context).control
    have hGQ : qG.queues = [(none, [hookItem])] := hGS.queues.trans hQ1
    have hGJ : qG.jobs = [] := hGS.jobs.trans hJ1
    have hGEv : qG.eventWaiters = [] := hGS.eventWaiters.trans hEv1
    have hGHC : qG.hookCounts = q1.hookCounts := by
      have : ∀ (d : QueueData) (k : Option Nat) (kind : String) (ctrl : Bool),
          (guard p st d k kind ctrl).hookCounts = d.hookCounts := by
        intro d k kind ctrl; cases k <;> by_cases hC : d.capture <;> simp [guard, hC, emit]
        all_goals split <;> rfl
      exact this qNum none "begin" _
    have hInvCl : (invocationFor p st qG hookItem).client = none := by
      unfold invocationFor; simp only [hHCl]; split <;> simp [Option.orElse, hCurCl]
    obtain ⟨t2, hTarg2, _, _, _⟩ := hTarget (invocationFor p st qG hookItem) hInvCl
    let prep2 : Prepared := ⟨none, none, t2, hookItem, setHookECmd evName⟩
    have hPrep2 : prepare p st qG hookItem (setHookECmd evName) (p.metadata (bytes "set-hook")) =
        .ok (qG, prep2, invocationFor p st qG hookItem, false) := by
      unfold prepare; dsimp only
      have hTC := hMeta.1; have hSrc := hMeta.2.1
      have hSrcEq : targetFor p (toFind p.given st) (invocationFor p st qG hookItem) none (setHookECmd evName) none =
          .ok ((Find.fromClient (toFind p.given st) none {}).getD {}, none, false) := rfl
      simp only [hTC, Option.bind_none, hInvCl, hFindCl, Option.isSome_none, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, hSrc, hSrcEq, Pure.pure, Except.pure, Bind.bind,
        Except.bind, Option.elim_none, hTarg2, prep2]
    have hSup2 : eventHooksSuppressed p qG hookItem = true := by
      apply no_global_event_hooks p qG hookItem
      · have hC : contextAt qG hookItem.context = contextAt q1 hookItem.context := by
          unfold contextAt; rw [hGS.contexts]; rfl
        rw [hC, hHCtx]; exact hNH
      · have hC : contextAt qG hookItem.context = contextAt q1 hookItem.context := by
          unfold contextAt; rw [hGS.contexts]; rfl
        rw [hC, hHCtx]; exact hGH
    have hFire2 : fireItem p st q1 none hookItem =
        .ok ⟨st, setItems (guard p st { qG with eventWaiters := [] } none "end" (contextAt { qG with eventWaiters := [] } hookItem.context).control) none []⟩ := by
      unfold fireItem
      simp only [hHPh, hHBod, hHCl, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold fireCommand; dsimp only
      have hQGEq : guard p st qNum hookItem.client "begin" (contextAt qNum hookItem.context).control = qG := by
        simp only [qG, hHCl]
      change (Except.bind (prepare p st (guard p st qNum hookItem.client "begin" (contextAt qNum hookItem.context).control) hookItem (setHookECmd evName) (p.metadata (setHookECmd evName).name)) _) = _
      rw [hQGEq, hNameEq, hPrep2]
      simp only [Except.bind, Bool.false_eq_true, ↓reduceIte]
      have hPlan : plan p st qG prep2 = (explicitHook p st qG prep2).map (fun pair => Plan.complete pair.1 pair.2) := by
        unfold plan
        change (match cmdNameStr (setHookECmd evName) with
          | "if-shell" => _ | "run-shell" => _ | "source-file" => _ | "wait-for" => _
          | "set-hook" => if prep2.command.has 'E' || (!prep2.command.has 'B' && prep2.command.has 'R') then
              Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2) (explicitHook p st qG prep2)
            else .ok .delegate
          | "show-hooks" => _ | "confirm-before" | "command-prompt" => _ | _ => _) = _
        rw [setHookECmd_nameStr evName]
        obtain ⟨hE, _, _⟩ := setHookECmd_flags evName
        simp [prep2, hE]
      rw [hPlan]
      have hExpl := setHookE_fires_event_with_payload p st qG prep2 (.text evName) evName
        (setHookECmd_flags evName).1 rfl (hExpand qG prep2) hUser
      rw [hExpl]
      have hEnq2 : enqueueEvent p st qG
          ⟨evName, t2, Hooks.clientFields st none ++ Hooks.targetFields st t2, some st⟩
          (!eventHooksSuppressed p qG hookItem) = .ok { qG with eventWaiters := [] } := by
        rw [hSup2, Bool.not_true, enqueueEvent_suppressed_skips_hook_still_notifies]
        unfold notifyEventWaiters
        simp [hGEv, Bind.bind, Except.bind, Pure.pure, Except.pure]
      change Except.bind (Except.map _ (Except.map _ (enqueueEvent p st qG _ (!eventHooksSuppressed p qG hookItem)))) _ = _
      rw [hEnq2]
      simp only [Except.map, Except.bind, enact]
      unfold finish applyHooks
      have hNE : (Disposition.normal == Disposition.error) = false := rfl
      have hAF : (p.metadata (bytes "set-hook")).afterHook = false := hMeta.2.2
      simp only [prep2, hHCl, hNE, hAF, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]
      have hGQ2 : (guard p st { qG with eventWaiters := [] } none "end" (contextAt { qG with eventWaiters := [] } hookItem.context).control).queues = [(none, [hookItem])] :=
        (guard_structSame p st { qG with eventWaiters := [] } none "end" (contextAt { qG with eventWaiters := [] } hookItem.context).control).queues.trans hGQ
      simp [items, hGQ2, get]
    let qEnd2 := guard p st { qG with eventWaiters := [] } none "end" (contextAt { qG with eventWaiters := [] } hookItem.context).control
    have hGE2 := guard_structSame p st { qG with eventWaiters := [] } none "end" (contextAt { qG with eventWaiters := [] } hookItem.context).control
    let qOut2 := setItems qEnd2 none []
    have hOut2Q : qOut2.queues = [(none, [])] := by
      have hGQ2 : qEnd2.queues = [(none, [hookItem])] := hGE2.queues.trans hGQ
      simp [qOut2, setItems, hGQ2, put]
    have hOut2HC : qOut2.hookCounts = q1.hookCounts := hGHC
    refine ⟨qOut2, ?_, hOut2Q, hGE2.jobs.trans hGJ, hOut2HC⟩
    unfold advance; dsimp only
    change (match fireItem p st q1 none hookItem with | _ => _) = _
    rw [hFire2]
    change (Except.ok (QState.mk st qOut2, Scan.mk [none] (true || _)) : Except Result _) = _
    rfl
  obtain ⟨q2, hAdv2, hQ2, hJ2, hHC2⟩ := hStep2
  have hStep3 : advance p ⟨st, q2⟩ (action p q2 ⟨[none], true⟩) ⟨[none], true⟩ =
      .ok (⟨st, q2⟩, ⟨[none], false⟩) := by
    have hAct : action p q2 ⟨[none], true⟩ = .rescan := by
      unfold action; simp [items, hQ2, get]
    rw [hAct]; simp [advance, hStart]
  have hStep4 : advance p ⟨st, q2⟩ (action p q2 ⟨[none], false⟩) ⟨[none], false⟩ =
      .error (.done ⟨st, q2⟩) := by
    have hAct : action p q2 ⟨[none], false⟩ = .stop := by
      unfold action; simp [items, hQ2, get, hJ2]
    rw [hAct]; simp [advance, stopped, hQ2]
  refine ⟨hookCtx, ⟨st, q2⟩, ?_, hNH, hGH, ?_, ?_, ⟨t, hFmt⟩, ?_, ?_⟩
  · unfold run; rw [hFuel, hStart]
    simp only [drain, hAdv1, hAdv2, hStep3, hStep4]
  · rw [hFmt]; exact get_hooks_formats_hook _
  · rw [hFmt]
    unfold Hooks.formats Hooks.field get
    have hNe : (bytes "hook" == bytes "hook_event") = false := by decide +kernel
    simp [hNe]
  · rw [hHC2, hHC1, get_put_same]; rfl
  · intro entry hMem
    rw [hQ2] at hMem
    rw [List.mem_singleton.mp hMem]

theorem afterHook_self_firing_runs_once_with_payload (p : Params) (st : State)
    (cmd : Command) (exec : State → QueueData → Prepared → Invocation → Option (Step × QueueData))
    (renderLine : Hooks.Fields → Bytes)
    (owner : Options.Node) (entry : Options.Entry) (bodyText : Bytes)
    (item : Item) (q : QueueData)
    (hCurrent : p.literalCaller = true)
    (hExec : p.execQueued = some exec)
    (hClients : st.clients = [])
    (hNoParsed : cmd.parsed = none)
    (hDelegate : ∀ d prep, prep.command = cmd → plan p st d prep = .ok .delegate)
    (hMeta : p.metadata cmd.name = { afterHook := true })
    (hExecRun : ∀ d prep inv, prep.command = cmd →
      exec st d prep inv = some ({
        state := st
        status := .ok
        lines := [renderLine (contextAt d prep.parent.context).formats] }, d))
    (hHookTarget : ∀ cur,
      let srv := toFind p.given st
      let defTarg := (Find.fromClient srv none {}).getD {}
      let t0 := ([defTarg, cur].find? (Find.validState srv)).orElse (fun _ => Find.fromClient srv none {})
      t0.isSome = true ∧
      hookOption st ((t0.orElse (fun _ => Find.Resolution.fromNothing srv {})).getD {})
          (bytes "after-" ++ cmd.name) = some (owner, entry))
    (hEntry : Options.options_array_items entry = [(.index 0, .command bodyText)])
    (hHookBody : p.hookCommands st owner (bytes "after-" ++ cmd.name) 0 bodyText = some [cmd])
    (hLiveHook : (Options.options_get_only Options.catalog st.options owner (bytes "after-" ++ cmd.name)).isSome = true)
    (hQueues : q.queues = [(none, [item])])
    (hJobs : q.jobs = [])
    (hEvWaiters : q.eventWaiters = [])
    (hCapture : q.capture = true)
    (hPending : q.pendingNotices = [])
    (hPendingHooks : q.pendingHooks = none)
    (hItem : item.client = none ∧ item.phase = .fresh ∧ item.body = .command cmd)
    (hTopCtx : (contextAt q item.context).noHooks = false ∧ (contextAt q item.context).control = false)
    (hFuel : p.fuel = f + 4) :
    ∃ final : QState,
      run p ⟨st, q⟩ = .done final ∧
      (get final.queue.hookCounts (owner, bytes "after-" ++ cmd.name)).map (·.fires) =
        some (((get (monitorFilter st q).hookCounts (owner, bytes "after-" ++ cmd.name)).getD {}).fires + 1) ∧
      final.queue.replies = q.replies ++
        [(none, .ok (renderLine (contextAt q item.context).formats)),
         (none, .ok (renderLine (hookFormats (bytes "after-" ++ cmd.name) cmd)))] ∧
      (∀ entry ∈ final.queue.queues, entry.2 = []) := by
  have hStart : startScan st = ⟨[none], false⟩ := by simp [startScan, hClients]
  have hSrvCl : (toFind p.given st).clients = [] := by simp [toFind, hClients]
  have hCurCl : ∀ cur, Find.Resolution.currentClient (toFind p.given st) ⟨none, cur⟩ = none := by
    intro cur
    unfold Find.Resolution.currentClient
    cases Find.Resolution.bestSession (toFind p.given st) {} (fun _ => true) <;>
      simp [Find.Resolution.bestClient, hSrvCl]
  have hFindCl : ∀ cur, Find.findClient (toFind p.given st) ⟨none, cur⟩ none = none := by
    intro cur; unfold Find.findClient; exact hCurCl cur
  let defTarg := (Find.fromClient (toFind p.given st) none {}).getD {}
  have hOkNE : (Status.ok == Status.error) = false := rfl
  obtain ⟨hPF, _, _⟩ := phase_ne_waiting
  let hookName := bytes "after-" ++ cmd.name
  let line1 := renderLine (contextAt q item.context).formats
  let line2 := renderLine (hookFormats hookName cmd)
  have hStep1 : ∃ q1 hookItem,
      advance p ⟨st, q⟩ (action p q ⟨[none], false⟩) ⟨[none], false⟩ = .ok (⟨st, q1⟩, ⟨[none], true⟩) ∧
      q1.queues = [(none, [hookItem])] ∧ q1.jobs = [] ∧ q1.eventWaiters = [] ∧
      q1.capture = true ∧ q1.pendingNotices = [] ∧ q1.pendingHooks = none ∧
      hookItem.client = none ∧ hookItem.phase = .fresh ∧ hookItem.body = .command cmd ∧
      (contextAt q1 hookItem.context).noHooks = true ∧
      (contextAt q1 hookItem.context).control = false ∧
      (contextAt q1 hookItem.context).formats = hookFormats hookName cmd ∧
      q1.replies = q.replies ++ [(none, .ok line1)] ∧
      get q1.hookCounts (owner, hookName) =
        some ⟨((get (monitorFilter st q).hookCounts (owner, hookName)).getD {}).fires + 1, p.time (q.number + 1)⟩ := by
    have hAct : action p q ⟨[none], false⟩ = .fire none item [none] := by
      unfold action; simp [items, hQueues, get, hItem.2.1, hPF]
    rw [hAct]
    let qNum := numbered q
    have hGuardEq : guard p st qNum none "begin" (contextAt qNum item.context).control = qNum := rfl
    have hInvCl : (invocationFor p st qNum item).client = none := by
      unfold invocationFor; simp only [hItem.1]; split <;> simp [Option.orElse, hCurCl]
    let prep0 : Prepared := ⟨none, none, defTarg, item, cmd⟩
    have hPrep : prepare p st qNum item cmd { afterHook := true } =
        .ok (qNum, prep0, invocationFor p st qNum item, false) := by
      unfold prepare; dsimp only [targetFor]
      simp [hInvCl, hFindCl, defTarg, prep0, Pure.pure, Except.pure, Bind.bind, Except.bind]
    have hTakeEq : takeCommandDone p qNum none = (qNum, none) := by
      unfold takeCommandDone
      simp [hCurrent, hExec, items, qNum, numbered, hQueues, get, hItem.2.2]
    let qRec : QueueData := { qNum with replies := q.replies ++ [(none, .ok line1)] }
    have hRecEq : recordStep qNum st prep0 { state := st, status := .ok, lines := [line1] } = qRec := by
      simp [recordStep, writeCurrent, print, reply, clientAt, hCapture, hOkNE, prep0, qRec, qNum, numbered]
    let qDel : QueueData := { monitorFilter st qRec with pendingHooks := none }
    have hDelEq : delegatedEvents p st qRec prep0 { state := st, status := .ok, lines := [line1] } = .ok qDel := by
      unfold delegatedEvents
      simp [hCurrent, prep0, hNoParsed, eventsFromOccurrences, Hooks.clientEvents, monitorFilter, qRec, qNum, numbered, hPendingHooks,
        qDel, Pure.pure, Except.pure]
    obtain ⟨hT0Some, hOpt0⟩ := hHookTarget (resolvedCurrent st (contextAt qDel item.context))
    have hApp : ∃ qApp hookItem,
        applyHooks p st qDel prep0 { afterHook := true } .normal = .ok qApp ∧
        qApp.queues = [(none, [item, hookItem])] ∧ qApp.jobs = [] ∧ qApp.eventWaiters = [] ∧
        qApp.capture = true ∧ qApp.pendingNotices = [] ∧ qApp.pendingHooks = none ∧
        qApp.replies = q.replies ++ [(none, .ok line1)] ∧
        hookItem.client = none ∧ hookItem.phase = .fresh ∧ hookItem.body = .command cmd ∧
        (contextAt qApp hookItem.context).noHooks = true ∧
        (contextAt qApp hookItem.context).control = false ∧
        (contextAt qApp hookItem.context).formats = hookFormats hookName cmd ∧
        get qApp.hookCounts (owner, hookName) =
          some ⟨((get (monitorFilter st q).hookCounts (owner, hookName)).getD {}).fires + 1, p.time (q.number + 1)⟩ := by
      let srv := toFind p.given st
      let t0 := ([defTarg, resolvedCurrent st (contextAt qDel item.context)].find? (Find.validState srv)).orElse
        (fun _ => Find.fromClient srv none {})
      let cur0 := (t0.orElse (fun _ => Find.Resolution.fromNothing srv {})).getD {}
      let qTr := trackHook p qDel owner hookName
      have hTrEq : qTr = countHook p qDel owner hookName := by simp [qTr, trackHook, hCurrent]
      let newCtx : Context := {
        current := validCurrent srv cur0
        savedTarget := if p.literalCaller then saveContextTarget st (validCurrent srv cur0) else none
        noHooks := true
        formats := hookFormats hookName cmd
        commandLine := (contextAt qDel item.context).commandLine }
      let fc := freshContext qTr newCtx
      let ins := insertAfter fc.1 item.id none fc.2 [.command cmd]
      let hookItem : Item := {
        id := fc.1.nextId
        client := none
        context := fc.2
        body := .command cmd
        phase := .fresh }
      have hNH : (contextAt qDel item.context).noHooks = false := hTopCtx.1
      have hInsHook : insertHook p st qDel prep0 hookName t0 none = .ok ins.1 := by
        unfold insertHook
        simp only [prep0, hNH, Bool.false_eq_true, ↓reduceIte]
        change (match hookOption st cur0 hookName with | _ => _) = _
        rw [hOpt0]
        simp only [hEntry, List.mergeSort_singleton, List.foldlM_cons, List.foldlM_nil,
          Bind.bind, Except.bind, hookName, hHookBody, Pure.pure, Except.pure, commandBodies,
          List.map_cons, List.map_nil]
        rfl
      have hFcQ : fc.1.queues = [(none, [item])] := by simp [fc, freshContext, hTrEq, countHook, qDel, monitorFilter, qRec, qNum, numbered, hQueues]
      have hInsQ : ins.1.queues = [(none, [item, hookItem])] := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
          mkItems, List.span, List.span.loop, bne_self_eq_false, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append, setItems, put, List.reverse_nil]
        rfl
      have hInsEv : ins.1.eventWaiters = [] := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
          mkItems, setItems]
        simp [fc, freshContext, hTrEq, countHook, qDel, monitorFilter, qRec, qNum, numbered, hEvWaiters]
      have hInsCtx : ins.1.contexts = put qTr.contexts qTr.nextId newCtx := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
          mkItems, setItems]
        rfl
      have hInsHC : ins.1.hookCounts = qTr.hookCounts := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
          mkItems, setItems]
        rfl
      have hInsRep : ins.1.replies = q.replies ++ [(none, .ok line1)] := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
          mkItems, setItems]
        simp [fc, freshContext, hTrEq, countHook, qDel, monitorFilter, qRec]
      have hInsJobs : ins.1.jobs = [] := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
          mkItems, setItems]
        simp [fc, freshContext, hTrEq, countHook, qDel, monitorFilter, qRec, qNum, numbered, hJobs]
      have hInsCap : ins.1.capture = true := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
          mkItems, setItems]
        simp [fc, freshContext, hTrEq, countHook, qDel, monitorFilter, qRec, qNum, numbered, hCapture]
      have hInsPN : ins.1.pendingNotices = [] := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
          mkItems, setItems]
        simp [fc, freshContext, hTrEq, countHook, qDel, monitorFilter, qRec, qNum, numbered, hPending]
      have hInsPH : ins.1.pendingHooks = none := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
          mkItems, setItems]
        simp [fc, freshContext, hTrEq, countHook, qDel]
      have hNotify : notifyEventWaiters p st ins.1 (commandEvent hookName cmd) = .ok { ins.1 with eventWaiters := [] } := by
        unfold notifyEventWaiters
        simp [hInsEv, Bind.bind, Except.bind, Pure.pure, Except.pure]
      refine ⟨{ ins.1 with eventWaiters := [] }, hookItem, ?_, hInsQ, hInsJobs, rfl, hInsCap,
        hInsPN, hInsPH, hInsRep, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · unfold applyHooks
        have hNE : (Disposition.normal == Disposition.error) = false := rfl
        have hT0' : (([defTarg, resolvedCurrent st (contextAt qDel item.context)].find? (Find.validState (toFind p.given st))).orElse
            (fun _ => Find.fromClient (toFind p.given st) none {})).isSome = true := hT0Some
        simp only [prep0, hNE, Bool.false_eq_true, ↓reduceIte, Bool.true_and, hT0']
        unfold fireCommandHook
        change Except.bind (insertHook p st qDel prep0 hookName t0 none) _ = _
        rw [hInsHook]
        simp only [Except.bind, hCurrent, Bool.not_true, hNH, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        exact hNotify
      · change (contextAt ins.1 fc.2).noHooks = true
        simp [contextAt, hInsCtx, fc, freshContext, get_put_same, newCtx]
      · change (contextAt ins.1 fc.2).control = false
        simp [contextAt, hInsCtx, fc, freshContext, get_put_same, newCtx]
      · change (contextAt ins.1 fc.2).formats = hookFormats hookName cmd
        simp [contextAt, hInsCtx, fc, freshContext, get_put_same, newCtx]
      · change get ins.1.hookCounts (owner, hookName) = _
        rw [hInsHC]
        simp [qTr, trackHook, hCurrent, countHook, get_put_same, qDel, monitorFilter, qRec, qNum, numbered]
    obtain ⟨qApp, hookItem, hAppEq, hAppQ, hAppJ, hAppEv, hAppCap, hAppPN, hAppPH, hAppRep,
      hHCl, hHPh, hHBod, hHNH, hHCtrl, hHFmt, hHCount⟩ := hApp
    have hFire : fireItem p st q none item = .ok ⟨st, setItems qApp none [hookItem]⟩ := by
      unfold fireItem
      simp only [hItem.2.1, hItem.2.2, hItem.1, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold fireCommand; dsimp only
      have hQGEq : guard p st qNum item.client "begin" (contextAt qNum item.context).control = qNum := by
        simp only [hItem.1]; exact hGuardEq
      change (Except.bind (prepare p st (guard p st qNum item.client "begin" (contextAt qNum item.context).control) item cmd (p.metadata cmd.name)) _) = _
      rw [hQGEq, hMeta, hPrep]
      simp only [Except.bind, Bool.false_eq_true, ↓reduceIte, hDelegate qNum prep0 rfl, enact]
      unfold runDelegated delegated
      rw [hTakeEq, hExec]
      dsimp only
      have hRun1 := hExecRun qNum prep0 (invocationFor p st qNum item) rfl
      have hLine1Eq : renderLine (contextAt qNum prep0.parent.context).formats = line1 := rfl
      rw [hLine1Eq] at hRun1
      rw [hRun1]
      simp only [Option.elim_none]
      unfold finishDelegated
      simp only [splitWaitPane, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.isSome_none, registerPaneWait_none, Bind.bind,
        Except.bind, Pure.pure, Except.pure, hRecEq, hDelEq, List.filter_nil, ite_self, List.foldlM_nil]
      unfold finish
      rw [hAppEq]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, prep0, hItem.1]
      have hSetPN : (setItems qApp none [hookItem]).pendingNotices = [] := hAppPN
      simp [hCurrent, guard, items, hAppQ, get, hSetPN]
    let qOut1 := setItems qApp none [hookItem]
    have hOut1Q : qOut1.queues = [(none, [hookItem])] := by simp [qOut1, setItems, hAppQ, put]
    have hNotWait1 : (itemAt qOut1 item.id).any (·.phase == .waiting) = false := by
      simp only [itemAt, hOut1Q, List.findSome?_cons, List.findSome?_nil, List.find?_cons, List.find?_nil]
      cases (hookItem.id == item.id) <;> simp [hHPh]
    refine ⟨qOut1, hookItem, ?_, hOut1Q, hAppJ, hAppEv, hAppCap, hAppPN, hAppPH,
      hHCl, hHPh, hHBod, hHNH, hHCtrl, hHFmt, hAppRep, hHCount⟩
    unfold advance; dsimp only
    change (match fireItem p st q none item with | _ => _) = _
    rw [hFire]
    change (Except.ok (QState.mk st qOut1, Scan.mk [none] (false || (item.phase == .fresh && !((itemAt qOut1 item.id).any (·.phase == .waiting))))) : Except Result _) = _
    rw [hNotWait1, hItem.2.1]; rfl
  obtain ⟨q1, hookItem, hAdv1, hQ1, hJ1, hEv1, hCap1, hPN1, hPH1, hHCl, hHPh, hHBod, hHNH, hHCtrl, hHFmt, hRep1, hHC1⟩ := hStep1
  have hStep2 : ∃ q2,
      advance p ⟨st, q1⟩ (action p q1 ⟨[none], true⟩) ⟨[none], true⟩ = .ok (⟨st, q2⟩, ⟨[none], true⟩) ∧
      q2.queues = [(none, [])] ∧ q2.jobs = [] ∧
      q2.replies = q.replies ++ [(none, .ok line1), (none, .ok line2)] ∧
      get q2.hookCounts (owner, hookName) = get q1.hookCounts (owner, hookName) := by
    have hAct : action p q1 ⟨[none], true⟩ = .fire none hookItem [none] := by
      unfold action; simp [items, hQ1, get, hHPh, hPF]
    rw [hAct]
    let qNum := numbered q1
    have hGuardEq : guard p st qNum none "begin" (contextAt qNum hookItem.context).control = qNum := rfl
    have hInvCl : (invocationFor p st qNum hookItem).client = none := by
      unfold invocationFor; simp only [hHCl]; split <;> simp [Option.orElse, hCurCl]
    let prep2 : Prepared := ⟨none, none, defTarg, hookItem, cmd⟩
    have hPrep2 : prepare p st qNum hookItem cmd { afterHook := true } =
        .ok (qNum, prep2, invocationFor p st qNum hookItem, false) := by
      unfold prepare; dsimp only [targetFor]
      simp [hInvCl, hFindCl, defTarg, prep2, Pure.pure, Except.pure, Bind.bind, Except.bind]
    have hTakeEq : takeCommandDone p qNum none = (qNum, none) := by
      unfold takeCommandDone
      simp [hCurrent, hExec, items, qNum, numbered, hQ1, get, hHBod]
    let qRec : QueueData := { qNum with replies := q1.replies ++ [(none, .ok line2)] }
    have hRecEq : recordStep qNum st prep2 { state := st, status := .ok, lines := [line2] } = qRec := by
      simp [recordStep, writeCurrent, print, reply, clientAt, hCap1, hOkNE, prep2, qRec, qNum, numbered]
    let qDel : QueueData := { monitorFilter st qRec with pendingHooks := none }
    have hDelEq : delegatedEvents p st qRec prep2 { state := st, status := .ok, lines := [line2] } = .ok qDel := by
      unfold delegatedEvents
      simp [hCurrent, prep2, hNoParsed, eventsFromOccurrences, Hooks.clientEvents, monitorFilter, qRec, qNum, numbered, hPH1,
        qDel, Pure.pure, Except.pure]
    have hApp2 : applyHooks p st qDel prep2 { afterHook := true } .normal = .ok qDel :=
      no_automatic_hooks p st qDel prep2 { afterHook := true } .normal hHNH
    have hFire2 : fireItem p st q1 none hookItem = .ok ⟨st, setItems qDel none []⟩ := by
      unfold fireItem
      simp only [hHPh, hHBod, hHCl, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold fireCommand; dsimp only
      have hQGEq : guard p st qNum hookItem.client "begin" (contextAt qNum hookItem.context).control = qNum := by
        simp only [hHCl]; exact hGuardEq
      change (Except.bind (prepare p st (guard p st qNum hookItem.client "begin" (contextAt qNum hookItem.context).control) hookItem cmd (p.metadata cmd.name)) _) = _
      rw [hQGEq, hMeta, hPrep2]
      simp only [Except.bind, Bool.false_eq_true, ↓reduceIte, hDelegate qNum prep2 rfl, enact]
      unfold runDelegated delegated
      rw [hTakeEq, hExec]
      dsimp only
      have hRun2 := hExecRun qNum prep2 (invocationFor p st qNum hookItem) rfl
      have hLine2Eq : renderLine (contextAt qNum prep2.parent.context).formats = line2 := by
        change renderLine (contextAt q1 hookItem.context).formats = line2
        rw [hHFmt]
      rw [hLine2Eq] at hRun2
      rw [hRun2]
      simp only [Option.elim_none]
      unfold finishDelegated
      simp only [splitWaitPane, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.isSome_none, registerPaneWait_none, Bind.bind,
        Except.bind, Pure.pure, Except.pure, hRecEq, hDelEq, List.filter_nil, ite_self, List.foldlM_nil]
      unfold finish
      rw [hApp2]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, prep2, hHCl]
      have hDelQ : qDel.queues = [(none, [hookItem])] := hQ1
      have hSetPN : (setItems qDel none []).pendingNotices = [] := hPN1
      simp [hCurrent, guard, items, hDelQ, get, hSetPN]
    let qOut2 := setItems qDel none []
    have hOut2Q : qOut2.queues = [(none, [])] := by
      have hDelQ : qDel.queues = [(none, [hookItem])] := hQ1
      simp [qOut2, setItems, hDelQ, put]
    have hGetFilter : get (q1.hookCounts.filter fun ((o, n), _) =>
        (Options.options_get_only Options.catalog st.options o n).isSome) (owner, hookName) =
        get q1.hookCounts (owner, hookName) := by
      have hGen : ∀ (l : List ((Options.Node × Bytes) × Hooks.Count)),
          get (l.filter fun ((o, n), _) => (Options.options_get_only Options.catalog st.options o n).isSome) (owner, hookName) =
            get l (owner, hookName) := by
        intro l
        induction l with
        | nil => rfl
        | cons pair rest ih =>
          obtain ⟨⟨o, n⟩, cnt⟩ := pair
          simp only [List.filter_cons]
          by_cases hEq : (o, n) = (owner, hookName)
          · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            simp [hookName, hLiveHook, get, List.find?_cons]
          · have hNeB : ((o, n) == (owner, hookName)) = false := by simp [hEq]
            by_cases hOk : (Options.options_get_only Options.catalog st.options o n).isSome = true
            · simp only [hOk, ↓reduceIte, get, List.find?_cons, hNeB] at ih ⊢; exact ih
            · simp only [hOk, Bool.false_eq_true, ↓reduceIte, get, List.find?_cons, hNeB] at ih ⊢; exact ih
      exact hGen q1.hookCounts
    refine ⟨qOut2, ?_, hOut2Q, hJ1, ?_, hGetFilter⟩
    · unfold advance; dsimp only
      change (match fireItem p st q1 none hookItem with | _ => _) = _
      rw [hFire2]
      change (Except.ok (QState.mk st qOut2, Scan.mk [none] (true || _)) : Except Result _) = _
      rfl
    · change q1.replies ++ [(none, .ok line2)] = _
      rw [hRep1, List.append_assoc]; rfl
  obtain ⟨q2, hAdv2, hQ2, hJ2, hRep2, hHC2⟩ := hStep2
  have hStep3 : advance p ⟨st, q2⟩ (action p q2 ⟨[none], true⟩) ⟨[none], true⟩ =
      .ok (⟨st, q2⟩, ⟨[none], false⟩) := by
    have hAct : action p q2 ⟨[none], true⟩ = .rescan := by
      unfold action; simp [items, hQ2, get]
    rw [hAct]; simp [advance, hStart]
  have hStep4 : advance p ⟨st, q2⟩ (action p q2 ⟨[none], false⟩) ⟨[none], false⟩ =
      .error (.done ⟨st, q2⟩) := by
    have hAct : action p q2 ⟨[none], false⟩ = .stop := by
      unfold action; simp [items, hQ2, get, hJ2]
    rw [hAct]; simp [advance, stopped, hQ2]
  refine ⟨⟨st, q2⟩, ?_, ?_, hRep2, ?_⟩
  · unfold run; rw [hFuel, hStart]
    simp only [drain, hAdv1, hAdv2, hStep3, hStep4]
  · rw [hHC2, hHC1]; rfl
  · intro entry hMem
    rw [hQ2] at hMem
    rw [List.mem_singleton.mp hMem]

theorem setHookR_runs_immediately_before_following (p : Params) (st : State) (hookName : Bytes)
    (hookCmd afterCmd : Command)
    (exec : State → QueueData → Prepared → Invocation → Option (Step × QueueData))
    (renderLine : Hooks.Fields → Bytes)
    (owner : Options.Node) (entry : Options.Entry) (bodyText : Bytes)
    (itemR itemAfter : Item) (q : QueueData)
    (hCurrent : p.literalCaller = true)
    (hExec : p.execQueued = some exec)
    (hClients : st.clients = [])
    (hIdNe : itemR.id ≠ itemAfter.id)
    (hMetaR : (p.metadata (bytes "set-hook")).targetClient = none ∧
      (p.metadata (bytes "set-hook")).source = none ∧
      (p.metadata (bytes "set-hook")).afterHook = false)
    (hMetaHook : p.metadata hookCmd.name = {})
    (hMetaAfter : p.metadata afterCmd.name = {})
    (hNoParsedH : hookCmd.parsed = none) (hNoParsedA : afterCmd.parsed = none)
    (hDelH : ∀ d prep, prep.command = hookCmd → plan p st d prep = .ok .delegate)
    (hDelA : ∀ d prep, prep.command = afterCmd → plan p st d prep = .ok .delegate)
    (hExecH : ∀ d prep inv, prep.command = hookCmd →
      exec st d prep inv = some ({
        state := st
        status := .ok
        lines := [renderLine (contextAt d prep.parent.context).formats] }, d))
    (hExecA : ∀ d prep inv, prep.command = afterCmd →
      exec st d prep inv = some ({
        state := st
        status := .ok
        lines := [renderLine (contextAt d prep.parent.context).formats] }, d))
    (hTarget : ∀ (inv : Invocation), inv.client = none →
      ∃ t, targetFor p (toFind p.given st) inv none (setHookRCmd hookName) (p.metadata (bytes "set-hook")).target = .ok (t, none, false) ∧
        hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st t)) hookName = some (owner, entry) ∧
        hookEntryValues entry = [(0, bodyText)] ∧
        p.hookCommands st owner hookName 0 bodyText = some [hookCmd])
    (hExpand : ∀ d prep, expand p st d prep hookName = .ok hookName)
    (hQueues : q.queues = [(none, [itemR, itemAfter])])
    (hJobs : q.jobs = [])
    (hCapture : q.capture = true)
    (hPending : q.pendingNotices = [])
    (hPendingHooks : q.pendingHooks = none)
    (hItemR : itemR.client = none ∧ itemR.phase = .fresh ∧ itemR.body = .command (setHookRCmd hookName))
    (hItemA : itemAfter.client = none ∧ itemAfter.phase = .fresh ∧ itemAfter.body = .command afterCmd)
    (hBypass : (contextAt q itemR.context).noHooks = true)
    (hCtxNe : itemAfter.context < q.nextId)
    (hFuel : p.fuel = f + 5) :
    ∃ final : QState,
      run p ⟨st, q⟩ = .done final ∧
      final.queue.replies = q.replies ++
        [(none, .ok (renderLine (Hooks.field "hook" hookName))),
         (none, .ok (renderLine (contextAt q itemAfter.context).formats))] ∧
      (∀ entry ∈ final.queue.queues, entry.2 = []) := by
  have hStart : startScan st = ⟨[none], false⟩ := by simp [startScan, hClients]
  have hSrvCl : (toFind p.given st).clients = [] := by simp [toFind, hClients]
  have hCurCl : ∀ cur, Find.Resolution.currentClient (toFind p.given st) ⟨none, cur⟩ = none := by
    intro cur
    unfold Find.Resolution.currentClient
    cases Find.Resolution.bestSession (toFind p.given st) {} (fun _ => true) <;>
      simp [Find.Resolution.bestClient, hSrvCl]
  have hFindCl : ∀ cur, Find.findClient (toFind p.given st) ⟨none, cur⟩ none = none := by
    intro cur; unfold Find.findClient; exact hCurCl cur
  let defTarg := (Find.fromClient (toFind p.given st) none {}).getD {}
  have hOkNE : (Status.ok == Status.error) = false := rfl
  obtain ⟨hPF, _, _⟩ := phase_ne_waiting
  let lineH := renderLine (Hooks.field "hook" hookName)
  let lineA := renderLine (contextAt q itemAfter.context).formats
  have hStep1 : ∃ q1 hookItem,
      advance p ⟨st, q⟩ (action p q ⟨[none], false⟩) ⟨[none], false⟩ = .ok (⟨st, q1⟩, ⟨[none], true⟩) ∧
      q1.queues = [(none, [hookItem, itemAfter])] ∧ q1.jobs = [] ∧
      q1.capture = true ∧ q1.pendingNotices = [] ∧ q1.pendingHooks = none ∧
      q1.replies = q.replies ∧
      hookItem.client = none ∧ hookItem.phase = .fresh ∧ hookItem.body = .command hookCmd ∧
      (contextAt q1 hookItem.context).formats = Hooks.field "hook" hookName ∧
      (contextAt q1 itemAfter.context).formats = (contextAt q itemAfter.context).formats := by
    have hAct : action p q ⟨[none], false⟩ = .fire none itemR [none] := by
      unfold action; simp [items, hQueues, get, hItemR.2.1, hPF]
    rw [hAct]
    let qNum := numbered q
    have hGuardEq : guard p st qNum none "begin" (contextAt qNum itemR.context).control = qNum := rfl
    have hInvCl : (invocationFor p st qNum itemR).client = none := by
      unfold invocationFor; simp only [hItemR.1]; split <;> simp [Option.orElse, hCurCl]
    obtain ⟨t, hTarg, hOpt, hVals, hCmds⟩ := hTarget (invocationFor p st qNum itemR) hInvCl
    let prep0 : Prepared := ⟨none, none, t, itemR, setHookRCmd hookName⟩
    have hPrep : prepare p st qNum itemR (setHookRCmd hookName) (p.metadata (bytes "set-hook")) =
        .ok (qNum, prep0, invocationFor p st qNum itemR, false) := by
      unfold prepare; dsimp only
      have hTC := hMetaR.1; have hSrc := hMetaR.2.1
      have hSrcEq : targetFor p (toFind p.given st) (invocationFor p st qNum itemR) none (setHookRCmd hookName) none =
          .ok ((Find.fromClient (toFind p.given st) none {}).getD {}, none, false) := rfl
      simp only [hTC, Option.bind_none, hInvCl, hFindCl, Option.isSome_none, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, hSrc, hSrcEq, Pure.pure, Except.pure, Bind.bind,
        Except.bind, Option.elim_none, hTarg, prep0]
    have hEnq : ∃ q1 hookItem,
        enqueueHook p st qNum hookName t (Hooks.field "hook" hookName) (some { itemR with client := none }) none false = .ok q1 ∧
        q1.queues = [(none, [itemR, hookItem, itemAfter])] ∧ q1.jobs = [] ∧
        q1.capture = true ∧ q1.pendingNotices = [] ∧ q1.pendingHooks = none ∧ q1.replies = q.replies ∧
        hookItem.client = none ∧ hookItem.phase = .fresh ∧ hookItem.body = .command hookCmd ∧
        (contextAt q1 hookItem.context).formats = Hooks.field "hook" hookName ∧
        (contextAt q1 itemAfter.context).formats = (contextAt q itemAfter.context).formats := by
      unfold enqueueHook
      simp only [hOpt, Bind.bind, Except.bind, hVals, List.foldlM_cons, List.foldlM_nil,
        Bool.false_eq_true, ↓reduceIte, hCmds, Pure.pure, Except.pure, commandBodies,
        List.map_cons, List.map_nil]
      let qC := countHook p qNum owner hookName
      let newCtx : Context := {
        current := validCurrent (toFind p.given st) (Hooks.recover p.given st t)
        savedTarget := saveContextTarget st (validCurrent (toFind p.given st) (Hooks.recover p.given st t))
        noHooks := true
        formats := Hooks.field "hook" hookName
        globalHook := (some { itemR with client := none }).all (fun it => (contextAt qC it.context).globalHook)
        commandLine := (some { itemR with client := none }).any (fun it => (contextAt qC it.context).commandLine) }
      let fc := freshContext qC newCtx
      let ins := insertAfter fc.1 itemR.id none fc.2 [.command hookCmd]
      let hookItem : Item := {
        id := fc.1.nextId
        client := none
        context := fc.2
        body := .command hookCmd
        phase := .fresh }
      have hFcQ : fc.1.queues = [(none, [itemR, itemAfter])] := hQueues
      have hInsQ : ins.1.queues = [(none, [itemR, hookItem, itemAfter])] := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or,
          mkItems, List.span, List.span.loop, bne_self_eq_false, List.take_succ_cons, List.take_zero,
          List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append, setItems, put, List.reverse_nil]
        rfl
      have hInsCtx : ins.1.contexts = put q.contexts q.nextId newCtx := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or,
          mkItems, setItems]
        rfl
      have hInsJ : ins.1.jobs = [] := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or,
          mkItems, setItems]
        exact hJobs
      have hInsCap : ins.1.capture = true := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or,
          mkItems, setItems]
        exact hCapture
      have hInsPN : ins.1.pendingNotices = [] := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or,
          mkItems, setItems]
        exact hPending
      have hInsPH : ins.1.pendingHooks = none := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or,
          mkItems, setItems]
        exact hPendingHooks
      have hInsRep : ins.1.replies = q.replies := by
        unfold ins insertAfter
        simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.true_or,
          mkItems, setItems]
        rfl
      refine ⟨ins.1, hookItem, rfl, hInsQ, hInsJ, hInsCap, hInsPN, hInsPH, hInsRep, rfl, rfl, rfl, ?_, ?_⟩
      · simp [contextAt, hInsCtx, hookItem, fc, freshContext, qC, countHook, qNum, numbered, get_put_same, newCtx]
      · have hNeCtx : q.nextId ≠ itemAfter.context := Nat.ne_of_gt hCtxNe
        simp [contextAt, hInsCtx, get_put_ne _ q.nextId itemAfter.context _ hNeCtx]
    obtain ⟨q1, hookItem, hEnqEq, hQ1, hJ1, hCap1, hPN1, hPH1, hRep1, hHCl, hHPh, hHBod, hHFmt, hAFmt⟩ := hEnq
    have hFire : fireItem p st q none itemR = .ok ⟨st, setItems q1 none [hookItem, itemAfter]⟩ := by
      unfold fireItem
      simp only [hItemR.2.1, hItemR.2.2, hItemR.1, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold fireCommand; dsimp only
      have hQGEq : guard p st qNum itemR.client "begin" (contextAt qNum itemR.context).control = qNum := by
        simp only [hItemR.1]; exact hGuardEq
      have hNameEq : (setHookRCmd hookName).name = bytes "set-hook" := rfl
      change (Except.bind (prepare p st (guard p st qNum itemR.client "begin" (contextAt qNum itemR.context).control) itemR (setHookRCmd hookName) (p.metadata (setHookRCmd hookName).name)) _) = _
      rw [hQGEq, hNameEq, hPrep]
      simp only [Except.bind, Bool.false_eq_true, ↓reduceIte]
      have hPlan : plan p st qNum prep0 = (explicitHook p st qNum prep0).map (fun pair => Plan.complete pair.1 pair.2) := by
        unfold plan
        change (match cmdNameStr (setHookRCmd hookName) with
          | "if-shell" => _ | "run-shell" => _ | "source-file" => _ | "wait-for" => _
          | "set-hook" => if prep0.command.has 'E' || (!prep0.command.has 'B' && prep0.command.has 'R') then
              Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2) (explicitHook p st qNum prep0)
            else .ok .delegate
          | "show-hooks" => _ | "confirm-before" | "command-prompt" => _ | _ => _) = _
        rw [setHookRCmd_nameStr hookName]
        obtain ⟨hE, hB, hR⟩ := setHookRCmd_flags hookName
        simp [prep0, hE, hB, hR]
      rw [hPlan]
      have hExp0 : expand p st qNum prep0 (valueText ((setHookRCmd hookName).args.headD (.text []))) = .ok hookName :=
        hExpand qNum prep0
      have hExpl : explicitHook p st qNum prep0 =
          (enqueueHook p st qNum hookName t (Hooks.field "hook" hookName) (some { itemR with client := none })).map (·, .normal) := by
        unfold explicitHook
        obtain ⟨hE, _, _⟩ := setHookRCmd_flags hookName
        have hNonEmpty : (setHookRCmd hookName).args.isEmpty = false := rfl
        simp only [prep0, hNonEmpty, Bool.false_eq_true, ↓reduceIte, hE, Bool.false_and,
          Bind.bind, Except.bind, hExp0, Pure.pure, Except.pure, Except.map]
      rw [hExpl, hEnqEq]
      simp only [Except.map, Except.bind, enact]
      unfold finish applyHooks
      have hNE : (Disposition.normal == Disposition.error) = false := rfl
      have hAF : (p.metadata (bytes "set-hook")).afterHook = false := hMetaR.2.2
      simp only [prep0, hItemR.1, hNE, hAF, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]
      simp [guard, items, hQ1, get]
    let qOut1 := setItems q1 none [hookItem, itemAfter]
    have hOut1Q : qOut1.queues = [(none, [hookItem, itemAfter])] := by simp [qOut1, setItems, hQ1, put]
    have hNotWait1 : (itemAt qOut1 itemR.id).any (·.phase == .waiting) = false := by
      simp only [itemAt, hOut1Q, List.findSome?_cons, List.findSome?_nil, List.find?_cons, List.find?_nil]
      cases (hookItem.id == itemR.id) <;> cases (itemAfter.id == itemR.id) <;> simp [hHPh, hItemA.2.1]
    refine ⟨qOut1, hookItem, ?_, hOut1Q, hJ1, hCap1, hPN1, hPH1, hRep1, hHCl, hHPh, hHBod, hHFmt, hAFmt⟩
    unfold advance; dsimp only
    change (match fireItem p st q none itemR with | _ => _) = _
    rw [hFire]
    change (Except.ok (QState.mk st qOut1, Scan.mk [none] (false || (itemR.phase == .fresh && !((itemAt qOut1 itemR.id).any (·.phase == .waiting))))) : Except Result _) = _
    rw [hNotWait1, hItemR.2.1]; rfl
  obtain ⟨q1, hookItem, hAdv1, hQ1, hJ1, hCap1, hPN1, hPH1, hRep1, hHCl, hHPh, hHBod, hHFmt, hAFmt⟩ := hStep1
  have hRunSimple : ∀ (d : QueueData) (it : Item) (rest : List Item) (c : Command) (line : Bytes),
      d.queues = [(none, it :: rest)] → d.jobs = [] → d.capture = true → d.pendingNotices = [] → d.pendingHooks = none →
      it.client = none → it.phase = .fresh → it.body = .command c →
      (∀ l, rest.getLast? = some l → ∃ c', l.body = .command c') →
      p.metadata c.name = {} → c.parsed = none →
      (∀ d' prep, prep.command = c → plan p st d' prep = .ok .delegate) →
      (∀ d' prep inv, prep.command = c → exec st d' prep inv = some ({ state := st, status := .ok, lines := [renderLine (contextAt d' prep.parent.context).formats] }, d')) →
      renderLine (contextAt d it.context).formats = line →
      ∃ d', advance p ⟨st, d⟩ (action p d ⟨[none], true⟩) ⟨[none], true⟩ = .ok (⟨st, d'⟩, ⟨[none], true⟩) ∧
        d'.queues = [(none, rest)] ∧ d'.jobs = [] ∧ d'.capture = true ∧ d'.pendingNotices = [] ∧ d'.pendingHooks = none ∧
        d'.replies = d.replies ++ [(none, .ok line)] ∧ d'.contexts = d.contexts := by
    intro d it rest c line hDQ hDJ hDCap hDPN hDPH hICl hIPh hIBod hLastCmd hM hNP hDl hEx hLine
    have hAct : action p d ⟨[none], true⟩ = .fire none it [none] := by
      unfold action; simp [items, hDQ, get, hIPh, hPF]
    rw [hAct]
    let dNum := numbered d
    have hGuardEq : guard p st dNum none "begin" (contextAt dNum it.context).control = dNum := rfl
    have hInvCl : (invocationFor p st dNum it).client = none := by
      unfold invocationFor; simp only [hICl]; split <;> simp [Option.orElse, hCurCl]
    let prep0 : Prepared := ⟨none, none, defTarg, it, c⟩
    have hPrep : prepare p st dNum it c {} = .ok (dNum, prep0, invocationFor p st dNum it, false) := by
      unfold prepare; dsimp only [targetFor]
      simp [hInvCl, hFindCl, defTarg, prep0, Pure.pure, Except.pure, Bind.bind, Except.bind]
    have hTakeEq : takeCommandDone p dNum none = (dNum, none) := by
      unfold takeCommandDone
      simp only [hCurrent, hExec, Option.isNone_none, Option.isSome_some, Bool.and_self, ↓reduceIte,
        items, dNum, numbered, hDQ, get, List.find?_cons, beq_self_eq_true, Option.map_some, Option.getD_some]
      cases hRest : rest with
      | nil => simp [hIBod]
      | cons r rs =>
        have hGL : (it :: r :: rs).getLast? = (r :: rs).getLast? := rfl
        rw [hGL]
        cases hL : (r :: rs).getLast? with
        | none => rfl
        | some last =>
          obtain ⟨c', hCB⟩ := hLastCmd last (by rw [hRest]; exact hL)
          simp [hCB]
    let dRec : QueueData := { dNum with replies := d.replies ++ [(none, .ok line)] }
    have hRecEq : recordStep dNum st prep0 { state := st, status := .ok, lines := [line] } = dRec := by
      simp [recordStep, writeCurrent, print, reply, clientAt, hDCap, hOkNE, prep0, dRec, dNum, numbered]
    let dDel : QueueData := { monitorFilter st dRec with pendingHooks := none }
    have hDelEq : delegatedEvents p st dRec prep0 { state := st, status := .ok, lines := [line] } = .ok dDel := by
      unfold delegatedEvents
      simp [hCurrent, prep0, hNP, eventsFromOccurrences, Hooks.clientEvents, monitorFilter, dRec, dNum, numbered, hDPH,
        dDel, Pure.pure, Except.pure]
    have hApp : applyHooks p st dDel prep0 {} .normal = .ok dDel := by
      unfold applyHooks
      have hNE : (Disposition.normal == Disposition.error) = false := rfl
      simp [hNE]
    have hFire : fireItem p st d none it = .ok ⟨st, setItems dDel none rest⟩ := by
      unfold fireItem
      simp only [hIPh, hIBod, hICl, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      unfold fireCommand; dsimp only
      have hQGEq : guard p st dNum it.client "begin" (contextAt dNum it.context).control = dNum := by
        simp only [hICl]; exact hGuardEq
      change (Except.bind (prepare p st (guard p st dNum it.client "begin" (contextAt dNum it.context).control) it c (p.metadata c.name)) _) = _
      rw [hQGEq, hM, hPrep]
      simp only [Except.bind, Bool.false_eq_true, ↓reduceIte, hDl dNum prep0 rfl, enact]
      unfold runDelegated delegated
      rw [hTakeEq, hExec]
      dsimp only
      have hRun := hEx dNum prep0 (invocationFor p st dNum it) rfl
      have hLineEq : renderLine (contextAt dNum prep0.parent.context).formats = line := hLine
      rw [hLineEq] at hRun
      rw [hRun]
      simp only [Option.elim_none]
      unfold finishDelegated
      simp only [splitWaitPane, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, Option.isSome_none, registerPaneWait_none, Bind.bind,
        Except.bind, Pure.pure, Except.pure, hRecEq, hDelEq, List.filter_nil, ite_self, List.foldlM_nil]
      unfold finish
      rw [hApp]
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, prep0, hICl]
      have hDelQ : dDel.queues = [(none, it :: rest)] := hDQ
      have hSetPN : (setItems dDel none rest).pendingNotices = [] := hDPN
      simp [hCurrent, guard, items, hDelQ, get, hSetPN]
    let dOut := setItems dDel none rest
    have hOutQ : dOut.queues = [(none, rest)] := by
      have hDelQ : dDel.queues = [(none, it :: rest)] := hDQ
      simp [dOut, setItems, hDelQ, put]
    refine ⟨dOut, ?_, hOutQ, hDJ, hDCap, hDPN, rfl, rfl, rfl⟩
    unfold advance; dsimp only
    change (match fireItem p st d none it with | _ => _) = _
    rw [hFire]
    change (Except.ok (QState.mk st dOut, Scan.mk [none] (true || _)) : Except Result _) = _
    rfl
  obtain ⟨q2, hAdv2, hQ2, hJ2, hCap2, hPN2, hPH2, hRep2, hCtx2⟩ :=
    hRunSimple q1 hookItem [itemAfter] hookCmd lineH hQ1 hJ1 hCap1 hPN1 hPH1
      hHCl hHPh hHBod (fun l hl => by simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl; exact ⟨afterCmd, hItemA.2.2⟩)
      hMetaHook hNoParsedH hDelH hExecH (by rw [hHFmt])
  obtain ⟨q3, hAdv3, hQ3, hJ3, _, _, _, hRep3, _⟩ :=
    hRunSimple q2 itemAfter [] afterCmd lineA hQ2 hJ2 hCap2 hPN2 hPH2
      hItemA.1 hItemA.2.1 hItemA.2.2 (fun _ hl => by simp at hl)
      hMetaAfter hNoParsedA hDelA hExecA (by simp only [contextAt, hCtx2]; change renderLine (contextAt q1 itemAfter.context).formats = lineA; rw [hAFmt])
  have hStep4 : advance p ⟨st, q3⟩ (action p q3 ⟨[none], true⟩) ⟨[none], true⟩ =
      .ok (⟨st, q3⟩, ⟨[none], false⟩) := by
    have hAct : action p q3 ⟨[none], true⟩ = .rescan := by
      unfold action; simp [items, hQ3, get]
    rw [hAct]; simp [advance, hStart]
  have hStep5 : advance p ⟨st, q3⟩ (action p q3 ⟨[none], false⟩) ⟨[none], false⟩ =
      .error (.done ⟨st, q3⟩) := by
    have hAct : action p q3 ⟨[none], false⟩ = .stop := by
      unfold action; simp [items, hQ3, get, hJ3]
    rw [hAct]; simp [advance, stopped, hQ3]
  refine ⟨⟨st, q3⟩, ?_, ?_, ?_⟩
  · unfold run; rw [hFuel, hStart]
    simp only [drain, hAdv1, hAdv2, hAdv3, hStep4, hStep5]
  · rw [hRep3, hRep2, hRep1, List.append_assoc]; rfl
  · intro entry hMem
    rw [hQ3] at hMem
    rw [List.mem_singleton.mp hMem]

end Tmuxspec.Server.Queue
