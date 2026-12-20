import Tmuxspec.Server.HooksTermStep

namespace Tmuxspec.Server.Queue

open Parse (bytes)

theorem no_automatic_hooks (p : Params) (st : State) (q : QueueData) (prep : Prepared)
    (metadata : Metadata) (disposition : Disposition)
    (disabled : (contextAt q prep.parent.context).noHooks = true) :
    applyHooks p st q prep metadata disposition = .ok q := by
  cases disposition <;> simp [applyHooks, fireCommandHook, insertHook_suppressed, disabled, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem no_global_event_hooks (p : Params) (q : QueueData) (item : Item)
    (disabled : (contextAt q item.context).noHooks = true)
    (globalItem : (contextAt q item.context).globalHook = true) :
    eventHooksSuppressed p q item = true := by
  simp [eventHooksSuppressed, disabled, globalItem]

theorem get_hookFormats_hook (name : Bytes) (cmd : Command) :
    get (hookFormats name cmd) (bytes "hook") = some name := by
  unfold hookFormats get
  have hNe : (bytes "command" == bytes "hook") = false := by decide +kernel
  simp [hNe]

theorem get_hooks_formats_hook (ev : Hooks.Payload) :
    get (Hooks.formats ev) (bytes "hook") = some ev.name := by
  simp [Hooks.formats, Hooks.field, get]

theorem get_field_hook (name : Bytes) :
    get (Hooks.field "hook" name) (bytes "hook") = some name := by
  simp [Hooks.field, get]

theorem event_and_after_hooks_terminate {StateOk : State → Prop} {p : Params} {tree : SourceTree}
    (inp : TermInputs StateOk p tree [] (fun _ _ => False))
    (q : QState)
    (wf : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) (cb : CtxBound q.queue)
    (hStateOk : StateOk q.state) (hPendingHooks : PendingHooksOk StateOk q.queue)
    (hOpenClients : ∀ cid, q.queue.openSources (some cid) > 0 → cid < q.state.clients.length)
    (hOpenLe : ∀ k, q.queue.openSources k ≤ 50)
    (hNoErr : NoClientlessParseError q.queue)
    (hCmds : ∀ it ∈ q.queue.allItems, ∀ cmd, it.body = .command cmd →
      CmdInGraph p [] (fun _ _ => False) (contextAt q.queue it.context) cmd)
    (hJobs : ∀ j ∈ q.queue.jobs, JobOk p [] (fun _ _ => False) q.queue j) :
    ∃ f final,
      (drain p f q (startScan q.state) = .done final ∨
        drain p f q (startScan q.state) = .blocked final) ∧
      final.queue.WellFormed ∧
      final.queue.cfgFinished = true ∧
      final.queue.jobs = [] ∧
      (∀ k ∈ (startScan final.state).keys,
        (items final.queue k).head?.all (·.phase == .waiting) = true) ∧
      (drain p f q (startScan q.state) = .done final → ∀ e ∈ final.queue.queues, e.2 = []) ∧
      (drain p f q (startScan q.state) = .blocked final → ∃ e ∈ final.queue.queues, e.2 ≠ []) :=
  drain_terminates inp q wf hCfg cb hStateOk hPendingHooks hOpenClients hOpenLe hNoErr hCmds hJobs

theorem hooks_terminate {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls)
    (q : QState)
    (wf : q.queue.WellFormed) (hCfg : q.queue.cfgFinished = true) (cb : CtxBound q.queue)
    (hStateOk : StateOk q.state) (hPendingHooks : PendingHooksOk StateOk q.queue)
    (hOpenClients : ∀ cid, q.queue.openSources (some cid) > 0 → cid < q.state.clients.length)
    (hOpenLe : ∀ k, q.queue.openSources k ≤ 50)
    (hNoErr : NoClientlessParseError q.queue)
    (hCmds : ∀ it ∈ q.queue.allItems, ∀ cmd, it.body = .command cmd →
      CmdInGraph p hooks calls (contextAt q.queue it.context) cmd)
    (hJobs : ∀ j ∈ q.queue.jobs, JobOk p hooks calls q.queue j) :
    ∃ f final,
      (drain p f q (startScan q.state) = .done final ∨
        drain p f q (startScan q.state) = .blocked final) ∧
      final.queue.WellFormed ∧
      final.queue.cfgFinished = true ∧
      final.queue.jobs = [] ∧
      (∀ k ∈ (startScan final.state).keys,
        (items final.queue k).head?.all (·.phase == .waiting) = true) ∧
      (drain p f q (startScan q.state) = .done final → ∀ e ∈ final.queue.queues, e.2 = []) ∧
      (drain p f q (startScan q.state) = .blocked final → ∃ e ∈ final.queue.queues, e.2 ≠ []) :=
  drain_terminates inp q wf hCfg cb hStateOk hPendingHooks hOpenClients hOpenLe hNoErr hCmds hJobs

theorem hooks_startup_terminate {StateOk : State → Prop} {p : Params} {tree : SourceTree} {hooks : List Bytes}
    {calls : Bytes → Bytes → Prop}
    (inp : TermInputs StateOk p tree hooks calls)
    (q : QState)
    (wf : q.queue.StartupWellFormed) (hCfg : q.queue.cfgFinished = false) (cb : CtxBound q.queue)
    (hStateOk : StateOk q.state) (hPendingHooks : PendingHooksOk StateOk q.queue)
    (hOpenClients : ∀ cid, q.queue.openSources (some cid) > 0 → cid < q.state.clients.length)
    (hOpenLe : ∀ k, q.queue.openSources k ≤ 50)
    (hNoErr : NoClientlessParseError q.queue)
    (hCmds : ∀ it ∈ q.queue.allItems, ∀ cmd, it.body = .command cmd →
      CmdInGraph p hooks calls (contextAt q.queue it.context) cmd)
    (hJobs : ∀ j ∈ q.queue.jobs, JobOk p hooks calls q.queue j) :
    ∃ f final,
      (drain p f q (startScan q.state) = .done final ∨
        drain p f q (startScan q.state) = .blocked final) ∧
      final.queue.StartupWellFormed ∧
      final.queue.cfgFinished = false ∧
      final.queue.jobs = [] ∧
      (∀ k ∈ (startScan final.state).keys,
        (items final.queue k).head?.all (·.phase == .waiting) = true) ∧
      (drain p f q (startScan q.state) = .done final → ∀ e ∈ final.queue.queues, e.2 = []) ∧
      (drain p f q (startScan q.state) = .blocked final → ∃ e ∈ final.queue.queues, e.2 ≠ []) :=
  drain_startup_terminates inp q wf hCfg cb hStateOk hPendingHooks hOpenClients hOpenLe hNoErr hCmds hJobs

def setHookRCmd (name : Bytes) : Command :=
  { argv := [bytes "set-hook", bytes "-R", name]
    group := 0
    line := 0
    flags := [(Parse.Args.ascii 'R', { count := 1, values := [], missingFirst := false })]
    args := [.text name] }

theorem setHookRCmd_nameStr (name : Bytes) : cmdNameStr (setHookRCmd name) = "set-hook" := by
  have h : String.fromUTF8! ⟨(bytes "set-hook").toArray⟩ = "set-hook" := by decide +kernel
  exact h

theorem setHookRCmd_flags (name : Bytes) :
    (setHookRCmd name).has 'E' = false ∧
    (setHookRCmd name).has 'B' = false ∧
    (setHookRCmd name).has 'R' = true :=
  ⟨rfl, rfl, rfl⟩

theorem setHookR_cycle_exhausts (p : Params) (st : State) (cycle : List Bytes) (next : Bytes → Bytes)
    (hClients : st.clients = [])
    (hMeta : (p.metadata (bytes "set-hook")).targetClient = none ∧
      (p.metadata (bytes "set-hook")).source = none ∧
      (p.metadata (bytes "set-hook")).afterHook = false)
    (hCycleClosed : ∀ h ∈ cycle, next h ∈ cycle)
    (hTarget : ∀ h ∈ cycle, ∀ (inv : Invocation), inv.client = none → ∃ t,
      targetFor p (toFind p.given st) inv none (setHookRCmd h) (p.metadata (bytes "set-hook")).target = .ok (t, none, false) ∧
      ∃ owner entry bodyText,
        hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st t)) h = some (owner, entry) ∧
        hookEntryValues entry = [(0, bodyText)] ∧
        p.hookCommands st owner h 0 bodyText = some [setHookRCmd (next h)])
    (hExpand : ∀ q prep h, h ∈ cycle →
      expand p st q prep h = .ok h)
    (h0 : Bytes) (h0In : h0 ∈ cycle) (q : QState)
    (hSt : q.state = st)
    (hJobs : q.queue.jobs = [])
    (hQueues : ∃ item, q.queue.queues = [(none, [item])] ∧
      item.client = none ∧ item.phase = .fresh ∧ item.body = .command (setHookRCmd h0)) :
    ∀ f, drain p f q (startScan q.state) = .exhausted := by
  let Inv : QState → Scan → Prop := fun s sc =>
    s.state = st ∧ s.queue.jobs = [] ∧
    (∃ h item, h ∈ cycle ∧ s.queue.queues = [(none, [item])] ∧
      item.client = none ∧ item.phase = .fresh ∧ item.body = .command (setHookRCmd h)) ∧
    sc.keys = [none]
  have hStep : ∀ s sc, Inv s sc → ∃ s' sc', advance p s (action p s.queue sc) sc = .ok (s', sc') ∧ Inv s' sc' := by
    intro s sc ⟨hS, hJ, ⟨h, item, hIn, hQ, hCl, hPh, hBod⟩, hSc⟩
    cases s with
    | mk stS qS =>
      dsimp only at hS hJ hQ
      obtain rfl : st = stS := hS.symm
      have hAct : action p qS sc = .fire none item [none] := by
        have hIt : items qS none = [item] := by simp [items, hQ, get]
        have hP : (item.phase != .waiting) = true := by simp [hPh]
        unfold action
        rw [hSc]
        simp [hIt, hP]
      rw [hAct]
      unfold advance
      dsimp only
      let qNum := numbered qS
      have hNumQ : qNum.queues = [(none, [item])] := hQ
      have hFire : ∃ q', fireItem p st qS none item = .ok ⟨st, q'⟩ ∧
          q'.jobs = [] ∧ ∃ item', q'.queues = [(none, [item'])] ∧
            item'.client = none ∧ item'.phase = .fresh ∧ item'.body = .command (setHookRCmd (next h)) := by
        unfold fireItem
        simp only [hPh, hBod, hCl, Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        unfold fireCommand
        dsimp only
        have hSrvCl : (toFind p.given st).clients = [] := by simp [toFind, hClients]
        have hCurCl : ∀ cur, Find.Resolution.currentClient (toFind p.given st) ⟨none, cur⟩ = none := by
          intro cur
          unfold Find.Resolution.currentClient
          cases Find.Resolution.bestSession (toFind p.given st) {} (fun _ => true) <;>
            simp [Find.Resolution.bestClient, hSrvCl]
        have hFindCl : ∀ cur, Find.findClient (toFind p.given st) ⟨none, cur⟩ none = none := by
          intro cur
          unfold Find.findClient
          exact hCurCl cur
        let qG := guard p st qNum none "begin" (contextAt qNum item.context).control
        have hGQ : qG.queues = [(none, [item])] :=
          (guard_structSame p st qNum none "begin" (contextAt qNum item.context).control).queues.trans hNumQ
        have hGJ : qG.jobs = [] :=
          (guard_structSame p st qNum none "begin" (contextAt qNum item.context).control).jobs.trans hJ
        have hInvCl : (invocationFor p st qG item).client = none := by
          unfold invocationFor
          simp only [hCl]
          split
          · rfl
          · simp [Option.orElse, hCurCl]
        obtain ⟨t, hTarg, owner, entry, bodyText, hOpt, hVals, hCmds⟩ :=
          hTarget h hIn (invocationFor p st qG item) hInvCl
        have hPrep : prepare p st qG item (setHookRCmd h) (p.metadata (bytes "set-hook")) =
            .ok (qG, ⟨none, none, t, item, setHookRCmd h⟩, invocationFor p st qG item, false) := by
          unfold prepare
          dsimp only
          have hTC : (p.metadata (bytes "set-hook")).targetClient = none := hMeta.1
          have hSrc : (p.metadata (bytes "set-hook")).source = none := hMeta.2.1
          have hSrcEq : targetFor p (toFind p.given st) (invocationFor p st qG item) none (setHookRCmd h) none =
              .ok ((Find.fromClient (toFind p.given st) none {}).getD {}, none, false) := rfl
          simp only [hTC, Option.bind_none, hInvCl, hFindCl, Option.isSome_none, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hSrc, hSrcEq, Pure.pure, Except.pure, Bind.bind,
            Except.bind, Option.elim_none, hTarg]
        have hNameEq : (setHookRCmd h).name = bytes "set-hook" := rfl
        have hGoalEq : fireCommand p st qNum none item (setHookRCmd h) =
            (do
              let planRes ← plan p st qG ⟨none, none, t, item, setHookRCmd h⟩
              enact p st none qG ⟨none, none, t, item, setHookRCmd h⟩ (invocationFor p st qG item)
                (p.metadata (bytes "set-hook")) planRes) := by
          unfold fireCommand
          dsimp only
          have hQGEq : guard p st qNum item.client "begin" (contextAt qNum item.context).control = qG := by
            simp only [qG, hCl]
          rw [hQGEq, hNameEq, hPrep]
          rfl
        change ∃ q', fireCommand p st qNum none item (setHookRCmd h) = .ok ⟨st, q'⟩ ∧ _
        rw [hGoalEq]
        let prep0 : Prepared := ⟨none, none, t, item, setHookRCmd h⟩
        have hPlan : plan p st qG prep0 = (explicitHook p st qG prep0).map (fun pair => Plan.complete pair.1 pair.2) := by
          unfold plan
          change (match cmdNameStr (setHookRCmd h) with
            | "if-shell" => Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2) (ifShell p st qG prep0)
            | "run-shell" => Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2) (runShell p st qG prep0)
            | "source-file" => Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2) (sourceFile p st qG prep0)
            | "wait-for" => Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2) (if prep0.command.has 'E' then waitForEvent st qG prep0 else waitFor st qG prep0 (contextAt qG prep0.parent.context).commandLine)
            | "set-hook" => if prep0.command.has 'E' || (!prep0.command.has 'B' && prep0.command.has 'R') then
                Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2) (explicitHook p st qG prep0)
              else .ok .delegate
            | "show-hooks" => if prep0.command.has 'B' then
                Except.map (fun (pair : QueueData × Disposition) => Plan.complete pair.1 pair.2) (showMonitors p st qG prep0)
              else .ok .delegate
            | "confirm-before" | "command-prompt" =>
              if p.literalCaller then .ok .delegate else .error (bytes "interactive command")
            | _ => .ok .delegate) = _
          rw [setHookRCmd_nameStr h]
          obtain ⟨hE, hB, hR⟩ := setHookRCmd_flags h
          simp [prep0, hE, hB, hR]
        change ∃ q', (Except.bind (plan p st qG prep0)
          (enact p st none qG prep0 (invocationFor p st qG item) (p.metadata (bytes "set-hook")))) = .ok ⟨st, q'⟩ ∧ _
        rw [hPlan]
        have hExp0 : expand p st qG prep0 (valueText ((setHookRCmd h).args.headD (.text []))) = .ok h :=
          hExpand qG prep0 h hIn
        have hExpl : explicitHook p st qG prep0 =
            (enqueueHook p st qG h t (Hooks.field "hook" h) (some { item with client := none })).map (·, .normal) := by
          unfold explicitHook
          obtain ⟨hE, _, _⟩ := setHookRCmd_flags h
          have hNonEmpty : (setHookRCmd h).args.isEmpty = false := rfl
          simp only [prep0, hNonEmpty, Bool.false_eq_true, ↓reduceIte, hE, Bool.false_and,
            Bind.bind, Except.bind, hExp0, Pure.pure, Except.pure, Except.map]
        rw [hExpl]
        have hEnq : ∃ q1 item', enqueueHook p st qG h t (Hooks.field "hook" h) (some { item with client := none }) none false = .ok q1 ∧
            q1.queues = [(none, [item, item'])] ∧ q1.jobs = [] ∧
            item'.client = none ∧ item'.phase = .fresh ∧ item'.body = .command (setHookRCmd (next h)) := by
          unfold enqueueHook
          simp only [hOpt, Bind.bind, Except.bind, hVals, List.foldlM_cons, List.foldlM_nil, Bool.false_eq_true, ↓reduceIte,
            hCmds, Pure.pure, Except.pure, commandBodies, List.map_cons, List.map_nil]
          let qC := countHook p qG owner h
          let fc := freshContext qC {
            current := validCurrent (toFind p.given st) (Hooks.recover p.given st t)
            savedTarget := saveContextTarget st (validCurrent (toFind p.given st) (Hooks.recover p.given st t))
            noHooks := true
            formats := Hooks.field "hook" h
            globalHook := (some { item with client := none }).all (fun it => (contextAt qC it.context).globalHook)
            commandLine := (some { item with client := none }).any (fun it => (contextAt qC it.context).commandLine) }
          have hFcQ : fc.1.queues = [(none, [item])] := hGQ
          have hFcJ : fc.1.jobs = [] := hGJ
          let ins := insertAfter fc.1 item.id none fc.2 [.command (setHookRCmd (next h))]
          let item' : Item := {
            id := fc.1.nextId
            client := none
            context := fc.2
            body := .command (setHookRCmd (next h))
            phase := .fresh }
          refine ⟨ins.1, item', rfl, ?_, ?_, rfl, rfl, rfl⟩
          · unfold ins insertAfter
            simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
              mkItems, List.span, List.span.loop, bne_self_eq_false, List.take_succ_cons, List.take_zero,
              List.drop_succ_cons, List.drop_zero, List.nil_append, List.cons_append, setItems, put, List.reverse_nil]
            rfl
          · unfold ins insertAfter
            simp only [hFcQ, List.find?, List.any_cons, List.any_nil, beq_self_eq_true, Bool.or_false,
              mkItems, setItems]
            exact hFcJ
        obtain ⟨q1, item', hEnqEq, hQ1, hJ1, hCl', hPh', hBod'⟩ := hEnq
        rw [hEnqEq]
        simp only [Except.map, Except.bind, enact]
        have hFin : finish p st q1 none prep0 (p.metadata (bytes "set-hook")) .normal =
            .ok (setItems (guard p st q1 none "end" (contextAt q1 item.context).control) none [item']) := by
          unfold finish applyHooks
          have hNE : (Disposition.normal == Disposition.error) = false := rfl
          have hAF : (p.metadata (bytes "set-hook")).afterHook = false := hMeta.2.2
          simp only [prep0, hCl, hNE, hAF, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
            Bind.bind, Except.bind, Pure.pure, Except.pure]
          have hGQ1 : (guard p st q1 none "end" (contextAt q1 item.context).control).queues = [(none, [item, item'])] :=
            (guard_structSame p st q1 none "end" (contextAt q1 item.context).control).queues.trans hQ1
          simp [items, hGQ1, get]
        rw [hFin]
        let qOut := setItems (guard p st q1 none "end" (contextAt q1 item.context).control) none [item']
        refine ⟨qOut, rfl, ?_, item', ?_, hCl', hPh', hBod'⟩
        · exact (guard_structSame p st q1 none "end" (contextAt q1 item.context).control).jobs.trans hJ1
        · have hGQ1 : (guard p st q1 none "end" (contextAt q1 item.context).control).queues = [(none, [item, item'])] :=
            (guard_structSame p st q1 none "end" (contextAt q1 item.context).control).queues.trans hQ1
          simp [qOut, setItems, hGQ1, put]
      obtain ⟨q', hFireEq, hJ', item', hQ', hCl', hPh', hBod'⟩ := hFire
      rw [hFireEq]
      exact ⟨⟨st, q'⟩, { keys := [none], progressed := _ }, rfl, rfl, hJ',
        ⟨next h, item', hCycleClosed h hIn, hQ', hCl', hPh', hBod'⟩, rfl⟩
  have hEx : ∀ f s sc, Inv s sc → drain p f s sc = .exhausted := by
    intro f
    induction f with
    | zero =>
      intro s sc hInv
      obtain ⟨hS, hJ, ⟨h, item, hIn, hQ, hCl, hPh, hBod⟩, hSc⟩ := hInv
      have hAct : action p s.queue sc = .fire none item [none] := by
        have hIt : items s.queue none = [item] := by simp [items, hQ, get]
        have hP : (item.phase != .waiting) = true := by simp [hPh]
        unfold action
        rw [hSc]
        simp [hIt, hP]
      simp [drain, hAct]
    | succ n ih =>
      intro s sc hInv
      obtain ⟨s', sc', hAdv, hInv'⟩ := hStep s sc hInv
      simp only [drain, hAdv]
      exact ih s' sc' hInv'
  intro f
  have hStart : (startScan q.state).keys = [none] := by rw [hSt]; simp [startScan, hClients]
  obtain ⟨item, hQ, hCl, hPh, hBod⟩ := hQueues
  exact hEx f q (startScan q.state) ⟨hSt, hJobs, ⟨h0, item, h0In, hQ, hCl, hPh, hBod⟩, hStart⟩

theorem setHookR_self_cycle_exhausts (p : Params) (st : State) (name : Bytes)
    (hClients : st.clients = [])
    (hMeta : (p.metadata (bytes "set-hook")).targetClient = none ∧
      (p.metadata (bytes "set-hook")).source = none ∧
      (p.metadata (bytes "set-hook")).afterHook = false)
    (hTarget : ∀ (inv : Invocation), inv.client = none → ∃ t,
      targetFor p (toFind p.given st) inv none (setHookRCmd name) (p.metadata (bytes "set-hook")).target = .ok (t, none, false) ∧
      ∃ owner entry bodyText,
        hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st t)) name = some (owner, entry) ∧
        hookEntryValues entry = [(0, bodyText)] ∧
        p.hookCommands st owner name 0 bodyText = some [setHookRCmd name])
    (hExpand : ∀ q prep, expand p st q prep name = .ok name)
    (q : QState) (hSt : q.state = st) (hJobs : q.queue.jobs = [])
    (hQueues : ∃ item, q.queue.queues = [(none, [item])] ∧
      item.client = none ∧ item.phase = .fresh ∧ item.body = .command (setHookRCmd name)) :
    ∀ f, drain p f q (startScan q.state) = .exhausted :=
  setHookR_cycle_exhausts p st [name] (fun _ => name) hClients hMeta
    (fun _ _ => List.mem_singleton.mpr rfl)
    (fun h hh inv hcl => by rw [List.mem_singleton.mp hh]; exact hTarget inv hcl)
    (fun q prep h hh => by rw [List.mem_singleton.mp hh]; exact hExpand q prep)
    name (List.mem_singleton.mpr rfl) q hSt hJobs hQueues

theorem setHookR_mutual_cycle_exhausts (p : Params) (st : State) (a b : Bytes) (hNe : a ≠ b)
    (hClients : st.clients = [])
    (hMeta : (p.metadata (bytes "set-hook")).targetClient = none ∧
      (p.metadata (bytes "set-hook")).source = none ∧
      (p.metadata (bytes "set-hook")).afterHook = false)
    (hTargetA : ∀ (inv : Invocation), inv.client = none → ∃ t,
      targetFor p (toFind p.given st) inv none (setHookRCmd a) (p.metadata (bytes "set-hook")).target = .ok (t, none, false) ∧
      ∃ owner entry bodyText,
        hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st t)) a = some (owner, entry) ∧
        hookEntryValues entry = [(0, bodyText)] ∧
        p.hookCommands st owner a 0 bodyText = some [setHookRCmd b])
    (hTargetB : ∀ (inv : Invocation), inv.client = none → ∃ t,
      targetFor p (toFind p.given st) inv none (setHookRCmd b) (p.metadata (bytes "set-hook")).target = .ok (t, none, false) ∧
      ∃ owner entry bodyText,
        hookOption st (validCurrent (toFind p.given st) (Hooks.recover p.given st t)) b = some (owner, entry) ∧
        hookEntryValues entry = [(0, bodyText)] ∧
        p.hookCommands st owner b 0 bodyText = some [setHookRCmd a])
    (hExpand : ∀ q prep h, (h = a ∨ h = b) → expand p st q prep h = .ok h)
    (q : QState) (hSt : q.state = st) (hJobs : q.queue.jobs = [])
    (hQueues : ∃ item, q.queue.queues = [(none, [item])] ∧
      item.client = none ∧ item.phase = .fresh ∧ item.body = .command (setHookRCmd a)) :
    ∀ f, drain p f q (startScan q.state) = .exhausted :=
  setHookR_cycle_exhausts p st [a, b] (fun h => if h == a then b else a) hClients hMeta
    (fun h hh => by
      rcases List.mem_cons.mp hh with rfl | h2
      · simp
      · rw [List.mem_singleton.mp h2]
        have hBA : (b == a) = false := by simp [Ne.symm hNe]
        simp [hBA])
    (fun h hh inv hcl => by
      rcases List.mem_cons.mp hh with rfl | h2
      · simpa using hTargetA inv hcl
      · rw [List.mem_singleton.mp h2]
        have hBA : (b == a) = false := by simp [Ne.symm hNe]
        simpa [hBA] using hTargetB inv hcl)
    (fun q prep h hh => by
      rcases List.mem_cons.mp hh with rfl | h2
      · exact hExpand q prep h (Or.inl rfl)
      · exact hExpand q prep h (Or.inr (List.mem_singleton.mp h2)))
    a (List.mem_cons_self ..) q hSt hJobs hQueues

end Tmuxspec.Server.Queue
