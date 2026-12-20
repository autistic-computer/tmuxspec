import Tmuxspec.Server.ExecExeThm

namespace Tmuxspec.Server.Exec.QueueReviewCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def f1ExecParams : Params :=
  let names := ["after-display-message", "automatic-rename", "default-shell", "default-size",
    "update-environment", "window-size"].map bytes
  { catalog := { rows := Options.catalog.rows.filter (fun row => names.contains row.name), renames := [] } }

def f1Inputs : QueueInputs :=
  { build := Queue.Cases.fixtureBuilder }

def f1Full : Full :=
  appendClient (initial f1ExecParams) (bytes "c0") none true { control := true }

def f1Params : Queue.Params :=
  queueParams f1ExecParams f1Inputs f1Full

def f1Q : Queue.QState :=
  (queued f1Full).toQState

def f1Text : Bytes :=
  bytes "display-message -p hi"

def f1Submitted : Queue.QState :=
  Queue.textInput f1Params f1Q (some 0) f1Text

def f1Client : Client :=
  match f1Full.state.clients with
  | c :: _ => c
  | [] => { name := bytes "" }

def f1Item : Queue.Item :=
  match f1Submitted.queue.queues with
  | [(_, [it])] => it
  | _ => { id := 0, context := 0, client := none, body := .callback .noop }

def f1Cmd : Queue.Command :=
  match f1Item.body with
  | .command cmd => cmd
  | .callback _ => { argv := [], group := 0, line := 0 }

def f1Prep : Queue.Prepared :=
  match Queue.prepare f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item f1Cmd
      (f1Params.metadata f1Cmd.name) with
  | .ok (_, prep, _, _) => prep
  | .error _ => { client := none, targetClient := none, target := {}, parent := f1Item, command := f1Cmd }

def f1Delegated : Step × Queue.QueueData :=
  (Queue.delegated f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Prep
    (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item)).getD
    ({ state := f1Submitted.state }, f1Submitted.queue)

theorem f1_clients : f1Submitted.state.clients = [f1Client] := rfl

theorem f1_client_control : f1Client.control = true := by
  decide +kernel

theorem f1_queues : f1Submitted.queue.queues = [(some 0, [f1Item])] := by
  have hShape : f1Submitted.queue.queues.map (fun e => (e.1, e.2.length)) = [(some 0, 1)] := by
    decide +kernel
  unfold f1Item
  cases hQ : f1Submitted.queue.queues with
  | nil => rw [hQ] at hShape; cases hShape
  | cons e rest =>
    cases rest with
    | cons _ _ => simp [hQ] at hShape
    | nil =>
      obtain ⟨k, xs⟩ := e
      cases xs with
      | nil => simp [hQ] at hShape
      | cons it tl =>
        cases tl with
        | cons _ _ => simp [hQ] at hShape
        | nil =>
          simp only [hQ, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at hShape
          have hK : k = some 0 := hShape.1
          subst hK
          rfl

theorem f1_item_fresh_body :
    f1Item.phase = .fresh ∧ f1Item.body = .command f1Cmd ∧
    (f1Item.client.isSome && (Queue.clientAt f1Submitted.state f1Item.client).isNone) = false := by
  have hPh : f1Item.phase = .fresh := by decide +kernel
  have hAl : (f1Item.client.isSome && (Queue.clientAt f1Submitted.state f1Item.client).isNone) = false := by
    decide +kernel
  have hIsCmd : (match f1Item.body with | .command _ => true | .callback _ => false) = true := by
    decide +kernel
  refine ⟨hPh, ?_, hAl⟩
  unfold f1Cmd
  cases hB : f1Item.body with
  | command cmd => rfl
  | callback cb => rw [hB] at hIsCmd; cases hIsCmd

theorem f1_prepare_eq :
    Queue.prepare f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item f1Cmd
      (f1Params.metadata f1Cmd.name) =
    .ok (Queue.begun f1Params f1Submitted f1Item, f1Prep,
      Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item, false) := by
  unfold f1Prep
  unfold Queue.prepare
  dsimp only
  have hMeta :
      (f1Params.metadata f1Cmd.name).targetClient = some 'c' ∧
      (f1Params.metadata f1Cmd.name).clientCanFail = true ∧
      (f1Params.metadata f1Cmd.name).source = none := by
    decide +kernel
  obtain ⟨hTc, hCanFail, hNoSrc⟩ := hMeta
  rw [hCanFail, hNoSrc]
  have hSrcEq :
      Queue.targetFor f1Params (toFind f1Params.given f1Submitted.state)
        (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item)
        (Find.findClient (toFind f1Params.given f1Submitted.state)
          ⟨(Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item).client,
           (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item).current⟩
          ((f1Params.metadata f1Cmd.name).targetClient.bind f1Cmd.flag))
        f1Cmd none =
      .ok ((Find.fromClient (toFind f1Params.given f1Submitted.state)
        (Find.findClient (toFind f1Params.given f1Submitted.state)
          ⟨(Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item).client,
           (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item).current⟩
          ((f1Params.metadata f1Cmd.name).targetClient.bind f1Cmd.flag)) {}).getD {}, none, false) := rfl
  rw [hSrcEq]
  simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Bind.bind, Except.bind, Option.elim_none]
  have hTgt :
      (match Queue.targetFor f1Params (toFind f1Params.given f1Submitted.state)
          (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item)
          (Find.findClient (toFind f1Params.given f1Submitted.state)
            ⟨(Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item).client,
             (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item).current⟩
            ((f1Params.metadata f1Cmd.name).targetClient.bind f1Cmd.flag))
          f1Cmd (f1Params.metadata f1Cmd.name).target with
      | .ok (_, none, false) => true
      | _ => false) = true := by
    decide +kernel
  generalize Queue.targetFor f1Params (toFind f1Params.given f1Submitted.state)
      (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item)
      (Find.findClient (toFind f1Params.given f1Submitted.state)
        ⟨(Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item).client,
         (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item).current⟩
        ((f1Params.metadata f1Cmd.name).targetClient.bind f1Cmd.flag))
      f1Cmd (f1Params.metadata f1Cmd.name).target = tgtRes at hTgt ⊢
  cases tgtRes with
  | error _ => cases hTgt
  | ok triple =>
    obtain ⟨t, msg, fl⟩ := triple
    cases msg with
    | some _ => cases hTgt
    | none =>
      cases fl with
      | true => cases hTgt
      | false => rfl

theorem f1_plan_done :
    Queue.plan f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Prep = .ok .delegate ∧
    Queue.takeCommandDone f1Params (Queue.begun f1Params f1Submitted f1Item) (some 0) =
      (Queue.begun f1Params f1Submitted f1Item, none) := by
  refine ⟨?_, ?_⟩
  · unfold Queue.plan
    have hName : String.fromUTF8! ⟨f1Prep.command.name.toArray⟩ = "display-message" := by decide +kernel
    rw [hName]; rfl
  · unfold Queue.takeCommandDone
    rfl

theorem f1_delegated_eq :
    Queue.delegated f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Prep
      (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item) =
    some f1Delegated := by
  unfold f1Delegated
  cases h : Queue.delegated f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Prep
      (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item) with
  | none =>
    have hIsSome : (Queue.delegated f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Prep
      (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item)).isSome = true := by
      decide +kernel
    simp [h] at hIsSome
  | some pair => rfl

theorem f1_hook_entries_empty (target : Find.FindState) (owner : Options.Node) (entry : Options.Entry)
    (hOpt : Queue.hookOption f1Delegated.1.state target (bytes "after-display-message") = some (owner, entry)) :
    Options.options_array_items entry = [] := by
  have hEmptyTrees :
      f1Delegated.1.state.options.sessions = [] ∧
      f1Delegated.1.state.options.windows = [] ∧
      f1Delegated.1.state.options.panes = [] := by
    decide +kernel
  have hGlob :
      (match Options.options_get_only Options.catalog f1Delegated.1.state.options .globalSession
          (bytes "after-display-message") with
      | some (_, e) => (Options.options_array_items e).isEmpty
      | none => true) = true := by
    decide +kernel
  have hWin :
      (match Options.options_get_only Options.catalog f1Delegated.1.state.options .globalWindow
          (bytes "after-display-message") with
      | some (_, e) => (Options.options_array_items e).isEmpty
      | none => true) = true := by
    decide +kernel
  have hFindSess : ∀ n, Options.get Options.catalog f1Delegated.1.state.options (.session n)
      (bytes "after-display-message") =
      Options.options_get_only Options.catalog f1Delegated.1.state.options .globalSession
        (bytes "after-display-message") := by
    intro n
    simp [Options.get, Options.chain, Options.parent, Options.options_get_only, Options.options_entries,
      Options.nodeTree, hEmptyTrees.1, Options.lookupEntries]
  have hFindGlob : Options.get Options.catalog f1Delegated.1.state.options .globalSession
      (bytes "after-display-message") =
      Options.options_get_only Options.catalog f1Delegated.1.state.options .globalSession
        (bytes "after-display-message") := by
    simp [Options.get, Options.chain, Options.parent]
  have hFindPane : ∀ n, Options.get Options.catalog f1Delegated.1.state.options (.pane n)
      (bytes "after-display-message") = none := by
    intro n
    simp [Options.get, Options.chain, Options.parent, Options.paneRecord, Options.options_get_only,
      Options.options_entries, Options.nodeTree, hEmptyTrees.2.2, Options.lookupEntries]
  have hFindWin : ∀ n, Options.get Options.catalog f1Delegated.1.state.options (.window n)
      (bytes "after-display-message") =
      Options.options_get_only Options.catalog f1Delegated.1.state.options .globalWindow
        (bytes "after-display-message") := by
    intro n
    simp [Options.get, Options.chain, Options.parent, Options.options_get_only, Options.options_entries,
      Options.nodeTree, hEmptyTrees.2.1, Options.lookupEntries]
  unfold Queue.hookOption at hOpt
  dsimp only at hOpt
  have hFirst : Options.get Options.catalog f1Delegated.1.state.options
      (target.session.map Options.Node.session |>.getD .globalSession)
      (bytes "after-display-message") =
      Options.options_get_only Options.catalog f1Delegated.1.state.options .globalSession
        (bytes "after-display-message") := by
    cases target.session with
    | none => exact hFindGlob
    | some n => exact hFindSess n
  rw [hFirst] at hOpt
  cases hG : Options.options_get_only Options.catalog f1Delegated.1.state.options .globalSession
      (bytes "after-display-message") with
  | some loc =>
    rw [hG] at hOpt hGlob
    simp only [Option.orElse_some, Option.some.injEq] at hOpt
    cases hOpt
    exact List.isEmpty_iff.mp hGlob
  | none =>
    rw [hG] at hOpt
    simp only [Option.orElse_none] at hOpt
    have hPaneNone : target.pane.bind ((fun node => Options.get Options.catalog f1Delegated.1.state.options node (bytes "after-display-message")) ∘ Options.Node.pane) = none := by
      cases target.pane with
      | none => rfl
      | some n => simp [hFindPane n]
    rw [hPaneNone] at hOpt
    simp only [Option.orElse_none] at hOpt
    cases hW : target.window with
    | none => simp [hW] at hOpt
    | some wid =>
      simp only [hW, Option.bind_some, Function.comp_apply, hFindWin wid] at hOpt
      cases hGW : Options.options_get_only Options.catalog f1Delegated.1.state.options .globalWindow
          (bytes "after-display-message") with
      | none => rw [hGW] at hOpt; cases hOpt
      | some loc =>
        rw [hGW] at hOpt hWin
        cases hOpt
        exact List.isEmpty_iff.mp hWin

theorem f1_delegated_props :
    Queue.DelegateSame (Queue.begun f1Params f1Submitted f1Item) f1Delegated.2 ∧
    f1Delegated.1.events = [] ∧
    f1Delegated.1.status = .ok ∧
    f1Delegated.1.lines = [bytes "hi"] ∧
    f1Delegated.1.error = none ∧
    f1Delegated.1.state.clients = [f1Client] ∧
    Queue.delegatedEventsList f1Params f1Submitted.state
      (Queue.recordStep f1Delegated.2 f1Submitted.state f1Prep f1Delegated.1) f1Prep f1Delegated.1 = [] ∧
    Queue.activeHookName f1Prep (f1Params.metadata f1Cmd.name) (Queue.completedAs f1Delegated.1) =
      some (bytes "after-display-message") := by
  have hQDel : queueDelegate f1ExecParams f1Inputs f1Full.keys f1Submitted.state
      (Queue.begun f1Params f1Submitted f1Item) f1Prep
      (Queue.invocationFor f1Params f1Submitted.state (Queue.begun f1Params f1Submitted f1Item) f1Item) =
      some (f1Delegated.1, f1Delegated.2) := by
    simpa [Queue.delegated, f1Params, queueParams] using f1_delegated_eq
  have hSafe := queueDelegate_safe f1ExecParams f1Inputs f1Full.keys hQDel
  have hOut : f1Delegated.2.output = (Queue.begun f1Params f1Submitted f1Item).output := by decide +kernel
  have hNum : f1Delegated.2.number = (Queue.begun f1Params f1Submitted f1Item).number := by decide +kernel
  have hCap : f1Delegated.2.capture = (Queue.begun f1Params f1Submitted f1Item).capture := by decide +kernel
  have hEv : f1Delegated.1.events = [] := by decide +kernel
  have hSt : f1Delegated.1.status = .ok := by decide +kernel
  have hLn : f1Delegated.1.lines = [bytes "hi"] := by decide +kernel
  have hEr : f1Delegated.1.error = none := by decide +kernel
  have hCl : f1Delegated.1.state.clients = [f1Client] := by decide +kernel
  have hDelEv : (Queue.delegatedEventsList f1Params f1Submitted.state
      (Queue.recordStep f1Delegated.2 f1Submitted.state f1Prep f1Delegated.1) f1Prep f1Delegated.1).isEmpty = true := by
    decide +kernel
  have hHook : Queue.activeHookName f1Prep (f1Params.metadata f1Cmd.name) (Queue.completedAs f1Delegated.1) =
      some (bytes "after-display-message") := by
    decide +kernel
  exact ⟨⟨hSafe.toWorkStill, hSafe.contexts, hSafe.nextId, hSafe.cfgFinished, hOut, hNum, hCap⟩,
    hEv, hSt, hLn, hEr, hCl, List.isEmpty_iff.mp hDelEv, hHook⟩

theorem prepare_parent_command (p : Queue.Params) (st : State) (q : Queue.QueueData)
    (item : Queue.Item) (cmd : Queue.Command) (metadata : Queue.Metadata)
    {q' : Queue.QueueData} {prep : Queue.Prepared} {inv : Invocation} {failed : Bool}
    (h : Queue.prepare p st q item cmd metadata = .ok (q', prep, inv, failed)) :
    prep.parent = item ∧ prep.command = cmd := by
  unfold Queue.prepare at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · obtain ⟨⟨_, _, f1⟩, _, hAfter1⟩ := Queue.except_bind_ok h
    dsimp only at hAfter1
    split at hAfter1
    · cases hAfter1; exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _, _⟩, _, hAfter2⟩ := Queue.except_bind_ok hAfter1
      cases hAfter2; exact ⟨rfl, rfl⟩

theorem review_finding1_control_client_queueParams :
    ∃ next,
      Queue.runText (queueParams f1ExecParams f1Inputs f1Full) f1Q (some 0) f1Text = .done next ∧
      next.state = f1Delegated.1.state ∧
      next.queue.output =
        [⟨some 0, .control, bytes "%begin 0 1 1"⟩,
         ⟨some 0, .control, bytes "hi"⟩,
         ⟨some 0, .control, bytes "%end 0 1 1"⟩] := by
  obtain ⟨hFresh, hBody, hAlive⟩ := f1_item_fresh_body
  obtain ⟨hPlan, hNoDone⟩ := f1_plan_done
  obtain ⟨hSame, hEv, hStat, hLines, hErr, hClAfter, hDelEv, hHookName⟩ := f1_delegated_props
  have hPrepFields := prepare_parent_command _ _ _ _ _ _ f1_prepare_eq
  have hOrd : Queue.OrdinaryStep f1Params f1Submitted (some 0) f1Item f1Cmd f1Prep f1Delegated.1 f1Delegated.2 := {
    fresh := hFresh
    body := hBody
    alive := hAlive
    parent := hPrepFields.1
    command := hPrepFields.2
    prepared := f1_prepare_eq
    choice := hPlan
    noDone := hNoDone
    exec := f1_delegated_eq
    same := hSame
    events := by simp [Queue.extraEvents, hEv]
    completed := Or.inl hStat
    noSplitWait := by decide +kernel
    noWaiters := rfl
    ctxFresh := by decide +kernel
    noLifecycle := fun _ _ ev hMem => by rw [hDelEv] at hMem; cases hMem
    hooks := fun target name owner entry hAct hOpt => by
      rw [hHookName, Option.some.injEq] at hAct
      subst hAct
      exact f1_hook_entries_empty target owner entry hOpt
  }
  have hOutStep : Queue.ClientOutputStep 0 f1Submitted f1Prep f1Client := {
    recipient := by decide +kernel
    parentClient := by decide +kernel
    client := by simp [Queue.clientAt, f1_clients]
    visible := Or.inl f1_client_control
  }
  obtain ⟨next, hRun, hState, hOut⟩ :=
    Queue.runText_single f1Params f1Q f1Text f1Client f1Item f1Cmd f1Prep f1Delegated.1 f1Delegated.2
      f1Submitted rfl f1_clients f1_queues rfl (n := 998) rfl hOrd hOutStep
  refine ⟨next, hRun, hState, ?_⟩
  have hSubOut : f1Submitted.queue.output = [] := rfl
  have hSubNum : f1Submitted.queue.number = 0 := rfl
  have hCtxCtrl : (Queue.contextAt f1Submitted.queue f1Prep.parent.context).control = true := by decide +kernel
  have hEndCtrl : Queue.endGuardControl f1Params f1Submitted.state f1Delegated.1.state f1Submitted.queue (some 0) = true := by
    simp [Queue.endGuardControl, Queue.clientAt, hClAfter, f1_client_control]
  rw [hOut, hSubOut, hSubNum, f1_client_control, hEndCtrl, hCtxCtrl]
  simp only [List.nil_append, Queue.stepOutputFor, Queue.bodyOutputFor, hLines, hErr, hStat,
    beq_iff_eq, reduceCtorEq, ↓reduceIte, List.map_cons, List.map_nil, Option.toList_none,
    List.append_nil, List.cons_append]
  have hBeg : Queue.guardLine f1Params 1 "begin" true = bytes "%begin 0 1 1" := by decide +kernel
  have hEnd : Queue.guardLine f1Params 1 "end" true = bytes "%end 0 1 1" := by decide +kernel
  rw [hBeg, hEnd]

def f3Full : Full :=
  appendClient (appendClient (initial f1ExecParams) (bytes "c0") none true {}) (bytes "c1") none true {}

def f3Inputs : QueueInputs :=
  { files := [(bytes "/src.conf", bytes "set-option -g @ran yes\n")]
    build := Queue.Cases.fixtureBuilder }

def f3SourceCmd : Queue.Command :=
  { argv := [bytes "source-file", bytes "/src.conf"]
    group := 1
    line := 0
    args := [.text (bytes "/src.conf")] }

def f3SourceItem : Queue.Item :=
  { id := 1, client := some 0, context := 0, phase := .waiting, body := .command f3SourceCmd }

def f3SourceJob : Queue.Job :=
  { id := 2
    prepared := { client := some 0, targetClient := some 0, target := {}, parent := f3SourceItem, command := f3SourceCmd }
    background := false
    work := .source { files := [bytes "/src.conf"], tail := 1, verbose := false, parseOnly := false, failed := false } }

def f3Queue : QueueState :=
  let base := queued f3Full
  { base with
    queue := { base.queue with
      queues := [(some 0, [f3SourceItem])]
      contexts := [(0, {})]
      jobs := [f3SourceJob]
      sourceDepth := [(some 0, 1)]
      nextId := 3
      cfgFinished := true } }

theorem f3_queueStateOK : QueueStateOK f3Queue.state f3Queue.queue := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simp [f3Queue, Queue.QueueData.allItems]
  · intro it hit cmd _
    simp only [f3Queue, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; decide +kernel
  · intro _ _ hCh; cases hCh
  · intro job hJ _
    simp only [f3Queue, List.mem_singleton] at hJ
    subst hJ
    exact ⟨f3SourceItem, rfl, rfl⟩
  · intro key
    cases key with
    | none => simp [f3Queue, Queue.get, Queue.QueueData.openSources, Queue.QueueData.allItems, Queue.sourceJobFor, Queue.sourceCallbackFor, f3SourceJob, f3SourceItem]
    | some k =>
      cases k with
      | zero => simp [f3Queue, Queue.get, Queue.QueueData.openSources, Queue.QueueData.allItems, Queue.sourceJobFor, Queue.sourceCallbackFor, f3SourceJob, f3SourceItem]
      | succ m => simp [f3Queue, Queue.get, Queue.QueueData.openSources, Queue.QueueData.allItems, Queue.sourceJobFor, Queue.sourceCallbackFor, f3SourceJob, f3SourceItem]
  · intro _ hW; cases hW
  · simp [f3Queue]
  · simp [f3Queue, queued]
  · intro it hit
    simp only [f3Queue, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; decide +kernel
  · simp [f3Queue]
  · intro job hJ
    simp only [f3Queue, List.mem_singleton] at hJ
    subst hJ; decide +kernel
  · intro job hJ _
    simp only [f3Queue, List.mem_singleton] at hJ
    subst hJ; decide +kernel
  · intro entry hE it hit
    simp only [f3Queue, List.mem_singleton] at hE
    subst hE; cases hit
  · intro it hit _
    simp only [f3Queue, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; exact ⟨f3SourceCmd, rfl⟩
  · simp [f3Queue, queued, Queue.QueueData.waitRefs, f3SourceJob]
  · intro job hJ batch hW
    simp only [f3Queue, List.mem_singleton] at hJ
    subst hJ; cases hW
    exact ⟨rfl, (some 0, [f3SourceItem]), List.mem_cons_self ..,
      ⟨f3SourceItem, List.mem_cons_self .., rfl⟩,
      ⟨f3SourceItem, List.mem_cons_self .., rfl⟩⟩
  · intro cid xs hM _
    simp only [f3Queue, List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hM
    obtain ⟨rfl, _⟩ := hM
    decide +kernel
  · intro cid xs hM it hit
    simp only [f3Queue, List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at hM
    obtain ⟨rfl, rfl⟩ := hM
    simp only [List.mem_singleton] at hit
    subst hit; rfl
  · intro cid hPos
    cases cid with
    | zero => decide +kernel
    | succ m =>
      simp [f3Queue, Queue.QueueData.openSources, Queue.QueueData.allItems, Queue.sourceJobFor,
        Queue.sourceCallbackFor, f3SourceJob, f3SourceItem] at hPos
  · intro job hJ hBg
    simp only [f3Queue, List.mem_singleton] at hJ
    subst hJ; cases hBg
  · intro job hJ _ it hit _
    simp only [f3Queue, List.mem_singleton] at hJ
    subst hJ
    simp only [f3Queue, Queue.QueueData.allItems, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_singleton] at hit
    subst hit; rfl
  · intro job hJ _
    simp only [f3Queue, List.mem_singleton] at hJ
    subst hJ; decide +kernel

theorem review_finding3_disconnect_foreground_source :
    ∃ final,
      disconnectClient f1ExecParams f3Inputs f3Queue 0 = .done final ∧
      QueueStateOK final.state final.queue ∧
      final.state.clients.length = 1 ∧
      final.queue.jobs = [] ∧
      final.queue.openSources (some 1) = 0 ∧
      Queue.get final.queue.queues (some 1) = none ∧
      Options.options_get f1ExecParams.catalog final.state.options .globalSession (bytes "@ran") = none := by
  have hOk := disconnectClient_queueWellFormed f1ExecParams f3Inputs f3Queue 0 f3_queueStateOK
  cases hRes : disconnectClient f1ExecParams f3Inputs f3Queue 0 with
  | done final =>
    rw [hRes] at hOk
    have hCheck :
        (match disconnectClient f1ExecParams f3Inputs f3Queue 0 with
        | .done s =>
          s.state.clients.length == 1 &&
          s.queue.jobs.isEmpty &&
          s.queue.openSources (some 1) == 0 &&
          (Queue.get s.queue.queues (some 1)).isNone &&
          (Options.options_get f1ExecParams.catalog s.state.options .globalSession (bytes "@ran")).isNone
        | _ => false) = true := by decide +kernel
    rw [hRes] at hCheck
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at hCheck
    exact ⟨final, rfl, hOk, hCheck.1.1.1.1, hCheck.1.1.1.2, hCheck.1.1.2, hCheck.1.2, hCheck.2⟩
  | blocked _ | outside _ | rejected _ | exhausted =>
    have hDone : (match disconnectClient f1ExecParams f3Inputs f3Queue 0 with | .done _ => true | _ => false) = true := by
      decide +kernel
    rw [hRes] at hDone
    cases hDone

end Tmuxspec.Server.Exec.QueueReviewCases
