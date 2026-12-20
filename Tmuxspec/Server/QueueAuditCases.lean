import Tmuxspec.Server.HooksThm
import Tmuxspec.Server.HooksBehaviorThm
import Tmuxspec.Server.QueueSourceThm
import Tmuxspec.Server.HooksTermStartup
import Tmuxspec.Server.AlertsBehaviorThm

namespace Tmuxspec.Server.Queue.AuditCases

open Parse (bytes)

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def auditGiven : Given := Cases.given

def auditParams : Params :=
  { Cases.params with
    given := auditGiven
    literalCaller := true
    expand := fun _ _ _ _ _ _ input => some input }

def selfRCmd : Command := setHookRCmd (bytes "@self")

def selfRState : State :=
  let st := { Cases.state with clients := [] }
  let entry : Options.Entry := ⟨bytes "@self", .scalar (.string (bytes "set-hook -R @self"))⟩
  { st with options := Options.options_replace st.options .globalSession entry }

def selfRParams : Params :=
  { auditParams with
    metadata := fun _ => {}
    hookCommands := fun _ _ name _ _ =>
      if name == bytes "@self" then some [selfRCmd] else none }

def selfRQueue : QueueData :=
  { queues := [(none, [⟨0, .command selfRCmd, 0, none, .fresh⟩])]
    contexts := [(0, { current := {} })]
    nextId := 1 }

def isExhausted : Result → Bool
  | .exhausted => true
  | _ => false

theorem case_setHookR_self_cycle_exhausts :
    isExhausted (drain selfRParams 3 ⟨selfRState, selfRQueue⟩ (startScan selfRState)) = true := by
  decide +kernel

def selfECmd : Command := setHookECmd (bytes "@ev")

def selfEState : State :=
  let st := { Cases.state with clients := [] }
  let marker : Options.Entry := ⟨Options.Command.eventMarker (bytes "@ev"), .scalar (.string [])⟩
  let entry : Options.Entry := ⟨bytes "@ev", .scalar (.string (bytes "set-hook -E @ev"))⟩
  let opts := Options.options_replace st.options .server marker
  { st with options := Options.options_replace opts .globalSession entry }

def selfEParams : Params :=
  { auditParams with
    metadata := fun _ => {}
    hookCommands := fun _ _ name _ _ =>
      if name == bytes "@ev" then some [selfECmd] else none }

def selfEQueue : QueueData :=
  { queues := [(none, [⟨0, .command selfECmd, 0, none, .fresh⟩])]
    contexts := [(0, { current := {} })]
    nextId := 1 }

def doneHookFires (name : Bytes) : Result → Option Nat
  | .done qs => (get qs.queue.hookCounts (.globalSession, name)).map (·.fires)
  | _ => none

theorem case_setHookE_self_cycle_runs_once :
    doneHookFires (bytes "@ev")
      (drain selfEParams 4 ⟨selfEState, selfEQueue⟩ (startScan selfEState)) = some 1 := by
  decide +kernel

def startupSourcePrep : Prepared :=
  ⟨none, none, {}, ⟨0, .command (selfSourceCmd (bytes "/a")), 0, none, .fresh⟩, selfSourceCmd (bytes "/a")⟩

def startupSourceData (finished : Bool) : QueueData :=
  { queues := [(none, [startupSourcePrep.parent])]
    sourceDepth := [(none, 1)]
    nextId := 1
    cfgFinished := finished }

theorem case_startup_sourceFile_depth_leaks :
    let q0 := sourceCompleted auditParams Cases.state (startupSourceData false) startupSourcePrep 0 false none
    let q1 := sourceCompleted auditParams Cases.state (startupSourceData true) startupSourcePrep 0 false none
    (get q0.sourceDepth none).getD 0 = 1 ∧ (items q0 none).length = 1 ∧
    (items q1 none).length = 2 := by
  decide +kernel

private def startupSourceStart : QState :=
  ⟨{ Cases.state with clients := [] }, { cfgFinished := false }⟩

private def startupRecursiveParams : Params := { Cases.params with fuel := 153 }

private def startupRecursiveResult : Result :=
  runText startupRecursiveParams startupSourceStart none (bytes "source-file /nested")

private def StartupRecursiveFacts (final : QState) : Prop :=
  final.queue.cfgFinished = false ∧
    (get final.queue.sourceDepth none).getD 0 = 50 ∧ final.queue.openSources none = 0 ∧
    final.queue.causes = [bytes "/nested:1: too many nested files"]

theorem case_startup_recursive_source_stops_at_50 :
    match startupRecursiveResult with
    | .done final => StartupRecursiveFacts final
    | _ => False := by
  let checked (result : Result) : Bool :=
    match result with
    | .done final => decide (final.queue.cfgFinished = false ∧
        (get final.queue.sourceDepth none).getD 0 = 50 ∧ final.queue.openSources none = 0 ∧
        final.queue.causes = [bytes "/nested:1: too many nested files"])
    | _ => false
  have result : checked startupRecursiveResult = true := by decide +kernel
  cases ran : startupRecursiveResult with
  | done final =>
    rw [ran] at result
    change StartupRecursiveFacts final
    unfold StartupRecursiveFacts
    exact of_decide_eq_true result
  | blocked _ | outside _ | exhausted => simp [ran, checked] at result

private def recursivePath : Bytes := bytes "/nested"

private def recursiveText : Bytes := bytes "source-file /nested"

private def recursiveCmd (file : Option Bytes) (line group : Nat) : Command :=
  commandOf file false (.mk ((Parse.lookup Parse.table (bytes "source-file")).toOption.getD 0)
    line group [] [.text recursivePath])

private def recursiveItem : Item := ⟨1, .command (recursiveCmd none 1 1), 0, none, .fresh⟩

private def recursiveState : State := { startupSourceStart.state with options := ⟨⟨[]⟩, ⟨[]⟩, ⟨[]⟩, [], [], []⟩ }

private def recursiveQueue (finished : Bool) : QueueData :=
  { queues := [(none, [recursiveItem])], nextId := 2, cfgFinished := finished }

private def recursiveParams (finished : Bool) : Params :=
  { Cases.params with metadata := fun _ => {}, fuel := if finished then 203 else 153 }

theorem case_sourceFile_self_recursion_hypotheses :
    (∃ final, run (recursiveParams false) ⟨recursiveState, recursiveQueue false⟩ = .done final ∧
      (get final.queue.sourceDepth none).getD 0 = 50 ∧
      final.queue.causes = [bytes "/nested:1: too many nested files"]) ∧
    (∃ final, run (recursiveParams true) ⟨recursiveState, recursiveQueue true⟩ = .done final ∧
      (get final.queue.sourceDepth none).getD 0 = 0 ∧
      final.queue.output = [⟨none, .server, bytes "message: /nested:1: too many nested files"⟩]) := by
  have shape (file : Option Bytes) (line group : Nat) : SelfSourceCommand recursivePath
      (recursiveCmd file line group) := by
    have name : (recursiveCmd none 1 1).name = bytes "source-file" := by decide +kernel
    exact ⟨name, rfl, rfl, rfl⟩
  have parsed (finished : Bool) (ctx : Parse.Ctx) (data : QueueData)
      (_ : ctx.file = some recursivePath) (oneGroup : ctx.flags.oneGroup = false)
      (_ : ctx.flags.parseOnly = false) :
      (parseInto (recursiveParams finished) ctx data false recursiveText).2.1 =
        .ok [recursiveCmd ctx.file ctx.firstLine data.nextGroup] := by
    have rawBytes : recursiveText = [115, 111, 117, 114, 99, 101, 45, 102, 105, 108, 101, 32, 47, 110, 101, 115, 116, 101, 100] := by decide +kernel
    have nameBytes : bytes "source-file" = [115, 111, 117, 114, 99, 101, 45, 102, 105, 108, 101] := by decide +kernel
    have pathBytes : recursivePath = [47, 110, 101, 115, 116, 101, 100] := by decide +kernel
    have rawError : (Parse.parseText ctx data.env recursiveText).error = none := by
      rw [rawBytes]
      rfl
    have rawCommands : (Parse.parseText ctx data.env recursiveText).commands =
        [(ctx.firstLine, [.text (bytes "source-file"), .text recursivePath])] := by
      rw [rawBytes, nameBytes, pathBytes]
      rfl
    unfold parseInto parseText
    simp only [oneGroup, Bool.false_eq_true, ↓reduceIte, rawError, rawCommands]
    have lookup : Parse.lookup Parse.table (bytes "source-file") = .ok 81 := by decide +kernel
    have cmdBuilt (line group : Nat) : Parse.parseCmd Parse.table line group
        [.text (bytes "source-file"), .text recursivePath] =
          .ok (.mk ((Parse.lookup Parse.table (bytes "source-file")).toOption.getD 0) line group [] [.text recursivePath]) := by
      simp only [Parse.parseCmd, lookup, Bind.bind, Except.bind]
      rw [pathBytes]
      rfl
    simp [recursiveParams, Cases.params, Cases.fixtureBuilder, Cases.buildCommands, Cases.buildArgs, cmdBuilt,
      recursiveCmd, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
  have noHook (cur : Find.FindState) : hookOption recursiveState cur (bytes "command-error") = none := by
    rcases cur with ⟨session, link, window, pane, index⟩
    cases session <;> cases window <;> cases pane <;>
      simp [hookOption, recursiveState, Options.get, Options.chain, Options.parent, Options.paneRecord,
        Options.options_get_only, Options.options_entries, Options.nodeTree, Options.lookupEntries]
  have target (finished : Bool) (inv : Invocation) (_ : inv.client = none) :
      ∃ t, targetFor (recursiveParams finished) (toFind (recursiveParams finished).given recursiveState)
        inv none (selfSourceCmd recursivePath) ((recursiveParams finished).metadata (bytes "source-file")).target =
        .ok (t, none, false) := ⟨_, rfl⟩
  have parser (finished : Bool) (ctx : Parse.Ctx) (data : QueueData)
      (file : ctx.file = some recursivePath) (group : ctx.flags.oneGroup = false)
      (only : ctx.flags.parseOnly = false) :
      ∃ cmd, (parseInto (recursiveParams finished) ctx data false recursiveText).2.1 = .ok [cmd] ∧
        SelfSourceCommand recursivePath cmd :=
    ⟨_, parsed finished ctx data file group only, shape ctx.file ctx.firstLine data.nextGroup⟩
  constructor
  · obtain ⟨final, _, _, _, ran, depth, _, _, _, _, _, _⟩ :=
      sourceFile_self_recursion_terminates (recursiveParams false) recursiveState recursivePath recursiveText
        recursiveItem (recursiveCmd none 1 1) (recursiveQueue false) 0 0 false
        rfl (by decide +kernel) (by decide +kernel) (fun _ => rfl) ⟨rfl, rfl, rfl⟩ (target false) (by decide +kernel) (by decide +kernel) (parser false)
        noHook rfl rfl rfl rfl rfl rfl rfl (by decide) ⟨rfl, rfl, rfl⟩ (shape none 1 1) (by decide) rfl
    refine ⟨final, ran, depth, ?_⟩
    have actual : final.queue.causes = [bytes "/nested:1: too many nested files"] := by
      let check (result : Result) : Bool := match result with
        | .done result => decide (result.queue.causes = [bytes "/nested:1: too many nested files"])
        | _ => false
      have checked : check (run (recursiveParams false) ⟨recursiveState, recursiveQueue false⟩) = true := by
        decide +kernel
      rw [ran] at checked
      exact of_decide_eq_true checked
    exact actual
  · obtain ⟨final, _, _, _, ran, depth, _, _, _⟩ :=
      sourceFile_self_recursion_stops_at_50 (recursiveParams true) recursiveState recursivePath recursiveText
        recursiveItem (recursiveCmd none 1 1) (recursiveQueue true) 0
        rfl (by decide +kernel) (by decide +kernel) (fun _ => rfl) ⟨rfl, rfl, rfl⟩ (target true) (by decide +kernel) (by decide +kernel) (parser true)
        noHook rfl rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ (shape none 1 1) (by decide) rfl
    refine ⟨final, ran, depth, ?_⟩
    let check (result : Result) : Bool := match result with
      | .done result => decide (result.queue.output =
          [⟨none, .server, bytes "message: /nested:1: too many nested files"⟩])
      | _ => false
    have checked : check (run (recursiveParams true) ⟨recursiveState, recursiveQueue true⟩) = true := by
      decide +kernel
    rw [ran] at checked
    exact of_decide_eq_true checked

theorem case_startup_recursive_source_not_exact :
    match startupRecursiveResult with
    | .done final => ¬ final.queue.WellFormed
    | _ => False := by
  have outcome := case_startup_recursive_source_stops_at_50
  cases ran : startupRecursiveResult with
  | done final =>
    intro wf
    simp only [ran] at outcome
    unfold StartupRecursiveFacts at outcome
    have depth := wf.sourceDepth none
    rw [outcome.2.1, outcome.2.2.1] at depth
    omega
  | blocked _ | outside _ | exhausted => simp only [ran] at outcome

theorem case_startup_recursive_source_loses_exact_depth :
    let pending := submit startupRecursiveParams startupSourceStart none (bytes "source-file /nested")
    pending.queue.WellFormed ∧
      match drain startupRecursiveParams startupRecursiveParams.fuel pending (startScan pending.state) with
      | .done final => ¬ final.queue.WellFormed
      | _ => False := by
  have empty : startupSourceStart.queue.WellFormed := by
    constructor <;> simp [startupSourceStart, QueueData.allItems, QueueData.openSources, QueueData.waitRefs, get]
  exact ⟨(submit_wellFormed _ _ _ _ _ empty).1, case_startup_recursive_source_not_exact⟩

theorem case_startup_multi_file_budget :
    let p := Cases.params
    let start := submit p startupSourceStart none (bytes "source-file /nested /nested")
    let step := fun (q : QState) (scan : Scan) => advance p q (action p q.queue scan) scan
    (match step start (startScan start.state) with
    | .ok (waiting, scan) =>
      match step waiting scan with
      | .ok (afterFirstRead, scan') =>
        match step afterFirstRead scan' with
        | .ok (resumed, _) =>
          decide (startupDepthBudget [none] start.queue = 50 ∧
            startupDepthBudget [none] waiting.queue = 49 ∧
            startupDepthBudget [none] afterFirstRead.queue = 49 ∧
            startupDepthBudget [none] resumed.queue = 49 ∧
            startupSourceWork waiting.queue = 3 ∧ startupSourceWork afterFirstRead.queue = 2 ∧
            startupSourceWork resumed.queue = 0)
        | .error _ => false
      | .error _ => false
    | .error _ => false) = true := by
  decide +kernel

private def rankFields : ElemKey → List Nat
  | .cont => [0]
  | .callback => [1]
  | .shellJob => [2]
  | .active g d s h b k => [3, g, d, s, h, b, k]

theorem case_startup_source_completion_rank_rises :
    let st := { Cases.state with clients := [] }
    let start := submit Cases.params ⟨st, { cfgFinished := false }⟩ none (bytes "source-file /nested")
    let step := fun (q : QState) (scan : Scan) => advance Cases.params q (action Cases.params q.queue scan) scan
    (match step start (startScan st) with
    | .ok (waiting, scan) =>
      match step waiting scan with
      | .ok (resumed, _) =>
        decide ((queueElems 50 (fun _ => 0) waiting.queue).map rankFields = [[3, 1, 50, 0, 1, 0, 0]] ∧
          (queueElems 50 (fun _ => 0) resumed.queue).map rankFields = [[0], [3, 1, 50, 1, 0, 0, 1]] ∧
          (get resumed.queue.sourceDepth none).getD 0 = 1 ∧ resumed.queue.openSources none = 0)
      | .error _ => false
    | .error _ => false) = true := by
  decide +kernel

theorem case_startup_source_callback_budget_rises :
    let st := { Cases.state with clients := [] }
    let item : Item := ⟨1, .callback (.sourceComplete none), 0, none, .fresh⟩
    let q : QueueData :=
      { cfgFinished := false
        queues := [(none, [item])]
        sourceDepth := [(none, 1)]
        nextId := 2 }
    (match fireItem Cases.params st q none item with
    | .ok after =>
      decide (startupDepthBudget [none] q = 49 ∧ startupDepthBudget [none] after.queue = 50 ∧
        sourceCbsBehind q.allItems = 1 ∧ sourceCbsBehind after.queue.allItems = 0 ∧
        startupReadBudget 0 q q.sourceDepthSurplus = 50 ∧
        startupReadBudget 0 after.queue after.queue.sourceDepthSurplus = 50 ∧
        q.openSources none = 1 ∧ after.queue.openSources none = 0 ∧ after.queue.cfgFinished = false)
    | .error _ => false) = true := by
  decide +kernel

def alertGiven : Given := { Cases.given with catalog := Options.catalog }

def alertSession (attached : Nat) : Session :=
  { id := 0, name := bytes "s0", current := 0, attached := attached, links := [⟨0, 0⟩] }

def alertState (attached : Nat) : State :=
  let base := { Cases.state with sessions := [alertSession attached], clients := [] }
  let entry : Options.Entry := ⟨bytes "monitor-activity", .scalar (.number 1)⟩
  { base with options := Options.options_replace base.options .globalWindow entry }

def settledCurrentMask (attached : Nat) : Nat :=
  let st := alertState attached
  let e : Alerts.Effect := ⟨st, Alerts.refreshLinks st {}, [], []⟩
  let done := Alerts.settleSelections alertGiven (Alerts.selectWindow alertGiven e 0)
  match sessionById done.state 0 with
  | some s => Alerts.mask s s.current
  | none => 99

theorem case_selectWindow_detached_activity_rearms :
    settledCurrentMask 0 = 2 ∧ settledCurrentMask 1 = 0 := by
  decide +kernel

def lostData : QueueData :=
  { queues := [(some 0, [⟨0, .callback .noop, 0, some 0, .waiting⟩,
                         ⟨1, .callback .noop, 0, some 0, .waiting⟩]),
               (some 1, [⟨2, .callback .noop, 0, some 1, .waiting⟩])]
    channels := [(bytes "ch", { locked := true, waiters := [0, 2], lockers := [1] })]
    eventWaiters := [⟨0, bytes "@ev", none, false, none⟩, ⟨2, bytes "@ev", none, false, none⟩]
    nextId := 3 }

theorem case_clientLost_drops_waits_keeps_lock :
    let q' := clientLost lostData 0
    (get q'.channels (bytes "ch")) = some { locked := true, waiters := [2], lockers := [] } ∧
    q'.eventWaiters = [⟨2, bytes "@ev", none, false, none⟩] := by
  decide +kernel

def depth50Result : Option (Disposition × List Output) :=
  let q : QueueData := { sourceDepth := [(none, 50)], cfgFinished := true }
  match sourceFile auditParams Cases.state q startupSourcePrep with
  | .ok (q', disp) => some (disp, q'.output)
  | .error _ => none

theorem case_sourceFile_depth_50_errors :
    depth50Result = some (.error, [⟨none, .server, bytes "message: too many nested files"⟩]) := by
  decide +kernel

end Tmuxspec.Server.Queue.AuditCases
