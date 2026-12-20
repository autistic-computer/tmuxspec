import Tmuxspec.Server.QueueInterleaveThm

namespace Tmuxspec.Server.Queue

open Parse (bytes)

theorem afterHook_splice_one (p : Params) (st : State) (q : QueueData)
    (client : Nat) (prep : Prepared) (metadata : Metadata) (tail : List Item)
    (owner : Options.Node) (entry : Options.Entry) (index : Nat) (text : Bytes) (commands : List Command)
    (parsed : QueueData) (verbose : List Bytes)
    (flag : metadata.afterHook = true)
    (valid : Find.validState (toFind p.given st) prep.target = true)
    (enabled : (contextAt q prep.parent.context).noHooks = false)
    (noWaiters : q.eventWaiters = [])
    (configured : hookOption st prep.target (bytes "after-" ++ prep.command.name) = some (owner, entry))
    (one : hookEntries entry = [(.index index, .command text)])
    (observer : p.hookCommands st owner (bytes "after-" ++ prep.command.name) index text = none)
    (parses :
      let name := bytes "after-" ++ prep.command.name
      let first := freshContext (trackHook p q owner name) {
        current := prep.target
        savedTarget := if p.literalCaller then saveContextTarget st prep.target else none
        noHooks := true
        formats := hookFormats name prep.command
        commandLine := (contextAt q prep.parent.context).commandLine }
      parseInto p (hookParseContext p st prep.client prep.target) first.1 false text =
        (parsed, .ok commands, verbose))
    (located : q.queues.find? (fun row => row.2.any (·.id == prep.parent.id)) =
      some (some client, prep.parent :: tail)) :
    let name := bytes "after-" ++ prep.command.name
    let tracked := trackHook p q owner name
    let first := freshContext tracked {
      current := prep.target
      savedTarget := if p.literalCaller then saveContextTarget st prep.target else none
      noHooks := true
      formats := hookFormats name prep.command
      commandLine := (contextAt q prep.parent.context).commandLine }
    let added := (mkItems parsed prep.client first.2 (commandBodies commands)).2
    ∃ next, finish p st q (some client) prep metadata .normal = .ok next ∧
      items next (some client) = added ++ tail ∧
      ∀ k, k ≠ some client → items next k = items q k := by
  dsimp only
  let name := bytes "after-" ++ prep.command.name
  let tracked := trackHook p q owner name
  let first := freshContext tracked {
    current := prep.target
    savedTarget := if p.literalCaller then saveContextTarget st prep.target else none
    noHooks := true
    formats := hookFormats name prep.command
    commandLine := (contextAt q prep.parent.context).commandLine }
  let parseCtx := hookParseContext p st prep.client prep.target
  let made := mkItems parsed prep.client first.2 (commandBodies commands)
  let added := made.2
  let hooked := setItems made.1 (some client) (prep.parent :: added ++ tail)
  have trackedQueues : tracked.queues = q.queues := by
    unfold tracked trackHook
    split <;> rfl
  have trackedWaiters : tracked.eventWaiters = q.eventWaiters := by
    unfold tracked trackHook
    split <;> rfl
  have ranParse : parseInto p parseCtx first.1 false text = (parsed, .ok commands, verbose) := parses
  have effect := parseInto_structSame p parseCtx first.1 false text
  rw [ranParse] at effect
  have madeQueues : made.1.queues = q.queues := effect.queues.trans trackedQueues
  have whereFound : parsed.queues.find? (fun row => row.2.any (·.id == prep.parent.id)) =
      some (some client, prep.parent :: tail) := by
    have sameQueues : parsed.queues = q.queues := madeQueues
    rw [sameQueues]
    exact located
  have inserted : (insertAfter parsed prep.parent.id prep.client first.2 (commandBodies commands)).1 =
      hooked := by
    have span : (prep.parent :: tail).span (·.id != prep.parent.id) = ([], prep.parent :: tail) :=
      span_anchor [] prep.parent tail (by simp)
    simp [insertAfter, whereFound, span, hooked, made, added]
  have installed : insertHook p st q prep name (some prep.target) prep.client = .ok hooked := by
    unfold insertHook
    simp only [enabled, Bool.false_eq_true, ↓reduceIte, Option.orElse, Option.getD_some,
      name, configured, validCurrent, valid, Bind.bind, Except.bind, Pure.pure, Except.pure]
    have load : loadHookEntry p st owner name prep.client first.2 parseCtx
        (first.1, prep.parent.id) (.index index, .command text) =
        .ok (insertAfter parsed prep.parent.id prep.client first.2 (commandBodies commands)) := by
      simp [loadHookEntry, show p.hookCommands st owner name index text = none from observer, ranParse]
    change (do
      let (out, _) ← (hookEntries entry).foldlM
        (loadHookEntry p st owner name prep.client first.2 parseCtx) (first.1, prep.parent.id)
      pure out : Except Bytes QueueData) = _
    simp [one, load, inserted, Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hookWaiters : hooked.eventWaiters = [] := effect.eventWaiters.trans (trackedWaiters.trans noWaiters)
  have commandHook : fireCommandHook p st q prep (bytes "after-" ++ prep.command.name)
      (some prep.target) prep.client = .ok hooked := by
    change fireCommandHook p st q prep name (some prep.target) prep.client = _
    unfold fireCommandHook
    rw [installed]
    simp [enabled, notifyEventWaiters_empty p st hooked _ hookWaiters, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
  have different : (Disposition.normal == .error) = false := rfl
  have hooks : applyHooks p st q prep metadata .normal = .ok hooked := by
    simp [applyHooks, different, flag, valid, commandHook]
  let guarded := guard p st hooked prep.parent.client "end" (contextAt q prep.parent.context).control
  have same (k) : items guarded k = items hooked k := by
    unfold items
    rw [(guard_work p st hooked prep.parent.client "end"
      (contextAt q prep.parent.context).control).queues]
  refine ⟨setItems guarded (some client) (added ++ tail), ?_, items_set _ _ _, ?_⟩
  · simp only [finish, hooks, different, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Bool.false_eq_true, ↓reduceIte]
    change Except.ok (setItems guarded (some client) ((items guarded (some client)).drop 1)) = _
    simp [same, hooked, items_set]
  · intro k other
    rw [items_set_other _ _ _ _ (Ne.symm other), same]
    change items (setItems made.1 (some client) _) k = _
    rw [items_set_other _ _ _ _ (Ne.symm other)]
    simp [items, madeQueues]

theorem afterHook_trace_other_queues (p : Params) (client : Nat) (start reference final : QState)
    (scan referenceScan : Scan) (fuel referenceFuel : Nat) (added tail : List Item)
    (spliced : items start.queue (some client) = added ++ tail)
    (sameOthers : ∀ k, k ≠ some client → items start.queue k = items reference.queue k)
    (own : QueueExecution p (some client) (fun _ rest => rest) fuel start scan final)
    (ownEmpty : items final.queue (some client) = [])
    (others : ∀ k, k ≠ some client →
      ∃ update referenceFinal,
        QueueExecution p k update fuel start scan final ∧
        QueueExecution p k update referenceFuel reference referenceScan referenceFinal ∧
        (items final.queue k).head?.all (·.phase == .waiting) = true ∧
        (items referenceFinal.queue k).head?.all (·.phase == .waiting) = true) :
    queueFirings (some client) (fireTrace p fuel start scan) = added ++ tail ∧
    ∀ k, k ≠ some client →
      queueFirings k (fireTrace p fuel start scan) =
        queueFirings k (fireTrace p referenceFuel reference referenceScan) := by
  refine ⟨by simpa [ownEmpty, spliced] using own.projects.pops, ?_⟩
  intro k other
  obtain ⟨update, referenceFinal, combined, baseline, idle, baselineIdle⟩ := others k other
  have projected := baseline.projects
  rw [← sameOthers k other] at projected
  exact combined.projects.eq_of_idle projected idle baselineIdle

private def hookFixtureCommand : Command :=
  { argv := [bytes "display-message", bytes "-p", bytes "line"], group := 0, line := 1
    flags := [(Parse.Args.ascii 'p', { count := 1, values := [], missingFirst := false })]
    args := [.text (bytes "line")] }

private def hookFixtureParams : Params :=
  { Cases.params with
    metadata := fun name => { afterHook := name == bytes "display-message" }
    exec := fun st _ _ => some { state := st } }

private def hookFixture (enabled : Bool) : QState :=
  let values : List (Options.Key × Options.Scalar) :=
    if enabled then [(.index 0, .command (bytes "display-message -p line"))] else []
  let options := Options.options_replace queueFixtureState.options .globalSession
    ⟨bytes "after-display-message", .array values⟩
  let parent : Item := ⟨1, .command hookFixtureCommand, 0, some 0, .fresh⟩
  ⟨{ queueFixtureState with options }, { queues := [(none, [queueFixtureNoop 0 none]),
    (some 0, [parent, queueFixtureNoop 2 (some 0)]),
    (some 1, [queueFixtureNoop 3 (some 1), queueFixtureNoop 4 (some 1)])], nextId := 5 }⟩

theorem case_afterHook_across_queues :
    let scan := startScan (hookFixture true).state
    let hooked := fireTrace hookFixtureParams 8 (hookFixture true) scan
    let baseline := fireTrace hookFixtureParams 8 (hookFixture false) scan
    hooked.map Firing.identity =
      [(none, 0), (some 0, 1), (some 0, 6), (some 0, 2), (some 1, 3), (some 1, 4)] ∧
    [none, some 1].map (fun k => (queueFirings k hooked).map Item.id) =
      [none, some 1].map (fun k => (queueFirings k baseline).map Item.id) := by
  decide +kernel

end Tmuxspec.Server.Queue
